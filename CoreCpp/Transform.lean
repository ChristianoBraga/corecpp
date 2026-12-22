import CoreCpp.Syntax
import CoreCpp.Bare.Syntax

/-!
# Transformation from Core C++ to Bare Core C++ (`B`)

Implements `⟦·⟧ : CoreCpp.Program → Except String CoreCpp.Bare.Program` from
`.claude/bare-core-cpp.md` without invoking any typing judgment. Resolves
unqualified and partially qualified names by C++17 lookup (`[basic.lookup.unqual]`
and `[basic.lookup.qual]`), desugars `if` without `else`, `for`, `->`, and
implicit `(*this)` member accesses, and assigns preorder labels `ι` to every
node whose evaluation depends on `Δ`.
-/

namespace CoreCpp.Transform

open CoreCpp

/-- Symbol-table record for a declared class or class template. -/
structure ClassRec where
  defined : Bool
  isTmpl  : Bool := false
  tparams : List String := []
  base    : Option Bare.ClassKey := none
  fields  : List String := []
  methods : List String := []
  deriving Repr

/-- Top-level or namespace entity stored in the flat `QualName` symbol table. -/
inductive Entity where
  | ns
  | fn
  | cls (rec : ClassRec)
  deriving Repr

/-- Flat symbol table keyed by globally qualified name `::N̄::name`. -/
abbrev SymTab := List (Bare.QualName × Entity)

def SymTab.lookup (st : SymTab) (qn : Bare.QualName) : Option Entity :=
  (st.find? (·.1 == qn)).map (·.2)

def SymTab.set (st : SymTab) (qn : Bare.QualName) (e : Entity) : SymTab :=
  (qn, e) :: st.filter (·.1 != qn)

/-- Scope entry for a class or specialization in a non-dependent inheritance chain. -/
structure ClassScope where
  key       : Bare.ClassKey
  className : String
  tmplArity : Option Nat
  fields    : List String
  methods   : List String
  deriving Repr

/-- Provenance of a local block binding. -/
inductive BindingKind where
  | param
  | forInit
  | local (initializing : Bool)
  deriving Repr, BEq

abbrev BlockScope := List (String × BindingKind)

/-- Static lexical context during transformation. -/
structure ScopeCtx where
  nsPath       : List String := []
  tparams      : List String := []
  classChain   : List ClassScope := []
  inMemberBody : Bool := false
  blockScopes  : List BlockScope := []
  deriving Repr

/-- Result of unqualified or qualifier lookup. -/
inductive LookupHit where
  | initializingLocal (name : String)
  | localVar (name : String)
  | memberField (name : String)
  | memberMethod (name : String)
  | injectedClass (cs : ClassScope)
  | tparam (name : String)
  | namespace (path : List String)
  | cls (qn : Bare.QualName) (rec : ClassRec)
  | globalFn (name : String)
  | notFound

/-- Identifies a transformed function, method, constructor, or destructor body
by declaration order position (and method index within its class/template). -/
inductive BodyKey where
  | fn (pos : Nat)
  | method (pos : Nat) (idx : Nat)
  | ctor (pos : Nat)
  | dtor (pos : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Canonical child-index path from the root of a body to an AST node. -/
abbrev AstPath := List Nat

/-- Surface-syntax origin recorded during desugaring for source-form tracing. -/
inductive Origin where
  | ifNoElse
  | forOuter
  | forWhile
  | arrowField
  | arrowCall
  | memberField
  | memberCall
  | writtenTy (srcTy : CoreCpp.Ty)
  deriving Repr

/-- Side table mapping `(BodyKey, AstPath)` pairs to surface-syntax origins. -/
abbrev OriginTable := List ((BodyKey × AstPath) × Origin)

/-- Mutable transformer state. -/
structure TrState where
  symTab    : SymTab := []
  nextLabel : Nat := 0
  declPos   : Nat := 0
  curBody   : BodyKey := .fn 0
  methodIdx : Nat := 0
  origins   : OriginTable := []

abbrev TrM := StateT TrState (Except String)

def freshLabel : TrM Bare.Label := do
  let s ← get
  set { s with nextLabel := s.nextLabel + 1 }
  return s.nextLabel

def freshDeclPos : TrM Nat := do
  let s ← get
  set { s with declPos := s.declPos + 1 }
  return s.declPos

def recordOrigin (path : AstPath) (orig : Origin) : TrM Unit := do
  modify fun s => { s with origins := ((s.curBody, path), orig) :: s.origins }

/-- Enclosing namespace paths from innermost `ns` up to global `[]`. -/
def enclosingNamespaces (ns : List String) : List (List String) :=
  go ns.length ns
where
  go : Nat → List String → List (List String)
    | 0, _ => [[]]
    | n + 1, cur => cur :: go n cur.dropLast

/-- Check that a list of strings has no duplicates, returning the first
duplicate if any. -/
def firstDuplicate (xs : List String) : Option String :=
  go [] xs
where
  go (seen : List String) : List String → Option String
    | [] => none
    | x :: rest => if seen.contains x then some x else go (x :: seen) rest

/-- Unified unqualified lookup (`[basic.lookup.unqual]` ¶1). Stops at the first
scope that declares `name`, whatever entity kind it denotes. -/
def lookupUnqual (ctx : ScopeCtx) (st : SymTab) (name : String) : LookupHit :=
  -- 1. Block scopes (innermost to outermost)
  let blkHit : Option (String × BindingKind) :=
    ctx.blockScopes.findSome? fun blk => blk.find? (·.1 == name)
  match blkHit with
  | some (_, .local true) => .initializingLocal name
  | some (_, _) => .localVar name
  | none =>
    -- 2. Class scopes along the non-dependent chain (derived to root)
    let clsHit := ctx.classChain.findSome? fun cs =>
      if cs.fields.contains name then some (.memberField name)
      else if cs.methods.contains name then some (.memberMethod name)
      else if cs.className == name then some (.injectedClass cs)
      else none
    match clsHit with
    | some h => h
    | none =>
      -- 3. Template parameter scope
      if ctx.tparams.contains name then .tparam name
      else
        -- 4. Enclosing namespace scopes up to global namespace
        let nsHit := (enclosingNamespaces ctx.nsPath).findSome? fun ns =>
          match st.lookup ⟨ns, name⟩ with
          | some .ns => some (.namespace (ns ++ [name]))
          | some (.cls rec) => some (.cls ⟨ns, name⟩ rec)
          | some .fn => some (.globalFn name)
          | none => none
        nsHit.getD .notFound

/-- Lookup for the leading identifier `m₁` preceding `::` in a partially
qualified name `m₁::…::C` (`[basic.lookup.qual]` ¶1). Ignores block variables,
parameters, fields, methods and functions; searches only injected-class-names,
template parameters, namespaces and classes. -/
def lookupQualifier (ctx : ScopeCtx) (st : SymTab) (name : String) : LookupHit :=
  let clsHit := ctx.classChain.findSome? fun cs =>
    if cs.className == name then some (.injectedClass cs) else none
  match clsHit with
  | some h => h
  | none =>
    if ctx.tparams.contains name then .tparam name
    else
      let nsHit := (enclosingNamespaces ctx.nsPath).findSome? fun ns =>
        match st.lookup ⟨ns, name⟩ with
        | some .ns => some (.namespace (ns ++ [name]))
        | some (.cls rec) => some (.cls ⟨ns, name⟩ rec)
        | some .fn | none => none
      nsHit.getD .notFound

/-- Walk a sequence of nested namespace names starting from `curNs`. -/
def stepNamespaces (st : SymTab) (curNs : List String) : List String → Except String (List String)
  | [] => .ok curNs
  | m :: ms =>
    match st.lookup ⟨curNs, m⟩ with
    | some .ns => stepNamespaces st (curNs ++ [m]) ms
    | some (.cls _) => .error s!"'{m}' is a class, not a namespace"
    | some .fn => .error s!"'{m}' is a function, not a namespace"
    | none => .error s!"undeclared namespace '{m}'"

/-- Maximum base chain length (`.claude/bare-core-cpp.md` Failure 4). -/
def maxChainLen : Nat := 32

/-- Compute the non-dependent base chain starting at resolved base `cur`, given
already-visited `seen` and current chain length `depth` (counting the derived
class). Stops before the first dependent base (`[temp.dep]` ¶3). -/
def computeBaseChain (st : SymTab) (seen : List Bare.ClassKey)
    (depth : Nat) (cur : Bare.ClassKey) : Except String (List ClassScope) :=
  go (maxChainLen + 1) seen depth cur
where
  go : Nat → List Bare.ClassKey → Nat → Bare.ClassKey → Except String (List ClassScope)
    | 0, _, _, c => .error s!"base chain exceeds length {maxChainLen} at '{c.qn}'"
    | fuel + 1, seen, depth, c =>
      if !c.targs.all Bare.Ty.isConcrete then
        .ok []
      else if seen.contains c then
        .error s!"cyclic base class '{c.qn}'"
      else if depth ≥ maxChainLen then
        .error s!"base chain exceeds length {maxChainLen} at '{c.qn}'"
      else
        match st.lookup c.qn with
        | some (.cls rec) =>
          if !rec.defined then
            .error s!"base class '{c.qn}' is not defined"
          else if rec.isTmpl != !c.targs.isEmpty then
            .error s!"invalid template application in base '{c.qn}'"
          else if rec.isTmpl && c.targs.length != rec.tparams.length then
            .error s!"wrong number of template arguments for base '{c.qn}'"
          else
            let arity := if rec.isTmpl then some rec.tparams.length else none
            let cs : ClassScope := ⟨c, c.qn.name, arity, rec.fields, rec.methods⟩
            let θ := if rec.isTmpl then rec.tparams.zip c.targs else []
            match rec.base with
            | none => .ok [cs]
            | some nextB =>
              let nextB' := nextB.subst θ
              match go fuel (c :: seen) (depth + 1) nextB' with
              | .ok rest => .ok (cs :: rest)
              | .error err => .error err
        | _ => .error s!"base class '{c.qn}' is not defined"

mutual

/-- Apply `targs` to a resolved class or class template entry. -/
def applyClass (ctx : ScopeCtx) (qn : Bare.QualName) (rec : ClassRec)
    (targs : Option (List CoreCpp.Ty)) : TrM Bare.Ty := do
  if !rec.isTmpl then
    match targs with
    | none => return .cls qn []
    | some _ => throw s!"template arguments applied to non-template class '{qn}'"
  else
    match targs with
    | none => throw s!"class template '{qn}' used without template arguments"
    | some rawArgs =>
      if rawArgs.length != rec.tparams.length then
        throw s!"wrong number of template arguments for '{qn}' (expected {rec.tparams.length}, got {rawArgs.length})"
      let args' ← transformTyList ctx rawArgs
      return .cls qn args'
termination_by (sizeOf targs, 0)

/-- Rule Tr-Class: resolve a written class or template reference to a globally
qualified `Bare.Ty` or template parameter. -/
def resolveClassRef (ctx : ScopeCtx) (qual : QualKind) (name : String)
    (targs : Option (List CoreCpp.Ty)) : TrM Bare.Ty := do
  let st := (← get).symTab
  match qual with
  | .unqual | .rel [] =>
    match lookupUnqual ctx st name with
    | .tparam t =>
      match targs with
      | none => return .tparam t
      | some _ => throw s!"template arguments applied to type parameter '{t}'"
    | .injectedClass cs =>
      match targs with
      | none => return cs.key.toTy
      | some rawArgs =>
        match cs.tmplArity with
        | none => throw s!"template arguments applied to non-template class '{cs.key.qn}'"
        | some k =>
          if rawArgs.length != k then
            throw s!"wrong number of template arguments for '{cs.key.qn}' (expected {k}, got {rawArgs.length})"
          let args' ← transformTyList ctx rawArgs
          return .cls cs.key.qn args'
    | .cls qn rec => applyClass ctx qn rec targs
    | .namespace _ => throw s!"namespace '{name}' used where a type is required"
    | .notFound => throw s!"undeclared type '{name}'"
    | _ => throw s!"'{name}' does not name a type"
  | .rel (m₁ :: rest) =>
    match lookupQualifier ctx st m₁ with
    | .namespace p₁ =>
      let finalNs ← liftM (stepNamespaces st p₁ rest)
      let qn : Bare.QualName := ⟨finalNs, name⟩
      match st.lookup qn with
      | some (.cls rec) => applyClass ctx qn rec targs
      | some .ns => throw s!"namespace '{qn}' used where a type is required"
      | _ => throw s!"undeclared type '{qn}'"
    | .notFound => throw s!"undeclared namespace '{m₁}'"
    | _ => throw s!"'{m₁}' is not a namespace"
  | .global ms =>
    let finalNs ← liftM (stepNamespaces st [] ms)
    let qn : Bare.QualName := ⟨finalNs, name⟩
    match st.lookup qn with
    | some (.cls rec) => applyClass ctx qn rec targs
    | some .ns => throw s!"namespace '{qn}' used where a type is required"
    | _ => throw s!"undeclared type '{qn}'"
termination_by (sizeOf targs, 1)

def transformTy (ctx : ScopeCtx) : CoreCpp.Ty → TrM Bare.Ty
  | .int => return .int
  | .bool => return .bool
  | .void => return .void
  | .cls qual name targs => resolveClassRef ctx qual name targs
  | .ptr t => return .ptr (← transformTy ctx t)
termination_by t => (sizeOf t, 0)

def transformTyList (ctx : ScopeCtx) : List CoreCpp.Ty → TrM (List Bare.Ty)
  | [] => return []
  | t :: ts => return (← transformTy ctx t) :: (← transformTyList ctx ts)
termination_by ts => (sizeOf ts, 0)

end

def transformParamTy (ctx : ScopeCtx) (p : CoreCpp.ParamTy) : TrM Bare.ParamTy := do
  return ⟨← transformTy ctx p.ty, p.byRef⟩

def transformParams (ctx : ScopeCtx) (ps : List CoreCpp.Param) : TrM (List Bare.Param) := do
  if let some dup := firstDuplicate (ps.map (·.name)) then
    throw s!"duplicate parameter name '{dup}'"
  ps.mapM fun p => return ⟨← transformParamTy ctx p.pty, p.name⟩

mutual

/-- Transform an expression in `ctx` at canonical `AstPath` `path`, assigning
preorder labels `ι` before transforming child expressions and recording
surface-syntax origins. -/
def transformExpr (ctx : ScopeCtx) (path : AstPath) : CoreCpp.Expr → TrM Bare.Expr
  | .intLit z => return .intLit z
  | .boolLit b => return .boolLit b
  | .nullptr => return .nullptr
  | .this =>
    if ctx.inMemberBody then return .this
    else throw "'this' used outside a member body"
  | .var x => do
    let st := (← get).symTab
    match lookupUnqual ctx st x with
    -- Tr-Local
    | .localVar _ => return .var x
    -- Tr-Member (field)
    | .memberField _ =>
      if ctx.inMemberBody then
        recordOrigin path .memberField
        return .field (.deref .this) x
      else throw s!"field '{x}' used outside a member body"
    | .initializingLocal _ => throw s!"local variable '{x}' used in its own initializer"
    | .memberMethod _ => throw s!"method '{x}' used as a value without a call"
    | .globalFn _ => throw s!"function '{x}' used as a value without a call"
    | .notFound => throw s!"undeclared identifier '{x}'"
    | _ => throw s!"'{x}' does not name a variable or field"
  | .unop op e => return .unop op (← transformExpr ctx (path ++ [0]) e)
  | .binop op l r => do
    let ι ← freshLabel
    let l' ← transformExpr ctx (path ++ [0]) l
    let r' ← transformExpr ctx (path ++ [1]) r
    return .binop op l' r' ι
  | .and l r =>
    return .and (← transformExpr ctx (path ++ [0]) l) (← transformExpr ctx (path ++ [1]) r)
  | .or l r =>
    return .or (← transformExpr ctx (path ++ [0]) l) (← transformExpr ctx (path ++ [1]) r)
  | .cond c t e => do
    let ι ← freshLabel
    let c' ← transformExpr ctx (path ++ [0]) c
    let t' ← transformExpr ctx (path ++ [1]) t
    let e' ← transformExpr ctx (path ++ [2]) e
    return .cond c' t' e' ι
  | .call f args => do
    let st := (← get).symTab
    match lookupUnqual ctx st f with
    -- Tr-Member (method call)
    | .memberMethod _ =>
      if !ctx.inMemberBody then
        throw s!"method '{f}' called outside a member body"
      recordOrigin path .memberCall
      let ι ← freshLabel
      let args' ← transformExprList ctx path 1 args
      return .methodCall (.deref .this) f args' ι
    -- Tr-Function
    | .globalFn _ =>
      let ι ← freshLabel
      let args' ← transformExprList ctx path 0 args
      return .call f args' ι
    | .initializingLocal _ => throw s!"local variable '{f}' used in its own initializer"
    | .localVar _ => throw s!"variable '{f}' is not callable"
    | .memberField _ => throw s!"field '{f}' is not callable"
    | .notFound => throw s!"undeclared function or method '{f}'"
    | _ => throw s!"'{f}' is not callable"
  | .methodCall recv arrow m args => do
    let ι ← freshLabel
    let recvPath := if arrow then path ++ [0, 0] else path ++ [0]
    if arrow then recordOrigin path .arrowCall
    let recv' ← transformExpr ctx recvPath recv
    -- Tr-Arrow when arrow = true
    let obj := if arrow then Bare.Expr.deref recv' else recv'
    let args' ← transformExprList ctx path 1 args
    return .methodCall obj m args' ι
  | .field recv arrow g => do
    let recvPath := if arrow then path ++ [0, 0] else path ++ [0]
    if arrow then recordOrigin path .arrowField
    let recv' ← transformExpr ctx recvPath recv
    -- Tr-Arrow when arrow = true
    let obj := if arrow then Bare.Expr.deref recv' else recv'
    return .field obj g
  | .deref e => return .deref (← transformExpr ctx (path ++ [0]) e)
  | .index e i => do
    let ι ← freshLabel
    let e' ← transformExpr ctx (path ++ [0]) e
    let i' ← transformExpr ctx (path ++ [1]) i
    return .index e' i' ι
  | .newObj ref args => do
    recordOrigin path (.writtenTy (.cls ref.qual ref.name ref.targs))
    let ty' ← resolveClassRef ctx ref.qual ref.name ref.targs
    let ι ← freshLabel
    let args' ← transformExprList ctx path 0 args
    return .newObj ty' args' ι
  | .newArr ty size => do
    recordOrigin path (.writtenTy ty)
    let ty' ← transformTy ctx ty
    let ι ← freshLabel
    let size' ← transformExpr ctx (path ++ [0]) size
    return .newArr ty' size' ι

def transformExprList (ctx : ScopeCtx) (parentPath : AstPath) (idx : Nat) :
    List CoreCpp.Expr → TrM (List Bare.Expr)
  | [] => return []
  | e :: es =>
    return (← transformExpr ctx (parentPath ++ [idx]) e) ::
      (← transformExprList ctx parentPath (idx + 1) es)

end

/-- Check that `x` is not already declared in the innermost block scope and
return the updated `ScopeCtx` with `(x, .local true)` inserted. -/
def beginLocalDecl (ctx : ScopeCtx) (x : String) : Except String ScopeCtx :=
  match ctx.blockScopes with
  | [] => .error "internal error: missing block scope"
  | hd :: tl =>
    match hd.find? (·.1 == x) with
    | some (_, .param) => .error s!"redeclaration of parameter '{x}' in outermost block"
    | some (_, .forInit) => .error s!"redeclaration of for-init variable '{x}' in loop body"
    | some (_, .local _) => .error s!"duplicate local declaration of '{x}' in block"
    | none => .ok { ctx with blockScopes := ((x, .local true) :: hd) :: tl }

/-- Transition `(x, .local true)` to `(x, kind)` in the innermost block scope. -/
def finishLocalDecl (ctx : ScopeCtx) (x : String) (kind : BindingKind) : ScopeCtx :=
  match ctx.blockScopes with
  | [] => ctx
  | hd :: tl =>
    let hd' := hd.map fun (n, k) => if n == x then (n, kind) else (n, k)
    { ctx with blockScopes := hd' :: tl }

mutual

/-- Transform a command in `ctx` at canonical `AstPath` `path`, returning the
transformed `Bare.Cmd` and the updated `ScopeCtx` (for subsequent commands in
the same block). -/
def transformCmd (ctx : ScopeCtx) (path : AstPath) (forInitMode : Bool := false) :
    CoreCpp.Cmd → TrM (Bare.Cmd × ScopeCtx)
  | .block cs => do
    let cs' ← transformCmds { ctx with blockScopes := [] :: ctx.blockScopes } path 0 cs
    return (.block cs', ctx)
  | .ite c t eOpt => do
    let c' ← transformExpr ctx (path ++ [0]) c
    let t' ← transformCmds { ctx with blockScopes := [] :: ctx.blockScopes } (path ++ [1]) 0 t
    -- Tr-If: `if (e) { c̄ }` maps to `if (e) { c̄ } else { }`
    let e' ← match eOpt with
      | none =>
        recordOrigin path .ifNoElse
        pure []
      | some eBranch =>
        transformCmds { ctx with blockScopes := [] :: ctx.blockScopes } (path ++ [2]) 0 eBranch
    return (.ite c' t' e', ctx)
  | .while c body => do
    let c' ← transformExpr ctx (path ++ [0]) c
    let body' ← transformCmds { ctx with blockScopes := [] :: ctx.blockScopes } (path ++ [1]) 0 body
    return (.while c' body', ctx)
  | .for init c step body => do
    -- Tr-For: `for (c₀; e; cₛ) { c̄ }` maps to `{ c₀; while (e) { { c̄ } cₛ; } }`
    -- Transform in B preorder: c₀, e, c̄, cₛ.
    recordOrigin path .forOuter
    recordOrigin (path ++ [1]) .forWhile
    let ctxFor : ScopeCtx := { ctx with blockScopes := [] :: ctx.blockScopes }
    let (init', ctxAfterInit) ← transformCmd ctxFor (path ++ [0]) (forInitMode := true) init
    let c' ← transformExpr ctxAfterInit (path ++ [1, 0]) c
    let forHead : BlockScope := ctxAfterInit.blockScopes.headD []
    let body' ← transformCmds { ctxAfterInit with blockScopes := forHead :: ctxAfterInit.blockScopes }
      (path ++ [1, 1, 0]) 0 body
    let (step', _) ← transformCmd ctxAfterInit (path ++ [1, 1, 1]) false step
    return (.block [init', .while c' [.block body', step']], ctx)
  | .retVoid => return (.retVoid, ctx)
  | .ret e => return (.ret (← transformExpr ctx (path ++ [0]) e), ctx)
  | .decl ty x init => do
    recordOrigin path (.writtenTy ty)
    let ty' ← transformTy ctx ty
    let ctxInit ← liftM (beginLocalDecl ctx x)
    let init' ← transformExpr ctxInit (path ++ [0]) init
    let kind := if forInitMode then BindingKind.forInit else BindingKind.local false
    return (.decl ty' x init', finishLocalDecl ctxInit x kind)
  | .declRef ty x init => do
    recordOrigin path (.writtenTy ty)
    let ty' ← transformTy ctx ty
    let ctxInit ← liftM (beginLocalDecl ctx x)
    let init' ← transformExpr ctxInit (path ++ [0]) init
    let kind := if forInitMode then BindingKind.forInit else BindingKind.local false
    return (.declRef ty' x init', finishLocalDecl ctxInit x kind)
  | .declAuto x init => do
    let ctxInit ← liftM (beginLocalDecl ctx x)
    let init' ← transformExpr ctxInit (path ++ [0]) init
    let kind := if forInitMode then BindingKind.forInit else BindingKind.local false
    return (.declAuto x init', finishLocalDecl ctxInit x kind)
  | .assign lhs rhs => do
    let lhs' ← transformExpr ctx (path ++ [0]) lhs
    let rhs' ← transformExpr ctx (path ++ [1]) rhs
    return (.assign lhs' rhs', ctx)
  | .exprStmt e => return (.exprStmt (← transformExpr ctx (path ++ [0]) e), ctx)
  | .delete e => do
    let ι ← freshLabel
    let e' ← transformExpr ctx (path ++ [0]) e
    return (.delete e' ι, ctx)
  | .deleteArr e => return (.deleteArr (← transformExpr ctx (path ++ [0]) e), ctx)

def transformCmds (ctx : ScopeCtx) (parentPath : AstPath) (idx : Nat) :
    List CoreCpp.Cmd → TrM (List Bare.Cmd)
  | [] => return []
  | c :: cs => do
    let (c', ctx') ← transformCmd ctx (parentPath ++ [idx]) false c
    let cs' ← transformCmds ctx' parentPath (idx + 1) cs
    return c' :: cs'

end

/-- Push a new block scope initialized with `initScope`, transform `cs` at the
root of the current body (`path = []`), and discard the block scope on exit. -/
def transformBlock (ctx : ScopeCtx) (initScope : BlockScope)
    (cs : List CoreCpp.Cmd) : TrM (List Bare.Cmd) :=
  transformCmds { ctx with blockScopes := initScope :: ctx.blockScopes } [] 0 cs

/-- Validate Failure 9 (ctor/dtor names match enclosing class), reject
same-class field/method clashes, and collect field and identifier method names
for complete-class lookup (`[class.mem]` ¶6). -/
def collectClassMembers (clsName : String) (members : List CoreCpp.Member) :
    Except String (List String × List String) := do
  let mut fields : List String := []
  let mut methods : List String := []
  for m in members do
    match m with
    | .field _ _ name =>
      if fields.contains name then
        throw s!"duplicate field '{name}' in class '{clsName}'"
      fields := fields ++ [name]
    | .method _ _ _ (.ident name) _ _ _ =>
      if !methods.contains name then
        methods := methods ++ [name]
    | .method .. => pure ()
    | .ctor _ name _ _ =>
      if name != clsName then
        throw s!"constructor named '{name}' inside class '{clsName}'"
    | .dtor _ _ name _ =>
      if name != clsName then
        throw s!"destructor named '~{name}' inside class '{clsName}'"
  for f in fields do
    if methods.contains f then
      throw s!"class '{clsName}' declares both a field and a method named '{f}'"
  return (fields, methods)

/-- Transform a single class member under `ctx` (with `ctx.classChain` already
populated for the class and its non-dependent base chain) for class declaration
position `clsPos`. -/
def transformMember (ctx : ScopeCtx) (clsPos : Nat) : CoreCpp.Member → TrM Bare.Member
  | .field vis ty name => do
    let ty' ← transformTy { ctx with inMemberBody := false } ty
    return .field vis ty' name
  | .method vis isV ret name params isO body => do
    let idx := (← get).methodIdx
    modify fun s => { s with methodIdx := idx + 1, curBody := .method clsPos idx }
    let sigCtx := { ctx with inMemberBody := false }
    let ret' ← transformParamTy sigCtx ret
    let params' ← transformParams sigCtx params
    let initScope : BlockScope := params'.map fun p => (p.name, .param)
    let bodyCtx := { ctx with inMemberBody := true }
    let body' ← transformBlock bodyCtx initScope body
    return .method vis isV ret' name params' isO body'
  | .ctor vis name params body => do
    modify fun s => { s with curBody := .ctor clsPos }
    let sigCtx := { ctx with inMemberBody := false }
    let params' ← transformParams sigCtx params
    let initScope : BlockScope := params'.map fun p => (p.name, .param)
    let bodyCtx := { ctx with inMemberBody := true }
    let body' ← transformBlock bodyCtx initScope body
    return .ctor vis name params' body'
  | .dtor vis isV name body => do
    modify fun s => { s with curBody := .dtor clsPos }
    let bodyCtx := { ctx with inMemberBody := true }
    let body' ← transformBlock bodyCtx [] body
    return .dtor vis isV name body'

/-- Resolve an optional base clause in `baseCtx` (where `classChain = []` by
`[class]` ¶2), verifying that the resolved base is a defined class or template
(not a bare type parameter), and compute its non-dependent base chain. -/
def transformBaseClause (baseCtx : ScopeCtx) (selfKey : Bare.ClassKey)
    (baseOpt : Option ClassRef) : TrM (Option Bare.ClassKey × List ClassScope) := do
  match baseOpt with
  | none => return (none, [])
  | some ref =>
    let baseTy ← resolveClassRef baseCtx ref.qual ref.name ref.targs
    match baseTy with
    | .cls bqn btargs =>
      let bKey : Bare.ClassKey := ⟨bqn, btargs⟩
      let st := (← get).symTab
      match st.lookup bqn with
      | some (.cls rec) =>
        if !rec.defined then
          throw s!"base class '{bqn}' is not defined"
      | _ => throw s!"base class '{bqn}' is not defined"
      let chain ← liftM (computeBaseChain st [selfKey] 1 bKey)
      return (some bKey, chain)
    | .tparam t => throw s!"base class cannot be a bare type parameter '{t}'"
    | _ => throw "invalid base class"

mutual

/-- Transform a declaration in namespace `nsPath`, updating `symTab` in
declaration order (`[basic.scope.pdecl]`). -/
def transformDecl (nsPath : List String) : CoreCpp.Decl → TrM Bare.Decl
  | .ns name ds => do
    let qn : Bare.QualName := ⟨nsPath, name⟩
    let s ← get
    match s.symTab.lookup qn with
    | none => set { s with symTab := s.symTab.set qn .ns }
    | some .ns => pure ()
    | some (.cls _) => throw s!"namespace '{qn}' conflicts with an existing class or template"
    | some .fn => throw s!"namespace '{qn}' conflicts with an existing function"
    let ds' ← transformDecls (nsPath ++ [name]) ds
    return .ns name ds'
  | .clsFwd name => do
    let _ ← freshDeclPos
    let qn : Bare.QualName := ⟨nsPath, name⟩
    let s ← get
    match s.symTab.lookup qn with
    | none =>
      set { s with symTab := s.symTab.set qn (.cls { defined := false }) }
    | some (.cls rec) =>
      if rec.isTmpl then
        throw s!"class forward declaration '{qn}' conflicts with class template"
    | some .ns => throw s!"class '{qn}' conflicts with an existing namespace"
    | some .fn => throw s!"class '{qn}' conflicts with an existing function"
    return .clsFwd name
  | .clsDef name baseOpt members => do
    let clsPos ← freshDeclPos
    let qn : Bare.QualName := ⟨nsPath, name⟩
    let s ← get
    match s.symTab.lookup qn with
    | none => pure ()
    | some (.cls rec) =>
      if rec.isTmpl then
        throw s!"class '{qn}' conflicts with an existing class template"
      if rec.defined then
        throw s!"duplicate definition of class '{qn}'"
    | some .ns => throw s!"class '{qn}' conflicts with an existing namespace"
    | some .fn => throw s!"class '{qn}' conflicts with an existing function"
    -- Class name enters scope right after identifier in class head ([basic.scope.pdecl] ¶7).
    set { s with symTab := s.symTab.set qn (.cls { defined := false }) }
    let selfKey : Bare.ClassKey := ⟨qn, []⟩
    let baseCtx : ScopeCtx := { nsPath }
    let (baseKey, baseChain) ← transformBaseClause baseCtx selfKey baseOpt
    -- Two-pass complete-class context ([class.mem] ¶6).
    let (fields, methods) ← liftM (collectClassMembers name members)
    let clsRec : ClassRec := {
      defined := true, isTmpl := false, tparams := [],
      base := baseKey, fields, methods
    }
    modify fun st => { st with symTab := st.symTab.set qn (.cls clsRec), methodIdx := 0 }
    let selfScope : ClassScope := ⟨selfKey, name, none, fields, methods⟩
    let clsCtx : ScopeCtx := { nsPath, classChain := selfScope :: baseChain }
    let members' ← members.mapM (transformMember clsCtx clsPos)
    return .clsDef name baseKey members'
  | .tmplDef tparams name baseOpt members => do
    let clsPos ← freshDeclPos
    -- Failure 8: distinct template parameters and none equal to class template name.
    if let some dup := firstDuplicate tparams then
      throw s!"duplicate template parameter '{dup}' in template '{name}'"
    if tparams.contains name then
      throw s!"template parameter '{name}' has the name of its class template"
    let qn : Bare.QualName := ⟨nsPath, name⟩
    let s ← get
    match s.symTab.lookup qn with
    | none => pure ()
    | some _ => throw s!"redeclaration of '{qn}' as a class template"
    -- Class template enters scope right after identifier in class head ([basic.scope.pdecl] ¶7).
    set { s with symTab := s.symTab.set qn (.cls { defined := false, isTmpl := true, tparams }) }
    let selfKey : Bare.ClassKey := ⟨qn, tparams.map .tparam⟩
    let baseCtx : ScopeCtx := { nsPath, tparams }
    let (baseKey, baseChain) ← transformBaseClause baseCtx selfKey baseOpt
    let (fields, methods) ← liftM (collectClassMembers name members)
    let clsRec : ClassRec := {
      defined := true, isTmpl := true, tparams,
      base := baseKey, fields, methods
    }
    modify fun st => { st with symTab := st.symTab.set qn (.cls clsRec), methodIdx := 0 }
    let selfScope : ClassScope := ⟨selfKey, name, some tparams.length, fields, methods⟩
    let clsCtx : ScopeCtx := { nsPath, tparams, classChain := selfScope :: baseChain }
    let members' ← members.mapM (transformMember clsCtx clsPos)
    return .tmplDef tparams name baseKey members'
  | .fnDecl ret name params => do
    let _ ← freshDeclPos
    if !nsPath.isEmpty then
      throw s!"function '{name}' cannot be declared inside a namespace"
    let ctx : ScopeCtx := { nsPath := [] }
    let ret' ← transformTy ctx ret
    let params' ← transformParams ctx params
    let qn : Bare.QualName := ⟨[], name⟩
    let s ← get
    match s.symTab.lookup qn with
    | none => set { s with symTab := s.symTab.set qn .fn }
    | some .fn => pure ()
    | some .ns => throw s!"function '{name}' conflicts with an existing namespace"
    | some (.cls _) => throw s!"function '{name}' conflicts with an existing class"
    return .fnDecl ret' name params'
  | .fnDef ret name params body => do
    let fnPos ← freshDeclPos
    if !nsPath.isEmpty then
      throw s!"function '{name}' cannot be defined inside a namespace"
    let ctx : ScopeCtx := { nsPath := [] }
    let ret' ← transformTy ctx ret
    let params' ← transformParams ctx params
    let qn : Bare.QualName := ⟨[], name⟩
    let s ← get
    match s.symTab.lookup qn with
    | none => set { s with symTab := s.symTab.set qn .fn, curBody := .fn fnPos }
    | some .fn => set { s with curBody := .fn fnPos }
    | some .ns => throw s!"function '{name}' conflicts with an existing namespace"
    | some (.cls _) => throw s!"function '{name}' conflicts with an existing class"
    let initScope : BlockScope := params'.map fun p => (p.name, .param)
    let body' ← transformBlock ctx initScope body
    return .fnDef ret' name params' body'

def transformDecls (nsPath : List String) : List CoreCpp.Decl → TrM (List Bare.Decl)
  | [] => return []
  | d :: ds => return (← transformDecl nsPath d) :: (← transformDecls nsPath ds)

end

/-- Transform a Core C++ program into Bare Core C++ (`B`), returning both the
Bare program and the `OriginTable` recording surface-syntax origins for
source-form tracing. -/
def transformWithOrigins (p : CoreCpp.Program) : Except String (Bare.Program × OriginTable) := do
  let (bp, st) ← (transformDecls [] p).run {}
  return (bp, st.origins.reverse)

/-- Transform a Core C++ program into Bare Core C++ (`B`). -/
def transform (p : CoreCpp.Program) : Except String Bare.Program :=
  (transformWithOrigins p).map Prod.fst

/-- `transform` agrees identically with the first projection of
`transformWithOrigins`. -/
theorem transform_eq_transformWithOrigins_fst (p : CoreCpp.Program) :
    transform p = (transformWithOrigins p).map Prod.fst :=
  rfl

end CoreCpp.Transform
