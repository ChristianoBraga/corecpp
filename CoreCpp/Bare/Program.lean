import CoreCpp.Bare.Syntax

/-!
# Program functions for Bare Core C++

Computes the three program-level functions that precede both the static and
the dynamic semantics, with no typing judgment:

* `Inst(P)` (`computeInst`), the eager closure of class template
  specializations up to dependency chain length 32.
* `𝒞(P)` (`ClassTable`), the class table of concrete classes and
  specializations, providing `chain`, `fields`, `init`, `virt`,
  `finalOverrider` (`V`), `vdtor`, `memberLookup`, `opLookup` and `complete`.
* `Φ(P)` (`FunTable`), the map from signatures `F` to parameters, result type,
  body, declaration position, owning class and specialization substitution.
-/

namespace CoreCpp.Bare

/-- Linear declaration order index in `P`. -/
abbrev DeclPos := Nat

/-- Flattened forward declaration `class C;`. -/
structure FlatClsFwd where
  qn  : QualName
  pos : DeclPos
  deriving Repr

/-- Flattened class definition `class C [: public κ] { μ̄ }`. -/
structure FlatClsDef where
  qn      : QualName
  pos     : DeclPos
  base    : Option ClassKey
  members : List Member
  deriving Repr

/-- Flattened class template `template <typename T̄> class C [: public κ] { μ̄ }`. -/
structure FlatTmplDef where
  qn      : QualName
  pos     : DeclPos
  tparams : List String
  base    : Option ClassKey
  members : List Member
  deriving Repr

/-- Flattened function declaration `τ f(π̄);` or definition `τ f(π̄) { c̄ }`. -/
structure FlatFn where
  ns     : List String
  pos    : DeclPos
  ret    : Ty
  name   : String
  params : List Param
  body   : Option (List Cmd)
  deriving Repr

/-- All flattened declarations of a program `P`, preserving declaration order. -/
structure FlatProgram where
  namespaces : List QualName := []
  clsFwds    : List FlatClsFwd := []
  clsDefs    : List FlatClsDef := []
  tmplDefs   : List FlatTmplDef := []
  fns        : List FlatFn := []
  nextPos    : DeclPos := 0
  deriving Repr

mutual
def flattenDecl (ns : List String) (acc : FlatProgram) : Decl → FlatProgram
  | .ns name ds =>
    let qn : QualName := ⟨ns, name⟩
    let acc1 := { acc with namespaces := acc.namespaces ++ [qn] }
    flattenDecls (ns ++ [name]) acc1 ds
  | .clsFwd name =>
    { acc with
      clsFwds := acc.clsFwds ++ [⟨⟨ns, name⟩, acc.nextPos⟩]
      nextPos := acc.nextPos + 1 }
  | .clsDef name base members =>
    { acc with
      clsDefs := acc.clsDefs ++ [⟨⟨ns, name⟩, acc.nextPos, base, members⟩]
      nextPos := acc.nextPos + 1 }
  | .tmplDef tparams name base members =>
    { acc with
      tmplDefs := acc.tmplDefs ++ [⟨⟨ns, name⟩, acc.nextPos, tparams, base, members⟩]
      nextPos := acc.nextPos + 1 }
  | .fnDecl ret name params =>
    { acc with
      fns := acc.fns ++ [⟨ns, acc.nextPos, ret, name, params, none⟩]
      nextPos := acc.nextPos + 1 }
  | .fnDef ret name params body =>
    { acc with
      fns := acc.fns ++ [⟨ns, acc.nextPos, ret, name, params, some body⟩]
      nextPos := acc.nextPos + 1 }

def flattenDecls (ns : List String) (acc : FlatProgram) : List Decl → FlatProgram
  | [] => acc
  | d :: ds => flattenDecls ns (flattenDecl ns acc d) ds
end

/-- Flatten all declarations of `P` in preorder, assigning declaration positions. -/
def flattenProgram (p : Program) : FlatProgram :=
  flattenDecls [] {} p

/-- All types mentioned inside a member declaration (signature and body). -/
def Member.types : Member → List Ty
  | .field _ ty _ => [ty]
  | .method _ _ ret _ params _ body =>
    ret.ty :: params.map (·.pty.ty) ++ Cmd.typesList body
  | .ctor _ _ params body =>
    params.map (·.pty.ty) ++ Cmd.typesList body
  | .dtor _ _ _ body =>
    Cmd.typesList body

/-- All types mentioned in a class definition (base and members). -/
def FlatClsDef.types (c : FlatClsDef) : List Ty :=
  (match c.base with | some b => [b.toTy] | none => []) ++
  c.members.flatMap Member.types

/-- All types mentioned in a class template (base and members). -/
def FlatTmplDef.types (t : FlatTmplDef) : List Ty :=
  (match t.base with | some b => [b.toTy] | none => []) ++
  t.members.flatMap Member.types

/-- All types mentioned in a function declaration or definition. -/
def FlatFn.types (f : FlatFn) : List Ty :=
  f.ret :: f.params.map (·.pty.ty) ++
  (match f.body with | some b => Cmd.typesList b | none => [])

def dedup [BEq α] (xs : List α) : List α :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- Collect all template specializations `C<τ̄>` from a list of types. -/
def specsOfTypes (ts : List Ty) : List ClassKey :=
  dedup (ts.flatMap Ty.specializations)

/-- Maximum dependency chain length for `Inst(P)` (`.claude/bare-core-cpp.md`). -/
def maxInstDepth : Nat := 32

def findTemplate (fp : FlatProgram) (qn : QualName) : Option FlatTmplDef :=
  fp.tmplDefs.find? (·.qn == qn)

def expandOne (fp : FlatProgram) (s : ClassKey) : Option (List ClassKey) :=
  match findTemplate fp s.qn with
  | none => none
  | some tmpl =>
    if s.targs.length != tmpl.tparams.length then none
    else if !s.targs.all Ty.isConcrete then none
    else
      let θ := tmpl.tparams.zip s.targs
      let subTypes := tmpl.types.map (Ty.subst θ)
      some (specsOfTypes subTypes)

def foldVisit (f : List ClassKey → ClassKey → Option (List ClassKey)) :
    List ClassKey → List ClassKey → Option (List ClassKey)
  | visited, [] => some visited
  | visited, s :: ss =>
    match f visited s with
    | none => none
    | some visited' => foldVisit f visited' ss

/-- Depth-first traversal of the template dependency graph from `s`, rejecting
any simple dependency chain of length greater than `rem` while stopping cleanly
on cycles (`s ∈ path`). Structurally recursive on `rem` so the kernel reduces
it. -/
def visitSpec (fp : FlatProgram) : Nat → List ClassKey → List ClassKey → ClassKey → Option (List ClassKey)
  | 0, path, visited, s =>
    if path.contains s then some visited
    else
      match expandOne fp s with
      | none => none
      | some deps =>
        let visited' := if visited.contains s then visited else visited ++ [s]
        if deps.any (fun d => !path.contains d && d != s) then none
        else some visited'
  | rem + 1, path, visited, s =>
    if path.contains s then some visited
    else
      match expandOne fp s with
      | none => none
      | some deps =>
        let visited' := if visited.contains s then visited else visited ++ [s]
        let nextDeps := deps.filter fun d => !path.contains d && d != s
        foldVisit (visitSpec fp rem (s :: path)) visited' nextDeps

/-- `Inst(P)`: the least set of class template specializations mentioned outside
templates and closed under specialization declarations, with every dependency
chain started by a specialization having length at most 32. Returns `none` if
undefined. -/
def computeInst (p : Program) : Option (List ClassKey) :=
  let fp := flattenProgram p
  let seedTypes := fp.clsDefs.flatMap FlatClsDef.types ++ fp.fns.flatMap FlatFn.types
  let seeds := specsOfTypes seedTypes
  foldVisit (visitSpec fp maxInstDepth []) [] seeds

/-! ## Class table `𝒞(P)` -/

structure FieldInfo where
  vis  : Vis
  ty   : Ty
  name : String
  deriving Repr, BEq

structure MethodInfo where
  vis        : Vis
  isVirtual  : Bool
  ret        : ParamTy
  name       : MethodName
  params     : List Param
  isOverride : Bool
  body       : List Cmd
  deriving Repr

def MethodInfo.paramTys (m : MethodInfo) : List ParamTy :=
  m.params.map (·.pty)

structure CtorInfo where
  vis    : Vis
  params : List Param
  body   : List Cmd
  deriving Repr

def CtorInfo.paramTys (c : CtorInfo) : List ParamTy :=
  c.params.map (·.pty)

structure DtorInfo where
  vis       : Vis
  isVirtual : Bool
  body      : List Cmd
  deriving Repr

/-- An entry of the class table `𝒞(P)` for a concrete class or specialization. -/
structure ClassInfo where
  key    : ClassKey
  pos    : DeclPos
  base   : Option ClassKey
  tSubst : List (String × Ty)
  fields : List FieldInfo
  methods : List MethodInfo
  ctor   : Option CtorInfo
  dtor   : Option DtorInfo
  deriving Repr

/-- The class table `𝒞(P)`. -/
abbrev ClassTable := List ClassInfo

def buildClassInfo (key : ClassKey) (pos : DeclPos)
    (base : Option ClassKey) (θ : List (String × Ty)) (members : List Member) : ClassInfo :=
  let fields := members.filterMap fun
    | .field vis ty name => some ⟨vis, ty.subst θ, name⟩
    | _ => none
  let methods := members.filterMap fun
    | .method vis isV ret name params isO body =>
      some ⟨vis, isV, ret.subst θ, name, params.map (Param.subst θ), isO, body⟩
    | _ => none
  let ctor := members.findSome? fun
    | .ctor vis _ params body => some ⟨vis, params.map (Param.subst θ), body⟩
    | _ => none
  let dtor := members.findSome? fun
    | .dtor vis isV _ body => some ⟨vis, isV, body⟩
    | _ => none
  { key, pos, base := base.map (ClassKey.subst θ), tSubst := θ, fields, methods, ctor, dtor }

/-- Build `𝒞(P)` from `P` and its specializations `Inst(P)`. -/
def buildClassTable (p : Program) (insts : List ClassKey) : ClassTable :=
  let fp := flattenProgram p
  let plain := fp.clsDefs.map fun c =>
    buildClassInfo ⟨c.qn, []⟩ c.pos c.base [] c.members
  let specs := insts.filterMap fun s =>
    (findTemplate fp s.qn).map fun t =>
      buildClassInfo s t.pos t.base (t.tparams.zip s.targs) t.members
  plain ++ specs

def ClassTable.lookup (ct : ClassTable) (c : ClassKey) : Option ClassInfo :=
  ct.find? (·.key == c)

def chainAux (ct : ClassTable) : Nat → ClassKey → List ClassKey
  | 0, _ => []
  | fuel + 1, c =>
    match ct.lookup c with
    | none => []
    | some ci =>
      match ci.base with
      | none => [c]
      | some b => c :: chainAux ct fuel b

/-- `chain(C)`: `C` and its bases, up to the root. -/
def ClassTable.chain (ct : ClassTable) (c : ClassKey) : List ClassKey :=
  chainAux ct ct.length c

/-- Proper base classes of `C`, from direct base to root. -/
def ClassTable.bases (ct : ClassTable) (c : ClassKey) : List ClassKey :=
  (ct.chain c).drop 1

/-- Whether `C`'s inheritance chain terminates cleanly without a cycle. -/
def ClassTable.chainAcyclic (ct : ClassTable) (c : ClassKey) : Bool :=
  go ct.length [] c
where
  go : Nat → List ClassKey → ClassKey → Bool
    | 0, _, _ => false
    | fuel + 1, seen, cur =>
      if seen.contains cur then false
      else match ct.lookup cur with
        | none => false
        | some ci =>
          match ci.base with
          | none => true
          | some b => go fuel (cur :: seen) b

/-- `fields(C)`: every field of `chain(C)`, root base first, with its declaring
class. -/
def ClassTable.fields (ct : ClassTable) (c : ClassKey) : List (FieldInfo × ClassKey) :=
  (ct.chain c).reverse.flatMap fun k =>
    match ct.lookup k with
    | none => []
    | some ci => ci.fields.map fun f => (f, k)

/-- `init(C)`: zero-initialization values (`some v`) when `C` has no
user-provided constructor, and indeterminate (`none`, representing `⊥`)
otherwise (`[dcl.init]` ¶7, ¶8, ¶12). -/
def ClassTable.init (ct : ClassTable) (c : ClassKey) : List (String × Option InitVal) :=
  let zeroInit := match ct.lookup c with
    | some ci => ci.ctor.isNone
    | none => false
  (ct.fields c).map fun (f, _) =>
    (f.name, if zeroInit then f.ty.initVal? else none)

/-- `virt(C, m(ῡ))`: whether `m(ῡ)` is virtual in `C`, by its declaration or
by overriding a virtual method of a base (`[class.virtual]` ¶2). -/
def ClassTable.virt (ct : ClassTable) (c : ClassKey) (m : MethodName) (ps : List ParamTy) : Bool :=
  (ct.chain c).any fun k =>
    match ct.lookup k with
    | none => false
    | some ci => ci.methods.any fun md =>
        md.name == m && md.paramTys == ps && md.isVirtual

/-- `V(C, m(ῡ))`: the signature of the final overrider of `m(ῡ)` in `C`
(`[class.virtual]` ¶2). -/
def ClassTable.finalOverrider (ct : ClassTable) (c : ClassKey) (m : MethodName)
    (ps : List ParamTy) : Option Sig :=
  (ct.chain c).findSome? fun k =>
    match ct.lookup k with
    | none => none
    | some ci =>
      if ci.methods.any fun md => md.name == m && md.paramTys == ps then
        some (.method k m ps)
      else none

/-- `vdtor(C)`: whether the destructor of `C` is virtual, by its declaration
or by a virtual destructor of a base (`[class.dtor]` ¶10). -/
def ClassTable.vdtor (ct : ClassTable) (c : ClassKey) : Bool :=
  (ct.chain c).any fun k =>
    match ct.lookup k with
    | none => false
    | some ci => ci.dtor.any (·.isVirtual)

/-- The effective constructor of `C`, user-provided or implicit `public` default
constructor (`[class.ctor]` ¶4). -/
def ClassTable.effectiveCtor (ct : ClassTable) (c : ClassKey) : Option CtorInfo :=
  (ct.lookup c).map fun ci =>
    ci.ctor.getD ⟨.pub, [], []⟩

/-- The effective destructor of `C`, user-provided or implicit `public`
destructor (`[class.dtor]` ¶4). -/
def ClassTable.effectiveDtor (ct : ClassTable) (c : ClassKey) : Option DtorInfo :=
  (ct.lookup c).map fun ci =>
    ci.dtor.getD ⟨.pub, false, []⟩

/-- Result of `[class.member.lookup]` for an identifier name in a class chain. -/
inductive MemberHit where
  | field (owner : ClassKey) (info : FieldInfo)
  | methods (owner : ClassKey) (overloads : List MethodInfo)
  deriving Repr

/-- `[class.member.lookup]`: stops at the first class of `chain(C)` that
declares a field or method with identifier `name`. -/
def ClassTable.memberLookup (ct : ClassTable) (c : ClassKey) (name : String) : Option MemberHit :=
  (ct.chain c).findSome? fun k =>
    match ct.lookup k with
    | none => none
    | some ci =>
      match ci.fields.find? (·.name == name) with
      | some f => some (.field k f)
      | none =>
        let ms := ci.methods.filter (·.name == .ident name)
        if ms.isEmpty then none else some (.methods k ms)

/-- `[class.member.lookup]` for an operator member (`operator⊕` or `operator[]`). -/
def ClassTable.opLookup (ct : ClassTable) (c : ClassKey) (m : MethodName) :
    Option (ClassKey × List MethodInfo) :=
  (ct.chain c).findSome? fun k =>
    match ct.lookup k with
    | none => none
    | some ci =>
      let ms := ci.methods.filter (·.name == m)
      if ms.isEmpty then none else some (k, ms)

/-- `complete(κ, pos, C?)`: holds when the definition of `κ` (or of its
template) precedes `pos` in `P`, or when `C?` is a specialization of the same
class or template (`curCls.map (·.qn) == some c.qn`). -/
def ClassTable.complete (ct : ClassTable) (c : ClassKey) (pos : DeclPos)
    (curCls : Option ClassKey) : Bool :=
  match ct.lookup c with
  | none => false
  | some ci => ci.pos < pos || curCls.map (·.qn) == some c.qn

/-! ## Function table `Φ(P)` -/

/-- An entry of `Φ(P)`. -/
structure FunEntry where
  sig          : Sig
  params       : List Param
  ret          : ParamTy
  body         : List Cmd
  pos          : DeclPos
  ownerCls     : Option ClassKey
  tSubst       : List (String × Ty)
  isCtorOrDtor : Bool
  deriving Repr

/-- The function table `Φ(P)`. -/
abbrev FunTable := List FunEntry

/-- Build `Φ(P)` from `P` and `𝒞(P)`. -/
def buildFunTable (p : Program) (ct : ClassTable) : FunTable :=
  let fp := flattenProgram p
  let topFns := fp.fns.filterMap fun f =>
    f.body.map fun body =>
      let sig := Sig.fn f.name (f.params.map (·.pty))
      ⟨sig, f.params, ⟨f.ret, false⟩, body, f.pos, none, [], false⟩
  let classFns := ct.flatMap fun ci =>
    let ms := ci.methods.map fun m =>
      let sig := Sig.method ci.key m.name m.paramTys
      ⟨sig, m.params, m.ret, m.body, ci.pos, some ci.key, ci.tSubst, false⟩
    let ctor := ci.ctor.getD ⟨.pub, [], []⟩
    let ctorEntry : FunEntry :=
      ⟨.ctor ci.key ctor.paramTys, ctor.params, ⟨.void, false⟩, ctor.body,
       ci.pos, some ci.key, ci.tSubst, true⟩
    let dtor := ci.dtor.getD ⟨.pub, false, []⟩
    let dtorEntry : FunEntry :=
      ⟨.dtor ci.key, [], ⟨.void, false⟩, dtor.body,
       ci.pos, some ci.key, ci.tSubst, true⟩
    ms ++ [ctorEntry, dtorEntry]
  topFns ++ classFns

def FunTable.lookup (φ : FunTable) (sig : Sig) : Option FunEntry :=
  φ.find? (·.sig == sig)

/-- `labels(P)`: the list of pairs `(F, ι)` for every label `ι` occurring in
the body of `F ∈ dom Φ(P)`. -/
def labelsOf (φ : FunTable) : List (Sig × Label) :=
  φ.flatMap fun e => (Cmd.labelsList e.body).map fun ι => (e.sig, ι)

end CoreCpp.Bare
