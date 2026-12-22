import CoreCpp.Transform
import CoreCpp.Bare.Eval
import CoreCpp.Bare.TraceAdmissible

/-!
# Source-form tracing evaluator and board-style derivation renderer

Executes a checked Bare Core C++ program alongside its `Transform.OriginTable`
and produces a board-style big-step derivation in **surface Core C++ source
form**:

* Every desugared surface form (`if` without `else`, `for`, `e->g`, `e->m(ē)`,
  implicit member field `g`, implicit member call `m(ē)`) is collapsed into its
  admissible source-level rule proved in `CoreCpp.Bare.TraceAdmissible`.
* Every expression, command, type, signature, and store tag prints in source
  form (using recorded `writtenTy` origins and omitting synthetic leading `::`
  from Bare qualified names).
* The derivation is rendered as on a blackboard: premises above an inference
  line, conclusion beneath, rule name on the right, legend for `ρᵢ`, `σⱼ`, and
  long subjects, factoring subtrees wider than 100 columns as `𝒟ₖ`.
-/

namespace CoreCpp.Bare.Trace

open CoreCpp.Bare
open CoreCpp.Bare.Dynamic
open CoreCpp.Bare.Eval
open CoreCpp.Transform

/-! ## `Sig → BodyKey` alignment -/

/-- Map every function, method, constructor, and destructor signature in `Φ(P)`
to its `Transform.BodyKey`, matching `buildFunTable` and `Transform.transformWithOrigins`.
All specializations of a class template share `ci.pos` and `ci.methods.zipIdx`. -/
def buildBodyKeyMap (p : Bare.Program) (ct : ClassTable) : List (Sig × BodyKey) :=
  let fp := flattenProgram p
  let topEntries := fp.fns.filterMap fun f =>
    f.body.map fun _ =>
      (Sig.fn f.name (f.params.map (·.pty)), BodyKey.fn f.pos)
  let clsEntries := ct.flatMap fun ci =>
    let ms := ci.methods.zipIdx.map fun (m, idx) =>
      (Sig.method ci.key m.name m.paramTys, BodyKey.method ci.pos idx)
    let ctor := ci.ctor.getD ⟨.pub, [], []⟩
    ms ++ [(Sig.ctor ci.key ctor.paramTys, BodyKey.ctor ci.pos),
           (Sig.dtor ci.key, BodyKey.dtor ci.pos)]
  topEntries ++ clsEntries

def lookupBodyKey (bkm : List (Sig × BodyKey)) (sig : Sig) : BodyKey :=
  ((bkm.find? (·.1 == sig)).map (·.2)).getD (.fn 0)

def lookupOrigin (ot : OriginTable) (bk : BodyKey) (path : AstPath) : Option Origin :=
  (ot.find? (fun e => e.1.1 == bk && e.1.2 == path)).map (·.2)

/-! ## Clean recursive source-form formatting (no synthetic leading `::`) -/

def fmtQualName (qn : Bare.QualName) : String :=
  "::".intercalate (qn.ns ++ [qn.name])

mutual
partial def fmtTy : Bare.Ty → String
  | .int => "int"
  | .bool => "bool"
  | .void => "void"
  | .nullT => "nullptr_t"
  | .tparam t => t
  | .ptr t => s!"{fmtTy t}*"
  | .cls qn [] => fmtQualName qn
  | .cls qn ts => s!"{fmtQualName qn}<{", ".intercalate (ts.map fmtTy)}>"
end

def fmtClassKey (k : Bare.ClassKey) : String :=
  fmtTy k.toTy

def fmtParamTy (p : Bare.ParamTy) : String :=
  if p.byRef then s!"{fmtTy p.ty}&" else fmtTy p.ty

def fmtUnOp : UnOp → String
  | .neg => "-"
  | .not => "!"

def fmtBinOp : BinOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%"
  | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="
  | .eq => "==" | .ne => "!="

def binOpPrec : BinOp → Nat
  | .eq | .ne => 3
  | .lt | .le | .gt | .ge => 4
  | .add | .sub => 5
  | .mul | .div | .mod => 6

def fmtMethodName : MethodName → String
  | .ident s => s
  | .op b => s!"operator{fmtBinOp b}"
  | .index => "operator[]"

def fmtSig : Sig → String
  | .fn f ps => s!"{f}({", ".intercalate (ps.map fmtParamTy)})"
  | .method c m ps => s!"{fmtClassKey c}::{fmtMethodName m}({", ".intercalate (ps.map fmtParamTy)})"
  | .ctor c ps => s!"{fmtClassKey c}::{c.qn.name}({", ".intercalate (ps.map fmtParamTy)})"
  | .dtor c => s!"{fmtClassKey c}::~{c.qn.name}()"

partial def fmtSrcTy : CoreCpp.Ty → String
  | .int => "int"
  | .bool => "bool"
  | .void => "void"
  | .ptr t => s!"{fmtSrcTy t}*"
  | .cls qual name targs =>
    let base := match qual with
      | .unqual => name
      | .rel [] => name
      | .rel ns => "::".intercalate (ns ++ [name])
      | .global [] => s!"::{name}"
      | .global ns => "::" ++ "::".intercalate (ns ++ [name])
    match targs with
    | none => base
    | some ts => s!"{base}<{", ".intercalate (ts.map fmtSrcTy)}>"

private def subDigits : Array Char := #['₀','₁','₂','₃','₄','₅','₆','₇','₈','₉']

private def sub (n : Nat) : String :=
  (toString n).map fun c => subDigits[c.toNat - '0'.toNat]!

def fmtLoc (ℓ : Loc) : String := s!"ℓ{sub ℓ}"

def fmtVal : Val → String
  | .int n => toString n
  | .bool b => if b then "true" else "false"
  | .unit => "unit"
  | .null => "nullptr"
  | .ptr ℓ => fmtLoc ℓ

def fmtResult : Result → String
  | .val v => fmtVal v
  | .lval ℓ => s!"lval {fmtLoc ℓ}"

def fmtOutcome : Outcome → String
  | .res r => fmtResult r
  | .err ε => s!"err({reprStr ε})"

def fmtArgsOutcome : ArgsOutcome → String
  | .ok rs => s!"[{", ".intercalate (rs.map fmtResult)}]"
  | .err ε => s!"err({reprStr ε})"

def fmtCtrl : Ctrl → String
  | .normal => "normal"
  | .ret r => s!"ret {fmtResult r}"
  | .err ε => s!"err({reprStr ε})"

def fmtPhase : Phase → String
  | .constructing => "ctor"
  | .live => "live"
  | .destroying => "dtor"

def fmtStoredVal : StoredVal → String
  | .val v => fmtVal v
  | .uninit => "uninit"
  | .obj d0 d ph fs =>
    let flds := ", ".intercalate (fs.map fun (g, ℓ) => s!"{g} ↦ {fmtLoc ℓ}")
    let hdr := if ph == .live && d0 == d then fmtClassKey d0
               else s!"{fmtClassKey d0}/{fmtClassKey d}({fmtPhase ph})"
    s!"{hdr}\{{flds}}"
  | .arr elems =>
    s!"[{", ".intercalate (elems.toList.map fmtLoc)}]"

def fmtEnv (ρ : Env) : String :=
  let xs := ρ.vars.reverse.map fun (x, ℓ) => s!"{x} ↦ {fmtLoc ℓ}"
  let all := match ρ.thisLoc with
    | none => xs
    | some ℓ => xs ++ [s!"this ↦ {fmtLoc ℓ}"]
  "[" ++ ", ".intercalate all ++ "]"

def fmtStore (σ : Store) : String :=
  let entries := (List.range σ.size).filterMap fun i =>
    match σ[i]? with
    | some (some sv) => some s!"{fmtLoc i} ↦ {fmtStoredVal sv}"
    | _ => none
  "{" ++ ", ".intercalate entries ++ "}"

private def stripSemi (s : String) : String :=
  if s.endsWith ";" then String.ofList s.toList.dropLast else s

private def exprPrec (ot : OriginTable) (bk : BodyKey) (path : AstPath) : Bare.Expr → Nat
  | .cond .. => 0
  | .or .. => 1
  | .and .. => 2
  | .binop op .. => binOpPrec op
  | .unop .. => 7
  | .deref .. => 7
  | .field .. => 8
  | .methodCall .. => 8
  | _ =>
    let _ := (ot, bk, path)
    8

mutual

/-- Recursively print a Bare expression in surface Core C++ source form using
`(ot, bk, path)`. -/
partial def printSourceExpr (ot : OriginTable) (bk : BodyKey) (path : AstPath)
    (e : Bare.Expr) : String :=
  let paren (p : Nat) (subPath : AstPath) (subE : Bare.Expr) : String :=
    let s := printSourceExpr ot bk subPath subE
    if exprPrec ot bk subPath subE < p then s!"({s})" else s
  match e with
  | .intLit z => toString z
  | .boolLit b => if b then "true" else "false"
  | .nullptr => "nullptr"
  | .var x => x
  | .this => "this"
  | .unop op e₁ => s!"{fmtUnOp op}{paren 7 (path ++ [0]) e₁}"
  | .binop op l r _ =>
    let p := binOpPrec op
    s!"{paren p (path ++ [0]) l} {fmtBinOp op} {paren (p + 1) (path ++ [1]) r}"
  | .and l r => s!"{paren 2 (path ++ [0]) l} && {paren 3 (path ++ [1]) r}"
  | .or l r => s!"{paren 1 (path ++ [0]) l} || {paren 2 (path ++ [1]) r}"
  | .cond c t eBranch _ =>
    s!"{paren 1 (path ++ [0]) c} ? {paren 1 (path ++ [1]) t} : {paren 0 (path ++ [2]) eBranch}"
  | .call f args _ =>
    let as := (args.zipIdx).map fun (a, i) => printSourceExpr ot bk (path ++ [i]) a
    s!"{f}({", ".intercalate as})"
  | .field (.deref .this) g =>
    match lookupOrigin ot bk path with
    | some .memberField => g
    | some .arrowField => s!"this->{g}"
    | _ => s!"(*this).{g}"
  | .field (.deref inner) g =>
    match lookupOrigin ot bk path with
    | some .arrowField => s!"{paren 8 (path ++ [0, 0]) inner}->{g}"
    | _ => s!"{paren 8 (path ++ [0]) (.deref inner)}.{g}"
  | .field recv g =>
    s!"{paren 8 (path ++ [0]) recv}.{g}"
  | .methodCall (.deref .this) m args _ =>
    let as := (args.zipIdx).map fun (a, i) => printSourceExpr ot bk (path ++ [1 + i]) a
    match lookupOrigin ot bk path with
    | some .memberCall => s!"{m}({", ".intercalate as})"
    | some .arrowCall => s!"this->{m}({", ".intercalate as})"
    | _ => s!"(*this).{m}({", ".intercalate as})"
  | .methodCall (.deref inner) m args _ =>
    let as := (args.zipIdx).map fun (a, i) => printSourceExpr ot bk (path ++ [1 + i]) a
    match lookupOrigin ot bk path with
    | some .arrowCall => s!"{paren 8 (path ++ [0, 0]) inner}->{m}({", ".intercalate as})"
    | _ => s!"{paren 8 (path ++ [0]) (.deref inner)}.{m}({", ".intercalate as})"
  | .methodCall recv m args _ =>
    let as := (args.zipIdx).map fun (a, i) => printSourceExpr ot bk (path ++ [1 + i]) a
    s!"{paren 8 (path ++ [0]) recv}.{m}({", ".intercalate as})"
  | .deref e₁ => s!"*{paren 7 (path ++ [0]) e₁}"
  | .index e₁ e₂ _ =>
    s!"{paren 8 (path ++ [0]) e₁}[{printSourceExpr ot bk (path ++ [1]) e₂}]"
  | .newObj ty args _ =>
    let tyStr := match lookupOrigin ot bk path with
      | some (.writtenTy st) => fmtSrcTy st
      | _ => fmtTy ty
    let as := (args.zipIdx).map fun (a, i) => printSourceExpr ot bk (path ++ [i]) a
    s!"new {tyStr}({", ".intercalate as})"
  | .newArr ty size _ =>
    let tyStr := match lookupOrigin ot bk path with
      | some (.writtenTy st) => fmtSrcTy st
      | _ => fmtTy ty
    s!"new {tyStr}[{printSourceExpr ot bk (path ++ [0]) size}]()"

partial def printSourceCmds (ot : OriginTable) (bk : BodyKey) (parentPath : AstPath)
    (cs : List Bare.Cmd) : String :=
  " ".intercalate ((cs.zipIdx).map fun (c, i) => printSourceCmd ot bk (parentPath ++ [i]) c)

/-- Recursively print a Bare command in surface Core C++ source form using
`(ot, bk, path)`. -/
partial def printSourceCmd (ot : OriginTable) (bk : BodyKey) (path : AstPath)
    (c : Bare.Cmd) : String :=
  match c with
  | .block [init, .while cond [.block body, step]] =>
    match lookupOrigin ot bk path with
    | some .forOuter =>
      let initStr := stripSemi (printSourceCmd ot bk (path ++ [0]) init)
      let condStr := printSourceExpr ot bk (path ++ [1, 0]) cond
      let stepStr := stripSemi (printSourceCmd ot bk (path ++ [1, 1, 1]) step)
      let bodyStr := printSourceCmds ot bk (path ++ [1, 1, 0]) body
      s!"for ({initStr}; {condStr}; {stepStr}) \{ {bodyStr} }"
    | _ => s!"\{ {printSourceCmds ot bk path [init, .while cond [.block body, step]]} }"
  | .block cs =>
    s!"\{ {printSourceCmds ot bk path cs} }"
  | .ite cond t [] =>
    let cStr := printSourceExpr ot bk (path ++ [0]) cond
    let tStr := printSourceCmds ot bk (path ++ [1]) t
    match lookupOrigin ot bk path with
    | some .ifNoElse => s!"if ({cStr}) \{ {tStr} }"
    | _ => s!"if ({cStr}) \{ {tStr} } else \{ }"
  | .ite cond t eBranch =>
    let cStr := printSourceExpr ot bk (path ++ [0]) cond
    let tStr := printSourceCmds ot bk (path ++ [1]) t
    let eStr := printSourceCmds ot bk (path ++ [2]) eBranch
    s!"if ({cStr}) \{ {tStr} } else \{ {eStr} }"
  | .while cond [.block body, step] =>
    match lookupOrigin ot bk path with
    | some .forWhile =>
      let condStr := printSourceExpr ot bk (path ++ [0]) cond
      let stepStr := stripSemi (printSourceCmd ot bk (path ++ [1, 1]) step)
      let bodyStr := printSourceCmds ot bk (path ++ [1, 0]) body
      s!"for (; {condStr}; {stepStr}) \{ {bodyStr} }"
    | _ =>
      let cStr := printSourceExpr ot bk (path ++ [0]) cond
      let bStr := printSourceCmds ot bk (path ++ [1]) [.block body, step]
      s!"while ({cStr}) \{ {bStr} }"
  | .while cond body =>
    let cStr := printSourceExpr ot bk (path ++ [0]) cond
    let bStr := printSourceCmds ot bk (path ++ [1]) body
    s!"while ({cStr}) \{ {bStr} }"
  | .retVoid => "return;"
  | .ret e => s!"return {printSourceExpr ot bk (path ++ [0]) e};"
  | .decl ty x e =>
    let tyStr := match lookupOrigin ot bk path with
      | some (.writtenTy st) => fmtSrcTy st
      | _ => fmtTy ty
    s!"{tyStr} {x} = {printSourceExpr ot bk (path ++ [0]) e};"
  | .declRef ty x e =>
    let tyStr := match lookupOrigin ot bk path with
      | some (.writtenTy st) => fmtSrcTy st
      | _ => fmtTy ty
    s!"{tyStr}& {x} = {printSourceExpr ot bk (path ++ [0]) e};"
  | .declAuto x e =>
    s!"auto {x} = {printSourceExpr ot bk (path ++ [0]) e};"
  | .assign lhs rhs =>
    s!"{printSourceExpr ot bk (path ++ [0]) lhs} = {printSourceExpr ot bk (path ++ [1]) rhs};"
  | .exprStmt e => s!"{printSourceExpr ot bk (path ++ [0]) e};"
  | .delete e _ => s!"delete {printSourceExpr ot bk (path ++ [0]) e};"
  | .deleteArr e => s!"delete[] {printSourceExpr ot bk (path ++ [0]) e};"

end

/-! ## Derivation tree and tracing evaluator -/

/-- One node in the source-form big-step derivation tree. -/
structure TraceNode where
  rule      : String
  env?      : Option String
  storeIn   : String
  subject   : String
  kind      : String
  arrow     : String
  outHead   : String
  envOut?   : Option String
  storeOut? : Option String
  kids      : List TraceNode
  deriving Repr, Inhabited

local instance {α : Type} : Inhabited (EvalRes α) := ⟨.outOfFuel⟩

/-- Result of tracing a whole program. -/
inductive TraceProgRes where
  | ok (o : Outcome) (tree : TraceNode)
  | staticError (msg : String)
  | outOfFuel
  | stuck (msg : String)

private def mkExprNode (rule : String) (ρ : Env) (σ : Store) (subj : String)
    (o : Outcome) (σ' : Store) (kids : List TraceNode) : TraceNode :=
  { rule, env? := some (fmtEnv ρ), storeIn := fmtStore σ, subject := subj,
    kind := "e", arrow := "⇒", outHead := fmtOutcome o,
    envOut? := none, storeOut? := some (fmtStore σ'), kids }

private def mkCmdNode (rule : String) (ρ : Env) (σ : Store) (subj : String)
    (ctrl : Ctrl) (ρ' : Env) (σ' : Store) (kids : List TraceNode) : TraceNode :=
  { rule, env? := some (fmtEnv ρ), storeIn := fmtStore σ, subject := subj,
    kind := "c", arrow := "⇒", outHead := fmtCtrl ctrl,
    envOut? := some (fmtEnv ρ'), storeOut? := some (fmtStore σ'), kids }

private def mkCmdsNode (rule : String) (ρ : Env) (σ : Store) (subj : String)
    (ctrl : Ctrl) (ρ' : Env) (σ' : Store) (kids : List TraceNode) : TraceNode :=
  { rule, env? := some (fmtEnv ρ), storeIn := fmtStore σ, subject := subj,
    kind := "c", arrow := "⇒*", outHead := fmtCtrl ctrl,
    envOut? := some (fmtEnv ρ'), storeOut? := some (fmtStore σ'), kids }

private def mkInvokeNode (rule : String) (σ : Store) (subj : String)
    (o : Outcome) (σ' : Store) (kids : List TraceNode) : TraceNode :=
  { rule, env? := none, storeIn := fmtStore σ, subject := subj,
    kind := "f", arrow := "⇒", outHead := fmtOutcome o,
    envOut? := none, storeOut? := some (fmtStore σ'), kids }

private structure TraceEnv where
  ct  : ClassTable
  φ   : FunTable
  Δ   : Delta
  ot  : OriginTable
  bkm : List (Sig × BodyKey)

mutual

partial def traceExpr (te : TraceEnv) (fuel : Nat) (entry : FunEntry) (bk : BodyKey)
    (ρ : Env) (σ : Store) (path : AstPath) (e : Bare.Expr) :
    EvalRes (Outcome × Store × TraceNode) :=
  let subj := printSourceExpr te.ot bk path e
  let orig := lookupOrigin te.ot bk path
  match e with
  | .intLit z =>
    let o := Outcome.res (.val (.int (Int.ofNat z)))
    .done (o, σ, mkExprNode "Int" ρ σ subj o σ [])
  | .boolLit b =>
    let o := Outcome.res (.val (.bool b))
    .done (o, σ, mkExprNode "Bool" ρ σ subj o σ [])
  | .nullptr =>
    let o := Outcome.res (.val .null)
    .done (o, σ, mkExprNode "Null" ρ σ subj o σ [])
  | .var x =>
    match ρ.lookup x with
    | some ℓ =>
      let o := Outcome.res (.lval ℓ)
      .done (o, σ, mkExprNode "Var" ρ σ subj o σ [])
    | none => .stuck s!"unbound variable '{x}'"
  | .this =>
    match ρ.thisLoc with
    | none => .stuck "'this' unbound"
    | some ℓ =>
      match rd σ (.lval ℓ) with
      | .ok v =>
        let o := Outcome.res (.val v)
        .done (o, σ, mkExprNode "This" ρ σ subj o σ [])
      | .err ε =>
        let o := Outcome.err ε
        .done (o, σ, mkExprNode "This-Err" ρ σ subj o σ [])
      | .stuck => .stuck "'this' cell does not hold a value"
  | .unop op e₁ =>
    match traceExpr te fuel entry bk ρ σ (path ++ [0]) e₁ with
    | .outOfFuel => .outOfFuel
    | .stuck m => .stuck m
    | .done (.err ε, σ₁, k₁) =>
      .done (.err ε, σ₁, mkExprNode "UnOp-Err" ρ σ subj (.err ε) σ₁ [k₁])
    | .done (.res r, σ₁, k₁) =>
      match rd σ₁ r with
      | .err ε => .done (.err ε, σ₁, mkExprNode "UnOp-Err" ρ σ subj (.err ε) σ₁ [k₁])
      | .stuck => .stuck "rd failed on unary operand"
      | .ok v =>
        match evalUnOp op v with
        | .ok v' =>
          let o := Outcome.res (.val v')
          .done (o, σ₁, mkExprNode "UnOp" ρ σ subj o σ₁ [k₁])
        | .err ε => .done (.err ε, σ₁, mkExprNode "UnOp-Err" ρ σ subj (.err ε) σ₁ [k₁])
        | .stuck => .stuck "type mismatch in unary operator"
  | .binop _ e₁ e₂ ι =>
    match te.Δ (entry.sig, ι) with
    | some (.builtinOp op') =>
      match traceExpr te fuel entry bk ρ σ (path ++ [0]) e₁ with
      | .outOfFuel => .outOfFuel
      | .stuck m => .stuck m
      | .done (.err ε, σ₁, k₁) =>
        .done (.err ε, σ₁, mkExprNode "BinOp-Err" ρ σ subj (.err ε) σ₁ [k₁])
      | .done (.res r₁, σ₁, k₁) =>
        match rd σ₁ r₁ with
        | .err ε => .done (.err ε, σ₁, mkExprNode "BinOp-Err" ρ σ subj (.err ε) σ₁ [k₁])
        | .stuck => .stuck "rd failed on left operand of binary operator"
        | .ok v₁ =>
          match traceExpr te fuel entry bk ρ σ₁ (path ++ [1]) e₂ with
          | .outOfFuel => .outOfFuel
          | .stuck m => .stuck m
          | .done (.err ε, σ₂, k₂) =>
            .done (.err ε, σ₂, mkExprNode "BinOp-Err" ρ σ subj (.err ε) σ₂ [k₁, k₂])
          | .done (.res r₂, σ₂, k₂) =>
            match rd σ₂ r₂ with
            | .err ε => .done (.err ε, σ₂, mkExprNode "BinOp-Err" ρ σ subj (.err ε) σ₂ [k₁, k₂])
            | .stuck => .stuck "rd failed on right operand of binary operator"
            | .ok v₂ =>
              match evalBinOp op' v₁ v₂ with
              | .ok v =>
                let o := Outcome.res (.val v)
                .done (o, σ₂, mkExprNode "BinOp" ρ σ subj o σ₂ [k₁, k₂])
              | .err ε =>
                .done (.err ε, σ₂, mkExprNode "BinOp-Err" ρ σ subj (.err ε) σ₂ [k₁, k₂])
              | .stuck => .stuck "type mismatch in binary operator"
    | some (.opMember (.method S (.op op') ps)) =>
      match te.φ.lookup (.method S (.op op') ps) with
      | some fe =>
        match fe.params with
        | [p] =>
          match traceExpr te fuel entry bk ρ σ (path ++ [0]) e₁ with
          | .outOfFuel => .outOfFuel
          | .stuck m => .stuck m
          | .done (.err ε, σ₀, k₁) =>
            .done (.err ε, σ₀, mkExprNode "OpMember-Err" ρ σ subj (.err ε) σ₀ [k₁])
          | .done (.res (.val _), _, _) => .stuck "operator member receiver is not an lvalue"
          | .done (.res (.lval ℓ), σ₀, k₁) =>
            match traceExpr te fuel entry bk ρ σ₀ (path ++ [1]) e₂ with
            | .outOfFuel => .outOfFuel
            | .stuck m => .stuck m
            | .done (.err ε, σ₁, k₂) =>
              .done (.err ε, σ₁, mkExprNode "OpMember-Err" ρ σ subj (.err ε) σ₁ [k₁, k₂])
            | .done (.res r₂, σ₁, k₂) =>
              match adaptArg σ₁ p.pty.byRef r₂ with
              | .err ε =>
                .done (.err ε, σ₁, mkExprNode "OpMember-Err" ρ σ subj (.err ε) σ₁ [k₁, k₂])
              | .stuck => .stuck "adaptArg failed on operator member"
              | .ok a =>
                match Store.lookup σ₁ ℓ with
                | some (.obj _ D _ _) =>
                  if S ∈ te.ct.chain D then
                    match traceInvoke te fuel (.method S (.op op') ps) (some ℓ) [a] σ₁ with
                    | .outOfFuel => .outOfFuel
                    | .stuck m => .stuck m
                    | .done (o, σ₂, ki) =>
                      let rname := match o with | .res _ => "OpMember" | .err _ => "OpMember-Err"
                      .done (o, σ₂, mkExprNode rname ρ σ subj o σ₂ [k₁, k₂, ki])
                  else
                    .done (.err .cdtorAccess, σ₁, mkExprNode "OpMember-Err" ρ σ subj (.err .cdtorAccess) σ₁ [k₁, k₂])
                | _ =>
                  .done (.err .notLiveObj, σ₁, mkExprNode "OpMember-Err" ρ σ subj (.err .notLiveObj) σ₁ [k₁, k₂])
        | _ => .stuck "operator member does not take exactly 1 parameter"
      | none => .stuck "unresolved operator member in fun table"
    | _ => .stuck "missing or invalid Δ entry for binop"
  | .and e₁ e₂ =>
    match traceExpr te fuel entry bk ρ σ (path ++ [0]) e₁ with
    | .outOfFuel => .outOfFuel
    | .stuck m => .stuck m
    | .done (.err ε, σ₁, k₁) =>
      .done (.err ε, σ₁, mkExprNode "And-Err" ρ σ subj (.err ε) σ₁ [k₁])
    | .done (.res r₁, σ₁, k₁) =>
      match rd σ₁ r₁ with
      | .err ε => .done (.err ε, σ₁, mkExprNode "And-Err" ρ σ subj (.err ε) σ₁ [k₁])
      | .stuck => .stuck "rd failed on && left operand"
      | .ok (.bool false) =>
        let o := Outcome.res (.val (.bool false))
        .done (o, σ₁, mkExprNode "And-False" ρ σ subj o σ₁ [k₁])
      | .ok (.bool true) =>
        match traceExpr te fuel entry bk ρ σ₁ (path ++ [1]) e₂ with
        | .outOfFuel => .outOfFuel
        | .stuck m => .stuck m
        | .done (.err ε, σ₂, k₂) =>
          .done (.err ε, σ₂, mkExprNode "And-Err" ρ σ subj (.err ε) σ₂ [k₁, k₂])
        | .done (.res r₂, σ₂, k₂) =>
          match rd σ₂ r₂ with
          | .err ε => .done (.err ε, σ₂, mkExprNode "And-Err" ρ σ subj (.err ε) σ₂ [k₁, k₂])
          | .stuck => .stuck "rd failed on && right operand"
          | .ok (.bool b₂) =>
            let o := Outcome.res (.val (.bool b₂))
            .done (o, σ₂, mkExprNode "And-True" ρ σ subj o σ₂ [k₁, k₂])
          | .ok _ => .stuck "non-bool right operand in &&"
      | .ok _ => .stuck "non-bool left operand in &&"
  | .or e₁ e₂ =>
    match traceExpr te fuel entry bk ρ σ (path ++ [0]) e₁ with
    | .outOfFuel => .outOfFuel
    | .stuck m => .stuck m
    | .done (.err ε, σ₁, k₁) =>
      .done (.err ε, σ₁, mkExprNode "Or-Err" ρ σ subj (.err ε) σ₁ [k₁])
    | .done (.res r₁, σ₁, k₁) =>
      match rd σ₁ r₁ with
      | .err ε => .done (.err ε, σ₁, mkExprNode "Or-Err" ρ σ subj (.err ε) σ₁ [k₁])
      | .stuck => .stuck "rd failed on || left operand"
      | .ok (.bool true) =>
        let o := Outcome.res (.val (.bool true))
        .done (o, σ₁, mkExprNode "Or-True" ρ σ subj o σ₁ [k₁])
      | .ok (.bool false) =>
        match traceExpr te fuel entry bk ρ σ₁ (path ++ [1]) e₂ with
        | .outOfFuel => .outOfFuel
        | .stuck m => .stuck m
        | .done (.err ε, σ₂, k₂) =>
          .done (.err ε, σ₂, mkExprNode "Or-Err" ρ σ subj (.err ε) σ₂ [k₁, k₂])
        | .done (.res r₂, σ₂, k₂) =>
          match rd σ₂ r₂ with
          | .err ε => .done (.err ε, σ₂, mkExprNode "Or-Err" ρ σ subj (.err ε) σ₂ [k₁, k₂])
          | .stuck => .stuck "rd failed on || right operand"
          | .ok (.bool b₂) =>
            let o := Outcome.res (.val (.bool b₂))
            .done (o, σ₂, mkExprNode "Or-False" ρ σ subj o σ₂ [k₁, k₂])
          | .ok _ => .stuck "non-bool right operand in ||"
      | .ok _ => .stuck "non-bool left operand in ||"
  | .cond c t eBranch ι =>
    match traceExpr te fuel entry bk ρ σ (path ++ [0]) c with
    | .outOfFuel => .outOfFuel
    | .stuck m => .stuck m
    | .done (.err ε, σ₁, kc) =>
      .done (.err ε, σ₁, mkExprNode "Cond-Err" ρ σ subj (.err ε) σ₁ [kc])
    | .done (.res rc, σ₁, kc) =>
      match rd σ₁ rc with
      | .err ε => .done (.err ε, σ₁, mkExprNode "Cond-Err" ρ σ subj (.err ε) σ₁ [kc])
      | .stuck => .stuck "rd failed on conditional condition"
      | .ok (.bool b) =>
        let (br, brPath, rBase) := if b then (t, path ++ [1], "Cond-True") else (eBranch, path ++ [2], "Cond-False")
        match traceExpr te fuel entry bk ρ σ₁ brPath br with
        | .outOfFuel => .outOfFuel
        | .stuck m => .stuck m
        | .done (.err ε, σ₂, kb) =>
          .done (.err ε, σ₂, mkExprNode "Cond-Err" ρ σ subj (.err ε) σ₂ [kc, kb])
        | .done (.res r, σ₂, kb) =>
          match te.Δ (entry.sig, ι) with
          | some (.condCat .lv) =>
            .done (.res r, σ₂, mkExprNode rBase ρ σ subj (.res r) σ₂ [kc, kb])
          | some (.condCat .pr) =>
            match rd σ₂ r with
            | .ok v =>
              let o := Outcome.res (.val v)
              .done (o, σ₂, mkExprNode rBase ρ σ subj o σ₂ [kc, kb])
            | .err ε =>
              .done (.err ε, σ₂, mkExprNode "Cond-Err" ρ σ subj (.err ε) σ₂ [kc, kb])
            | .stuck => .stuck "rd failed on prvalue conditional branch"
          | _ => .stuck "missing Δ condCat entry"
      | .ok _ => .stuck "non-bool condition in ?:"
  | .call _ es ι =>
    match te.Δ (entry.sig, ι) with
    | some (.fnCall sig) =>
      match te.φ.lookup sig with
      | some fe =>
        match traceArgs te fuel entry bk ρ σ path 0 es fe.params with
        | .outOfFuel => .outOfFuel
        | .stuck m => .stuck m
        | .done (.err ε, σ₁, kargs) =>
          .done (.err ε, σ₁, mkExprNode "Call-Err" ρ σ subj (.err ε) σ₁ kargs)
        | .done (.ok args, σ₁, kargs) =>
          match traceInvoke te fuel sig none args σ₁ with
          | .outOfFuel => .outOfFuel
          | .stuck m => .stuck m
          | .done (o, σ₂, ki) =>
            let rname := match o with | .res _ => "Call" | .err _ => "Call-Err"
            .done (o, σ₂, mkExprNode rname ρ σ subj o σ₂ (kargs ++ [ki]))
      | none => .stuck "unresolved function in fun table"
    | _ => .stuck "missing Δ fnCall entry"
  | .methodCall recv _ es ι =>
    match te.Δ (entry.sig, ι) with
    | some res =>
      match decodeMethodRes res with
      | some (sig, S, mn, ps, isV) =>
        match te.φ.lookup sig with
        | some fe =>
          -- Admissible MemberCall: `m(ē)` desugared from `(*this).m(ē)`
          match orig, recv with
          | some .memberCall, .deref .this =>
            match ρ.thisLoc with
            | none => .stuck "'this' unbound"
            | some ℓₜ =>
              match rd σ (.lval ℓₜ) with
              | .err ε => .done (.err ε, σ, mkExprNode "MemberCall-Err" ρ σ subj (.err ε) σ [])
              | .stuck => .stuck "'this' cell does not hold a value"
              | .ok .null => .done (.err .nullDeref, σ, mkExprNode "MemberCall-Err" ρ σ subj (.err .nullDeref) σ [])
              | .ok (.ptr ℓ) =>
                match Store.lookup σ ℓ with
                | none => .done (.err .danglingLoc, σ, mkExprNode "MemberCall-Err" ρ σ subj (.err .danglingLoc) σ [])
                | some (.obj ..) =>
                  match traceArgs te fuel entry bk ρ σ path 1 es fe.params with
                  | .outOfFuel => .outOfFuel
                  | .stuck m => .stuck m
                  | .done (.err ε, σ₁, kargs) =>
                    .done (.err ε, σ₁, mkExprNode "MemberCall-Err" ρ σ subj (.err ε) σ₁ kargs)
                  | .done (.ok args, σ₁, kargs) =>
                    match Store.lookup σ₁ ℓ with
                    | some (.obj _ D _ _) =>
                      if S ∈ te.ct.chain D then
                        let target? := if isV then te.ct.finalOverrider D mn ps else some sig
                        match target? with
                        | some targetSig =>
                          match traceInvoke te fuel targetSig (some ℓ) args σ₁ with
                          | .outOfFuel => .outOfFuel
                          | .stuck m => .stuck m
                          | .done (o, σ₂, ki) =>
                            let rname := match o with | .res _ => "MemberCall" | .err _ => "MemberCall-Err"
                            .done (o, σ₂, mkExprNode rname ρ σ subj o σ₂ (kargs ++ [ki]))
                        | none => .stuck "finalOverrider failed"
                      else
                        .done (.err .cdtorAccess, σ₁, mkExprNode "MemberCall-Err" ρ σ subj (.err .cdtorAccess) σ₁ kargs)
                    | _ =>
                      .done (.err .notLiveObj, σ₁, mkExprNode "MemberCall-Err" ρ σ subj (.err .notLiveObj) σ₁ kargs)
                | _ => .stuck "invalid 'this' target"
              | .ok _ => .stuck "non-pointer 'this'"
          -- Admissible ArrowCall: `e->m(ē)` desugared from `(*e).m(ē)`
          | some .arrowCall, .deref inner =>
            match traceExpr te fuel entry bk ρ σ (path ++ [0, 0]) inner with
            | .outOfFuel => .outOfFuel
            | .stuck m => .stuck m
            | .done (.err ε, σ₀, kr) =>
              .done (.err ε, σ₀, mkExprNode "ArrowCall-Err" ρ σ subj (.err ε) σ₀ [kr])
            | .done (.res r, σ₀, kr) =>
              match rd σ₀ r with
              | .err ε => .done (.err ε, σ₀, mkExprNode "ArrowCall-Err" ρ σ subj (.err ε) σ₀ [kr])
              | .stuck => .stuck "rd failed on arrow receiver"
              | .ok .null => .done (.err .nullDeref, σ₀, mkExprNode "ArrowCall-Err" ρ σ subj (.err .nullDeref) σ₀ [kr])
              | .ok (.ptr ℓ) =>
                match Store.lookup σ₀ ℓ with
                | none => .done (.err .danglingLoc, σ₀, mkExprNode "ArrowCall-Err" ρ σ subj (.err .danglingLoc) σ₀ [kr])
                | some (.obj ..) =>
                  match traceArgs te fuel entry bk ρ σ₀ path 1 es fe.params with
                  | .outOfFuel => .outOfFuel
                  | .stuck m => .stuck m
                  | .done (.err ε, σ₁, kargs) =>
                    .done (.err ε, σ₁, mkExprNode "ArrowCall-Err" ρ σ subj (.err ε) σ₁ (kr :: kargs))
                  | .done (.ok args, σ₁, kargs) =>
                    match Store.lookup σ₁ ℓ with
                    | some (.obj _ D _ _) =>
                      if S ∈ te.ct.chain D then
                        let target? := if isV then te.ct.finalOverrider D mn ps else some sig
                        match target? with
                        | some targetSig =>
                          match traceInvoke te fuel targetSig (some ℓ) args σ₁ with
                          | .outOfFuel => .outOfFuel
                          | .stuck m => .stuck m
                          | .done (o, σ₂, ki) =>
                            let rname := match o with | .res _ => "ArrowCall" | .err _ => "ArrowCall-Err"
                            .done (o, σ₂, mkExprNode rname ρ σ subj o σ₂ (kr :: kargs ++ [ki]))
                        | none => .stuck "finalOverrider failed"
                      else
                        .done (.err .cdtorAccess, σ₁, mkExprNode "ArrowCall-Err" ρ σ subj (.err .cdtorAccess) σ₁ (kr :: kargs))
                    | _ =>
                      .done (.err .notLiveObj, σ₁, mkExprNode "ArrowCall-Err" ρ σ subj (.err .notLiveObj) σ₁ (kr :: kargs))
                | _ => .stuck "arrow receiver is not an object"
              | .ok _ => .stuck "non-pointer arrow receiver"
          -- Ordinary dot method call `e.m(ē)`
          | _, _ =>
            match traceExpr te fuel entry bk ρ σ (path ++ [0]) recv with
            | .outOfFuel => .outOfFuel
            | .stuck m => .stuck m
            | .done (.err ε, σ₀, kr) =>
              .done (.err ε, σ₀, mkExprNode "MethodCall-Err" ρ σ subj (.err ε) σ₀ [kr])
            | .done (.res (.val _), _, _) => .stuck "method receiver is not an lvalue"
            | .done (.res (.lval ℓ), σ₀, kr) =>
              match traceArgs te fuel entry bk ρ σ₀ path 1 es fe.params with
              | .outOfFuel => .outOfFuel
              | .stuck m => .stuck m
              | .done (.err ε, σ₁, kargs) =>
                .done (.err ε, σ₁, mkExprNode "MethodCall-Err" ρ σ subj (.err ε) σ₁ (kr :: kargs))
              | .done (.ok args, σ₁, kargs) =>
                match Store.lookup σ₁ ℓ with
                | some (.obj _ D _ _) =>
                  if S ∈ te.ct.chain D then
                    let target? := if isV then te.ct.finalOverrider D mn ps else some sig
                    match target? with
                    | some targetSig =>
                      match traceInvoke te fuel targetSig (some ℓ) args σ₁ with
                      | .outOfFuel => .outOfFuel
                      | .stuck m => .stuck m
                      | .done (o, σ₂, ki) =>
                        let rname := match o with
                          | .res _ => if isV then "Call-Virtual" else "Call-Static"
                          | .err _ => "MethodCall-Err"
                        .done (o, σ₂, mkExprNode rname ρ σ subj o σ₂ (kr :: kargs ++ [ki]))
                    | none => .stuck "finalOverrider failed"
                  else
                    .done (.err .cdtorAccess, σ₁, mkExprNode "MethodCall-Err" ρ σ subj (.err .cdtorAccess) σ₁ (kr :: kargs))
                | _ =>
                  .done (.err .notLiveObj, σ₁, mkExprNode "MethodCall-Err" ρ σ subj (.err .notLiveObj) σ₁ (kr :: kargs))
        | none => .stuck "unresolved method in fun table"
      | none => .stuck "invalid Δ entry for methodCall"
    | none => .stuck "missing Δ entry for methodCall"
  | .field recv g =>
    -- Admissible MemberField: `g` desugared from `(*this).g`
    match orig, recv with
    | some .memberField, .deref .this =>
      match ρ.thisLoc with
      | none => .stuck "'this' unbound"
      | some ℓₜ =>
        match rd σ (.lval ℓₜ) with
        | .err ε => .done (.err ε, σ, mkExprNode "MemberField-Err" ρ σ subj (.err ε) σ [])
        | .stuck => .stuck "'this' cell does not hold a value"
        | .ok .null => .done (.err .nullDeref, σ, mkExprNode "MemberField-Err" ρ σ subj (.err .nullDeref) σ [])
        | .ok (.ptr ℓ) =>
          match Store.lookup σ ℓ with
          | none => .done (.err .danglingLoc, σ, mkExprNode "MemberField-Err" ρ σ subj (.err .danglingLoc) σ [])
          | some (.obj _ D _ fs) =>
            if g ∈ (te.ct.fields D).map (·.1.name) then
              match fieldLookup fs g with
              | some ℓ_g =>
                let o := Outcome.res (.lval ℓ_g)
                .done (o, σ, mkExprNode "MemberField" ρ σ subj o σ [])
              | none => .stuck s!"missing field '{g}'"
            else
              .done (.err .cdtorAccess, σ, mkExprNode "MemberField-Err" ρ σ subj (.err .cdtorAccess) σ [])
          | _ => .done (.err .notLiveObj, σ, mkExprNode "MemberField-Err" ρ σ subj (.err .notLiveObj) σ [])
        | .ok _ => .stuck "non-pointer 'this'"
    -- Admissible Arrow: `e->g` desugared from `(*e).g`
    | some .arrowField, .deref inner =>
      match traceExpr te fuel entry bk ρ σ (path ++ [0, 0]) inner with
      | .outOfFuel => .outOfFuel
      | .stuck m => .stuck m
      | .done (.err ε, σ₁, k₁) =>
        .done (.err ε, σ₁, mkExprNode "Arrow-Err" ρ σ subj (.err ε) σ₁ [k₁])
      | .done (.res r, σ₁, k₁) =>
        match rd σ₁ r with
        | .err ε => .done (.err ε, σ₁, mkExprNode "Arrow-Err" ρ σ subj (.err ε) σ₁ [k₁])
        | .stuck => .stuck "rd failed on arrow operand"
        | .ok .null => .done (.err .nullDeref, σ₁, mkExprNode "Arrow-Err" ρ σ subj (.err .nullDeref) σ₁ [k₁])
        | .ok (.ptr ℓ) =>
          match Store.lookup σ₁ ℓ with
          | none => .done (.err .danglingLoc, σ₁, mkExprNode "Arrow-Err" ρ σ subj (.err .danglingLoc) σ₁ [k₁])
          | some (.obj _ D _ fs) =>
            if g ∈ (te.ct.fields D).map (·.1.name) then
              match fieldLookup fs g with
              | some ℓ_g =>
                let o := Outcome.res (.lval ℓ_g)
                .done (o, σ₁, mkExprNode "Arrow" ρ σ subj o σ₁ [k₁])
              | none => .stuck s!"missing field '{g}'"
            else
              .done (.err .cdtorAccess, σ₁, mkExprNode "Arrow-Err" ρ σ subj (.err .cdtorAccess) σ₁ [k₁])
          | _ => .done (.err .notLiveObj, σ₁, mkExprNode "Arrow-Err" ρ σ subj (.err .notLiveObj) σ₁ [k₁])
        | .ok _ => .stuck "non-pointer arrow operand"
    -- Ordinary dot field access `e.g`
    | _, _ =>
      match traceExpr te fuel entry bk ρ σ (path ++ [0]) recv with
      | .outOfFuel => .outOfFuel
      | .stuck m => .stuck m
      | .done (.err ε, σ₁, k₁) =>
        .done (.err ε, σ₁, mkExprNode "Field-Err" ρ σ subj (.err ε) σ₁ [k₁])
      | .done (.res (.val _), _, _) => .stuck "field receiver is not an lvalue"
      | .done (.res (.lval ℓ), σ₁, k₁) =>
        match Store.lookup σ₁ ℓ with
        | some (.obj _ D _ fs) =>
          if g ∈ (te.ct.fields D).map (·.1.name) then
            match fieldLookup fs g with
            | some ℓ_g =>
              let o := Outcome.res (.lval ℓ_g)
              .done (o, σ₁, mkExprNode "Field" ρ σ subj o σ₁ [k₁])
            | none => .stuck s!"missing field '{g}'"
          else
            .done (.err .cdtorAccess, σ₁, mkExprNode "Field-Err" ρ σ subj (.err .cdtorAccess) σ₁ [k₁])
        | _ => .done (.err .notLiveObj, σ₁, mkExprNode "Field-Err" ρ σ subj (.err .notLiveObj) σ₁ [k₁])
  | .deref e₁ =>
    match traceExpr te fuel entry bk ρ σ (path ++ [0]) e₁ with
    | .outOfFuel => .outOfFuel
    | .stuck m => .stuck m
    | .done (.err ε, σ₁, k₁) =>
      .done (.err ε, σ₁, mkExprNode "Deref-Err" ρ σ subj (.err ε) σ₁ [k₁])
    | .done (.res r, σ₁, k₁) =>
      match rd σ₁ r with
      | .err ε => .done (.err ε, σ₁, mkExprNode "Deref-Err" ρ σ subj (.err ε) σ₁ [k₁])
      | .stuck => .stuck "rd failed on deref"
      | .ok .null => .done (.err .nullDeref, σ₁, mkExprNode "Deref-Err" ρ σ subj (.err .nullDeref) σ₁ [k₁])
      | .ok (.ptr ℓ) =>
        match Store.lookup σ₁ ℓ with
        | none => .done (.err .danglingLoc, σ₁, mkExprNode "Deref-Err" ρ σ subj (.err .danglingLoc) σ₁ [k₁])
        | some (.obj ..) =>
          let o := Outcome.res (.lval ℓ)
          .done (o, σ₁, mkExprNode "Deref-Obj" ρ σ subj o σ₁ [k₁])
        | some (.arr elems) =>
          match elems[0]? with
          | some ℓ₀ =>
            let o := Outcome.res (.lval ℓ₀)
            .done (o, σ₁, mkExprNode "Deref-Arr" ρ σ subj o σ₁ [k₁])
          | none => .done (.err .emptyArrayDeref, σ₁, mkExprNode "Deref-Err" ρ σ subj (.err .emptyArrayDeref) σ₁ [k₁])
        | _ => .stuck "deref of non-object/non-array cell"
      | .ok _ => .stuck "deref of non-pointer"
  | .index e₁ e₂ ι =>
    match te.Δ (entry.sig, ι) with
    | some .builtinSub =>
      match traceExpr te fuel entry bk ρ σ (path ++ [0]) e₁ with
      | .outOfFuel => .outOfFuel
      | .stuck m => .stuck m
      | .done (.err ε, σ₁, k₁) =>
        .done (.err ε, σ₁, mkExprNode "Index-Err" ρ σ subj (.err ε) σ₁ [k₁])
      | .done (.res r₁, σ₁, k₁) =>
        match rd σ₁ r₁ with
        | .err ε => .done (.err ε, σ₁, mkExprNode "Index-Err" ρ σ subj (.err ε) σ₁ [k₁])
        | .stuck => .stuck "rd failed on subscript base"
        | .ok v₁ =>
          match traceExpr te fuel entry bk ρ σ₁ (path ++ [1]) e₂ with
          | .outOfFuel => .outOfFuel
          | .stuck m => .stuck m
          | .done (.err ε, σ₂, k₂) =>
            .done (.err ε, σ₂, mkExprNode "Index-Err" ρ σ subj (.err ε) σ₂ [k₁, k₂])
          | .done (.res r₂, σ₂, k₂) =>
            match rd σ₂ r₂ with
            | .err ε => .done (.err ε, σ₂, mkExprNode "Index-Err" ρ σ subj (.err ε) σ₂ [k₁, k₂])
            | .stuck => .stuck "rd failed on subscript index"
            | .ok (.int i) =>
              match v₁ with
              | .null => .done (.err .nullDeref, σ₂, mkExprNode "Index-Err" ρ σ subj (.err .nullDeref) σ₂ [k₁, k₂])
              | .ptr ℓ =>
                match Store.lookup σ₂ ℓ with
                | none => .done (.err .danglingLoc, σ₂, mkExprNode "Index-Err" ρ σ subj (.err .danglingLoc) σ₂ [k₁, k₂])
                | some (.arr elems) =>
                  if h : 0 ≤ i ∧ i.toNat < elems.size then
                    have hhi : i.toNat < elems.size := h.2
                    let o := Outcome.res (.lval elems[i.toNat])
                    .done (o, σ₂, mkExprNode "Index" ρ σ subj o σ₂ [k₁, k₂])
                  else
                    .done (.err .outOfBounds, σ₂, mkExprNode "Index-Err" ρ σ subj (.err .outOfBounds) σ₂ [k₁, k₂])
                | _ => .stuck "subscript of non-array"
              | _ => .stuck "subscript of non-pointer"
            | .ok _ => .stuck "non-int subscript index"
    | some (.subMember (.method S .index ps)) =>
      match te.φ.lookup (.method S .index ps) with
      | some fe =>
        match fe.params with
        | [p] =>
          match traceExpr te fuel entry bk ρ σ (path ++ [0]) e₁ with
          | .outOfFuel => .outOfFuel
          | .stuck m => .stuck m
          | .done (.err ε, σ₀, k₁) =>
            .done (.err ε, σ₀, mkExprNode "IndexMember-Err" ρ σ subj (.err ε) σ₀ [k₁])
          | .done (.res (.val _), _, _) => .stuck "operator[] receiver is not an lvalue"
          | .done (.res (.lval ℓ), σ₀, k₁) =>
            match traceExpr te fuel entry bk ρ σ₀ (path ++ [1]) e₂ with
            | .outOfFuel => .outOfFuel
            | .stuck m => .stuck m
            | .done (.err ε, σ₁, k₂) =>
              .done (.err ε, σ₁, mkExprNode "IndexMember-Err" ρ σ subj (.err ε) σ₁ [k₁, k₂])
            | .done (.res r₂, σ₁, k₂) =>
              match adaptArg σ₁ p.pty.byRef r₂ with
              | .err ε => .done (.err ε, σ₁, mkExprNode "IndexMember-Err" ρ σ subj (.err ε) σ₁ [k₁, k₂])
              | .stuck => .stuck "adaptArg failed on operator[]"
              | .ok a =>
                match Store.lookup σ₁ ℓ with
                | some (.obj _ D _ _) =>
                  if S ∈ te.ct.chain D then
                    match traceInvoke te fuel (.method S .index ps) (some ℓ) [a] σ₁ with
                    | .outOfFuel => .outOfFuel
                    | .stuck m => .stuck m
                    | .done (o, σ₂, ki) =>
                      let rname := match o with | .res _ => "IndexMember" | .err _ => "IndexMember-Err"
                      .done (o, σ₂, mkExprNode rname ρ σ subj o σ₂ [k₁, k₂, ki])
                  else
                    .done (.err .cdtorAccess, σ₁, mkExprNode "IndexMember-Err" ρ σ subj (.err .cdtorAccess) σ₁ [k₁, k₂])
                | _ =>
                  .done (.err .notLiveObj, σ₁, mkExprNode "IndexMember-Err" ρ σ subj (.err .notLiveObj) σ₁ [k₁, k₂])
        | _ => .stuck "operator[] does not take 1 parameter"
      | none => .stuck "unresolved operator[] in fun table"
    | _ => .stuck "missing Δ entry for index"
  | .newObj _ es ι =>
    match te.Δ (entry.sig, ι) with
    | some (.newObj D) =>
      match te.ct.effectiveCtor D with
      | some ctor =>
        match traceArgs te fuel entry bk ρ σ path 0 es ctor.params with
        | .outOfFuel => .outOfFuel
        | .stuck m => .stuck m
        | .done (.err ε, σ₁, kargs) =>
          .done (.err ε, σ₁, mkExprNode "New-Err" ρ σ subj (.err ε) σ₁ kargs)
        | .done (.ok args, σ₁, kargs) =>
          match (te.ct.chain D).reverse with
          | [] => .stuck "empty chain for newObj"
          | C₁ :: rest =>
            let (fs, σ₂) := allocFields σ₁ (te.ct.init D)
            let (ℓ, σ₃) := Store.alloc σ₂ (.obj D C₁ .constructing fs)
            match traceRunCtors te fuel (C₁ :: rest) ctor.paramTys ℓ args σ₃ with
            | .outOfFuel => .outOfFuel
            | .stuck m => .stuck m
            | .done (.err ε, σ₄, kctors) =>
              .done (.err ε, σ₄, mkExprNode "New-Err" ρ σ subj (.err ε) σ₄ (kargs ++ kctors))
            | .done (.res _, σ₄, kctors) =>
              let σ₅ := Store.update σ₄ ℓ (.obj D D .live fs)
              let o := Outcome.res (.val (.ptr ℓ))
              .done (o, σ₅, mkExprNode "New" ρ σ subj o σ₅ (kargs ++ kctors))
      | none => .stuck "missing effectiveCtor"
    | _ => .stuck "missing Δ newObj entry"
  | .newArr _ size ι =>
    match te.Δ (entry.sig, ι) with
    | some (.newArr iv) =>
      match traceExpr te fuel entry bk ρ σ (path ++ [0]) size with
      | .outOfFuel => .outOfFuel
      | .stuck m => .stuck m
      | .done (.err ε, σ₁, ks) =>
        .done (.err ε, σ₁, mkExprNode "NewArr-Err" ρ σ subj (.err ε) σ₁ [ks])
      | .done (.res r, σ₁, ks) =>
        match rd σ₁ r with
        | .err ε => .done (.err ε, σ₁, mkExprNode "NewArr-Err" ρ σ subj (.err ε) σ₁ [ks])
        | .stuck => .stuck "rd failed on newArr size"
        | .ok (.int z) =>
          if z < 0 then
            .done (.err .negativeArraySize, σ₁, mkExprNode "NewArr-Err" ρ σ subj (.err .negativeArraySize) σ₁ [ks])
          else
            let (elems, σ₂) := allocArrayElems σ₁ iv z.toNat
            let (ℓ, σ₃) := Store.alloc σ₂ (.arr elems)
            let o := Outcome.res (.val (.ptr ℓ))
            .done (o, σ₃, mkExprNode "NewArr" ρ σ subj o σ₃ [ks])
        | .ok _ => .stuck "non-int array size"
    | _ => .stuck "missing Δ newArr entry"

partial def traceArgs (te : TraceEnv) (fuel : Nat) (entry : FunEntry) (bk : BodyKey)
    (ρ : Env) (σ : Store) (parentPath : AstPath) (idx : Nat) :
    List Bare.Expr → List Bare.Param → EvalRes (ArgsOutcome × Store × List TraceNode)
  | [], [] => .done (.ok [], σ, [])
  | e :: es, p :: ps =>
    match traceExpr te fuel entry bk ρ σ (parentPath ++ [idx]) e with
    | .outOfFuel => .outOfFuel
    | .stuck m => .stuck m
    | .done (.err ε, σ₁, k) => .done (.err ε, σ₁, [k])
    | .done (.res r, σ₁, k) =>
      match adaptArg σ₁ p.pty.byRef r with
      | .err ε => .done (.err ε, σ₁, [k])
      | .stuck => .stuck "adaptArg failed"
      | .ok a =>
        match traceArgs te fuel entry bk ρ σ₁ parentPath (idx + 1) es ps with
        | .outOfFuel => .outOfFuel
        | .stuck m => .stuck m
        | .done (.err ε, σ₂, ks) => .done (.err ε, σ₂, k :: ks)
        | .done (.ok rest, σ₂, ks) => .done (.ok (a :: rest), σ₂, k :: ks)
  | _, _ => .stuck "argument arity mismatch"

partial def traceCmd (te : TraceEnv) (fuel : Nat) (entry : FunEntry) (bk : BodyKey)
    (ρ : Env) (σ : Store) (path : AstPath) (c : Bare.Cmd) :
    EvalRes (Ctrl × Env × Store × List Loc × TraceNode) :=
  let subj := printSourceCmd te.ot bk path c
  let orig := lookupOrigin te.ot bk path
  match c with
  -- Admissible For-Init / For-Init-Err: `{ init; while (cond) { { body } step; } }`
  | .block [init, .while cond [.block body, step]] =>
    match orig with
    | some .forOuter =>
      match traceCmd te fuel entry bk ρ σ (path ++ [0]) init with
      | .outOfFuel => .outOfFuel
      | .stuck m => .stuck m
      | .done (.err ε, _, σ₁, _, kInit) =>
        .done (.err ε, ρ, σ₁, [], mkCmdNode "For-Init-Err" ρ σ subj (.err ε) ρ σ₁ [kInit])
      | .done (.ret r, _, σ₁, L₀, kInit) =>
        let σ' := Store.free σ₁ L₀
        .done (.ret r, ρ, σ', [], mkCmdNode "For-Init" ρ σ subj (.ret r) ρ σ' [kInit])
      | .done (.normal, ρ₁, σ₁, L₀, kInit) =>
        match traceForLoop te fuel entry bk ρ₁ σ₁ (path ++ [1]) cond body step with
        | .outOfFuel => .outOfFuel
        | .stuck m => .stuck m
        | .done (ctrl, _, σ₂, _, kLoop) =>
          let σ' := match ctrl with | .err _ => σ₂ | _ => Store.free σ₂ L₀
          .done (ctrl, ρ, σ', [], mkCmdNode "For-Init" ρ σ subj ctrl ρ σ' [kInit, kLoop])
    | _ =>
      let cs := [init, .while cond [.block body, step]]
      match traceCmds te fuel entry bk ρ σ path 0 cs with
      | .outOfFuel => .outOfFuel
      | .stuck m => .stuck m
      | .done (.normal, _, σ₁, L, k) =>
        let σ' := Store.free σ₁ L
        .done (.normal, ρ, σ', [], mkCmdNode "Block" ρ σ subj .normal ρ σ' [k])
      | .done (.ret r, _, σ₁, L, k) =>
        let σ' := Store.free σ₁ L
        .done (.ret r, ρ, σ', [], mkCmdNode "Block-Ret" ρ σ subj (.ret r) ρ σ' [k])
      | .done (.err ε, _, σ₁, _, k) =>
        .done (.err ε, ρ, σ₁, [], mkCmdNode "Block-Err" ρ σ subj (.err ε) ρ σ₁ [k])
  | .block cs =>
    match traceCmds te fuel entry bk ρ σ path 0 cs with
    | .outOfFuel => .outOfFuel
    | .stuck m => .stuck m
    | .done (.normal, _, σ₁, L, k) =>
      let σ' := Store.free σ₁ L
      .done (.normal, ρ, σ', [], mkCmdNode "Block" ρ σ subj .normal ρ σ' [k])
    | .done (.ret r, _, σ₁, L, k) =>
      let σ' := Store.free σ₁ L
      .done (.ret r, ρ, σ', [], mkCmdNode "Block-Ret" ρ σ subj (.ret r) ρ σ' [k])
    | .done (.err ε, _, σ₁, _, k) =>
      .done (.err ε, ρ, σ₁, [], mkCmdNode "Block-Err" ρ σ subj (.err ε) ρ σ₁ [k])
  | .ite cond t eBranch =>
    let isNoElse := orig.isSome && match orig with | some .ifNoElse => eBranch.isEmpty | _ => false
    match traceExpr te fuel entry bk ρ σ (path ++ [0]) cond with
    | .outOfFuel => .outOfFuel
    | .stuck m => .stuck m
    | .done (.err ε, σ₁, kc) =>
      .done (.err ε, ρ, σ₁, [], mkCmdNode "If-Err" ρ σ subj (.err ε) ρ σ₁ [kc])
    | .done (.res rc, σ₁, kc) =>
      match rd σ₁ rc with
      | .err ε => .done (.err ε, ρ, σ₁, [], mkCmdNode "If-Err" ρ σ subj (.err ε) ρ σ₁ [kc])
      | .stuck => .stuck "rd failed on if condition"
      | .ok (.bool true) =>
        match traceCmds te fuel entry bk ρ σ₁ (path ++ [1]) 0 t with
        | .outOfFuel => .outOfFuel
        | .stuck m => .stuck m
        | .done (.normal, _, σ₂, L, kt) =>
          let σ' := Store.free σ₂ L
          .done (.normal, ρ, σ', [], mkCmdNode "If-True" ρ σ subj .normal ρ σ' [kc, kt])
        | .done (.ret r, _, σ₂, L, kt) =>
          let σ' := Store.free σ₂ L
          .done (.ret r, ρ, σ', [], mkCmdNode "If-True-Ret" ρ σ subj (.ret r) ρ σ' [kc, kt])
        | .done (.err ε, _, σ₂, _, kt) =>
          .done (.err ε, ρ, σ₂, [], mkCmdNode "If-Err" ρ σ subj (.err ε) ρ σ₂ [kc, kt])
      | .ok (.bool false) =>
        -- Admissible If-False without else: omit empty else-branch subderivation
        if isNoElse then
          .done (.normal, ρ, σ₁, [], mkCmdNode "If-False" ρ σ subj .normal ρ σ₁ [kc])
        else
          match traceCmds te fuel entry bk ρ σ₁ (path ++ [2]) 0 eBranch with
          | .outOfFuel => .outOfFuel
          | .stuck m => .stuck m
          | .done (.normal, _, σ₂, L, ke) =>
            let σ' := Store.free σ₂ L
            .done (.normal, ρ, σ', [], mkCmdNode "If-False" ρ σ subj .normal ρ σ' [kc, ke])
          | .done (.ret r, _, σ₂, L, ke) =>
            let σ' := Store.free σ₂ L
            .done (.ret r, ρ, σ', [], mkCmdNode "If-False-Ret" ρ σ subj (.ret r) ρ σ' [kc, ke])
          | .done (.err ε, _, σ₂, _, ke) =>
            .done (.err ε, ρ, σ₂, [], mkCmdNode "If-Err" ρ σ subj (.err ε) ρ σ₂ [kc, ke])
      | .ok _ => .stuck "non-bool if condition"
  | .while cond body =>
    traceWhile te fuel entry bk ρ σ path cond body
  | .retVoid =>
    if entry.ret == ⟨.void, false⟩ then
      .done (.ret (.val .unit), ρ, σ, [], mkCmdNode "Return-Void" ρ σ subj (.ret (.val .unit)) ρ σ [])
    else
      .stuck "return; in non-void function"
  | .ret e =>
    if entry.ret.byRef then
      match traceExpr te fuel entry bk ρ σ (path ++ [0]) e with
      | .outOfFuel => .outOfFuel
      | .stuck m => .stuck m
      | .done (.err ε, σ₁, ke) =>
        .done (.err ε, ρ, σ₁, [], mkCmdNode "Return-Err" ρ σ subj (.err ε) ρ σ₁ [ke])
      | .done (.res (.lval ℓ), σ₁, ke) =>
        if (Store.lookup σ₁ ℓ).isSome then
          .done (.ret (.lval ℓ), ρ, σ₁, [], mkCmdNode "Return-Ref" ρ σ subj (.ret (.lval ℓ)) ρ σ₁ [ke])
        else
          .done (.err .danglingRef, ρ, σ₁, [], mkCmdNode "Return-Err" ρ σ subj (.err .danglingRef) ρ σ₁ [ke])
      | .done (.res (.val _), _, _) => .stuck "return-ref of non-lvalue"
    else
      match traceExpr te fuel entry bk ρ σ (path ++ [0]) e with
      | .outOfFuel => .outOfFuel
      | .stuck m => .stuck m
      | .done (.err ε, σ₁, ke) =>
        .done (.err ε, ρ, σ₁, [], mkCmdNode "Return-Err" ρ σ subj (.err ε) ρ σ₁ [ke])
      | .done (.res r, σ₁, ke) =>
        match rd σ₁ r with
        | .ok v =>
          .done (.ret (.val v), ρ, σ₁, [], mkCmdNode "Return" ρ σ subj (.ret (.val v)) ρ σ₁ [ke])
        | .err ε =>
          .done (.err ε, ρ, σ₁, [], mkCmdNode "Return-Err" ρ σ subj (.err ε) ρ σ₁ [ke])
        | .stuck => .stuck "rd failed on return"
  | .decl _ x e | .declAuto x e =>
    match traceExpr te fuel entry bk ρ σ (path ++ [0]) e with
    | .outOfFuel => .outOfFuel
    | .stuck m => .stuck m
    | .done (.err ε, σ₁, ke) =>
      .done (.err ε, ρ, σ₁, [], mkCmdNode "Decl-Err" ρ σ subj (.err ε) ρ σ₁ [ke])
    | .done (.res r, σ₁, ke) =>
      match rd σ₁ r with
      | .err ε => .done (.err ε, ρ, σ₁, [], mkCmdNode "Decl-Err" ρ σ subj (.err ε) ρ σ₁ [ke])
      | .stuck => .stuck "rd failed on decl"
      | .ok v =>
        let (ℓ, σ₂) := Store.alloc σ₁ (.val v)
        let ρ' := ρ.extend x ℓ
        .done (.normal, ρ', σ₂, [ℓ], mkCmdNode "Decl" ρ σ subj .normal ρ' σ₂ [ke])
  | .declRef _ x e =>
    match traceExpr te fuel entry bk ρ σ (path ++ [0]) e with
    | .outOfFuel => .outOfFuel
    | .stuck m => .stuck m
    | .done (.err ε, σ₁, ke) =>
      .done (.err ε, ρ, σ₁, [], mkCmdNode "DeclRef-Err" ρ σ subj (.err ε) ρ σ₁ [ke])
    | .done (.res (.lval ℓ), σ₁, ke) =>
      if (Store.lookup σ₁ ℓ).isSome then
        let ρ' := ρ.extend x ℓ
        .done (.normal, ρ', σ₁, [], mkCmdNode "DeclRef" ρ σ subj .normal ρ' σ₁ [ke])
      else
        .done (.err .danglingRef, ρ, σ₁, [], mkCmdNode "DeclRef-Err" ρ σ subj (.err .danglingRef) ρ σ₁ [ke])
    | .done (.res (.val _), _, _) => .stuck "declRef of non-lvalue"
  | .assign lhs rhs =>
    match traceExpr te fuel entry bk ρ σ (path ++ [1]) rhs with
    | .outOfFuel => .outOfFuel
    | .stuck m => .stuck m
    | .done (.err ε, σ₁, kr) =>
      .done (.err ε, ρ, σ₁, [], mkCmdNode "Assign-Err" ρ σ subj (.err ε) ρ σ₁ [kr])
    | .done (.res r₂, σ₁, kr) =>
      match rd σ₁ r₂ with
      | .err ε => .done (.err ε, ρ, σ₁, [], mkCmdNode "Assign-Err" ρ σ subj (.err ε) ρ σ₁ [kr])
      | .stuck => .stuck "rd failed on assign rhs"
      | .ok v =>
        match traceExpr te fuel entry bk ρ σ₁ (path ++ [0]) lhs with
        | .outOfFuel => .outOfFuel
        | .stuck m => .stuck m
        | .done (.err ε, σ₂, kl) =>
          .done (.err ε, ρ, σ₂, [], mkCmdNode "Assign-Err" ρ σ subj (.err ε) ρ σ₂ [kr, kl])
        | .done (.res (.lval ℓ), σ₂, kl) =>
          match Store.lookup σ₂ ℓ with
          | none => .done (.err .danglingLoc, ρ, σ₂, [], mkCmdNode "Assign-Err" ρ σ subj (.err .danglingLoc) ρ σ₂ [kr, kl])
          | some (.val _) | some .uninit =>
            let σ₃ := Store.update σ₂ ℓ (.val v)
            .done (.normal, ρ, σ₃, [], mkCmdNode "Assign" ρ σ subj .normal ρ σ₃ [kr, kl])
          | _ => .stuck "assign to non-value cell"
        | .done (.res (.val _), _, _) => .stuck "assign lhs is not lvalue"
  | .exprStmt e =>
    match traceExpr te fuel entry bk ρ σ (path ++ [0]) e with
    | .outOfFuel => .outOfFuel
    | .stuck m => .stuck m
    | .done (.err ε, σ₁, ke) =>
      .done (.err ε, ρ, σ₁, [], mkCmdNode "Expr-Err" ρ σ subj (.err ε) ρ σ₁ [ke])
    | .done (.res _, σ₁, ke) =>
      .done (.normal, ρ, σ₁, [], mkCmdNode "Expr" ρ σ subj .normal ρ σ₁ [ke])
  | .delete e ι =>
    match traceExpr te fuel entry bk ρ σ (path ++ [0]) e with
    | .outOfFuel => .outOfFuel
    | .stuck m => .stuck m
    | .done (.err ε, σ₁, ke) =>
      .done (.err ε, ρ, σ₁, [], mkCmdNode "Delete-Err" ρ σ subj (.err ε) ρ σ₁ [ke])
    | .done (.res r, σ₁, ke) =>
      match rd σ₁ r with
      | .err ε => .done (.err ε, ρ, σ₁, [], mkCmdNode "Delete-Err" ρ σ subj (.err ε) ρ σ₁ [ke])
      | .stuck => .stuck "rd failed on delete"
      | .ok .null => .done (.normal, ρ, σ₁, [], mkCmdNode "Delete-Null" ρ σ subj .normal ρ σ₁ [ke])
      | .ok (.ptr ℓ) =>
        match Store.lookup σ₁ ℓ with
        | none => .done (.err .danglingLoc, ρ, σ₁, [], mkCmdNode "Delete-Err" ρ σ subj (.err .danglingLoc) ρ σ₁ [ke])
        | some (.obj D₀ _ .live fs) =>
          match te.Δ (entry.sig, ι) with
          | some (.deleteCls S) =>
            if te.ct.vdtor S || D₀ == S then
              let σ₂ := Store.update σ₁ ℓ (.obj D₀ D₀ .destroying fs)
              match traceRunDtors te fuel (te.ct.chain D₀) ℓ σ₂ with
              | .outOfFuel => .outOfFuel
              | .stuck m => .stuck m
              | .done (.err ε, σ₃, kds) =>
                .done (.err ε, ρ, σ₃, [], mkCmdNode "Delete-Err" ρ σ subj (.err ε) ρ σ₃ (ke :: kds))
              | .done (.res _, σ₃, kds) =>
                let σ₄ := Store.free σ₃ (ℓ :: fs.map (·.2))
                .done (.normal, ρ, σ₄, [], mkCmdNode "Delete" ρ σ subj .normal ρ σ₄ (ke :: kds))
            else
              .done (.err .nonVirtualDelete, ρ, σ₁, [], mkCmdNode "Delete-Err" ρ σ subj (.err .nonVirtualDelete) ρ σ₁ [ke])
          | _ => .stuck "missing Δ deleteCls"
        | some (.obj _ _ _ _) =>
          .done (.err .notLiveObj, ρ, σ₁, [], mkCmdNode "Delete-Err" ρ σ subj (.err .notLiveObj) ρ σ₁ [ke])
        | some _ =>
          .done (.err .deleteNonObj, ρ, σ₁, [], mkCmdNode "Delete-Err" ρ σ subj (.err .deleteNonObj) ρ σ₁ [ke])
      | .ok _ => .stuck "delete of non-pointer"
  | .deleteArr e =>
    match traceExpr te fuel entry bk ρ σ (path ++ [0]) e with
    | .outOfFuel => .outOfFuel
    | .stuck m => .stuck m
    | .done (.err ε, σ₁, ke) =>
      .done (.err ε, ρ, σ₁, [], mkCmdNode "DeleteArr-Err" ρ σ subj (.err ε) ρ σ₁ [ke])
    | .done (.res r, σ₁, ke) =>
      match rd σ₁ r with
      | .err ε => .done (.err ε, ρ, σ₁, [], mkCmdNode "DeleteArr-Err" ρ σ subj (.err ε) ρ σ₁ [ke])
      | .stuck => .stuck "rd failed on delete[]"
      | .ok .null => .done (.normal, ρ, σ₁, [], mkCmdNode "DeleteArr-Null" ρ σ subj .normal ρ σ₁ [ke])
      | .ok (.ptr ℓ) =>
        match Store.lookup σ₁ ℓ with
        | none => .done (.err .danglingLoc, ρ, σ₁, [], mkCmdNode "DeleteArr-Err" ρ σ subj (.err .danglingLoc) ρ σ₁ [ke])
        | some (.arr elems) =>
          let σ₂ := Store.free σ₁ (ℓ :: elems.toList)
          .done (.normal, ρ, σ₂, [], mkCmdNode "DeleteArr" ρ σ subj .normal ρ σ₂ [ke])
        | some _ =>
          .done (.err .deleteArrNonArr, ρ, σ₁, [], mkCmdNode "DeleteArr-Err" ρ σ subj (.err .deleteArrNonArr) ρ σ₁ [ke])
      | .ok _ => .stuck "delete[] of non-pointer"

/-- Admissible `for`-loop stepping (`For-True`, `For-False`, `For-Ret`,
`For-Cond-Err`, `For-Body-Err`, `For-Step-Err`). -/
partial def traceForLoop (te : TraceEnv) (fuel : Nat) (entry : FunEntry) (bk : BodyKey)
    (ρ : Env) (σ : Store) (whilePath : AstPath)
    (cond : Bare.Expr) (body : List Bare.Cmd) (step : Bare.Cmd) :
    EvalRes (Ctrl × Env × Store × List Loc × TraceNode) :=
  let subj := printSourceCmd te.ot bk whilePath (.while cond [.block body, step])
  match traceExpr te fuel entry bk ρ σ (whilePath ++ [0]) cond with
  | .outOfFuel => .outOfFuel
  | .stuck m => .stuck m
  | .done (.err ε, σ₁, kc) =>
    .done (.err ε, ρ, σ₁, [], mkCmdNode "For-Cond-Err" ρ σ subj (.err ε) ρ σ₁ [kc])
  | .done (.res rc, σ₁, kc) =>
    match rd σ₁ rc with
    | .err ε => .done (.err ε, ρ, σ₁, [], mkCmdNode "For-Cond-Err" ρ σ subj (.err ε) ρ σ₁ [kc])
    | .stuck => .stuck "rd failed on for condition"
    | .ok (.bool false) =>
      .done (.normal, ρ, σ₁, [], mkCmdNode "For-False" ρ σ subj .normal ρ σ₁ [kc])
    | .ok (.bool true) =>
      match traceCmds te fuel entry bk ρ σ₁ (whilePath ++ [1, 0]) 0 body with
      | .outOfFuel => .outOfFuel
      | .stuck m => .stuck m
      | .done (.ret r, _, σ₂, L_b, kb) =>
        let σ' := Store.free σ₂ L_b
        .done (.ret r, ρ, σ', [], mkCmdNode "For-Ret" ρ σ subj (.ret r) ρ σ' [kc, kb])
      | .done (.err ε, _, σ₂, _, kb) =>
        .done (.err ε, ρ, σ₂, [], mkCmdNode "For-Body-Err" ρ σ subj (.err ε) ρ σ₂ [kc, kb])
      | .done (.normal, _, σ₂, L_b, kb) =>
        let σ₂' := Store.free σ₂ L_b
        match traceCmd te fuel entry bk ρ σ₂' (whilePath ++ [1, 1]) step with
        | .outOfFuel => .outOfFuel
        | .stuck m => .stuck m
        | .done (.err ε, _, σ₃, _, ks) =>
          .done (.err ε, ρ, σ₃, [], mkCmdNode "For-Step-Err" ρ σ subj (.err ε) ρ σ₃ [kc, kb, ks])
        | .done (.ret r, _, σ₃, L_s, ks) =>
          let σ' := Store.free σ₃ L_s
          .done (.ret r, ρ, σ', [], mkCmdNode "For-Ret" ρ σ subj (.ret r) ρ σ' [kc, kb, ks])
        | .done (.normal, _, σ₃, L_s, ks) =>
          match fuel with
          | 0 => .outOfFuel
          | fuel' + 1 =>
            match traceForLoop te fuel' entry bk ρ (Store.free σ₃ L_s) whilePath cond body step with
            | .outOfFuel => .outOfFuel
            | .stuck m => .stuck m
            | .done (ctrl, ρ₄, σ₄, L₄, knext) =>
              .done (ctrl, ρ₄, σ₄, L₄, mkCmdNode "For-True" ρ σ subj ctrl ρ₄ σ₄ [kc, kb, ks, knext])
    | .ok _ => .stuck "non-bool for condition"

partial def traceWhile (te : TraceEnv) (fuel : Nat) (entry : FunEntry) (bk : BodyKey)
    (ρ : Env) (σ : Store) (path : AstPath) (cond : Bare.Expr) (body : List Bare.Cmd) :
    EvalRes (Ctrl × Env × Store × List Loc × TraceNode) :=
  let subj := printSourceCmd te.ot bk path (.while cond body)
  match traceExpr te fuel entry bk ρ σ (path ++ [0]) cond with
  | .outOfFuel => .outOfFuel
  | .stuck m => .stuck m
  | .done (.err ε, σ₁, kc) =>
    .done (.err ε, ρ, σ₁, [], mkCmdNode "While-Err" ρ σ subj (.err ε) ρ σ₁ [kc])
  | .done (.res rc, σ₁, kc) =>
    match rd σ₁ rc with
    | .err ε => .done (.err ε, ρ, σ₁, [], mkCmdNode "While-Err" ρ σ subj (.err ε) ρ σ₁ [kc])
    | .stuck => .stuck "rd failed on while condition"
    | .ok (.bool false) =>
      .done (.normal, ρ, σ₁, [], mkCmdNode "While-False" ρ σ subj .normal ρ σ₁ [kc])
    | .ok (.bool true) =>
      match traceCmds te fuel entry bk ρ σ₁ (path ++ [1]) 0 body with
      | .outOfFuel => .outOfFuel
      | .stuck m => .stuck m
      | .done (.ret r, _, σ₂, L₂, kb) =>
        let σ' := Store.free σ₂ L₂
        .done (.ret r, ρ, σ', [], mkCmdNode "While-Ret" ρ σ subj (.ret r) ρ σ' [kc, kb])
      | .done (.err ε, _, σ₂, _, kb) =>
        .done (.err ε, ρ, σ₂, [], mkCmdNode "While-Err" ρ σ subj (.err ε) ρ σ₂ [kc, kb])
      | .done (.normal, _, σ₂, L₂, kb) =>
        match fuel with
        | 0 => .outOfFuel
        | fuel' + 1 =>
          match traceWhile te fuel' entry bk ρ (Store.free σ₂ L₂) path cond body with
          | .outOfFuel => .outOfFuel
          | .stuck m => .stuck m
          | .done (ctrl, ρ₃, σ₃, L₃, knext) =>
            .done (ctrl, ρ₃, σ₃, L₃, mkCmdNode "While-True" ρ σ subj ctrl ρ₃ σ₃ [kc, kb, knext])
    | .ok _ => .stuck "non-bool while condition"

partial def traceCmds (te : TraceEnv) (fuel : Nat) (entry : FunEntry) (bk : BodyKey)
    (ρ : Env) (σ : Store) (parentPath : AstPath) (idx : Nat) :
    List Bare.Cmd → EvalRes (Ctrl × Env × Store × List Loc × TraceNode)
  | [] => .done (.normal, ρ, σ, [], mkCmdsNode "Seq-Nil" ρ σ "ε" .normal ρ σ [])
  | [c] =>
    match traceCmd te fuel entry bk ρ σ (parentPath ++ [idx]) c with
    | .outOfFuel => .outOfFuel
    | .stuck m => .stuck m
    | .done (ctrl, ρ₁, σ₁, L₁, k) => .done (ctrl, ρ₁, σ₁, L₁, k)
  | c :: cs =>
    let subj := " ".intercalate ((c :: cs).zipIdx.map fun (cmd, j) =>
      printSourceCmd te.ot bk (parentPath ++ [idx + j]) cmd)
    match traceCmd te fuel entry bk ρ σ (parentPath ++ [idx]) c with
    | .outOfFuel => .outOfFuel
    | .stuck m => .stuck m
    | .done (.ret r, ρ₁, σ₁, L₁, k₁) =>
      .done (.ret r, ρ₁, σ₁, L₁, mkCmdsNode "Seq-Ret" ρ σ subj (.ret r) ρ₁ σ₁ [k₁])
    | .done (.err ε, ρ₁, σ₁, L₁, k₁) =>
      .done (.err ε, ρ₁, σ₁, L₁, mkCmdsNode "Seq-Err" ρ σ subj (.err ε) ρ₁ σ₁ [k₁])
    | .done (.normal, ρ₁, σ₁, L₁, k₁) =>
      match traceCmds te fuel entry bk ρ₁ σ₁ parentPath (idx + 1) cs with
      | .outOfFuel => .outOfFuel
      | .stuck m => .stuck m
      | .done (ctrl, ρ₂, σ₂, L₂, k₂) =>
        .done (ctrl, ρ₂, σ₂, L₁ ++ L₂, mkCmdsNode "Seq" ρ σ subj ctrl ρ₂ σ₂ [k₁, k₂])

partial def traceRunCtors (te : TraceEnv) (fuel : Nat)
    (clsList : List ClassKey) (dCtorPs : List Bare.ParamTy)
    (ℓ : Loc) (args : List Result) (σ : Store) :
    EvalRes (Outcome × Store × List TraceNode) :=
  match clsList with
  | [] => .done (.res (.val .unit), σ, [])
  | [C] =>
    match Store.lookup σ ℓ with
    | some (.obj D₀ _ .constructing fs) =>
      let σ₁ := Store.update σ ℓ (.obj D₀ C .constructing fs)
      match traceInvoke te fuel (.ctor C dCtorPs) (some ℓ) args σ₁ with
      | .outOfFuel => .outOfFuel
      | .stuck m => .stuck m
      | .done (o, σ₂, k) => .done (o, σ₂, [k])
    | _ => .stuck "runCtors target not constructing"
  | C :: rest =>
    match Store.lookup σ ℓ with
    | some (.obj D₀ _ .constructing fs) =>
      let σ₁ := Store.update σ ℓ (.obj D₀ C .constructing fs)
      match traceInvoke te fuel (.ctor C []) (some ℓ) [] σ₁ with
      | .outOfFuel => .outOfFuel
      | .stuck m => .stuck m
      | .done (.err ε, σ₂, k) => .done (.err ε, σ₂, [k])
      | .done (.res _, σ₂, k) =>
        match traceRunCtors te fuel rest dCtorPs ℓ args σ₂ with
        | .outOfFuel => .outOfFuel
        | .stuck m => .stuck m
        | .done (o, σ₃, ks) => .done (o, σ₃, k :: ks)
    | _ => .stuck "runCtors base target not constructing"

partial def traceRunDtors (te : TraceEnv) (fuel : Nat)
    (clsList : List ClassKey) (ℓ : Loc) (σ : Store) :
    EvalRes (Outcome × Store × List TraceNode) :=
  match clsList with
  | [] => .done (.res (.val .unit), σ, [])
  | C :: rest =>
    match Store.lookup σ ℓ with
    | some (.obj D₀ _ .destroying fs) =>
      let σ₁ := Store.update σ ℓ (.obj D₀ C .destroying fs)
      match traceInvoke te fuel (.dtor C) (some ℓ) [] σ₁ with
      | .outOfFuel => .outOfFuel
      | .stuck m => .stuck m
      | .done (.err ε, σ₂, k) => .done (.err ε, σ₂, [k])
      | .done (.res _, σ₂, k) =>
        match traceRunDtors te fuel rest ℓ σ₂ with
        | .outOfFuel => .outOfFuel
        | .stuck m => .stuck m
        | .done (o, σ₃, ks) => .done (o, σ₃, k :: ks)
    | _ => .stuck "runDtors target not destroying"

partial def traceInvoke (te : TraceEnv) (fuel : Nat) (sig : Sig)
    (recv? : Option Loc) (args : List Result) (σ : Store) :
    EvalRes (Outcome × Store × TraceNode) :=
  let allArgs := match recv? with
    | none => args.map fmtResult
    | some ℓ => fmtLoc ℓ :: args.map fmtResult
  let subj := s!"{fmtSig sig}({", ".intercalate allArgs})"
  match te.φ.lookup sig with
  | none => .stuck s!"unbound signature '{fmtSig sig}'"
  | some fe =>
    let recvOk := match recv? with
      | none => true
      | some ℓ => hasObjBool σ ℓ
    if !recvOk then
      .done (.err .notLiveObj, σ, mkInvokeNode "Invoke-Err" σ subj (.err .notLiveObj) σ [])
    else
      match Dynamic.bind σ recv? fe.params args with
      | none => .stuck "bind failed during invoke"
      | some (ρ, σ₀, L) =>
        match fuel with
        | 0 => .outOfFuel
        | fuel' + 1 =>
          let bk := lookupBodyKey te.bkm sig
          match traceCmds te fuel' fe bk ρ σ₀ [] 0 fe.body with
          | .outOfFuel => .outOfFuel
          | .stuck m => .stuck m
          | .done (.ret r, _, σ₁, L_blk, kb) =>
            let σ' := Store.free (Store.free σ₁ L_blk) L
            .done (.res r, σ', mkInvokeNode "Invoke" σ subj (.res r) σ' [kb])
          | .done (.normal, _, σ₁, L_blk, kb) =>
            let σ' := Store.free (Store.free σ₁ L_blk) L
            let o := endResult fe
            let rname := match o with | .res _ => "Invoke-End" | .err _ => "Invoke-Err"
            .done (o, σ', mkInvokeNode rname σ subj o σ' [kb])
          | .done (.err ε, _, σ₁, _, kb) =>
            .done (.err ε, σ₁, mkInvokeNode "Invoke-Err" σ subj (.err ε) σ₁ [kb])

end

/-- Run the source-form tracing evaluator on a Bare program `p` with its
`OriginTable` `ot` under budget `fuel`. -/
def traceProgram (fuel : Nat) (p : Bare.Program) (ot : OriginTable) : TraceProgRes :=
  match Bare.Check.check p with
  | .error msg => .staticError msg
  | .ok Δ =>
    match computeInst p with
    | none => .staticError "template instantiation closure failed"
    | some insts =>
      let ct := buildClassTable p insts
      let φ := buildFunTable p ct
      let Δfast := fastDelta φ Δ
      let bkm := buildBodyKeyMap p ct
      let te : TraceEnv := ⟨ct, φ, Δfast, ot, bkm⟩
      match traceInvoke te fuel (.fn "main" []) none [] Store.empty with
      | .done (o, _, tree) => .ok o tree
      | .outOfFuel => .outOfFuel
      | .stuck msg => .stuck msg

/-! ## Board-style derivation renderer -/

namespace Render

private def indexOf (tbl : Array String) (s : String) : Nat :=
  (tbl.findIdx? (· == s)).getD 0

private def insertUniq (tbl : Array String) (s : String) : Array String :=
  if tbl.contains s then tbl else tbl.push s

private def maxSubject : Nat := 40

private structure Tables where
  envs     : Array String := #[]
  stores   : Array String := #[]
  subjects : Array (String × String) := #[]

private partial def collectTables (t : TraceNode) (acc : Tables) : Tables :=
  let acc := t.kids.foldl (fun a k => collectTables k a) acc
  let envs := match t.env? with | some e => insertUniq acc.envs e | none => acc.envs
  let envs := match t.envOut? with | some e => insertUniq envs e | none => envs
  let stores := insertUniq acc.stores t.storeIn
  let stores := match t.storeOut? with | some s => insertUniq stores s | none => stores
  let subjects :=
    if t.subject.length ≤ maxSubject then acc.subjects
    else if acc.subjects.contains (t.kind, t.subject) then acc.subjects
    else acc.subjects.push (t.kind, t.subject)
  ⟨envs, stores, subjects⟩

private abbrev Block := Array String

private def width (b : Block) : Nat := b.foldl (fun w l => max w l.length) 0

private def pad (n : Nat) (s : String) : String := s ++ "".pushn ' ' (n - s.length)

private def centre (n : Nat) (s : String) : String :=
  let left := (n - s.length) / 2
  pad n ("".pushn ' ' left ++ s)

private def hcat2 (gap : Nat) (a b : Block) : Block :=
  (List.range a.size).toArray.map fun i => a[i]! ++ "".pushn ' ' gap ++ b[i]!

private def hcat (gap : Nat) (bs : List Block) : Block :=
  let h := bs.foldl (fun h b => max h b.size) 0
  let padded := bs.map fun b =>
    let w := width b
    Array.replicate (h - b.size) ("".pushn ' ' w) ++ b.map (pad w)
  match padded with
  | [] => #[]
  | b :: bs => bs.foldl (hcat2 gap) b

private def subjectOf (tbl : Tables) (t : TraceNode) : String :=
  if t.subject.length ≤ maxSubject then t.subject
  else
    let same := tbl.subjects.filter (·.1 == t.kind)
    s!"{t.kind}{sub ((same.findIdx? (·.2 == t.subject)).getD 0)}"

private def conclusion (tbl : Tables) (t : TraceNode) : String :=
  let antePrefix := match t.env? with
    | some e => s!"ρ{sub (indexOf tbl.envs e)}, σ{sub (indexOf tbl.stores t.storeIn)}"
    | none => s!"σ{sub (indexOf tbl.stores t.storeIn)}"
  let parts := [some t.outHead,
                t.envOut?.map fun e => s!"ρ{sub (indexOf tbl.envs e)}",
                t.storeOut?.map fun x => s!"σ{sub (indexOf tbl.stores x)}"]
  s!"{antePrefix} ⊢ {subjectOf tbl t} {t.arrow} {", ".intercalate (parts.filterMap id)}"

private def closeRule (rule : String) (w : Nat) (concl : String) (above : Block) : Block :=
  (above.push ("".pushn '─' w ++ s!" ({rule})")).push concl

private partial def renderNode (tbl : Tables) (maxWidth : Nat) (t : TraceNode) :
    StateM (Array Block) Block := do
  let concl := conclusion tbl t
  if t.kids.isEmpty then
    return closeRule t.rule concl.length concl #[]
  let blocks ← t.kids.mapM (renderNode tbl maxWidth)
  let joined := hcat 4 blocks
  let w := max (width joined) concl.length
  if w ≤ maxWidth then
    return closeRule t.rule w concl joined
  let stubs ← (t.kids.zip blocks).mapM fun (k, b) => do
    if k.kids.isEmpty then
      return b
    else
      let n := (← get).size + 1
      modify (·.push b)
      let c := conclusion tbl k
      return #[centre c.length s!"𝒟{sub n}", c]
  let joined := hcat 4 stubs
  let w := max (width joined) concl.length
  return closeRule t.rule w concl joined

private def renderLegend (tbl : Tables) : Block :=
  let col (name : String) (arr : Array String) : Block :=
    (List.range arr.size).toArray.map fun i => s!"{name}{sub i} = {arr[i]!}"
  let l := col "ρ" tbl.envs
  let r := col "σ" tbl.stores
  let h := max l.size r.size
  let grow (b : Block) : Block := b ++ Array.replicate (h - b.size) ""
  let w := width l
  let states := (hcat2 6 ((grow l).map (pad w)) (grow r)).map (fun s => s.trimAsciiEnd.toString)
  let named := ["e", "c", "f"].foldl (init := (#[] : Block)) fun acc k =>
    let same := tbl.subjects.filter (·.1 == k)
    acc ++ (List.range same.size).toArray.map fun i => s!"{k}{sub i} = {same[i]!.2}"
  states ++ named

end Render

/-- Render a derivation tree in board style: legend of `ρᵢ`, `σⱼ`, and long
subjects, followed by the root derivation and any factored wide subtrees `𝒟ₖ`. -/
def renderTrace (root : TraceNode) (maxWidth : Nat := 100) : String :=
  let tbl := Render.collectTables root {}
  let (main, subs) := (Render.renderNode tbl maxWidth root).run #[]
  let named := (List.range subs.size).map fun i =>
    #[s!"𝒟{sub (i + 1)}"] ++ subs[i]!.map ("  " ++ ·)
  let blocks := [main.map ("  " ++ ·)] ++ named
  let fmtBlock (b : Array String) : String :=
    "\n".intercalate (b.toList.map (fun s => s.trimAsciiEnd.toString))
  "\n\n".intercalate (fmtBlock (Render.renderLegend tbl) :: blocks.map fmtBlock)

end CoreCpp.Bare.Trace
