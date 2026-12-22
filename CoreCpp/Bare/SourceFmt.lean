import CoreCpp.Transform
import CoreCpp.Bare.Program

/-!
# Surface Core C++ source-form formatting helpers

Shared source-form printing and `Transform.OriginTable` lookup utilities used
by both the dynamic derivation tracer (`CoreCpp.Bare.Trace`) and the static
type-checking derivation tracer (`CoreCpp.Bare.StaticTrace`).

Every expression, command, type, signature, and header prints in surface
Core C++ syntax — collapsing desugared constructs (`if` without `else`, `for`,
`e->g`, `e->m(ē)`, implicit member fields/calls), restoring recorded
`writtenTy` annotations, and omitting synthetic leading `::` from Bare
qualified names.
-/

namespace CoreCpp.Bare.SourceFmt

open CoreCpp.Bare
open CoreCpp.Transform

/-! ## Subscript digits -/

private def subDigits : Array Char := #['₀','₁','₂','₃','₄','₅','₆','₇','₈','₉']

/-- Format a natural number using Unicode subscript digits (`₀`..`₉`). -/
def sub (n : Nat) : String :=
  (toString n).map fun c => subDigits[c.toNat - '0'.toNat]!

/-! ## `Sig → BodyKey` alignment and origin lookup -/

/-- Map every function, method, constructor, and destructor signature in `Φ(P)`
to its `Transform.BodyKey`, matching `buildFunTable` and
`Transform.transformWithOrigins`. All specializations of a class template share
`ci.pos` and `ci.methods.zipIdx`. -/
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

/-! ## Clean source-form type, operator, and signature formatting -/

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

def fmtParam (p : Bare.Param) : String :=
  s!"{fmtParamTy p.pty} {p.name}"

def fmtParamTys (ps : List Bare.ParamTy) : String :=
  "(" ++ ", ".intercalate (ps.map fmtParamTy) ++ ")"

def fmtArgTys (args : List (Bare.Ty × ValCat)) : String :=
  "(" ++ ", ".intercalate (args.map fun (t, k) =>
    match k with
    | .lv => s!"{fmtTy t} (lvalue)"
    | .pr => s!"{fmtTy t} (prvalue)") ++ ")"

def fmtValCat : ValCat → String
  | .lv => "lv"
  | .pr => "pr"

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

/-- Format a function, method, constructor, or destructor entry as a clean
Core C++ signature header (with parameter names). -/
def fmtFunHeader (fe : FunEntry) : String :=
  let ps := ", ".intercalate (fe.params.map fmtParam)
  match fe.sig with
  | .fn f _ => s!"{fmtParamTy fe.ret} {f}({ps})"
  | .method c m _ => s!"{fmtParamTy fe.ret} {fmtClassKey c}::{fmtMethodName m}({ps})"
  | .ctor c _ => s!"{fmtClassKey c}::{c.qn.name}({ps})"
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

/-! ## Source-form expression and command pretty-printing -/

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
  | .unop .neg (.unop .neg inner) =>
    s!"-({printSourceExpr ot bk (path ++ [0]) (.unop .neg inner)})"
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
    let lhsStr := match lhs with
      | .cond .. => s!"({printSourceExpr ot bk (path ++ [0]) lhs})"
      | _ => printSourceExpr ot bk (path ++ [0]) lhs
    s!"{lhsStr} = {printSourceExpr ot bk (path ++ [1]) rhs};"
  | .exprStmt e => s!"{printSourceExpr ot bk (path ++ [0]) e};"
  | .delete e _ => s!"delete {printSourceExpr ot bk (path ++ [0]) e};"
  | .deleteArr e => s!"delete[] {printSourceExpr ot bk (path ++ [0]) e};"

end

end CoreCpp.Bare.SourceFmt
