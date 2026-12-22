import CoreCpp.Transform
import CoreCpp.Bare.Check
import CoreCpp.Bare.StaticTraceAdmissible
import CoreCpp.Bare.SourceFmt
import CoreCpp.Bare.DerivRender

/-!
# Source-form static semantics tracer and derivation renderer

Type-checks a Bare Core C++ program alongside its `Transform.OriginTable` and
produces a board-style natural semantics static derivation tree in **surface
Core C++ source form**:

* Every desugared surface form (`if` without `else`, `for`, `e->g`, `e->m(ē)`,
  implicit member field `g`, implicit member call `m(ē)`) is collapsed via the
  admissible typing rules proved in `CoreCpp.Bare.StaticTraceAdmissible`.
* Every expression, command, type, environment, and signature prints in surface
  Core C++ syntax without synthetic leading `::`.
* On static type errors, produces the partial derivation tree up to the exact
  failing judgment (`✗`) along with structured C++17 comparison diagnostics.
-/

namespace CoreCpp.Bare.StaticTrace

open CoreCpp.Bare
open CoreCpp.Bare.Static
open CoreCpp.Bare.Check
open CoreCpp.Bare.SourceFmt
open CoreCpp.Bare.DerivRender
open CoreCpp.Transform

/-! ## Derivation tree and result types -/

/-- Structured conclusion of one static derivation node. -/
inductive StaticNodeKind where
  | expr (env : String) (subject : String) (ty? : Option (String × ValCat))
  | cmd (envIn : String) (subject : String) (envOut? : Option String)
  | cmds (envIn : String) (subject : String) (envOut? : Option String)
  | body (header : String) (ok : Bool)
  | wf (ok : Bool)
  | prog (ok : Bool)
  deriving Repr, Inhabited

/-- One node in the source-form static semantics derivation tree. -/
structure StaticNode where
  rule  : String
  isErr : Bool := false
  kind  : StaticNodeKind
  kids  : List StaticNode := []
  deriving Repr, Inhabited

/-- Concise summary of a class or specialization for the static legend. -/
structure ClassSummary where
  name   : String
  base?  : Option String
  fields : List String
  deriving Repr, Inhabited

/-- Program-level static metadata (`𝒞`, `Inst`) for legend display. -/
structure StaticMeta where
  classes : List ClassSummary := []
  insts   : List String := []
  deriving Repr, Inhabited

/-- Structured diagnostic describing the exact failing static judgment. -/
structure StaticFailInfo where
  whereIn  : String
  envStr?  : Option String := none
  subject? : Option String := none
  isCmd    : Bool := false
  rule     : String
  message  : String
  deriving Repr, Inhabited

/-- Whole-program static tracing result. -/
inductive StaticTraceRes where
  | ok (Δ : Delta) (tree : StaticNode) (smeta : StaticMeta)
  | staticError (fail : StaticFailInfo) (tree? : Option StaticNode) (smeta : StaticMeta)

/-! ## Environment and class summary formatting -/

/-- Format a typing environment `Γ` in chronological declaration order
(parameters first in order, then local declarations in order). -/
def fmtTyEnv (Γ : TyEnv) : String :=
  let entries := Γ.reverse.map fun (x, τ) => s!"{x} : {SourceFmt.fmtTy τ}"
  "[" ++ ", ".intercalate entries ++ "]"

/-- Build an initial parameter environment whose reverse prints parameters in
source declaration order while preserving identical `TyEnv.lookup` behavior
(since `WellFormed` guarantees distinct parameter names). -/
def initParamEnv (ps : List Bare.Param) : TyEnv :=
  (ps.map fun p => (p.name, p.pty.ty)).reverse

private def buildStaticMeta (ct : ClassTable) (insts : List ClassKey) : StaticMeta :=
  let classes := ct.map fun ci =>
    { name := fmtClassKey ci.key
      base? := ci.base.map fmtClassKey
      fields := ci.fields.map fun f => s!"{f.name} : {SourceFmt.fmtTy f.ty}" }
  { classes, insts := insts.map fmtClassKey }

/-! ## Node constructors -/

private def mkExprOk (rule : String) (Γ : TyEnv) (subj : String)
    (τ : Bare.Ty) (k : ValCat) (kids : List StaticNode) : StaticNode :=
  { rule, isErr := false, kind := .expr (fmtTyEnv Γ) subj (some (SourceFmt.fmtTy τ, k)), kids }

private def mkExprErr (rule : String) (Γ : TyEnv) (subj : String)
    (kids : List StaticNode) : StaticNode :=
  { rule, isErr := true, kind := .expr (fmtTyEnv Γ) subj none, kids }

private def mkCmdOk (rule : String) (Γ : TyEnv) (subj : String)
    (Γ' : TyEnv) (kids : List StaticNode) : StaticNode :=
  { rule, isErr := false, kind := .cmd (fmtTyEnv Γ) subj (some (fmtTyEnv Γ')), kids }

private def mkCmdErr (rule : String) (Γ : TyEnv) (subj : String)
    (kids : List StaticNode) : StaticNode :=
  { rule, isErr := true, kind := .cmd (fmtTyEnv Γ) subj none, kids }

private def mkCmdsOk (rule : String) (Γ : TyEnv) (subj : String)
    (Γ' : TyEnv) (kids : List StaticNode) : StaticNode :=
  { rule, isErr := false, kind := .cmds (fmtTyEnv Γ) subj (some (fmtTyEnv Γ')), kids }

private def mkCmdsErr (rule : String) (Γ : TyEnv) (subj : String)
    (kids : List StaticNode) : StaticNode :=
  { rule, isErr := true, kind := .cmds (fmtTyEnv Γ) subj none, kids }

/-! ## Source-form overload resolution (mirroring `Bare.Check`) -/

private def resolveFnSrc (fp : FlatProgram) (ct : ClassTable) (pos : DeclPos)
    (curCls : Option ClassKey) (f : String) (args : List (Bare.Ty × ValCat)) :
    Except String (List Bare.ParamTy × Bare.Ty) := do
  if f == "main" then
    throw "cannot call 'main': C++17 ([basic.start.main] ¶3) forbids calling 'main', and Core C++ rejects it"
  let cands := fp.fns.filter fun d =>
    d.ns == [] && d.name == f && d.pos ≤ pos &&
    argsAcceptBool ct pos curCls (d.params.map (·.pty)) args
  match cands with
  | [] =>
    throw s!"no viable overload of function '{f}' for arguments {SourceFmt.fmtArgTys args} (C++17 rejects calls with no viable candidate, and Core C++ allows only exact value conversions, nullptr conversion and derived-to-base pointer conversion)"
  | d :: rest =>
    let ps := d.params.map (·.pty)
    if rest.all (fun d' => d'.params.map (·.pty) == ps) then
      .ok (ps, d.ret)
    else
      throw s!"ambiguous call to function '{f}' with arguments {SourceFmt.fmtArgTys args}: C++17 may rank multiple viable overloads by conversion sequences, whereas Core C++ requires a unique viable candidate"

private def resolveMethodSrc (ct : ClassTable) (pos : DeclPos) (curCls : Option ClassKey)
    (owner : ClassKey) (label : String) (ms : List MethodInfo)
    (args : List (Bare.Ty × ValCat)) : Except String MethodInfo := do
  let viable := ms.filter fun md => argsAcceptBool ct pos curCls md.paramTys args
  match viable with
  | [] =>
    throw s!"no viable overload of '{fmtClassKey owner}::{label}' for arguments {SourceFmt.fmtArgTys args}"
  | md :: rest =>
    if rest.all (fun md' => md'.paramTys == md.paramTys) then
      .ok md
    else
      throw s!"ambiguous call to '{fmtClassKey owner}::{label}' with arguments {SourceFmt.fmtArgTys args}: C++17 may rank multiple viable overloads by conversion sequences, whereas Core C++ requires a unique viable candidate"

/-! ## Tracing expression and command type checkers -/

private structure StaticEnv where
  fp    : FlatProgram
  ct    : ClassTable
  ot    : OriginTable
  entry : FunEntry
  bk    : BodyKey
  hdr   : String

private inductive ExprRes where
  | ok (ty : Bare.Ty) (cat : ValCat) (m : DeltaMap) (node : StaticNode)
  | err (fail : StaticFailInfo) (node : StaticNode)
  deriving Inhabited

private inductive ExprsRes where
  | ok (args : List (Bare.Ty × ValCat)) (m : DeltaMap) (nodes : List StaticNode)
  | err (fail : StaticFailInfo) (nodes : List StaticNode)
  deriving Inhabited

private inductive CmdRes where
  | ok (Γ' : TyEnv) (m : DeltaMap) (node : StaticNode)
  | err (fail : StaticFailInfo) (node : StaticNode)
  deriving Inhabited

private def mkExprFail (se : StaticEnv) (Γ : TyEnv) (subj rule msg : String)
    (kids : List StaticNode) : ExprRes :=
  let info : StaticFailInfo :=
    { whereIn := se.hdr, envStr? := some (fmtTyEnv Γ), subject? := some subj,
      isCmd := false, rule, message := msg }
  .err info (mkExprErr rule Γ subj kids)

private def mkCmdFail (se : StaticEnv) (Γ : TyEnv) (subj rule msg : String)
    (kids : List StaticNode) : CmdRes :=
  let info : StaticFailInfo :=
    { whereIn := se.hdr, envStr? := some (fmtTyEnv Γ), subject? := some subj,
      isCmd := true, rule, message := msg }
  .err info (mkCmdErr rule Γ subj kids)

mutual

/-- Trace static expression checking in Core C++ surface form, collapsing
`e->g`, `e->m(ē)`, implicit member fields `g`, and implicit member calls
`m(ē)` via the admissible rules in `CoreCpp.Bare.StaticTraceAdmissible`. -/
partial def traceExpr (se : StaticEnv) (Γ : TyEnv) (path : AstPath) (e : Bare.Expr) : ExprRes :=
  let subj := printSourceExpr se.ot se.bk path e
  let orig := lookupOrigin se.ot se.bk path
  let ct := se.ct
  let fp := se.fp
  let entry := se.entry
  match e with
  | .intLit z =>
    if z ≤ 2147483647 then
      .ok .int .pr [] (mkExprOk "T-Int" Γ subj .int .pr [])
    else
      mkExprFail se Γ subj "T-Int-Err"
        s!"integer literal {z} exceeds 32 bit signed int range (2147483647): C++17 promotes larger literals to wider integer types, whereas Core C++ has only 32 bit signed int"
        []
  | .boolLit _ =>
    .ok .bool .pr [] (mkExprOk "T-Bool" Γ subj .bool .pr [])
  | .nullptr =>
    .ok .nullT .pr [] (mkExprOk "T-Null" Γ subj .nullT .pr [])
  | .var x =>
    match Γ.lookup x with
    | some τ => .ok τ .lv [] (mkExprOk "T-Var" Γ subj τ .lv [])
    | none =>
      mkExprFail se Γ subj "T-Var-Err"
        s!"unbound variable '{x}' (rejected by both C++17 and Core C++)" []
  | .this =>
    match entry.ownerCls with
    | some C => .ok (.ptr C.toTy) .pr [] (mkExprOk "T-This" Γ subj (.ptr C.toTy) .pr [])
    | none =>
      mkExprFail se Γ subj "T-This-Err"
        "'this' used outside a non-static member body (rejected by both C++17 and Core C++)" []
  | .unop .neg e₁ =>
    match traceExpr se Γ (path ++ [0]) e₁ with
    | .err f k => .err f (mkExprErr "T-Neg-Err" Γ subj [k])
    | .ok τ _ m k =>
      if τ == .int then .ok .int .pr m (mkExprOk "T-Neg" Γ subj .int .pr [k])
      else mkExprFail se Γ subj "T-Neg-Err"
        s!"unary '-' requires 'int', got '{SourceFmt.fmtTy τ}' (C++17 allows integral promotions such as 'bool' to 'int', whereas Core C++ forbids implicit bool-to-int conversion)"
        [k]
  | .unop .not e₁ =>
    match traceExpr se Γ (path ++ [0]) e₁ with
    | .err f k => .err f (mkExprErr "T-Not-Err" Γ subj [k])
    | .ok τ _ m k =>
      if τ == .bool then .ok .bool .pr m (mkExprOk "T-Not" Γ subj .bool .pr [k])
      else mkExprFail se Γ subj "T-Not-Err"
        s!"unary '!' requires 'bool', got '{SourceFmt.fmtTy τ}' (C++17 contextually converts integers and pointers to 'bool', whereas Core C++ forbids implicit conversion to 'bool')"
        [k]
  | .deref e₁ =>
    match traceExpr se Γ (path ++ [0]) e₁ with
    | .err f k => .err f (mkExprErr "T-Deref-Err" Γ subj [k])
    | .ok τ _ m k =>
      match τ with
      | .ptr t =>
        if isValidTy ct t then .ok t .lv m (mkExprOk "T-Deref" Γ subj t .lv [k])
        else mkExprFail se Γ subj "T-Deref-Err"
          s!"cannot dereference pointer to invalid type '{SourceFmt.fmtTy t}'" [k]
      | _ =>
        mkExprFail se Γ subj "T-Deref-Err"
          s!"cannot dereference non-pointer type '{SourceFmt.fmtTy τ}' (rejected by both C++17 and Core C++)" [k]
  | .field recv g =>
    -- Admissible T-MemberField: `g` desugared from `(*this).g`
    match orig, recv with
    | some .memberField, .deref .this =>
      match entry.ownerCls with
      | none =>
        mkExprFail se Γ subj "T-MemberField-Err"
          "'this' used outside a non-static member body (rejected by both C++17 and Core C++)" []
      | some κ =>
        if !isValidTy ct κ.toTy then
          mkExprFail se Γ subj "T-MemberField-Err"
            s!"cannot dereference pointer to invalid type '{fmtClassKey κ}'" []
        else if !ct.complete κ entry.pos entry.ownerCls then
          mkExprFail se Γ subj "T-MemberField-Err"
            s!"member access '.{g}' on incomplete class '{fmtClassKey κ}' (rejected by C++17 [class.mem], and Core C++ checks completeness at the template definition point)" []
        else match ct.memberLookup κ g with
        | some (.field S fi) =>
          if !accessibleBool entry.ownerCls S fi.vis then
            mkExprFail se Γ subj "T-MemberField-Err"
              s!"field '{fmtClassKey S}::{g}' is private and inaccessible here (rejected by both C++17 and Core C++)" []
          else
            .ok fi.ty .lv [] (mkExprOk "T-MemberField" Γ subj fi.ty .lv [])
        | some (.methods S _) =>
          mkExprFail se Γ subj "T-MemberField-Err"
            s!"'{fmtClassKey S}::{g}' is a method, not a field (rejected by both C++17 and Core C++)" []
        | none =>
          mkExprFail se Γ subj "T-MemberField-Err"
            s!"class '{fmtClassKey κ}' has no member named '{g}' (rejected by both C++17 and Core C++)" []
    -- Admissible T-Arrow: `e->g` desugared from `(*e).g`
    | some .arrowField, .deref inner =>
      match traceExpr se Γ (path ++ [0, 0]) inner with
      | .err f k => .err f (mkExprErr "T-Arrow-Err" Γ subj [k])
      | .ok τ _ m k =>
        match τ with
        | .ptr (.cls qn ts) =>
          let κ : ClassKey := ⟨qn, ts⟩
          if !isValidTy ct (.cls qn ts) then
            mkExprFail se Γ subj "T-Arrow-Err"
              s!"cannot dereference pointer to invalid type '{fmtClassKey κ}'" [k]
          else if !ct.complete κ entry.pos entry.ownerCls then
            mkExprFail se Γ subj "T-Arrow-Err"
              s!"member access '->{g}' on incomplete class '{fmtClassKey κ}' (rejected by C++17 [class.mem], and Core C++ checks completeness at the template definition point)" [k]
          else match ct.memberLookup κ g with
          | some (.field S fi) =>
            if !accessibleBool entry.ownerCls S fi.vis then
              mkExprFail se Γ subj "T-Arrow-Err"
                s!"field '{fmtClassKey S}::{g}' is private and inaccessible here (rejected by both C++17 and Core C++)" [k]
            else
              .ok fi.ty .lv m (mkExprOk "T-Arrow" Γ subj fi.ty .lv [k])
          | some (.methods S _) =>
            mkExprFail se Γ subj "T-Arrow-Err"
              s!"'{fmtClassKey S}::{g}' is a method, not a field (rejected by both C++17 and Core C++)" [k]
          | none =>
            mkExprFail se Γ subj "T-Arrow-Err"
              s!"class '{fmtClassKey κ}' has no member named '{g}' (rejected by both C++17 and Core C++)" [k]
        | .ptr t =>
          if !isValidTy ct t then
            mkExprFail se Γ subj "T-Arrow-Err"
              s!"cannot dereference pointer to invalid type '{SourceFmt.fmtTy t}'" [k]
          else
            mkExprFail se Γ subj "T-Arrow-Err"
              s!"member access '->{g}' requires a pointer to a class object, got '{SourceFmt.fmtTy τ}' (rejected by both C++17 and Core C++)" [k]
        | _ =>
          mkExprFail se Γ subj "T-Arrow-Err"
            s!"cannot dereference non-pointer type '{SourceFmt.fmtTy τ}' in '->{g}' (rejected by both C++17 and Core C++)" [k]
    -- Ordinary dot field access `e.g`
    | _, _ =>
      match traceExpr se Γ (path ++ [0]) recv with
      | .err f k => .err f (mkExprErr "T-Field-Err" Γ subj [k])
      | .ok τ _ m k =>
        match τ with
        | .cls qn ts =>
          let κ : ClassKey := ⟨qn, ts⟩
          if !ct.complete κ entry.pos entry.ownerCls then
            mkExprFail se Γ subj "T-Field-Err"
              s!"member access '.{g}' on incomplete class '{fmtClassKey κ}' (rejected by C++17 [class.mem], and Core C++ checks completeness at the template definition point)" [k]
          else match ct.memberLookup κ g with
          | some (.field S fi) =>
            if !accessibleBool entry.ownerCls S fi.vis then
              mkExprFail se Γ subj "T-Field-Err"
                s!"field '{fmtClassKey S}::{g}' is private and inaccessible here (rejected by both C++17 and Core C++)" [k]
            else
              .ok fi.ty .lv m (mkExprOk "T-Field" Γ subj fi.ty .lv [k])
          | some (.methods S _) =>
            mkExprFail se Γ subj "T-Field-Err"
              s!"'{fmtClassKey S}::{g}' is a method, not a field (rejected by both C++17 and Core C++)" [k]
          | none =>
            mkExprFail se Γ subj "T-Field-Err"
              s!"class '{fmtClassKey κ}' has no member named '{g}' (rejected by both C++17 and Core C++)" [k]
        | _ =>
          mkExprFail se Γ subj "T-Field-Err"
            s!"member access '.{g}' requires a class object, got '{SourceFmt.fmtTy τ}' (rejected by both C++17 and Core C++)" [k]
  | .binop op e₁ e₂ ι =>
    match traceExpr se Γ (path ++ [0]) e₁ with
    | .err f k₁ => .err f (mkExprErr "T-BinOp-Err" Γ subj [k₁])
    | .ok τ₁ _ m₁ k₁ =>
      match traceExpr se Γ (path ++ [1]) e₂ with
      | .err f k₂ => .err f (mkExprErr "T-BinOp-Err" Γ subj [k₁, k₂])
      | .ok τ₂ k₂ m₂ k₂Node =>
        match τ₁ with
        | .cls qn ts =>
          let κ : ClassKey := ⟨qn, ts⟩
          if !ct.complete κ entry.pos entry.ownerCls then
            mkExprFail se Γ subj "T-OpMember-Err"
              s!"operator '{fmtBinOp op}' on incomplete class '{fmtClassKey κ}'" [k₁, k₂Node]
          else match ct.opLookup κ (.op op) with
          | none =>
            mkExprFail se Γ subj "T-OpMember-Err"
              s!"class '{fmtClassKey κ}' declares no 'operator{fmtBinOp op}' (rejected by both C++17 and Core C++)" [k₁, k₂Node]
          | some (S, ms) =>
            match resolveMethodSrc ct entry.pos entry.ownerCls S s!"operator{fmtBinOp op}" ms [(τ₂, k₂)] with
            | .error msg => mkExprFail se Γ subj "T-OpMember-Err" msg [k₁, k₂Node]
            | .ok md =>
              if !accessibleBool entry.ownerCls S md.vis then
                mkExprFail se Γ subj "T-OpMember-Err"
                  s!"'{fmtClassKey S}::operator{fmtBinOp op}' is private and inaccessible here (rejected by both C++17 and Core C++)" [k₁, k₂Node]
              else
                let res := Res.opMember (.method S (.op op) md.paramTys)
                let cat := ParamTy.valCat md.ret
                .ok md.ret.ty cat (((entry.sig, ι), res) :: m₁ ++ m₂)
                  (mkExprOk "T-OpMember" Γ subj md.ret.ty cat [k₁, k₂Node])
        | _ =>
          if BinOp.isArith op then
            if τ₁ == .int && τ₂ == .int then
              .ok .int .pr (((entry.sig, ι), .builtinOp op) :: m₁ ++ m₂)
                (mkExprOk "T-BinOp-Arith" Γ subj .int .pr [k₁, k₂Node])
            else
              mkExprFail se Γ subj "T-BinOp-Err"
                s!"arithmetic operator '{fmtBinOp op}' requires two 'int' operands, got '{SourceFmt.fmtTy τ₁}' and '{SourceFmt.fmtTy τ₂}' (C++17 allows pointer arithmetic and bool-to-int promotion, whereas Core C++ forbids both)"
                [k₁, k₂Node]
          else if BinOp.isRel op then
            if τ₁ == .int && τ₂ == .int then
              .ok .bool .pr (((entry.sig, ι), .builtinOp op) :: m₁ ++ m₂)
                (mkExprOk "T-BinOp-Rel" Γ subj .bool .pr [k₁, k₂Node])
            else
              mkExprFail se Γ subj "T-BinOp-Err"
                s!"relational operator '{fmtBinOp op}' requires two 'int' operands, got '{SourceFmt.fmtTy τ₁}' and '{SourceFmt.fmtTy τ₂}' (C++17 permits relational comparison on pointers and booleans, whereas Core C++ rejects it because comparing unrelated pointers is unspecified)"
                [k₁, k₂Node]
          else if BinOp.isEq op then
            if (τ₁ == .int || τ₁ == .bool || τ₁ == .nullT) && τ₁ == τ₂ then
              .ok .bool .pr (((entry.sig, ι), .builtinOp op) :: m₁ ++ m₂)
                (mkExprOk "T-BinOp-Eq" Γ subj .bool .pr [k₁, k₂Node])
            else match compositePtr? ct entry.pos entry.ownerCls τ₁ τ₂ with
            | some _ =>
              .ok .bool .pr (((entry.sig, ι), .builtinOp op) :: m₁ ++ m₂)
                (mkExprOk "T-BinOp-Eq-Ptr" Γ subj .bool .pr [k₁, k₂Node])
            | none =>
              mkExprFail se Γ subj "T-BinOp-Err"
                s!"equality operator '{fmtBinOp op}' cannot compare '{SourceFmt.fmtTy τ₁}' and '{SourceFmt.fmtTy τ₂}' (Core C++ allows equal basic types, nullptr_t, or pointers with a composite pointer type)"
                [k₁, k₂Node]
          else
            mkExprFail se Γ subj "T-BinOp-Err" s!"unsupported binary operator '{fmtBinOp op}'" [k₁, k₂Node]
  | .and e₁ e₂ =>
    match traceExpr se Γ (path ++ [0]) e₁ with
    | .err f k₁ => .err f (mkExprErr "T-And-Err" Γ subj [k₁])
    | .ok τ₁ _ m₁ k₁ =>
      match traceExpr se Γ (path ++ [1]) e₂ with
      | .err f k₂ => .err f (mkExprErr "T-And-Err" Γ subj [k₁, k₂])
      | .ok τ₂ _ m₂ k₂ =>
        if τ₁ == .bool && τ₂ == .bool then
          .ok .bool .pr (m₁ ++ m₂) (mkExprOk "T-And" Γ subj .bool .pr [k₁, k₂])
        else
          mkExprFail se Γ subj "T-And-Err"
            s!"logical '&&' requires two 'bool' operands, got '{SourceFmt.fmtTy τ₁}' and '{SourceFmt.fmtTy τ₂}' (C++17 contextually converts integers and pointers to 'bool', whereas Core C++ requires 'bool')"
            [k₁, k₂]
  | .or e₁ e₂ =>
    match traceExpr se Γ (path ++ [0]) e₁ with
    | .err f k₁ => .err f (mkExprErr "T-Or-Err" Γ subj [k₁])
    | .ok τ₁ _ m₁ k₁ =>
      match traceExpr se Γ (path ++ [1]) e₂ with
      | .err f k₂ => .err f (mkExprErr "T-Or-Err" Γ subj [k₁, k₂])
      | .ok τ₂ _ m₂ k₂ =>
        if τ₁ == .bool && τ₂ == .bool then
          .ok .bool .pr (m₁ ++ m₂) (mkExprOk "T-Or" Γ subj .bool .pr [k₁, k₂])
        else
          mkExprFail se Γ subj "T-Or-Err"
            s!"logical '||' requires two 'bool' operands, got '{SourceFmt.fmtTy τ₁}' and '{SourceFmt.fmtTy τ₂}' (C++17 contextually converts integers and pointers to 'bool', whereas Core C++ requires 'bool')"
            [k₁, k₂]
  | .cond e₁ e₂ e₃ ι =>
    match traceExpr se Γ (path ++ [0]) e₁ with
    | .err f k₁ => .err f (mkExprErr "T-Cond-Err" Γ subj [k₁])
    | .ok τ₁ _ m₁ k₁ =>
      if τ₁ != .bool then
        mkExprFail se Γ subj "T-Cond-Err"
          s!"conditional condition requires 'bool', got '{SourceFmt.fmtTy τ₁}' (C++17 contextually converts to 'bool', whereas Core C++ requires 'bool')"
          [k₁]
      else match traceExpr se Γ (path ++ [1]) e₂ with
      | .err f k₂ => .err f (mkExprErr "T-Cond-Err" Γ subj [k₁, k₂])
      | .ok τ₂ c₂ m₂ k₂ =>
        match traceExpr se Γ (path ++ [2]) e₃ with
        | .err f k₃ => .err f (mkExprErr "T-Cond-Err" Γ subj [k₁, k₂, k₃])
        | .ok τ₃ c₃ m₃ k₃ =>
          let tail := m₁ ++ m₂ ++ m₃
          if τ₂ == .void && τ₃ == .void then
            .ok .void .pr (((entry.sig, ι), .condCat .pr) :: tail)
              (mkExprOk "T-Cond-Void" Γ subj .void .pr [k₁, k₂, k₃])
          else if τ₂ == τ₃ && c₂ == .lv && c₃ == .lv && τ₂ != .void then
            .ok τ₂ .lv (((entry.sig, ι), .condCat .lv) :: tail)
              (mkExprOk "T-Cond-Lval" Γ subj τ₂ .lv [k₁, k₂, k₃])
          else if (τ₂ == .int || τ₂ == .bool || τ₂ == .nullT) && τ₂ == τ₃ then
            .ok τ₂ .pr (((entry.sig, ι), .condCat .pr) :: tail)
              (mkExprOk "T-Cond-Pr" Γ subj τ₂ .pr [k₁, k₂, k₃])
          else match compositePtr? ct entry.pos entry.ownerCls τ₂ τ₃ with
          | some τc =>
            .ok τc .pr (((entry.sig, ι), .condCat .pr) :: tail)
              (mkExprOk "T-Cond-Ptr" Γ subj τc .pr [k₁, k₂, k₃])
          | none =>
            mkExprFail se Γ subj "T-Cond-Err"
              s!"incompatible conditional branches '{SourceFmt.fmtTy τ₂}' and '{SourceFmt.fmtTy τ₃}'"
              [k₁, k₂, k₃]
  | .call f es ι =>
    match traceExprs se Γ path 0 es with
    | .err fInfo ks => .err fInfo (mkExprErr "T-Call-Err" Γ subj ks)
    | .ok args mArgs ks =>
      match resolveFnSrc fp ct entry.pos entry.ownerCls f args with
      | .error msg => mkExprFail se Γ subj "T-Call-Err" msg ks
      | .ok (ps, ret) =>
        .ok ret .pr (((entry.sig, ι), .fnCall (.fn f ps)) :: mArgs)
          (mkExprOk "T-Call" Γ subj ret .pr ks)
  | .methodCall recv m es ι =>
    -- Admissible T-MemberCall: `m(ē)` desugared from `(*this).m(ē)`
    match orig, recv with
    | some .memberCall, .deref .this =>
      match entry.ownerCls with
      | none =>
        mkExprFail se Γ subj "T-MemberCall-Err"
          "'this' used outside a non-static member body (rejected by both C++17 and Core C++)" []
      | some κ =>
        if !isValidTy ct κ.toTy then
          mkExprFail se Γ subj "T-MemberCall-Err"
            s!"cannot dereference pointer to invalid type '{fmtClassKey κ}'" []
        else if !ct.complete κ entry.pos entry.ownerCls then
          mkExprFail se Γ subj "T-MemberCall-Err"
            s!"method call '{m}(...)' on incomplete class '{fmtClassKey κ}'" []
        else match traceExprs se Γ path 1 es with
        | .err fInfo ks => .err fInfo (mkExprErr "T-MemberCall-Err" Γ subj ks)
        | .ok args mArgs ks =>
          match ct.memberLookup κ m with
          | some (.methods S ms) =>
            match resolveMethodSrc ct entry.pos entry.ownerCls S m ms args with
            | .error msg => mkExprFail se Γ subj "T-MemberCall-Err" msg ks
            | .ok md =>
              if !accessibleBool entry.ownerCls S md.vis then
                mkExprFail se Γ subj "T-MemberCall-Err"
                  s!"method '{fmtClassKey S}::{m}' is private and inaccessible here (rejected by both C++17 and Core C++)" ks
              else
                let isV := ct.virt S (.ident m) md.paramTys
                let res := if isV
                  then Res.methodVirtual (.method S (.ident m) md.paramTys)
                  else Res.methodStatic (.method S (.ident m) md.paramTys)
                let cat := ParamTy.valCat md.ret
                let rname := if isV then "T-MemberCall-Virtual" else "T-MemberCall"
                .ok md.ret.ty cat (((entry.sig, ι), res) :: mArgs)
                  (mkExprOk rname Γ subj md.ret.ty cat ks)
          | some (.field S _) =>
            mkExprFail se Γ subj "T-MemberCall-Err"
              s!"'{fmtClassKey S}::{m}' is a field, not a method (rejected by both C++17 and Core C++)" ks
          | none =>
            mkExprFail se Γ subj "T-MemberCall-Err"
              s!"class '{fmtClassKey κ}' has no member named '{m}' (rejected by both C++17 and Core C++)" ks
    -- Admissible T-ArrowCall: `e->m(ē)` desugared from `(*e).m(ē)`
    | some .arrowCall, .deref inner =>
      match traceExpr se Γ (path ++ [0, 0]) inner with
      | .err fInfo kr => .err fInfo (mkExprErr "T-ArrowCall-Err" Γ subj [kr])
      | .ok τ _ mRecv kr =>
        match τ with
        | .ptr (.cls qn ts) =>
          let κ : ClassKey := ⟨qn, ts⟩
          if !isValidTy ct (.cls qn ts) then
            mkExprFail se Γ subj "T-ArrowCall-Err"
              s!"cannot dereference pointer to invalid type '{fmtClassKey κ}'" [kr]
          else if !ct.complete κ entry.pos entry.ownerCls then
            mkExprFail se Γ subj "T-ArrowCall-Err"
              s!"method call '->{m}(...)' on incomplete class '{fmtClassKey κ}'" [kr]
          else match traceExprs se Γ path 1 es with
          | .err fInfo ks => .err fInfo (mkExprErr "T-ArrowCall-Err" Γ subj (kr :: ks))
          | .ok args mArgs ks =>
            match ct.memberLookup κ m with
            | some (.methods S ms) =>
              match resolveMethodSrc ct entry.pos entry.ownerCls S m ms args with
              | .error msg => mkExprFail se Γ subj "T-ArrowCall-Err" msg (kr :: ks)
              | .ok md =>
                if !accessibleBool entry.ownerCls S md.vis then
                  mkExprFail se Γ subj "T-ArrowCall-Err"
                    s!"method '{fmtClassKey S}::{m}' is private and inaccessible here (rejected by both C++17 and Core C++)" (kr :: ks)
                else
                  let isV := ct.virt S (.ident m) md.paramTys
                  let res := if isV
                    then Res.methodVirtual (.method S (.ident m) md.paramTys)
                    else Res.methodStatic (.method S (.ident m) md.paramTys)
                  let cat := ParamTy.valCat md.ret
                  let rname := if isV then "T-ArrowCall-Virtual" else "T-ArrowCall"
                  .ok md.ret.ty cat (((entry.sig, ι), res) :: mRecv ++ mArgs)
                    (mkExprOk rname Γ subj md.ret.ty cat (kr :: ks))
            | some (.field S _) =>
              mkExprFail se Γ subj "T-ArrowCall-Err"
                s!"'{fmtClassKey S}::{m}' is a field, not a method (rejected by both C++17 and Core C++)" (kr :: ks)
            | none =>
              mkExprFail se Γ subj "T-ArrowCall-Err"
                s!"class '{fmtClassKey κ}' has no member named '{m}' (rejected by both C++17 and Core C++)" (kr :: ks)
        | .ptr t =>
          if !isValidTy ct t then
            mkExprFail se Γ subj "T-ArrowCall-Err"
              s!"cannot dereference pointer to invalid type '{SourceFmt.fmtTy t}'" [kr]
          else
            mkExprFail se Γ subj "T-ArrowCall-Err"
              s!"method call '->{m}(...)' requires a pointer to a class object, got '{SourceFmt.fmtTy τ}' (rejected by both C++17 and Core C++)" [kr]
        | _ =>
          mkExprFail se Γ subj "T-ArrowCall-Err"
            s!"cannot dereference non-pointer type '{SourceFmt.fmtTy τ}' in '->{m}(...)' (rejected by both C++17 and Core C++)" [kr]
    -- Ordinary dot method call `e.m(ē)`
    | _, _ =>
      match traceExpr se Γ (path ++ [0]) recv with
      | .err fInfo kr => .err fInfo (mkExprErr "T-MethodCall-Err" Γ subj [kr])
      | .ok τ _ mRecv kr =>
        match τ with
        | .cls qn ts =>
          let κ : ClassKey := ⟨qn, ts⟩
          if !ct.complete κ entry.pos entry.ownerCls then
            mkExprFail se Γ subj "T-MethodCall-Err"
              s!"method call '.{m}(...)' on incomplete class '{fmtClassKey κ}'" [kr]
          else match traceExprs se Γ path 1 es with
          | .err fInfo ks => .err fInfo (mkExprErr "T-MethodCall-Err" Γ subj (kr :: ks))
          | .ok args mArgs ks =>
            match ct.memberLookup κ m with
            | some (.methods S ms) =>
              match resolveMethodSrc ct entry.pos entry.ownerCls S m ms args with
              | .error msg => mkExprFail se Γ subj "T-MethodCall-Err" msg (kr :: ks)
              | .ok md =>
                if !accessibleBool entry.ownerCls S md.vis then
                  mkExprFail se Γ subj "T-MethodCall-Err"
                    s!"method '{fmtClassKey S}::{m}' is private and inaccessible here (rejected by both C++17 and Core C++)" (kr :: ks)
                else
                  let isV := ct.virt S (.ident m) md.paramTys
                  let res := if isV
                    then Res.methodVirtual (.method S (.ident m) md.paramTys)
                    else Res.methodStatic (.method S (.ident m) md.paramTys)
                  let cat := ParamTy.valCat md.ret
                  let rname := if isV then "T-MethodCall-Virtual" else "T-MethodCall"
                  .ok md.ret.ty cat (((entry.sig, ι), res) :: mRecv ++ mArgs)
                    (mkExprOk rname Γ subj md.ret.ty cat (kr :: ks))
            | some (.field S _) =>
              mkExprFail se Γ subj "T-MethodCall-Err"
                s!"'{fmtClassKey S}::{m}' is a field, not a method (rejected by both C++17 and Core C++)" (kr :: ks)
            | none =>
              mkExprFail se Γ subj "T-MethodCall-Err"
                s!"class '{fmtClassKey κ}' has no member named '{m}' (rejected by both C++17 and Core C++)" (kr :: ks)
        | _ =>
          mkExprFail se Γ subj "T-MethodCall-Err"
            s!"method call '.{m}(...)' requires a class object, got '{SourceFmt.fmtTy τ}' (rejected by both C++17 and Core C++)" [kr]
  | .index e₁ e₂ ι =>
    match traceExpr se Γ (path ++ [0]) e₁ with
    | .err f k₁ => .err f (mkExprErr "T-Index-Err" Γ subj [k₁])
    | .ok τ₁ _ m₁ k₁ =>
      match traceExpr se Γ (path ++ [1]) e₂ with
      | .err f k₂ => .err f (mkExprErr "T-Index-Err" Γ subj [k₁, k₂])
      | .ok τ₂ c₂ m₂ k₂ =>
        match τ₁ with
        | .ptr τ =>
          if !isValidValueTy ct τ then
            mkExprFail se Γ subj "T-Index-Err"
              s!"cannot subscript pointer to class type '{SourceFmt.fmtTy τ}': C++17 allows 'p[0]' on a single object pointer, whereas Core C++ separates object pointers from arrays and allows subscripting only on arrays of value types"
              [k₁, k₂]
          else if τ₂ != .int then
            mkExprFail se Γ subj "T-Index-Err"
              s!"array subscript requires 'int' index, got '{SourceFmt.fmtTy τ₂}' (C++17 promotes 'bool' to 'int', whereas Core C++ requires 'int')"
              [k₁, k₂]
          else
            .ok τ .lv (((entry.sig, ι), .builtinSub) :: m₁ ++ m₂)
              (mkExprOk "T-Index" Γ subj τ .lv [k₁, k₂])
        | .cls qn ts =>
          let κ : ClassKey := ⟨qn, ts⟩
          if !ct.complete κ entry.pos entry.ownerCls then
            mkExprFail se Γ subj "T-IndexMember-Err"
              s!"subscript 'operator[]' on incomplete class '{fmtClassKey κ}'" [k₁, k₂]
          else match ct.opLookup κ .index with
          | none =>
            mkExprFail se Γ subj "T-IndexMember-Err"
              s!"class '{fmtClassKey κ}' declares no 'operator[]' (rejected by both C++17 and Core C++)" [k₁, k₂]
          | some (S, ms) =>
            match resolveMethodSrc ct entry.pos entry.ownerCls S "operator[]" ms [(τ₂, c₂)] with
            | .error msg => mkExprFail se Γ subj "T-IndexMember-Err" msg [k₁, k₂]
            | .ok md =>
              if !accessibleBool entry.ownerCls S md.vis then
                mkExprFail se Γ subj "T-IndexMember-Err"
                  s!"'{fmtClassKey S}::operator[]' is private and inaccessible here (rejected by both C++17 and Core C++)" [k₁, k₂]
              else
                let res := Res.subMember (.method S .index md.paramTys)
                let cat := ParamTy.valCat md.ret
                .ok md.ret.ty cat (((entry.sig, ι), res) :: m₁ ++ m₂)
                  (mkExprOk "T-IndexMember" Γ subj md.ret.ty cat [k₁, k₂])
        | _ =>
          mkExprFail se Γ subj "T-Index-Err"
            s!"cannot subscript value of type '{SourceFmt.fmtTy τ₁}' (rejected by both C++17 and Core C++)" [k₁, k₂]
  | .newObj τ es ι =>
    if !isDeclaredAt fp entry.pos τ then
      mkExprFail se Γ subj "T-New-Err"
        s!"type '{SourceFmt.fmtTy τ}' used before its declaration in 'new' (rejected by both C++17 and Core C++)" []
    else match τ.subst entry.tSubst with
    | .cls qn ts =>
      let κ : ClassKey := ⟨qn, ts⟩
      if !ct.complete κ entry.pos entry.ownerCls then
        mkExprFail se Γ subj "T-New-Err"
          s!"cannot instantiate incomplete class '{fmtClassKey κ}' with 'new'" []
      else match ct.effectiveCtor κ with
      | none =>
        mkExprFail se Γ subj "T-New-Err" s!"unknown class '{fmtClassKey κ}' in 'new'" []
      | some ctor =>
        if !accessibleBool entry.ownerCls κ ctor.vis then
          mkExprFail se Γ subj "T-New-Err"
            s!"constructor of '{fmtClassKey κ}' is private and inaccessible here (rejected by both C++17 and Core C++)" []
        else match traceExprs se Γ path 0 es with
        | .err fInfo ks => .err fInfo (mkExprErr "T-New-Err" Γ subj ks)
        | .ok args mArgs ks =>
          if !argsAcceptBool ct entry.pos entry.ownerCls ctor.paramTys args then
            mkExprFail se Γ subj "T-New-Err"
              s!"constructor of '{fmtClassKey κ}' expects {SourceFmt.fmtParamTys ctor.paramTys}, got {SourceFmt.fmtArgTys args}" ks
          else
            .ok (.ptr κ.toTy) .pr (((entry.sig, ι), .newObj κ) :: mArgs)
              (mkExprOk "T-New" Γ subj (.ptr κ.toTy) .pr ks)
    | τ' =>
      mkExprFail se Γ subj "T-New-Err"
        s!"'new {SourceFmt.fmtTy τ'}(...)' requires a class type: C++17 allows scalar heap allocation with 'new int(...)', whereas Core C++ restricts object 'new' to classes and uses 'new T[n]()' for scalars" []
  | .newArr τ e₁ ι =>
    if !isDeclaredAt fp entry.pos τ then
      mkExprFail se Γ subj "T-NewArr-Err"
        s!"type '{SourceFmt.fmtTy τ}' used before its declaration in 'new[]' (rejected by both C++17 and Core C++)" []
    else
      let τ' := τ.subst entry.tSubst
      if !isValidValueTy ct τ' then
        mkExprFail se Γ subj "T-NewArr-Err"
          s!"array element type '{SourceFmt.fmtTy τ'}' must be 'int', 'bool' or a pointer: C++17 allows arrays of class objects, whereas Core C++ restricts arrays to value types" []
      else match τ'.initVal? with
      | none =>
        mkExprFail se Γ subj "T-NewArr-Err"
          s!"array element type '{SourceFmt.fmtTy τ'}' has no zero-initialization value" []
      | some iv =>
        match traceExpr se Γ (path ++ [0]) e₁ with
        | .err f k => .err f (mkExprErr "T-NewArr-Err" Γ subj [k])
        | .ok τe _ m k =>
          if τe != .int then
            mkExprFail se Γ subj "T-NewArr-Err"
              s!"array size in 'new[]' requires 'int', got '{SourceFmt.fmtTy τe}'" [k]
          else match constEval e₁ with
          | some (.int n) =>
            if n < 0 then
              mkExprFail se Γ subj "T-NewArr-Err"
                s!"negative constant array size {n} in 'new[]' (rejected by both C++17 [expr.new] ¶7 and Core C++)" [k]
            else
              .ok (.ptr τ') .pr (((entry.sig, ι), .newArr iv) :: m)
                (mkExprOk "T-NewArr" Γ subj (.ptr τ') .pr [k])
          | _ =>
            .ok (.ptr τ') .pr (((entry.sig, ι), .newArr iv) :: m)
              (mkExprOk "T-NewArr" Γ subj (.ptr τ') .pr [k])

partial def traceExprs (se : StaticEnv) (Γ : TyEnv) (parentPath : AstPath) (idx : Nat) :
    List Bare.Expr → ExprsRes
  | [] => .ok [] [] []
  | e :: es =>
    match traceExpr se Γ (parentPath ++ [idx]) e with
    | .err f k => .err f [k]
    | .ok τ c m₁ k =>
      match traceExprs se Γ parentPath (idx + 1) es with
      | .err f ks => .err f (k :: ks)
      | .ok rest m₂ ks => .ok ((τ, c) :: rest) (m₁ ++ m₂) (k :: ks)

end

mutual

/-- Trace static command checking in Core C++ surface form, collapsing `for`
and `if` without `else` via `CoreCpp.Bare.StaticTraceAdmissible`. -/
partial def traceCmd (se : StaticEnv) (Γ : TyEnv) (path : AstPath) (c : Bare.Cmd) : CmdRes :=
  let subj := printSourceCmd se.ot se.bk path c
  let orig := lookupOrigin se.ot se.bk path
  let ct := se.ct
  let fp := se.fp
  let entry := se.entry
  match c with
  -- Admissible T-For: `{ init; while (cond) { { body } step; } }`
  | .block [init, .while cond [.block body, step]] =>
    match orig with
    | some .forOuter =>
      match traceCmd se Γ (path ++ [0]) init with
      | .err f kInit => .err f (mkCmdErr "T-For-Err" Γ subj [kInit])
      | .ok Γ₁ mInit kInit =>
        match traceExpr se Γ₁ (path ++ [1, 0]) cond with
        | .err f kCond => .err f (mkCmdErr "T-For-Err" Γ subj [kInit, kCond])
        | .ok τc _ mCond kCond =>
          if τc != .bool then
            mkCmdFail se Γ subj "T-For-Err"
              s!"'for' condition requires 'bool', got '{SourceFmt.fmtTy τc}' (C++17 contextually converts to 'bool', whereas Core C++ requires 'bool')"
              [kInit, kCond]
          else match traceCmds se Γ₁ (path ++ [1, 1, 0]) 0 body with
          | .err f kBody => .err f (mkCmdErr "T-For-Err" Γ subj [kInit, kCond, kBody])
          | .ok _ mBody kBody =>
            match traceCmd se Γ₁ (path ++ [1, 1, 1]) step with
            | .err f kStep => .err f (mkCmdErr "T-For-Err" Γ subj [kInit, kCond, kBody, kStep])
            | .ok _ mStep kStep =>
              .ok Γ (mInit ++ mCond ++ mBody ++ mStep)
                (mkCmdOk "T-For" Γ subj Γ [kInit, kCond, kBody, kStep])
    | _ =>
      let cs := [init, .while cond [.block body, step]]
      match traceCmds se Γ path 0 cs with
      | .err f k => .err f (mkCmdErr "T-Block-Err" Γ subj [k])
      | .ok _ m k => .ok Γ m (mkCmdOk "T-Block" Γ subj Γ [k])
  | .block cs =>
    match traceCmds se Γ path 0 cs with
    | .err f k => .err f (mkCmdErr "T-Block-Err" Γ subj [k])
    | .ok _ m k => .ok Γ m (mkCmdOk "T-Block" Γ subj Γ [k])
  | .ite cond t eBranch =>
    let isNoElse := match orig with
      | some .ifNoElse => eBranch.isEmpty
      | _ => false
    match traceExpr se Γ (path ++ [0]) cond with
    | .err f kc => .err f (mkCmdErr "T-If-Err" Γ subj [kc])
    | .ok τ _ mCond kc =>
      if τ != .bool then
        mkCmdFail se Γ subj "T-If-Err"
          s!"'if' condition requires 'bool', got '{SourceFmt.fmtTy τ}' (C++17 contextually converts to 'bool', whereas Core C++ requires 'bool')"
          [kc]
      else match traceCmds se Γ (path ++ [1]) 0 t with
      | .err f kt => .err f (mkCmdErr "T-If-Err" Γ subj [kc, kt])
      | .ok _ mT kt =>
        -- Admissible T-If without else: omit synthetic empty else subderivation
        if isNoElse then
          .ok Γ (mCond ++ mT) (mkCmdOk "T-If" Γ subj Γ [kc, kt])
        else match traceCmds se Γ (path ++ [2]) 0 eBranch with
        | .err f ke => .err f (mkCmdErr "T-If-Err" Γ subj [kc, kt, ke])
        | .ok _ mE ke =>
          .ok Γ (mCond ++ mT ++ mE) (mkCmdOk "T-If-Else" Γ subj Γ [kc, kt, ke])
  | .while cond body =>
    match traceExpr se Γ (path ++ [0]) cond with
    | .err f kc => .err f (mkCmdErr "T-While-Err" Γ subj [kc])
    | .ok τ _ mCond kc =>
      if τ != .bool then
        mkCmdFail se Γ subj "T-While-Err"
          s!"'while' condition requires 'bool', got '{SourceFmt.fmtTy τ}' (C++17 contextually converts to 'bool', whereas Core C++ requires 'bool')"
          [kc]
      else match traceCmds se Γ (path ++ [1]) 0 body with
      | .err f kb => .err f (mkCmdErr "T-While-Err" Γ subj [kc, kb])
      | .ok _ mB kb =>
        .ok Γ (mCond ++ mB) (mkCmdOk "T-While" Γ subj Γ [kc, kb])
  | .retVoid =>
    if entry.ret == ⟨.void, false⟩ then
      .ok Γ [] (mkCmdOk "T-Return-Void" Γ subj Γ [])
    else
      mkCmdFail se Γ subj "T-Return-Err"
        s!"empty 'return;' in function returning '{SourceFmt.fmtParamTy entry.ret}' (rejected by both C++17 and Core C++)" []
  | .ret e =>
    match traceExpr se Γ (path ++ [0]) e with
    | .err f ke => .err f (mkCmdErr "T-Return-Err" Γ subj [ke])
    | .ok τe k m ke =>
      if entry.ret.byRef then
        if k == .lv && τe == entry.ret.ty then
          .ok Γ m (mkCmdOk "T-Return-Ref" Γ subj Γ [ke])
        else
          mkCmdFail se Γ subj "T-Return-Err"
            s!"return expression of type '{SourceFmt.fmtTy τe}' cannot bind to reference return type '{SourceFmt.fmtParamTy entry.ret}' (Core C++ requires an lvalue of exact type, with no derived-to-base reference binding)"
            [ke]
      else if entry.ret.ty == .void then
        if !entry.isCtorOrDtor && τe == .void then
          .ok Γ m (mkCmdOk "T-Return-VoidExpr" Γ subj Γ [ke])
        else if entry.isCtorOrDtor then
          mkCmdFail se Γ subj "T-Return-Err"
            "constructors and destructors cannot return an expression (rejected by both C++17 and Core C++)" [ke]
        else
          mkCmdFail se Γ subj "T-Return-Err"
            s!"'return' expression in 'void' function has type '{SourceFmt.fmtTy τe}', expected 'void' (rejected by both C++17 and Core C++)" [ke]
      else
        if convertsBool ct entry.pos entry.ownerCls τe entry.ret.ty then
          .ok Γ m (mkCmdOk "T-Return" Γ subj Γ [ke])
        else
          mkCmdFail se Γ subj "T-Return-Err"
            s!"cannot convert return value of type '{SourceFmt.fmtTy τe}' to '{SourceFmt.fmtTy entry.ret.ty}'" [ke]
  | .decl τ x e =>
    if !isDeclaredAt fp entry.pos τ then
      mkCmdFail se Γ subj "T-Decl-Err"
        s!"type '{SourceFmt.fmtTy τ}' used before its declaration in variable '{x}' (rejected by both C++17 and Core C++)" []
    else
      let τ' := τ.subst entry.tSubst
      if !isValidValueTy ct τ' then
        mkCmdFail se Γ subj "T-Decl-Err"
          s!"variable '{x}' cannot have type '{SourceFmt.fmtTy τ'}': C++17 allows stack-allocated class objects, whereas Core C++ keeps all class objects on the heap via 'new' and pointers" []
      else match traceExpr se Γ (path ++ [0]) e with
      | .err f ke => .err f (mkCmdErr "T-Decl-Err" Γ subj [ke])
      | .ok τe _ m ke =>
        if !convertsBool ct entry.pos entry.ownerCls τe τ' then
          mkCmdFail se Γ subj "T-Decl-Err"
            s!"cannot initialize '{SourceFmt.fmtTy τ'} {x}' from expression of type '{SourceFmt.fmtTy τe}'" [ke]
        else
          let Γ' := Γ.extend x τ'
          .ok Γ' m (mkCmdOk "T-Decl" Γ subj Γ' [ke])
  | .declRef τ x e =>
    if !isDeclaredAt fp entry.pos τ then
      mkCmdFail se Γ subj "T-DeclRef-Err"
        s!"type '{SourceFmt.fmtTy τ}' used before its declaration in reference '{x}' (rejected by both C++17 and Core C++)" []
    else
      let τ' := τ.subst entry.tSubst
      if !isValidTy ct τ' then
        mkCmdFail se Γ subj "T-DeclRef-Err"
          s!"reference '{x}' cannot refer to invalid type '{SourceFmt.fmtTy τ'}'" []
      else match traceExpr se Γ (path ++ [0]) e with
      | .err f ke => .err f (mkCmdErr "T-DeclRef-Err" Γ subj [ke])
      | .ok τe k m ke =>
        if k != .lv || τe != τ' then
          mkCmdFail se Γ subj "T-DeclRef-Err"
            s!"reference '{SourceFmt.fmtTy τ'}& {x}' requires an lvalue of exact type '{SourceFmt.fmtTy τ'}', got '{SourceFmt.fmtTy τe}' (C++17 allows derived-to-base reference binding, whereas Core C++ requires exact type)" [ke]
        else
          let Γ' := Γ.extend x τ'
          .ok Γ' m (mkCmdOk "T-DeclRef" Γ subj Γ' [ke])
  | .declAuto x e =>
    match traceExpr se Γ (path ++ [0]) e with
    | .err f ke => .err f (mkCmdErr "T-DeclAuto-Err" Γ subj [ke])
    | .ok τ _ m ke =>
      if !isValidValueTy ct τ then
        mkCmdFail se Γ subj "T-DeclAuto-Err"
          s!"'auto {x}' cannot deduce type '{SourceFmt.fmtTy τ}': C++17 allows 'auto' to deduce class types or 'std::nullptr_t', whereas Core C++ restricts 'auto' to 'int', 'bool' and pointer types" [ke]
      else
        let Γ' := Γ.extend x τ
        .ok Γ' m (mkCmdOk "T-DeclAuto" Γ subj Γ' [ke])
  | .assign lhs rhs =>
    match traceExpr se Γ (path ++ [0]) lhs with
    | .err f kl => .err f (mkCmdErr "T-Assign-Err" Γ subj [kl])
    | .ok τ₁ k₁ m₁ kl =>
      if k₁ != .lv then
        mkCmdFail se Γ subj "T-Assign-Err"
          "left-hand side of '=' must be an lvalue (rejected by both C++17 and Core C++)" [kl]
      else if !isValidValueTy ct τ₁ then
        mkCmdFail se Γ subj "T-Assign-Err"
          s!"cannot assign to object of type '{SourceFmt.fmtTy τ₁}': C++17 supports copy assignment on class objects, whereas Core C++ forbids copying objects" [kl]
      else match traceExpr se Γ (path ++ [1]) rhs with
      | .err f kr => .err f (mkCmdErr "T-Assign-Err" Γ subj [kl, kr])
      | .ok τ₂ _ m₂ kr =>
        if !convertsBool ct entry.pos entry.ownerCls τ₂ τ₁ then
          mkCmdFail se Γ subj "T-Assign-Err"
            s!"cannot assign value of type '{SourceFmt.fmtTy τ₂}' to '{SourceFmt.fmtTy τ₁}'" [kl, kr]
        else
          .ok Γ (m₁ ++ m₂) (mkCmdOk "T-Assign" Γ subj Γ [kl, kr])
  | .exprStmt e =>
    match traceExpr se Γ (path ++ [0]) e with
    | .err f ke => .err f (mkCmdErr "T-Expr-Err" Γ subj [ke])
    | .ok _ _ m ke => .ok Γ m (mkCmdOk "T-Expr" Γ subj Γ [ke])
  | .delete e ι =>
    match traceExpr se Γ (path ++ [0]) e with
    | .err f ke => .err f (mkCmdErr "T-Delete-Err" Γ subj [ke])
    | .ok τ _ m ke =>
      match τ with
      | .ptr (.cls qn ts) =>
        let κ : ClassKey := ⟨qn, ts⟩
        if !ct.complete κ entry.pos entry.ownerCls then
          mkCmdFail se Γ subj "T-Delete-Err"
            s!"cannot 'delete' pointer to incomplete class '{fmtClassKey κ}'" [ke]
        else match ct.effectiveDtor κ with
        | none =>
          mkCmdFail se Γ subj "T-Delete-Err" s!"unknown class '{fmtClassKey κ}' in 'delete'" [ke]
        | some dtor =>
          if !accessibleBool entry.ownerCls κ dtor.vis then
            mkCmdFail se Γ subj "T-Delete-Err"
              s!"destructor of '{fmtClassKey κ}' is private and inaccessible here (rejected by both C++17 and Core C++)" [ke]
          else
            .ok Γ (((entry.sig, ι), .deleteCls κ) :: m) (mkCmdOk "T-Delete" Γ subj Γ [ke])
      | _ =>
        mkCmdFail se Γ subj "T-Delete-Err"
          s!"'delete' requires a class pointer, got '{SourceFmt.fmtTy τ}': C++17 allows 'delete' on scalar pointers or null 'int*', whereas Core C++ restricts 'delete' to class pointers and uses 'delete[]' for arrays" [ke]
  | .deleteArr e =>
    match traceExpr se Γ (path ++ [0]) e with
    | .err f ke => .err f (mkCmdErr "T-DeleteArr-Err" Γ subj [ke])
    | .ok τ _ m ke =>
      match τ with
      | .ptr t =>
        if isValidValueTy ct t then .ok Γ m (mkCmdOk "T-DeleteArr" Γ subj Γ [ke])
        else mkCmdFail se Γ subj "T-DeleteArr-Err"
          s!"'delete[]' requires a value-type array pointer, got '{SourceFmt.fmtTy τ}': C++17 allows 'delete[]' on class pointers (including null), whereas Core C++ restricts 'delete[]' to arrays of value types" [ke]
      | _ =>
        mkCmdFail se Γ subj "T-DeleteArr-Err"
          s!"'delete[]' requires a pointer, got '{SourceFmt.fmtTy τ}' (rejected by both C++17 and Core C++)" [ke]

partial def traceCmds (se : StaticEnv) (Γ : TyEnv) (parentPath : AstPath) (idx : Nat) :
    List Bare.Cmd → CmdRes
  | [] => .ok Γ [] (mkCmdsOk "T-Seq-Nil" Γ "ε" Γ [])
  | [c] => traceCmd se Γ (parentPath ++ [idx]) c
  | c :: cs =>
    let subj := " ".intercalate ((c :: cs).zipIdx.map fun (cmd, j) =>
      printSourceCmd se.ot se.bk (parentPath ++ [idx + j]) cmd)
    match traceCmd se Γ (parentPath ++ [idx]) c with
    | .err f k₁ => .err f (mkCmdsErr "T-Seq-Err" Γ subj [k₁])
    | .ok Γ₁ m₁ k₁ =>
      match traceCmds se Γ₁ parentPath (idx + 1) cs with
      | .err f k₂ => .err f (mkCmdsErr "T-Seq-Err" Γ subj [k₁, k₂])
      | .ok Γ₂ m₂ k₂ => .ok Γ₂ (m₁ ++ m₂) (mkCmdsOk "T-Seq" Γ subj Γ₂ [k₁, k₂])

end

/-! ## Whole-program static tracing -/

private def entryRuleName (ct : ClassTable) (entry : FunEntry) (ok : Bool) : String × Bool :=
  let (base, isImplicit) := match entry.sig with
    | .fn .. => ("T-Fn", false)
    | .method .. => ("T-Method", false)
    | .ctor c _ =>
      let imp := match ct.lookup c with | some ci => ci.ctor.isNone | none => false
      (if imp then "T-Ctor-Default" else "T-Ctor", imp)
    | .dtor c =>
      let imp := match ct.lookup c with | some ci => ci.dtor.isNone | none => false
      (if imp then "T-Dtor-Default" else "T-Dtor", imp)
  (if ok then base else base ++ "-Err", isImplicit)

private def traceEntry (fp : FlatProgram) (ct : ClassTable) (ot : OriginTable)
    (bkm : List (Sig × BodyKey)) (entry : FunEntry) :
    Except (StaticFailInfo × StaticNode) (DeltaMap × StaticNode) :=
  let hdr := fmtFunHeader entry
  let (okRule, isImplicit) := entryRuleName ct entry true
  if isImplicit && entry.body.isEmpty then
    .ok ([], { rule := okRule, isErr := false, kind := .body hdr true, kids := [] })
  else
    let bk := lookupBodyKey bkm entry.sig
    let se : StaticEnv := ⟨fp, ct, ot, entry, bk, hdr⟩
    match traceCmds se (initParamEnv entry.params) [] 0 entry.body with
    | .ok _ m bodyNode =>
      .ok (m, { rule := okRule, isErr := false, kind := .body hdr true, kids := [bodyNode] })
    | .err fail bodyNode =>
      let (errRule, _) := entryRuleName ct entry false
      .error (fail, { rule := errRule, isErr := true, kind := .body hdr false, kids := [bodyNode] })

private def traceEntries (fp : FlatProgram) (ct : ClassTable) (ot : OriginTable)
    (bkm : List (Sig × BodyKey)) (accM : DeltaMap) (accNodes : List StaticNode) :
    List FunEntry → Except (StaticFailInfo × List StaticNode) (DeltaMap × List StaticNode)
  | [] => .ok (accM, accNodes)
  | entry :: rest =>
    match traceEntry fp ct ot bkm entry with
    | .ok (m, node) => traceEntries fp ct ot bkm (accM ++ m) (accNodes ++ [node]) rest
    | .error (fail, errNode) => .error (fail, accNodes ++ [errNode])

/-- Run the source-form static tracer on a Bare Core C++ program `p` with its
`OriginTable` `ot`. -/
def traceProgram (p : Bare.Program) (ot : OriginTable) : StaticTraceRes :=
  match computeInst p with
  | none =>
    let msg := "template instantiation failed (invalid template arguments or specialization chain exceeds depth 32: C++17 instantiates lazily and permits deeper chains, whereas Core C++ checks specializations eagerly up to depth 32)"
    let fail : StaticFailInfo := { whereIn := "program declarations", rule := "T-Inst-Err", message := msg }
    let tree : StaticNode :=
      { rule := "T-Prog-Err", isErr := true, kind := .prog false,
        kids := [{ rule := "T-Inst-Err", isErr := true, kind := .wf false, kids := [] }] }
    .staticError fail (some tree) {}
  | some insts =>
    let fp := flattenProgram p
    let ct := buildClassTable p insts
    let φ := buildFunTable p ct
    let bkm := buildBodyKeyMap p ct
    let smeta := buildStaticMeta ct insts
    match checkWellFormed p insts ct φ with
    | .error msg =>
      let fail : StaticFailInfo := { whereIn := "program declarations", rule := "T-WF-Err", message := msg }
      let tree : StaticNode :=
        { rule := "T-Prog-Err", isErr := true, kind := .prog false,
          kids := [{ rule := "T-WF-Err", isErr := true, kind := .wf false, kids := [] }] }
      .staticError fail (some tree) smeta
    | .ok () =>
      match traceEntries fp ct ot bkm [] [] φ with
      | .error (fail, nodes) =>
        let tree : StaticNode := { rule := "T-Prog-Err", isErr := true, kind := .prog false, kids := nodes }
        .staticError fail (some tree) smeta
      | .ok (m, nodes) =>
        if !m.isConsistent then
          let fail : StaticFailInfo :=
            { whereIn := "program", rule := "T-Prog-Err", message := "inconsistent duplicate label in Bare Core C++ AST" }
          let tree : StaticNode := { rule := "T-Prog-Err", isErr := true, kind := .prog false, kids := nodes }
          .staticError fail (some tree) smeta
        else match φ.lookup (.fn "main" []) with
        | some e =>
          if e.ret == ⟨.int, false⟩ then
            let tree : StaticNode := { rule := "T-Prog", isErr := false, kind := .prog true, kids := nodes }
            .ok m.toDelta tree smeta
          else
            let fail : StaticFailInfo :=
              { whereIn := "program", rule := "T-Prog-Err", message := "'main()' must return 'int'" }
            let tree : StaticNode := { rule := "T-Prog-Err", isErr := true, kind := .prog false, kids := nodes }
            .staticError fail (some tree) smeta
        | none =>
          let fail : StaticFailInfo :=
            { whereIn := "program", rule := "T-Prog-Err", message := "'main()' is not defined" }
          let tree : StaticNode := { rule := "T-Prog-Err", isErr := true, kind := .prog false, kids := nodes }
          .staticError fail (some tree) smeta

/-! ## Board-style renderer for static derivations -/

namespace Render

private def maxSubject : Nat := 44

private structure Tables where
  envs     : Array String := #[]
  subjects : Array (String × String) := #[]

private def insertUniq (tbl : Array String) (s : String) : Array String :=
  if tbl.contains s then tbl else tbl.push s

private def indexOf (tbl : Array String) (s : String) : Nat :=
  (tbl.findIdx? (· == s)).getD 0

private def insertSubject (tbl : Array (String × String)) (tag subj : String) :
    Array (String × String) :=
  if subj.length ≤ maxSubject then tbl
  else if tbl.contains (tag, subj) then tbl
  else tbl.push (tag, subj)

/-- Collect `Γᵢ` environments and long subjects in chronological pre-order so
`Γ₀` is the initial environment and `Γ₁, Γ₂, ...` grow in source order. -/
private partial def collectTables (t : StaticNode) (acc : Tables) : Tables :=
  let acc := match t.kind with
    | .expr env subj _ =>
      { envs := insertUniq acc.envs env
        subjects := insertSubject acc.subjects "e" subj }
    | .cmd envIn subj _ | .cmds envIn subj _ =>
      { envs := insertUniq acc.envs envIn
        subjects := insertSubject acc.subjects "c" subj }
    | .body .. | .wf .. | .prog .. => acc
  let acc := t.kids.foldl (fun a k => collectTables k a) acc
  match t.kind with
  | .cmd _ _ (some envOut) | .cmds _ _ (some envOut) =>
    { acc with envs := insertUniq acc.envs envOut }
  | _ => acc

private def subjectSpan (tbl : Tables) (tag subj : String) : Span :=
  if subj.length ≤ maxSubject then
    Span.subject subj
  else
    let same := tbl.subjects.filter (·.1 == tag)
    let idx := (same.findIdx? (·.2 == subj)).getD 0
    Span.subject s!"{tag}{sub idx}"

private def envSpan (tbl : Tables) (env : String) : Span :=
  Span.env s!"Γ{sub (indexOf tbl.envs env)}"

private partial def toLayout (tbl : Tables) (t : StaticNode) : LayoutNode :=
  let concl : StyledLine := match t.kind with
    | .expr env subj (some (tyStr, cat)) =>
      [ envSpan tbl env, Span.turnstile " ⊢ ", subjectSpan tbl "e" subj
      , Span.arrow " : ", Span.result tyStr, Span.valCat s!", {fmtValCat cat}" ]
    | .expr env subj none =>
      [ envSpan tbl env, Span.turnstile " ⊢ ", subjectSpan tbl "e" subj
      , Span.arrow " : ", Span.err "✗" ]
    | .cmd envIn subj (some envOut) =>
      [ envSpan tbl envIn, Span.turnstile " ⊢ ", subjectSpan tbl "c" subj
      , Span.arrow " ⊣ ", envSpan tbl envOut ]
    | .cmd envIn subj none =>
      [ envSpan tbl envIn, Span.turnstile " ⊢ ", subjectSpan tbl "c" subj
      , Span.arrow " ⊣ ", Span.err "✗" ]
    | .cmds envIn subj (some envOut) =>
      [ envSpan tbl envIn, Span.turnstile " ⊢ ", subjectSpan tbl "c" subj
      , Span.arrow " ⊣* ", envSpan tbl envOut ]
    | .cmds envIn subj none =>
      [ envSpan tbl envIn, Span.turnstile " ⊢ ", subjectSpan tbl "c" subj
      , Span.arrow " ⊣* ", Span.err "✗" ]
    | .body hdr true =>
      [ Span.turnstile "⊢ ", Span.subject hdr ]
    | .body hdr false =>
      [ Span.turnstile "⊢ ", Span.subject hdr, Span.arrow " : ", Span.err "✗" ]
    | .wf true =>
      [ Span.turnstile "⊢ ", Span.result "wf(P)" ]
    | .wf false =>
      [ Span.turnstile "⊢ ", Span.subject "wf(P)", Span.arrow " : ", Span.err "✗" ]
    | .prog true =>
      [ Span.turnstile "⊢ ", Span.subject "P", Span.arrow " ⇒ ", Span.result "Δ" ]
    | .prog false =>
      [ Span.turnstile "⊢ ", Span.subject "P", Span.arrow " ⇒ ", Span.err "✗" ]
  { rule := t.rule, isErr := t.isErr, concl, kids := t.kids.map (toLayout tbl) }

private def buildLegend (tbl : Tables) (smeta : StaticMeta) (opts : RenderOpts) : List (List String) :=
  let instSec : List String :=
    if smeta.insts.isEmpty then []
    else
      let val := "{" ++ ", ".intercalate smeta.insts ++ "}"
      renderSingleSection
        { title := "Specializations"
          entries := [{ label := [Span.result "Inst"], value := [Span.plain val] }] } opts
  let clsSec : List String :=
    if smeta.classes.isEmpty then []
    else
      let entries : List LegendEntry := smeta.classes.map fun c =>
        let baseStr := match c.base? with
          | none => ""
          | some b => s!" : {b}"
        let fldsStr := if c.fields.isEmpty then "{ }"
          else "{ " ++ ", ".intercalate c.fields ++ " }"
        { label := [Span.result s!"{c.name}{baseStr}"], sep := "  ", value := [Span.dim fldsStr] }
      renderSingleSection { title := "Classes (𝒞)", entries } opts
  let envSec : List String :=
    let entries : List LegendEntry := (List.range tbl.envs.size).map fun i =>
      { label := [Span.env s!"Γ{sub i}"], value := [Span.plain tbl.envs[i]!] }
    renderSingleSection { title := "Type Environments", entries } opts
  let subjEntries : List LegendEntry :=
    ["e", "c"].foldl (init := []) fun acc tag =>
      let same := tbl.subjects.filter (·.1 == tag)
      acc ++ (List.range same.size).map fun i =>
        { label := [Span.subject s!"{tag}{sub i}"], value := [Span.plain same[i]!.2] }
  let subjSec := renderSingleSection { title := "Subjects", entries := subjEntries } opts
  [instSec, clsSec, envSec, subjSec]

/-- Look up the numbered environment label (`Γᵢ`) for an error's environment
string inside the collected legend table. -/
def envLabelFor (roots : List StaticNode) (envStr : String) : Option String :=
  let tbl := roots.foldl (fun acc r => collectTables r acc) {}
  match tbl.envs.findIdx? (· == envStr) with
  | some idx => some s!"Γ{sub idx}"
  | none => none

/-- Render one or more static derivation roots together with program metadata
and legends. -/
def renderRoots (roots : List StaticNode) (smeta : StaticMeta) (opts : RenderOpts) : String :=
  let tbl := roots.foldl (fun acc r => collectTables r acc) {}
  let legend := buildLegend tbl smeta opts
  let layoutRoots := roots.map (toLayout tbl)
  renderDocument "Core C++ Static Derivation" legend layoutRoots opts

end Render

/-- List all top-level function/method/ctor/dtor headers in a program tree. -/
def bodyHeaders (root : StaticNode) : List String :=
  root.kids.filterMap fun k =>
    match k.kind with
    | .body hdr _ => some hdr
    | _ => none

/-- Filter top-level body derivations matching substring `pat` (case-sensitive). -/
def filterBodies (root : StaticNode) (pat : String) : List StaticNode :=
  root.kids.filter fun k =>
    match k.kind with
    | .body hdr _ => (hdr.splitOn pat).length > 1
    | _ => false

/-- Render a static derivation tree in board style. -/
def renderStaticTrace (root : StaticNode) (smeta : StaticMeta := {})
    (opts : RenderOpts := {}) : String :=
  Render.renderRoots [root] smeta opts

/-- Render filtered body derivations (when `--fn <pat>` is supplied). -/
def renderFilteredBodies (roots : List StaticNode) (smeta : StaticMeta := {})
    (opts : RenderOpts := {}) : String :=
  Render.renderRoots roots smeta opts

/-- Render a structured static type error diagnostic panel with C++17 comparison
context and matching `Γᵢ` environment reference. -/
def renderFailPanel (fail : StaticFailInfo) (roots : List StaticNode := [])
    (opts : RenderOpts := {}) : String :=
  let envLbl? := fail.envStr?.bind (Render.envLabelFor roots)
  let fields : List (String × String) :=
    [("in", fail.whereIn)] ++
    (match fail.subject?, envLbl? with
     | some subj, some lbl =>
       let arrow := if fail.isCmd then "⊣" else ":"
       [("judgment", s!"{lbl} ⊢ {subj} {arrow} ✗")]
     | some subj, none =>
       let arrow := if fail.isCmd then "⊣" else ":"
       [("judgment", s!"⊢ {subj} {arrow} ✗")]
     | none, _ => []) ++
    (match fail.envStr?, envLbl? with
     | some envStr, some lbl => [("context", s!"{lbl} = {envStr}")]
     | some envStr, none => [("context", envStr)]
     | none, _ => []) ++
    [("rule", fail.rule), ("reason", fail.message)]
  renderDiagnosticPanel "Static type error" fields opts

end CoreCpp.Bare.StaticTrace
