import CoreCpp.Bare.Static
import CoreCpp.Bare.Pretty

/-!
# Executable type checker for Bare Core C++ (`B`)

Algorithmic interpreter of the relational static semantics `ProgCheck` in
`CoreCpp.Bare.Static`. Every function is structurally recursive (no fuel) and
synthesizes the static resolution map `Δ` directly without rewriting the AST.

Diagnostics state whether C++17 accepts a rejected construct (or leaves its
behavior undefined) and explain why Core C++ rejects it.
-/

namespace CoreCpp.Bare.Check

open CoreCpp.Bare
open CoreCpp.Bare.Static

/-- Synthesized resolution entries collected in AST preorder. -/
abbrev DeltaMap := List ((Sig × Label) × Res)

/-- Convert a `DeltaMap` into a total lookup function `Delta`. -/
def DeltaMap.toDelta (m : DeltaMap) : Delta :=
  fun k => (m.find? (·.1 == k)).map (·.2)

/-- Check that duplicate keys in `m`, if any, map to the same resolution. -/
def DeltaMap.isConsistent (m : DeltaMap) : Bool :=
  m.all fun p => m.toDelta p.1 == some p.2

/-- Format a type for diagnostics. -/
def fmtTy (τ : Ty) : String :=
  Pretty.printTy τ

/-- Format a parameter type list for diagnostics. -/
def fmtParamTys (ps : List ParamTy) : String :=
  "(" ++ ", ".intercalate (ps.map Pretty.printParamTy) ++ ")"

/-- Format an argument type list for diagnostics. -/
def fmtArgTys (args : List (Ty × ValCat)) : String :=
  "(" ++ ", ".intercalate (args.map fun (t, k) =>
    match k with | .lv => s!"{fmtTy t} (lvalue)" | .pr => s!"{fmtTy t} (prvalue)") ++ ")"

/-! ## Decidable conversion, composite pointer and argument acceptance checks -/

/-- Decidable check for `Converts ct pos curCls τ₁ τ₂`. -/
def convertsBool (ct : ClassTable) (pos : DeclPos) (curCls : Option ClassKey) :
    Ty → Ty → Bool
  | .nullT, .ptr τ => isValidTy ct τ
  | .ptr (.cls qD asD), .ptr (.cls qB asB) =>
    let D : ClassKey := ⟨qD, asD⟩
    let B : ClassKey := ⟨qB, asB⟩
    (D == B && isValidTy ct (.cls qD asD)) ||
    ((ct.chain D).contains B && ct.complete D pos curCls)
  | τ₁, τ₂ => τ₁ == τ₂ && isValidValueTy ct τ₁

/-- Decidable computation of `CompositePtr ct pos curCls τ₁ τ₂ τc`. -/
def compositePtr? (ct : ClassTable) (pos : DeclPos) (curCls : Option ClassKey) :
    Ty → Ty → Option Ty
  | .nullT, .ptr τ => if isValidTy ct τ then some (.ptr τ) else none
  | .ptr τ, .nullT => if isValidTy ct τ then some (.ptr τ) else none
  | .ptr (.cls q₁ as₁), .ptr (.cls q₂ as₂) =>
    let k₁ : ClassKey := ⟨q₁, as₁⟩
    let k₂ : ClassKey := ⟨q₂, as₂⟩
    if k₁ == k₂ && isValidTy ct (.cls q₁ as₁) then some (.ptr (.cls q₁ as₁))
    else if (ct.chain k₁).contains k₂ && ct.complete k₁ pos curCls then some (.ptr (.cls q₂ as₂))
    else if (ct.chain k₂).contains k₁ && ct.complete k₂ pos curCls then some (.ptr (.cls q₁ as₁))
    else none
  | .ptr τ₁, .ptr τ₂ =>
    if τ₁ == τ₂ && isValidTy ct τ₁ then some (.ptr τ₁) else none
  | _, _ => none

/-- Decidable check for `ArgAccepts ct pos curCls u τ k`. -/
def argAcceptsBool (ct : ClassTable) (pos : DeclPos) (curCls : Option ClassKey)
    (u : ParamTy) (τ : Ty) (k : ValCat) : Bool :=
  if u.byRef then k == .lv && τ == u.ty && isValidTy ct u.ty
  else isValidValueTy ct u.ty && convertsBool ct pos curCls τ u.ty

/-- Decidable check for `ArgsAccept ct pos curCls ps args`. -/
def argsAcceptBool (ct : ClassTable) (pos : DeclPos) (curCls : Option ClassKey) :
    List ParamTy → List (Ty × ValCat) → Bool
  | [], [] => true
  | p :: ps, (τ, k) :: rest =>
    argAcceptsBool ct pos curCls p τ k && argsAcceptBool ct pos curCls ps rest
  | _, _ => false

/-- Decidable check for `Accessible curCls owner vis`. -/
def accessibleBool (curCls : Option ClassKey) (owner : ClassKey) (vis : Vis) : Bool :=
  vis == .pub || curCls == some owner

/-- Decidable check for `validParamTy ct p`. -/
def validParamTyBool (ct : ClassTable) (p : ParamTy) : Bool :=
  if p.byRef then isValidTy ct p.ty else isValidValueTy ct p.ty

/-- Decidable check for `validMethodRet ct u`. -/
def validMethodRetBool (ct : ClassTable) (u : ParamTy) : Bool :=
  if u.byRef then isValidTy ct u.ty else u.ty == .void || isValidValueTy ct u.ty

/-- Decidable check for `validFnRet ct τ`. -/
def validFnRetBool (ct : ClassTable) (τ : Ty) : Bool :=
  τ == .void || isValidValueTy ct τ

/-- Decidable check for `List.Nodup`. -/
def nodupBool [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupBool xs

/-! ## Overload resolution -/

/-- Resolve a unique viable global function overload (`UniqueViableFn`). -/
def resolveFn (fp : FlatProgram) (ct : ClassTable) (pos : DeclPos)
    (curCls : Option ClassKey) (f : String) (args : List (Ty × ValCat)) :
    Except String (List ParamTy × Ty) := do
  if f == "main" then
    throw "cannot call 'main': C++17 ([basic.start.main] ¶3) forbids calling 'main', and Core C++ rejects it"
  let cands := fp.fns.filter fun d =>
    d.ns == [] && d.name == f && d.pos ≤ pos &&
    argsAcceptBool ct pos curCls (d.params.map (·.pty)) args
  match cands with
  | [] =>
    throw s!"no viable overload of function '{f}' for arguments {fmtArgTys args} (C++17 rejects calls with no viable candidate, and Core C++ allows only exact value conversions, nullptr conversion and derived-to-base pointer conversion)"
  | d :: rest =>
    let ps := d.params.map (·.pty)
    if rest.all (fun d' => d'.params.map (·.pty) == ps) then
      .ok (ps, d.ret)
    else
      throw s!"ambiguous call to function '{f}' with arguments {fmtArgTys args}: C++17 may rank multiple viable overloads by conversion sequences, whereas Core C++ requires a unique viable candidate"

/-- Resolve a unique viable method overload (`UniqueViableMethod`). -/
def resolveMethod (ct : ClassTable) (pos : DeclPos) (curCls : Option ClassKey)
    (owner : ClassKey) (label : String) (ms : List MethodInfo)
    (args : List (Ty × ValCat)) : Except String MethodInfo := do
  let viable := ms.filter fun md => argsAcceptBool ct pos curCls md.paramTys args
  match viable with
  | [] =>
    throw s!"no viable overload of '{Pretty.printClassKey owner}::{label}' for arguments {fmtArgTys args}"
  | md :: rest =>
    if rest.all (fun md' => md'.paramTys == md.paramTys) then
      .ok md
    else
      throw s!"ambiguous call to '{Pretty.printClassKey owner}::{label}' with arguments {fmtArgTys args}: C++17 may rank multiple viable overloads, whereas Core C++ requires a unique viable candidate"

/-! ## Expression type checker -/

mutual

/-- Check expression `e`, synthesizing its type, value category and `DeltaMap`. -/
def checkExpr (fp : FlatProgram) (ct : ClassTable) (entry : FunEntry)
    (Γ : TyEnv) : Expr → Except String (Ty × ValCat × DeltaMap)
  | .intLit z =>
    if z ≤ 2147483647 then .ok (.int, .pr, [])
    else throw s!"integer literal {z} exceeds 32 bit signed int range (2147483647): C++17 promotes larger literals to wider integer types, whereas Core C++ has only 32 bit signed int"
  | .boolLit _ => .ok (.bool, .pr, [])
  | .nullptr => .ok (.nullT, .pr, [])
  | .var x =>
    match Γ.lookup x with
    | some τ => .ok (τ, .lv, [])
    | none => throw s!"unbound variable '{x}' (rejected by both C++17 and Core C++)"
  | .this =>
    match entry.ownerCls with
    | some C => .ok (.ptr C.toTy, .pr, [])
    | none => throw "'this' used outside a non-static member body (rejected by both C++17 and Core C++)"
  | .unop .neg e => do
    let (τ, _, m) ← checkExpr fp ct entry Γ e
    if τ == .int then .ok (.int, .pr, m)
    else throw s!"unary '-' requires 'int', got '{fmtTy τ}' (C++17 allows integral promotions such as 'bool' to 'int', whereas Core C++ forbids implicit bool-to-int conversion)"
  | .unop .not e => do
    let (τ, _, m) ← checkExpr fp ct entry Γ e
    if τ == .bool then .ok (.bool, .pr, m)
    else throw s!"unary '!' requires 'bool', got '{fmtTy τ}' (C++17 contextually converts integers and pointers to 'bool', whereas Core C++ forbids implicit conversion to 'bool')"
  | .deref e => do
    let (τ, _, m) ← checkExpr fp ct entry Γ e
    match τ with
    | .ptr t =>
      if isValidTy ct t then .ok (t, .lv, m)
      else throw s!"cannot dereference pointer to invalid type '{fmtTy t}'"
    | _ =>
      throw s!"cannot dereference non-pointer type '{fmtTy τ}' (rejected by both C++17 and Core C++)"
  | .field e g => do
    let (τ, _, m) ← checkExpr fp ct entry Γ e
    match τ with
    | .cls qn ts =>
      let κ : ClassKey := ⟨qn, ts⟩
      if !ct.complete κ entry.pos entry.ownerCls then
        throw s!"member access '.{g}' on incomplete class '{Pretty.printClassKey κ}' (rejected by C++17 [class.mem], and Core C++ checks completeness at the template definition point)"
      match ct.memberLookup κ g with
      | some (.field S fi) =>
        if !accessibleBool entry.ownerCls S fi.vis then
          throw s!"field '{Pretty.printClassKey S}::{g}' is private and inaccessible here (rejected by both C++17 and Core C++)"
        .ok (fi.ty, .lv, m)
      | some (.methods S _) =>
        throw s!"'{Pretty.printClassKey S}::{g}' is a method, not a field (rejected by both C++17 and Core C++)"
      | none =>
        throw s!"class '{Pretty.printClassKey κ}' has no member named '{g}' (rejected by both C++17 and Core C++)"
    | _ =>
      throw s!"member access '.{g}' requires a class object, got '{fmtTy τ}' (rejected by both C++17 and Core C++)"
  | .binop op e₁ e₂ ι => do
    let (τ₁, _, m₁) ← checkExpr fp ct entry Γ e₁
    let (τ₂, k₂, m₂) ← checkExpr fp ct entry Γ e₂
    match τ₁ with
    | .cls qn ts =>
      let κ : ClassKey := ⟨qn, ts⟩
      if !ct.complete κ entry.pos entry.ownerCls then
        throw s!"operator '{Pretty.printBinOp op}' on incomplete class '{Pretty.printClassKey κ}'"
      match ct.opLookup κ (.op op) with
      | none =>
        throw s!"class '{Pretty.printClassKey κ}' declares no 'operator{Pretty.printBinOp op}' (rejected by both C++17 and Core C++)"
      | some (S, ms) =>
        let md ← resolveMethod ct entry.pos entry.ownerCls S s!"operator{Pretty.printBinOp op}" ms [(τ₂, k₂)]
        if !accessibleBool entry.ownerCls S md.vis then
          throw s!"'{Pretty.printClassKey S}::operator{Pretty.printBinOp op}' is private and inaccessible here (rejected by both C++17 and Core C++)"
        let res := Res.opMember (.method S (.op op) md.paramTys)
        .ok (md.ret.ty, ParamTy.valCat md.ret, ((entry.sig, ι), res) :: m₁ ++ m₂)
    | _ =>
      if BinOp.isArith op then
        if τ₁ == .int && τ₂ == .int then
          .ok (.int, .pr, ((entry.sig, ι), .builtinOp op) :: m₁ ++ m₂)
        else
          throw s!"arithmetic operator '{Pretty.printBinOp op}' requires two 'int' operands, got '{fmtTy τ₁}' and '{fmtTy τ₂}' (C++17 allows pointer arithmetic and bool-to-int promotion, whereas Core C++ forbids both)"
      else if BinOp.isRel op then
        if τ₁ == .int && τ₂ == .int then
          .ok (.bool, .pr, ((entry.sig, ι), .builtinOp op) :: m₁ ++ m₂)
        else
          throw s!"relational operator '{Pretty.printBinOp op}' requires two 'int' operands, got '{fmtTy τ₁}' and '{fmtTy τ₂}' (C++17 permits relational comparison on pointers and booleans, whereas Core C++ rejects it because comparing unrelated pointers is unspecified)"
      else if BinOp.isEq op then
        if (τ₁ == .int || τ₁ == .bool || τ₁ == .nullT) && τ₁ == τ₂ then
          .ok (.bool, .pr, ((entry.sig, ι), .builtinOp op) :: m₁ ++ m₂)
        else
          match compositePtr? ct entry.pos entry.ownerCls τ₁ τ₂ with
          | some _ =>
            .ok (.bool, .pr, ((entry.sig, ι), .builtinOp op) :: m₁ ++ m₂)
          | none =>
            throw s!"equality operator '{Pretty.printBinOp op}' cannot compare '{fmtTy τ₁}' and '{fmtTy τ₂}' (Core C++ allows equal basic types, nullptr_t, or pointers with a composite pointer type)"
      else
        throw s!"unsupported binary operator '{Pretty.printBinOp op}'"
  | .and e₁ e₂ => do
    let (τ₁, _, m₁) ← checkExpr fp ct entry Γ e₁
    let (τ₂, _, m₂) ← checkExpr fp ct entry Γ e₂
    if τ₁ == .bool && τ₂ == .bool then .ok (.bool, .pr, m₁ ++ m₂)
    else throw s!"logical '&&' requires two 'bool' operands, got '{fmtTy τ₁}' and '{fmtTy τ₂}' (C++17 contextually converts integers and pointers to 'bool', whereas Core C++ requires 'bool')"
  | .or e₁ e₂ => do
    let (τ₁, _, m₁) ← checkExpr fp ct entry Γ e₁
    let (τ₂, _, m₂) ← checkExpr fp ct entry Γ e₂
    if τ₁ == .bool && τ₂ == .bool then .ok (.bool, .pr, m₁ ++ m₂)
    else throw s!"logical '||' requires two 'bool' operands, got '{fmtTy τ₁}' and '{fmtTy τ₂}' (C++17 contextually converts integers and pointers to 'bool', whereas Core C++ requires 'bool')"
  | .cond e₁ e₂ e₃ ι => do
    let (τ₁, _, m₁) ← checkExpr fp ct entry Γ e₁
    if τ₁ != .bool then
      throw s!"conditional condition requires 'bool', got '{fmtTy τ₁}' (C++17 contextually converts to 'bool', whereas Core C++ requires 'bool')"
    let (τ₂, k₂, m₂) ← checkExpr fp ct entry Γ e₂
    let (τ₃, k₃, m₃) ← checkExpr fp ct entry Γ e₃
    let tail := m₁ ++ m₂ ++ m₃
    if τ₂ == .void && τ₃ == .void then
      .ok (.void, .pr, ((entry.sig, ι), .condCat .pr) :: tail)
    else if τ₂ == τ₃ && k₂ == .lv && k₃ == .lv && τ₂ != .void then
      .ok (τ₂, .lv, ((entry.sig, ι), .condCat .lv) :: tail)
    else if (τ₂ == .int || τ₂ == .bool || τ₂ == .nullT) && τ₂ == τ₃ then
      .ok (τ₂, .pr, ((entry.sig, ι), .condCat .pr) :: tail)
    else
      match compositePtr? ct entry.pos entry.ownerCls τ₂ τ₃ with
      | some τc =>
        .ok (τc, .pr, ((entry.sig, ι), .condCat .pr) :: tail)
      | none =>
        throw s!"incompatible conditional branches '{fmtTy τ₂}' and '{fmtTy τ₃}'"
  | .call f es ι => do
    let (args, mArgs) ← checkExprs fp ct entry Γ es
    let (ps, ret) ← resolveFn fp ct entry.pos entry.ownerCls f args
    .ok (ret, .pr, ((entry.sig, ι), .fnCall (.fn f ps)) :: mArgs)
  | .methodCall e m es ι => do
    let (τ, _, mRecv) ← checkExpr fp ct entry Γ e
    match τ with
    | .cls qn ts =>
      let κ : ClassKey := ⟨qn, ts⟩
      if !ct.complete κ entry.pos entry.ownerCls then
        throw s!"method call '.{m}(...)' on incomplete class '{Pretty.printClassKey κ}'"
      let (args, mArgs) ← checkExprs fp ct entry Γ es
      match ct.memberLookup κ m with
      | some (.methods S ms) =>
        let md ← resolveMethod ct entry.pos entry.ownerCls S m ms args
        if !accessibleBool entry.ownerCls S md.vis then
          throw s!"method '{Pretty.printClassKey S}::{m}' is private and inaccessible here (rejected by both C++17 and Core C++)"
        let res :=
          if ct.virt S (.ident m) md.paramTys
          then Res.methodVirtual (.method S (.ident m) md.paramTys)
          else Res.methodStatic (.method S (.ident m) md.paramTys)
        .ok (md.ret.ty, ParamTy.valCat md.ret, ((entry.sig, ι), res) :: mRecv ++ mArgs)
      | some (.field S _) =>
        throw s!"'{Pretty.printClassKey S}::{m}' is a field, not a method (rejected by both C++17 and Core C++)"
      | none =>
        throw s!"class '{Pretty.printClassKey κ}' has no member named '{m}' (rejected by both C++17 and Core C++)"
    | _ =>
      throw s!"method call '.{m}(...)' requires a class object, got '{fmtTy τ}' (rejected by both C++17 and Core C++)"
  | .index e₁ e₂ ι => do
    let (τ₁, _, m₁) ← checkExpr fp ct entry Γ e₁
    let (τ₂, k₂, m₂) ← checkExpr fp ct entry Γ e₂
    match τ₁ with
    | .ptr τ =>
      if !isValidValueTy ct τ then
        throw s!"cannot subscript pointer to class type '{fmtTy τ}': C++17 allows 'p[0]' on a single object pointer, whereas Core C++ separates object pointers from arrays and allows subscripting only on arrays of value types"
      if τ₂ != .int then
        throw s!"array subscript requires 'int' index, got '{fmtTy τ₂}' (C++17 promotes 'bool' to 'int', whereas Core C++ requires 'int')"
      .ok (τ, .lv, ((entry.sig, ι), .builtinSub) :: m₁ ++ m₂)
    | .cls qn ts =>
      let κ : ClassKey := ⟨qn, ts⟩
      if !ct.complete κ entry.pos entry.ownerCls then
        throw s!"subscript 'operator[]' on incomplete class '{Pretty.printClassKey κ}'"
      match ct.opLookup κ .index with
      | none =>
        throw s!"class '{Pretty.printClassKey κ}' declares no 'operator[]' (rejected by both C++17 and Core C++)"
      | some (S, ms) =>
        let md ← resolveMethod ct entry.pos entry.ownerCls S "operator[]" ms [(τ₂, k₂)]
        if !accessibleBool entry.ownerCls S md.vis then
          throw s!"'{Pretty.printClassKey S}::operator[]' is private and inaccessible here (rejected by both C++17 and Core C++)"
        let res := Res.subMember (.method S .index md.paramTys)
        .ok (md.ret.ty, ParamTy.valCat md.ret, ((entry.sig, ι), res) :: m₁ ++ m₂)
    | _ =>
      throw s!"cannot subscript value of type '{fmtTy τ₁}' (rejected by both C++17 and Core C++)"
  | .newObj τ es ι => do
    if !isDeclaredAt fp entry.pos τ then
      throw s!"type '{fmtTy τ}' used before its declaration in 'new' (rejected by both C++17 and Core C++)"
    match τ.subst entry.tSubst with
    | .cls qn ts =>
      let κ : ClassKey := ⟨qn, ts⟩
      if !ct.complete κ entry.pos entry.ownerCls then
        throw s!"cannot instantiate incomplete class '{Pretty.printClassKey κ}' with 'new'"
      match ct.effectiveCtor κ with
      | none =>
        throw s!"unknown class '{Pretty.printClassKey κ}' in 'new'"
      | some ctor =>
        if !accessibleBool entry.ownerCls κ ctor.vis then
          throw s!"constructor of '{Pretty.printClassKey κ}' is private and inaccessible here (rejected by both C++17 and Core C++)"
        let (args, mArgs) ← checkExprs fp ct entry Γ es
        if !argsAcceptBool ct entry.pos entry.ownerCls ctor.paramTys args then
          throw s!"constructor of '{Pretty.printClassKey κ}' expects {fmtParamTys ctor.paramTys}, got {fmtArgTys args}"
        .ok (.ptr κ.toTy, .pr, ((entry.sig, ι), .newObj κ) :: mArgs)
    | τ' =>
      throw s!"'new {fmtTy τ'}(...)' requires a class type: C++17 allows scalar heap allocation with 'new int(...)', whereas Core C++ restricts object 'new' to classes and uses 'new T[n]()' for scalars"
  | .newArr τ e ι => do
    if !isDeclaredAt fp entry.pos τ then
      throw s!"type '{fmtTy τ}' used before its declaration in 'new[]' (rejected by both C++17 and Core C++)"
    let τ' := τ.subst entry.tSubst
    if !isValidValueTy ct τ' then
      throw s!"array element type '{fmtTy τ'}' must be 'int', 'bool' or a pointer: C++17 allows arrays of class objects, whereas Core C++ restricts arrays to value types"
    match τ'.initVal? with
    | none =>
      throw s!"array element type '{fmtTy τ'}' has no zero-initialization value"
    | some iv =>
      let (τe, _, m) ← checkExpr fp ct entry Γ e
      if τe != .int then
        throw s!"array size in 'new[]' requires 'int', got '{fmtTy τe}'"
      match constEval e with
      | some (.int n) =>
        if n < 0 then
          throw s!"negative constant array size {n} in 'new[]' (rejected by both C++17 [expr.new] ¶7 and Core C++)"
        else
          .ok (.ptr τ', .pr, ((entry.sig, ι), .newArr iv) :: m)
      | _ =>
        .ok (.ptr τ', .pr, ((entry.sig, ι), .newArr iv) :: m)

/-- Pointwise expression checking (`ExprsType`). -/
def checkExprs (fp : FlatProgram) (ct : ClassTable) (entry : FunEntry)
    (Γ : TyEnv) : List Expr → Except String (List (Ty × ValCat) × DeltaMap)
  | [] => .ok ([], [])
  | e :: es => do
    let (τ, k, m₁) ← checkExpr fp ct entry Γ e
    let (rest, m₂) ← checkExprs fp ct entry Γ es
    .ok ((τ, k) :: rest, m₁ ++ m₂)

end

/-! ## Command type checker -/

mutual

/-- Check command `c`, returning the updated environment and synthesized `DeltaMap`. -/
def checkCmd (fp : FlatProgram) (ct : ClassTable) (entry : FunEntry)
    (Γ : TyEnv) : Cmd → Except String (TyEnv × DeltaMap)
  | .block cs => do
    let (_, m) ← checkCmds fp ct entry Γ cs
    .ok (Γ, m)
  | .ite e t eBranch => do
    let (τ, _, mCond) ← checkExpr fp ct entry Γ e
    if τ != .bool then
      throw s!"'if' condition requires 'bool', got '{fmtTy τ}' (C++17 contextually converts to 'bool', whereas Core C++ requires 'bool')"
    let (_, mT) ← checkCmds fp ct entry Γ t
    let (_, mE) ← checkCmds fp ct entry Γ eBranch
    .ok (Γ, mCond ++ mT ++ mE)
  | .while e body => do
    let (τ, _, mCond) ← checkExpr fp ct entry Γ e
    if τ != .bool then
      throw s!"'while' condition requires 'bool', got '{fmtTy τ}' (C++17 contextually converts to 'bool', whereas Core C++ requires 'bool')"
    let (_, mB) ← checkCmds fp ct entry Γ body
    .ok (Γ, mCond ++ mB)
  | .retVoid =>
    if entry.ret == ⟨.void, false⟩ then .ok (Γ, [])
    else throw s!"empty 'return;' in function returning '{Pretty.printParamTy entry.ret}' (rejected by both C++17 and Core C++)"
  | .ret e => do
    let (τe, k, m) ← checkExpr fp ct entry Γ e
    if entry.ret.byRef then
      if k == .lv && τe == entry.ret.ty then .ok (Γ, m)
      else throw s!"return expression of type '{fmtTy τe}' cannot bind to reference return type '{Pretty.printParamTy entry.ret}' (Core C++ requires an lvalue of exact type, with no derived-to-base reference binding)"
    else if entry.ret.ty == .void then
      if !entry.isCtorOrDtor && τe == .void then .ok (Γ, m)
      else if entry.isCtorOrDtor then
        throw "constructors and destructors cannot return an expression (rejected by both C++17 and Core C++)"
      else
        throw s!"'return' expression in 'void' function has type '{fmtTy τe}', expected 'void' (rejected by both C++17 and Core C++)"
    else
      if convertsBool ct entry.pos entry.ownerCls τe entry.ret.ty then .ok (Γ, m)
      else throw s!"cannot convert return value of type '{fmtTy τe}' to '{fmtTy entry.ret.ty}'"
  | .decl τ x e => do
    if !isDeclaredAt fp entry.pos τ then
      throw s!"type '{fmtTy τ}' used before its declaration in variable '{x}' (rejected by both C++17 and Core C++)"
    let τ' := τ.subst entry.tSubst
    if !isValidValueTy ct τ' then
      throw s!"variable '{x}' cannot have type '{fmtTy τ'}': C++17 allows stack-allocated class objects, whereas Core C++ keeps all class objects on the heap via 'new' and pointers"
    let (τe, _, m) ← checkExpr fp ct entry Γ e
    if !convertsBool ct entry.pos entry.ownerCls τe τ' then
      throw s!"cannot initialize '{fmtTy τ'} {x}' from expression of type '{fmtTy τe}'"
    .ok (Γ.extend x τ', m)
  | .declRef τ x e => do
    if !isDeclaredAt fp entry.pos τ then
      throw s!"type '{fmtTy τ}' used before its declaration in reference '{x}' (rejected by both C++17 and Core C++)"
    let τ' := τ.subst entry.tSubst
    if !isValidTy ct τ' then
      throw s!"reference '{x}' cannot refer to invalid type '{fmtTy τ'}'"
    let (τe, k, m) ← checkExpr fp ct entry Γ e
    if k != .lv || τe != τ' then
      throw s!"reference '{fmtTy τ'}& {x}' requires an lvalue of exact type '{fmtTy τ'}', got '{fmtTy τe}' (C++17 allows derived-to-base reference binding, whereas Core C++ requires exact type)"
    .ok (Γ.extend x τ', m)
  | .declAuto x e => do
    let (τ, _, m) ← checkExpr fp ct entry Γ e
    if !isValidValueTy ct τ then
      throw s!"'auto {x}' cannot deduce type '{fmtTy τ}': C++17 allows 'auto' to deduce class types or 'std::nullptr_t', whereas Core C++ restricts 'auto' to 'int', 'bool' and pointer types"
    .ok (Γ.extend x τ, m)
  | .assign e₁ e₂ => do
    let (τ₁, k₁, m₁) ← checkExpr fp ct entry Γ e₁
    if k₁ != .lv then
      throw "left-hand side of '=' must be an lvalue (rejected by both C++17 and Core C++)"
    if !isValidValueTy ct τ₁ then
      throw s!"cannot assign to object of type '{fmtTy τ₁}': C++17 supports copy assignment on class objects, whereas Core C++ forbids copying objects"
    let (τ₂, _, m₂) ← checkExpr fp ct entry Γ e₂
    if !convertsBool ct entry.pos entry.ownerCls τ₂ τ₁ then
      throw s!"cannot assign value of type '{fmtTy τ₂}' to '{fmtTy τ₁}'"
    .ok (Γ, m₁ ++ m₂)
  | .exprStmt e => do
    let (_, _, m) ← checkExpr fp ct entry Γ e
    .ok (Γ, m)
  | .delete e ι => do
    let (τ, _, m) ← checkExpr fp ct entry Γ e
    match τ with
    | .ptr (.cls qn ts) =>
      let κ : ClassKey := ⟨qn, ts⟩
      if !ct.complete κ entry.pos entry.ownerCls then
        throw s!"cannot 'delete' pointer to incomplete class '{Pretty.printClassKey κ}'"
      match ct.effectiveDtor κ with
      | none =>
        throw s!"unknown class '{Pretty.printClassKey κ}' in 'delete'"
      | some dtor =>
        if !accessibleBool entry.ownerCls κ dtor.vis then
          throw s!"destructor of '{Pretty.printClassKey κ}' is private and inaccessible here (rejected by both C++17 and Core C++)"
        .ok (Γ, ((entry.sig, ι), .deleteCls κ) :: m)
    | _ =>
      throw s!"'delete' requires a class pointer, got '{fmtTy τ}': C++17 allows 'delete' on scalar pointers or null 'int*', whereas Core C++ restricts 'delete' to class pointers and uses 'delete[]' for arrays"
  | .deleteArr e => do
    let (τ, _, m) ← checkExpr fp ct entry Γ e
    match τ with
    | .ptr t =>
      if isValidValueTy ct t then .ok (Γ, m)
      else throw s!"'delete[]' requires a value-type array pointer, got '{fmtTy τ}': C++17 allows 'delete[]' on class pointers (including null), whereas Core C++ restricts 'delete[]' to arrays of value types"
    | _ =>
      throw s!"'delete[]' requires a pointer, got '{fmtTy τ}' (rejected by both C++17 and Core C++)"

/-- Sequential command list checking (`CmdsCheck`). -/
def checkCmds (fp : FlatProgram) (ct : ClassTable) (entry : FunEntry)
    (Γ : TyEnv) : List Cmd → Except String (TyEnv × DeltaMap)
  | [] => .ok (Γ, [])
  | c :: cs => do
    let (Γ₁, m₁) ← checkCmd fp ct entry Γ c
    let (Γ₂, m₂) ← checkCmds fp ct entry Γ₁ cs
    .ok (Γ₂, m₁ ++ m₂)

end

/-! ## Declaration well-formedness checker (`WellFormed`) -/

def ctorDtorNamesMatchBool (clsName : String) (ms : List Member) : Bool :=
  ms.all fun
    | .ctor _ n _ _ => n == clsName
    | .dtor _ _ n _ => n == clsName
    | _ => true

def checkMethod (ct : ClassTable) (ci : ClassInfo) (m : MethodInfo) : Except String Unit := do
  if !nodupBool (m.params.map (·.name)) then
    throw s!"duplicate parameter name in method of '{Pretty.printClassKey ci.key}' (rejected by both C++17 and Core C++)"
  if !validMethodRetBool ct m.ret then
    throw s!"invalid method return type '{Pretty.printParamTy m.ret}' in '{Pretty.printClassKey ci.key}': C++17 allows returning class objects by value, whereas Core C++ forbids objects by value"
  if !(m.params.all fun pr => validParamTyBool ct pr.pty) then
    throw s!"invalid method parameter type in '{Pretty.printClassKey ci.key}': C++17 allows class parameters by value, whereas Core C++ requires pointers or references"
  let isOp := match m.name with | .ident _ => false | _ => true
  if isOp && !(m.params.length == 1 && !m.isVirtual && !m.isOverride) then
    throw s!"operator member in '{Pretty.printClassKey ci.key}' must take one parameter and cannot be virtual or override (C++17 allows virtual operators, whereas Core C++ forbids them)"
  if m.isOverride then
    let hasBaseVirt := (ct.bases ci.key).any fun b =>
      ct.virt b m.name m.paramTys &&
      match ct.lookup b with
      | some bi => bi.methods.any fun bm => bm.name == m.name && bm.paramTys == m.paramTys
      | none => false
    if !hasBaseVirt then
      throw s!"method marked 'override' in '{Pretty.printClassKey ci.key}' does not override a virtual base method (rejected by both C++17 and Core C++)"
  let retMatchesBases := (ct.bases ci.key).all fun b =>
    match ct.lookup b with
    | none => true
    | some bi =>
      bi.methods.all fun bm =>
        !(bm.name == m.name && bm.paramTys == m.paramTys && ct.virt b m.name m.paramTys) ||
        m.ret == bm.ret
  if !retMatchesBases then
    throw s!"overriding method in '{Pretty.printClassKey ci.key}' changes return type: C++17 allows covariant return types, whereas Core C++ requires exact return type equality"
  .ok ()

def checkMethods (ct : ClassTable) (ci : ClassInfo) : List MethodInfo → Except String Unit
  | [] => .ok ()
  | m :: ms => do
    checkMethod ct ci m
    checkMethods ct ci ms

def checkClassInfo (ct : ClassTable) (ci : ClassInfo) : Except String Unit := do
  if !nodupBool (ci.fields.map (·.name)) then
    throw s!"duplicate field name in class '{Pretty.printClassKey ci.key}' (rejected by both C++17 and Core C++)"
  if !(ci.fields.all fun f => ci.methods.all fun m => m.name != .ident f.name) then
    throw s!"class '{Pretty.printClassKey ci.key}' declares both a field and a method with the same name (rejected by both C++17 and Core C++)"
  if !nodupBool (ci.methods.map fun m => (m.name, m.paramTys)) then
    throw s!"duplicate method signature in class '{Pretty.printClassKey ci.key}' (rejected by both C++17 and Core C++)"
  if !(ci.fields.all fun f => isValidValueTy ct f.ty) then
    throw s!"invalid field type in class '{Pretty.printClassKey ci.key}': C++17 allows class-typed fields by value, whereas Core C++ restricts fields to 'int', 'bool' and pointer types"
  checkMethods ct ci ci.methods
  match ci.ctor with
  | none => pure ()
  | some c =>
    if !nodupBool (c.params.map (·.name)) then
      throw s!"duplicate parameter name in constructor of '{Pretty.printClassKey ci.key}' (rejected by both C++17 and Core C++)"
    if !(c.params.all fun pr => validParamTyBool ct pr.pty) then
      throw s!"invalid constructor parameter type in '{Pretty.printClassKey ci.key}'"
  if !ct.chainAcyclic ci.key then
    throw s!"cyclic inheritance chain involving '{Pretty.printClassKey ci.key}' (rejected by both C++17 and Core C++)"
  match ci.base with
  | none => pure ()
  | some b =>
    if !ct.complete b ci.pos none then
      throw s!"base class '{Pretty.printClassKey b}' of '{Pretty.printClassKey ci.key}' is incomplete (rejected by both C++17 and Core C++)"
    match ct.effectiveCtor b with
    | some bc =>
      if !(bc.params == [] && bc.vis == .pub) then
        throw s!"base class '{Pretty.printClassKey b}' must have a public zero-argument constructor: C++17 supports member initializer lists for base constructors, whereas Core C++ has no initializer lists"
    | none =>
      throw s!"base class '{Pretty.printClassKey b}' not found"
    match ct.effectiveDtor b with
    | some bd =>
      if bd.vis != .pub then
        throw s!"base class '{Pretty.printClassKey b}' must have a public destructor (Core C++ requires public base destructors)"
    | none =>
      throw s!"base class '{Pretty.printClassKey b}' not found"
  let noFieldShadow := ci.fields.all fun f =>
    (ct.bases ci.key).all fun b =>
      match ct.lookup b with
      | none => true
      | some bi => bi.fields.all fun bf => bf.name != f.name
  if !noFieldShadow then
    throw s!"class '{Pretty.printClassKey ci.key}' redeclares a field of a base class: C++17 allows field shadowing, whereas Core C++ forbids it"
  .ok ()

def checkClassInfoList (ct : ClassTable) : List ClassInfo → Except String Unit
  | [] => .ok ()
  | ci :: rest => do
    checkClassInfo ct ci
    checkClassInfoList ct rest

/-- Check all 13 declaration well-formedness conditions (`WellFormed`). -/
def checkWellFormed (p : Program) (insts : List ClassKey)
    (ct : ClassTable) (φ : FunTable) : Except String Unit := do
  let fp := flattenProgram p
  if !(fp.fns.all fun f => f.ns == []) then
    throw "functions cannot be declared inside a namespace: C++17 allows namespace functions, whereas Core C++ restricts functions to the global namespace"
  if !nodupBool (fp.clsDefs.map (·.qn) ++ fp.tmplDefs.map (·.qn)) then
    throw "duplicate class or class template definition (rejected by both C++17 and Core C++)"
  if !((fp.clsFwds.map (·.qn) ++ fp.clsDefs.map (·.qn) ++ fp.tmplDefs.map (·.qn)).all fun qn => !fp.namespaces.contains qn) then
    throw "class or class template shares a qualified name with a namespace (rejected by both C++17 and Core C++)"
  if !(fp.fns.all fun f => !fp.namespaces.contains ⟨[], f.name⟩) then
    throw "function shares a name with a global namespace (rejected by both C++17 and Core C++)"
  if !(fp.clsFwds.all fun fwd => fp.clsDefs.any fun d => d.qn == fwd.qn) then
    throw "forward-declared class has no definition: C++17 allows unused incomplete classes, whereas Core C++ requires every forward-declared class to be defined"
  let fwdDefined := fp.fns.all fun f =>
    !f.body.isNone ||
    fp.fns.any fun d => d.body.isSome && d.name == f.name &&
      d.params.map (·.pty) == f.params.map (·.pty) && d.ret == f.ret
  let fwdAgree := fp.fns.all fun f₁ => fp.fns.all fun f₂ =>
    !(f₁.name == f₂.name && f₁.params.map (·.pty) == f₂.params.map (·.pty)) || f₁.ret == f₂.ret
  if !fwdDefined || !fwdAgree then
    throw "inconsistent or undefined function forward declaration (Core C++ requires every declared function to have a matching definition)"
  let defs := fp.fns.filter (·.body.isSome)
  if !nodupBool (defs.map fun f => Sig.fn f.name (f.params.map (·.pty))) then
    throw "duplicate function definition with identical signature (rejected by both C++17 and Core C++)"
  let mainDefOk := match φ.lookup (.fn "main" []) with
    | some e => e.ret == ⟨.int, false⟩
    | none => false
  let mainUnoverloaded := fp.fns.all fun f =>
    f.name != "main" || (f.params == [] && f.ret == .int)
  if !mainDefOk || !mainUnoverloaded then
    throw "'main()' must be defined returning 'int' and cannot be overloaded (C++17 also permits 'int main(int, char**)', whereas Core C++ requires 'int main()')"
  let fnsValid := fp.fns.all fun f =>
    nodupBool (f.params.map (·.name)) &&
    validFnRetBool ct f.ret &&
    isDeclaredAt fp f.pos f.ret &&
    f.params.all fun pr => validParamTyBool ct pr.pty && isDeclaredAt fp f.pos pr.pty.ty
  if !fnsValid then
    throw "invalid parameter or return type in function declaration (Core C++ forbids 'void' parameters, class values by copy and duplicate parameter names)"
  let clsValid := fp.clsDefs.all fun c =>
    countCtors c.members ≤ 1 && countDtors c.members ≤ 1 &&
    ctorDtorNamesMatchBool c.qn.name c.members &&
    c.types.all fun τ => isDeclaredAt fp c.pos τ
  let tmplValid := fp.tmplDefs.all fun t =>
    nodupBool t.tparams && !t.tparams.contains t.qn.name &&
    countCtors t.members ≤ 1 && countDtors t.members ≤ 1 &&
    ctorDtorNamesMatchBool t.qn.name t.members &&
    t.types.all fun τ => isDeclaredAt fp t.pos τ
  if !clsValid || !tmplValid then
    throw "invalid class or template header or member count (Core C++ allows at most one constructor and one destructor per class, whereas C++17 allows overloaded constructors)"
  if !(fp.tmplDefs.all fun t => insts.any fun s => s.qn == t.qn) then
    throw "unused class template: C++17 allows uninstantiated templates, whereas Core C++ requires every class template to have at least one specialization"
  if !(insts.all fun s => s.targs.all fun τ => isValidTy ct τ) then
    throw "invalid template argument (Core C++ forbids 'void' as a template argument, whereas C++17 allows it when unused)"
  checkClassInfoList ct ct

/-! ## Program checker -/

/-- Check all bodies in `entries`, concatenating their `DeltaMap`s in order. -/
def checkEntries (fp : FlatProgram) (ct : ClassTable) :
    List FunEntry → Except String DeltaMap
  | [] => .ok []
  | entry :: rest => do
    let (_, m₁) ← checkCmds fp ct entry (paramEnv entry.params) entry.body
    let m₂ ← checkEntries fp ct rest
    .ok (m₁ ++ m₂)

/-- Check a Bare Core C++ program `p`, returning its resolution map `Δ` on success. -/
def check (p : Program) : Except String Delta := do
  match computeInst p with
  | none =>
    throw "template instantiation failed (invalid template arguments or specialization chain exceeds depth 32: C++17 instantiates lazily and permits deeper chains, whereas Core C++ checks specializations eagerly up to depth 32)"
  | some insts =>
    let fp := flattenProgram p
    let ct := buildClassTable p insts
    let φ := buildFunTable p ct
    checkWellFormed p insts ct φ
    let m ← checkEntries fp ct φ
    if !m.isConsistent then
      throw "inconsistent duplicate label in Bare Core C++ AST"
    match φ.lookup (.fn "main" []) with
    | some e =>
      if e.ret == ⟨.int, false⟩ then .ok m.toDelta
      else throw "'main()' must return 'int'"
    | none =>
      throw "'main()' is not defined"

end CoreCpp.Bare.Check
