import CoreCpp.Bare.Program

set_option doc.verso true

/-!
# Static semantics of Bare Core C++

The relational static semantics of Bare Core C++ ($`B`), from
{lit}`.claude/bare-core-cpp.md`. One inductive proposition per judgment and one
constructor per rule, each documented in natural semantics notation with Verso
KaTeX rules.

With a program $`P` fixed, $`\mathrm{fp} = \mathrm{flattenProgram}(P)`,
$`\mathcal{C} = \mathcal{C}(P)` and $`\Phi = \Phi(P)` stay implicit in the
expression and command judgments.

## Judgments

* $`\mathrm{pos}, C? \vdash \tau_1 \leadsto \tau_2` ({lit}`Converts`), implicit conversion from $`\tau_1` to $`\tau_2`.
* $`\mathrm{pos}, C? \vdash \tau_1 \sqcup \tau_2 = \tau` ({lit}`CompositePtr`), composite pointer type $`\tau` of $`\tau_1` and $`\tau_2`.
* $`\mathrm{pos}, C? \vdash (\tau, k) \lhd \upsilon` ({lit}`ArgAccepts`), argument $`(\tau, k)` accepted by parameter type $`\upsilon`.
* $`\mathrm{pos}, C? \vdash (\bar{\tau}, \bar{k}) \lhd^* \bar{\upsilon}` ({lit}`ArgsAccept`), argument list $`(\bar{\tau}, \bar{k})` accepted by parameter list $`\bar{\upsilon}`.
* $`\Gamma \vdash_{\Delta, F} e : \tau, k` ({lit}`HasType`), expression $`e` has type $`\tau` and value category $`k`.
* $`\Gamma \vdash_{\Delta, F} \bar{e} :^* (\bar{\tau}, \bar{k})` ({lit}`ExprsType`), expression list $`\bar{e}` has types and categories $`(\bar{\tau}, \bar{k})`.
* $`\Gamma \vdash_{\Delta, F} c \dashv \Gamma'` ({lit}`CmdCheck`), command $`c` checks from $`\Gamma` to $`\Gamma'`.
* $`\Gamma \vdash_{\Delta, F} \bar{c} \dashv^* \Gamma'` ({lit}`CmdsCheck`), command list $`\bar{c}` checks from $`\Gamma` to $`\Gamma'`.
* $`\vdash P \Rightarrow \Delta` ({lit}`ProgCheck`), program $`P` checks with resolution map $`\Delta`.

## Context Functions of $`F \in \Phi(P)`

An entry $`F` of $`\Phi(P)` carries its signature $`\mathrm{sig}(F)`,
declaration position $`\mathrm{pos}(F)`, owning class option
$`\mathrm{owner}(F)` ({lit}`some C` inside a member of $`C`, {lit}`none` in a
global function), template substitution $`\theta(F)`, parameter list
$`\mathrm{params}(F)` with initial environment
$`\Gamma_F = \mathrm{paramEnv}(\mathrm{params}(F))`, result type
$`\mathrm{ret}(F)`, body $`\mathrm{body}(F)` and constructor or destructor flag
$`\mathrm{ctorOrDtor}(F)`. Inside $`F`, $`\vdash_F` abbreviates
$`\mathrm{pos}(F), \mathrm{owner}(F) \vdash` and $`\Delta(F, \iota)` abbreviates
$`\Delta(\mathrm{sig}(F), \iota)`.

## Auxiliary Predicates and Partial Functions

Partial functions written $`f(x) = y` mean {lit}`f x = some y`.

* $`\Gamma(x) = \tau` and $`\Gamma[x \mapsto \tau]`, implemented by {lit}`TyEnv.lookup` and {lit}`TyEnv.extend`.
* $`\mathrm{Inst}(P) = I`, $`\mathcal{C}(P, I)` and $`\Phi(P, \mathcal{C})`, implemented by {name}`CoreCpp.Bare.computeInst`, {name}`CoreCpp.Bare.buildClassTable` and {name}`CoreCpp.Bare.buildFunTable`.
* $`\mathrm{wf}(P, I, \mathcal{C}, \Phi)`, $`\mathrm{labels}(\Phi)` and $`\mathrm{dom}(\Delta)`, implemented by {lit}`WellFormed`, {name}`CoreCpp.Bare.labelsOf` and the defined domain of $`\Delta`.
* $`\mathrm{validTy}(\tau)` and $`\mathrm{validValueTy}(\tau)`, implemented by {lit}`isValidTy` and {lit}`isValidValueTy`.
* $`\mathrm{declaredAt}(\tau, \mathrm{pos})`, implemented by {lit}`isDeclaredAt`.
* $`\theta(F)(\tau)`, implemented by {name}`CoreCpp.Bare.Ty.subst`.
* $`\mathrm{initVal}(\tau) = v`, implemented by {name}`CoreCpp.Bare.Ty.initVal?`.
* $`\mathrm{constEval}(e) = v`, implemented by {lit}`constEval`.
* $`\mathrm{chain}(D)`, implemented by {name}`CoreCpp.Bare.ClassTable.chain`.
* $`\mathrm{complete}(\kappa, \mathrm{pos}, C?)`, implemented by {name}`CoreCpp.Bare.ClassTable.complete`.
* $`\mathrm{accessible}(C?, S, a)`, implemented by {lit}`Accessible` ($`a = \mathsf{public} \lor C? = \mathsf{some}\,S`).
* $`\mathrm{memberLookup}(\kappa, g) = \mathsf{field}(S, a, \tau)` and $`\mathrm{memberLookup}(\kappa, m) = \mathsf{methods}(S, \mathit{ms})`, implemented by {name}`CoreCpp.Bare.ClassTable.memberLookup`.
* $`\mathrm{opLookup}(\kappa, m) = (S, \mathit{ms})`, implemented by {name}`CoreCpp.Bare.ClassTable.opLookup`.
* $`\mathrm{effectiveCtor}(\kappa) = (a, \bar{\upsilon})` and $`\mathrm{effectiveDtor}(\kappa) = a`, implemented by {name}`CoreCpp.Bare.ClassTable.effectiveCtor` and {name}`CoreCpp.Bare.ClassTable.effectiveDtor`.
* $`\mathrm{virt}(S, m, \bar{\upsilon})`, implemented by {name}`CoreCpp.Bare.ClassTable.virt`.
* $`\mathrm{viableFn}(F, f, (\bar{\tau}, \bar{k})) = (\bar{\upsilon}, \tau)`, implemented by {lit}`UniqueViableFn`.
* $`\mathrm{viableMethod}(F, \mathit{ms}, (\bar{\tau}, \bar{k})) = (a, \upsilon, \bar{\upsilon})`, implemented by {lit}`UniqueViableMethod`.
* $`\mathrm{tyOf}(\upsilon)` and $`\mathrm{valCat}(\upsilon)`, implemented by {name}`CoreCpp.Bare.ParamTy.ty` and {lit}`ParamTy.valCat` ($`\mathsf{lv}` for $`\tau\mathtt{\&}`, $`\mathsf{pr}` for $`\tau`).
-/

namespace CoreCpp.Bare.Static

open CoreCpp.Bare

/-! ## Core constant expression evaluation -/

/-- Minimum 32 bit signed integer ($`-2^{31}`). -/
def int32Min : Int := -2147483648

/-- Maximum 32 bit signed integer ($`2^{31} - 1`). -/
def int32Max : Int := 2147483647

/-- Constant values produced by {lit}`constEval`. -/
inductive ConstVal where
  | int (n : Int)
  | bool (b : Bool)
  | null
  deriving Repr, BEq, DecidableEq

/-- Range check for 32 bit signed two's complement arithmetic. -/
def checkInt32 (n : Int) : Option ConstVal :=
  if int32Min ≤ n && n ≤ int32Max then some (.int n) else none

/-- Partial evaluation of core constant expressions of $`B`. Returns {name}`none`
on any non constant construct, signed overflow, or division or remainder by zero. -/
def constEval : Expr → Option ConstVal
  | .intLit z =>
    if z ≤ 2147483647 then some (.int (Int.ofNat z)) else none
  | .boolLit b => some (.bool b)
  | .nullptr => some .null
  | .unop .neg e =>
    match constEval e with
    | some (.int n) => checkInt32 (-n)
    | _ => none
  | .unop .not e =>
    match constEval e with
    | some (.bool b) => some (.bool (!b))
    | _ => none
  | .binop op l r _ =>
    match constEval l, constEval r with
    | some (.int a), some (.int b) =>
      match op with
      | .add => checkInt32 (a + b)
      | .sub => checkInt32 (a - b)
      | .mul => checkInt32 (a * b)
      | .div => if b == 0 then none else checkInt32 (Int.tdiv a b)
      | .mod => if b == 0 || (a == int32Min && b == -1) then none else checkInt32 (Int.tmod a b)
      | .lt  => some (.bool (a < b))
      | .le  => some (.bool (a ≤ b))
      | .gt  => some (.bool (a > b))
      | .ge  => some (.bool (a ≥ b))
      | .eq  => some (.bool (a == b))
      | .ne  => some (.bool (a != b))
    | some (.bool a), some (.bool b) =>
      match op with
      | .eq => some (.bool (a == b))
      | .ne => some (.bool (a != b))
      | _ => none
    | some .null, some .null =>
      match op with
      | .eq => some (.bool true)
      | .ne => some (.bool false)
      | _ => none
    | _, _ => none
  | .and l r =>
    match constEval l with
    | some (.bool false) => some (.bool false)
    | some (.bool true) =>
      match constEval r with
      | some (.bool b) => some (.bool b)
      | _ => none
    | _ => none
  | .or l r =>
    match constEval l with
    | some (.bool true) => some (.bool true)
    | some (.bool false) =>
      match constEval r with
      | some (.bool b) => some (.bool b)
      | _ => none
    | _ => none
  | .cond c t e _ =>
    match constEval c with
    | some (.bool true) => constEval t
    | some (.bool false) => constEval e
    | _ => none
  | _ => none

/-! ## Static typing environments and helper predicates -/

/-- Type environment $`\Gamma`, mapping variable names to types other than
$`\mathsf{void}` and $`\mathsf{nullptr\_t}` (references $`\tau\mathtt{\&}\ x`
map $`x` to $`\tau`). -/
abbrev TyEnv := List (String × Ty)

def TyEnv.lookup (Γ : TyEnv) (x : String) : Option Ty :=
  (Γ.find? (·.1 == x)).map (·.2)

def TyEnv.extend (Γ : TyEnv) (x : String) (τ : Ty) : TyEnv :=
  (x, τ) :: Γ

/-- Initial environment $`\Gamma_F` binding the parameters of $`F`. -/
def paramEnv (ps : List Param) : TyEnv :=
  ps.map fun p => (p.name, p.pty.ty)

/-- Access control checking whether a member, constructor or destructor of
{lean}`owner` with visibility {lean}`vis` is accessible in class context
{lean}`curCls` (either {lit}`public` or {lean}`curCls = some owner`). -/
def Accessible (curCls : Option ClassKey) (owner : ClassKey) (vis : Vis) : Prop :=
  vis = .pub ∨ curCls = some owner

/-- Whether an operator is arithmetic ($`\mathtt{+}, \mathtt{-}, \mathtt{*}, \mathtt{/}, \mathtt{\%}`). -/
def BinOp.isArith : BinOp → Bool
  | .add | .sub | .mul | .div | .mod => true
  | _ => false

/-- Whether an operator is relational ($`\mathtt{<}, \mathtt{<=}, \mathtt{>}, \mathtt{>=}`). -/
def BinOp.isRel : BinOp → Bool
  | .lt | .le | .gt | .ge => true
  | _ => false

/-- Whether an operator is equality ($`\mathtt{==}, \mathtt{!=}`). -/
def BinOp.isEq : BinOp → Bool
  | .eq | .ne => true
  | _ => false

/-! ## Type validity and declaration before use -/

mutual
/-- Whether a concrete type $`\tau` (other than $`\mathsf{void}` and
$`\mathsf{nullptr\_t}`) mentions only defined classes and valid template
specializations present in {lean}`ct`. -/
def isValidTy (ct : ClassTable) : Ty → Bool
  | .int | .bool => true
  | .cls qn ts => (ct.lookup ⟨qn, ts⟩).isSome && isValidTyList ct ts
  | .ptr t => isValidTy ct t
  | .void | .tparam _ | .nullT => false

/-- Pointwise {name}`isValidTy` over a list of template arguments. -/
def isValidTyList (ct : ClassTable) : List Ty → Bool
  | [] => true
  | t :: ts => isValidTy ct t && isValidTyList ct ts
end

/-- Whether $`\tau` is a valid value or array element type ($`\mathsf{int}`,
$`\mathsf{bool}`, or pointer to a valid type in {lean}`ct`). -/
def isValidValueTy (ct : ClassTable) : Ty → Bool
  | .int | .bool => true
  | .ptr t => isValidTy ct t
  | _ => false

mutual
/-- Whether every class and class template occurring in an unsubstituted type
$`\tau` is declared at or before {lean}`pos` in {lean}`fp`. -/
def isDeclaredAt (fp : FlatProgram) (pos : DeclPos) : Ty → Bool
  | .int | .bool | .void | .tparam _ => true
  | .nullT => false
  | .ptr t => isDeclaredAt fp pos t
  | .cls qn [] =>
    fp.clsFwds.any (fun f => f.qn == qn && f.pos ≤ pos) ||
    fp.clsDefs.any (fun d => d.qn == qn && d.pos ≤ pos)
  | .cls qn (a :: as) =>
    fp.tmplDefs.any (fun t => t.qn == qn && t.tparams.length == (a :: as).length && t.pos ≤ pos) &&
    isDeclaredAtList fp pos (a :: as)

/-- Pointwise {name}`isDeclaredAt` over a list of template arguments. -/
def isDeclaredAtList (fp : FlatProgram) (pos : DeclPos) : List Ty → Bool
  | [] => true
  | t :: ts => isDeclaredAt fp pos t && isDeclaredAtList fp pos ts
end

/-! ## Implicit conversions and composite pointer types -/

/-- Implicit value conversions $`\mathrm{pos}, C? \vdash \tau_1 \leadsto \tau_2`,
covering identity on value types, null pointer conversion from
$`\mathsf{nullptr\_t}`, and derived to base pointer conversion requiring
completeness of $`D`. -/
inductive Converts (ct : ClassTable) (pos : DeclPos) (curCls : Option ClassKey) :
    Ty → Ty → Prop where
  /--
  $$`\dfrac{\mathrm{validValueTy}(\tau)}{\mathrm{pos}, C? \vdash \tau \leadsto \tau}\;\textsf{(Conv-Refl)}`
  -/
  | refl (τ : Ty) :
      isValidValueTy ct τ = true →
      Converts ct pos curCls τ τ
  /--
  $$`\dfrac{\mathrm{validTy}(\tau)}{\mathrm{pos}, C? \vdash \mathsf{nullptr\_t} \leadsto \tau*}\;\textsf{(Conv-Null)}`
  -/
  | nullPtr (τ : Ty) :
      isValidTy ct τ = true →
      Converts ct pos curCls .nullT (.ptr τ)
  /--
  $$`\dfrac{B \in \mathrm{chain}(D) \qquad \mathrm{complete}(D, \mathrm{pos}, C?)}{\mathrm{pos}, C? \vdash D* \leadsto B*}\;\textsf{(Conv-Derived)}`
  -/
  | derivedToBase (D B : ClassKey) :
      B ∈ ct.chain D →
      ct.complete D pos curCls = true →
      Converts ct pos curCls (.ptr D.toTy) (.ptr B.toTy)

/-- Composite pointer type $`\mathrm{pos}, C? \vdash \tau_1 \sqcup \tau_2 = \tau`
for two pointer or $`\mathsf{nullptr\_t}` operands. -/
inductive CompositePtr (ct : ClassTable) (pos : DeclPos) (curCls : Option ClassKey) :
    Ty → Ty → Ty → Prop where
  /--
  $$`\dfrac{\mathrm{validTy}(\tau)}{\mathrm{pos}, C? \vdash \tau* \sqcup \tau* = \tau*}\;\textsf{(Comp-Eq)}`
  -/
  | eqPtr (τ : Ty) :
      isValidTy ct τ = true →
      CompositePtr ct pos curCls (.ptr τ) (.ptr τ) (.ptr τ)
  /--
  $$`\dfrac{\mathrm{validTy}(\tau)}{\mathrm{pos}, C? \vdash \mathsf{nullptr\_t} \sqcup \tau* = \tau*}\;\textsf{(Comp-Null-L)}`
  -/
  | nullLeft (τ : Ty) :
      isValidTy ct τ = true →
      CompositePtr ct pos curCls .nullT (.ptr τ) (.ptr τ)
  /--
  $$`\dfrac{\mathrm{validTy}(\tau)}{\mathrm{pos}, C? \vdash \tau* \sqcup \mathsf{nullptr\_t} = \tau*}\;\textsf{(Comp-Null-R)}`
  -/
  | nullRight (τ : Ty) :
      isValidTy ct τ = true →
      CompositePtr ct pos curCls (.ptr τ) .nullT (.ptr τ)
  /--
  $$`\dfrac{B \in \mathrm{chain}(D) \qquad \mathrm{complete}(D, \mathrm{pos}, C?)}{\mathrm{pos}, C? \vdash D* \sqcup B* = B*}\;\textsf{(Comp-Derived-L)}`
  -/
  | derivedLeft (D B : ClassKey) :
      B ∈ ct.chain D →
      ct.complete D pos curCls = true →
      CompositePtr ct pos curCls (.ptr D.toTy) (.ptr B.toTy) (.ptr B.toTy)
  /--
  $$`\dfrac{B \in \mathrm{chain}(D) \qquad \mathrm{complete}(D, \mathrm{pos}, C?)}{\mathrm{pos}, C? \vdash B* \sqcup D* = B*}\;\textsf{(Comp-Derived-R)}`
  -/
  | derivedRight (B D : ClassKey) :
      B ∈ ct.chain D →
      ct.complete D pos curCls = true →
      CompositePtr ct pos curCls (.ptr B.toTy) (.ptr D.toTy) (.ptr B.toTy)

/-- Parameter acceptance $`\mathrm{pos}, C? \vdash (\tau, k) \lhd \upsilon` for
one argument, by value via {name}`Converts` or by reference requiring an lvalue
of exact type $`\tau`. -/
inductive ArgAccepts (ct : ClassTable) (pos : DeclPos) (curCls : Option ClassKey) :
    ParamTy → Ty → ValCat → Prop where
  /--
  $$`\dfrac{\mathrm{validValueTy}(\tau) \qquad \mathrm{pos}, C? \vdash \tau' \leadsto \tau}{\mathrm{pos}, C? \vdash (\tau', k) \lhd \tau}\;\textsf{(Arg-Val)}`
  -/
  | byVal (τ τ' : Ty) (k : ValCat) :
      isValidValueTy ct τ = true →
      Converts ct pos curCls τ' τ →
      ArgAccepts ct pos curCls ⟨τ, false⟩ τ' k
  /--
  $$`\dfrac{\mathrm{validTy}(\tau)}{\mathrm{pos}, C? \vdash (\tau, \mathsf{lv}) \lhd \tau\mathtt{\&}}\;\textsf{(Arg-Ref)}`
  -/
  | byRef (τ : Ty) :
      isValidTy ct τ = true →
      ArgAccepts ct pos curCls ⟨τ, true⟩ τ .lv

/-- Pointwise parameter acceptance
$`\mathrm{pos}, C? \vdash (\bar{\tau}, \bar{k}) \lhd^* \bar{\upsilon}` over
argument lists. -/
inductive ArgsAccept (ct : ClassTable) (pos : DeclPos) (curCls : Option ClassKey) :
    List ParamTy → List (Ty × ValCat) → Prop where
  /--
  $$`\dfrac{}{\mathrm{pos}, C? \vdash [] \lhd^* []}\;\textsf{(Args-Nil)}`
  -/
  | nil : ArgsAccept ct pos curCls [] []
  /--
  $$`\dfrac{\mathrm{pos}, C? \vdash (\tau, k) \lhd \upsilon \qquad \mathrm{pos}, C? \vdash (\bar{\tau}, \bar{k}) \lhd^* \bar{\upsilon}}{\mathrm{pos}, C? \vdash ((\tau, k) \mathbin{::} (\bar{\tau}, \bar{k})) \lhd^* (\upsilon \mathbin{::} \bar{\upsilon})}\;\textsf{(Args-Cons)}`
  -/
  | cons (p : ParamTy) (ps : List ParamTy) (τ : Ty) (k : ValCat) (rest : List (Ty × ValCat)) :
      ArgAccepts ct pos curCls p τ k →
      ArgsAccept ct pos curCls ps rest →
      ArgsAccept ct pos curCls (p :: ps) ((τ, k) :: rest)

/-! ## Overload candidate and unique viability predicates -/

/-- A global function candidate visible at {lean}`pos` (declared at or before
{lean}`pos`, never {lit}`main`). -/
def FnCandidate (fp : FlatProgram) (pos : DeclPos) (f : String)
    (ps : List ParamTy) (ret : Ty) : Prop :=
  f ≠ "main" ∧
  ∃ d ∈ fp.fns, d.ns = [] ∧ d.name = f ∧ d.pos ≤ pos ∧
    ps = d.params.map (·.pty) ∧ ret = d.ret

/-- Unique viable global function overload
$`\mathrm{viableFn}(F, f, (\bar{\tau}, \bar{k})) = (\bar{\upsilon}, \tau)` at
{lean}`pos` in class context {lean}`curCls`. -/
def UniqueViableFn (fp : FlatProgram) (ct : ClassTable) (pos : DeclPos)
    (curCls : Option ClassKey) (f : String) (args : List (Ty × ValCat))
    (ps : List ParamTy) (ret : Ty) : Prop :=
  FnCandidate fp pos f ps ret ∧
  ArgsAccept ct pos curCls ps args ∧
  ∀ ps' ret', FnCandidate fp pos f ps' ret' →
    ArgsAccept ct pos curCls ps' args → ps' = ps

/-- Unique viable method overload
$`\mathrm{viableMethod}(F, \mathit{ms}, (\bar{\tau}, \bar{k})) = (a, \upsilon, \bar{\upsilon})`
among {lean}`overloads` declared in one class. -/
def UniqueViableMethod (ct : ClassTable) (pos : DeclPos) (curCls : Option ClassKey)
    (overloads : List MethodInfo) (args : List (Ty × ValCat)) (md : MethodInfo) : Prop :=
  md ∈ overloads ∧
  ArgsAccept ct pos curCls md.paramTys args ∧
  ∀ md' ∈ overloads, ArgsAccept ct pos curCls md'.paramTys args →
    md'.paramTys = md.paramTys

/-- Result value category $`\mathrm{valCat}(\upsilon)` for a method returning
$`\upsilon`. -/
def ParamTy.valCat (u : ParamTy) : ValCat :=
  if u.byRef then .lv else .pr

/-! ## Expression typing $`\Gamma \vdash_{\Delta, F} e : \tau, k` -/

mutual

/-- Expression typing judgment $`\Gamma \vdash_{\Delta, F} e : \tau, k`. The
entry {lean}`entry` fixes $`F`, giving $`\mathrm{sig}(F)`, $`\mathrm{pos}(F)`,
$`\mathrm{owner}(F)` and $`\theta(F)`. -/
inductive HasType (fp : FlatProgram) (ct : ClassTable) (Δ : Delta) (entry : FunEntry) :
    TyEnv → Expr → Ty → ValCat → Prop where

  /--
  $$`\dfrac{0 \le z \le 2^{31} - 1}{\Gamma \vdash_{\Delta, F} z : \mathsf{int}, \mathsf{pr}}\;\textsf{(T-Int)}`
  -/
  | tIntLit (Γ : TyEnv) (z : Nat) :
      z ≤ 2147483647 →
      HasType fp ct Δ entry Γ (.intLit z) .int .pr

  /--
  $$`\dfrac{}{\Gamma \vdash_{\Delta, F} b : \mathsf{bool}, \mathsf{pr}}\;\textsf{(T-Bool)}`
  -/
  | tBoolLit (Γ : TyEnv) (b : Bool) :
      HasType fp ct Δ entry Γ (.boolLit b) .bool .pr

  /--
  $$`\dfrac{}{\Gamma \vdash_{\Delta, F} \mathtt{nullptr} : \mathsf{nullptr\_t}, \mathsf{pr}}\;\textsf{(T-Null)}`
  -/
  | tNullptr (Γ : TyEnv) :
      HasType fp ct Δ entry Γ .nullptr .nullT .pr

  /--
  $$`\dfrac{\Gamma(x) = \tau}{\Gamma \vdash_{\Delta, F} x : \tau, \mathsf{lv}}\;\textsf{(T-Var)}`
  -/
  | tVar (Γ : TyEnv) (x : String) (τ : Ty) :
      Γ.lookup x = some τ →
      HasType fp ct Δ entry Γ (.var x) τ .lv

  /--
  $$`\dfrac{\mathrm{owner}(F) = \mathsf{some}\,C}{\Gamma \vdash_{\Delta, F} \mathtt{this} : C*, \mathsf{pr}}\;\textsf{(T-This)}`
  -/
  | tThis (Γ : TyEnv) (C : ClassKey) :
      entry.ownerCls = some C →
      HasType fp ct Δ entry Γ .this (.ptr C.toTy) .pr

  /--
  $$`\dfrac{\Gamma \vdash_{\Delta, F} e : \mathsf{int}, k}{\Gamma \vdash_{\Delta, F} -e : \mathsf{int}, \mathsf{pr}}\;\textsf{(T-Neg)}`
  -/
  | tNeg (Γ : TyEnv) (e : Expr) (k : ValCat) :
      HasType fp ct Δ entry Γ e .int k →
      HasType fp ct Δ entry Γ (.unop .neg e) .int .pr

  /--
  $$`\dfrac{\Gamma \vdash_{\Delta, F} e : \mathsf{bool}, k}{\Gamma \vdash_{\Delta, F} \,!e : \mathsf{bool}, \mathsf{pr}}\;\textsf{(T-Not)}`
  -/
  | tNot (Γ : TyEnv) (e : Expr) (k : ValCat) :
      HasType fp ct Δ entry Γ e .bool k →
      HasType fp ct Δ entry Γ (.unop .not e) .bool .pr

  /--
  $$`\dfrac{\Gamma \vdash_{\Delta, F} e : \tau*, k \qquad \mathrm{validTy}(\tau)}{\Gamma \vdash_{\Delta, F} {*e} : \tau, \mathsf{lv}}\;\textsf{(T-Deref)}`
  -/
  | tDeref (Γ : TyEnv) (e : Expr) (τ : Ty) (k : ValCat) :
      HasType fp ct Δ entry Γ e (.ptr τ) k →
      isValidTy ct τ = true →
      HasType fp ct Δ entry Γ (.deref e) τ .lv

  /--
  $$`\dfrac{\begin{array}{c} \Gamma \vdash_{\Delta, F} e : \kappa, k \qquad \mathrm{complete}(\kappa, \mathrm{pos}(F), \mathrm{owner}(F)) \\ \mathrm{memberLookup}(\kappa, g) = \mathsf{field}(S, a, \tau) \qquad \mathrm{accessible}(\mathrm{owner}(F), S, a) \end{array}}{\Gamma \vdash_{\Delta, F} e.g : \tau, \mathsf{lv}}\;\textsf{(T-Field)}`
  -/
  | tField (Γ : TyEnv) (e : Expr) (κ S : ClassKey) (k : ValCat) (g : String) (fi : FieldInfo) :
      HasType fp ct Δ entry Γ e κ.toTy k →
      ct.complete κ entry.pos entry.ownerCls = true →
      ct.memberLookup κ g = some (.field S fi) →
      Accessible entry.ownerCls S fi.vis →
      HasType fp ct Δ entry Γ (.field e g) fi.ty .lv

  /--
  $$`\dfrac{\begin{array}{c} \oplus \in \{\mathtt{+}, \mathtt{-}, \mathtt{*}, \mathtt{/}, \mathtt{\%}\} \qquad \Gamma \vdash_{\Delta, F} e_1 : \mathsf{int}, k_1 \\ \Gamma \vdash_{\Delta, F} e_2 : \mathsf{int}, k_2 \qquad \Delta(F, \iota) = \mathsf{builtinOp}(\oplus) \end{array}}{\Gamma \vdash_{\Delta, F} (e_1 \oplus e_2)^\iota : \mathsf{int}, \mathsf{pr}}\;\textsf{(T-BinOp-Arith)}`
  -/
  | tBinOpArith (Γ : TyEnv) (op : BinOp) (e₁ e₂ : Expr) (k₁ k₂ : ValCat) (ι : Label) :
      BinOp.isArith op = true →
      HasType fp ct Δ entry Γ e₁ .int k₁ →
      HasType fp ct Δ entry Γ e₂ .int k₂ →
      Δ (entry.sig, ι) = some (.builtinOp op) →
      HasType fp ct Δ entry Γ (.binop op e₁ e₂ ι) .int .pr

  /--
  $$`\dfrac{\begin{array}{c} \oplus \in \{\mathtt{<}, \mathtt{<=}, \mathtt{>}, \mathtt{>=}\} \qquad \Gamma \vdash_{\Delta, F} e_1 : \mathsf{int}, k_1 \\ \Gamma \vdash_{\Delta, F} e_2 : \mathsf{int}, k_2 \qquad \Delta(F, \iota) = \mathsf{builtinOp}(\oplus) \end{array}}{\Gamma \vdash_{\Delta, F} (e_1 \oplus e_2)^\iota : \mathsf{bool}, \mathsf{pr}}\;\textsf{(T-BinOp-Rel)}`
  -/
  | tBinOpRel (Γ : TyEnv) (op : BinOp) (e₁ e₂ : Expr) (k₁ k₂ : ValCat) (ι : Label) :
      BinOp.isRel op = true →
      HasType fp ct Δ entry Γ e₁ .int k₁ →
      HasType fp ct Δ entry Γ e₂ .int k₂ →
      Δ (entry.sig, ι) = some (.builtinOp op) →
      HasType fp ct Δ entry Γ (.binop op e₁ e₂ ι) .bool .pr

  /--
  $$`\dfrac{\begin{array}{c} \oplus \in \{\mathtt{==}, \mathtt{!=}\} \qquad \Gamma \vdash_{\Delta, F} e_1 : \tau, k_1 \qquad \Gamma \vdash_{\Delta, F} e_2 : \tau, k_2 \\ \tau \in \{\mathsf{int}, \mathsf{bool}, \mathsf{nullptr\_t}\} \qquad \Delta(F, \iota) = \mathsf{builtinOp}(\oplus) \end{array}}{\Gamma \vdash_{\Delta, F} (e_1 \oplus e_2)^\iota : \mathsf{bool}, \mathsf{pr}}\;\textsf{(T-BinOp-Eq-Basic)}`
  -/
  | tBinOpEqBasic (Γ : TyEnv) (op : BinOp) (e₁ e₂ : Expr) (τ : Ty) (k₁ k₂ : ValCat) (ι : Label) :
      BinOp.isEq op = true →
      (τ = .int ∨ τ = .bool ∨ τ = .nullT) →
      HasType fp ct Δ entry Γ e₁ τ k₁ →
      HasType fp ct Δ entry Γ e₂ τ k₂ →
      Δ (entry.sig, ι) = some (.builtinOp op) →
      HasType fp ct Δ entry Γ (.binop op e₁ e₂ ι) .bool .pr

  /--
  $$`\dfrac{\begin{array}{c} \oplus \in \{\mathtt{==}, \mathtt{!=}\} \qquad \Gamma \vdash_{\Delta, F} e_1 : \tau_1, k_1 \qquad \Gamma \vdash_{\Delta, F} e_2 : \tau_2, k_2 \\ \vdash_F \tau_1 \sqcup \tau_2 = \tau_c \qquad \Delta(F, \iota) = \mathsf{builtinOp}(\oplus) \end{array}}{\Gamma \vdash_{\Delta, F} (e_1 \oplus e_2)^\iota : \mathsf{bool}, \mathsf{pr}}\;\textsf{(T-BinOp-Eq-Ptr)}`
  -/
  | tBinOpEqPtr (Γ : TyEnv) (op : BinOp) (e₁ e₂ : Expr) (τ₁ τ₂ τc : Ty) (k₁ k₂ : ValCat) (ι : Label) :
      BinOp.isEq op = true →
      HasType fp ct Δ entry Γ e₁ τ₁ k₁ →
      HasType fp ct Δ entry Γ e₂ τ₂ k₂ →
      CompositePtr ct entry.pos entry.ownerCls τ₁ τ₂ τc →
      Δ (entry.sig, ι) = some (.builtinOp op) →
      HasType fp ct Δ entry Γ (.binop op e₁ e₂ ι) .bool .pr

  /--
  $$`\dfrac{\begin{array}{c} \Gamma \vdash_{\Delta, F} e_1 : \kappa, k_1 \qquad \mathrm{complete}(\kappa, \mathrm{pos}(F), \mathrm{owner}(F)) \qquad \Gamma \vdash_{\Delta, F} e_2 : \tau_2, k_2 \\ \mathrm{opLookup}(\kappa, \mathtt{operator}\oplus) = (S, \mathit{ms}) \qquad \mathrm{viableMethod}(F, \mathit{ms}, [(\tau_2, k_2)]) = (a, \upsilon, \bar{\upsilon}) \\ \mathrm{accessible}(\mathrm{owner}(F), S, a) \qquad \Delta(F, \iota) = \mathsf{opMember}(S\mathtt{{:}{:}operator}\oplus(\bar{\upsilon})) \end{array}}{\Gamma \vdash_{\Delta, F} (e_1 \oplus e_2)^\iota : \mathrm{tyOf}(\upsilon), \mathrm{valCat}(\upsilon)}\;\textsf{(T-BinOp-Member)}`
  -/
  | tBinOpMember (Γ : TyEnv) (op : BinOp) (e₁ e₂ : Expr) (κ S : ClassKey)
      (k₁ k₂ : ValCat) (τ₂ : Ty) (ms : List MethodInfo) (md : MethodInfo) (ι : Label) :
      HasType fp ct Δ entry Γ e₁ κ.toTy k₁ →
      ct.complete κ entry.pos entry.ownerCls = true →
      HasType fp ct Δ entry Γ e₂ τ₂ k₂ →
      ct.opLookup κ (.op op) = some (S, ms) →
      UniqueViableMethod ct entry.pos entry.ownerCls ms [(τ₂, k₂)] md →
      Accessible entry.ownerCls S md.vis →
      Δ (entry.sig, ι) = some (.opMember (.method S (.op op) md.paramTys)) →
      HasType fp ct Δ entry Γ (.binop op e₁ e₂ ι) md.ret.ty (ParamTy.valCat md.ret)

  /--
  $$`\dfrac{\Gamma \vdash_{\Delta, F} e_1 : \mathsf{bool}, k_1 \qquad \Gamma \vdash_{\Delta, F} e_2 : \mathsf{bool}, k_2}{\Gamma \vdash_{\Delta, F} e_1 \mathbin{\&\&} e_2 : \mathsf{bool}, \mathsf{pr}}\;\textsf{(T-And)}`
  -/
  | tAnd (Γ : TyEnv) (e₁ e₂ : Expr) (k₁ k₂ : ValCat) :
      HasType fp ct Δ entry Γ e₁ .bool k₁ →
      HasType fp ct Δ entry Γ e₂ .bool k₂ →
      HasType fp ct Δ entry Γ (.and e₁ e₂) .bool .pr

  /--
  $$`\dfrac{\Gamma \vdash_{\Delta, F} e_1 : \mathsf{bool}, k_1 \qquad \Gamma \vdash_{\Delta, F} e_2 : \mathsf{bool}, k_2}{\Gamma \vdash_{\Delta, F} e_1 \mathbin{||} e_2 : \mathsf{bool}, \mathsf{pr}}\;\textsf{(T-Or)}`
  -/
  | tOr (Γ : TyEnv) (e₁ e₂ : Expr) (k₁ k₂ : ValCat) :
      HasType fp ct Δ entry Γ e₁ .bool k₁ →
      HasType fp ct Δ entry Γ e₂ .bool k₂ →
      HasType fp ct Δ entry Γ (.or e₁ e₂) .bool .pr

  /--
  $$`\dfrac{\begin{array}{c} \Gamma \vdash_{\Delta, F} e_1 : \mathsf{bool}, k_1 \qquad \Gamma \vdash_{\Delta, F} e_2 : \mathsf{void}, k_2 \\ \Gamma \vdash_{\Delta, F} e_3 : \mathsf{void}, k_3 \qquad \Delta(F, \iota) = \mathsf{condCat}(\mathsf{pr}) \end{array}}{\Gamma \vdash_{\Delta, F} (e_1 \mathbin{?} e_2 \mathbin{:} e_3)^\iota : \mathsf{void}, \mathsf{pr}}\;\textsf{(T-Cond-Void)}`
  -/
  | tCondVoid (Γ : TyEnv) (e₁ e₂ e₃ : Expr) (k₁ k₂ k₃ : ValCat) (ι : Label) :
      HasType fp ct Δ entry Γ e₁ .bool k₁ →
      HasType fp ct Δ entry Γ e₂ .void k₂ →
      HasType fp ct Δ entry Γ e₃ .void k₃ →
      Δ (entry.sig, ι) = some (.condCat .pr) →
      HasType fp ct Δ entry Γ (.cond e₁ e₂ e₃ ι) .void .pr

  /--
  $$`\dfrac{\begin{array}{c} \Gamma \vdash_{\Delta, F} e_1 : \mathsf{bool}, k_1 \qquad \Gamma \vdash_{\Delta, F} e_2 : \tau, \mathsf{lv} \qquad \Gamma \vdash_{\Delta, F} e_3 : \tau, \mathsf{lv} \\ \tau \neq \mathsf{void} \qquad \Delta(F, \iota) = \mathsf{condCat}(\mathsf{lv}) \end{array}}{\Gamma \vdash_{\Delta, F} (e_1 \mathbin{?} e_2 \mathbin{:} e_3)^\iota : \tau, \mathsf{lv}}\;\textsf{(T-Cond-Lval)}`
  -/
  | tCondLval (Γ : TyEnv) (e₁ e₂ e₃ : Expr) (τ : Ty) (k₁ : ValCat) (ι : Label) :
      HasType fp ct Δ entry Γ e₁ .bool k₁ →
      HasType fp ct Δ entry Γ e₂ τ .lv →
      HasType fp ct Δ entry Γ e₃ τ .lv →
      τ ≠ .void →
      Δ (entry.sig, ι) = some (.condCat .lv) →
      HasType fp ct Δ entry Γ (.cond e₁ e₂ e₃ ι) τ .lv

  /--
  $$`\dfrac{\begin{array}{c} \Gamma \vdash_{\Delta, F} e_1 : \mathsf{bool}, k_1 \qquad \Gamma \vdash_{\Delta, F} e_2 : \tau, k_2 \qquad \Gamma \vdash_{\Delta, F} e_3 : \tau, k_3 \\ \tau \in \{\mathsf{int}, \mathsf{bool}, \mathsf{nullptr\_t}\} \qquad \neg(k_2 = \mathsf{lv} \land k_3 = \mathsf{lv}) \qquad \Delta(F, \iota) = \mathsf{condCat}(\mathsf{pr}) \end{array}}{\Gamma \vdash_{\Delta, F} (e_1 \mathbin{?} e_2 \mathbin{:} e_3)^\iota : \tau, \mathsf{pr}}\;\textsf{(T-Cond-Pr-Basic)}`
  -/
  | tCondPrBasic (Γ : TyEnv) (e₁ e₂ e₃ : Expr) (τ : Ty) (k₁ k₂ k₃ : ValCat) (ι : Label) :
      HasType fp ct Δ entry Γ e₁ .bool k₁ →
      HasType fp ct Δ entry Γ e₂ τ k₂ →
      HasType fp ct Δ entry Γ e₃ τ k₃ →
      (τ = .int ∨ τ = .bool ∨ τ = .nullT) →
      ¬(k₂ = .lv ∧ k₃ = .lv) →
      Δ (entry.sig, ι) = some (.condCat .pr) →
      HasType fp ct Δ entry Γ (.cond e₁ e₂ e₃ ι) τ .pr

  /--
  $$`\dfrac{\begin{array}{c} \Gamma \vdash_{\Delta, F} e_1 : \mathsf{bool}, k_1 \qquad \Gamma \vdash_{\Delta, F} e_2 : \tau_2, k_2 \qquad \Gamma \vdash_{\Delta, F} e_3 : \tau_3, k_3 \\ \vdash_F \tau_2 \sqcup \tau_3 = \tau_c \qquad \neg(\tau_2 = \tau_3 \land k_2 = \mathsf{lv} \land k_3 = \mathsf{lv}) \qquad \Delta(F, \iota) = \mathsf{condCat}(\mathsf{pr}) \end{array}}{\Gamma \vdash_{\Delta, F} (e_1 \mathbin{?} e_2 \mathbin{:} e_3)^\iota : \tau_c, \mathsf{pr}}\;\textsf{(T-Cond-Pr-Ptr)}`
  -/
  | tCondPrPtr (Γ : TyEnv) (e₁ e₂ e₃ : Expr) (τ₂ τ₃ τc : Ty) (k₁ k₂ k₃ : ValCat) (ι : Label) :
      HasType fp ct Δ entry Γ e₁ .bool k₁ →
      HasType fp ct Δ entry Γ e₂ τ₂ k₂ →
      HasType fp ct Δ entry Γ e₃ τ₃ k₃ →
      CompositePtr ct entry.pos entry.ownerCls τ₂ τ₃ τc →
      ¬(τ₂ = τ₃ ∧ k₂ = .lv ∧ k₃ = .lv) →
      Δ (entry.sig, ι) = some (.condCat .pr) →
      HasType fp ct Δ entry Γ (.cond e₁ e₂ e₃ ι) τc .pr

  /--
  $$`\dfrac{\begin{array}{c} \Gamma \vdash_{\Delta, F} \bar{e} :^* (\bar{\tau}, \bar{k}) \qquad \mathrm{viableFn}(F, f, (\bar{\tau}, \bar{k})) = (\bar{\upsilon}, \tau) \\ \Delta(F, \iota) = \mathsf{fnCall}(f(\bar{\upsilon})) \end{array}}{\Gamma \vdash_{\Delta, F} f(\bar{e})^\iota : \tau, \mathsf{pr}}\;\textsf{(T-Call)}`
  -/
  | tCall (Γ : TyEnv) (f : String) (es : List Expr) (args : List (Ty × ValCat))
      (ps : List ParamTy) (ret : Ty) (ι : Label) :
      ExprsType fp ct Δ entry Γ es args →
      UniqueViableFn fp ct entry.pos entry.ownerCls f args ps ret →
      Δ (entry.sig, ι) = some (.fnCall (.fn f ps)) →
      HasType fp ct Δ entry Γ (.call f es ι) ret .pr

  /--
  $$`\dfrac{\begin{array}{c} \Gamma \vdash_{\Delta, F} e : \kappa, k \qquad \mathrm{complete}(\kappa, \mathrm{pos}(F), \mathrm{owner}(F)) \qquad \Gamma \vdash_{\Delta, F} \bar{e} :^* (\bar{\tau}, \bar{k}) \\ \mathrm{memberLookup}(\kappa, m) = \mathsf{methods}(S, \mathit{ms}) \qquad \mathrm{viableMethod}(F, \mathit{ms}, (\bar{\tau}, \bar{k})) = (a, \upsilon, \bar{\upsilon}) \qquad \mathrm{accessible}(\mathrm{owner}(F), S, a) \\ \Delta(F, \iota) = \begin{cases} \mathsf{methodVirtual}(S\mathtt{{:}{:}}m(\bar{\upsilon})) & \text{if } \mathrm{virt}(S, m, \bar{\upsilon}) \\ \mathsf{methodStatic}(S\mathtt{{:}{:}}m(\bar{\upsilon})) & \text{otherwise} \end{cases} \end{array}}{\Gamma \vdash_{\Delta, F} e.m(\bar{e})^\iota : \mathrm{tyOf}(\upsilon), \mathrm{valCat}(\upsilon)}\;\textsf{(T-MethodCall)}`
  -/
  | tMethodCall (Γ : TyEnv) (e : Expr) (κ S : ClassKey) (k : ValCat) (m : String)
      (es : List Expr) (args : List (Ty × ValCat)) (ms : List MethodInfo)
      (md : MethodInfo) (ι : Label) :
      HasType fp ct Δ entry Γ e κ.toTy k →
      ct.complete κ entry.pos entry.ownerCls = true →
      ExprsType fp ct Δ entry Γ es args →
      ct.memberLookup κ m = some (.methods S ms) →
      UniqueViableMethod ct entry.pos entry.ownerCls ms args md →
      Accessible entry.ownerCls S md.vis →
      Δ (entry.sig, ι) = some (if ct.virt S (.ident m) md.paramTys
        then .methodVirtual (.method S (.ident m) md.paramTys)
        else .methodStatic (.method S (.ident m) md.paramTys)) →
      HasType fp ct Δ entry Γ (.methodCall e m es ι) md.ret.ty (ParamTy.valCat md.ret)

  /--
  $$`\dfrac{\begin{array}{c} \Gamma \vdash_{\Delta, F} e_1 : \tau*, k_1 \qquad \mathrm{validValueTy}(\tau) \\ \Gamma \vdash_{\Delta, F} e_2 : \mathsf{int}, k_2 \qquad \Delta(F, \iota) = \mathsf{builtinSub} \end{array}}{\Gamma \vdash_{\Delta, F} e_1[e_2]^\iota : \tau, \mathsf{lv}}\;\textsf{(T-Index-Builtin)}`
  -/
  | tIndexBuiltin (Γ : TyEnv) (e₁ e₂ : Expr) (τ : Ty) (k₁ k₂ : ValCat) (ι : Label) :
      HasType fp ct Δ entry Γ e₁ (.ptr τ) k₁ →
      isValidValueTy ct τ = true →
      HasType fp ct Δ entry Γ e₂ .int k₂ →
      Δ (entry.sig, ι) = some .builtinSub →
      HasType fp ct Δ entry Γ (.index e₁ e₂ ι) τ .lv

  /--
  $$`\dfrac{\begin{array}{c} \Gamma \vdash_{\Delta, F} e_1 : \kappa, k_1 \qquad \mathrm{complete}(\kappa, \mathrm{pos}(F), \mathrm{owner}(F)) \qquad \Gamma \vdash_{\Delta, F} e_2 : \tau_2, k_2 \\ \mathrm{opLookup}(\kappa, \mathtt{operator[]}) = (S, \mathit{ms}) \qquad \mathrm{viableMethod}(F, \mathit{ms}, [(\tau_2, k_2)]) = (a, \upsilon, \bar{\upsilon}) \\ \mathrm{accessible}(\mathrm{owner}(F), S, a) \qquad \Delta(F, \iota) = \mathsf{subMember}(S\mathtt{{:}{:}operator[]}(\bar{\upsilon})) \end{array}}{\Gamma \vdash_{\Delta, F} e_1[e_2]^\iota : \mathrm{tyOf}(\upsilon), \mathrm{valCat}(\upsilon)}\;\textsf{(T-Index-Member)}`
  -/
  | tIndexMember (Γ : TyEnv) (e₁ e₂ : Expr) (κ S : ClassKey) (k₁ k₂ : ValCat)
      (τ₂ : Ty) (ms : List MethodInfo) (md : MethodInfo) (ι : Label) :
      HasType fp ct Δ entry Γ e₁ κ.toTy k₁ →
      ct.complete κ entry.pos entry.ownerCls = true →
      HasType fp ct Δ entry Γ e₂ τ₂ k₂ →
      ct.opLookup κ .index = some (S, ms) →
      UniqueViableMethod ct entry.pos entry.ownerCls ms [(τ₂, k₂)] md →
      Accessible entry.ownerCls S md.vis →
      Δ (entry.sig, ι) = some (.subMember (.method S .index md.paramTys)) →
      HasType fp ct Δ entry Γ (.index e₁ e₂ ι) md.ret.ty (ParamTy.valCat md.ret)

  /--
  $$`\dfrac{\begin{array}{c} \mathrm{declaredAt}(\tau, \mathrm{pos}(F)) \qquad \theta(F)(\tau) = \kappa \qquad \mathrm{complete}(\kappa, \mathrm{pos}(F), \mathrm{owner}(F)) \\ \mathrm{effectiveCtor}(\kappa) = (a, \bar{\upsilon}) \qquad \mathrm{accessible}(\mathrm{owner}(F), \kappa, a) \\ \Gamma \vdash_{\Delta, F} \bar{e} :^* (\bar{\tau}, \bar{k}) \qquad \vdash_F (\bar{\tau}, \bar{k}) \lhd^* \bar{\upsilon} \qquad \Delta(F, \iota) = \mathsf{newObj}(\kappa) \end{array}}{\Gamma \vdash_{\Delta, F} (\mathtt{new}\ \tau(\bar{e}))^\iota : \kappa*, \mathsf{pr}}\;\textsf{(T-New-Obj)}`
  -/
  | tNewObj (Γ : TyEnv) (τ : Ty) (κ : ClassKey) (ctor : CtorInfo)
      (es : List Expr) (args : List (Ty × ValCat)) (ι : Label) :
      isDeclaredAt fp entry.pos τ = true →
      τ.subst entry.tSubst = κ.toTy →
      ct.complete κ entry.pos entry.ownerCls = true →
      ct.effectiveCtor κ = some ctor →
      Accessible entry.ownerCls κ ctor.vis →
      ExprsType fp ct Δ entry Γ es args →
      ArgsAccept ct entry.pos entry.ownerCls ctor.paramTys args →
      Δ (entry.sig, ι) = some (.newObj κ) →
      HasType fp ct Δ entry Γ (.newObj τ es ι) (.ptr κ.toTy) .pr

  /--
  $$`\dfrac{\begin{array}{c} \mathrm{declaredAt}(\tau, \mathrm{pos}(F)) \qquad \tau' = \theta(F)(\tau) \qquad \mathrm{validValueTy}(\tau') \qquad \mathrm{initVal}(\tau') = v \\ \Gamma \vdash_{\Delta, F} e : \mathsf{int}, k \qquad (\forall n,\ \mathrm{constEval}(e) = \mathsf{int}\,n \to 0 \le n) \qquad \Delta(F, \iota) = \mathsf{newArr}(v) \end{array}}{\Gamma \vdash_{\Delta, F} (\mathtt{new}\ \tau[e]())^\iota : \tau'*, \mathsf{pr}}\;\textsf{(T-New-Arr)}`
  -/
  | tNewArr (Γ : TyEnv) (τ τ' : Ty) (iv : InitVal) (e : Expr) (k : ValCat) (ι : Label) :
      isDeclaredAt fp entry.pos τ = true →
      τ' = τ.subst entry.tSubst →
      isValidValueTy ct τ' = true →
      τ'.initVal? = some iv →
      HasType fp ct Δ entry Γ e .int k →
      (∀ n, constEval e = some (.int n) → 0 ≤ n) →
      Δ (entry.sig, ι) = some (.newArr iv) →
      HasType fp ct Δ entry Γ (.newArr τ e ι) (.ptr τ') .pr

/-- Pointwise expression typing $`\Gamma \vdash_{\Delta, F} \bar{e} :^* (\bar{\tau}, \bar{k})`
over argument lists. -/
inductive ExprsType (fp : FlatProgram) (ct : ClassTable) (Δ : Delta) (entry : FunEntry) :
    TyEnv → List Expr → List (Ty × ValCat) → Prop where
  /--
  $$`\dfrac{}{\Gamma \vdash_{\Delta, F} [] :^* []}\;\textsf{(T-Exprs-Nil)}`
  -/
  | nil (Γ : TyEnv) : ExprsType fp ct Δ entry Γ [] []
  /--
  $$`\dfrac{\Gamma \vdash_{\Delta, F} e : \tau, k \qquad \Gamma \vdash_{\Delta, F} \bar{e} :^* (\bar{\tau}, \bar{k})}{\Gamma \vdash_{\Delta, F} (e \mathbin{::} \bar{e}) :^* ((\tau, k) \mathbin{::} (\bar{\tau}, \bar{k}))}\;\textsf{(T-Exprs-Cons)}`
  -/
  | cons (Γ : TyEnv) (e : Expr) (es : List Expr) (τ : Ty) (k : ValCat) (rest : List (Ty × ValCat)) :
      HasType fp ct Δ entry Γ e τ k →
      ExprsType fp ct Δ entry Γ es rest →
      ExprsType fp ct Δ entry Γ (e :: es) ((τ, k) :: rest)

end

/-! ## Command typing $`\Gamma \vdash_{\Delta, F} c \dashv \Gamma'` -/

mutual

/-- Command typing judgment $`\Gamma \vdash_{\Delta, F} c \dashv \Gamma'`. -/
inductive CmdCheck (fp : FlatProgram) (ct : ClassTable) (Δ : Delta) (entry : FunEntry) :
    TyEnv → Cmd → TyEnv → Prop where

  /--
  $$`\dfrac{\Gamma \vdash_{\Delta, F} \bar{c} \dashv^* \Gamma'}{\Gamma \vdash_{\Delta, F} \{\, \bar{c} \,\} \dashv \Gamma}\;\textsf{(T-Block)}`
  -/
  | tBlock (Γ Γ' : TyEnv) (cs : List Cmd) :
      CmdsCheck fp ct Δ entry Γ cs Γ' →
      CmdCheck fp ct Δ entry Γ (.block cs) Γ

  /--
  $$`\dfrac{\Gamma \vdash_{\Delta, F} e : \mathsf{bool}, k \qquad \Gamma \vdash_{\Delta, F} \bar{c}_1 \dashv^* \Gamma_1 \qquad \Gamma \vdash_{\Delta, F} \bar{c}_2 \dashv^* \Gamma_2}{\Gamma \vdash_{\Delta, F} \mathtt{if}\ (e)\ \{\, \bar{c}_1 \,\}\ \mathtt{else}\ \{\, \bar{c}_2 \,\} \dashv \Gamma}\;\textsf{(T-If)}`
  -/
  | tIte (Γ Γ₁ Γ₂ : TyEnv) (e : Expr) (k : ValCat) (t eBranch : List Cmd) :
      HasType fp ct Δ entry Γ e .bool k →
      CmdsCheck fp ct Δ entry Γ t Γ₁ →
      CmdsCheck fp ct Δ entry Γ eBranch Γ₂ →
      CmdCheck fp ct Δ entry Γ (.ite e t eBranch) Γ

  /--
  $$`\dfrac{\Gamma \vdash_{\Delta, F} e : \mathsf{bool}, k \qquad \Gamma \vdash_{\Delta, F} \bar{c} \dashv^* \Gamma'}{\Gamma \vdash_{\Delta, F} \mathtt{while}\ (e)\ \{\, \bar{c} \,\} \dashv \Gamma}\;\textsf{(T-While)}`
  -/
  | tWhile (Γ Γ' : TyEnv) (e : Expr) (k : ValCat) (body : List Cmd) :
      HasType fp ct Δ entry Γ e .bool k →
      CmdsCheck fp ct Δ entry Γ body Γ' →
      CmdCheck fp ct Δ entry Γ (.while e body) Γ

  /--
  $$`\dfrac{\mathrm{ret}(F) = \mathsf{void}}{\Gamma \vdash_{\Delta, F} \mathtt{return} \dashv \Gamma}\;\textsf{(T-Return-Void)}`
  -/
  | tRetVoid (Γ : TyEnv) :
      entry.ret = ⟨.void, false⟩ →
      CmdCheck fp ct Δ entry Γ .retVoid Γ

  /--
  $$`\dfrac{\mathrm{ret}(F) = \tau \qquad \tau \neq \mathsf{void} \qquad \Gamma \vdash_{\Delta, F} e : \tau', k \qquad \vdash_F \tau' \leadsto \tau}{\Gamma \vdash_{\Delta, F} \mathtt{return}\ e \dashv \Gamma}\;\textsf{(T-Return-Val)}`
  -/
  | tRetVal (Γ : TyEnv) (e : Expr) (τ τ' : Ty) (k : ValCat) :
      entry.ret = ⟨τ, false⟩ →
      τ ≠ .void →
      HasType fp ct Δ entry Γ e τ' k →
      Converts ct entry.pos entry.ownerCls τ' τ →
      CmdCheck fp ct Δ entry Γ (.ret e) Γ

  /--
  $$`\dfrac{\mathrm{ret}(F) = \tau\mathtt{\&} \qquad \Gamma \vdash_{\Delta, F} e : \tau, \mathsf{lv}}{\Gamma \vdash_{\Delta, F} \mathtt{return}\ e \dashv \Gamma}\;\textsf{(T-Return-Ref)}`
  -/
  | tRetRef (Γ : TyEnv) (e : Expr) (τ : Ty) :
      entry.ret = ⟨τ, true⟩ →
      HasType fp ct Δ entry Γ e τ .lv →
      CmdCheck fp ct Δ entry Γ (.ret e) Γ

  /--
  $$`\dfrac{\mathrm{ret}(F) = \mathsf{void} \qquad \neg\mathrm{ctorOrDtor}(F) \qquad \Gamma \vdash_{\Delta, F} e : \mathsf{void}, k}{\Gamma \vdash_{\Delta, F} \mathtt{return}\ e \dashv \Gamma}\;\textsf{(T-Return-VoidExpr)}`
  -/
  | tRetVoidExpr (Γ : TyEnv) (e : Expr) (k : ValCat) :
      entry.ret = ⟨.void, false⟩ →
      entry.isCtorOrDtor = false →
      HasType fp ct Δ entry Γ e .void k →
      CmdCheck fp ct Δ entry Γ (.ret e) Γ

  /--
  $$`\dfrac{\begin{array}{c} \mathrm{declaredAt}(\tau, \mathrm{pos}(F)) \qquad \tau' = \theta(F)(\tau) \qquad \mathrm{validValueTy}(\tau') \\ \Gamma \vdash_{\Delta, F} e : \tau_e, k \qquad \vdash_F \tau_e \leadsto \tau' \end{array}}{\Gamma \vdash_{\Delta, F} \tau\ x = e \dashv \Gamma[x \mapsto \tau']}\;\textsf{(T-Decl)}`
  -/
  | tDecl (Γ : TyEnv) (τ τ' τₑ : Ty) (x : String) (e : Expr) (k : ValCat) :
      isDeclaredAt fp entry.pos τ = true →
      τ' = τ.subst entry.tSubst →
      isValidValueTy ct τ' = true →
      HasType fp ct Δ entry Γ e τₑ k →
      Converts ct entry.pos entry.ownerCls τₑ τ' →
      CmdCheck fp ct Δ entry Γ (.decl τ x e) (Γ.extend x τ')

  /--
  $$`\dfrac{\mathrm{declaredAt}(\tau, \mathrm{pos}(F)) \qquad \tau' = \theta(F)(\tau) \qquad \mathrm{validTy}(\tau') \qquad \Gamma \vdash_{\Delta, F} e : \tau', \mathsf{lv}}{\Gamma \vdash_{\Delta, F} \tau\mathtt{\&}\ x = e \dashv \Gamma[x \mapsto \tau']}\;\textsf{(T-Decl-Ref)}`
  -/
  | tDeclRef (Γ : TyEnv) (τ τ' : Ty) (x : String) (e : Expr) :
      isDeclaredAt fp entry.pos τ = true →
      τ' = τ.subst entry.tSubst →
      isValidTy ct τ' = true →
      HasType fp ct Δ entry Γ e τ' .lv →
      CmdCheck fp ct Δ entry Γ (.declRef τ x e) (Γ.extend x τ')

  /--
  $$`\dfrac{\Gamma \vdash_{\Delta, F} e : \tau, k \qquad \mathrm{validValueTy}(\tau)}{\Gamma \vdash_{\Delta, F} \mathtt{auto}\ x = e \dashv \Gamma[x \mapsto \tau]}\;\textsf{(T-Decl-Auto)}`
  -/
  | tDeclAuto (Γ : TyEnv) (x : String) (e : Expr) (τ : Ty) (k : ValCat) :
      HasType fp ct Δ entry Γ e τ k →
      isValidValueTy ct τ = true →
      CmdCheck fp ct Δ entry Γ (.declAuto x e) (Γ.extend x τ)

  /--
  $$`\dfrac{\Gamma \vdash_{\Delta, F} e_1 : \tau, \mathsf{lv} \qquad \mathrm{validValueTy}(\tau) \qquad \Gamma \vdash_{\Delta, F} e_2 : \tau_2, k \qquad \vdash_F \tau_2 \leadsto \tau}{\Gamma \vdash_{\Delta, F} e_1 = e_2 \dashv \Gamma}\;\textsf{(T-Assign)}`
  -/
  | tAssign (Γ : TyEnv) (e₁ e₂ : Expr) (τ τ₂ : Ty) (k : ValCat) :
      HasType fp ct Δ entry Γ e₁ τ .lv →
      isValidValueTy ct τ = true →
      HasType fp ct Δ entry Γ e₂ τ₂ k →
      Converts ct entry.pos entry.ownerCls τ₂ τ →
      CmdCheck fp ct Δ entry Γ (.assign e₁ e₂) Γ

  /--
  $$`\dfrac{\Gamma \vdash_{\Delta, F} e : \tau, k}{\Gamma \vdash_{\Delta, F} e\mathtt{;} \dashv \Gamma}\;\textsf{(T-ExprStmt)}`
  -/
  | tExprStmt (Γ : TyEnv) (e : Expr) (τ : Ty) (k : ValCat) :
      HasType fp ct Δ entry Γ e τ k →
      CmdCheck fp ct Δ entry Γ (.exprStmt e) Γ

  /--
  $$`\dfrac{\begin{array}{c} \Gamma \vdash_{\Delta, F} e : \kappa*, k \qquad \mathrm{complete}(\kappa, \mathrm{pos}(F), \mathrm{owner}(F)) \\ \mathrm{effectiveDtor}(\kappa) = a \qquad \mathrm{accessible}(\mathrm{owner}(F), \kappa, a) \qquad \Delta(F, \iota) = \mathsf{deleteCls}(\kappa) \end{array}}{\Gamma \vdash_{\Delta, F} (\mathtt{delete}\ e)^\iota \dashv \Gamma}\;\textsf{(T-Delete)}`
  -/
  | tDelete (Γ : TyEnv) (e : Expr) (κ : ClassKey) (k : ValCat) (dtor : DtorInfo) (ι : Label) :
      HasType fp ct Δ entry Γ e (.ptr κ.toTy) k →
      ct.complete κ entry.pos entry.ownerCls = true →
      ct.effectiveDtor κ = some dtor →
      Accessible entry.ownerCls κ dtor.vis →
      Δ (entry.sig, ι) = some (.deleteCls κ) →
      CmdCheck fp ct Δ entry Γ (.delete e ι) Γ

  /--
  $$`\dfrac{\Gamma \vdash_{\Delta, F} e : \tau*, k \qquad \mathrm{validValueTy}(\tau)}{\Gamma \vdash_{\Delta, F} \mathtt{delete[]}\ e \dashv \Gamma}\;\textsf{(T-Delete-Arr)}`
  -/
  | tDeleteArr (Γ : TyEnv) (e : Expr) (τ : Ty) (k : ValCat) :
      HasType fp ct Δ entry Γ e (.ptr τ) k →
      isValidValueTy ct τ = true →
      CmdCheck fp ct Δ entry Γ (.deleteArr e) Γ

/-- Sequential command list typing $`\Gamma \vdash_{\Delta, F} \bar{c} \dashv^* \Gamma'`. -/
inductive CmdsCheck (fp : FlatProgram) (ct : ClassTable) (Δ : Delta) (entry : FunEntry) :
    TyEnv → List Cmd → TyEnv → Prop where
  /--
  $$`\dfrac{}{\Gamma \vdash_{\Delta, F} [] \dashv^* \Gamma}\;\textsf{(T-Cmds-Nil)}`
  -/
  | nil (Γ : TyEnv) : CmdsCheck fp ct Δ entry Γ [] Γ
  /--
  $$`\dfrac{\Gamma \vdash_{\Delta, F} c \dashv \Gamma_1 \qquad \Gamma_1 \vdash_{\Delta, F} \bar{c} \dashv^* \Gamma_2}{\Gamma \vdash_{\Delta, F} (c \mathbin{::} \bar{c}) \dashv^* \Gamma_2}\;\textsf{(T-Cmds-Cons)}`
  -/
  | cons (Γ Γ₁ Γ₂ : TyEnv) (c : Cmd) (cs : List Cmd) :
      CmdCheck fp ct Δ entry Γ c Γ₁ →
      CmdsCheck fp ct Δ entry Γ₁ cs Γ₂ →
      CmdsCheck fp ct Δ entry Γ (c :: cs) Γ₂

end

/-! ## Declaration well formedness $`\mathrm{wf}(P)` -/

/-- Valid parameter type ($`\tau` a valid value type, or $`\tau\mathtt{\&}` a
valid concrete type other than $`\mathsf{void}` and $`\mathsf{nullptr\_t}`). -/
def validParamTy (ct : ClassTable) (p : ParamTy) : Prop :=
  if p.byRef then isValidTy ct p.ty = true
  else isValidValueTy ct p.ty = true

/-- Valid method return type ($`\mathsf{void}`, a valid value type, or a valid
$`\tau\mathtt{\&}`). -/
def validMethodRet (ct : ClassTable) (u : ParamTy) : Prop :=
  if u.byRef then isValidTy ct u.ty = true
  else u.ty = .void ∨ isValidValueTy ct u.ty = true

/-- Valid function return type ($`\mathsf{void}` or a valid value type). -/
def validFnRet (ct : ClassTable) (τ : Ty) : Prop :=
  τ = .void ∨ isValidValueTy ct τ = true

def countCtors (ms : List Member) : Nat :=
  ms.foldl (fun n m => match m with | .ctor .. => n + 1 | _ => n) 0

def countDtors (ms : List Member) : Nat :=
  ms.foldl (fun n m => match m with | .dtor .. => n + 1 | _ => n) 0

def ctorDtorNamesMatch (clsName : String) (ms : List Member) : Prop :=
  ∀ m ∈ ms,
    (∀ vis n ps b, m = .ctor vis n ps b → n = clsName) ∧
    (∀ vis isV n b, m = .dtor vis isV n b → n = clsName)

/-- Declaration well formedness $`\mathrm{wf}(P)` from
{lit}`.claude/bare-core-cpp.md`. -/
structure WellFormed (p : Program) (insts : List ClassKey)
    (ct : ClassTable) (φ : FunTable) : Prop where
  /-- Functions live only in the global namespace. -/
  fnsGlobal :
    ∀ f ∈ (flattenProgram p).fns, f.ns = []
  /-- No two class definitions or class templates share a qualified name. -/
  uniqueClassNames :
    let fp := flattenProgram p
    (fp.clsDefs.map (·.qn) ++ fp.tmplDefs.map (·.qn)).Nodup
  /-- No class or class template shares a qualified name with a namespace. -/
  noClassNamespaceClash :
    let fp := flattenProgram p
    ∀ qn ∈ fp.clsFwds.map (·.qn) ++ fp.clsDefs.map (·.qn) ++ fp.tmplDefs.map (·.qn),
      qn ∉ fp.namespaces
  /-- No global namespace shares a name with a function. -/
  noNamespaceFnClash :
    let fp := flattenProgram p
    ∀ f ∈ fp.fns, ⟨[], f.name⟩ ∉ fp.namespaces
  /-- Every forward declared class has a definition. -/
  fwdClassesDefined :
    let fp := flattenProgram p
    ∀ fwd ∈ fp.clsFwds, ∃ d ∈ fp.clsDefs, d.qn = fwd.qn
  /-- Every forward declared function has a definition with matching signature
  and result type, and declarations of one signature agree on result type. -/
  fwdFnsConsistent :
    let fp := flattenProgram p
    (∀ f ∈ fp.fns, f.body.isNone →
      ∃ d ∈ fp.fns, d.body.isSome ∧ d.name = f.name ∧
        d.params.map (·.pty) = f.params.map (·.pty) ∧ d.ret = f.ret) ∧
    (∀ f₁ ∈ fp.fns, ∀ f₂ ∈ fp.fns,
      f₁.name = f₂.name → f₁.params.map (·.pty) = f₂.params.map (·.pty) →
      f₁.ret = f₂.ret)
  /-- No two function definitions share a signature $`f(\bar{\upsilon})`. -/
  uniqueFnDefs :
    let fp := flattenProgram p
    let defs := fp.fns.filter (·.body.isSome)
    (defs.map fun f => Sig.fn f.name (f.params.map (·.pty))).Nodup
  /-- $`\mathtt{main}()` has result $`\mathsf{int}` and {lit}`main` is not
  overloaded. -/
  mainWellFormed :
    let fp := flattenProgram p
    (∃ e, φ.lookup (.fn "main" []) = some e ∧ e.ret = ⟨.int, false⟩) ∧
    (∀ f ∈ fp.fns, f.name = "main" → f.params = [] ∧ f.ret = .int)
  /-- Valid parameter names, declared types and valid types on every function
  declaration or definition. -/
  fnsTypesValid :
    let fp := flattenProgram p
    ∀ f ∈ fp.fns,
      (f.params.map (·.name)).Nodup ∧
      validFnRet ct f.ret ∧
      isDeclaredAt fp f.pos f.ret = true ∧
      ∀ pr ∈ f.params, validParamTy ct pr.pty ∧ isDeclaredAt fp f.pos pr.pty.ty = true
  /-- Every raw class and class template has at most one ctor and one dtor with
  matching class name, distinct template parameters not equal to class name,
  and all mentioned types declared at or before its declaration position. -/
  rawClassesValid :
    let fp := flattenProgram p
    (∀ c ∈ fp.clsDefs,
      countCtors c.members ≤ 1 ∧ countDtors c.members ≤ 1 ∧
      ctorDtorNamesMatch c.qn.name c.members ∧
      ∀ τ ∈ c.types, isDeclaredAt fp c.pos τ = true) ∧
    (∀ t ∈ fp.tmplDefs,
      t.tparams.Nodup ∧ t.qn.name ∉ t.tparams ∧
      countCtors t.members ≤ 1 ∧ countDtors t.members ≤ 1 ∧
      ctorDtorNamesMatch t.qn.name t.members ∧
      ∀ τ ∈ t.types, isDeclaredAt fp t.pos τ = true)
  /-- Every class template has at least one specialization in $`\mathrm{Inst}(P)`. -/
  noUnusedTemplates :
    let fp := flattenProgram p
    ∀ t ∈ fp.tmplDefs, ∃ s ∈ insts, s.qn = t.qn
  /-- Every template argument in $`\mathrm{Inst}(P)` is a valid concrete type
  other than $`\mathsf{void}` and $`\mathsf{nullptr\_t}` in {lean}`ct`. -/
  instArgsNoVoid :
    ∀ s ∈ insts, ∀ τ ∈ s.targs, isValidTy ct τ = true
  /-- Class and specialization conditions in $`\mathcal{C}(P)`. -/
  classesValid :
    ∀ ci ∈ ct,
      -- Unique field names and no field/method name collision in one class
      (ci.fields.map (·.name)).Nodup ∧
      (∀ f ∈ ci.fields, ∀ m ∈ ci.methods, m.name ≠ .ident f.name) ∧
      -- No duplicate method signatures in one class
      (ci.methods.map fun m => (m.name, m.paramTys)).Nodup ∧
      -- Every field has a valid value type (non-void, non-class, declared)
      (∀ f ∈ ci.fields, isValidValueTy ct f.ty = true) ∧
      -- Every method has distinct parameter names, valid types, valid operator/override rules
      (∀ m ∈ ci.methods,
        (m.params.map (·.name)).Nodup ∧
        validMethodRet ct m.ret ∧
        (∀ pr ∈ m.params, validParamTy ct pr.pty) ∧
        (m.name ≠ .ident (match m.name with | .ident s => s | _ => "") →
          m.params.length = 1 ∧ m.isVirtual = false ∧ m.isOverride = false) ∧
        (m.isOverride = true →
          ∃ b ∈ ct.bases ci.key, ct.virt b m.name m.paramTys = true ∧
            ∃ bi, ct.lookup b = some bi ∧
              ∃ bm ∈ bi.methods, bm.name = m.name ∧ bm.paramTys = m.paramTys) ∧
        (∀ b ∈ ct.bases ci.key, ∀ bi, ct.lookup b = some bi →
          ∀ bm ∈ bi.methods, bm.name = m.name → bm.paramTys = m.paramTys →
            ct.virt b m.name m.paramTys = true → m.ret = bm.ret)) ∧
      -- Declared constructor has distinct parameter names and valid parameter types
      (∀ c, ci.ctor = some c →
        (c.params.map (·.name)).Nodup ∧ ∀ pr ∈ c.params, validParamTy ct pr.pty) ∧
      -- Acyclic chain, complete base with public 0-arg ctor and public dtor, no field shadowing
      ct.chainAcyclic ci.key = true ∧
      (∀ b, ci.base = some b →
        ct.complete b ci.pos none = true ∧
        (∃ bc, ct.effectiveCtor b = some bc ∧ bc.params = [] ∧ bc.vis = .pub) ∧
        (∃ bd, ct.effectiveDtor b = some bd ∧ bd.vis = .pub)) ∧
      (∀ f ∈ ci.fields, ∀ b ∈ ct.bases ci.key, ∀ bi, ct.lookup b = some bi →
        ∀ bf ∈ bi.fields, bf.name ≠ f.name)

/-! ## Program static judgment $`\vdash P \Rightarrow \Delta` -/

/-- Program static judgment $`\vdash P \Rightarrow \Delta`. -/
inductive ProgCheck : Program → Delta → Prop where
  /--
  $$`\dfrac{\begin{array}{c} \mathrm{Inst}(P) = I \qquad \mathcal{C} = \mathcal{C}(P, I) \qquad \Phi = \Phi(P, \mathcal{C}) \qquad \mathrm{wf}(P, I, \mathcal{C}, \Phi) \\ \forall F \in \Phi,\ \exists \Gamma',\ \Gamma_F \vdash_{\Delta, F} \mathrm{body}(F) \dashv^* \Gamma' \\ \mathrm{dom}(\Delta) = \mathrm{labels}(\Phi) \qquad \Phi(\mathtt{main}()) = F_m \qquad \mathrm{ret}(F_m) = \mathsf{int} \end{array}}{\vdash P \Rightarrow \Delta}\;\textsf{(Prog)}`
  -/
  | prog (p : Program) (Δ : Delta) (insts : List ClassKey) :
      computeInst p = some insts →
      WellFormed p insts (buildClassTable p insts) (buildFunTable p (buildClassTable p insts)) →
      (∀ entry ∈ buildFunTable p (buildClassTable p insts),
        ∃ Γ', CmdsCheck (flattenProgram p) (buildClassTable p insts) Δ entry
          (paramEnv entry.params) entry.body Γ') →
      (∀ F ι, (Δ (F, ι)).isSome ↔ (F, ι) ∈ labelsOf (buildFunTable p (buildClassTable p insts))) →
      (∃ e, (buildFunTable p (buildClassTable p insts)).lookup (.fn "main" []) = some e ∧
        e.ret = ⟨.int, false⟩) →
      ProgCheck p Δ

end CoreCpp.Bare.Static
