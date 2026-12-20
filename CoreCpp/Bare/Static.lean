import CoreCpp.Bare.Program

/-!
# Static semantics of Bare Core C++

The relational static semantics of Bare Core C++ (`B`), from
`.claude/bare-core-cpp.md`. One inductive proposition per judgment and one
constructor per rule, each documented in natural semantics notation.

With a program `P` fixed, `fp = flattenProgram(P)`, `𝒞 = 𝒞(P)` and `Φ = Φ(P)`
stay implicit in the expression and command judgments.

## Judgments

| Judgment | Relation | Meaning |
| --- | --- | --- |
| `pos, C? ⊢ τ₁ ↝ τ₂` | `Converts ct pos C? τ₁ τ₂` | `τ₁` converts implicitly to `τ₂` |
| `pos, C? ⊢ τ₁ ⊔ τ₂ = τ` | `CompositePtr ct pos C? τ₁ τ₂ τ` | `τ` is the composite pointer type of `τ₁` and `τ₂` |
| `pos, C? ⊢ (τ, k) ◁ υ` | `ArgAccepts ct pos C? υ τ k` | argument `(τ, k)` is accepted by parameter type `υ` |
| `pos, C? ⊢ (τ̄, k̄) ◁* ῡ` | `ArgsAccept ct pos C? ῡ (τ̄, k̄)` | argument list `(τ̄, k̄)` is accepted by parameter list `ῡ` |
| `Γ ⊢_{Δ,F} e : τ, k` | `HasType fp ct Δ F Γ e τ k` | expression `e` has type `τ` and value category `k` |
| `Γ ⊢_{Δ,F} ē :* (τ̄, k̄)` | `ExprsType fp ct Δ F Γ ē (τ̄, k̄)` | expression list `ē` has types and categories `(τ̄, k̄)` |
| `Γ ⊢_{Δ,F} c ⊣ Γ′` | `CmdCheck fp ct Δ F Γ c Γ′` | command `c` checks from `Γ` to `Γ′` |
| `Γ ⊢_{Δ,F} c̄ ⊣* Γ′` | `CmdsCheck fp ct Δ F Γ c̄ Γ′` | command list `c̄` checks from `Γ` to `Γ′` |
| `⊢ P ⇒ Δ` | `ProgCheck P Δ` | program `P` checks with resolution map `Δ` |

## Context Functions of `F ∈ Φ(P)`

An entry `F` of `Φ(P)` carries its signature `sig(F)`, declaration position
`pos(F)`, owning class option `owner(F)` (`some C` inside a member of `C`,
`none` in a global function), template substitution `θ(F)`, parameter list
`params(F)` with initial environment `Γ_F = paramEnv(params(F))`, result type
`ret(F)`, body `body(F)` and constructor/destructor flag `ctorOrDtor(F)`.
Inside `F`, `⊢_F` abbreviates `pos(F), owner(F) ⊢` and `Δ(F, ι)` abbreviates
`Δ(sig(F), ι)`.

## Auxiliary Predicates and Partial Functions

Partial functions written `f(x) = y` mean `f x = some y`.

* `Γ(x) = τ`, `Γ[x ↦ τ]` — `TyEnv.lookup Γ x = some τ` and `TyEnv.extend Γ x τ`
* `Inst(P) = I`, `𝒞(P, I)`, `Φ(P, 𝒞)` — `computeInst P = some I`, `buildClassTable P I` and `buildFunTable P 𝒞`
* `wf(P, I, 𝒞, Φ)`, `labels(Φ)`, `dom(Δ)` — `WellFormed P I 𝒞 Φ`, `labelsOf Φ` and `{ (F, ι) | (Δ (F, ι)).isSome }`
* `validTy(τ)`, `validValueTy(τ)` — `isValidTy ct τ = true` and `isValidValueTy ct τ = true`
* `declaredAt(τ, pos)` — `isDeclaredAt fp pos τ = true`
* `θ(F)(τ)` — `Ty.subst (θ(F)) τ`
* `initVal(τ) = v` — `Ty.initVal? τ = some v`
* `constEval(e) = v` — `constEval e = some v`
* `chain(D)` — `ct.chain D`
* `complete(κ, pos, C?)` — `ct.complete κ pos C? = true`
* `accessible(C?, S, a)` — `Accessible C? S a` (`a = public ∨ C? = some S`)
* `memberLookup(κ, g) = field(S, a, τ)` — `ct.memberLookup κ g = some (.field S ⟨a, τ, g⟩)`
* `memberLookup(κ, m) = methods(S, ms)` — `ct.memberLookup κ m = some (.methods S ms)`
* `opLookup(κ, m) = (S, ms)` — `ct.opLookup κ m = some (S, ms)`
* `effectiveCtor(κ) = (a, ῡ)` — `ct.effectiveCtor κ = some ctor` with `ctor.vis = a`, `ctor.paramTys = ῡ`
* `effectiveDtor(κ) = a` — `ct.effectiveDtor κ = some dtor` with `dtor.vis = a`
* `virt(S, m, ῡ)` — `ct.virt S m ῡ`
* `viableFn(F, f, (τ̄, k̄)) = (ῡ, τ)` — `UniqueViableFn fp ct (pos(F)) (owner(F)) f (τ̄, k̄) ῡ τ`
* `viableMethod(F, ms, (τ̄, k̄)) = (a, υ, ῡ)` — `UniqueViableMethod ct (pos(F)) (owner(F)) ms (τ̄, k̄) md` with `md.vis = a`, `md.ret = υ`, `md.paramTys = ῡ`
* `tyOf(υ)`, `valCat(υ)` — `υ.ty` and `ParamTy.valCat υ` (`lv` for `τ&`, `pr` for `τ`)
-/

namespace CoreCpp.Bare.Static

open CoreCpp.Bare

/-! ## Core constant expression evaluation -/

/-- Minimum 32 bit signed integer (`-2³¹`). -/
def int32Min : Int := -2147483648

/-- Maximum 32 bit signed integer (`2³¹ - 1`). -/
def int32Max : Int := 2147483647

/-- Constant values produced by `constEval`. -/
inductive ConstVal where
  | int (n : Int)
  | bool (b : Bool)
  | null
  deriving Repr, BEq, DecidableEq

/-- Range check for 32 bit signed two's complement arithmetic. -/
def checkInt32 (n : Int) : Option ConstVal :=
  if int32Min ≤ n && n ≤ int32Max then some (.int n) else none

/-- Partial evaluation of core constant expressions of `B`. Returns `none` on
any non-constant construct, signed overflow or division or remainder by zero. -/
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

/-- Type environment `Γ`, mapping variable names to non-`void`, non-`nullptr_t`
types (references `τ& x` map `x` to `τ`). -/
abbrev TyEnv := List (String × Ty)

def TyEnv.lookup (Γ : TyEnv) (x : String) : Option Ty :=
  (Γ.find? (·.1 == x)).map (·.2)

def TyEnv.extend (Γ : TyEnv) (x : String) (τ : Ty) : TyEnv :=
  (x, τ) :: Γ

/-- Initial environment `Γ_F` binding the parameters of `F`. -/
def paramEnv (ps : List Param) : TyEnv :=
  ps.map fun p => (p.name, p.pty.ty)

/-- Access control: a member, constructor or destructor of `owner` with
visibility `vis` is accessible in class context `curCls` when `public` or
when `curCls = some owner`. -/
def Accessible (curCls : Option ClassKey) (owner : ClassKey) (vis : Vis) : Prop :=
  vis = .pub ∨ curCls = some owner

/-- Whether an operator is arithmetic (`+`, `-`, `*`, `/`, `%`). -/
def BinOp.isArith : BinOp → Bool
  | .add | .sub | .mul | .div | .mod => true
  | _ => false

/-- Whether an operator is relational (`<`, `<=`, `>`, `>=`). -/
def BinOp.isRel : BinOp → Bool
  | .lt | .le | .gt | .ge => true
  | _ => false

/-- Whether an operator is equality (`==`, `!=`). -/
def BinOp.isEq : BinOp → Bool
  | .eq | .ne => true
  | _ => false

/-! ## Program-aware type validity and declaration-before-use -/

mutual
/-- Whether a concrete, non-`void` type `τ` mentions only defined classes and
valid template specializations present in `ct`. -/
def isValidTy (ct : ClassTable) : Ty → Bool
  | .int | .bool => true
  | .cls qn ts => (ct.lookup ⟨qn, ts⟩).isSome && isValidTyList ct ts
  | .ptr t => isValidTy ct t
  | .void | .tparam _ | .nullT => false

/-- Pointwise `isValidTy` over a list of template arguments. -/
def isValidTyList (ct : ClassTable) : List Ty → Bool
  | [] => true
  | t :: ts => isValidTy ct t && isValidTyList ct ts
end

/-- Whether `τ` is a valid value or array element type (`int`, `bool`, or
pointer to a valid type in `ct`). -/
def isValidValueTy (ct : ClassTable) : Ty → Bool
  | .int | .bool => true
  | .ptr t => isValidTy ct t
  | _ => false

mutual
/-- Whether every class and class template occurring in an unsubstituted type
`τ` is declared at or before `pos` in `fp`. -/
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

/-- Pointwise `isDeclaredAt` over a list of template arguments. -/
def isDeclaredAtList (fp : FlatProgram) (pos : DeclPos) : List Ty → Bool
  | [] => true
  | t :: ts => isDeclaredAt fp pos t && isDeclaredAtList fp pos ts
end

/-! ## Implicit conversions and composite pointer types -/

/-- Implicit value conversions `pos, C? ⊢ τ₁ ↝ τ₂`: identity on value types,
null pointer conversion from `nullptr_t` and derived-to-base pointer conversion
requiring completeness of `D`. -/
inductive Converts (ct : ClassTable) (pos : DeclPos) (curCls : Option ClassKey) :
    Ty → Ty → Prop where
  /--
  ```
  validValueTy(τ)
  ────────────────── (Conv-Refl)
  pos, C? ⊢ τ ↝ τ
  ```
  -/
  | refl (τ : Ty) :
      isValidValueTy ct τ = true →
      Converts ct pos curCls τ τ
  /--
  ```
  validTy(τ)
  ────────────────────────────── (Conv-Null)
  pos, C? ⊢ nullptr_t ↝ τ*
  ```
  -/
  | nullPtr (τ : Ty) :
      isValidTy ct τ = true →
      Converts ct pos curCls .nullT (.ptr τ)
  /--
  ```
  B ∈ chain(D)    complete(D, pos, C?)
  ─────────────────────────────────────── (Conv-Derived)
  pos, C? ⊢ D* ↝ B*
  ```
  -/
  | derivedToBase (D B : ClassKey) :
      B ∈ ct.chain D →
      ct.complete D pos curCls = true →
      Converts ct pos curCls (.ptr D.toTy) (.ptr B.toTy)

/-- Composite pointer type `pos, C? ⊢ τ₁ ⊔ τ₂ = τ` for two pointer or
`nullptr_t` operands. -/
inductive CompositePtr (ct : ClassTable) (pos : DeclPos) (curCls : Option ClassKey) :
    Ty → Ty → Ty → Prop where
  /--
  ```
  validTy(τ)
  ───────────────────────────── (Comp-Eq)
  pos, C? ⊢ τ* ⊔ τ* = τ*
  ```
  -/
  | eqPtr (τ : Ty) :
      isValidTy ct τ = true →
      CompositePtr ct pos curCls (.ptr τ) (.ptr τ) (.ptr τ)
  /--
  ```
  validTy(τ)
  ────────────────────────────────── (Comp-Null-L)
  pos, C? ⊢ nullptr_t ⊔ τ* = τ*
  ```
  -/
  | nullLeft (τ : Ty) :
      isValidTy ct τ = true →
      CompositePtr ct pos curCls .nullT (.ptr τ) (.ptr τ)
  /--
  ```
  validTy(τ)
  ────────────────────────────────── (Comp-Null-R)
  pos, C? ⊢ τ* ⊔ nullptr_t = τ*
  ```
  -/
  | nullRight (τ : Ty) :
      isValidTy ct τ = true →
      CompositePtr ct pos curCls (.ptr τ) .nullT (.ptr τ)
  /--
  ```
  B ∈ chain(D)    complete(D, pos, C?)
  ─────────────────────────────────────── (Comp-Derived-L)
  pos, C? ⊢ D* ⊔ B* = B*
  ```
  -/
  | derivedLeft (D B : ClassKey) :
      B ∈ ct.chain D →
      ct.complete D pos curCls = true →
      CompositePtr ct pos curCls (.ptr D.toTy) (.ptr B.toTy) (.ptr B.toTy)
  /--
  ```
  B ∈ chain(D)    complete(D, pos, C?)
  ─────────────────────────────────────── (Comp-Derived-R)
  pos, C? ⊢ B* ⊔ D* = B*
  ```
  -/
  | derivedRight (B D : ClassKey) :
      B ∈ ct.chain D →
      ct.complete D pos curCls = true →
      CompositePtr ct pos curCls (.ptr B.toTy) (.ptr D.toTy) (.ptr B.toTy)

/-- Parameter acceptance `pos, C? ⊢ (τ, k) ◁ υ` for one argument: by value
via `Converts`, or by reference requiring an lvalue of exact type `τ`. -/
inductive ArgAccepts (ct : ClassTable) (pos : DeclPos) (curCls : Option ClassKey) :
    ParamTy → Ty → ValCat → Prop where
  /--
  ```
  validValueTy(τ)    pos, C? ⊢ τ′ ↝ τ
  ─────────────────────────────────── (Arg-Val)
  pos, C? ⊢ (τ′, k) ◁ τ
  ```
  -/
  | byVal (τ τ' : Ty) (k : ValCat) :
      isValidValueTy ct τ = true →
      Converts ct pos curCls τ' τ →
      ArgAccepts ct pos curCls ⟨τ, false⟩ τ' k
  /--
  ```
  validTy(τ)
  ────────────────────────────── (Arg-Ref)
  pos, C? ⊢ (τ, lv) ◁ τ&
  ```
  -/
  | byRef (τ : Ty) :
      isValidTy ct τ = true →
      ArgAccepts ct pos curCls ⟨τ, true⟩ τ .lv

/-- Pointwise parameter acceptance `pos, C? ⊢ (τ̄, k̄) ◁* ῡ` over argument
lists. -/
inductive ArgsAccept (ct : ClassTable) (pos : DeclPos) (curCls : Option ClassKey) :
    List ParamTy → List (Ty × ValCat) → Prop where
  /--
  ```
  ─────────────────────── (Args-Nil)
  pos, C? ⊢ [] ◁* []
  ```
  -/
  | nil : ArgsAccept ct pos curCls [] []
  /--
  ```
  pos, C? ⊢ (τ, k) ◁ υ    pos, C? ⊢ (τ̄, k̄) ◁* ῡ
  ────────────────────────────────────────────────────── (Args-Cons)
  pos, C? ⊢ ((τ, k) :: (τ̄, k̄)) ◁* (υ :: ῡ)
  ```
  -/
  | cons (p : ParamTy) (ps : List ParamTy) (τ : Ty) (k : ValCat) (rest : List (Ty × ValCat)) :
      ArgAccepts ct pos curCls p τ k →
      ArgsAccept ct pos curCls ps rest →
      ArgsAccept ct pos curCls (p :: ps) ((τ, k) :: rest)

/-! ## Overload candidate and unique viability predicates -/

/-- A global function candidate visible at `pos` (declared at or before `pos`,
never `main`). -/
def FnCandidate (fp : FlatProgram) (pos : DeclPos) (f : String)
    (ps : List ParamTy) (ret : Ty) : Prop :=
  f ≠ "main" ∧
  ∃ d ∈ fp.fns, d.ns = [] ∧ d.name = f ∧ d.pos ≤ pos ∧
    ps = d.params.map (·.pty) ∧ ret = d.ret

/-- Unique viable global function overload `viableFn(F, f, (τ̄, k̄)) = (ῡ, τ)`
at `pos` in class context `curCls`. -/
def UniqueViableFn (fp : FlatProgram) (ct : ClassTable) (pos : DeclPos)
    (curCls : Option ClassKey) (f : String) (args : List (Ty × ValCat))
    (ps : List ParamTy) (ret : Ty) : Prop :=
  FnCandidate fp pos f ps ret ∧
  ArgsAccept ct pos curCls ps args ∧
  ∀ ps' ret', FnCandidate fp pos f ps' ret' →
    ArgsAccept ct pos curCls ps' args → ps' = ps

/-- Unique viable method overload `viableMethod(F, ms, (τ̄, k̄)) = (a, υ, ῡ)`
among `overloads` declared in one class. -/
def UniqueViableMethod (ct : ClassTable) (pos : DeclPos) (curCls : Option ClassKey)
    (overloads : List MethodInfo) (args : List (Ty × ValCat)) (md : MethodInfo) : Prop :=
  md ∈ overloads ∧
  ArgsAccept ct pos curCls md.paramTys args ∧
  ∀ md' ∈ overloads, ArgsAccept ct pos curCls md'.paramTys args →
    md'.paramTys = md.paramTys

/-- Result value category `valCat(υ)` for a method returning `υ`. -/
def ParamTy.valCat (u : ParamTy) : ValCat :=
  if u.byRef then .lv else .pr

/-! ## Expression typing `Γ ⊢_{Δ,F} e : τ, k` -/

mutual

/-- Expression typing judgment `Γ ⊢_{Δ,F} e : τ, k`. The entry `entry` fixes
`F`, giving `sig(F)`, `pos(F)`, `owner(F)` and `θ(F)`. -/
inductive HasType (fp : FlatProgram) (ct : ClassTable) (Δ : Delta) (entry : FunEntry) :
    TyEnv → Expr → Ty → ValCat → Prop where

  /--
  ```
  0 ≤ z ≤ 2³¹ - 1
  ────────────────────────── (T-Int)
  Γ ⊢_{Δ,F} z : int, pr
  ```
  -/
  | tIntLit (Γ : TyEnv) (z : Nat) :
      z ≤ 2147483647 →
      HasType fp ct Δ entry Γ (.intLit z) .int .pr

  /--
  ```
  ─────────────────────────── (T-Bool)
  Γ ⊢_{Δ,F} b : bool, pr
  ```
  -/
  | tBoolLit (Γ : TyEnv) (b : Bool) :
      HasType fp ct Δ entry Γ (.boolLit b) .bool .pr

  /--
  ```
  ───────────────────────────────────── (T-Null)
  Γ ⊢_{Δ,F} nullptr : nullptr_t, pr
  ```
  -/
  | tNullptr (Γ : TyEnv) :
      HasType fp ct Δ entry Γ .nullptr .nullT .pr

  /--
  ```
  Γ(x) = τ
  ─────────────────────── (T-Var)
  Γ ⊢_{Δ,F} x : τ, lv
  ```
  -/
  | tVar (Γ : TyEnv) (x : String) (τ : Ty) :
      Γ.lookup x = some τ →
      HasType fp ct Δ entry Γ (.var x) τ .lv

  /--
  ```
  owner(F) = some C
  ────────────────────────── (T-This)
  Γ ⊢_{Δ,F} this : C*, pr
  ```
  -/
  | tThis (Γ : TyEnv) (C : ClassKey) :
      entry.ownerCls = some C →
      HasType fp ct Δ entry Γ .this (.ptr C.toTy) .pr

  /--
  ```
  Γ ⊢_{Δ,F} e : int, k
  ─────────────────────────── (T-Neg)
  Γ ⊢_{Δ,F} -e : int, pr
  ```
  -/
  | tNeg (Γ : TyEnv) (e : Expr) (k : ValCat) :
      HasType fp ct Δ entry Γ e .int k →
      HasType fp ct Δ entry Γ (.unop .neg e) .int .pr

  /--
  ```
  Γ ⊢_{Δ,F} e : bool, k
  ──────────────────────────── (T-Not)
  Γ ⊢_{Δ,F} !e : bool, pr
  ```
  -/
  | tNot (Γ : TyEnv) (e : Expr) (k : ValCat) :
      HasType fp ct Δ entry Γ e .bool k →
      HasType fp ct Δ entry Γ (.unop .not e) .bool .pr

  /--
  ```
  Γ ⊢_{Δ,F} e : τ*, k    validTy(τ)
  ───────────────────────────────── (T-Deref)
  Γ ⊢_{Δ,F} *e : τ, lv
  ```
  -/
  | tDeref (Γ : TyEnv) (e : Expr) (τ : Ty) (k : ValCat) :
      HasType fp ct Δ entry Γ e (.ptr τ) k →
      isValidTy ct τ = true →
      HasType fp ct Δ entry Γ (.deref e) τ .lv

  /--
  ```
  Γ ⊢_{Δ,F} e : κ, k    complete(κ, pos(F), owner(F))
  memberLookup(κ, g) = field(S, a, τ)    accessible(owner(F), S, a)
  ────────────────────────────────────────────────────────────────── (T-Field)
  Γ ⊢_{Δ,F} e.g : τ, lv
  ```
  -/
  | tField (Γ : TyEnv) (e : Expr) (κ S : ClassKey) (k : ValCat) (g : String) (fi : FieldInfo) :
      HasType fp ct Δ entry Γ e κ.toTy k →
      ct.complete κ entry.pos entry.ownerCls = true →
      ct.memberLookup κ g = some (.field S fi) →
      Accessible entry.ownerCls S fi.vis →
      HasType fp ct Δ entry Γ (.field e g) fi.ty .lv

  /--
  ```
  ⊕ ∈ {+, -, *, /, %}    Γ ⊢_{Δ,F} e₁ : int, k₁    Γ ⊢_{Δ,F} e₂ : int, k₂    Δ(F, ι) = builtinOp(⊕)
  ─────────────────────────────────────────────────────────────────────────────────────────────────── (T-BinOp-Arith)
  Γ ⊢_{Δ,F} (e₁ ⊕ e₂)^ι : int, pr
  ```
  -/
  | tBinOpArith (Γ : TyEnv) (op : BinOp) (e₁ e₂ : Expr) (k₁ k₂ : ValCat) (ι : Label) :
      BinOp.isArith op = true →
      HasType fp ct Δ entry Γ e₁ .int k₁ →
      HasType fp ct Δ entry Γ e₂ .int k₂ →
      Δ (entry.sig, ι) = some (.builtinOp op) →
      HasType fp ct Δ entry Γ (.binop op e₁ e₂ ι) .int .pr

  /--
  ```
  ⊕ ∈ {<, <=, >, >=}    Γ ⊢_{Δ,F} e₁ : int, k₁    Γ ⊢_{Δ,F} e₂ : int, k₂    Δ(F, ι) = builtinOp(⊕)
  ─────────────────────────────────────────────────────────────────────────────────────────────────── (T-BinOp-Rel)
  Γ ⊢_{Δ,F} (e₁ ⊕ e₂)^ι : bool, pr
  ```
  -/
  | tBinOpRel (Γ : TyEnv) (op : BinOp) (e₁ e₂ : Expr) (k₁ k₂ : ValCat) (ι : Label) :
      BinOp.isRel op = true →
      HasType fp ct Δ entry Γ e₁ .int k₁ →
      HasType fp ct Δ entry Γ e₂ .int k₂ →
      Δ (entry.sig, ι) = some (.builtinOp op) →
      HasType fp ct Δ entry Γ (.binop op e₁ e₂ ι) .bool .pr

  /--
  ```
  ⊕ ∈ {==, !=}    Γ ⊢_{Δ,F} e₁ : τ, k₁    Γ ⊢_{Δ,F} e₂ : τ, k₂
  τ ∈ {int, bool, nullptr_t}    Δ(F, ι) = builtinOp(⊕)
  ──────────────────────────────────────────────────────────────── (T-BinOp-Eq-Basic)
  Γ ⊢_{Δ,F} (e₁ ⊕ e₂)^ι : bool, pr
  ```
  -/
  | tBinOpEqBasic (Γ : TyEnv) (op : BinOp) (e₁ e₂ : Expr) (τ : Ty) (k₁ k₂ : ValCat) (ι : Label) :
      BinOp.isEq op = true →
      (τ = .int ∨ τ = .bool ∨ τ = .nullT) →
      HasType fp ct Δ entry Γ e₁ τ k₁ →
      HasType fp ct Δ entry Γ e₂ τ k₂ →
      Δ (entry.sig, ι) = some (.builtinOp op) →
      HasType fp ct Δ entry Γ (.binop op e₁ e₂ ι) .bool .pr

  /--
  ```
  ⊕ ∈ {==, !=}    Γ ⊢_{Δ,F} e₁ : τ₁, k₁    Γ ⊢_{Δ,F} e₂ : τ₂, k₂
  ⊢_F τ₁ ⊔ τ₂ = τ    Δ(F, ι) = builtinOp(⊕)
  ──────────────────────────────────────────────────────────────── (T-BinOp-Eq-Ptr)
  Γ ⊢_{Δ,F} (e₁ ⊕ e₂)^ι : bool, pr
  ```
  -/
  | tBinOpEqPtr (Γ : TyEnv) (op : BinOp) (e₁ e₂ : Expr) (τ₁ τ₂ τc : Ty) (k₁ k₂ : ValCat) (ι : Label) :
      BinOp.isEq op = true →
      HasType fp ct Δ entry Γ e₁ τ₁ k₁ →
      HasType fp ct Δ entry Γ e₂ τ₂ k₂ →
      CompositePtr ct entry.pos entry.ownerCls τ₁ τ₂ τc →
      Δ (entry.sig, ι) = some (.builtinOp op) →
      HasType fp ct Δ entry Γ (.binop op e₁ e₂ ι) .bool .pr

  /--
  ```
  Γ ⊢_{Δ,F} e₁ : κ, k₁    complete(κ, pos(F), owner(F))    Γ ⊢_{Δ,F} e₂ : τ₂, k₂
  opLookup(κ, operator⊕) = (S, ms)    viableMethod(F, ms, [(τ₂, k₂)]) = (a, υ, ῡ)
  accessible(owner(F), S, a)    Δ(F, ι) = opMember(S::operator⊕(ῡ))
  ───────────────────────────────────────────────────────────────────────────────── (T-BinOp-Member)
  Γ ⊢_{Δ,F} (e₁ ⊕ e₂)^ι : tyOf(υ), valCat(υ)
  ```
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
  ```
  Γ ⊢_{Δ,F} e₁ : bool, k₁    Γ ⊢_{Δ,F} e₂ : bool, k₂
  ─────────────────────────────────────────────────── (T-And)
  Γ ⊢_{Δ,F} e₁ && e₂ : bool, pr
  ```
  -/
  | tAnd (Γ : TyEnv) (e₁ e₂ : Expr) (k₁ k₂ : ValCat) :
      HasType fp ct Δ entry Γ e₁ .bool k₁ →
      HasType fp ct Δ entry Γ e₂ .bool k₂ →
      HasType fp ct Δ entry Γ (.and e₁ e₂) .bool .pr

  /--
  ```
  Γ ⊢_{Δ,F} e₁ : bool, k₁    Γ ⊢_{Δ,F} e₂ : bool, k₂
  ─────────────────────────────────────────────────── (T-Or)
  Γ ⊢_{Δ,F} e₁ || e₂ : bool, pr
  ```
  -/
  | tOr (Γ : TyEnv) (e₁ e₂ : Expr) (k₁ k₂ : ValCat) :
      HasType fp ct Δ entry Γ e₁ .bool k₁ →
      HasType fp ct Δ entry Γ e₂ .bool k₂ →
      HasType fp ct Δ entry Γ (.or e₁ e₂) .bool .pr

  /--
  ```
  Γ ⊢_{Δ,F} e₁ : bool, k₁    Γ ⊢_{Δ,F} e₂ : void, k₂
  Γ ⊢_{Δ,F} e₃ : void, k₃    Δ(F, ι) = condCat(pr)
  ─────────────────────────────────────────────────── (T-Cond-Void)
  Γ ⊢_{Δ,F} (e₁ ? e₂ : e₃)^ι : void, pr
  ```
  -/
  | tCondVoid (Γ : TyEnv) (e₁ e₂ e₃ : Expr) (k₁ k₂ k₃ : ValCat) (ι : Label) :
      HasType fp ct Δ entry Γ e₁ .bool k₁ →
      HasType fp ct Δ entry Γ e₂ .void k₂ →
      HasType fp ct Δ entry Γ e₃ .void k₃ →
      Δ (entry.sig, ι) = some (.condCat .pr) →
      HasType fp ct Δ entry Γ (.cond e₁ e₂ e₃ ι) .void .pr

  /--
  ```
  Γ ⊢_{Δ,F} e₁ : bool, k₁    Γ ⊢_{Δ,F} e₂ : τ, lv    Γ ⊢_{Δ,F} e₃ : τ, lv
  τ ≠ void    Δ(F, ι) = condCat(lv)
  ──────────────────────────────────────────────────────────────────────── (T-Cond-Lval)
  Γ ⊢_{Δ,F} (e₁ ? e₂ : e₃)^ι : τ, lv
  ```
  -/
  | tCondLval (Γ : TyEnv) (e₁ e₂ e₃ : Expr) (τ : Ty) (k₁ : ValCat) (ι : Label) :
      HasType fp ct Δ entry Γ e₁ .bool k₁ →
      HasType fp ct Δ entry Γ e₂ τ .lv →
      HasType fp ct Δ entry Γ e₃ τ .lv →
      τ ≠ .void →
      Δ (entry.sig, ι) = some (.condCat .lv) →
      HasType fp ct Δ entry Γ (.cond e₁ e₂ e₃ ι) τ .lv

  /--
  ```
  Γ ⊢_{Δ,F} e₁ : bool, k₁    Γ ⊢_{Δ,F} e₂ : τ, k₂    Γ ⊢_{Δ,F} e₃ : τ, k₃
  τ ∈ {int, bool, nullptr_t}    ¬(k₂ = lv ∧ k₃ = lv)    Δ(F, ι) = condCat(pr)
  ──────────────────────────────────────────────────────────────────────────── (T-Cond-Pr-Basic)
  Γ ⊢_{Δ,F} (e₁ ? e₂ : e₃)^ι : τ, pr
  ```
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
  ```
  Γ ⊢_{Δ,F} e₁ : bool, k₁    Γ ⊢_{Δ,F} e₂ : τ₂, k₂    Γ ⊢_{Δ,F} e₃ : τ₃, k₃
  ⊢_F τ₂ ⊔ τ₃ = τ    ¬(τ₂ = τ₃ ∧ k₂ = lv ∧ k₃ = lv)    Δ(F, ι) = condCat(pr)
  ─────────────────────────────────────────────────────────────────────────── (T-Cond-Pr-Ptr)
  Γ ⊢_{Δ,F} (e₁ ? e₂ : e₃)^ι : τ, pr
  ```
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
  ```
  Γ ⊢_{Δ,F} ē :* (τ̄, k̄)    viableFn(F, f, (τ̄, k̄)) = (ῡ, τ)    Δ(F, ι) = fnCall(f(ῡ))
  ───────────────────────────────────────────────────────────────────────────────────── (T-Call)
  Γ ⊢_{Δ,F} f(ē)^ι : τ, pr
  ```
  -/
  | tCall (Γ : TyEnv) (f : String) (es : List Expr) (args : List (Ty × ValCat))
      (ps : List ParamTy) (ret : Ty) (ι : Label) :
      ExprsType fp ct Δ entry Γ es args →
      UniqueViableFn fp ct entry.pos entry.ownerCls f args ps ret →
      Δ (entry.sig, ι) = some (.fnCall (.fn f ps)) →
      HasType fp ct Δ entry Γ (.call f es ι) ret .pr

  /--
  ```
  Γ ⊢_{Δ,F} e : κ, k    complete(κ, pos(F), owner(F))    Γ ⊢_{Δ,F} ē :* (τ̄, k̄)
  memberLookup(κ, m) = methods(S, ms)    viableMethod(F, ms, (τ̄, k̄)) = (a, υ, ῡ)
  accessible(owner(F), S, a)
  Δ(F, ι) = if virt(S, m, ῡ) then methodVirtual(S::m(ῡ)) else methodStatic(S::m(ῡ))
  ─────────────────────────────────────────────────────────────────────────────────── (T-MethodCall)
  Γ ⊢_{Δ,F} e.m(ē)^ι : tyOf(υ), valCat(υ)
  ```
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
  ```
  Γ ⊢_{Δ,F} e₁ : τ*, k₁    validValueTy(τ)    Γ ⊢_{Δ,F} e₂ : int, k₂    Δ(F, ι) = builtinSub
  ────────────────────────────────────────────────────────────────────────────────────────── (T-Index-Builtin)
  Γ ⊢_{Δ,F} e₁[e₂]^ι : τ, lv
  ```
  -/
  | tIndexBuiltin (Γ : TyEnv) (e₁ e₂ : Expr) (τ : Ty) (k₁ k₂ : ValCat) (ι : Label) :
      HasType fp ct Δ entry Γ e₁ (.ptr τ) k₁ →
      isValidValueTy ct τ = true →
      HasType fp ct Δ entry Γ e₂ .int k₂ →
      Δ (entry.sig, ι) = some .builtinSub →
      HasType fp ct Δ entry Γ (.index e₁ e₂ ι) τ .lv

  /--
  ```
  Γ ⊢_{Δ,F} e₁ : κ, k₁    complete(κ, pos(F), owner(F))    Γ ⊢_{Δ,F} e₂ : τ₂, k₂
  opLookup(κ, operator[]) = (S, ms)    viableMethod(F, ms, [(τ₂, k₂)]) = (a, υ, ῡ)
  accessible(owner(F), S, a)    Δ(F, ι) = subMember(S::operator[](ῡ))
  ────────────────────────────────────────────────────────────────────────────────── (T-Index-Member)
  Γ ⊢_{Δ,F} e₁[e₂]^ι : tyOf(υ), valCat(υ)
  ```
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
  ```
  declaredAt(τ, pos(F))    θ(F)(τ) = κ    complete(κ, pos(F), owner(F))
  effectiveCtor(κ) = (a, ῡ)    accessible(owner(F), κ, a)
  Γ ⊢_{Δ,F} ē :* (τ̄, k̄)    ⊢_F (τ̄, k̄) ◁* ῡ    Δ(F, ι) = newObj(κ)
  ────────────────────────────────────────────────────────────────────────── (T-New-Obj)
  Γ ⊢_{Δ,F} (new τ(ē))^ι : κ*, pr
  ```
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
  ```
  declaredAt(τ, pos(F))    τ′ = θ(F)(τ)    validValueTy(τ′)    initVal(τ′) = v
  Γ ⊢_{Δ,F} e : int, k    (∀ n, constEval(e) = int n → 0 ≤ n)    Δ(F, ι) = newArr(v)
  ────────────────────────────────────────────────────────────────────────────────── (T-New-Arr)
  Γ ⊢_{Δ,F} (new τ[e]())^ι : τ′*, pr
  ```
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

/-- Pointwise expression typing `Γ ⊢_{Δ,F} ē :* (τ̄, k̄)` over argument lists. -/
inductive ExprsType (fp : FlatProgram) (ct : ClassTable) (Δ : Delta) (entry : FunEntry) :
    TyEnv → List Expr → List (Ty × ValCat) → Prop where
  /--
  ```
  ────────────────────────── (T-Exprs-Nil)
  Γ ⊢_{Δ,F} [] :* []
  ```
  -/
  | nil (Γ : TyEnv) : ExprsType fp ct Δ entry Γ [] []
  /--
  ```
  Γ ⊢_{Δ,F} e : τ, k    Γ ⊢_{Δ,F} ē :* (τ̄, k̄)
  ─────────────────────────────────────────────────── (T-Exprs-Cons)
  Γ ⊢_{Δ,F} (e :: ē) :* ((τ, k) :: (τ̄, k̄))
  ```
  -/
  | cons (Γ : TyEnv) (e : Expr) (es : List Expr) (τ : Ty) (k : ValCat) (rest : List (Ty × ValCat)) :
      HasType fp ct Δ entry Γ e τ k →
      ExprsType fp ct Δ entry Γ es rest →
      ExprsType fp ct Δ entry Γ (e :: es) ((τ, k) :: rest)

end

/-! ## Command typing `Γ ⊢_{Δ,F} c ⊣ Γ′` -/

mutual

/-- Command typing judgment `Γ ⊢_{Δ,F} c ⊣ Γ′`. -/
inductive CmdCheck (fp : FlatProgram) (ct : ClassTable) (Δ : Delta) (entry : FunEntry) :
    TyEnv → Cmd → TyEnv → Prop where

  /--
  ```
  Γ ⊢_{Δ,F} c̄ ⊣* Γ′
  ─────────────────────────── (T-Block)
  Γ ⊢_{Δ,F} { c̄ } ⊣ Γ
  ```
  -/
  | tBlock (Γ Γ' : TyEnv) (cs : List Cmd) :
      CmdsCheck fp ct Δ entry Γ cs Γ' →
      CmdCheck fp ct Δ entry Γ (.block cs) Γ

  /--
  ```
  Γ ⊢_{Δ,F} e : bool, k    Γ ⊢_{Δ,F} c̄₁ ⊣* Γ₁    Γ ⊢_{Δ,F} c̄₂ ⊣* Γ₂
  ──────────────────────────────────────────────────────────────────── (T-If)
  Γ ⊢_{Δ,F} if (e) { c̄₁ } else { c̄₂ } ⊣ Γ
  ```
  -/
  | tIte (Γ Γ₁ Γ₂ : TyEnv) (e : Expr) (k : ValCat) (t eBranch : List Cmd) :
      HasType fp ct Δ entry Γ e .bool k →
      CmdsCheck fp ct Δ entry Γ t Γ₁ →
      CmdsCheck fp ct Δ entry Γ eBranch Γ₂ →
      CmdCheck fp ct Δ entry Γ (.ite e t eBranch) Γ

  /--
  ```
  Γ ⊢_{Δ,F} e : bool, k    Γ ⊢_{Δ,F} c̄ ⊣* Γ′
  ──────────────────────────────────────────── (T-While)
  Γ ⊢_{Δ,F} while (e) { c̄ } ⊣ Γ
  ```
  -/
  | tWhile (Γ Γ' : TyEnv) (e : Expr) (k : ValCat) (body : List Cmd) :
      HasType fp ct Δ entry Γ e .bool k →
      CmdsCheck fp ct Δ entry Γ body Γ' →
      CmdCheck fp ct Δ entry Γ (.while e body) Γ

  /--
  ```
  ret(F) = void
  ────────────────────────── (T-Return-Void)
  Γ ⊢_{Δ,F} return ⊣ Γ
  ```
  -/
  | tRetVoid (Γ : TyEnv) :
      entry.ret = ⟨.void, false⟩ →
      CmdCheck fp ct Δ entry Γ .retVoid Γ

  /--
  ```
  ret(F) = τ    τ ≠ void    Γ ⊢_{Δ,F} e : τ′, k    ⊢_F τ′ ↝ τ
  ───────────────────────────────────────────────────────────── (T-Return-Val)
  Γ ⊢_{Δ,F} return e ⊣ Γ
  ```
  -/
  | tRetVal (Γ : TyEnv) (e : Expr) (τ τ' : Ty) (k : ValCat) :
      entry.ret = ⟨τ, false⟩ →
      τ ≠ .void →
      HasType fp ct Δ entry Γ e τ' k →
      Converts ct entry.pos entry.ownerCls τ' τ →
      CmdCheck fp ct Δ entry Γ (.ret e) Γ

  /--
  ```
  ret(F) = τ&    Γ ⊢_{Δ,F} e : τ, lv
  ─────────────────────────────────── (T-Return-Ref)
  Γ ⊢_{Δ,F} return e ⊣ Γ
  ```
  -/
  | tRetRef (Γ : TyEnv) (e : Expr) (τ : Ty) :
      entry.ret = ⟨τ, true⟩ →
      HasType fp ct Δ entry Γ e τ .lv →
      CmdCheck fp ct Δ entry Γ (.ret e) Γ

  /--
  ```
  ret(F) = void    ¬ctorOrDtor(F)    Γ ⊢_{Δ,F} e : void, k
  ────────────────────────────────────────────────────────── (T-Return-VoidExpr)
  Γ ⊢_{Δ,F} return e ⊣ Γ
  ```
  -/
  | tRetVoidExpr (Γ : TyEnv) (e : Expr) (k : ValCat) :
      entry.ret = ⟨.void, false⟩ →
      entry.isCtorOrDtor = false →
      HasType fp ct Δ entry Γ e .void k →
      CmdCheck fp ct Δ entry Γ (.ret e) Γ

  /--
  ```
  declaredAt(τ, pos(F))    τ′ = θ(F)(τ)    validValueTy(τ′)    Γ ⊢_{Δ,F} e : τ₀, k    ⊢_F τ₀ ↝ τ′
  ─────────────────────────────────────────────────────────────────────────────────────────────── (T-Decl)
  Γ ⊢_{Δ,F} τ x = e ⊣ Γ[x ↦ τ′]
  ```
  -/
  | tDecl (Γ : TyEnv) (τ τ' τₑ : Ty) (x : String) (e : Expr) (k : ValCat) :
      isDeclaredAt fp entry.pos τ = true →
      τ' = τ.subst entry.tSubst →
      isValidValueTy ct τ' = true →
      HasType fp ct Δ entry Γ e τₑ k →
      Converts ct entry.pos entry.ownerCls τₑ τ' →
      CmdCheck fp ct Δ entry Γ (.decl τ x e) (Γ.extend x τ')

  /--
  ```
  declaredAt(τ, pos(F))    τ′ = θ(F)(τ)    validTy(τ′)    Γ ⊢_{Δ,F} e : τ′, lv
  ──────────────────────────────────────────────────────────────────────────── (T-Decl-Ref)
  Γ ⊢_{Δ,F} τ& x = e ⊣ Γ[x ↦ τ′]
  ```
  -/
  | tDeclRef (Γ : TyEnv) (τ τ' : Ty) (x : String) (e : Expr) :
      isDeclaredAt fp entry.pos τ = true →
      τ' = τ.subst entry.tSubst →
      isValidTy ct τ' = true →
      HasType fp ct Δ entry Γ e τ' .lv →
      CmdCheck fp ct Δ entry Γ (.declRef τ x e) (Γ.extend x τ')

  /--
  ```
  Γ ⊢_{Δ,F} e : τ, k    validValueTy(τ)
  ───────────────────────────────────── (T-Decl-Auto)
  Γ ⊢_{Δ,F} auto x = e ⊣ Γ[x ↦ τ]
  ```
  -/
  | tDeclAuto (Γ : TyEnv) (x : String) (e : Expr) (τ : Ty) (k : ValCat) :
      HasType fp ct Δ entry Γ e τ k →
      isValidValueTy ct τ = true →
      CmdCheck fp ct Δ entry Γ (.declAuto x e) (Γ.extend x τ)

  /--
  ```
  Γ ⊢_{Δ,F} e₁ : τ, lv    validValueTy(τ)    Γ ⊢_{Δ,F} e₂ : τ₂, k    ⊢_F τ₂ ↝ τ
  ────────────────────────────────────────────────────────────────────────────── (T-Assign)
  Γ ⊢_{Δ,F} e₁ = e₂ ⊣ Γ
  ```
  -/
  | tAssign (Γ : TyEnv) (e₁ e₂ : Expr) (τ τ₂ : Ty) (k : ValCat) :
      HasType fp ct Δ entry Γ e₁ τ .lv →
      isValidValueTy ct τ = true →
      HasType fp ct Δ entry Γ e₂ τ₂ k →
      Converts ct entry.pos entry.ownerCls τ₂ τ →
      CmdCheck fp ct Δ entry Γ (.assign e₁ e₂) Γ

  /--
  ```
  Γ ⊢_{Δ,F} e : τ, k
  ─────────────────────── (T-ExprStmt)
  Γ ⊢_{Δ,F} e; ⊣ Γ
  ```
  -/
  | tExprStmt (Γ : TyEnv) (e : Expr) (τ : Ty) (k : ValCat) :
      HasType fp ct Δ entry Γ e τ k →
      CmdCheck fp ct Δ entry Γ (.exprStmt e) Γ

  /--
  ```
  Γ ⊢_{Δ,F} e : κ*, k    complete(κ, pos(F), owner(F))
  effectiveDtor(κ) = a    accessible(owner(F), κ, a)    Δ(F, ι) = deleteCls(κ)
  ───────────────────────────────────────────────────────────────────────────── (T-Delete)
  Γ ⊢_{Δ,F} (delete e)^ι ⊣ Γ
  ```
  -/
  | tDelete (Γ : TyEnv) (e : Expr) (κ : ClassKey) (k : ValCat) (dtor : DtorInfo) (ι : Label) :
      HasType fp ct Δ entry Γ e (.ptr κ.toTy) k →
      ct.complete κ entry.pos entry.ownerCls = true →
      ct.effectiveDtor κ = some dtor →
      Accessible entry.ownerCls κ dtor.vis →
      Δ (entry.sig, ι) = some (.deleteCls κ) →
      CmdCheck fp ct Δ entry Γ (.delete e ι) Γ

  /--
  ```
  Γ ⊢_{Δ,F} e : τ*, k    validValueTy(τ)
  ────────────────────────────────────── (T-Delete-Arr)
  Γ ⊢_{Δ,F} delete[] e ⊣ Γ
  ```
  -/
  | tDeleteArr (Γ : TyEnv) (e : Expr) (τ : Ty) (k : ValCat) :
      HasType fp ct Δ entry Γ e (.ptr τ) k →
      isValidValueTy ct τ = true →
      CmdCheck fp ct Δ entry Γ (.deleteArr e) Γ

/-- Sequential command list typing `Γ ⊢_{Δ,F} c̄ ⊣* Γ′`. -/
inductive CmdsCheck (fp : FlatProgram) (ct : ClassTable) (Δ : Delta) (entry : FunEntry) :
    TyEnv → List Cmd → TyEnv → Prop where
  /--
  ```
  ─────────────────────── (T-Cmds-Nil)
  Γ ⊢_{Δ,F} [] ⊣* Γ
  ```
  -/
  | nil (Γ : TyEnv) : CmdsCheck fp ct Δ entry Γ [] Γ
  /--
  ```
  Γ ⊢_{Δ,F} c ⊣ Γ₁    Γ₁ ⊢_{Δ,F} c̄ ⊣* Γ₂
  ────────────────────────────────────────── (T-Cmds-Cons)
  Γ ⊢_{Δ,F} (c :: c̄) ⊣* Γ₂
  ```
  -/
  | cons (Γ Γ₁ Γ₂ : TyEnv) (c : Cmd) (cs : List Cmd) :
      CmdCheck fp ct Δ entry Γ c Γ₁ →
      CmdsCheck fp ct Δ entry Γ₁ cs Γ₂ →
      CmdsCheck fp ct Δ entry Γ (c :: cs) Γ₂

end

/-! ## Declaration well-formedness `wf(P)` -/

/-- Valid parameter type (`τ` valid value type, or `τ&` valid non-`void` concrete type). -/
def validParamTy (ct : ClassTable) (p : ParamTy) : Prop :=
  if p.byRef then isValidTy ct p.ty = true
  else isValidValueTy ct p.ty = true

/-- Valid method return type (`void`, valid value type, or valid `τ&`). -/
def validMethodRet (ct : ClassTable) (u : ParamTy) : Prop :=
  if u.byRef then isValidTy ct u.ty = true
  else u.ty = .void ∨ isValidValueTy ct u.ty = true

/-- Valid function return type (`void` or valid value type). -/
def validFnRet (ct : ClassTable) (τ : Ty) : Prop :=
  τ = .void ∨ isValidValueTy ct τ = true

private def countCtors (ms : List Member) : Nat :=
  ms.foldl (fun n m => match m with | .ctor .. => n + 1 | _ => n) 0

private def countDtors (ms : List Member) : Nat :=
  ms.foldl (fun n m => match m with | .dtor .. => n + 1 | _ => n) 0

private def ctorDtorNamesMatch (clsName : String) (ms : List Member) : Prop :=
  ∀ m ∈ ms,
    (∀ vis n ps b, m = .ctor vis n ps b → n = clsName) ∧
    (∀ vis isV n b, m = .dtor vis isV n b → n = clsName)

/-- Declaration well-formedness `wf(P)` from `.claude/bare-core-cpp.md`. -/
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
  /-- Every forward-declared class has a definition. -/
  fwdClassesDefined :
    let fp := flattenProgram p
    ∀ fwd ∈ fp.clsFwds, ∃ d ∈ fp.clsDefs, d.qn = fwd.qn
  /-- Every forward-declared function has a definition with matching signature
  and result type, and declarations of one signature agree on result type. -/
  fwdFnsConsistent :
    let fp := flattenProgram p
    (∀ f ∈ fp.fns, f.body.isNone →
      ∃ d ∈ fp.fns, d.body.isSome ∧ d.name = f.name ∧
        d.params.map (·.pty) = f.params.map (·.pty) ∧ d.ret = f.ret) ∧
    (∀ f₁ ∈ fp.fns, ∀ f₂ ∈ fp.fns,
      f₁.name = f₂.name → f₁.params.map (·.pty) = f₂.params.map (·.pty) →
      f₁.ret = f₂.ret)
  /-- No two function definitions share a signature `f(ῡ)`. -/
  uniqueFnDefs :
    let fp := flattenProgram p
    let defs := fp.fns.filter (·.body.isSome)
    (defs.map fun f => Sig.fn f.name (f.params.map (·.pty))).Nodup
  /-- `main()` has result `int` and `main` is not overloaded. -/
  mainWellFormed :
    let fp := flattenProgram p
    (∃ e, φ.lookup (.fn "main" []) = some e ∧ e.ret = ⟨.int, false⟩) ∧
    (∀ f ∈ fp.fns, f.name = "main" → f.params = [] ∧ f.ret = .int)
  /-- Valid parameter names, declared types and valid types on every function declaration/definition. -/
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
  /-- Every class template has at least one specialization in `Inst(P)`. -/
  noUnusedTemplates :
    let fp := flattenProgram p
    ∀ t ∈ fp.tmplDefs, ∃ s ∈ insts, s.qn = t.qn
  /-- Every template argument in `Inst(P)` is a valid non-`void`, concrete type in `ct`. -/
  instArgsNoVoid :
    ∀ s ∈ insts, ∀ τ ∈ s.targs, isValidTy ct τ = true
  /-- Per-class and per-specialization conditions in `𝒞(P)`. -/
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

/-! ## Top-level static judgment `⊢ P ⇒ Δ` -/

/-- Top-level static judgment `⊢ P ⇒ Δ`. -/
inductive ProgCheck : Program → Delta → Prop where
  /--
  ```
  Inst(P) = I    𝒞 = 𝒞(P, I)    Φ = Φ(P, 𝒞)    wf(P, I, 𝒞, Φ)
  ∀ F ∈ Φ, ∃ Γ′, Γ_F ⊢_{Δ,F} body(F) ⊣* Γ′
  dom(Δ) = labels(Φ)    Φ(main()) = Fₘ    ret(Fₘ) = int
  ────────────────────────────────────────────────────────────── (Prog)
  ⊢ P ⇒ Δ
  ```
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
