import CoreCpp.Bare.Static

set_option doc.verso true

/-!
# Determinism of Bare Core C++ static semantics

Proves that the relational static semantics of Bare Core C++
({name}`CoreCpp.Bare.Static.ProgCheck`) uniquely determines the static
resolution map $`\Delta` up to pointwise equality.

## Properties

* Inheritance chain antisymmetry ({lit}`chain_antisymm`).
* Composite pointer type determinism ({lit}`compositePtr_det`).
* Expression and expression list typing determinism ({lit}`hasType_det`, {lit}`exprsType_det`).
* Command and command list typing determinism ({lit}`cmdCheck_det`, {lit}`cmdsCheck_det`).
* Program static semantics determinism ({lit}`progCheck_det`).
-/

namespace CoreCpp.Bare.StaticDeterminism

open CoreCpp.Bare
open CoreCpp.Bare.Static

/-! ## Helper lemmas -/

private theorem ClassKey.toTy_inj {c₁ c₂ : ClassKey} (h : c₁.toTy = c₂.toTy) : c₁ = c₂ := by
  cases c₁
  cases c₂
  simp only [ClassKey.toTy, Ty.cls.injEq] at h
  rw [h.1, h.2]

private theorem eq_of_nodup_map {α β : Type} {f : α → β} {xs : List α}
    (hnd : (xs.map f).Nodup) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (hfab : f a = f b) :
    a = b := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (hfab ▸ List.mem_map_of_mem hb') hnd.1
    · exact absurd (hfab.symm ▸ List.mem_map_of_mem ha') hnd.1
    · exact ih hnd.2 ha' hb'

private theorem lookup_eq_some {ct : ClassTable} {c : ClassKey} {ci : ClassInfo}
    (h : ct.lookup c = some ci) : ci ∈ ct ∧ ci.key = c := by
  unfold ClassTable.lookup at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

private theorem mem_chainAux_lookup {ct : ClassTable} {n : Nat} {c x : ClassKey}
    (h : x ∈ chainAux ct n c) : ∃ ci, ct.lookup c = some ci := by
  cases n with
  | zero => simp [chainAux] at h
  | succ n =>
    simp only [chainAux] at h
    cases hl : ct.lookup c with
    | none => simp [hl] at h
    | some ci => exact ⟨ci, rfl⟩

/-! ## Inheritance chain antisymmetry -/

private theorem chainAcyclic_go_not_mem {ct : ClassTable} :
    ∀ (fuel : Nat) (seen : List ClassKey) (c : ClassKey),
      ClassTable.chainAcyclic.go ct fuel seen c = true →
      ∀ (k : Nat) (x : ClassKey), x ∈ chainAux ct k c → x ∉ seen
  | 0, _, _, h, _, _, _ => by simp [ClassTable.chainAcyclic.go] at h
  | fuel + 1, seen, c, h, k, x, hx => by
    unfold ClassTable.chainAcyclic.go at h
    split at h
    · contradiction
    · rename_i hnc
      have hc : c ∉ seen := by simpa using hnc
      cases hl : ct.lookup c with
      | none => simp [hl] at h
      | some ci =>
        simp only [hl] at h
        cases k with
        | zero => simp [chainAux] at hx
        | succ k' =>
          simp only [chainAux, hl] at hx
          cases hb : ci.base with
          | none =>
            simp only [hb, List.mem_singleton] at hx
            subst hx
            exact hc
          | some b =>
            simp only [hb] at h hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hc
            · have hnot := chainAcyclic_go_not_mem fuel (c :: seen) b h k' x hx'
              intro hmem
              exact hnot (List.mem_cons_of_mem c hmem)

private theorem chainAcyclic_go_mem_suffix {ct : ClassTable} :
    ∀ (fuel : Nat) (seen : List ClassKey) (c : ClassKey),
      ClassTable.chainAcyclic.go ct fuel seen c = true →
      ∀ (k : Nat) (x : ClassKey), x ∈ chainAux ct k c →
        ∃ fuel' seen', (∀ y ∈ seen, y ∈ seen') ∧ (x ≠ c → c ∈ seen') ∧
          ClassTable.chainAcyclic.go ct fuel' seen' x = true
  | 0, _, _, h, _, _, _ => by simp [ClassTable.chainAcyclic.go] at h
  | fuel + 1, seen, c, h, k, x, hx => by
    have h' := h
    unfold ClassTable.chainAcyclic.go at h
    split at h
    · contradiction
    · cases hl : ct.lookup c with
      | none => simp [hl] at h
      | some ci =>
        simp only [hl] at h
        cases k with
        | zero => simp [chainAux] at hx
        | succ k' =>
          simp only [chainAux, hl] at hx
          cases hb : ci.base with
          | none =>
            simp only [hb, List.mem_singleton] at hx
            subst hx
            exact ⟨fuel + 1, seen, fun _ hy => hy, fun hne => absurd rfl hne, h'⟩
          | some b =>
            simp only [hb] at h hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ⟨fuel + 1, seen, fun _ hy => hy, fun hne => absurd rfl hne, h'⟩
            · obtain ⟨fuel', seen', hsub, _, hgo'⟩ :=
                chainAcyclic_go_mem_suffix fuel (c :: seen) b h k' x hx'
              exact ⟨fuel', seen',
                fun y hy => hsub y (List.mem_cons_of_mem c hy),
                fun _ => hsub c (List.mem_cons_self ..),
                hgo'⟩

/--
Antisymmetry of inheritance chains in an acyclic class table.

$$`\dfrac{\forall C \in \mathcal{C},\ \mathrm{chainAcyclic}(C) \qquad B \in \mathrm{chain}(D) \qquad D \in \mathrm{chain}(B)}{B = D}\;\textsf{(Chain-Antisymm)}`

Proof. Suppose toward a contradiction that $`B \neq D`. Since $`B \in \mathrm{chain}(D)`,
class $`D` belongs to $`\mathcal{C}`, so $`\mathrm{chainAcyclic}(D)` holds.
Traversing the acyclicity walk from $`D` with empty visited set until reaching
$`B` yields a remaining fuel and visited set $`S'` containing $`D` from which
the walk at $`B` succeeds. Every element of $`\mathrm{chain}(B)` must then lie
outside $`S'`, contradicting $`D \in \mathrm{chain}(B)` and $`D \in S'`.
-/
theorem chain_antisymm {ct : ClassTable}
    (hacyc : ∀ ci ∈ ct, ct.chainAcyclic ci.key = true)
    {B D : ClassKey} (hBD : B ∈ ct.chain D) (hDB : D ∈ ct.chain B) : B = D := by
  by_cases heq : B = D
  · exact heq
  · exfalso
    obtain ⟨ci, hl⟩ := mem_chainAux_lookup hBD
    obtain ⟨hci, hkey⟩ := lookup_eq_some hl
    have hgoD : ClassTable.chainAcyclic.go ct ct.length [] D = true := by
      rw [← hkey]
      exact hacyc ci hci
    obtain ⟨fuel', seen', _, hDmem, hgoB⟩ :=
      chainAcyclic_go_mem_suffix ct.length [] D hgoD ct.length B hBD
    exact chainAcyclic_go_not_mem fuel' seen' B hgoB ct.length D hDB (hDmem heq)

/-! ## Composite pointer type determinism -/

/--
Determinism of the composite pointer type relation.

$$`\dfrac{\forall C \in \mathcal{C},\ \mathrm{chainAcyclic}(C) \qquad \mathrm{pos}, C? \vdash \tau_1 \sqcup \tau_2 = \tau_{c1} \qquad \mathrm{pos}, C? \vdash \tau_1 \sqcup \tau_2 = \tau_{c2}}{\tau_{c1} = \tau_{c2}}\;\textsf{(CompositePtr-Det)}`

Proof. By case analysis on both derivations of
$`\mathrm{pos}, C? \vdash \tau_1 \sqcup \tau_2 = \tau_c`. Pairs of rules with
incompatible operand shapes (such as $`\mathsf{nullptr\_t}` against a pointer
type) are impossible. When one derivation uses {lit}`Comp-Eq`, {lit}`Comp-Null-L`
or {lit}`Comp-Null-R`, or both use the same derived rule, the result equals one
of the operand types immediately. When one derivation uses {lit}`Comp-Derived-L`
with $`B \in \mathrm{chain}(D)` and the other uses {lit}`Comp-Derived-R` with
$`D \in \mathrm{chain}(B)`, {name}`chain_antisymm` forces $`B = D`, so
$`B* = D*`.
-/
theorem compositePtr_det {ct : ClassTable} {pos : DeclPos} {curCls : Option ClassKey}
    (hacyc : ∀ ci ∈ ct, ct.chainAcyclic ci.key = true)
    {τ₁ τ₂ τc₁ τc₂ : Ty}
    (h₁ : CompositePtr ct pos curCls τ₁ τ₂ τc₁)
    (h₂ : CompositePtr ct pos curCls τ₁ τ₂ τc₂) : τc₁ = τc₂ := by
  generalize hτ₁ : τ₁ = t₁ at h₂
  generalize hτ₂ : τ₂ = t₂ at h₂
  cases h₁ with
  | eqPtr τ _ =>
    cases h₂ with
    | eqPtr _ _ => exact hτ₁
    | nullLeft _ _ => cases hτ₁
    | nullRight _ _ => cases hτ₂
    | derivedLeft _ _ _ _ => exact hτ₂
    | derivedRight _ _ _ _ => exact hτ₁
  | nullLeft τ _ =>
    cases h₂ with
    | eqPtr _ _ => cases hτ₁
    | nullLeft _ _ => exact hτ₂
    | nullRight _ _ => cases hτ₁
    | derivedLeft _ _ _ _ => cases hτ₁
    | derivedRight _ _ _ _ => cases hτ₁
  | nullRight τ _ =>
    cases h₂ with
    | eqPtr _ _ => cases hτ₂
    | nullLeft _ _ => cases hτ₂
    | nullRight _ _ => exact hτ₁
    | derivedLeft _ _ _ _ => cases hτ₂
    | derivedRight _ _ _ _ => cases hτ₂
  | derivedLeft D₁ B₁ hBD₁ _ =>
    cases h₂ with
    | eqPtr _ _ => exact hτ₂
    | nullLeft _ _ => cases hτ₁
    | nullRight _ _ => cases hτ₂
    | derivedLeft _ _ _ _ => exact hτ₂
    | derivedRight B₂ D₂ hBD₂ _ =>
      injection hτ₁ with h1
      injection hτ₂ with h2
      have hDB : D₁ = B₂ := ClassKey.toTy_inj h1
      have hBD : B₁ = D₂ := ClassKey.toTy_inj h2
      subst hDB
      subst hBD
      have heq : B₁ = D₁ := chain_antisymm hacyc hBD₁ hBD₂
      rw [heq]
  | derivedRight B₁ D₁ hBD₁ _ =>
    cases h₂ with
    | eqPtr _ _ => exact hτ₁
    | nullLeft _ _ => cases hτ₁
    | nullRight _ _ => cases hτ₂
    | derivedLeft D₂ B₂ hBD₂ _ =>
      injection hτ₁ with h1
      injection hτ₂ with h2
      have hBD : B₁ = D₂ := ClassKey.toTy_inj h1
      have hDB : D₁ = B₂ := ClassKey.toTy_inj h2
      subst hBD
      subst hDB
      have heq : B₁ = D₁ := chain_antisymm hacyc hBD₁ hBD₂
      rw [heq]
    | derivedRight _ _ _ _ => exact hτ₁

private theorem compositePtr_arg_shapes {ct : ClassTable} {pos : DeclPos}
    {curCls : Option ClassKey} {τ₁ τ₂ τc : Ty}
    (h : CompositePtr ct pos curCls τ₁ τ₂ τc) :
    ((∃ t, τ₁ = .ptr t) ∨ τ₁ = .nullT) ∧ ((∃ t, τ₁ = .ptr t) ∨ (∃ t, τ₂ = .ptr t)) := by
  cases h with
  | eqPtr τ _ => exact ⟨Or.inl ⟨τ, rfl⟩, Or.inl ⟨τ, rfl⟩⟩
  | nullLeft τ _ => exact ⟨Or.inr rfl, Or.inr ⟨τ, rfl⟩⟩
  | nullRight τ _ => exact ⟨Or.inl ⟨τ, rfl⟩, Or.inl ⟨τ, rfl⟩⟩
  | derivedLeft D _ _ _ => exact ⟨Or.inl ⟨D.toTy, rfl⟩, Or.inl ⟨D.toTy, rfl⟩⟩
  | derivedRight B _ _ _ => exact ⟨Or.inl ⟨B.toTy, rfl⟩, Or.inl ⟨B.toTy, rfl⟩⟩

/-! ## Lookup and overload resolution uniqueness -/

private theorem opLookup_methods {ct : ClassTable} {κ S : ClassKey} {m : MethodName}
    {ms : List MethodInfo} (h : ct.opLookup κ m = some (S, ms)) :
    ∃ ci ∈ ct, ms = ci.methods.filter (·.name == m) := by
  unfold ClassTable.opLookup at h
  obtain ⟨_, k, _, _, hk, _⟩ := List.findSome?_eq_some_iff.mp h
  cases hl : ct.lookup k with
  | none => simp [hl] at hk
  | some ci =>
    simp only [hl] at hk
    split at hk
    · contradiction
    · injection hk with hpair
      injection hpair with _ hms
      exact ⟨ci, (lookup_eq_some hl).1, hms.symm⟩

private theorem memberLookup_methods {ct : ClassTable} {κ S : ClassKey} {m : String}
    {ms : List MethodInfo} (h : ct.memberLookup κ m = some (.methods S ms)) :
    ∃ ci ∈ ct, ms = ci.methods.filter (·.name == .ident m) := by
  unfold ClassTable.memberLookup at h
  obtain ⟨_, k, _, _, hk, _⟩ := List.findSome?_eq_some_iff.mp h
  cases hl : ct.lookup k with
  | none => simp [hl] at hk
  | some ci =>
    simp only [hl] at hk
    cases hf : ci.fields.find? (·.name == m) with
    | some f => simp [hf] at hk
    | none =>
      simp only [hf] at hk
      split at hk
      · contradiction
      · injection hk with hmem
        injection hmem with _ hms
        exact ⟨ci, (lookup_eq_some hl).1, hms.symm⟩

private theorem uniqueViableMethod_eq {ct : ClassTable} {pos : DeclPos}
    {curCls : Option ClassKey} {ci : ClassInfo} {m : MethodName} {ms : List MethodInfo}
    {args : List (Ty × ValCat)} {md₁ md₂ : MethodInfo}
    (hnd : (ci.methods.map fun md => (md.name, md.paramTys)).Nodup)
    (hms : ms = ci.methods.filter (·.name == m))
    (hu₁ : UniqueViableMethod ct pos curCls ms args md₁)
    (hu₂ : UniqueViableMethod ct pos curCls ms args md₂) :
    md₁ = md₂ := by
  have hpt : md₂.paramTys = md₁.paramTys := hu₁.2.2 md₂ hu₂.1 hu₂.2.1
  have hmem₁ : md₁ ∈ ci.methods ∧ md₁.name = m := by
    have := hu₁.1
    rw [hms, List.mem_filter] at this
    exact ⟨this.1, by simpa using this.2⟩
  have hmem₂ : md₂ ∈ ci.methods ∧ md₂.name = m := by
    have := hu₂.1
    rw [hms, List.mem_filter] at this
    exact ⟨this.1, by simpa using this.2⟩
  apply eq_of_nodup_map hnd hmem₁.1 hmem₂.1
  rw [hmem₁.2, hmem₂.2, hpt]

private theorem uniqueViableFn_eq {fp : FlatProgram} {ct : ClassTable} {pos : DeclPos}
    {curCls : Option ClassKey} {f : String} {args : List (Ty × ValCat)}
    {ps₁ ps₂ : List ParamTy} {ret₁ ret₂ : Ty}
    (hfnRet : ∀ f₁ ∈ fp.fns, ∀ f₂ ∈ fp.fns,
      f₁.name = f₂.name → f₁.params.map (·.pty) = f₂.params.map (·.pty) →
      f₁.ret = f₂.ret)
    (hu₁ : UniqueViableFn fp ct pos curCls f args ps₁ ret₁)
    (hu₂ : UniqueViableFn fp ct pos curCls f args ps₂ ret₂) :
    ps₁ = ps₂ ∧ ret₁ = ret₂ := by
  have hps : ps₂ = ps₁ := hu₁.2.2 ps₂ ret₂ hu₂.1 hu₂.2.1
  obtain ⟨_, d₁, hd₁, _, hname₁, _, hps₁, hret₁⟩ := hu₁.1
  obtain ⟨_, d₂, hd₂, _, hname₂, _, hps₂, hret₂⟩ := hu₂.1
  have hret : d₁.ret = d₂.ret :=
    hfnRet d₁ hd₁ d₂ hd₂ (by rw [hname₁, hname₂]) (by rw [← hps₁, ← hps₂, hps])
  exact ⟨hps.symm, by rw [hret₁, hret₂, hret]⟩

/-! ## Expression and expression-list typing determinism -/

mutual

/--
Determinism of expression typing and label resolutions under well formedness.

$$`\dfrac{\mathrm{wf}(P, I, \mathcal{C}, \Phi) \qquad \Gamma \vdash_{\Delta_1, F} e : \tau_1, k_1 \qquad \Gamma \vdash_{\Delta_2, F} e : \tau_2, k_2}{\tau_1 = \tau_2 \land k_1 = k_2 \land \forall \iota \in \mathrm{labels}(e),\ \Delta_1(F, \iota) = \Delta_2(F, \iota)}\;\textsf{(HasType-Det)}`

Proof. By mutual structural induction on the derivation of
$`\Gamma \vdash_{\Delta_1, F} e : \tau_1, k_1` together with {lit}`exprsType_det`,
inverting the second derivation at each syntax form.

* Literals, variables, {lit}`this`, unary operators, dereference and field access
  have unique syntax directed rules and deterministic lookups in $`\Gamma`,
  $`\mathrm{owner}(F)` and $`\mathrm{memberLookup}`.
* Binary operators and subscript partition cleanly by operand type (class types
  trigger {lit}`T-BinOp-Member` or {lit}`T-Index-Member` while non class types
  trigger the mutually disjoint built in arithmetic, relational, equality and
  array rules). Operator and method overload selection is unique by
  {lit}`UniqueViableMethod` together with distinct method signatures per class
  from $`\mathrm{wf}`.
* Conditionals partition cleanly into {lit}`T-Cond-Void`, {lit}`T-Cond-Lval`,
  {lit}`T-Cond-Pr-Basic` and {lit}`T-Cond-Pr-Ptr` by the branch types and value
  categories, with {name}`compositePtr_det` ensuring unique pointer results.
* Global calls use {lit}`UniqueViableFn` together with forward declaration
  return type agreement from $`\mathrm{wf}`. Object and array {lit}`new`
  expressions determine their class or initial value uniquely from
  $`\theta(F)(\tau)`.
* In every labelled rule, the unique resolution forces
  $`\Delta_1(F, \iota) = \Delta_2(F, \iota)` at the root label, and the
  induction hypotheses cover all subterm labels.
-/
theorem hasType_det {p : Program} {insts : List ClassKey} {ct : ClassTable} {φ : FunTable}
    (hwf : WellFormed p insts ct φ)
    {Δ₁ Δ₂ : Delta} {entry : FunEntry} {Γ : TyEnv} {e : Expr} {τ₁ τ₂ : Ty} {k₁ k₂ : ValCat}
    (h₁ : HasType (flattenProgram p) ct Δ₁ entry Γ e τ₁ k₁)
    (h₂ : HasType (flattenProgram p) ct Δ₂ entry Γ e τ₂ k₂) :
    τ₁ = τ₂ ∧ k₁ = k₂ ∧ ∀ ι ∈ e.labels, Δ₁ (entry.sig, ι) = Δ₂ (entry.sig, ι) := by
  match h₁ with
  | .tIntLit _ z _ =>
    match h₂ with
    | .tIntLit _ _ _ => exact ⟨rfl, rfl, fun _ h => by simp [Expr.labels] at h⟩
  | .tBoolLit _ b =>
    match h₂ with
    | .tBoolLit _ _ => exact ⟨rfl, rfl, fun _ h => by simp [Expr.labels] at h⟩
  | .tNullptr _ =>
    match h₂ with
    | .tNullptr _ => exact ⟨rfl, rfl, fun _ h => by simp [Expr.labels] at h⟩
  | .tVar _ x τ hl₁ =>
    match h₂ with
    | .tVar _ _ _ hl₂ =>
      rw [hl₁] at hl₂
      injection hl₂ with hτ
      exact ⟨hτ, rfl, fun _ h => by simp [Expr.labels] at h⟩
  | .tThis _ C ho₁ =>
    match h₂ with
    | .tThis _ _ ho₂ =>
      rw [ho₁] at ho₂
      injection ho₂ with hC
      rw [hC]
      exact ⟨rfl, rfl, fun _ h => by simp [Expr.labels] at h⟩
  | .tNeg _ e₁ _ he₁ =>
    match h₂ with
    | .tNeg _ _ _ he₂ =>
      obtain ⟨_, _, hΔ⟩ := hasType_det hwf he₁ he₂
      exact ⟨rfl, rfl, fun ι hι => hΔ ι (by simpa [Expr.labels] using hι)⟩
  | .tNot _ e₁ _ he₁ =>
    match h₂ with
    | .tNot _ _ _ he₂ =>
      obtain ⟨_, _, hΔ⟩ := hasType_det hwf he₁ he₂
      exact ⟨rfl, rfl, fun ι hι => hΔ ι (by simpa [Expr.labels] using hι)⟩
  | .tDeref _ e₁ _ _ he₁ _ =>
    match h₂ with
    | .tDeref _ _ _ _ he₂ _ =>
      obtain ⟨hτ, _, hΔ⟩ := hasType_det hwf he₁ he₂
      injection hτ with hτ'
      exact ⟨hτ', rfl, fun ι hι => hΔ ι (by simpa [Expr.labels] using hι)⟩
  | .tField _ e₁ κ₁ S₁ _ g fi₁ he₁ _ hml₁ _ =>
    match h₂ with
    | .tField _ _ κ₂ S₂ _ _ fi₂ he₂ _ hml₂ _ =>
      obtain ⟨hκTy, _, hΔ⟩ := hasType_det hwf he₁ he₂
      have hκ : κ₁ = κ₂ := ClassKey.toTy_inj hκTy
      subst hκ
      rw [hml₁] at hml₂
      injection hml₂ with hhit
      injection hhit with _ hfi
      exact ⟨congrArg FieldInfo.ty hfi, rfl, fun ι hι => hΔ ι (by simpa [Expr.labels] using hι)⟩
  | .tBinOpArith _ op l r _ _ ι hop₁ hl₁ hr₁ hΔ₁ =>
    match h₂ with
    | .tBinOpArith _ _ _ _ _ _ _ _ hl₂ hr₂ hΔ₂ =>
      obtain ⟨_, _, hΔl⟩ := hasType_det hwf hl₁ hl₂
      obtain ⟨_, _, hΔr⟩ := hasType_det hwf hr₁ hr₂
      refine ⟨rfl, rfl, fun ι' hι' => ?_⟩
      simp only [Expr.labels, List.mem_cons, List.mem_append] at hι'
      rcases hι' with (rfl | hmem) | hmem
      · rw [hΔ₁, hΔ₂]
      · exact hΔl ι' hmem
      · exact hΔr ι' hmem
    | .tBinOpRel _ _ _ _ _ _ _ hop₂ _ _ _ =>
      cases op <;> simp [BinOp.isArith, BinOp.isRel] at hop₁ hop₂
    | .tBinOpEqBasic _ _ _ _ _ _ _ _ hop₂ _ _ _ _ =>
      cases op <;> simp [BinOp.isArith, BinOp.isEq] at hop₁ hop₂
    | .tBinOpEqPtr _ _ _ _ _ _ _ _ _ _ hop₂ _ _ _ _ =>
      cases op <;> simp [BinOp.isArith, BinOp.isEq] at hop₁ hop₂
    | .tBinOpMember _ _ _ _ κ₂ _ _ _ _ _ _ _ hl₂ _ _ _ _ _ _ =>
      obtain ⟨hτ, _, _⟩ := hasType_det hwf hl₁ hl₂
      simp [ClassKey.toTy] at hτ
  | .tBinOpRel _ op l r _ _ ι hop₁ hl₁ hr₁ hΔ₁ =>
    match h₂ with
    | .tBinOpArith _ _ _ _ _ _ _ hop₂ _ _ _ =>
      cases op <;> simp [BinOp.isRel, BinOp.isArith] at hop₁ hop₂
    | .tBinOpRel _ _ _ _ _ _ _ _ hl₂ hr₂ hΔ₂ =>
      obtain ⟨_, _, hΔl⟩ := hasType_det hwf hl₁ hl₂
      obtain ⟨_, _, hΔr⟩ := hasType_det hwf hr₁ hr₂
      refine ⟨rfl, rfl, fun ι' hι' => ?_⟩
      simp only [Expr.labels, List.mem_cons, List.mem_append] at hι'
      rcases hι' with (rfl | hmem) | hmem
      · rw [hΔ₁, hΔ₂]
      · exact hΔl ι' hmem
      · exact hΔr ι' hmem
    | .tBinOpEqBasic _ _ _ _ _ _ _ _ hop₂ _ _ _ _ =>
      cases op <;> simp [BinOp.isRel, BinOp.isEq] at hop₁ hop₂
    | .tBinOpEqPtr _ _ _ _ _ _ _ _ _ _ hop₂ _ _ _ _ =>
      cases op <;> simp [BinOp.isRel, BinOp.isEq] at hop₁ hop₂
    | .tBinOpMember _ _ _ _ κ₂ _ _ _ _ _ _ _ hl₂ _ _ _ _ _ _ =>
      obtain ⟨hτ, _, _⟩ := hasType_det hwf hl₁ hl₂
      simp [ClassKey.toTy] at hτ
  | .tBinOpEqBasic _ op l r τb _ _ ι hop₁ hbasic₁ hl₁ hr₁ hΔ₁ =>
    match h₂ with
    | .tBinOpArith _ _ _ _ _ _ _ hop₂ _ _ _ =>
      cases op <;> simp [BinOp.isEq, BinOp.isArith] at hop₁ hop₂
    | .tBinOpRel _ _ _ _ _ _ _ hop₂ _ _ _ =>
      cases op <;> simp [BinOp.isEq, BinOp.isRel] at hop₁ hop₂
    | .tBinOpEqBasic _ _ _ _ _ _ _ _ _ _ hl₂ hr₂ hΔ₂ =>
      obtain ⟨_, _, hΔl⟩ := hasType_det hwf hl₁ hl₂
      obtain ⟨_, _, hΔr⟩ := hasType_det hwf hr₁ hr₂
      refine ⟨rfl, rfl, fun ι' hι' => ?_⟩
      simp only [Expr.labels, List.mem_cons, List.mem_append] at hι'
      rcases hι' with (rfl | hmem) | hmem
      · rw [hΔ₁, hΔ₂]
      · exact hΔl ι' hmem
      · exact hΔr ι' hmem
    | .tBinOpEqPtr _ _ _ _ _ _ _ _ _ _ _ hl₂ hr₂ _ hΔ₂ =>
      obtain ⟨_, _, hΔl⟩ := hasType_det hwf hl₁ hl₂
      obtain ⟨_, _, hΔr⟩ := hasType_det hwf hr₁ hr₂
      refine ⟨rfl, rfl, fun ι' hι' => ?_⟩
      simp only [Expr.labels, List.mem_cons, List.mem_append] at hι'
      rcases hι' with (rfl | hmem) | hmem
      · rw [hΔ₁, hΔ₂]
      · exact hΔl ι' hmem
      · exact hΔr ι' hmem
    | .tBinOpMember _ _ _ _ κ₂ _ _ _ _ _ _ _ hl₂ _ _ _ _ _ _ =>
      obtain ⟨hτ, _, _⟩ := hasType_det hwf hl₁ hl₂
      rcases hbasic₁ with rfl | rfl | rfl <;> simp [ClassKey.toTy] at hτ
  | .tBinOpEqPtr _ op l r τl₁ τr₁ _ _ _ ι hop₁ hl₁ hr₁ hcp₁ hΔ₁ =>
    match h₂ with
    | .tBinOpArith _ _ _ _ _ _ _ hop₂ _ _ _ =>
      cases op <;> simp [BinOp.isEq, BinOp.isArith] at hop₁ hop₂
    | .tBinOpRel _ _ _ _ _ _ _ hop₂ _ _ _ =>
      cases op <;> simp [BinOp.isEq, BinOp.isRel] at hop₁ hop₂
    | .tBinOpEqBasic _ _ _ _ _ _ _ _ _ _ hl₂ hr₂ hΔ₂ =>
      obtain ⟨_, _, hΔl⟩ := hasType_det hwf hl₁ hl₂
      obtain ⟨_, _, hΔr⟩ := hasType_det hwf hr₁ hr₂
      refine ⟨rfl, rfl, fun ι' hι' => ?_⟩
      simp only [Expr.labels, List.mem_cons, List.mem_append] at hι'
      rcases hι' with (rfl | hmem) | hmem
      · rw [hΔ₁, hΔ₂]
      · exact hΔl ι' hmem
      · exact hΔr ι' hmem
    | .tBinOpEqPtr _ _ _ _ _ _ _ _ _ _ _ hl₂ hr₂ _ hΔ₂ =>
      obtain ⟨_, _, hΔl⟩ := hasType_det hwf hl₁ hl₂
      obtain ⟨_, _, hΔr⟩ := hasType_det hwf hr₁ hr₂
      refine ⟨rfl, rfl, fun ι' hι' => ?_⟩
      simp only [Expr.labels, List.mem_cons, List.mem_append] at hι'
      rcases hι' with (rfl | hmem) | hmem
      · rw [hΔ₁, hΔ₂]
      · exact hΔl ι' hmem
      · exact hΔr ι' hmem
    | .tBinOpMember _ _ _ _ κ₂ _ _ _ _ _ _ _ hl₂ _ _ _ _ _ _ =>
      obtain ⟨hτ, _, _⟩ := hasType_det hwf hl₁ hl₂
      rcases (compositePtr_arg_shapes hcp₁).1 with ⟨t, ht⟩ | ht
      · rw [ht] at hτ; simp [ClassKey.toTy] at hτ
      · rw [ht] at hτ; simp [ClassKey.toTy] at hτ
  | .tBinOpMember _ op l r κ₁ S₁ _ _ _ ms₁ md₁ ι hl₁ _ hr₁ hopl₁ hu₁ _ hΔ₁ =>
    match h₂ with
    | .tBinOpArith _ _ _ _ _ _ _ _ hl₂ _ _ =>
      obtain ⟨hτ, _, _⟩ := hasType_det hwf hl₁ hl₂
      simp [ClassKey.toTy] at hτ
    | .tBinOpRel _ _ _ _ _ _ _ _ hl₂ _ _ =>
      obtain ⟨hτ, _, _⟩ := hasType_det hwf hl₁ hl₂
      simp [ClassKey.toTy] at hτ
    | .tBinOpEqBasic _ _ _ _ _ _ _ _ _ hbasic₂ hl₂ _ _ =>
      obtain ⟨hτ, _, _⟩ := hasType_det hwf hl₁ hl₂
      rcases hbasic₂ with rfl | rfl | rfl <;> simp [ClassKey.toTy] at hτ
    | .tBinOpEqPtr _ _ _ _ _ _ _ _ _ _ _ hl₂ _ hcp₂ _ =>
      obtain ⟨hτ, _, _⟩ := hasType_det hwf hl₁ hl₂
      rcases (compositePtr_arg_shapes hcp₂).1 with ⟨t, ht⟩ | ht
      · rw [ht] at hτ; simp [ClassKey.toTy] at hτ
      · rw [ht] at hτ; simp [ClassKey.toTy] at hτ
    | .tBinOpMember _ _ _ _ κ₂ S₂ _ _ _ ms₂ md₂ _ hl₂ _ hr₂ hopl₂ hu₂ _ hΔ₂ =>
      obtain ⟨hκTy, _, hΔl⟩ := hasType_det hwf hl₁ hl₂
      obtain ⟨hτr, hkr, hΔr⟩ := hasType_det hwf hr₁ hr₂
      have hκ : κ₁ = κ₂ := ClassKey.toTy_inj hκTy
      subst hκ
      subst hτr
      subst hkr
      rw [hopl₁] at hopl₂
      injection hopl₂ with hpair
      injection hpair with hS hms
      subst hS
      subst hms
      obtain ⟨ci, hci, hfilt⟩ := opLookup_methods hopl₁
      have hnd := (hwf.classesValid ci hci).2.2.1
      have hmd : md₁ = md₂ := uniqueViableMethod_eq hnd hfilt hu₁ hu₂
      subst hmd
      refine ⟨rfl, rfl, fun ι' hι' => ?_⟩
      simp only [Expr.labels, List.mem_cons, List.mem_append] at hι'
      rcases hι' with (rfl | hmem) | hmem
      · rw [hΔ₁, hΔ₂]
      · exact hΔl ι' hmem
      · exact hΔr ι' hmem
  | .tAnd _ l r _ _ hl₁ hr₁ =>
    match h₂ with
    | .tAnd _ _ _ _ _ hl₂ hr₂ =>
      obtain ⟨_, _, hΔl⟩ := hasType_det hwf hl₁ hl₂
      obtain ⟨_, _, hΔr⟩ := hasType_det hwf hr₁ hr₂
      refine ⟨rfl, rfl, fun ι' hι' => ?_⟩
      simp only [Expr.labels, List.mem_append] at hι'
      rcases hι' with hmem | hmem
      · exact hΔl ι' hmem
      · exact hΔr ι' hmem
  | .tOr _ l r _ _ hl₁ hr₁ =>
    match h₂ with
    | .tOr _ _ _ _ _ hl₂ hr₂ =>
      obtain ⟨_, _, hΔl⟩ := hasType_det hwf hl₁ hl₂
      obtain ⟨_, _, hΔr⟩ := hasType_det hwf hr₁ hr₂
      refine ⟨rfl, rfl, fun ι' hι' => ?_⟩
      simp only [Expr.labels, List.mem_append] at hι'
      rcases hι' with hmem | hmem
      · exact hΔl ι' hmem
      · exact hΔr ι' hmem
  | .tCondVoid _ c t e₃ _ _ _ ι hc₁ ht₁ he₁ hΔ₁ =>
    match h₂ with
    | .tCondVoid _ _ _ _ _ _ _ _ hc₂ ht₂ he₂ hΔ₂ =>
      obtain ⟨_, _, hΔc⟩ := hasType_det hwf hc₁ hc₂
      obtain ⟨_, _, hΔt⟩ := hasType_det hwf ht₁ ht₂
      obtain ⟨_, _, hΔe⟩ := hasType_det hwf he₁ he₂
      refine ⟨rfl, rfl, fun ι' hι' => ?_⟩
      simp only [Expr.labels, List.mem_cons, List.mem_append] at hι'
      rcases hι' with ((rfl | hmem) | hmem) | hmem
      · rw [hΔ₁, hΔ₂]
      · exact hΔc ι' hmem
      · exact hΔt ι' hmem
      · exact hΔe ι' hmem
    | .tCondLval _ _ _ _ τ _ _ _ ht₂ _ hnv _ =>
      obtain ⟨hτ, _, _⟩ := hasType_det hwf ht₁ ht₂
      exact absurd hτ.symm hnv
    | .tCondPrBasic _ _ _ _ τ _ _ _ _ _ ht₂ _ hbasic _ _ =>
      obtain ⟨hτ, _, _⟩ := hasType_det hwf ht₁ ht₂
      rcases hbasic with rfl | rfl | rfl <;> cases hτ
    | .tCondPrPtr _ _ _ _ _ _ _ _ _ _ _ _ ht₂ _ hcp _ _ =>
      obtain ⟨hτ, _, _⟩ := hasType_det hwf ht₁ ht₂
      rcases (compositePtr_arg_shapes hcp).1 with ⟨_, h⟩ | h <;> rw [h] at hτ <;> cases hτ
  | .tCondLval _ c t e₃ τ₁ _ ι hc₁ ht₁ he₁ hnv₁ hΔ₁ =>
    match h₂ with
    | .tCondVoid _ _ _ _ _ _ _ _ _ ht₂ _ _ =>
      obtain ⟨hτ, _, _⟩ := hasType_det hwf ht₁ ht₂
      exact absurd hτ hnv₁
    | .tCondLval _ _ _ _ τ₂ _ _ hc₂ ht₂ he₂ _ hΔ₂ =>
      obtain ⟨_, _, hΔc⟩ := hasType_det hwf hc₁ hc₂
      obtain ⟨hτ, _, hΔt⟩ := hasType_det hwf ht₁ ht₂
      obtain ⟨_, _, hΔe⟩ := hasType_det hwf he₁ he₂
      refine ⟨hτ, rfl, fun ι' hι' => ?_⟩
      simp only [Expr.labels, List.mem_cons, List.mem_append] at hι'
      rcases hι' with ((rfl | hmem) | hmem) | hmem
      · rw [hΔ₁, hΔ₂]
      · exact hΔc ι' hmem
      · exact hΔt ι' hmem
      · exact hΔe ι' hmem
    | .tCondPrBasic _ _ _ _ _ _ _ _ _ _ ht₂ he₂ _ hnotlv _ =>
      obtain ⟨_, hkt, _⟩ := hasType_det hwf ht₁ ht₂
      obtain ⟨_, hke, _⟩ := hasType_det hwf he₁ he₂
      exact absurd ⟨hkt.symm, hke.symm⟩ hnotlv
    | .tCondPrPtr _ _ _ _ _ _ _ _ _ _ _ _ ht₂ he₂ _ hnotlv _ =>
      obtain ⟨hτt, hkt, _⟩ := hasType_det hwf ht₁ ht₂
      obtain ⟨hτe, hke, _⟩ := hasType_det hwf he₁ he₂
      exact absurd ⟨hτt.symm.trans hτe, hkt.symm, hke.symm⟩ hnotlv
  | .tCondPrBasic _ c t e₃ τ₁ _ _ _ ι hc₁ ht₁ he₁ hbasic₁ hnotlv₁ hΔ₁ =>
    match h₂ with
    | .tCondVoid _ _ _ _ _ _ _ _ _ ht₂ _ _ =>
      obtain ⟨hτ, _, _⟩ := hasType_det hwf ht₁ ht₂
      rcases hbasic₁ with rfl | rfl | rfl <;> cases hτ
    | .tCondLval _ _ _ _ _ _ _ _ ht₂ he₂ _ _ =>
      obtain ⟨_, hkt, _⟩ := hasType_det hwf ht₁ ht₂
      obtain ⟨_, hke, _⟩ := hasType_det hwf he₁ he₂
      exact absurd ⟨hkt, hke⟩ hnotlv₁
    | .tCondPrBasic _ _ _ _ τ₂ _ _ _ _ hc₂ ht₂ he₂ _ _ hΔ₂ =>
      obtain ⟨_, _, hΔc⟩ := hasType_det hwf hc₁ hc₂
      obtain ⟨hτ, _, hΔt⟩ := hasType_det hwf ht₁ ht₂
      obtain ⟨_, _, hΔe⟩ := hasType_det hwf he₁ he₂
      refine ⟨hτ, rfl, fun ι' hι' => ?_⟩
      simp only [Expr.labels, List.mem_cons, List.mem_append] at hι'
      rcases hι' with ((rfl | hmem) | hmem) | hmem
      · rw [hΔ₁, hΔ₂]
      · exact hΔc ι' hmem
      · exact hΔt ι' hmem
      · exact hΔe ι' hmem
    | .tCondPrPtr _ _ _ _ _ _ _ _ _ _ _ _ ht₂ he₂ hcp₂ _ _ =>
      obtain ⟨hτt, _, _⟩ := hasType_det hwf ht₁ ht₂
      obtain ⟨hτe, _, _⟩ := hasType_det hwf he₁ he₂
      rcases (compositePtr_arg_shapes hcp₂).2 with ⟨_, h⟩ | ⟨_, h⟩
      · rw [h] at hτt; rcases hbasic₁ with rfl | rfl | rfl <;> cases hτt
      · rw [h] at hτe; rcases hbasic₁ with rfl | rfl | rfl <;> cases hτe
  | .tCondPrPtr _ c t e₃ τt₁ τe₁ τc₁ _ _ _ ι hc₁ ht₁ he₁ hcp₁ hnotlv₁ hΔ₁ =>
    match h₂ with
    | .tCondVoid _ _ _ _ _ _ _ _ _ ht₂ _ _ =>
      obtain ⟨hτ, _, _⟩ := hasType_det hwf ht₁ ht₂
      rcases (compositePtr_arg_shapes hcp₁).1 with ⟨_, h⟩ | h <;> rw [h] at hτ <;> cases hτ
    | .tCondLval _ _ _ _ _ _ _ _ ht₂ he₂ _ _ =>
      obtain ⟨hτt, hkt, _⟩ := hasType_det hwf ht₁ ht₂
      obtain ⟨hτe, hke, _⟩ := hasType_det hwf he₁ he₂
      exact absurd ⟨hτt.trans hτe.symm, hkt, hke⟩ hnotlv₁
    | .tCondPrBasic _ _ _ _ _ _ _ _ _ _ ht₂ he₂ hbasic₂ _ _ =>
      obtain ⟨hτt, _, _⟩ := hasType_det hwf ht₁ ht₂
      obtain ⟨hτe, _, _⟩ := hasType_det hwf he₁ he₂
      rcases (compositePtr_arg_shapes hcp₁).2 with ⟨_, h⟩ | ⟨_, h⟩
      · rw [h] at hτt; rcases hbasic₂ with rfl | rfl | rfl <;> cases hτt
      · rw [h] at hτe; rcases hbasic₂ with rfl | rfl | rfl <;> cases hτe
    | .tCondPrPtr _ _ _ _ τt₂ τe₂ τc₂ _ _ _ _ hc₂ ht₂ he₂ hcp₂ _ hΔ₂ =>
      obtain ⟨_, _, hΔc⟩ := hasType_det hwf hc₁ hc₂
      obtain ⟨hτt, _, hΔt⟩ := hasType_det hwf ht₁ ht₂
      obtain ⟨hτe, _, hΔe⟩ := hasType_det hwf he₁ he₂
      subst hτt
      subst hτe
      have hacyc : ∀ ci ∈ ct, ct.chainAcyclic ci.key = true :=
        fun ci hci => (hwf.classesValid ci hci).2.2.2.2.2.2.1
      have hτc : τc₁ = τc₂ := compositePtr_det hacyc hcp₁ hcp₂
      refine ⟨hτc, rfl, fun ι' hι' => ?_⟩
      simp only [Expr.labels, List.mem_cons, List.mem_append] at hι'
      rcases hι' with ((rfl | hmem) | hmem) | hmem
      · rw [hΔ₁, hΔ₂]
      · exact hΔc ι' hmem
      · exact hΔt ι' hmem
      · exact hΔe ι' hmem
  | .tCall _ f es args₁ ps₁ ret₁ ι hes₁ hu₁ hΔ₁ =>
    match h₂ with
    | .tCall _ _ _ args₂ ps₂ ret₂ _ hes₂ hu₂ hΔ₂ =>
      obtain ⟨hargs, hΔes⟩ := exprsType_det hwf hes₁ hes₂
      subst hargs
      obtain ⟨hps, hret⟩ := uniqueViableFn_eq hwf.fwdFnsConsistent.2 hu₁ hu₂
      subst hps
      refine ⟨hret, rfl, fun ι' hι' => ?_⟩
      simp only [Expr.labels, List.mem_cons] at hι'
      rcases hι' with rfl | hmem
      · rw [hΔ₁, hΔ₂]
      · exact hΔes ι' hmem
  | .tMethodCall _ recv κ₁ S₁ _ m es args₁ ms₁ md₁ ι hrecv₁ _ hes₁ hml₁ hu₁ _ hΔ₁ =>
    match h₂ with
    | .tMethodCall _ _ κ₂ S₂ _ _ _ args₂ ms₂ md₂ _ hrecv₂ _ hes₂ hml₂ hu₂ _ hΔ₂ =>
      obtain ⟨hκTy, _, hΔr⟩ := hasType_det hwf hrecv₁ hrecv₂
      obtain ⟨hargs, hΔes⟩ := exprsType_det hwf hes₁ hes₂
      have hκ : κ₁ = κ₂ := ClassKey.toTy_inj hκTy
      subst hκ
      subst hargs
      rw [hml₁] at hml₂
      injection hml₂ with hhit
      injection hhit with hS hms
      subst hS
      subst hms
      obtain ⟨ci, hci, hfilt⟩ := memberLookup_methods hml₁
      have hnd := (hwf.classesValid ci hci).2.2.1
      have hmd : md₁ = md₂ := uniqueViableMethod_eq hnd hfilt hu₁ hu₂
      subst hmd
      refine ⟨rfl, rfl, fun ι' hι' => ?_⟩
      simp only [Expr.labels, List.mem_cons, List.mem_append] at hι'
      rcases hι' with (rfl | hmem) | hmem
      · rw [hΔ₁, hΔ₂]
      · exact hΔr ι' hmem
      · exact hΔes ι' hmem
  | .tIndexBuiltin _ e₁ e₂ τ₁ _ _ ι he₁ _ hi₁ hΔ₁ =>
    match h₂ with
    | .tIndexBuiltin _ _ _ τ₂ _ _ _ he₂ _ hi₂ hΔ₂ =>
      obtain ⟨hτ, _, hΔe⟩ := hasType_det hwf he₁ he₂
      obtain ⟨_, _, hΔi⟩ := hasType_det hwf hi₁ hi₂
      injection hτ with hτ'
      refine ⟨hτ', rfl, fun ι' hι' => ?_⟩
      simp only [Expr.labels, List.mem_cons, List.mem_append] at hι'
      rcases hι' with (rfl | hmem) | hmem
      · rw [hΔ₁, hΔ₂]
      · exact hΔe ι' hmem
      · exact hΔi ι' hmem
    | .tIndexMember _ _ _ κ₂ _ _ _ _ _ _ _ he₂ _ _ _ _ _ _ =>
      obtain ⟨hτ, _, _⟩ := hasType_det hwf he₁ he₂
      simp [ClassKey.toTy] at hτ
  | .tIndexMember _ e₁ e₂ κ₁ S₁ _ _ _ ms₁ md₁ ι he₁ _ hi₁ hopl₁ hu₁ _ hΔ₁ =>
    match h₂ with
    | .tIndexBuiltin _ _ _ _ _ _ _ he₂ _ _ _ =>
      obtain ⟨hτ, _, _⟩ := hasType_det hwf he₁ he₂
      simp [ClassKey.toTy] at hτ
    | .tIndexMember _ _ _ κ₂ S₂ _ _ _ ms₂ md₂ _ he₂ _ hi₂ hopl₂ hu₂ _ hΔ₂ =>
      obtain ⟨hκTy, _, hΔe⟩ := hasType_det hwf he₁ he₂
      obtain ⟨hτi, hki, hΔi⟩ := hasType_det hwf hi₁ hi₂
      have hκ : κ₁ = κ₂ := ClassKey.toTy_inj hκTy
      subst hκ
      subst hτi
      subst hki
      rw [hopl₁] at hopl₂
      injection hopl₂ with hpair
      injection hpair with hS hms
      subst hS
      subst hms
      obtain ⟨ci, hci, hfilt⟩ := opLookup_methods hopl₁
      have hnd := (hwf.classesValid ci hci).2.2.1
      have hmd : md₁ = md₂ := uniqueViableMethod_eq hnd hfilt hu₁ hu₂
      subst hmd
      refine ⟨rfl, rfl, fun ι' hι' => ?_⟩
      simp only [Expr.labels, List.mem_cons, List.mem_append] at hι'
      rcases hι' with (rfl | hmem) | hmem
      · rw [hΔ₁, hΔ₂]
      · exact hΔe ι' hmem
      · exact hΔi ι' hmem
  | .tNewObj _ τ κ₁ _ es _ ι _ hsub₁ _ _ _ hes₁ _ hΔ₁ =>
    match h₂ with
    | .tNewObj _ _ κ₂ _ _ _ _ _ hsub₂ _ _ _ hes₂ _ hΔ₂ =>
      obtain ⟨_, hΔes⟩ := exprsType_det hwf hes₁ hes₂
      have hκ : κ₁ = κ₂ := ClassKey.toTy_inj (hsub₁.symm.trans hsub₂)
      subst hκ
      refine ⟨rfl, rfl, fun ι' hι' => ?_⟩
      simp only [Expr.labels, List.mem_cons] at hι'
      rcases hι' with rfl | hmem
      · rw [hΔ₁, hΔ₂]
      · exact hΔes ι' hmem
  | .tNewArr _ τ τ₁' iv₁ e₁ _ ι _ hsub₁ _ hiv₁ he₁ _ hΔ₁ =>
    match h₂ with
    | .tNewArr _ _ τ₂' iv₂ _ _ _ _ hsub₂ _ hiv₂ he₂ _ hΔ₂ =>
      obtain ⟨_, _, hΔe⟩ := hasType_det hwf he₁ he₂
      have hτ' : τ₁' = τ₂' := hsub₁.trans hsub₂.symm
      subst hτ'
      rw [hiv₁] at hiv₂
      injection hiv₂ with hiv
      subst hiv
      refine ⟨rfl, rfl, fun ι' hι' => ?_⟩
      simp only [Expr.labels, List.mem_cons] at hι'
      rcases hι' with rfl | hmem
      · rw [hΔ₁, hΔ₂]
      · exact hΔe ι' hmem

/--
Determinism of expression list typing and label resolutions.

$$`\dfrac{\mathrm{wf}(P, I, \mathcal{C}, \Phi) \qquad \Gamma \vdash_{\Delta_1, F} \bar{e} :^* \mathit{args}_1 \qquad \Gamma \vdash_{\Delta_2, F} \bar{e} :^* \mathit{args}_2}{\mathit{args}_1 = \mathit{args}_2 \land \forall \iota \in \mathrm{labels}(\bar{e}),\ \Delta_1(F, \iota) = \Delta_2(F, \iota)}\;\textsf{(ExprsType-Det)}`

Proof. By mutual induction on the derivation of
$`\Gamma \vdash_{\Delta_1, F} \bar{e} :^* \mathit{args}_1` with {name}`hasType_det`.
The empty list yields equality vacuously; for $`e \mathbin{::} \bar{e}`,
{name}`hasType_det` equates the head type, value category and head labels while
the induction hypothesis equates the tail list and remaining labels.
-/
theorem exprsType_det {p : Program} {insts : List ClassKey} {ct : ClassTable} {φ : FunTable}
    (hwf : WellFormed p insts ct φ)
    {Δ₁ Δ₂ : Delta} {entry : FunEntry} {Γ : TyEnv} {es : List Expr}
    {args₁ args₂ : List (Ty × ValCat)}
    (h₁ : ExprsType (flattenProgram p) ct Δ₁ entry Γ es args₁)
    (h₂ : ExprsType (flattenProgram p) ct Δ₂ entry Γ es args₂) :
    args₁ = args₂ ∧ ∀ ι ∈ Expr.labelsList es, Δ₁ (entry.sig, ι) = Δ₂ (entry.sig, ι) := by
  match h₁ with
  | .nil _ =>
    match h₂ with
    | .nil _ => exact ⟨rfl, fun _ h => by simp [Expr.labelsList] at h⟩
  | .cons _ e es' _ _ _ he hes =>
    match h₂ with
    | .cons _ _ _ _ _ _ he₂ hes₂ =>
      obtain ⟨hτ, hk, hΔe⟩ := hasType_det hwf he he₂
      obtain ⟨hrest, hΔes⟩ := exprsType_det hwf hes hes₂
      subst hτ
      subst hk
      subst hrest
      refine ⟨rfl, fun ι hι => ?_⟩
      simp only [Expr.labelsList, List.mem_append] at hι
      rcases hι with hmem | hmem
      · exact hΔe ι hmem
      · exact hΔes ι hmem

end

/-! ## Command and command-list typing determinism -/

mutual

/--
Determinism of command typing, output environments and label resolutions.

$$`\dfrac{\mathrm{wf}(P, I, \mathcal{C}, \Phi) \qquad \Gamma \vdash_{\Delta_1, F} c \dashv \Gamma_1' \qquad \Gamma \vdash_{\Delta_2, F} c \dashv \Gamma_2'}{\Gamma_1' = \Gamma_2' \land \forall \iota \in \mathrm{labels}(c),\ \Delta_1(F, \iota) = \Delta_2(F, \iota)}\;\textsf{(CmdCheck-Det)}`

Proof. By mutual structural induction on the derivation of
$`\Gamma \vdash_{\Delta_1, F} c \dashv \Gamma_1'` with {lit}`cmdsCheck_det`,
appealing to {name}`hasType_det` on every subexpression. Blocks, conditionals,
loops, returns, assignments, expression statements and {lit}`delete` commands
preserve $`\Gamma` unchanged. Explicit and reference declarations extend
$`\Gamma` with $`\theta(F)(\tau)`, and {lit}`auto` declarations extend $`\Gamma`
with the unique expression type from {name}`hasType_det`. For
$`(\mathtt{delete}\ e)^\iota`, the unique pointer target class $`\kappa` forces
$`\Delta_1(F, \iota) = \Delta_2(F, \iota) = \mathsf{deleteCls}(\kappa)`.
-/
theorem cmdCheck_det {p : Program} {insts : List ClassKey} {ct : ClassTable} {φ : FunTable}
    (hwf : WellFormed p insts ct φ)
    {Δ₁ Δ₂ : Delta} {entry : FunEntry} {Γ Γ₁' Γ₂' : TyEnv} {c : Cmd}
    (h₁ : CmdCheck (flattenProgram p) ct Δ₁ entry Γ c Γ₁')
    (h₂ : CmdCheck (flattenProgram p) ct Δ₂ entry Γ c Γ₂') :
    Γ₁' = Γ₂' ∧ ∀ ι ∈ c.labels, Δ₁ (entry.sig, ι) = Δ₂ (entry.sig, ι) := by
  match h₁ with
  | .tBlock _ _ cs hcs₁ =>
    match h₂ with
    | .tBlock _ _ _ hcs₂ =>
      obtain ⟨_, hΔ⟩ := cmdsCheck_det hwf hcs₁ hcs₂
      exact ⟨rfl, fun ι hι => hΔ ι (by simpa [Cmd.labels] using hι)⟩
  | .tIte _ _ _ e _ t eb he₁ ht₁ heb₁ =>
    match h₂ with
    | .tIte _ _ _ _ _ _ _ he₂ ht₂ heb₂ =>
      obtain ⟨_, _, hΔe⟩ := hasType_det hwf he₁ he₂
      obtain ⟨_, hΔt⟩ := cmdsCheck_det hwf ht₁ ht₂
      obtain ⟨_, hΔeb⟩ := cmdsCheck_det hwf heb₁ heb₂
      refine ⟨rfl, fun ι hι => ?_⟩
      simp only [Cmd.labels, List.mem_append] at hι
      rcases hι with (hmem | hmem) | hmem
      · exact hΔe ι hmem
      · exact hΔt ι hmem
      · exact hΔeb ι hmem
  | .tWhile _ _ e _ body he₁ hb₁ =>
    match h₂ with
    | .tWhile _ _ _ _ _ he₂ hb₂ =>
      obtain ⟨_, _, hΔe⟩ := hasType_det hwf he₁ he₂
      obtain ⟨_, hΔb⟩ := cmdsCheck_det hwf hb₁ hb₂
      refine ⟨rfl, fun ι hι => ?_⟩
      simp only [Cmd.labels, List.mem_append] at hι
      rcases hι with hmem | hmem
      · exact hΔe ι hmem
      · exact hΔb ι hmem
  | .tRetVoid _ _ =>
    match h₂ with
    | .tRetVoid _ _ => exact ⟨rfl, fun _ h => by simp [Cmd.labels] at h⟩
  | .tRetVal _ e _ _ _ _ _ he₁ _ =>
    match h₂ with
    | .tRetVal _ _ _ _ _ _ _ he₂ _ =>
      obtain ⟨_, _, hΔ⟩ := hasType_det hwf he₁ he₂
      exact ⟨rfl, fun ι hι => hΔ ι (by simpa [Cmd.labels] using hι)⟩
    | .tRetRef _ _ _ _ he₂ =>
      obtain ⟨_, _, hΔ⟩ := hasType_det hwf he₁ he₂
      exact ⟨rfl, fun ι hι => hΔ ι (by simpa [Cmd.labels] using hι)⟩
    | .tRetVoidExpr _ _ _ _ _ he₂ =>
      obtain ⟨_, _, hΔ⟩ := hasType_det hwf he₁ he₂
      exact ⟨rfl, fun ι hι => hΔ ι (by simpa [Cmd.labels] using hι)⟩
  | .tRetRef _ e _ _ he₁ =>
    match h₂ with
    | .tRetVal _ _ _ _ _ _ _ he₂ _ =>
      obtain ⟨_, _, hΔ⟩ := hasType_det hwf he₁ he₂
      exact ⟨rfl, fun ι hι => hΔ ι (by simpa [Cmd.labels] using hι)⟩
    | .tRetRef _ _ _ _ he₂ =>
      obtain ⟨_, _, hΔ⟩ := hasType_det hwf he₁ he₂
      exact ⟨rfl, fun ι hι => hΔ ι (by simpa [Cmd.labels] using hι)⟩
    | .tRetVoidExpr _ _ _ _ _ he₂ =>
      obtain ⟨_, _, hΔ⟩ := hasType_det hwf he₁ he₂
      exact ⟨rfl, fun ι hι => hΔ ι (by simpa [Cmd.labels] using hι)⟩
  | .tRetVoidExpr _ e _ _ _ he₁ =>
    match h₂ with
    | .tRetVal _ _ _ _ _ _ _ he₂ _ =>
      obtain ⟨_, _, hΔ⟩ := hasType_det hwf he₁ he₂
      exact ⟨rfl, fun ι hι => hΔ ι (by simpa [Cmd.labels] using hι)⟩
    | .tRetRef _ _ _ _ he₂ =>
      obtain ⟨_, _, hΔ⟩ := hasType_det hwf he₁ he₂
      exact ⟨rfl, fun ι hι => hΔ ι (by simpa [Cmd.labels] using hι)⟩
    | .tRetVoidExpr _ _ _ _ _ he₂ =>
      obtain ⟨_, _, hΔ⟩ := hasType_det hwf he₁ he₂
      exact ⟨rfl, fun ι hι => hΔ ι (by simpa [Cmd.labels] using hι)⟩
  | .tDecl _ τ τ₁' _ x e _ _ hsub₁ _ he₁ _ =>
    match h₂ with
    | .tDecl _ _ τ₂' _ _ _ _ _ hsub₂ _ he₂ _ =>
      obtain ⟨_, _, hΔ⟩ := hasType_det hwf he₁ he₂
      have hτ' : τ₁' = τ₂' := hsub₁.trans hsub₂.symm
      rw [hτ']
      exact ⟨rfl, fun ι hι => hΔ ι (by simpa [Cmd.labels] using hι)⟩
  | .tDeclRef _ τ τ₁' x e _ hsub₁ _ he₁ =>
    match h₂ with
    | .tDeclRef _ _ τ₂' _ _ _ hsub₂ _ he₂ =>
      obtain ⟨_, _, hΔ⟩ := hasType_det hwf he₁ he₂
      have hτ' : τ₁' = τ₂' := hsub₁.trans hsub₂.symm
      rw [hτ']
      exact ⟨rfl, fun ι hι => hΔ ι (by simpa [Cmd.labels] using hι)⟩
  | .tDeclAuto _ x e τ₁ _ he₁ _ =>
    match h₂ with
    | .tDeclAuto _ _ _ τ₂ _ he₂ _ =>
      obtain ⟨hτ, _, hΔ⟩ := hasType_det hwf he₁ he₂
      rw [hτ]
      exact ⟨rfl, fun ι hι => hΔ ι (by simpa [Cmd.labels] using hι)⟩
  | .tAssign _ e₁ e₂ _ _ _ hl₁ _ hr₁ _ =>
    match h₂ with
    | .tAssign _ _ _ _ _ _ hl₂ _ hr₂ _ =>
      obtain ⟨_, _, hΔl⟩ := hasType_det hwf hl₁ hl₂
      obtain ⟨_, _, hΔr⟩ := hasType_det hwf hr₁ hr₂
      refine ⟨rfl, fun ι hι => ?_⟩
      simp only [Cmd.labels, List.mem_append] at hι
      rcases hι with hmem | hmem
      · exact hΔl ι hmem
      · exact hΔr ι hmem
  | .tExprStmt _ e _ _ he₁ =>
    match h₂ with
    | .tExprStmt _ _ _ _ he₂ =>
      obtain ⟨_, _, hΔ⟩ := hasType_det hwf he₁ he₂
      exact ⟨rfl, fun ι hι => hΔ ι (by simpa [Cmd.labels] using hι)⟩
  | .tDelete _ e κ₁ _ _ ι he₁ _ _ _ hΔ₁ =>
    match h₂ with
    | .tDelete _ _ κ₂ _ _ _ he₂ _ _ _ hΔ₂ =>
      obtain ⟨hτ, _, hΔe⟩ := hasType_det hwf he₁ he₂
      injection hτ with hκTy
      have hκ : κ₁ = κ₂ := ClassKey.toTy_inj hκTy
      subst hκ
      refine ⟨rfl, fun ι' hι' => ?_⟩
      simp only [Cmd.labels, List.mem_cons] at hι'
      rcases hι' with rfl | hmem
      · rw [hΔ₁, hΔ₂]
      · exact hΔe ι' hmem
  | .tDeleteArr _ e _ _ he₁ _ =>
    match h₂ with
    | .tDeleteArr _ _ _ _ he₂ _ =>
      obtain ⟨_, _, hΔ⟩ := hasType_det hwf he₁ he₂
      exact ⟨rfl, fun ι hι => hΔ ι (by simpa [Cmd.labels] using hι)⟩

/--
Determinism of sequential command list typing and label resolutions.

$$`\dfrac{\mathrm{wf}(P, I, \mathcal{C}, \Phi) \qquad \Gamma \vdash_{\Delta_1, F} \bar{c} \dashv^* \Gamma_1' \qquad \Gamma \vdash_{\Delta_2, F} \bar{c} \dashv^* \Gamma_2'}{\Gamma_1' = \Gamma_2' \land \forall \iota \in \mathrm{labels}(\bar{c}),\ \Delta_1(F, \iota) = \Delta_2(F, \iota)}\;\textsf{(CmdsCheck-Det)}`

Proof. By mutual induction on the derivation of
$`\Gamma \vdash_{\Delta_1, F} \bar{c} \dashv^* \Gamma_1'` with {name}`cmdCheck_det`.
The empty list preserves $`\Gamma` with no labels. For $`c \mathbin{::} \bar{c}`,
{name}`cmdCheck_det` forces both derivations to share the intermediate
environment $`\Gamma_1` and agree on $`\mathrm{labels}(c)`, allowing the
induction hypothesis to apply to $`\bar{c}` from $`\Gamma_1`.
-/
theorem cmdsCheck_det {p : Program} {insts : List ClassKey} {ct : ClassTable} {φ : FunTable}
    (hwf : WellFormed p insts ct φ)
    {Δ₁ Δ₂ : Delta} {entry : FunEntry} {Γ Γ₁' Γ₂' : TyEnv} {cs : List Cmd}
    (h₁ : CmdsCheck (flattenProgram p) ct Δ₁ entry Γ cs Γ₁')
    (h₂ : CmdsCheck (flattenProgram p) ct Δ₂ entry Γ cs Γ₂') :
    Γ₁' = Γ₂' ∧ ∀ ι ∈ Cmd.labelsList cs, Δ₁ (entry.sig, ι) = Δ₂ (entry.sig, ι) := by
  match h₁ with
  | .nil _ =>
    match h₂ with
    | .nil _ => exact ⟨rfl, fun _ h => by simp [Cmd.labelsList] at h⟩
  | .cons _ _ _ c cs' hc₁ hcs₁ =>
    match h₂ with
    | .cons _ _ _ _ _ hc₂ hcs₂ =>
      obtain ⟨hΓ₁, hΔc⟩ := cmdCheck_det hwf hc₁ hc₂
      subst hΓ₁
      obtain ⟨hΓ₂, hΔcs⟩ := cmdsCheck_det hwf hcs₁ hcs₂
      refine ⟨hΓ₂, fun ι hι => ?_⟩
      simp only [Cmd.labelsList, List.mem_append] at hι
      rcases hι with hmem | hmem
      · exact hΔc ι hmem
      · exact hΔcs ι hmem

end

/-! ## Program static semantics determinism -/

/--
Determinism of the Bare Core C++ program static semantics.

$$`\dfrac{\vdash P \Rightarrow \Delta_1 \qquad \vdash P \Rightarrow \Delta_2}{\forall k,\ \Delta_1(k) = \Delta_2(k)}\;\textsf{(Prog-Det)}`

Proof. Invert both derivations by {lit}`Prog`. Because {name}`CoreCpp.Bare.computeInst`
is deterministic, both derivations share the specialization set $`I`, class table
$`\mathcal{C}(P, I)` and function table $`\Phi(P, \mathcal{C})`, and satisfy
$`\mathrm{wf}(P, I, \mathcal{C}, \Phi)`. Fix any key $`k = (F, \iota)`.

* If $`(F, \iota) \in \mathrm{labels}(\Phi)`, then some entry $`F \in \Phi`
  contains $`\iota` in its body; both derivations check $`\mathrm{body}(F)` from
  $`\Gamma_F`, so {name}`cmdsCheck_det` yields $`\Delta_1(F, \iota) = \Delta_2(F, \iota)`.
* If $`(F, \iota) \notin \mathrm{labels}(\Phi)`, the domain premise
  $`\mathrm{dom}(\Delta_i) = \mathrm{labels}(\Phi)` forces
  $`\Delta_1(F, \iota) = \mathsf{none} = \Delta_2(F, \iota)`.
-/
theorem progCheck_det {p : Program} {Δ₁ Δ₂ : Delta} :
    Static.ProgCheck p Δ₁ → Static.ProgCheck p Δ₂ → ∀ k, Δ₁ k = Δ₂ k := by
  intro h₁ h₂ ⟨F, ι⟩
  match h₁, h₂ with
  | .prog _ _ insts₁ hinst₁ hwf₁ hbody₁ hdom₁ _,
    .prog _ _ insts₂ hinst₂ _ hbody₂ hdom₂ _ =>
      rw [hinst₁] at hinst₂
      injection hinst₂ with hinst
      subst hinst
      by_cases hmem : (F, ι) ∈ labelsOf (buildFunTable p (buildClassTable p insts₁))
      · unfold labelsOf at hmem
        rw [List.mem_flatMap] at hmem
        obtain ⟨entry, hentry, hmap⟩ := hmem
        rw [List.mem_map] at hmap
        obtain ⟨ι', hι', hpair⟩ := hmap
        injection hpair with hsig hιeq
        subst hsig
        subst hιeq
        obtain ⟨Γ₁', hcs₁⟩ := hbody₁ entry hentry
        obtain ⟨Γ₂', hcs₂⟩ := hbody₂ entry hentry
        exact (cmdsCheck_det hwf₁ hcs₁ hcs₂).2 ι' hι'
      · have hnone₁ : Δ₁ (F, ι) = none := by
          cases hd : Δ₁ (F, ι) with
          | none => rfl
          | some r =>
            have : (Δ₁ (F, ι)).isSome = true := by simp [hd]
            exact absurd ((hdom₁ F ι).mp this) hmem
        have hnone₂ : Δ₂ (F, ι) = none := by
          cases hd : Δ₂ (F, ι) with
          | none => rfl
          | some r =>
            have : (Δ₂ (F, ι)).isSome = true := by simp [hd]
            exact absurd ((hdom₂ F ι).mp this) hmem
        rw [hnone₁, hnone₂]

end CoreCpp.Bare.StaticDeterminism
