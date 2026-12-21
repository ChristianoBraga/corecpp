import CoreCpp.Bare.Check

set_option doc.verso true

/-!
# Completeness of the executable Bare Core C++ type checker

Proves that every Bare Core C++ program $`P` accepted by the relational static
semantics $`\vdash P \Rightarrow \Delta` ({name}`CoreCpp.Bare.Static.ProgCheck`)
is accepted by {name}`CoreCpp.Bare.Check.check`, producing a static resolution
map extensionally equal to $`\Delta`.

## Properties

* Completeness and soundness of decidable conversion, parameter acceptance, access control and well formedness predicates.
* Chain antisymmetry and completeness of composite pointer computation ({lit}`chain_antisymm`, {lit}`compositePtr?_complete`).
* Completeness of function and method overload resolution ({lit}`resolveFn_complete`, {lit}`resolveMethod_complete`).
* Completeness of declaration well formedness checking ({lit}`checkWellFormed_complete`).
* Completeness of expression, command, entry and program checking ({lit}`checkExpr_complete`, {lit}`checkCmd_complete`, {lit}`checkEntries_complete`, {lit}`check_complete`).
* Agreement and consistency of synthesized {lit}`DeltaMap` lookups ({lit}`DeltaMap.toDelta_eq_of_mem`, {lit}`DeltaMap.toDelta_eq_none_of_not_mem`, {lit}`DeltaMap.isConsistent_of_agree`).
-/

namespace CoreCpp.Bare.CheckComplete

open CoreCpp.Bare
open CoreCpp.Bare.Static
open CoreCpp.Bare.Check

/-! ## Local simplification helpers for {name}`Except` monadic {lit}`do` blocks -/

@[local simp] private theorem except_bind_ok {ε α β : Type} (a : α) (f : α → Except ε β) :
    Bind.bind (Except.ok a : Except ε α) f = f a := rfl

@[local simp] private theorem except_pure {ε α : Type} (a : α) :
    (Pure.pure a : Except ε α) = .ok a := rfl

/-! ## General list helpers -/

private theorem exists_of_findSome?_eq_some {f : α → Option β} {xs : List α} {b : β}
    (h : xs.findSome? f = some b) : ∃ a ∈ xs, f a = some b := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.findSome?_cons] at h
    cases hfx : f x with
    | none =>
      rw [hfx] at h
      obtain ⟨a, ha, hfa⟩ := ih h
      exact ⟨a, List.mem_cons_of_mem _ ha, hfa⟩
    | some y =>
      rw [hfx] at h
      injection h with hy
      subst hy
      exact ⟨x, List.mem_cons_self, hfx⟩

private theorem eq_of_mem_of_map_nodup {f : α → β} {xs : List α} (hnd : (xs.map f).Nodup)
    {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (hfeq : f a = f b) : a = b := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;>
    rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exfalso; exact hnd.1 (hfeq ▸ List.mem_map.mpr ⟨b, hb', rfl⟩)
    · exfalso; exact hnd.1 (hfeq.symm ▸ List.mem_map.mpr ⟨a, ha', rfl⟩)
    · exact ih hnd.2 ha' hb'

/-! ## Completeness (and soundness where needed) of decidable helper checks -/

/--
Completeness of the decidable duplicate free list test.

$$`\dfrac{\mathrm{Nodup}(\mathit{xs})}{\mathrm{nodupBool}(\mathit{xs}) = \mathsf{true}}\;\textsf{(Nodup-Complete)}`

Proof. By induction on $`\mathit{xs}`. The empty list holds by reflexivity. For
$`x \mathbin{::} \mathit{xs}`, $`x \notin \mathit{xs}` implies
$`\mathrm{contains}(\mathit{xs}, x) = \mathsf{false}`, and the induction
hypothesis gives $`\mathrm{nodupBool}(\mathit{xs}) = \mathsf{true}`.
-/
theorem nodupBool_complete [BEq α] [LawfulBEq α] {xs : List α} :
    xs.Nodup → nodupBool xs = true := by
  induction xs with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    rw [List.nodup_cons] at h
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨?_, ih h.2⟩
    cases hc : xs.contains x with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp hc) h.1

/--
Completeness of the decidable access control predicate.

$$`\dfrac{\mathrm{accessible}(C?, S, a)}{\mathrm{accessibleBool}(C?, S, a) = \mathsf{true}}\;\textsf{(Accessible-Complete)}`

Proof. Reflect propositional disjunction $`a = \mathsf{public} \lor C? = \mathsf{some}\,S`
directly into Boolean disjunction.
-/
theorem accessibleBool_complete {curCls : Option ClassKey} {owner : ClassKey} {vis : Vis} :
    Accessible curCls owner vis → accessibleBool curCls owner vis = true := by
  intro h
  simp only [accessibleBool, Bool.or_eq_true, beq_iff_eq]
  exact h

/--
Completeness of the decidable parameter type validity check.

$$`\dfrac{\mathrm{validParamTy}(\mathcal{C}, \upsilon)}{\mathrm{validParamTyBool}(\mathcal{C}, \upsilon) = \mathsf{true}}\;\textsf{(ValidParamTy-Complete)}`

Proof. Split on whether $`\upsilon` is a reference type; each branch matches
the Boolean definition directly.
-/
theorem validParamTyBool_complete {ct : ClassTable} {p : ParamTy} :
    validParamTy ct p → validParamTyBool ct p = true := by
  intro h
  unfold validParamTy at h
  unfold validParamTyBool
  cases hbr : p.byRef <;> simp [hbr] at h ⊢ <;> exact h

/--
Completeness of the decidable method return type validity check.

$$`\dfrac{\mathrm{validMethodRet}(\mathcal{C}, \upsilon)}{\mathrm{validMethodRetBool}(\mathcal{C}, \upsilon) = \mathsf{true}}\;\textsf{(ValidMethodRet-Complete)}`

Proof. Split on whether $`\upsilon` is by reference, reflecting
$`\tau = \mathsf{void} \lor \mathrm{validValueTy}(\tau)` into Boolean
disjunction in the value case.
-/
theorem validMethodRetBool_complete {ct : ClassTable} {u : ParamTy} :
    validMethodRet ct u → validMethodRetBool ct u = true := by
  intro h
  unfold validMethodRet at h
  unfold validMethodRetBool
  cases hbr : u.byRef with
  | true => simpa [hbr] using h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq]
    simpa [hbr] using h

/--
Completeness of the decidable global function return type validity check.

$$`\dfrac{\mathrm{validFnRet}(\mathcal{C}, \tau)}{\mathrm{validFnRetBool}(\mathcal{C}, \tau) = \mathsf{true}}\;\textsf{(ValidFnRet-Complete)}`

Proof. Reflect $`\tau = \mathsf{void} \lor \mathrm{validValueTy}(\tau)` into
Boolean disjunction.
-/
theorem validFnRetBool_complete {ct : ClassTable} {τ : Ty} :
    validFnRet ct τ → validFnRetBool ct τ = true := by
  intro h
  unfold validFnRet at h
  unfold validFnRetBool
  simp only [Bool.or_eq_true, beq_iff_eq]
  exact h

/--
Completeness of the constructor and destructor name matching check.

$$`\dfrac{\mathrm{ctorDtorNamesMatch}(C, \bar{\mu})}{\mathrm{ctorDtorNamesMatchBool}(C, \bar{\mu}) = \mathsf{true}}\;\textsf{(CtorDtorNames-Complete)}`

Proof. Show the predicate holds for every member $`\mu \in \bar{\mu}` by case
analysis on $`\mu`; fields and methods return {lit}`true`, while constructors
and destructors match $`C` by hypothesis.
-/
theorem ctorDtorNamesMatchBool_complete {clsName : String} {ms : List Member} :
    ctorDtorNamesMatch clsName ms → ctorDtorNamesMatchBool clsName ms = true := by
  intro h
  unfold ctorDtorNamesMatchBool
  rw [List.all_eq_true]
  intro m hm
  have ⟨hc, hd⟩ := h m hm
  cases m with
  | field _ _ _ => rfl
  | method _ _ _ _ _ _ _ => rfl
  | ctor vis n ps b => simp [hc vis n ps b rfl]
  | dtor vis isV n b => simp [hd vis isV n b rfl]

/--
Completeness of the decidable implicit conversion check.

$$`\dfrac{\mathrm{pos}, C? \vdash \tau_1 \leadsto \tau_2}{\mathrm{convertsBool}(\mathcal{C}, \mathrm{pos}, C?, \tau_1, \tau_2) = \mathsf{true}}\;\textsf{(Converts-Complete)}`

Proof. By case analysis on the derivation of
$`\mathrm{pos}, C? \vdash \tau_1 \leadsto \tau_2` ({lit}`Conv-Refl`,
{lit}`Conv-Null`, {lit}`Conv-Derived`), checking each corresponding branch of
{name}`CoreCpp.Bare.Check.convertsBool`.
-/
theorem convertsBool_complete {ct : ClassTable} {pos : DeclPos} {curCls : Option ClassKey}
    {τ₁ τ₂ : Ty} (h : Converts ct pos curCls τ₁ τ₂) :
    convertsBool ct pos curCls τ₁ τ₂ = true := by
  match h with
  | .refl τ hv =>
    cases τ with
    | int | bool => simp [convertsBool, hv]
    | void | cls _ _ | tparam _ | nullT => simp [isValidValueTy] at hv
    | ptr t =>
      cases t with
      | cls q as =>
        simp only [isValidValueTy] at hv
        simp [convertsBool, hv]
      | int | bool | void | tparam _ | ptr _ | nullT =>
        simp [convertsBool, hv]
  | .nullPtr τ hv =>
    simp [convertsBool, hv]
  | .derivedToBase D B hmem hcomp =>
    cases D; cases B
    simp [convertsBool, ClassKey.toTy, hcomp, hmem]

/--
Soundness of the decidable implicit conversion check (used for overload filter
uniqueness).

$$`\dfrac{\mathrm{convertsBool}(\mathcal{C}, \mathrm{pos}, C?, \tau_1, \tau_2) = \mathsf{true}}{\mathrm{pos}, C? \vdash \tau_1 \leadsto \tau_2}\;\textsf{(Converts-Sound)}`

Proof. By case analysis on $`\tau_1` and $`\tau_2`, matching each succeeding
Boolean branch to {lit}`Conv-Null`, {lit}`Conv-Refl` or {lit}`Conv-Derived`.
-/
theorem convertsBool_sound {ct : ClassTable} {pos : DeclPos} {curCls : Option ClassKey}
    {τ₁ τ₂ : Ty} (h : convertsBool ct pos curCls τ₁ τ₂ = true) :
    Converts ct pos curCls τ₁ τ₂ := by
  cases τ₁ with
  | nullT =>
    cases τ₂ with
    | ptr τ =>
      simp only [convertsBool] at h
      exact .nullPtr τ h
    | int | bool | void | cls _ _ | tparam _ | nullT =>
      simp [convertsBool, isValidValueTy] at h
  | ptr t₁ =>
    cases t₁ with
    | cls qD asD =>
      cases τ₂ with
      | ptr t₂ =>
        cases t₂ with
        | cls qB asB =>
          simp only [convertsBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨hDB, hv⟩ | ⟨hmem, hcomp⟩
          · cases hDB
            exact .refl (.ptr (.cls qD asD)) hv
          · exact .derivedToBase ⟨qD, asD⟩ ⟨qB, asB⟩ (List.contains_iff_mem.mp hmem) hcomp
        | int | bool | void | tparam _ | ptr _ | nullT =>
          simp [convertsBool] at h
      | int | bool | void | cls _ _ | tparam _ | nullT =>
        simp [convertsBool] at h
    | int | bool | void | tparam _ | ptr _ | nullT =>
      simp only [convertsBool, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, hv⟩
      exact .refl _ hv
  | int | bool | void | cls _ _ | tparam _ =>
    simp only [convertsBool, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, hv⟩
    exact .refl _ hv

/--
Completeness of the decidable single argument acceptance check.

$$`\dfrac{\mathrm{pos}, C? \vdash (\tau, k) \lhd \upsilon}{\mathrm{argAcceptsBool}(\mathcal{C}, \mathrm{pos}, C?, \upsilon, \tau, k) = \mathsf{true}}\;\textsf{(ArgAccepts-Complete)}`

Proof. By case analysis on {lit}`Arg-Val` (using {name}`convertsBool_complete`)
and {lit}`Arg-Ref`.
-/
theorem argAcceptsBool_complete {ct : ClassTable} {pos : DeclPos} {curCls : Option ClassKey}
    {u : ParamTy} {τ : Ty} {k : ValCat} (h : ArgAccepts ct pos curCls u τ k) :
    argAcceptsBool ct pos curCls u τ k = true := by
  match h with
  | .byVal τ τ' k hv hc =>
    simp [argAcceptsBool, hv, convertsBool_complete hc]
  | .byRef τ hv =>
    simp [argAcceptsBool, hv]

/--
Soundness of the decidable single argument acceptance check.

$$`\dfrac{\mathrm{argAcceptsBool}(\mathcal{C}, \mathrm{pos}, C?, \upsilon, \tau, k) = \mathsf{true}}{\mathrm{pos}, C? \vdash (\tau, k) \lhd \upsilon}\;\textsf{(ArgAccepts-Sound)}`

Proof. Split on whether $`\upsilon` is by reference, applying
{name}`convertsBool_sound` in the value case.
-/
theorem argAcceptsBool_sound {ct : ClassTable} {pos : DeclPos} {curCls : Option ClassKey}
    {u : ParamTy} {τ : Ty} {k : ValCat} (h : argAcceptsBool ct pos curCls u τ k = true) :
    ArgAccepts ct pos curCls u τ k := by
  cases u with
  | mk uty byRef =>
    cases byRef with
    | true =>
      simp only [argAcceptsBool, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨rfl, rfl⟩, hv⟩
      exact .byRef _ hv
    | false =>
      simp only [argAcceptsBool, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      exact .byVal uty τ k h.1 (convertsBool_sound h.2)

/--
Completeness of the decidable argument list acceptance check.

$$`\dfrac{\mathrm{pos}, C? \vdash (\bar{\tau}, \bar{k}) \lhd^* \bar{\upsilon}}{\mathrm{argsAcceptBool}(\mathcal{C}, \mathrm{pos}, C?, \bar{\upsilon}, (\bar{\tau}, \bar{k})) = \mathsf{true}}\;\textsf{(ArgsAccept-Complete)}`

Proof. By induction on the derivation of {name}`CoreCpp.Bare.Static.ArgsAccept`,
using {name}`argAcceptsBool_complete` on each pair.
-/
theorem argsAcceptBool_complete {ct : ClassTable} {pos : DeclPos} {curCls : Option ClassKey}
    {ps : List ParamTy} {args : List (Ty × ValCat)} (h : ArgsAccept ct pos curCls ps args) :
    argsAcceptBool ct pos curCls ps args = true := by
  induction h with
  | nil => rfl
  | cons p ps τ k rest ha _ ih =>
    simp [argsAcceptBool, argAcceptsBool_complete ha, ih]

/--
Soundness of the decidable argument list acceptance check.

$$`\dfrac{\mathrm{argsAcceptBool}(\mathcal{C}, \mathrm{pos}, C?, \bar{\upsilon}, (\bar{\tau}, \bar{k})) = \mathsf{true}}{\mathrm{pos}, C? \vdash (\bar{\tau}, \bar{k}) \lhd^* \bar{\upsilon}}\;\textsf{(ArgsAccept-Sound)}`

Proof. By induction on the parameter list generalizing the argument list,
applying {name}`argAcceptsBool_sound` at each element.
-/
theorem argsAcceptBool_sound {ct : ClassTable} {pos : DeclPos} {curCls : Option ClassKey}
    {ps : List ParamTy} {args : List (Ty × ValCat)}
    (h : argsAcceptBool ct pos curCls ps args = true) :
    ArgsAccept ct pos curCls ps args := by
  induction ps generalizing args with
  | nil =>
    cases args with
    | nil => exact .nil
    | cons _ _ => simp [argsAcceptBool] at h
  | cons p ps ih =>
    cases args with
    | nil => simp [argsAcceptBool] at h
    | cons a rest =>
      rcases a with ⟨τ, k⟩
      simp only [argsAcceptBool, Bool.and_eq_true] at h
      exact .cons p ps τ k rest (argAcceptsBool_sound h.1) (ih h.2)

/-! ## Chain acyclicity, antisymmetry and {lit}`compositePtr?_complete` -/

private theorem chainAux_eq_of_go_true {ct : ClassTable} {fuel : Nat} {seen : List ClassKey}
    {c : ClassKey} (hgo : ClassTable.chainAcyclic.go ct fuel seen c = true) :
    ∀ fuel', fuel ≤ fuel' → chainAux ct fuel' c = chainAux ct fuel c := by
  induction fuel generalizing seen c with
  | zero => simp [ClassTable.chainAcyclic.go] at hgo
  | succ fuel ih =>
    intro fuel' hle
    obtain ⟨k, rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
    unfold ClassTable.chainAcyclic.go at hgo
    split at hgo
    · simp at hgo
    · cases hlk : ct.lookup c with
      | none => simp [hlk] at hgo
      | some ci =>
        simp only [hlk] at hgo
        cases hbase : ci.base with
        | none => simp [chainAux, hlk, hbase]
        | some b =>
          simp only [hbase] at hgo
          simp only [chainAux, hlk, hbase, List.cons.injEq, true_and]
          exact ih hgo k (by omega)

private theorem chainAux_lt_of_go_true {ct : ClassTable} {fuel : Nat} {seen : List ClassKey}
    {D B : ClassKey}
    (hgo : ClassTable.chainAcyclic.go ct fuel seen D = true)
    (hmem : B ∈ chainAux ct fuel D) (hne : B ≠ D) :
    ∃ k < fuel, ∃ seen', ClassTable.chainAcyclic.go ct k seen' B = true ∧
      (chainAux ct k B).length < (chainAux ct fuel D).length := by
  induction fuel generalizing seen D with
  | zero => simp [ClassTable.chainAcyclic.go] at hgo
  | succ fuel ih =>
    unfold ClassTable.chainAcyclic.go at hgo
    split at hgo
    · simp at hgo
    · cases hlk : ct.lookup D with
      | none => simp [hlk] at hgo
      | some ci =>
        simp only [hlk] at hgo
        cases hbase : ci.base with
        | none =>
          simp [chainAux, hlk, hbase] at hmem
          exact absurd hmem hne
        | some b =>
          simp only [hbase] at hgo
          simp only [chainAux, hlk, hbase, List.mem_cons] at hmem
          have hmemB : B ∈ chainAux ct fuel b := hmem.resolve_left hne
          by_cases hBb : B = b
          · subst hBb
            refine ⟨fuel, Nat.lt_succ_self fuel, D :: seen, hgo, ?_⟩
            simp [chainAux, hlk, hbase]
          · obtain ⟨k, hk, seen', hgoB, hlen⟩ := ih hgo hmemB hBb
            refine ⟨k, Nat.lt_succ_of_lt hk, seen', hgoB, ?_⟩
            simp only [chainAux, hlk, hbase, List.length_cons]
            omega

private theorem chainAcyclic_of_chain_mem {ct : ClassTable}
    (hAcyc : ∀ ci ∈ ct, ct.chainAcyclic ci.key = true)
    {D B : ClassKey} (hmem : B ∈ ct.chain D) :
    ct.chainAcyclic D = true := by
  unfold ClassTable.chain at hmem
  cases hlen : ct.length with
  | zero => simp [hlen, chainAux] at hmem
  | succ m =>
    rw [hlen] at hmem
    unfold chainAux at hmem
    cases hlk : ct.lookup D with
    | none => simp [hlk] at hmem
    | some ci =>
      have hciMem : ci ∈ ct := List.mem_of_find?_eq_some hlk
      have hkeyBool : (ci.key == D) = true :=
        List.find?_some (p := fun x : ClassInfo => x.key == D) hlk
      have hkey : ci.key = D := beq_iff_eq.mp hkeyBool
      rw [← hkey]
      exact hAcyc ci hciMem

private theorem chain_length_lt {ct : ClassTable}
    (hAcyc : ∀ ci ∈ ct, ct.chainAcyclic ci.key = true)
    {D B : ClassKey} (hmem : B ∈ ct.chain D) (hne : B ≠ D) :
    (ct.chain B).length < (ct.chain D).length := by
  have hgoD : ClassTable.chainAcyclic.go ct ct.length [] D = true :=
    chainAcyclic_of_chain_mem hAcyc hmem
  obtain ⟨k, hk, seen', hgoB, hlen⟩ := chainAux_lt_of_go_true hgoD hmem hne
  have heqB : ct.chain B = chainAux ct k B :=
    chainAux_eq_of_go_true hgoB ct.length (Nat.le_of_lt hk)
  rw [heqB]
  exact hlen

/--
Antisymmetry of inheritance chains via strict chain length decrease.

$$`\dfrac{\forall C \in \mathcal{C},\ \mathrm{chainAcyclic}(C) \qquad B \in \mathrm{chain}(D) \qquad D \in \mathrm{chain}(B)}{B = D}\;\textsf{(Chain-Antisymm)}`

Proof. If $`B \neq D`, then acyclicity implies both
$`|\mathrm{chain}(B)| < |\mathrm{chain}(D)|` and
$`|\mathrm{chain}(D)| < |\mathrm{chain}(B)|`, a contradiction.
-/
theorem chain_antisymm {ct : ClassTable}
    (hAcyc : ∀ ci ∈ ct, ct.chainAcyclic ci.key = true)
    {B D : ClassKey} (hBD : B ∈ ct.chain D) (hDB : D ∈ ct.chain B) : B = D := by
  by_cases h : B = D
  · exact h
  · exfalso
    have h1 := chain_length_lt hAcyc hBD h
    have h2 := chain_length_lt hAcyc hDB (Ne.symm h)
    omega

/--
Completeness of the composite pointer type computation under chain acyclicity.

$$`\dfrac{\forall C \in \mathcal{C},\ \mathrm{chainAcyclic}(C) \qquad \mathrm{pos}, C? \vdash \tau_1 \sqcup \tau_2 = \tau_c}{\mathrm{compositePtr?}(\mathcal{C}, \mathrm{pos}, C?, \tau_1, \tau_2) = \mathsf{some}\,\tau_c}\;\textsf{(CompositePtr-Complete)}`

Proof. By case analysis on {name}`CoreCpp.Bare.Static.CompositePtr`. The cases
{lit}`Comp-Eq`, {lit}`Comp-Null-L` and {lit}`Comp-Null-R` hit their branch
directly. In {lit}`Comp-Derived-L` and {lit}`Comp-Derived-R`, if an earlier
branch fires (equality or the opposite inheritance direction), equality or
{name}`chain_antisymm` equates $`B` and $`D`, so the returned pointer type
still equals $`\tau_c`.
-/
theorem compositePtr?_complete {ct : ClassTable} {pos : DeclPos} {curCls : Option ClassKey}
    (hAcyc : ∀ ci ∈ ct, ct.chainAcyclic ci.key = true)
    {τ₁ τ₂ τc : Ty} (h : CompositePtr ct pos curCls τ₁ τ₂ τc) :
    compositePtr? ct pos curCls τ₁ τ₂ = some τc := by
  match h with
  | .eqPtr τ hv =>
    cases τ with
    | cls q as => simp [compositePtr?, hv]
    | int | bool | void | tparam _ | ptr _ | nullT => simp [compositePtr?, hv]
  | .nullLeft τ hv =>
    simp [compositePtr?, hv]
  | .nullRight τ hv =>
    simp [compositePtr?, hv]
  | .derivedLeft D B hmem hcomp =>
    cases D with | mk qD asD =>
    cases B with | mk qB asB =>
    simp only [ClassKey.toTy, compositePtr?]
    by_cases h1 : ((⟨qD, asD⟩ : ClassKey) == ⟨qB, asB⟩ && isValidTy ct (.cls qD asD)) = true
    · simp only [h1, ↓reduceIte]
      have hDB : (⟨qD, asD⟩ : ClassKey) = ⟨qB, asB⟩ :=
        beq_iff_eq.mp (Bool.and_eq_true_iff.mp h1).1
      cases hDB; rfl
    · simp only [Bool.not_eq_true] at h1
      simp only [h1, Bool.false_eq_true, ↓reduceIte]
      have h2 : ((ct.chain ⟨qD, asD⟩).contains ⟨qB, asB⟩ && ct.complete ⟨qD, asD⟩ pos curCls) = true := by
        simp [hcomp, hmem]
      simp only [h2, ↓reduceIte]
  | .derivedRight B D hmem hcomp =>
    cases B with | mk qB asB =>
    cases D with | mk qD asD =>
    simp only [ClassKey.toTy, compositePtr?]
    by_cases h1 : ((⟨qB, asB⟩ : ClassKey) == ⟨qD, asD⟩ && isValidTy ct (.cls qB asB)) = true
    · simp [h1]
    · simp only [Bool.not_eq_true] at h1
      simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : ((ct.chain ⟨qB, asB⟩).contains ⟨qD, asD⟩ && ct.complete ⟨qB, asB⟩ pos curCls) = true
      · simp only [h2, ↓reduceIte]
        have hDB : (⟨qD, asD⟩ : ClassKey) ∈ ct.chain ⟨qB, asB⟩ :=
          List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h2).1
        have heq : (⟨qB, asB⟩ : ClassKey) = ⟨qD, asD⟩ := chain_antisymm hAcyc hmem hDB
        cases heq; rfl
      · simp only [Bool.not_eq_true] at h2
        simp only [h2, Bool.false_eq_true, ↓reduceIte]
        have h3 : ((ct.chain ⟨qD, asD⟩).contains ⟨qB, asB⟩ && ct.complete ⟨qD, asD⟩ pos curCls) = true := by
          simp [hcomp, hmem]
        simp only [h3, ↓reduceIte]

/-! ## Completeness of overload resolution -/

/--
Completeness of global function overload resolution.

$$`\dfrac{\mathrm{fwdAgree}(\mathrm{fp}) \qquad \mathrm{viableFn}(F, f, \mathit{args}) = (\bar{\upsilon}, \tau)}{\mathrm{resolveFn}(\mathrm{fp}, \mathcal{C}, \mathrm{pos}, C?, f, \mathit{args}) = \mathsf{ok}\,(\bar{\upsilon}, \tau)}\;\textsf{(ResolveFn-Complete)}`

Proof. From $`\mathrm{viableFn}`, $`f \neq \mathtt{main}` and some global
declaration $`d_0` satisfies the filter predicate (by
{name}`argsAcceptBool_complete`), so the filtered candidate list is non empty
$`d \mathbin{::} \mathit{rest}`. By {name}`argsAcceptBool_sound` and uniqueness
of the viable signature, every element of $`d \mathbin{::} \mathit{rest}` has
parameter list $`\bar{\upsilon}`. By forward declaration return type agreement,
$`d` also has return type $`\tau`, so {name}`CoreCpp.Bare.Check.resolveFn`
returns $`\mathsf{ok}\,(\bar{\upsilon}, \tau)`.
-/
theorem resolveFn_complete {fp : FlatProgram} {ct : ClassTable} {pos : DeclPos}
    {curCls : Option ClassKey} {f : String} {args : List (Ty × ValCat)}
    {ps : List ParamTy} {ret : Ty}
    (hFwdAgree : ∀ f₁ ∈ fp.fns, ∀ f₂ ∈ fp.fns,
      f₁.name = f₂.name → f₁.params.map (·.pty) = f₂.params.map (·.pty) → f₁.ret = f₂.ret)
    (h : UniqueViableFn fp ct pos curCls f args ps ret) :
    resolveFn fp ct pos curCls f args = .ok (ps, ret) := by
  rcases h with ⟨⟨hneMain, d₀, hd₀Mem, hd₀Ns, hd₀Name, hd₀Pos, hps, hret⟩, hAcc, hUniq⟩
  unfold resolveFn
  have hMainFalse : (f == "main") = false := beq_false_of_ne hneMain
  simp only [hMainFalse, Bool.false_eq_true, ↓reduceIte]
  let pred : FlatFn → Bool := fun d =>
    d.ns == [] && d.name == f && d.pos ≤ pos &&
    argsAcceptBool ct pos curCls (d.params.map (·.pty)) args
  have hd₀Pred : pred d₀ = true := by
    simp [pred, hd₀Ns, hd₀Name, hd₀Pos, ← hps, argsAcceptBool_complete hAcc]
  have hd₀In : d₀ ∈ fp.fns.filter pred := List.mem_filter.mpr ⟨hd₀Mem, hd₀Pred⟩
  have hCandPs : ∀ d ∈ fp.fns.filter pred, d.params.map (·.pty) = ps := by
    intro d hd
    have ⟨hdMem, hdPred⟩ := List.mem_filter.mp hd
    simp only [pred, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hdPred
    rcases hdPred with ⟨⟨⟨hdNs, hdName⟩, hdPos⟩, hdAcc⟩
    exact hUniq (d.params.map (·.pty)) d.ret
      ⟨hneMain, d, hdMem, hdNs, hdName, hdPos, rfl, rfl⟩
      (argsAcceptBool_sound hdAcc)
  cases hCands : fp.fns.filter pred with
  | nil => rw [hCands] at hd₀In; cases hd₀In
  | cons d rest =>
    have hdIn : d ∈ fp.fns.filter pred := hCands ▸ List.mem_cons_self
    have hdPs : d.params.map (·.pty) = ps := hCandPs d hdIn
    have hAll : rest.all (fun d' => d'.params.map (·.pty) == ps) = true := by
      rw [List.all_eq_true]
      intro d' hd'
      have hd'In : d' ∈ fp.fns.filter pred := hCands ▸ List.mem_cons_of_mem _ hd'
      simp [hCandPs d' hd'In]
    have ⟨hdMem, hdPred⟩ := List.mem_filter.mp hdIn
    simp only [pred, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hdPred
    have hdName : d.name = f := hdPred.1.1.2
    have hdRet : d.ret = ret := by
      rw [hret]
      exact hFwdAgree d hdMem d₀ hd₀Mem (hdName.trans hd₀Name.symm) (hdPs.trans hps)
    simp only [hdPs, hdRet, hAll, ↓reduceIte]

private theorem filter_method_paramTys_nodup {ms : List MethodInfo} {nm : MethodName}
    (hnd : (ms.map fun m => (m.name, m.paramTys)).Nodup) :
    ((ms.filter (·.name == nm)).map (·.paramTys)).Nodup := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.filter_cons]
    cases hnm : (m.name == nm) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2
    | true =>
      have hnameEq : m.name = nm := beq_iff_eq.mp hnm
      simp only [↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      intro hmem
      obtain ⟨m', hm'Filt, hm'Ps⟩ := List.mem_map.mp hmem
      have ⟨hm'Mem, hm'Nm⟩ := List.mem_filter.mp hm'Filt
      have hm'Name : m'.name = nm := beq_iff_eq.mp hm'Nm
      apply hnd.1
      refine List.mem_map.mpr ⟨m', hm'Mem, ?_⟩
      ext <;> simp [hm'Name, hnameEq, hm'Ps]

private theorem memberLookup_methods_nodup {ct : ClassTable}
    (hMethodsNodup : ∀ ci ∈ ct, (ci.methods.map fun m => (m.name, m.paramTys)).Nodup)
    {κ S : ClassKey} {m : String} {ms : List MethodInfo}
    (h : ct.memberLookup κ m = some (.methods S ms)) :
    (ms.map (·.paramTys)).Nodup := by
  obtain ⟨k, _, hk⟩ := exists_of_findSome?_eq_some h
  cases hlk : ct.lookup k with
  | none => simp [hlk] at hk
  | some ci =>
    simp only [hlk] at hk
    cases hfld : ci.fields.find? (·.name == m) with
    | some f => simp [hfld] at hk
    | none =>
      simp only [hfld] at hk
      split at hk
      · cases hk
      · injection hk with hEq
        injection hEq with _ hms
        rw [← hms]
        exact filter_method_paramTys_nodup (hMethodsNodup ci (List.mem_of_find?_eq_some hlk))

private theorem opLookup_methods_nodup {ct : ClassTable}
    (hMethodsNodup : ∀ ci ∈ ct, (ci.methods.map fun m => (m.name, m.paramTys)).Nodup)
    {κ S : ClassKey} {op : MethodName} {ms : List MethodInfo}
    (h : ct.opLookup κ op = some (S, ms)) :
    (ms.map (·.paramTys)).Nodup := by
  obtain ⟨k, _, hk⟩ := exists_of_findSome?_eq_some h
  cases hlk : ct.lookup k with
  | none => simp [hlk] at hk
  | some ci =>
    simp only [hlk] at hk
    split at hk
    · cases hk
    · injection hk with hEq
      injection hEq with _ hms
      rw [← hms]
      exact filter_method_paramTys_nodup (hMethodsNodup ci (List.mem_of_find?_eq_some hlk))

/--
Completeness of method overload resolution within a class with unique method
signatures.

$$`\dfrac{\mathrm{Nodup}(\mathrm{map}(\mathrm{paramTys}, \mathit{ms})) \qquad \mathrm{viableMethod}(F, \mathit{ms}, \mathit{args}) = \mathit{md}}{\mathrm{resolveMethod}(\mathcal{C}, \mathrm{pos}, C?, S, \ell, \mathit{ms}, \mathit{args}) = \mathsf{ok}\,\mathit{md}}\;\textsf{(ResolveMethod-Complete)}`

Proof. Because $`\mathit{md} \in \mathit{ms}` is viable, it passes the filter
by {name}`argsAcceptBool_complete`, making the viable list non empty
$`\mathit{md}_0 \mathbin{::} \mathit{rest}`. Every element of the viable list
shares parameter list $`\mathrm{paramTys}(\mathit{md})` by
{name}`argsAcceptBool_sound` and uniqueness. Duplicate free parameter lists on
$`\mathit{ms}` then force $`\mathit{md}_0 = \mathit{md}`.
-/
theorem resolveMethod_complete {ct : ClassTable} {pos : DeclPos} {curCls : Option ClassKey}
    {owner : ClassKey} {label : String} {ms : List MethodInfo}
    {args : List (Ty × ValCat)} {md : MethodInfo}
    (hnd : (ms.map (·.paramTys)).Nodup)
    (h : UniqueViableMethod ct pos curCls ms args md) :
    resolveMethod ct pos curCls owner label ms args = .ok md := by
  rcases h with ⟨hmdMem, hAcc, hUniq⟩
  unfold resolveMethod
  let pred : MethodInfo → Bool := fun m => argsAcceptBool ct pos curCls m.paramTys args
  have hmdIn : md ∈ ms.filter pred :=
    List.mem_filter.mpr ⟨hmdMem, argsAcceptBool_complete hAcc⟩
  have hViablePs : ∀ m ∈ ms.filter pred, m.paramTys = md.paramTys := by
    intro m hm
    have ⟨hmMem, hmPred⟩ := List.mem_filter.mp hm
    exact hUniq m hmMem (argsAcceptBool_sound hmPred)
  cases hViable : ms.filter pred with
  | nil => rw [hViable] at hmdIn; cases hmdIn
  | cons md' rest =>
    have hmd'In : md' ∈ ms.filter pred := hViable ▸ List.mem_cons_self
    have hmd'Ps : md'.paramTys = md.paramTys := hViablePs md' hmd'In
    have hmd'Eq : md' = md :=
      eq_of_mem_of_map_nodup hnd (List.mem_filter.mp hmd'In).1 hmdMem hmd'Ps
    have hAll : rest.all (fun m => m.paramTys == md.paramTys) = true := by
      rw [List.all_eq_true]
      intro m hm
      have hmIn : m ∈ ms.filter pred := hViable ▸ List.mem_cons_of_mem _ hm
      simp [hViablePs m hmIn]
    simp only [hmd'Eq, hAll, ↓reduceIte]

/-! ## Completeness of {name}`CoreCpp.Bare.Check.checkWellFormed` -/

private theorem checkMethod_complete {ct : ClassTable} {ci : ClassInfo} {m : MethodInfo}
    (h : (m.params.map (·.name)).Nodup ∧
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
          ct.virt b m.name m.paramTys = true → m.ret = bm.ret)) :
    checkMethod ct ci m = .ok () := by
  rcases h with ⟨hParamsNd, hRetValid, hParamsValid, hOpRule, hOvrRule, hRetBase⟩
  unfold checkMethod
  have h1 : nodupBool (m.params.map (·.name)) = true := nodupBool_complete hParamsNd
  have h2 : validMethodRetBool ct m.ret = true := validMethodRetBool_complete hRetValid
  have h3 : (m.params.all fun pr => validParamTyBool ct pr.pty) = true := by
    rw [List.all_eq_true]
    intro pr hpr
    exact validParamTyBool_complete (hParamsValid pr hpr)
  have h4 : ((match m.name with | .ident _ => false | _ => true) &&
      !(m.params.length == 1 && !m.isVirtual && !m.isOverride)) = false := by
    cases hnm : m.name with
    | ident _ => rfl
    | op op =>
      have ⟨hlen, hnv, hno⟩ := hOpRule (by simp [hnm])
      simp [hlen, hnv, hno]
    | index =>
      have ⟨hlen, hnv, hno⟩ := hOpRule (by simp [hnm])
      simp [hlen, hnv, hno]
  have h5 : m.isOverride = true →
      ((ct.bases ci.key).any fun b =>
        ct.virt b m.name m.paramTys &&
        match ct.lookup b with
        | some bi => bi.methods.any fun bm => bm.name == m.name && bm.paramTys == m.paramTys
        | none => false) = true := by
    intro ho
    obtain ⟨b, hbMem, hbv, bi, hbiLk, bm, hbmMem, hbmNm, hbmPs⟩ := hOvrRule ho
    rw [List.any_eq_true]
    refine ⟨b, hbMem, ?_⟩
    simp only [hbv, hbiLk, Bool.true_and, List.any_eq_true]
    exact ⟨bm, hbmMem, by simp [hbmNm, hbmPs]⟩
  have h6 : ((ct.bases ci.key).all fun b =>
      match ct.lookup b with
      | none => true
      | some bi =>
        bi.methods.all fun bm =>
          !(bm.name == m.name && bm.paramTys == m.paramTys && ct.virt b m.name m.paramTys) ||
          m.ret == bm.ret) = true := by
    rw [List.all_eq_true]
    intro b hb
    cases hlk : ct.lookup b with
    | none => rfl
    | some bi =>
      rw [List.all_eq_true]
      intro bm hbm
      by_cases hcond : (bm.name == m.name && bm.paramTys == m.paramTys &&
          ct.virt b m.name m.paramTys) = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        have heq := hRetBase b hb bi hlk bm hbm hcond.1.1 hcond.1.2 hcond.2
        simp [heq]
      · simp only [Bool.not_eq_true] at hcond
        simp [hcond]
  simp only [h1, h2, h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [if_neg]
  · cases ho : m.isOverride with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [if_neg]
      intro hc; exact Bool.false_ne_true ((congrArg (!·) h6).symm.trans hc)
    | true =>
      have h5t := h5 ho
      simp only [↓reduceIte]
      rw [if_neg]
      · rw [if_neg]
        intro hc; exact Bool.false_ne_true ((congrArg (!·) h6).symm.trans hc)
      · intro hc; exact Bool.false_ne_true ((congrArg (!·) h5t).symm.trans hc)
  · intro hc; exact Bool.false_ne_true (h4.symm.trans hc)

private theorem checkMethods_complete {ct : ClassTable} {ci : ClassInfo} {ms : List MethodInfo}
    (h : ∀ m ∈ ms,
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
          ct.virt b m.name m.paramTys = true → m.ret = bm.ret)) :
    checkMethods ct ci ms = .ok () := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [checkMethods, checkMethod_complete (h m List.mem_cons_self), except_bind_ok]
    exact ih fun m' hm' => h m' (List.mem_cons_of_mem _ hm')

private theorem checkClassInfo_complete {ct : ClassTable} {ci : ClassInfo}
    (h : (ci.fields.map (·.name)).Nodup ∧
      (∀ f ∈ ci.fields, ∀ m ∈ ci.methods, m.name ≠ .ident f.name) ∧
      (ci.methods.map fun m => (m.name, m.paramTys)).Nodup ∧
      (∀ f ∈ ci.fields, isValidValueTy ct f.ty = true) ∧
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
      (∀ c, ci.ctor = some c →
        (c.params.map (·.name)).Nodup ∧ ∀ pr ∈ c.params, validParamTy ct pr.pty) ∧
      ct.chainAcyclic ci.key = true ∧
      (∀ b, ci.base = some b →
        ct.complete b ci.pos none = true ∧
        (∃ bc, ct.effectiveCtor b = some bc ∧ bc.params = [] ∧ bc.vis = .pub) ∧
        (∃ bd, ct.effectiveDtor b = some bd ∧ bd.vis = .pub)) ∧
      (∀ f ∈ ci.fields, ∀ b ∈ ct.bases ci.key, ∀ bi, ct.lookup b = some bi →
        ∀ bf ∈ bi.fields, bf.name ≠ f.name)) :
    checkClassInfo ct ci = .ok () := by
  rcases h with ⟨hFldNd, hFldMeth, hMethNd, hFldVal, hMeths, hCtor, hAcyc, hBase, hShadow⟩
  unfold checkClassInfo
  have h1 : nodupBool (ci.fields.map (·.name)) = true := nodupBool_complete hFldNd
  have h2 : (ci.fields.all fun f => ci.methods.all fun m => m.name != .ident f.name) = true := by
    rw [List.all_eq_true]
    intro f hf
    rw [List.all_eq_true]
    intro m hm
    exact bne_iff_ne.mpr (hFldMeth f hf m hm)
  have h3 : nodupBool (ci.methods.map fun m => (m.name, m.paramTys)) = true :=
    nodupBool_complete hMethNd
  have h4 : (ci.fields.all fun f => isValidValueTy ct f.ty) = true := by
    rw [List.all_eq_true]
    exact hFldVal
  have h5 : checkMethods ct ci ci.methods = .ok () := checkMethods_complete hMeths
  have hNoShadow : (ci.fields.all fun f =>
      (ct.bases ci.key).all fun b =>
        match ct.lookup b with
        | none => true
        | some bi => bi.fields.all fun bf => bf.name != f.name) = true := by
    rw [List.all_eq_true]
    intro f hf
    rw [List.all_eq_true]
    intro b hb
    cases hlk : ct.lookup b with
    | none => rfl
    | some bi =>
      rw [List.all_eq_true]
      intro bf hbf
      exact bne_iff_ne.mpr (hShadow f hf b hb bi hlk bf hbf)
  simp only [h1, h2, h3, h4, h5, hAcyc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    except_bind_ok]
  cases hc : ci.ctor with
  | none =>
    cases hb : ci.base with
    | none =>
      rw [if_neg]
      intro hneg; exact Bool.false_ne_true ((congrArg (!·) hNoShadow).symm.trans hneg)
    | some b =>
      obtain ⟨hComp, ⟨bc, hbc, hbcP, hbcV⟩, ⟨bd, hbd, hbdV⟩⟩ := hBase b hb
      simp only [hComp, hbc, hbcP, hbcV, hbd, hbdV, Bool.not_true, Bool.false_eq_true,
        Bool.and_self, beq_self_eq_true, bne_self_eq_false, ↓reduceIte]
      rw [if_neg]
      intro hneg; exact Bool.false_ne_true ((congrArg (!·) hNoShadow).symm.trans hneg)
  | some c =>
    have ⟨hcNd, hcParams⟩ := hCtor c hc
    have hcp : (c.params.all fun pr => validParamTyBool ct pr.pty) = true := by
      rw [List.all_eq_true]
      intro pr hpr
      exact validParamTyBool_complete (hcParams pr hpr)
    simp only [nodupBool_complete hcNd, hcp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hb : ci.base with
    | none =>
      rw [if_neg]
      intro hneg; exact Bool.false_ne_true ((congrArg (!·) hNoShadow).symm.trans hneg)
    | some b =>
      obtain ⟨hComp, ⟨bc, hbc, hbcP, hbcV⟩, ⟨bd, hbd, hbdV⟩⟩ := hBase b hb
      simp only [hComp, hbc, hbcP, hbcV, hbd, hbdV, Bool.not_true, Bool.false_eq_true,
        Bool.and_self, beq_self_eq_true, bne_self_eq_false, ↓reduceIte]
      rw [if_neg]
      intro hneg; exact Bool.false_ne_true ((congrArg (!·) hNoShadow).symm.trans hneg)

private theorem checkClassInfoList_complete {ct : ClassTable} {cis : List ClassInfo}
    (h : ∀ ci ∈ cis,
      (ci.fields.map (·.name)).Nodup ∧
      (∀ f ∈ ci.fields, ∀ m ∈ ci.methods, m.name ≠ .ident f.name) ∧
      (ci.methods.map fun m => (m.name, m.paramTys)).Nodup ∧
      (∀ f ∈ ci.fields, isValidValueTy ct f.ty = true) ∧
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
      (∀ c, ci.ctor = some c →
        (c.params.map (·.name)).Nodup ∧ ∀ pr ∈ c.params, validParamTy ct pr.pty) ∧
      ct.chainAcyclic ci.key = true ∧
      (∀ b, ci.base = some b →
        ct.complete b ci.pos none = true ∧
        (∃ bc, ct.effectiveCtor b = some bc ∧ bc.params = [] ∧ bc.vis = .pub) ∧
        (∃ bd, ct.effectiveDtor b = some bd ∧ bd.vis = .pub)) ∧
      (∀ f ∈ ci.fields, ∀ b ∈ ct.bases ci.key, ∀ bi, ct.lookup b = some bi →
        ∀ bf ∈ bi.fields, bf.name ≠ f.name)) :
    checkClassInfoList ct cis = .ok () := by
  induction cis with
  | nil => rfl
  | cons ci rest ih =>
    simp only [checkClassInfoList, checkClassInfo_complete (h ci List.mem_cons_self), except_bind_ok]
    exact ih fun ci' hci' => h ci' (List.mem_cons_of_mem _ hci')

/--
Completeness of declaration well formedness checking.

$$`\dfrac{\mathrm{wf}(P, I, \mathcal{C}, \Phi)}{\mathrm{checkWellFormed}(P, I, \mathcal{C}, \Phi) = \mathsf{ok}\,()}\;\textsf{(WellFormed-Complete)}`

Proof. Unfold {name}`CoreCpp.Bare.Check.checkWellFormed`. Each of the thirteen
propositional fields of {name}`CoreCpp.Bare.Static.WellFormed` reflects into
$`\mathsf{true}` on its corresponding Boolean guard via
{name}`nodupBool_complete`, {name}`validFnRetBool_complete`,
{name}`validParamTyBool_complete`, {name}`ctorDtorNamesMatchBool_complete` and
completeness of per class checking, causing every error guard to be skipped.
-/
theorem checkWellFormed_complete {p : Program} {insts : List ClassKey}
    {ct : ClassTable} {φ : FunTable}
    (hwf : WellFormed p insts ct φ) :
    checkWellFormed p insts ct φ = .ok () := by
  unfold checkWellFormed
  have h1 : ((flattenProgram p).fns.all fun f => f.ns == []) = true := by
    rw [List.all_eq_true]
    intro f hf; exact beq_iff_eq.mpr (hwf.fnsGlobal f hf)
  have h2 : nodupBool ((flattenProgram p).clsDefs.map (·.qn) ++ (flattenProgram p).tmplDefs.map (·.qn)) = true :=
    nodupBool_complete hwf.uniqueClassNames
  have h3 : (((flattenProgram p).clsFwds.map (·.qn) ++ (flattenProgram p).clsDefs.map (·.qn) ++ (flattenProgram p).tmplDefs.map (·.qn)).all
      fun qn => !(flattenProgram p).namespaces.contains qn) = true := by
    rw [List.all_eq_true]
    intro qn hqn
    rw [Bool.not_eq_true']
    cases hc : (flattenProgram p).namespaces.contains qn with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp hc) (hwf.noClassNamespaceClash qn hqn)
  have h4 : ((flattenProgram p).fns.all fun f => !(flattenProgram p).namespaces.contains ⟨[], f.name⟩) = true := by
    rw [List.all_eq_true]
    intro f hf
    rw [Bool.not_eq_true']
    cases hc : (flattenProgram p).namespaces.contains ⟨[], f.name⟩ with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp hc) (hwf.noNamespaceFnClash f hf)
  have h5 : ((flattenProgram p).clsFwds.all fun fwd => (flattenProgram p).clsDefs.any fun d => d.qn == fwd.qn) = true := by
    rw [List.all_eq_true]
    intro fwd hfwd
    obtain ⟨d, hd, hqn⟩ := hwf.fwdClassesDefined fwd hfwd
    rw [List.any_eq_true]
    exact ⟨d, hd, beq_iff_eq.mpr hqn⟩
  have h6a : ((flattenProgram p).fns.all fun f =>
      !f.body.isNone ||
      (flattenProgram p).fns.any fun d => d.body.isSome && d.name == f.name &&
        d.params.map (·.pty) == f.params.map (·.pty) && d.ret == f.ret) = true := by
    rw [List.all_eq_true]
    intro f hf
    cases hbn : f.body.isNone with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_or, List.any_eq_true]
      obtain ⟨d, hd, hds, hdn, hdp, hdr⟩ := hwf.fwdFnsConsistent.1 f hf hbn
      exact ⟨d, hd, by simp [hds, hdn, hdp, hdr]⟩
  have h6b : ((flattenProgram p).fns.all fun f₁ => (flattenProgram p).fns.all fun f₂ =>
      !(f₁.name == f₂.name && f₁.params.map (·.pty) == f₂.params.map (·.pty)) ||
      f₁.ret == f₂.ret) = true := by
    rw [List.all_eq_true]
    intro f₁ hf₁
    rw [List.all_eq_true]
    intro f₂ hf₂
    by_cases hcond : (f₁.name == f₂.name && f₁.params.map (·.pty) == f₂.params.map (·.pty)) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      simp [hwf.fwdFnsConsistent.2 f₁ hf₁ f₂ hf₂ hcond.1 hcond.2]
    · simp only [Bool.not_eq_true] at hcond
      simp [hcond]
  have h7 : nodupBool (((flattenProgram p).fns.filter (·.body.isSome)).map fun f =>
      Sig.fn f.name (f.params.map (·.pty))) = true :=
    nodupBool_complete hwf.uniqueFnDefs
  obtain ⟨eMain, hMainLk, hMainRet⟩ := hwf.mainWellFormed.1
  have h8b : ((flattenProgram p).fns.all fun f =>
      f.name != "main" || (f.params == [] && f.ret == .int)) = true := by
    rw [List.all_eq_true]
    intro f hf
    by_cases hm : f.name = "main"
    · have ⟨hp, hr⟩ := hwf.mainWellFormed.2 f hf hm
      simp [hp, hr]
    · simp [bne_iff_ne.mpr hm]
  have h9 : ((flattenProgram p).fns.all fun f =>
      nodupBool (f.params.map (·.name)) &&
      validFnRetBool ct f.ret &&
      isDeclaredAt (flattenProgram p) f.pos f.ret &&
      f.params.all fun pr => validParamTyBool ct pr.pty && isDeclaredAt (flattenProgram p) f.pos pr.pty.ty) = true := by
    rw [List.all_eq_true]
    intro f hf
    obtain ⟨hnd, hret, hdecl, hparams⟩ := hwf.fnsTypesValid f hf
    have hp : (f.params.all fun pr =>
        validParamTyBool ct pr.pty && isDeclaredAt (flattenProgram p) f.pos pr.pty.ty) = true := by
      rw [List.all_eq_true]
      intro pr hpr
      have ⟨hv, hd⟩ := hparams pr hpr
      simp only [validParamTyBool_complete hv, hd, Bool.and_self]
    simp only [nodupBool_complete hnd, validFnRetBool_complete hret, hdecl, hp, Bool.and_self]
  have h10a : ((flattenProgram p).clsDefs.all fun c =>
      countCtors c.members ≤ 1 && countDtors c.members ≤ 1 &&
      ctorDtorNamesMatchBool c.qn.name c.members &&
      c.types.all fun τ => isDeclaredAt (flattenProgram p) c.pos τ) = true := by
    rw [List.all_eq_true]
    intro c hc
    obtain ⟨hct, hdt, hnm, htys⟩ := hwf.rawClassesValid.1 c hc
    have hts : (c.types.all fun τ => isDeclaredAt (flattenProgram p) c.pos τ) = true := by
      rw [List.all_eq_true]; exact htys
    simp only [decide_eq_true hct, decide_eq_true hdt, ctorDtorNamesMatchBool_complete hnm, hts,
      Bool.and_self]
  have h10b : ((flattenProgram p).tmplDefs.all fun t =>
      nodupBool t.tparams && !t.tparams.contains t.qn.name &&
      countCtors t.members ≤ 1 && countDtors t.members ≤ 1 &&
      ctorDtorNamesMatchBool t.qn.name t.members &&
      t.types.all fun τ => isDeclaredAt (flattenProgram p) t.pos τ) = true := by
    rw [List.all_eq_true]
    intro t ht
    obtain ⟨hnd, hnotIn, hct, hdt, hnm, htys⟩ := hwf.rawClassesValid.2 t ht
    have hnc : t.tparams.contains t.qn.name = false := by
      cases hc : t.tparams.contains t.qn.name with
      | false => rfl
      | true => exact absurd (List.contains_iff_mem.mp hc) hnotIn
    have hts : (t.types.all fun τ => isDeclaredAt (flattenProgram p) t.pos τ) = true := by
      rw [List.all_eq_true]; exact htys
    simp only [nodupBool_complete hnd, hnc, Bool.not_false, decide_eq_true hct, decide_eq_true hdt,
      ctorDtorNamesMatchBool_complete hnm, hts, Bool.and_self]
  have h11 : ((flattenProgram p).tmplDefs.all fun t => insts.any fun s => s.qn == t.qn) = true := by
    rw [List.all_eq_true]
    intro t ht
    obtain ⟨s, hs, hqn⟩ := hwf.noUnusedTemplates t ht
    rw [List.any_eq_true]
    exact ⟨s, hs, beq_iff_eq.mpr hqn⟩
  have h12 : (insts.all fun s => s.targs.all fun τ => isValidTy ct τ) = true := by
    rw [List.all_eq_true]
    intro s hs
    rw [List.all_eq_true]
    exact hwf.instArgsNoVoid s hs
  have h13 : checkClassInfoList ct ct = .ok () := checkClassInfoList_complete hwf.classesValid
  simp only [h1, h2, h3, h4, h5, h6a, h6b, h7, hMainLk, hMainRet, beq_self_eq_true, h8b, h9,
    h10a, h10b, h11, h12, h13, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

/-! ## Completeness of expression checking -/

mutual

/--
Completeness of executable expression checking, preserving AST labels and
agreement with $`\Delta`.

$$`\dfrac{\begin{array}{c} \forall C \in \mathcal{C},\ \mathrm{chainAcyclic}(C) \qquad \mathrm{fwdAgree}(\mathrm{fp}) \qquad \mathrm{methodsNodup}(\mathcal{C}) \\ \Gamma \vdash_{\Delta, F} e : \tau, k \end{array}}{\exists m,\ \mathrm{checkExpr}(\mathrm{fp}, \mathcal{C}, F, \Gamma, e) = \mathsf{ok}\,(\tau, k, m) \land \mathrm{map}(\pi_1, m) = \mathrm{map}((F, \cdot), \mathrm{labels}(e)) \land \forall (key, r) \in m,\ \Delta(key) = \mathsf{some}\,r}\;\textsf{(CheckExpr-Complete)}`

Proof. By mutual structural induction on the derivation of
$`\Gamma \vdash_{\Delta, F} e : \tau, k` with {lit}`checkExprs_complete`. At
each rule of {name}`CoreCpp.Bare.Static.HasType`, apply the induction
hypotheses to subexpressions, reflect auxiliary premises using
{name}`convertsBool_complete`, {name}`compositePtr?_complete`,
{name}`argsAcceptBool_complete`, {name}`accessibleBool_complete`,
{name}`resolveFn_complete` and {name}`resolveMethod_complete`, and verify that
the emitted {lit}`DeltaMap` has keys $`\mathrm{map}((F, \cdot), \mathrm{labels}(e))`
and agrees with $`\Delta` at every entry (including the root label $`(F, \iota)`
from the rule's resolution premise).
-/
theorem checkExpr_complete {fp : FlatProgram} {ct : ClassTable} {Δ : Delta} {entry : FunEntry}
    (hAcyc : ∀ ci ∈ ct, ct.chainAcyclic ci.key = true)
    (hFwdAgree : ∀ f₁ ∈ fp.fns, ∀ f₂ ∈ fp.fns,
      f₁.name = f₂.name → f₁.params.map (·.pty) = f₂.params.map (·.pty) → f₁.ret = f₂.ret)
    (hMethodsNodup : ∀ ci ∈ ct, (ci.methods.map fun m => (m.name, m.paramTys)).Nodup)
    {Γ : TyEnv} {e : Expr} {τ : Ty} {k : ValCat}
    (h : HasType fp ct Δ entry Γ e τ k) :
    ∃ m, checkExpr fp ct entry Γ e = .ok (τ, k, m) ∧
      m.map Prod.fst = e.labels.map (entry.sig, ·) ∧
      ∀ x ∈ m, Δ x.1 = some x.2 := by
  match h with
  | .tIntLit _ z hz =>
    exact ⟨[], by simp [checkExpr, hz], rfl, fun _ hx => nomatch hx⟩
  | .tBoolLit _ b =>
    exact ⟨[], rfl, rfl, fun _ hx => nomatch hx⟩
  | .tNullptr _ =>
    exact ⟨[], rfl, rfl, fun _ hx => nomatch hx⟩
  | .tVar _ x τ hlk =>
    exact ⟨[], by simp [checkExpr, hlk], rfl, fun _ hx => nomatch hx⟩
  | .tThis _ C hown =>
    exact ⟨[], by simp [checkExpr, hown], rfl, fun _ hx => nomatch hx⟩
  | .tNeg _ e k he =>
    obtain ⟨m, hchk, hlbl, hag⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup he
    exact ⟨m, by simp [checkExpr, hchk], hlbl, hag⟩
  | .tNot _ e k he =>
    obtain ⟨m, hchk, hlbl, hag⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup he
    exact ⟨m, by simp [checkExpr, hchk], hlbl, hag⟩
  | .tDeref _ e τ k he hv =>
    obtain ⟨m, hchk, hlbl, hag⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup he
    exact ⟨m, by simp [checkExpr, hchk, hv], hlbl, hag⟩
  | .tField _ e κ S k g fi he hcomp hlk hacc =>
    obtain ⟨m, hchk, hlbl, hag⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup he
    refine ⟨m, ?_, hlbl, hag⟩
    cases κ
    simp [checkExpr, hchk, ClassKey.toTy, hcomp, hlk, accessibleBool_complete hacc]
  | .tBinOpArith _ op e₁ e₂ k₁ k₂ ι harith h₁ h₂ hΔ =>
    obtain ⟨m₁, hchk₁, hlbl₁, hag₁⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup h₁
    obtain ⟨m₂, hchk₂, hlbl₂, hag₂⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup h₂
    refine ⟨((entry.sig, ι), .builtinOp op) :: m₁ ++ m₂, ?_, ?_, ?_⟩
    · simp [checkExpr, hchk₁, hchk₂, harith]
    · simp [Expr.labels, hlbl₁, hlbl₂]
    · intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with (rfl | hx₁) | hx₂
      · exact hΔ
      · exact hag₁ x hx₁
      · exact hag₂ x hx₂
  | .tBinOpRel _ op e₁ e₂ k₁ k₂ ι hrel h₁ h₂ hΔ =>
    obtain ⟨m₁, hchk₁, hlbl₁, hag₁⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup h₁
    obtain ⟨m₂, hchk₂, hlbl₂, hag₂⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup h₂
    have hnotArith : BinOp.isArith op = false := by cases op <;> simp_all [BinOp.isRel, BinOp.isArith]
    refine ⟨((entry.sig, ι), .builtinOp op) :: m₁ ++ m₂, ?_, ?_, ?_⟩
    · simp [checkExpr, hchk₁, hchk₂, hnotArith, hrel]
    · simp [Expr.labels, hlbl₁, hlbl₂]
    · intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with (rfl | hx₁) | hx₂
      · exact hΔ
      · exact hag₁ x hx₁
      · exact hag₂ x hx₂
  | .tBinOpEqBasic _ op e₁ e₂ τ k₁ k₂ ι heq hbasic h₁ h₂ hΔ =>
    obtain ⟨m₁, hchk₁, hlbl₁, hag₁⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup h₁
    obtain ⟨m₂, hchk₂, hlbl₂, hag₂⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup h₂
    have hnotArith : BinOp.isArith op = false := by cases op <;> simp_all [BinOp.isEq, BinOp.isArith]
    have hnotRel : BinOp.isRel op = false := by cases op <;> simp_all [BinOp.isEq, BinOp.isRel]
    refine ⟨((entry.sig, ι), .builtinOp op) :: m₁ ++ m₂, ?_, ?_, ?_⟩
    · rcases hbasic with rfl | rfl | rfl <;>
        simp [checkExpr, hchk₁, hchk₂, hnotArith, hnotRel, heq]
    · simp [Expr.labels, hlbl₁, hlbl₂]
    · intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with (rfl | hx₁) | hx₂
      · exact hΔ
      · exact hag₁ x hx₁
      · exact hag₂ x hx₂
  | .tBinOpEqPtr _ op e₁ e₂ τ₁ τ₂ τc k₁ k₂ ι heq h₁ h₂ hcomp hΔ =>
    obtain ⟨m₁, hchk₁, hlbl₁, hag₁⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup h₁
    obtain ⟨m₂, hchk₂, hlbl₂, hag₂⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup h₂
    have hnotArith : BinOp.isArith op = false := by cases op <;> simp_all [BinOp.isEq, BinOp.isArith]
    have hnotRel : BinOp.isRel op = false := by cases op <;> simp_all [BinOp.isEq, BinOp.isRel]
    have hcp := compositePtr?_complete hAcyc hcomp
    have hnotCls : ∀ q as, τ₁ ≠ .cls q as := by
      cases hcomp <;> simp [ClassKey.toTy]
    refine ⟨((entry.sig, ι), .builtinOp op) :: m₁ ++ m₂, ?_, ?_, ?_⟩
    · cases τ₁ with
      | cls q as => exact absurd rfl (hnotCls q as)
      | int | bool | void | tparam _ | ptr _ | nullT =>
        simp only [checkExpr, hchk₁, hchk₂, except_bind_ok,
          hnotArith, hnotRel, heq, Bool.false_eq_true, ↓reduceIte]
        split
        · rfl
        · simp [hcp]
    · simp [Expr.labels, hlbl₁, hlbl₂]
    · intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with (rfl | hx₁) | hx₂
      · exact hΔ
      · exact hag₁ x hx₁
      · exact hag₂ x hx₂
  | .tBinOpMember _ op e₁ e₂ κ S k₁ k₂ τ₂ ms md ι h₁ hcomp h₂ hlk huniq hacc hΔ =>
    obtain ⟨m₁, hchk₁, hlbl₁, hag₁⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup h₁
    obtain ⟨m₂, hchk₂, hlbl₂, hag₂⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup h₂
    have hnd := opLookup_methods_nodup hMethodsNodup hlk
    have hres := resolveMethod_complete (owner := S) (label := s!"operator{Pretty.printBinOp op}") hnd huniq
    refine ⟨((entry.sig, ι), .opMember (.method S (.op op) md.paramTys)) :: m₁ ++ m₂, ?_, ?_, ?_⟩
    · cases κ
      simp [checkExpr, hchk₁, hchk₂, ClassKey.toTy, hcomp, hlk, hres, accessibleBool_complete hacc]
    · simp [Expr.labels, hlbl₁, hlbl₂]
    · intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with (rfl | hx₁) | hx₂
      · exact hΔ
      · exact hag₁ x hx₁
      · exact hag₂ x hx₂
  | .tAnd _ e₁ e₂ k₁ k₂ h₁ h₂ =>
    obtain ⟨m₁, hchk₁, hlbl₁, hag₁⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup h₁
    obtain ⟨m₂, hchk₂, hlbl₂, hag₂⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup h₂
    refine ⟨m₁ ++ m₂, by simp [checkExpr, hchk₁, hchk₂], by simp [Expr.labels, hlbl₁, hlbl₂], ?_⟩
    intro x hx
    rcases List.mem_append.mp hx with hx₁ | hx₂
    · exact hag₁ x hx₁
    · exact hag₂ x hx₂
  | .tOr _ e₁ e₂ k₁ k₂ h₁ h₂ =>
    obtain ⟨m₁, hchk₁, hlbl₁, hag₁⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup h₁
    obtain ⟨m₂, hchk₂, hlbl₂, hag₂⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup h₂
    refine ⟨m₁ ++ m₂, by simp [checkExpr, hchk₁, hchk₂], by simp [Expr.labels, hlbl₁, hlbl₂], ?_⟩
    intro x hx
    rcases List.mem_append.mp hx with hx₁ | hx₂
    · exact hag₁ x hx₁
    · exact hag₂ x hx₂
  | .tCondVoid _ e₁ e₂ e₃ k₁ k₂ k₃ ι h₁ h₂ h₃ hΔ =>
    obtain ⟨m₁, hchk₁, hlbl₁, hag₁⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup h₁
    obtain ⟨m₂, hchk₂, hlbl₂, hag₂⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup h₂
    obtain ⟨m₃, hchk₃, hlbl₃, hag₃⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup h₃
    refine ⟨((entry.sig, ι), .condCat .pr) :: (m₁ ++ m₂ ++ m₃), ?_, ?_, ?_⟩
    · simp [checkExpr, hchk₁, hchk₂, hchk₃]
    · simp [Expr.labels, hlbl₁, hlbl₂, hlbl₃]
    · intro x hx
      simp only [List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | (hx₁ | hx₂) | hx₃
      · exact hΔ
      · exact hag₁ x hx₁
      · exact hag₂ x hx₂
      · exact hag₃ x hx₃
  | .tCondLval _ e₁ e₂ e₃ τ k₁ ι h₁ h₂ h₃ hne hΔ =>
    obtain ⟨m₁, hchk₁, hlbl₁, hag₁⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup h₁
    obtain ⟨m₂, hchk₂, hlbl₂, hag₂⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup h₂
    obtain ⟨m₃, hchk₃, hlbl₃, hag₃⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup h₃
    refine ⟨((entry.sig, ι), .condCat .lv) :: (m₁ ++ m₂ ++ m₃), ?_, ?_, ?_⟩
    · simp [checkExpr, hchk₁, hchk₂, hchk₃, hne]
    · simp [Expr.labels, hlbl₁, hlbl₂, hlbl₃]
    · intro x hx
      simp only [List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | (hx₁ | hx₂) | hx₃
      · exact hΔ
      · exact hag₁ x hx₁
      · exact hag₂ x hx₂
      · exact hag₃ x hx₃
  | .tCondPrBasic _ e₁ e₂ e₃ τ k₁ k₂ k₃ ι h₁ h₂ h₃ hbasic hnotLv hΔ =>
    obtain ⟨m₁, hchk₁, hlbl₁, hag₁⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup h₁
    obtain ⟨m₂, hchk₂, hlbl₂, hag₂⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup h₂
    obtain ⟨m₃, hchk₃, hlbl₃, hag₃⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup h₃
    refine ⟨((entry.sig, ι), .condCat .pr) :: (m₁ ++ m₂ ++ m₃), ?_, ?_, ?_⟩
    · rcases hbasic with rfl | rfl | rfl <;>
        cases k₂ <;> cases k₃ <;> simp_all [checkExpr]
    · simp [Expr.labels, hlbl₁, hlbl₂, hlbl₃]
    · intro x hx
      simp only [List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | (hx₁ | hx₂) | hx₃
      · exact hΔ
      · exact hag₁ x hx₁
      · exact hag₂ x hx₂
      · exact hag₃ x hx₃
  | .tCondPrPtr _ e₁ e₂ e₃ τ₂ τ₃ τc k₁ k₂ k₃ ι h₁ h₂ h₃ hcomp hnotLv hΔ =>
    obtain ⟨m₁, hchk₁, hlbl₁, hag₁⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup h₁
    obtain ⟨m₂, hchk₂, hlbl₂, hag₂⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup h₂
    obtain ⟨m₃, hchk₃, hlbl₃, hag₃⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup h₃
    have hcp := compositePtr?_complete hAcyc hcomp
    have hnotVoid : (τ₂ == .void && τ₃ == .void) = false := by
      cases hcomp <;> simp [ClassKey.toTy]
    have hnotLvalBranch : (τ₂ == τ₃ && k₂ == .lv && k₃ == .lv && τ₂ != .void) = false := by
      cases hEq : (τ₂ == τ₃) with
      | false => simp
      | true =>
        cases hk2 : (k₂ == .lv) with
        | false => simp
        | true =>
          cases hk3 : (k₃ == .lv) with
          | false => simp
          | true =>
            exfalso
            exact hnotLv ⟨beq_iff_eq.mp hEq, beq_iff_eq.mp hk2, beq_iff_eq.mp hk3⟩
    have hnotBasicBranch : ((τ₂ == .int || τ₂ == .bool || τ₂ == .nullT) && τ₂ == τ₃) = false := by
      cases hcomp <;> simp [ClassKey.toTy]
    refine ⟨((entry.sig, ι), .condCat .pr) :: (m₁ ++ m₂ ++ m₃), ?_, ?_, ?_⟩
    · simp only [checkExpr, hchk₁, hchk₂, hchk₃, except_bind_ok, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, hnotVoid, hnotLvalBranch, hnotBasicBranch, hcp]
    · simp [Expr.labels, hlbl₁, hlbl₂, hlbl₃]
    · intro x hx
      simp only [List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | (hx₁ | hx₂) | hx₃
      · exact hΔ
      · exact hag₁ x hx₁
      · exact hag₂ x hx₂
      · exact hag₃ x hx₃
  | .tCall _ f es args ps ret ι hes huniq hΔ =>
    obtain ⟨mArgs, hchk, hlbl, hag⟩ := checkExprs_complete hAcyc hFwdAgree hMethodsNodup hes
    have hres := resolveFn_complete hFwdAgree huniq
    refine ⟨((entry.sig, ι), .fnCall (.fn f ps)) :: mArgs, ?_, ?_, ?_⟩
    · simp [checkExpr, hchk, hres]
    · simp [Expr.labels, hlbl]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hΔ
      · exact hag x hx'
  | .tMethodCall _ e κ S k m es args ms md ι he hcomp hes hlk huniq hacc hΔ =>
    obtain ⟨mRecv, hchkR, hlblR, hagR⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup he
    obtain ⟨mArgs, hchkA, hlblA, hagA⟩ := checkExprs_complete hAcyc hFwdAgree hMethodsNodup hes
    have hnd := memberLookup_methods_nodup hMethodsNodup hlk
    have hres := resolveMethod_complete (owner := S) (label := m) hnd huniq
    let r := if ct.virt S (.ident m) md.paramTys
      then Res.methodVirtual (.method S (.ident m) md.paramTys)
      else Res.methodStatic (.method S (.ident m) md.paramTys)
    refine ⟨((entry.sig, ι), r) :: mRecv ++ mArgs, ?_, ?_, ?_⟩
    · cases κ
      simp [checkExpr, hchkR, hchkA, ClassKey.toTy, hcomp, hlk, hres,
        accessibleBool_complete hacc, r]
    · simp [Expr.labels, hlblR, hlblA]
    · intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with (rfl | hx₁) | hx₂
      · exact hΔ
      · exact hagR x hx₁
      · exact hagA x hx₂
  | .tIndexBuiltin _ e₁ e₂ τ k₁ k₂ ι h₁ hv h₂ hΔ =>
    obtain ⟨m₁, hchk₁, hlbl₁, hag₁⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup h₁
    obtain ⟨m₂, hchk₂, hlbl₂, hag₂⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup h₂
    refine ⟨((entry.sig, ι), .builtinSub) :: m₁ ++ m₂, ?_, ?_, ?_⟩
    · simp [checkExpr, hchk₁, hchk₂, hv]
    · simp [Expr.labels, hlbl₁, hlbl₂]
    · intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with (rfl | hx₁) | hx₂
      · exact hΔ
      · exact hag₁ x hx₁
      · exact hag₂ x hx₂
  | .tIndexMember _ e₁ e₂ κ S k₁ k₂ τ₂ ms md ι h₁ hcomp h₂ hlk huniq hacc hΔ =>
    obtain ⟨m₁, hchk₁, hlbl₁, hag₁⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup h₁
    obtain ⟨m₂, hchk₂, hlbl₂, hag₂⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup h₂
    have hnd := opLookup_methods_nodup hMethodsNodup hlk
    have hres := resolveMethod_complete (owner := S) (label := "operator[]") hnd huniq
    refine ⟨((entry.sig, ι), .subMember (.method S .index md.paramTys)) :: m₁ ++ m₂, ?_, ?_, ?_⟩
    · cases κ
      simp [checkExpr, hchk₁, hchk₂, ClassKey.toTy, hcomp, hlk, hres, accessibleBool_complete hacc]
    · simp [Expr.labels, hlbl₁, hlbl₂]
    · intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with (rfl | hx₁) | hx₂
      · exact hΔ
      · exact hag₁ x hx₁
      · exact hag₂ x hx₂
  | .tNewObj _ τ κ ctor es args ι hdecl hsub hcomp hctor hacc hes hargs hΔ =>
    obtain ⟨mArgs, hchkA, hlblA, hagA⟩ := checkExprs_complete hAcyc hFwdAgree hMethodsNodup hes
    refine ⟨((entry.sig, ι), .newObj κ) :: mArgs, ?_, ?_, ?_⟩
    · cases κ
      simp [checkExpr, hdecl, hsub, ClassKey.toTy, hcomp, hctor,
        accessibleBool_complete hacc, hchkA, argsAcceptBool_complete hargs]
    · simp [Expr.labels, hlblA]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hΔ
      · exact hagA x hx'
  | .tNewArr _ τ τ' iv e k ι hdecl hsub hv hinit he hnonneg hΔ =>
    obtain ⟨m, hchk, hlbl, hag⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup he
    refine ⟨((entry.sig, ι), .newArr iv) :: m, ?_, ?_, ?_⟩
    · subst hsub
      simp only [checkExpr, hdecl, hv, hinit, hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        except_bind_ok, bne_self_eq_false]
      cases hce : constEval e with
      | none => rfl
      | some v =>
        cases v with
        | int n =>
          have hnn : 0 ≤ n := hnonneg n hce
          have hnotlt : ¬ (n < 0) := by omega
          simp [hnotlt]
        | bool _ => rfl
        | null => rfl
    · simp [Expr.labels, hlbl]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hΔ
      · exact hag x hx'

/--
Completeness of executable expression list checking.

$$`\dfrac{\begin{array}{c} \forall C \in \mathcal{C},\ \mathrm{chainAcyclic}(C) \qquad \mathrm{fwdAgree}(\mathrm{fp}) \qquad \mathrm{methodsNodup}(\mathcal{C}) \\ \Gamma \vdash_{\Delta, F} \bar{e} :^* \mathit{args} \end{array}}{\exists m,\ \mathrm{checkExprs}(\mathrm{fp}, \mathcal{C}, F, \Gamma, \bar{e}) = \mathsf{ok}\,(\mathit{args}, m) \land \mathrm{map}(\pi_1, m) = \mathrm{map}((F, \cdot), \mathrm{labels}(\bar{e})) \land \forall (key, r) \in m,\ \Delta(key) = \mathsf{some}\,r}\;\textsf{(CheckExprs-Complete)}`

Proof. By mutual induction on {name}`CoreCpp.Bare.Static.ExprsType` with
{name}`checkExpr_complete`, concatenating head and tail maps in the cons case.
-/
theorem checkExprs_complete {fp : FlatProgram} {ct : ClassTable} {Δ : Delta} {entry : FunEntry}
    (hAcyc : ∀ ci ∈ ct, ct.chainAcyclic ci.key = true)
    (hFwdAgree : ∀ f₁ ∈ fp.fns, ∀ f₂ ∈ fp.fns,
      f₁.name = f₂.name → f₁.params.map (·.pty) = f₂.params.map (·.pty) → f₁.ret = f₂.ret)
    (hMethodsNodup : ∀ ci ∈ ct, (ci.methods.map fun m => (m.name, m.paramTys)).Nodup)
    {Γ : TyEnv} {es : List Expr} {args : List (Ty × ValCat)}
    (h : ExprsType fp ct Δ entry Γ es args) :
    ∃ m, checkExprs fp ct entry Γ es = .ok (args, m) ∧
      m.map Prod.fst = (Expr.labelsList es).map (entry.sig, ·) ∧
      ∀ x ∈ m, Δ x.1 = some x.2 := by
  match h with
  | .nil _ =>
    exact ⟨[], rfl, rfl, fun _ hx => nomatch hx⟩
  | .cons _ e es τ k rest he hes =>
    obtain ⟨m₁, hchk₁, hlbl₁, hag₁⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup he
    obtain ⟨m₂, hchk₂, hlbl₂, hag₂⟩ := checkExprs_complete hAcyc hFwdAgree hMethodsNodup hes
    refine ⟨m₁ ++ m₂, by simp [checkExprs, hchk₁, hchk₂],
      by simp [Expr.labelsList, hlbl₁, hlbl₂], ?_⟩
    intro x hx
    rcases List.mem_append.mp hx with hx₁ | hx₂
    · exact hag₁ x hx₁
    · exact hag₂ x hx₂

end

/-! ## Completeness of command and entry checking -/

mutual

/--
Completeness of executable command checking, preserving AST labels and
agreement with $`\Delta`.

$$`\dfrac{\begin{array}{c} \forall C \in \mathcal{C},\ \mathrm{chainAcyclic}(C) \qquad \mathrm{fwdAgree}(\mathrm{fp}) \qquad \mathrm{methodsNodup}(\mathcal{C}) \\ \Gamma \vdash_{\Delta, F} c \dashv \Gamma' \end{array}}{\exists m,\ \mathrm{checkCmd}(\mathrm{fp}, \mathcal{C}, F, \Gamma, c) = \mathsf{ok}\,(\Gamma', m) \land \mathrm{map}(\pi_1, m) = \mathrm{map}((F, \cdot), \mathrm{labels}(c)) \land \forall (key, r) \in m,\ \Delta(key) = \mathsf{some}\,r}\;\textsf{(CheckCmd-Complete)}`

Proof. By mutual structural induction on {name}`CoreCpp.Bare.Static.CmdCheck`
with {lit}`checkCmds_complete`, invoking {name}`checkExpr_complete` on
subexpressions and reflecting conversion and access control premises via
{name}`convertsBool_complete` and {name}`accessibleBool_complete`.
-/
theorem checkCmd_complete {fp : FlatProgram} {ct : ClassTable} {Δ : Delta} {entry : FunEntry}
    (hAcyc : ∀ ci ∈ ct, ct.chainAcyclic ci.key = true)
    (hFwdAgree : ∀ f₁ ∈ fp.fns, ∀ f₂ ∈ fp.fns,
      f₁.name = f₂.name → f₁.params.map (·.pty) = f₂.params.map (·.pty) → f₁.ret = f₂.ret)
    (hMethodsNodup : ∀ ci ∈ ct, (ci.methods.map fun m => (m.name, m.paramTys)).Nodup)
    {Γ Γ' : TyEnv} {c : Cmd}
    (h : CmdCheck fp ct Δ entry Γ c Γ') :
    ∃ m, checkCmd fp ct entry Γ c = .ok (Γ', m) ∧
      m.map Prod.fst = c.labels.map (entry.sig, ·) ∧
      ∀ x ∈ m, Δ x.1 = some x.2 := by
  match h with
  | .tBlock _ _ cs hcs =>
    obtain ⟨m, hchk, hlbl, hag⟩ := checkCmds_complete hAcyc hFwdAgree hMethodsNodup hcs
    exact ⟨m, by simp [checkCmd, hchk], hlbl, hag⟩
  | .tIte _ _ _ e k t eBranch he ht hbr =>
    obtain ⟨mC, hchkC, hlblC, hagC⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup he
    obtain ⟨mT, hchkT, hlblT, hagT⟩ := checkCmds_complete hAcyc hFwdAgree hMethodsNodup ht
    obtain ⟨mE, hchkE, hlblE, hagE⟩ := checkCmds_complete hAcyc hFwdAgree hMethodsNodup hbr
    refine ⟨mC ++ mT ++ mE, by simp [checkCmd, hchkC, hchkT, hchkE],
      by simp [Cmd.labels, hlblC, hlblT, hlblE], ?_⟩
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hx₁ | hx₂) | hx₃
    · exact hagC x hx₁
    · exact hagT x hx₂
    · exact hagE x hx₃
  | .tWhile _ _ e k body he hbody =>
    obtain ⟨mC, hchkC, hlblC, hagC⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup he
    obtain ⟨mB, hchkB, hlblB, hagB⟩ := checkCmds_complete hAcyc hFwdAgree hMethodsNodup hbody
    refine ⟨mC ++ mB, by simp [checkCmd, hchkC, hchkB],
      by simp [Cmd.labels, hlblC, hlblB], ?_⟩
    intro x hx
    rcases List.mem_append.mp hx with hx₁ | hx₂
    · exact hagC x hx₁
    · exact hagB x hx₂
  | .tRetVoid _ hret =>
    exact ⟨[], by simp [checkCmd, hret], rfl, fun _ hx => nomatch hx⟩
  | .tRetVal _ e τ τ' k hret hne he hconv =>
    obtain ⟨m, hchk, hlbl, hag⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup he
    refine ⟨m, ?_, hlbl, hag⟩
    simp [checkCmd, hchk, hret, beq_false_of_ne hne, convertsBool_complete hconv]
  | .tRetRef _ e τ hret he =>
    obtain ⟨m, hchk, hlbl, hag⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup he
    exact ⟨m, by simp [checkCmd, hchk, hret], hlbl, hag⟩
  | .tRetVoidExpr _ e k hret hcd he =>
    obtain ⟨m, hchk, hlbl, hag⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup he
    exact ⟨m, by simp [checkCmd, hchk, hret, hcd], hlbl, hag⟩
  | .tDecl _ τ τ' τₑ x e k hdecl hsub hv he hconv =>
    obtain ⟨m, hchk, hlbl, hag⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup he
    refine ⟨m, ?_, hlbl, hag⟩
    subst hsub
    simp [checkCmd, hdecl, hv, hchk, convertsBool_complete hconv]
  | .tDeclRef _ τ τ' x e hdecl hsub hv he =>
    obtain ⟨m, hchk, hlbl, hag⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup he
    refine ⟨m, ?_, hlbl, hag⟩
    subst hsub
    simp [checkCmd, hdecl, hv, hchk]
  | .tDeclAuto _ x e τ k he hv =>
    obtain ⟨m, hchk, hlbl, hag⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup he
    exact ⟨m, by simp [checkCmd, hchk, hv], hlbl, hag⟩
  | .tAssign _ e₁ e₂ τ τ₂ k h₁ hv h₂ hconv =>
    obtain ⟨m₁, hchk₁, hlbl₁, hag₁⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup h₁
    obtain ⟨m₂, hchk₂, hlbl₂, hag₂⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup h₂
    refine ⟨m₁ ++ m₂, by simp [checkCmd, hchk₁, hchk₂, hv, convertsBool_complete hconv],
      by simp [Cmd.labels, hlbl₁, hlbl₂], ?_⟩
    intro x hx
    rcases List.mem_append.mp hx with hx₁ | hx₂
    · exact hag₁ x hx₁
    · exact hag₂ x hx₂
  | .tExprStmt _ e τ k he =>
    obtain ⟨m, hchk, hlbl, hag⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup he
    exact ⟨m, by simp [checkCmd, hchk], hlbl, hag⟩
  | .tDelete _ e κ k dtor ι he hcomp hdtor hacc hΔ =>
    obtain ⟨m, hchk, hlbl, hag⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup he
    refine ⟨((entry.sig, ι), .deleteCls κ) :: m, ?_, ?_, ?_⟩
    · cases κ
      simp [checkCmd, hchk, ClassKey.toTy, hcomp, hdtor, accessibleBool_complete hacc]
    · simp [Cmd.labels, hlbl]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hΔ
      · exact hag x hx'
  | .tDeleteArr _ e τ k he hv =>
    obtain ⟨m, hchk, hlbl, hag⟩ := checkExpr_complete hAcyc hFwdAgree hMethodsNodup he
    exact ⟨m, by simp [checkCmd, hchk, hv], hlbl, hag⟩

/--
Completeness of executable sequential command list checking.

$$`\dfrac{\begin{array}{c} \forall C \in \mathcal{C},\ \mathrm{chainAcyclic}(C) \qquad \mathrm{fwdAgree}(\mathrm{fp}) \qquad \mathrm{methodsNodup}(\mathcal{C}) \\ \Gamma \vdash_{\Delta, F} \bar{c} \dashv^* \Gamma' \end{array}}{\exists m,\ \mathrm{checkCmds}(\mathrm{fp}, \mathcal{C}, F, \Gamma, \bar{c}) = \mathsf{ok}\,(\Gamma', m) \land \mathrm{map}(\pi_1, m) = \mathrm{map}((F, \cdot), \mathrm{labels}(\bar{c})) \land \forall (key, r) \in m,\ \Delta(key) = \mathsf{some}\,r}\;\textsf{(CheckCmds-Complete)}`

Proof. By mutual induction on {name}`CoreCpp.Bare.Static.CmdsCheck` with
{name}`checkCmd_complete`, threading the intermediate environment and
concatenating synthesized maps.
-/
theorem checkCmds_complete {fp : FlatProgram} {ct : ClassTable} {Δ : Delta} {entry : FunEntry}
    (hAcyc : ∀ ci ∈ ct, ct.chainAcyclic ci.key = true)
    (hFwdAgree : ∀ f₁ ∈ fp.fns, ∀ f₂ ∈ fp.fns,
      f₁.name = f₂.name → f₁.params.map (·.pty) = f₂.params.map (·.pty) → f₁.ret = f₂.ret)
    (hMethodsNodup : ∀ ci ∈ ct, (ci.methods.map fun m => (m.name, m.paramTys)).Nodup)
    {Γ Γ' : TyEnv} {cs : List Cmd}
    (h : CmdsCheck fp ct Δ entry Γ cs Γ') :
    ∃ m, checkCmds fp ct entry Γ cs = .ok (Γ', m) ∧
      m.map Prod.fst = (Cmd.labelsList cs).map (entry.sig, ·) ∧
      ∀ x ∈ m, Δ x.1 = some x.2 := by
  match h with
  | .nil _ =>
    exact ⟨[], rfl, rfl, fun _ hx => nomatch hx⟩
  | .cons _ _ _ c cs hc hcs =>
    obtain ⟨m₁, hchk₁, hlbl₁, hag₁⟩ := checkCmd_complete hAcyc hFwdAgree hMethodsNodup hc
    obtain ⟨m₂, hchk₂, hlbl₂, hag₂⟩ := checkCmds_complete hAcyc hFwdAgree hMethodsNodup hcs
    refine ⟨m₁ ++ m₂, by simp [checkCmds, hchk₁, hchk₂],
      by simp [Cmd.labelsList, hlbl₁, hlbl₂], ?_⟩
    intro x hx
    rcases List.mem_append.mp hx with hx₁ | hx₂
    · exact hag₁ x hx₁
    · exact hag₂ x hx₂

end

/--
Completeness of executable function table body checking.

$$`\dfrac{\begin{array}{c} \forall C \in \mathcal{C},\ \mathrm{chainAcyclic}(C) \qquad \mathrm{fwdAgree}(\mathrm{fp}) \qquad \mathrm{methodsNodup}(\mathcal{C}) \\ \forall F \in \Phi,\ \exists \Gamma',\ \Gamma_F \vdash_{\Delta, F} \mathrm{body}(F) \dashv^* \Gamma' \end{array}}{\exists m,\ \mathrm{checkEntries}(\mathrm{fp}, \mathcal{C}, \Phi) = \mathsf{ok}\,m \land \mathrm{map}(\pi_1, m) = \mathrm{labels}(\Phi) \land \forall (key, r) \in m,\ \Delta(key) = \mathsf{some}\,r}\;\textsf{(CheckEntries-Complete)}`

Proof. By induction on the entry list $`\Phi`, applying
{name}`checkCmds_complete` to each body and concatenating the resulting maps.
-/
theorem checkEntries_complete {fp : FlatProgram} {ct : ClassTable} {Δ : Delta}
    (hAcyc : ∀ ci ∈ ct, ct.chainAcyclic ci.key = true)
    (hFwdAgree : ∀ f₁ ∈ fp.fns, ∀ f₂ ∈ fp.fns,
      f₁.name = f₂.name → f₁.params.map (·.pty) = f₂.params.map (·.pty) → f₁.ret = f₂.ret)
    (hMethodsNodup : ∀ ci ∈ ct, (ci.methods.map fun m => (m.name, m.paramTys)).Nodup)
    {entries : List FunEntry}
    (h : ∀ entry ∈ entries,
      ∃ Γ', CmdsCheck fp ct Δ entry (paramEnv entry.params) entry.body Γ') :
    ∃ m, checkEntries fp ct entries = .ok m ∧
      m.map Prod.fst = labelsOf entries ∧
      ∀ x ∈ m, Δ x.1 = some x.2 := by
  induction entries with
  | nil =>
    exact ⟨[], rfl, rfl, fun _ hx => nomatch hx⟩
  | cons entry rest ih =>
    obtain ⟨Γ', hcs⟩ := h entry List.mem_cons_self
    obtain ⟨m₁, hchk₁, hlbl₁, hag₁⟩ := checkCmds_complete hAcyc hFwdAgree hMethodsNodup hcs
    obtain ⟨m₂, hchk₂, hlbl₂, hag₂⟩ := ih fun e he => h e (List.mem_cons_of_mem _ he)
    refine ⟨m₁ ++ m₂, by simp [checkEntries, hchk₁, hchk₂],
      by simp [labelsOf, hlbl₁, hlbl₂], ?_⟩
    intro x hx
    rcases List.mem_append.mp hx with hx₁ | hx₂
    · exact hag₁ x hx₁
    · exact hag₂ x hx₂

/-! ## Consistency and agreement of {name}`DeltaMap` -/

/--
Agreement of {name}`CoreCpp.Bare.Check.DeltaMap.toDelta` with $`\Delta` on
keys present in $`m`.

$$`\dfrac{\forall (key, r) \in m,\ \Delta(key) = \mathsf{some}\,r \qquad k \in \mathrm{map}(\pi_1, m)}{\mathrm{toDelta}(m)(k) = \Delta(k)}\;\textsf{(DeltaMap-Agree-Mem)}`

Proof. Because $`k \in \mathrm{map}(\pi_1, m)`, {lit}`find?` locates an entry
$`(k, r) \in m`. By agreement, $`\Delta(k) = \mathsf{some}\,r`, which equals
$`\mathrm{toDelta}(m)(k)`.
-/
theorem DeltaMap.toDelta_eq_of_mem {m : DeltaMap} {Δ : Delta}
    (hAgree : ∀ x ∈ m, Δ x.1 = some x.2) {k : Sig × Label} (hk : k ∈ m.map Prod.fst) :
    m.toDelta k = Δ k := by
  unfold DeltaMap.toDelta
  cases hf : m.find? (·.1 == k) with
  | none =>
    exfalso
    obtain ⟨x, hxMem, hxFst⟩ := List.mem_map.mp hk
    have hfalse := List.find?_eq_none.mp hf x hxMem
    simp [hxFst] at hfalse
  | some y =>
    have hyMem : y ∈ m := List.mem_of_find?_eq_some hf
    have hyFst : y.1 = k :=
      beq_iff_eq.mp (List.find?_some (p := fun x : (Sig × Label) × Res => x.1 == k) hf)
    have hΔy := hAgree y hyMem
    rw [hyFst] at hΔy
    simp [hΔy]

/--
Outside the keys of $`m`, {name}`CoreCpp.Bare.Check.DeltaMap.toDelta` returns
{name}`none`.

$$`\dfrac{k \notin \mathrm{map}(\pi_1, m)}{\mathrm{toDelta}(m)(k) = \mathsf{none}}\;\textsf{(DeltaMap-NotMem-None)}`

Proof. No entry of $`m` has first projection $`k`, so {lit}`find?` returns
{name}`none`.
-/
theorem DeltaMap.toDelta_eq_none_of_not_mem {m : DeltaMap}
    {k : Sig × Label} (hk : k ∉ m.map Prod.fst) :
    m.toDelta k = none := by
  unfold DeltaMap.toDelta
  have hf : m.find? (·.1 == k) = none := by
    rw [List.find?_eq_none]
    intro x hx
    intro hbeq
    exact hk (List.mem_map.mpr ⟨x, hx, beq_iff_eq.mp hbeq⟩)
  simp [hf]

/--
Any {lit}`DeltaMap` agreeing with a functional $`\Delta` is self consistent.

$$`\dfrac{\forall (key, r) \in m,\ \Delta(key) = \mathsf{some}\,r}{\mathrm{isConsistent}(m) = \mathsf{true}}\;\textsf{(DeltaMap-Consistent-Complete)}`

Proof. For every $`(k, r) \in m`, we have $`k \in \mathrm{map}(\pi_1, m)`, so
{name}`DeltaMap.toDelta_eq_of_mem` yields
$`\mathrm{toDelta}(m)(k) = \Delta(k) = \mathsf{some}\,r`.
-/
theorem DeltaMap.isConsistent_of_agree {m : DeltaMap} {Δ : Delta}
    (hAgree : ∀ x ∈ m, Δ x.1 = some x.2) :
    m.isConsistent = true := by
  unfold DeltaMap.isConsistent
  rw [List.all_eq_true]
  intro p hp
  have hk : p.1 ∈ m.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
  rw [DeltaMap.toDelta_eq_of_mem hAgree hk, hAgree p hp]
  simp

/-! ## Top-level completeness theorem -/

/--
Completeness of the executable Bare Core C++ type checker with respect to the
relational static semantics.

$$`\dfrac{\vdash P \Rightarrow \Delta}{\exists \Delta',\ \mathrm{check}(P) = \mathsf{ok}\,\Delta' \land \forall k,\ \Delta'(k) = \Delta(k)}\;\textsf{(Check-Complete)}`

Proof. Invert $`\vdash P \Rightarrow \Delta` by {lit}`Prog` to obtain
$`\mathrm{Inst}(P) = I`, well formedness $`\mathrm{wf}(P, I, \mathcal{C}, \Phi)`,
body derivations for all $`F \in \Phi`, domain equality
$`\mathrm{dom}(\Delta) = \mathrm{labels}(\Phi)` and $`\mathrm{ret}(\mathtt{main}()) = \mathsf{int}`.

* {name}`checkWellFormed_complete` yields
  $`\mathrm{checkWellFormed}(P, I, \mathcal{C}, \Phi) = \mathsf{ok}\,()`.
* Extracting acyclicity, forward declaration agreement and method signature
  uniqueness from $`\mathrm{wf}`, {name}`checkEntries_complete` yields a map
  $`m` with $`\mathrm{checkEntries}(\mathrm{fp}, \mathcal{C}, \Phi) = \mathsf{ok}\,m`,
  keys $`\mathrm{labels}(\Phi)` and pointwise agreement with $`\Delta`.
* {name}`DeltaMap.isConsistent_of_agree` gives
  $`\mathrm{isConsistent}(m) = \mathsf{true}`, so
  $`\mathrm{check}(P) = \mathsf{ok}\,\mathrm{toDelta}(m)`.
* For any key $`k`, {name}`DeltaMap.toDelta_eq_of_mem` equates
  $`\mathrm{toDelta}(m)(k)` with $`\Delta(k)` when $`k \in \mathrm{labels}(\Phi)`;
  otherwise {name}`DeltaMap.toDelta_eq_none_of_not_mem` and the domain premise
  force both sides to equal {name}`none`.
-/
theorem check_complete {p : Program} {Δ : Delta} :
    Static.ProgCheck p Δ → ∃ Δ', Check.check p = .ok Δ' ∧ ∀ k, Δ' k = Δ k := by
  intro h
  match h with
  | .prog _ _ insts hInst hwf hBodies hDom hMain =>
    let fp := flattenProgram p
    let ct := buildClassTable p insts
    let φ := buildFunTable p ct
    have hAcyc : ∀ ci ∈ ct, ct.chainAcyclic ci.key = true :=
      fun ci hci => (hwf.classesValid ci hci).2.2.2.2.2.2.1
    have hFwdAgree : ∀ f₁ ∈ fp.fns, ∀ f₂ ∈ fp.fns,
        f₁.name = f₂.name → f₁.params.map (·.pty) = f₂.params.map (·.pty) → f₁.ret = f₂.ret :=
      hwf.fwdFnsConsistent.2
    have hMethodsNodup : ∀ ci ∈ ct, (ci.methods.map fun m => (m.name, m.paramTys)).Nodup :=
      fun ci hci => (hwf.classesValid ci hci).2.2.1
    have hwfOk : checkWellFormed p insts ct φ = .ok () := checkWellFormed_complete hwf
    obtain ⟨m, hEntOk, hLbls, hAgree⟩ :=
      checkEntries_complete hAcyc hFwdAgree hMethodsNodup hBodies
    have hCons : m.isConsistent = true := DeltaMap.isConsistent_of_agree hAgree
    obtain ⟨eMain, hMainLk, hMainRet⟩ := hMain
    refine ⟨m.toDelta, ?_, ?_⟩
    · unfold Check.check
      dsimp only [fp, ct, φ] at hwfOk hEntOk hMainLk
      simp [hInst, hwfOk, hEntOk, hCons, hMainLk, hMainRet]
    · intro ⟨F, ι⟩
      by_cases hmem : (F, ι) ∈ m.map Prod.fst
      · exact DeltaMap.toDelta_eq_of_mem hAgree hmem
      · rw [DeltaMap.toDelta_eq_none_of_not_mem hmem]
        have hnotIn : (F, ι) ∉ labelsOf φ := hLbls ▸ hmem
        cases hΔ : Δ (F, ι) with
        | none => rfl
        | some r =>
          exfalso
          exact hnotIn ((hDom F ι).mp (by simp [hΔ]))

end CoreCpp.Bare.CheckComplete
