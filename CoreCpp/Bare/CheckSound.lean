import CoreCpp.Bare.Check

set_option doc.verso true

/-!
# Soundness of the executable Bare Core C++ type checker

Proves that whenever {name}`CoreCpp.Bare.Check.check` accepts a Bare Core C++
program $`P` with resolution map $`\Delta`, the relational static semantics
judgment $`\vdash P \Rightarrow \Delta` ({name}`CoreCpp.Bare.Static.ProgCheck`)
holds.

## Properties

* {lit}`DeltaMap` consistency and domain characterization ({lit}`DeltaMap.isConsistent_sound`, {lit}`DeltaMap.toDelta_isSome_iff`).
* Soundness and completeness of decidable conversion, composite pointer, parameter acceptance and well formedness predicates.
* Soundness of overload resolution ({lit}`resolveFn_sound`, {lit}`resolveMethod_sound`).
* Soundness of declaration well formedness checking ({lit}`checkWellFormed_sound`).
* Label key agreement across expressions, commands and function entries ({lit}`checkExpr_labels`, {lit}`checkCmd_labels`, {lit}`checkEntries_labels`).
* Soundness of expression, command, entry and program type checking ({lit}`checkExpr_sound`, {lit}`checkCmd_sound`, {lit}`checkEntries_sound`, {lit}`check_sound`).
-/

namespace CoreCpp.Bare.CheckSound

open CoreCpp.Bare
open CoreCpp.Bare.Static
open CoreCpp.Bare.Check

/-! ## Auxiliary lemmas for {name}`Except` and {name}`DeltaMap` -/

private theorem except_bind_eq_ok {ε α β : Type _} {x : Except ε α} {f : α → Except ε β} {r : β} :
    (Except.bind x f = .ok r) ↔ ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x <;> simp [Except.bind]

private theorem except_ite_err_then {ε α : Type _} {p : Prop} [Decidable p]
    {e : ε} {k : Except ε α} {r : α} :
    ((if p then Except.error e else k) = .ok r) ↔ ¬p ∧ k = .ok r := by
  by_cases hp : p <;> simp [hp]

private theorem except_ite_err_else {ε α : Type _} {p : Prop} [Decidable p]
    {e : ε} {k : Except ε α} {r : α} :
    ((if p then k else Except.error e) = .ok r) ↔ p ∧ k = .ok r := by
  by_cases hp : p <;> simp [hp]

private theorem except_ite_not_err {ε α : Type _} {b : Bool}
    {e : ε} {k : Except ε α} {r : α} :
    ((if (!b) = true then Except.error e else k) = .ok r) ↔ b = true ∧ k = .ok r := by
  cases b <;> simp

private theorem except_ite_or_not_err {ε α : Type _} {a b : Bool}
    {e : ε} {k : Except ε α} {r : α} :
    ((if (!a || !b) = true then Except.error e else k) = .ok r) ↔
      a = true ∧ b = true ∧ k = .ok r := by
  cases a <;> cases b <;> simp

private theorem except_ite_bne_err {α : Type _} [BEq α] [LawfulBEq α] {ε β : Type _}
    {a b : α} {e : ε} {k : Except ε β} {r : β} :
    ((if (a != b) = true then Except.error e else k) = .ok r) ↔ a = b ∧ k = .ok r := by
  by_cases h : a = b <;> simp [h]

private theorem except_ite_or_bne_err {α β : Type _} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {ε γ : Type _} {a₁ a₂ : α} {b₁ b₂ : β} {e : ε} {k : Except ε γ} {r : γ} :
    ((if (a₁ != a₂ || b₁ != b₂) = true then Except.error e else k) = .ok r) ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ k = .ok r := by
  by_cases h1 : a₁ = a₂ <;> by_cases h2 : b₁ = b₂ <;> simp [h1, h2]

private theorem except_bind_error {ε α β : Type _} (e : ε) (f : α → Except ε β) :
    Except.bind (Except.error e) f = Except.error e := rfl

/--
Consistency soundness of a synthesized resolution list.

$$`\dfrac{\mathrm{isConsistent}(m) = \mathsf{true} \qquad (k, r) \in m}{\mathrm{toDelta}(m)(k) = \mathsf{some}\,r}\;\textsf{(DeltaMap-Consistent-Sound)}`

Proof. Unfold {name}`CoreCpp.Bare.Check.DeltaMap.isConsistent` and apply
$`\mathrm{List.all}` to $`(k, r) \in m`, turning Boolean equality into
propositional equality.
-/
theorem DeltaMap.isConsistent_sound {m : DeltaMap} (h : m.isConsistent = true) :
    ∀ x ∈ m, m.toDelta x.1 = some x.2 := by
  intro x hx
  unfold DeltaMap.isConsistent at h
  rw [List.all_eq_true] at h
  exact eq_of_beq (h x hx)

/--
Domain characterization of the total lookup induced by a {lit}`DeltaMap`.

$$`\dfrac{}{\mathrm{toDelta}(m)(k)\text{ is defined} \iff k \in \mathrm{map}(\pi_1, m)}\;\textsf{(DeltaMap-Dom)}`

Proof. Split on the result of searching $`m` for key $`k`. If {lit}`find?`
returns {lit}`none`, no entry has first projection $`k`, so neither side holds.
If {lit}`find?` returns {lit}`some x`, then $`x \in m` with $`\pi_1(x) = k`, so
both sides hold.
-/
theorem DeltaMap.toDelta_isSome_iff (m : DeltaMap) (k : Sig × Label) :
    (m.toDelta k).isSome ↔ k ∈ m.map Prod.fst := by
  unfold DeltaMap.toDelta
  cases hf : m.find? (·.1 == k) with
  | none =>
    simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, false_iff, List.mem_map]
    rintro ⟨x, hx, rfl⟩
    have hfalse := List.find?_eq_none.mp hf x hx
    simp at hfalse
  | some x =>
    simp only [Option.map_some, Option.isSome_some, true_iff, List.mem_map]
    have hmem := List.mem_of_find?_eq_some hf
    have hbeq := List.find?_some hf
    exact ⟨x, hmem, eq_of_beq hbeq⟩

/-! ## Decidable helper soundness and completeness -/

/--
Soundness of the decidable implicit conversion check.

$$`\dfrac{\mathrm{convertsBool}(\mathcal{C}, \mathrm{pos}, C?, \tau_1, \tau_2) = \mathsf{true}}{\mathrm{pos}, C? \vdash \tau_1 \leadsto \tau_2}\;\textsf{(Converts-Sound)}`

Proof. By case analysis on $`\tau_1` and $`\tau_2`. Null pointer conversion
produces {lit}`Conv-Null`. Two class pointers satisfy either equality plus
validity (producing {lit}`Conv-Refl`) or chain membership plus completeness
(producing {lit}`Conv-Derived`). All other cases require equality plus value
type validity, producing {lit}`Conv-Refl`.
-/
theorem convertsBool_sound {ct : ClassTable} {pos : DeclPos} {curCls : Option ClassKey}
    {τ₁ τ₂ : Ty} (h : convertsBool ct pos curCls τ₁ τ₂ = true) :
    Converts ct pos curCls τ₁ τ₂ := by
  cases τ₁ with
  | nullT =>
    cases τ₂ with
    | ptr τ =>
      simp [convertsBool] at h
      exact .nullPtr τ h
    | _ =>
      simp [convertsBool, isValidValueTy] at h
  | ptr t₁ =>
    cases t₁ with
    | cls qD asD =>
      cases τ₂ with
      | ptr t₂ =>
        cases t₂ with
        | cls qB asB =>
          simp only [convertsBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
            List.contains_eq_mem, decide_eq_true_eq] at h
          rcases h with ⟨hDB, hval⟩ | ⟨hmem, hcomp⟩
          · injection hDB with hq has
            subst hq; subst has
            exact .refl (.ptr (.cls qD asD)) hval
          · exact .derivedToBase ⟨qD, asD⟩ ⟨qB, asB⟩ hmem hcomp
        | _ =>
          simp [convertsBool] at h
      | _ =>
        simp [convertsBool] at h
    | _ =>
      simp only [convertsBool, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, hval⟩
      exact .refl _ hval
  | _ =>
    simp only [convertsBool, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, hval⟩
    exact .refl _ hval

/--
Completeness of the decidable implicit conversion check.

$$`\dfrac{\mathrm{pos}, C? \vdash \tau_1 \leadsto \tau_2}{\mathrm{convertsBool}(\mathcal{C}, \mathrm{pos}, C?, \tau_1, \tau_2) = \mathsf{true}}\;\textsf{(Converts-Complete)}`

Proof. By case analysis on the derivation of
$`\mathrm{pos}, C? \vdash \tau_1 \leadsto \tau_2`. Each constructor
({lit}`Conv-Refl`, {lit}`Conv-Null`, {lit}`Conv-Derived`) directly satisfies the
corresponding Boolean branch of {name}`CoreCpp.Bare.Check.convertsBool`.
-/
theorem convertsBool_complete {ct : ClassTable} {pos : DeclPos} {curCls : Option ClassKey}
    {τ₁ τ₂ : Ty} (h : Converts ct pos curCls τ₁ τ₂) :
    convertsBool ct pos curCls τ₁ τ₂ = true := by
  cases h with
  | refl _ hval =>
    cases τ₁ with
    | nullT => simp [isValidValueTy] at hval
    | ptr t =>
      cases t with
      | cls q as =>
        simp [convertsBool, isValidValueTy] at hval ⊢
        exact Or.inl hval
      | _ =>
        simp [convertsBool, hval]
    | _ =>
      simp [convertsBool, hval]
  | nullPtr τ hval =>
    simp [convertsBool, hval]
  | derivedToBase D B hmem hcomp =>
    cases D with | mk qD asD =>
    cases B with | mk qB asB =>
    simp only [ClassKey.toTy, convertsBool, Bool.or_eq_true, Bool.and_eq_true,
      List.contains_eq_mem, decide_eq_true_eq]
    exact Or.inr ⟨hmem, hcomp⟩

/--
Equivalence between {name}`CoreCpp.Bare.Check.convertsBool` and
{name}`CoreCpp.Bare.Static.Converts`.

$$`\dfrac{}{\mathrm{convertsBool}(\mathcal{C}, \mathrm{pos}, C?, \tau_1, \tau_2) = \mathsf{true} \iff \mathrm{pos}, C? \vdash \tau_1 \leadsto \tau_2}\;\textsf{(Converts-Iff)}`

Proof. Combine {name}`convertsBool_sound` and {name}`convertsBool_complete`.
-/
theorem convertsBool_iff {ct : ClassTable} {pos : DeclPos} {curCls : Option ClassKey}
    {τ₁ τ₂ : Ty} :
    convertsBool ct pos curCls τ₁ τ₂ = true ↔ Converts ct pos curCls τ₁ τ₂ :=
  ⟨convertsBool_sound, convertsBool_complete⟩

/--
Soundness of the composite pointer type computation.

$$`\dfrac{\mathrm{compositePtr?}(\mathcal{C}, \mathrm{pos}, C?, \tau_1, \tau_2) = \mathsf{some}\,\tau_c}{\mathrm{pos}, C? \vdash \tau_1 \sqcup \tau_2 = \tau_c}\;\textsf{(CompositePtr-Sound)}`

Proof. By case analysis on $`\tau_1`, $`\tau_2` and the guarded branches of
{name}`CoreCpp.Bare.Check.compositePtr?`. Each succeeding branch matches one
constructor of {name}`CoreCpp.Bare.Static.CompositePtr` ({lit}`Comp-Null-L`,
{lit}`Comp-Null-R`, {lit}`Comp-Eq`, {lit}`Comp-Derived-L` or
{lit}`Comp-Derived-R`).
-/
theorem compositePtr?_sound {ct : ClassTable} {pos : DeclPos} {curCls : Option ClassKey}
    {τ₁ τ₂ τc : Ty} (h : compositePtr? ct pos curCls τ₁ τ₂ = some τc) :
    CompositePtr ct pos curCls τ₁ τ₂ τc := by
  cases τ₁ with
  | nullT =>
    cases τ₂ with
    | ptr τ =>
      simp only [compositePtr?] at h
      split at h
      · injection h with h; subst h; exact .nullLeft τ ‹_›
      · cases h
    | _ => simp [compositePtr?] at h
  | ptr t₁ =>
    cases τ₂ with
    | nullT =>
      simp only [compositePtr?] at h
      split at h
      · injection h with h; subst h; exact .nullRight t₁ ‹_›
      · cases h
    | ptr t₂ =>
      cases t₁ with
      | cls q₁ as₁ =>
        cases t₂ with
        | cls q₂ as₂ =>
          simp only [compositePtr?] at h
          split at h
          · rename_i h1
            simp only [Bool.and_eq_true, beq_iff_eq] at h1
            injection h with h; subst h
            injection h1.1 with hq has; subst hq; subst has
            exact .eqPtr (.cls q₁ as₁) h1.2
          · split at h
            · rename_i h2
              simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h2
              injection h with h; subst h
              exact .derivedLeft ⟨q₁, as₁⟩ ⟨q₂, as₂⟩ h2.1 h2.2
            · split at h
              · rename_i h3
                simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h3
                injection h with h; subst h
                exact .derivedRight ⟨q₁, as₁⟩ ⟨q₂, as₂⟩ h3.1 h3.2
              · cases h
        | _ =>
          simp only [compositePtr?] at h
          split at h
          · rename_i h1
            simp only [Bool.and_eq_true, beq_iff_eq] at h1
            cases h1.1
          · cases h
      | _ =>
        simp only [compositePtr?] at h
        split at h
        · rename_i h1
          simp only [Bool.and_eq_true, beq_iff_eq] at h1
          injection h with h; subst h
          rcases h1 with ⟨rfl, hval⟩
          exact .eqPtr _ hval
        · cases h
    | _ =>
      cases t₁ <;> simp [compositePtr?] at h
  | _ => simp [compositePtr?] at h

/--
The left operand of a composite pointer judgment is never $`\mathsf{void}`.

$$`\dfrac{\mathrm{pos}, C? \vdash \tau_1 \sqcup \tau_2 = \tau_c}{\tau_1 \neq \mathsf{void}}\;\textsf{(CompositePtr-Left-NonVoid)}`

Proof. By case analysis on the derivation; every constructor fixes $`\tau_1` as
either $`\mathsf{nullptr\_t}` or a pointer type $`\tau*`.
-/
theorem CompositePtr.left_ne_void {ct : ClassTable} {pos : DeclPos} {curCls : Option ClassKey}
    {τ₁ τ₂ τc : Ty} (h : CompositePtr ct pos curCls τ₁ τ₂ τc) : τ₁ ≠ .void := by
  cases h <;> intro heq <;> cases heq

/--
Soundness of the decidable single argument acceptance check.

$$`\dfrac{\mathrm{argAcceptsBool}(\mathcal{C}, \mathrm{pos}, C?, \upsilon, \tau, k) = \mathsf{true}}{\mathrm{pos}, C? \vdash (\tau, k) \lhd \upsilon}\;\textsf{(ArgAccepts-Sound)}`

Proof. Split on whether $`\upsilon` is by reference. A reference parameter
requires $`k = \mathsf{lv}`, exact type equality and type validity, giving
{lit}`Arg-Ref`. A value parameter requires value type validity and
{name}`convertsBool_sound`, giving {lit}`Arg-Val`.
-/
theorem argAcceptsBool_sound {ct : ClassTable} {pos : DeclPos} {curCls : Option ClassKey}
    {u : ParamTy} {τ : Ty} {k : ValCat} (h : argAcceptsBool ct pos curCls u τ k = true) :
    ArgAccepts ct pos curCls u τ k := by
  cases u with | mk ty byRef =>
  cases byRef with
  | false =>
    simp only [argAcceptsBool, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    exact .byVal ty τ k h.1 (convertsBool_sound h.2)
  | true =>
    simp only [argAcceptsBool, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨rfl, rfl⟩, hval⟩
    exact .byRef τ hval

/--
Completeness of the decidable single argument acceptance check.

$$`\dfrac{\mathrm{pos}, C? \vdash (\tau, k) \lhd \upsilon}{\mathrm{argAcceptsBool}(\mathcal{C}, \mathrm{pos}, C?, \upsilon, \tau, k) = \mathsf{true}}\;\textsf{(ArgAccepts-Complete)}`

Proof. By case analysis on {lit}`Arg-Val` (using {name}`convertsBool_complete`)
and {lit}`Arg-Ref`.
-/
theorem argAcceptsBool_complete {ct : ClassTable} {pos : DeclPos} {curCls : Option ClassKey}
    {u : ParamTy} {τ : Ty} {k : ValCat} (h : ArgAccepts ct pos curCls u τ k) :
    argAcceptsBool ct pos curCls u τ k = true := by
  cases h with
  | byVal τ τ' k hval hconv =>
    simp [argAcceptsBool, hval, convertsBool_complete hconv]
  | byRef τ hval =>
    simp [argAcceptsBool, hval]

/--
Soundness of the decidable argument list acceptance check.

$$`\dfrac{\mathrm{argsAcceptBool}(\mathcal{C}, \mathrm{pos}, C?, \bar{\upsilon}, (\bar{\tau}, \bar{k})) = \mathsf{true}}{\mathrm{pos}, C? \vdash (\bar{\tau}, \bar{k}) \lhd^* \bar{\upsilon}}\;\textsf{(ArgsAccept-Sound)}`

Proof. By structural induction on the parameter and argument lists in lockstep,
applying {name}`argAcceptsBool_sound` at each head element. Mismatched lengths
return {lit}`false`.
-/
theorem argsAcceptBool_sound {ct : ClassTable} {pos : DeclPos} {curCls : Option ClassKey} :
    ∀ {ps : List ParamTy} {args : List (Ty × ValCat)},
      argsAcceptBool ct pos curCls ps args = true →
      ArgsAccept ct pos curCls ps args
  | [], [], _ => .nil
  | p :: ps, (τ, k) :: rest, h => by
    simp only [argsAcceptBool, Bool.and_eq_true] at h
    exact .cons p ps τ k rest (argAcceptsBool_sound h.1) (argsAcceptBool_sound h.2)
  | [], _ :: _, h | _ :: _, [], h => by
    simp [argsAcceptBool] at h

/--
Completeness of the decidable argument list acceptance check.

$$`\dfrac{\mathrm{pos}, C? \vdash (\bar{\tau}, \bar{k}) \lhd^* \bar{\upsilon}}{\mathrm{argsAcceptBool}(\mathcal{C}, \mathrm{pos}, C?, \bar{\upsilon}, (\bar{\tau}, \bar{k})) = \mathsf{true}}\;\textsf{(ArgsAccept-Complete)}`

Proof. By induction on the derivation of {name}`CoreCpp.Bare.Static.ArgsAccept`,
using {name}`argAcceptsBool_complete` in the cons case.
-/
theorem argsAcceptBool_complete {ct : ClassTable} {pos : DeclPos} {curCls : Option ClassKey}
    {ps : List ParamTy} {args : List (Ty × ValCat)}
    (h : ArgsAccept ct pos curCls ps args) :
    argsAcceptBool ct pos curCls ps args = true := by
  induction h with
  | nil => rfl
  | cons p ps τ k rest harg _ ih =>
    simp [argsAcceptBool, argAcceptsBool_complete harg, ih]

/--
Soundness of the decidable access control predicate.

$$`\dfrac{\mathrm{accessibleBool}(C?, S, a) = \mathsf{true}}{\mathrm{accessible}(C?, S, a)}\;\textsf{(Accessible-Sound)}`

Proof. Reflect Boolean disjunction and equality into propositional disjunction
$`a = \mathsf{public} \lor C? = \mathsf{some}\,S`.
-/
theorem accessibleBool_sound {curCls : Option ClassKey} {owner : ClassKey} {vis : Vis}
    (h : accessibleBool curCls owner vis = true) :
    Accessible curCls owner vis := by
  simp only [accessibleBool, Bool.or_eq_true, beq_iff_eq] at h
  exact h

/--
Soundness of the decidable duplicate free list test.

$$`\dfrac{\mathrm{nodupBool}(\mathit{xs}) = \mathsf{true}}{\mathrm{Nodup}(\mathit{xs})}\;\textsf{(Nodup-Sound)}`

Proof. By structural induction on $`\mathit{xs}`. The empty list is trivially
duplicate free; for $`x \mathbin{::} \mathit{xs}`, reflecting
$`\neg\mathrm{contains}(\mathit{xs}, x)` yields $`x \notin \mathit{xs}`, and
the induction hypothesis gives $`\mathrm{Nodup}(\mathit{xs})`.
-/
theorem nodupBool_sound {α : Type _} [BEq α] [LawfulBEq α] :
    ∀ {xs : List α}, nodupBool xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, nodupBool_sound h.2⟩

/--
Soundness of the decidable parameter type validity check.

$$`\dfrac{\mathrm{validParamTyBool}(\mathcal{C}, \upsilon) = \mathsf{true}}{\mathrm{validParamTy}(\mathcal{C}, \upsilon)}\;\textsf{(ValidParamTy-Sound)}`

Proof. Split on whether $`\upsilon` is by reference; both branches match
{name}`CoreCpp.Bare.Static.validParamTy` directly.
-/
theorem validParamTyBool_sound {ct : ClassTable} {p : ParamTy}
    (h : validParamTyBool ct p = true) : validParamTy ct p := by
  unfold validParamTyBool at h
  unfold validParamTy
  cases hbr : p.byRef <;> simp [hbr] at h ⊢ <;> exact h

/--
Soundness of the decidable method return type validity check.

$$`\dfrac{\mathrm{validMethodRetBool}(\mathcal{C}, \upsilon) = \mathsf{true}}{\mathrm{validMethodRet}(\mathcal{C}, \upsilon)}\;\textsf{(ValidMethodRet-Sound)}`

Proof. Split on whether $`\upsilon` is by reference, reflecting Boolean
disjunction in the value return case.
-/
theorem validMethodRetBool_sound {ct : ClassTable} {u : ParamTy}
    (h : validMethodRetBool ct u = true) : validMethodRet ct u := by
  unfold validMethodRetBool at h
  unfold validMethodRet
  cases hbr : u.byRef with
  | true => simp [hbr] at h ⊢; exact h
  | false =>
    simp only [hbr, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h ⊢
    exact h

/--
Soundness of the decidable global function return type validity check.

$$`\dfrac{\mathrm{validFnRetBool}(\mathcal{C}, \tau) = \mathsf{true}}{\mathrm{validFnRet}(\mathcal{C}, \tau)}\;\textsf{(ValidFnRet-Sound)}`

Proof. Reflect Boolean disjunction and equality into
$`\tau = \mathsf{void} \lor \mathrm{validValueTy}(\tau)`.
-/
theorem validFnRetBool_sound {ct : ClassTable} {τ : Ty}
    (h : validFnRetBool ct τ = true) : validFnRet ct τ := by
  simp only [validFnRetBool, Bool.or_eq_true, beq_iff_eq] at h
  exact h

/--
Soundness of the constructor and destructor name matching check.

$$`\dfrac{\mathrm{ctorDtorNamesMatchBool}(C, \bar{\mu}) = \mathsf{true}}{\mathrm{ctorDtorNamesMatch}(C, \bar{\mu})}\;\textsf{(CtorDtorNames-Sound)}`

Proof. Apply $`\mathrm{List.all}` to an arbitrary member $`\mu \in \bar{\mu}`
and reflect equality on constructor and destructor cases.
-/
theorem ctorDtorNamesMatchBool_sound {clsName : String} {ms : List Member}
    (h : ctorDtorNamesMatchBool clsName ms = true) :
    ctorDtorNamesMatch clsName ms := by
  unfold ctorDtorNamesMatchBool at h
  rw [List.all_eq_true] at h
  intro m hm
  have h' := h m hm
  constructor
  · intro vis n ps b heq
    subst heq
    exact eq_of_beq h'
  · intro vis isV n b heq
    subst heq
    exact eq_of_beq h'

/-! ## Overload resolution soundness -/

/--
Soundness of global function overload resolution.

$$`\dfrac{\mathrm{resolveFn}(\mathrm{fp}, \mathcal{C}, \mathrm{pos}, C?, f, \mathit{args}) = \mathsf{ok}\,(\bar{\upsilon}, \tau)}{\mathrm{viableFn}(F, f, \mathit{args}) = (\bar{\upsilon}, \tau)}\;\textsf{(ResolveFn-Sound)}`

Proof. Unfold {name}`CoreCpp.Bare.Check.resolveFn`. Success implies
$`f \neq \mathtt{main}` and a non empty filtered candidate list
$`d \mathbin{::} \mathit{rest}` whose entries all share parameter list
$`\bar{\upsilon}`. By membership in the filter and {name}`argsAcceptBool_sound`,
$`d` is a viable candidate. Any other viable candidate $`d'` satisfies the
filter predicate by {name}`argsAcceptBool_complete`, hence lies in
$`d \mathbin{::} \mathit{rest}` and has parameter list $`\bar{\upsilon}`.
-/
theorem resolveFn_sound {fp : FlatProgram} {ct : ClassTable} {pos : DeclPos}
    {curCls : Option ClassKey} {f : String} {args : List (Ty × ValCat)}
    {ps : List ParamTy} {ret : Ty}
    (h : resolveFn fp ct pos curCls f args = .ok (ps, ret)) :
    UniqueViableFn fp ct pos curCls f args ps ret := by
  unfold resolveFn at h
  simp only [bind, throw, throwThe, MonadExceptOf.throw,
    except_bind_error, except_ite_err_then] at h
  rcases h with ⟨hmain, h⟩
  simp only [beq_iff_eq] at hmain
  split at h
  · cases h
  · rename_i d rest hcands
    rw [except_ite_err_else] at h
    rcases h with ⟨hall, hok⟩
    injection hok with hpair
    injection hpair with hps hret
    subst hps; subst hret
    have hd_mem : d ∈ fp.fns.filter (fun d =>
        d.ns == [] && d.name == f && decide (d.pos ≤ pos) &&
        argsAcceptBool ct pos curCls (d.params.map (·.pty)) args) := by
      rw [hcands]; exact List.mem_cons_self
    rw [List.mem_filter] at hd_mem
    rcases hd_mem with ⟨hd_in, hd_pred⟩
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hd_pred
    rcases hd_pred with ⟨⟨⟨hns, hname⟩, hpos⟩, hargs⟩
    refine ⟨⟨hmain, d, hd_in, hns, hname, hpos, rfl, rfl⟩,
      argsAcceptBool_sound hargs, ?_⟩
    intro ps' ret' ⟨_, d', hd'_in, hns', hname', hpos', hps', _⟩ hacc'
    have hd'_filt : d' ∈ fp.fns.filter (fun d =>
        d.ns == [] && d.name == f && decide (d.pos ≤ pos) &&
        argsAcceptBool ct pos curCls (d.params.map (·.pty)) args) := by
      rw [List.mem_filter]
      refine ⟨hd'_in, ?_⟩
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨⟨⟨hns', hname'⟩, hpos'⟩, hps' ▸ argsAcceptBool_complete hacc'⟩
    rw [hcands, List.mem_cons] at hd'_filt
    rcases hd'_filt with rfl | hd'_rest
    · exact hps'
    · rw [List.all_eq_true] at hall
      have heq := eq_of_beq (hall d' hd'_rest)
      exact hps'.trans heq

/--
Soundness of method overload resolution within a single class.

$$`\dfrac{\mathrm{resolveMethod}(\mathcal{C}, \mathrm{pos}, C?, S, \ell, \mathit{ms}, \mathit{args}) = \mathsf{ok}\,\mathit{md}}{\mathrm{viableMethod}(F, \mathit{ms}, \mathit{args}) = \mathit{md}}\;\textsf{(ResolveMethod-Sound)}`

Proof. Unfold {name}`CoreCpp.Bare.Check.resolveMethod`. Success produces a non
empty filtered list $`\mathit{md}_0 \mathbin{::} \mathit{rest}` where every
element shares the parameter type list of $`\mathit{md}_0`. Viability of
$`\mathit{md}_0` follows by {name}`argsAcceptBool_sound`, and uniqueness follows
because every viable $`\mathit{md}' \in \mathit{ms}` passes the filter by
{name}`argsAcceptBool_complete`.
-/
theorem resolveMethod_sound {ct : ClassTable} {pos : DeclPos}
    {curCls : Option ClassKey} {owner : ClassKey} {label : String}
    {ms : List MethodInfo} {args : List (Ty × ValCat)} {md : MethodInfo}
    (h : resolveMethod ct pos curCls owner label ms args = .ok md) :
    UniqueViableMethod ct pos curCls ms args md := by
  unfold resolveMethod at h
  simp only [throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  · rename_i md₀ rest hviable
    rw [except_ite_err_else] at h
    rcases h with ⟨hall, hok⟩
    injection hok with hmd
    subst hmd
    have hmd_mem : md₀ ∈ ms.filter (fun md => argsAcceptBool ct pos curCls md.paramTys args) := by
      rw [hviable]; exact List.mem_cons_self
    rw [List.mem_filter] at hmd_mem
    rcases hmd_mem with ⟨hmd_in, hargs⟩
    refine ⟨hmd_in, argsAcceptBool_sound hargs, ?_⟩
    intro md' hmd'_in hacc'
    have hmd'_filt : md' ∈ ms.filter (fun md => argsAcceptBool ct pos curCls md.paramTys args) :=
      List.mem_filter.mpr ⟨hmd'_in, argsAcceptBool_complete hacc'⟩
    rw [hviable, List.mem_cons] at hmd'_filt
    rcases hmd'_filt with rfl | hmd'_rest
    · rfl
    · rw [List.all_eq_true] at hall
      exact eq_of_beq (hall md' hmd'_rest)

/-! ## Declaration well formedness soundness ({lit}`checkWellFormed_sound`) -/

private theorem checkMethod_sound {ct : ClassTable} {ci : ClassInfo} {m : MethodInfo}
    (h : checkMethod ct ci m = .ok ()) :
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
        ct.virt b m.name m.paramTys = true → m.ret = bm.ret) := by
  unfold checkMethod at h
  simp only [bind, throw, throwThe, MonadExceptOf.throw,
    except_bind_error, except_ite_not_err] at h
  rcases h with ⟨hnodup, hret, hparams, h⟩
  rw [except_ite_err_then] at h
  rcases h with ⟨hop, h5⟩
  have hretBases :
      ((ct.bases ci.key).all fun b =>
        match ct.lookup b with
        | none => true
        | some bi =>
          bi.methods.all fun bm =>
            !(bm.name == m.name && bm.paramTys == m.paramTys && ct.virt b m.name m.paramTys) ||
            m.ret == bm.ret) = true := by
    cases hov : m.isOverride with
    | true =>
      simp only [hov, ↓reduceIte, except_ite_not_err] at h5
      exact h5.2.1
    | false =>
      simp only [hov, Bool.false_eq_true, ↓reduceIte, except_ite_not_err] at h5
      exact h5.1
  refine ⟨nodupBool_sound hnodup, validMethodRetBool_sound hret, ?_, ?_, ?_, ?_⟩
  · intro pr hpr
    rw [List.all_eq_true] at hparams
    exact validParamTyBool_sound (hparams pr hpr)
  · intro hne
    cases hm : m.name with
    | ident s => exfalso; exact hne (by simp [hm])
    | op op =>
      simp only [hm, Bool.true_and, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq,
        Bool.not_eq_false] at hop
      exact ⟨hop.1.1, hop.1.2, hop.2⟩
    | index =>
      simp only [hm, Bool.true_and, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq,
        Bool.not_eq_false] at hop
      exact ⟨hop.1.1, hop.1.2, hop.2⟩
  · intro hov
    simp only [hov, ↓reduceIte, except_ite_not_err] at h5
    have hbase := h5.1
    rw [List.any_eq_true] at hbase
    rcases hbase with ⟨b, hb, hbv⟩
    simp only [Bool.and_eq_true] at hbv
    rcases hbv with ⟨hvirt, hlook⟩
    cases hbl : ct.lookup b with
    | none => simp [hbl] at hlook
    | some bi =>
      simp only [hbl, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hlook
      rcases hlook with ⟨bm, hbm, hbmname, hbmps⟩
      exact ⟨b, hb, hvirt, bi, hbl, bm, hbm, hbmname, hbmps⟩
  · intro b hb bi hbl bm hbm hbmname hbmps hvirt
    rw [List.all_eq_true] at hretBases
    have hb' := hretBases b hb
    simp only [hbl, List.all_eq_true] at hb'
    have hbm' := hb' bm hbm
    simp only [hbmname, hbmps, hvirt, beq_self_eq_true, Bool.and_self, Bool.not_true,
      Bool.false_or, beq_iff_eq] at hbm'
    exact hbm'

private theorem checkMethods_sound {ct : ClassTable} {ci : ClassInfo} :
    ∀ {ms : List MethodInfo}, checkMethods ct ci ms = .ok () →
      ∀ m ∈ ms,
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
            ct.virt b m.name m.paramTys = true → m.ret = bm.ret)
  | [], _, _, hmem => nomatch hmem
  | m :: ms, h, m', hmem => by
    unfold checkMethods at h
    simp only [bind, except_bind_eq_ok] at h
    rcases h with ⟨⟨⟩, hm, hms⟩
    rw [List.mem_cons] at hmem
    rcases hmem with rfl | hmem'
    · exact checkMethod_sound hm
    · exact checkMethods_sound hms m' hmem'

private theorem checkClassInfo_sound {ct : ClassTable} {ci : ClassInfo}
    (h : checkClassInfo ct ci = .ok ()) :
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
      ∀ bf ∈ bi.fields, bf.name ≠ f.name) := by
  unfold checkClassInfo at h
  simp only [bind, throw, throwThe, MonadExceptOf.throw,
    except_bind_error, except_ite_not_err] at h
  rcases h with ⟨hfNodup, hfmClash, hmNodup, hfTy, h⟩
  rw [except_bind_eq_ok] at h
  rcases h with ⟨⟨⟩, hms, h⟩
  have hctor_and_rest :
      (∀ c, ci.ctor = some c →
        (c.params.map (·.name)).Nodup ∧ ∀ pr ∈ c.params, validParamTy ct pr.pty) ∧
      ct.chainAcyclic ci.key = true ∧
      (∀ b, ci.base = some b →
        ct.complete b ci.pos none = true ∧
        (∃ bc, ct.effectiveCtor b = some bc ∧ bc.params = [] ∧ bc.vis = .pub) ∧
        (∃ bd, ct.effectiveDtor b = some bd ∧ bd.vis = .pub)) ∧
      (∀ f ∈ ci.fields, ∀ b ∈ ct.bases ci.key, ∀ bi, ct.lookup b = some bi →
        ∀ bf ∈ bi.fields, bf.name ≠ f.name) := by
    cases hci_ctor : ci.ctor with
    | none =>
      simp only [hci_ctor, except_ite_not_err] at h
      rcases h with ⟨hacyc, hbase⟩
      refine ⟨fun c hc => by simp at hc, hacyc, ?_⟩
      cases hci_base : ci.base with
      | none =>
        simp only [hci_base, except_ite_not_err] at hbase
        refine ⟨fun b hb => by simp at hb, fun f hf b hb bi hbl bf hbf => ?_⟩
        have hns := hbase.1
        rw [List.all_eq_true] at hns
        have hf' := hns f hf
        rw [List.all_eq_true] at hf'
        have hb' := hf' b hb
        simp only [hbl, List.all_eq_true] at hb'
        simpa [bne_iff_ne] using hb' bf hbf
      | some b₀ =>
        simp only [hci_base, except_ite_not_err] at hbase
        rcases hbase with ⟨hbcomp, hbase⟩
        cases hbc : ct.effectiveCtor b₀ with
        | none => simp [hbc] at hbase
        | some bc =>
          simp only [hbc, except_ite_not_err] at hbase
          rcases hbase with ⟨hbcok, hbase⟩
          cases hbd : ct.effectiveDtor b₀ with
          | none => simp [hbd] at hbase
          | some bd =>
            simp only [hbd, except_ite_bne_err, except_ite_not_err] at hbase
            rcases hbase with ⟨hbdok, hns, _⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at hbcok
            refine ⟨fun b hb => ?_, fun f hf b hb bi hbl bf hbf => ?_⟩
            · injection hb with hb; subst hb
              exact ⟨hbcomp, ⟨bc, hbc, hbcok.1, hbcok.2⟩, ⟨bd, hbd, hbdok⟩⟩
            · rw [List.all_eq_true] at hns
              have hf' := hns f hf
              rw [List.all_eq_true] at hf'
              have hb' := hf' b hb
              simp only [hbl, List.all_eq_true] at hb'
              simpa [bne_iff_ne] using hb' bf hbf
    | some c₀ =>
      simp only [hci_ctor, except_ite_not_err] at h
      rcases h with ⟨hcnodup, hcparams, hacyc, hbase⟩
      refine ⟨fun c hc => ?_, hacyc, ?_⟩
      · injection hc with hc; subst hc
        refine ⟨nodupBool_sound hcnodup, fun pr hpr => ?_⟩
        rw [List.all_eq_true] at hcparams
        exact validParamTyBool_sound (hcparams pr hpr)
      · cases hci_base : ci.base with
        | none =>
          simp only [hci_base, except_ite_not_err] at hbase
          refine ⟨fun b hb => by simp at hb, fun f hf b hb bi hbl bf hbf => ?_⟩
          have hns := hbase.1
          rw [List.all_eq_true] at hns
          have hf' := hns f hf
          rw [List.all_eq_true] at hf'
          have hb' := hf' b hb
          simp only [hbl, List.all_eq_true] at hb'
          simpa [bne_iff_ne] using hb' bf hbf
        | some b₀ =>
          simp only [hci_base, except_ite_not_err] at hbase
          rcases hbase with ⟨hbcomp, hbase⟩
          cases hbc : ct.effectiveCtor b₀ with
          | none => simp [hbc] at hbase
          | some bc =>
            simp only [hbc, except_ite_not_err] at hbase
            rcases hbase with ⟨hbcok, hbase⟩
            cases hbd : ct.effectiveDtor b₀ with
            | none => simp [hbd] at hbase
            | some bd =>
              simp only [hbd, except_ite_bne_err, except_ite_not_err] at hbase
              rcases hbase with ⟨hbdok, hns, _⟩
              simp only [Bool.and_eq_true, beq_iff_eq] at hbcok
              refine ⟨fun b hb => ?_, fun f hf b hb bi hbl bf hbf => ?_⟩
              · injection hb with hb; subst hb
                exact ⟨hbcomp, ⟨bc, hbc, hbcok.1, hbcok.2⟩, ⟨bd, hbd, hbdok⟩⟩
              · rw [List.all_eq_true] at hns
                have hf' := hns f hf
                rw [List.all_eq_true] at hf'
                have hb' := hf' b hb
                simp only [hbl, List.all_eq_true] at hb'
                simpa [bne_iff_ne] using hb' bf hbf
  refine ⟨nodupBool_sound hfNodup, ?_, nodupBool_sound hmNodup, ?_, checkMethods_sound hms,
    hctor_and_rest.1, hctor_and_rest.2.1, hctor_and_rest.2.2.1, hctor_and_rest.2.2.2⟩
  · intro f hf m hm
    rw [List.all_eq_true] at hfmClash
    have hf' := hfmClash f hf
    rw [List.all_eq_true] at hf'
    simpa [bne_iff_ne] using hf' m hm
  · intro f hf
    rw [List.all_eq_true] at hfTy
    exact hfTy f hf

private theorem checkClassInfoList_sound {ct : ClassTable} :
    ∀ {cs : List ClassInfo}, checkClassInfoList ct cs = .ok () →
      ∀ ci ∈ cs,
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
          ∀ bf ∈ bi.fields, bf.name ≠ f.name)
  | [], _, _, hmem => nomatch hmem
  | ci :: rest, h, ci', hmem => by
    unfold checkClassInfoList at h
    simp only [bind, except_bind_eq_ok] at h
    rcases h with ⟨⟨⟩, hci, hrest⟩
    rw [List.mem_cons] at hmem
    rcases hmem with rfl | hmem'
    · exact checkClassInfo_sound hci
    · exact checkClassInfoList_sound hrest ci' hmem'

/--
Soundness of declaration well formedness checking.

$$`\dfrac{\mathrm{checkWellFormed}(P, I, \mathcal{C}, \Phi) = \mathsf{ok}\,()}{\mathrm{wf}(P, I, \mathcal{C}, \Phi)}\;\textsf{(WellFormed-Sound)}`

Proof. Unfold {name}`CoreCpp.Bare.Check.checkWellFormed` and invert each guard
in sequence. Every Boolean check reflects directly into the corresponding field
of {name}`CoreCpp.Bare.Static.WellFormed` via {name}`nodupBool_sound`,
{name}`validFnRetBool_sound`, {name}`validParamTyBool_sound`,
{name}`ctorDtorNamesMatchBool_sound` and per class checking soundness.
-/
theorem checkWellFormed_sound {p : Program} {insts : List ClassKey}
    {ct : ClassTable} {φ : FunTable}
    (h : checkWellFormed p insts ct φ = .ok ()) :
    WellFormed p insts ct φ := by
  unfold checkWellFormed at h
  simp only [bind, throw, throwThe, MonadExceptOf.throw,
    except_bind_error, except_ite_not_err, except_ite_or_not_err] at h
  rcases h with ⟨hfGlobal, huniqCls, hclsNs, hfnNs, hfwdCls, hfwdDef, hfwdAgree, huniqFns,
    hmainDef, hmainUnov, hfnsValid, hclsValid, htmplValid, hnoUnused, hinstArgs, hclsList⟩
  refine
    { fnsGlobal := ?_
      uniqueClassNames := nodupBool_sound huniqCls
      noClassNamespaceClash := ?_
      noNamespaceFnClash := ?_
      fwdClassesDefined := ?_
      fwdFnsConsistent := ?_
      uniqueFnDefs := nodupBool_sound huniqFns
      mainWellFormed := ?_
      fnsTypesValid := ?_
      rawClassesValid := ?_
      noUnusedTemplates := ?_
      instArgsNoVoid := ?_
      classesValid := checkClassInfoList_sound hclsList }
  · intro f hf
    rw [List.all_eq_true] at hfGlobal
    exact eq_of_beq (hfGlobal f hf)
  · dsimp only
    intro qn hqn
    rw [List.all_eq_true] at hclsNs
    simpa [List.contains_eq_mem] using hclsNs qn hqn
  · dsimp only
    intro f hf
    rw [List.all_eq_true] at hfnNs
    simpa [List.contains_eq_mem] using hfnNs f hf
  · dsimp only
    intro fwd hfwd
    rw [List.all_eq_true] at hfwdCls
    have h' := hfwdCls fwd hfwd
    rw [List.any_eq_true] at h'
    rcases h' with ⟨d, hd, heq⟩
    exact ⟨d, hd, eq_of_beq heq⟩
  · constructor
    · intro f hf hnone
      rw [List.all_eq_true] at hfwdDef
      have h' := hfwdDef f hf
      simp only [hnone, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
        beq_iff_eq] at h'
      rcases h' with ⟨d, hd, ⟨⟨⟨hsome, hname⟩, hps⟩, hret⟩⟩
      exact ⟨d, hd, hsome, hname, hps, hret⟩
    · intro f₁ hf₁ f₂ hf₂ hname hps
      rw [List.all_eq_true] at hfwdAgree
      have h1' := hfwdAgree f₁ hf₁
      rw [List.all_eq_true] at h1'
      have h2' := h1' f₂ hf₂
      simp only [hname, hps, beq_self_eq_true, Bool.and_self, Bool.not_true,
        Bool.false_or, beq_iff_eq] at h2'
      exact h2'
  · constructor
    · cases hlook : φ.lookup (.fn "main" []) with
      | none => simp [hlook] at hmainDef
      | some e =>
        simp only [hlook, beq_iff_eq] at hmainDef
        exact ⟨e, rfl, hmainDef⟩
    · intro f hf hname
      rw [List.all_eq_true] at hmainUnov
      have h' := hmainUnov f hf
      simp only [hname, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h'
      exact h'
  · dsimp only
    intro f hf
    rw [List.all_eq_true] at hfnsValid
    have h' := hfnsValid f hf
    simp only [Bool.and_eq_true] at h'
    rcases h' with ⟨⟨⟨hnod, hret⟩, hdecl⟩, hps⟩
    refine ⟨nodupBool_sound hnod, validFnRetBool_sound hret, hdecl, fun pr hpr => ?_⟩
    rw [List.all_eq_true] at hps
    have hp := hps pr hpr
    simp only [Bool.and_eq_true] at hp
    exact ⟨validParamTyBool_sound hp.1, hp.2⟩
  · constructor
    · intro c hc
      rw [List.all_eq_true] at hclsValid
      have h' := hclsValid c hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
      rcases h' with ⟨⟨⟨hcc, hcd⟩, hnm⟩, htys⟩
      refine ⟨hcc, hcd, ctorDtorNamesMatchBool_sound hnm, fun τ hτ => ?_⟩
      rw [List.all_eq_true] at htys
      exact htys τ hτ
    · intro t ht
      rw [List.all_eq_true] at htmplValid
      have h' := htmplValid t ht
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        List.contains_eq_mem, decide_eq_false_iff_not] at h'
      rcases h' with ⟨⟨⟨⟨⟨hnod, hnotmem⟩, hcc⟩, hcd⟩, hnm⟩, htys⟩
      refine ⟨nodupBool_sound hnod, hnotmem, hcc, hcd,
        ctorDtorNamesMatchBool_sound hnm, fun τ hτ => ?_⟩
      rw [List.all_eq_true] at htys
      exact htys τ hτ
  · dsimp only
    intro t ht
    rw [List.all_eq_true] at hnoUnused
    have h' := hnoUnused t ht
    rw [List.any_eq_true] at h'
    rcases h' with ⟨s, hs, heq⟩
    exact ⟨s, hs, eq_of_beq heq⟩
  · intro s hs τ hτ
    rw [List.all_eq_true] at hinstArgs
    have h' := hinstArgs s hs
    rw [List.all_eq_true] at h'
    exact h' τ hτ

/-! ## Label-key agreement -/

mutual

/--
Synthesized {lit}`DeltaMap` keys for an expression match its AST labels in order.

$$`\dfrac{\mathrm{checkExpr}(\mathrm{fp}, \mathcal{C}, F, \Gamma, e) = \mathsf{ok}\,(\tau, k, m)}{\mathrm{map}(\pi_1, m) = \mathrm{map}((F, \cdot), \mathrm{labels}(e))}\;\textsf{(CheckExpr-Labels)}`

Proof. By mutual structural induction on $`e` with {lit}`checkExprs_labels`.
Unlabelled expressions emit the empty list; each labelled expression prepends
$`(F, \iota)` to the concatenation of its subexpressions' maps, matching the
definition of {name}`CoreCpp.Bare.Expr.labels`.
-/
theorem checkExpr_labels {fp : FlatProgram} {ct : ClassTable} {entry : FunEntry}
    {Γ : TyEnv} : ∀ {e : Expr} {τ : Ty} {k : ValCat} {m : DeltaMap},
    checkExpr fp ct entry Γ e = .ok (τ, k, m) →
    m.map Prod.fst = e.labels.map (entry.sig, ·)
  | .intLit z, τ, k, m, h => by
    unfold checkExpr at h
    simp only [throw, throwThe, MonadExceptOf.throw, except_ite_err_else] at h
    rcases h with ⟨_, hok⟩
    injection hok with h; injection h with _ h; injection h with _ h; subst h; rfl
  | .boolLit _, τ, k, m, h => by
    unfold checkExpr at h
    injection h with h; injection h with _ h; injection h with _ h; subst h; rfl
  | .nullptr, τ, k, m, h => by
    unfold checkExpr at h
    injection h with h; injection h with _ h; injection h with _ h; subst h; rfl
  | .var x, τ, k, m, h => by
    unfold checkExpr at h
    split at h
    · injection h with h; injection h with _ h; injection h with _ h; subst h; rfl
    · cases h
  | .this, τ, k, m, h => by
    unfold checkExpr at h
    split at h
    · injection h with h; injection h with _ h; injection h with _ h; subst h; rfl
    · cases h
  | .unop op e, τ, k, m, h => by
    cases op with
    | neg =>
      unfold checkExpr at h
      simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_eq_ok,
        except_ite_err_else] at h
      rcases h with ⟨⟨τ₁, k₁, m₁⟩, he, _, hok⟩
      dsimp only at hok
      injection hok with h; injection h with _ h; injection h with _ h; subst h
      simp only [Expr.labels]
      exact checkExpr_labels he
    | not =>
      unfold checkExpr at h
      simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_eq_ok,
        except_ite_err_else] at h
      rcases h with ⟨⟨τ₁, k₁, m₁⟩, he, _, hok⟩
      dsimp only at hok
      injection hok with h; injection h with _ h; injection h with _ h; subst h
      simp only [Expr.labels]
      exact checkExpr_labels he
  | .deref e, τ, k, m, h => by
    unfold checkExpr at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_eq_ok] at h
    rcases h with ⟨⟨τ₁, k₁, m₁⟩, he, h⟩
    dsimp only at h
    split at h
    · rw [except_ite_err_else] at h
      rcases h with ⟨_, hok⟩
      injection hok with h; injection h with _ h; injection h with _ h; subst h
      simp only [Expr.labels]
      exact checkExpr_labels he
    · cases h
  | .field e g, τ, k, m, h => by
    unfold checkExpr at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_error,
      except_bind_eq_ok] at h
    rcases h with ⟨⟨τ₁, k₁, m₁⟩, he, h⟩
    dsimp only at h
    split at h
    · rw [except_ite_not_err] at h
      rcases h with ⟨_, h⟩
      split at h
      · rw [except_ite_not_err] at h
        rcases h with ⟨_, hok⟩
        injection hok with h; injection h with _ h; injection h with _ h; subst h
        simp only [Expr.labels]
        exact checkExpr_labels he
      · cases h
      · cases h
    · cases h
  | .binop op e₁ e₂ ι, τ, k, m, h => by
    unfold checkExpr at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_error,
      except_bind_eq_ok] at h
    rcases h with ⟨⟨τ₁, k₁, m₁⟩, he₁, ⟨τ₂, k₂, m₂⟩, he₂, h⟩
    dsimp only at h
    have ih₁ := checkExpr_labels he₁
    have ih₂ := checkExpr_labels he₂
    split at h
    · rw [except_ite_not_err] at h
      rcases h with ⟨_, h⟩
      split at h
      · cases h
      · rw [except_bind_eq_ok] at h
        rcases h with ⟨md, _, h⟩
        rw [except_ite_not_err] at h
        rcases h with ⟨_, hok⟩
        injection hok with h; injection h with _ h; injection h with _ h; subst h
        simp [Expr.labels, ih₁, ih₂]
    · split at h
      · rw [except_ite_err_else] at h
        rcases h with ⟨_, hok⟩
        injection hok with h; injection h with _ h; injection h with _ h; subst h
        simp [Expr.labels, ih₁, ih₂]
      · split at h
        · rw [except_ite_err_else] at h
          rcases h with ⟨_, hok⟩
          injection hok with h; injection h with _ h; injection h with _ h; subst h
          simp [Expr.labels, ih₁, ih₂]
        · split at h
          · split at h
            · injection h with h; injection h with _ h; injection h with _ h; subst h
              simp [Expr.labels, ih₁, ih₂]
            · split at h
              · injection h with h; injection h with _ h; injection h with _ h; subst h
                simp [Expr.labels, ih₁, ih₂]
              · cases h
          · cases h
  | .and e₁ e₂, τ, k, m, h => by
    unfold checkExpr at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_eq_ok,
      except_ite_err_else] at h
    rcases h with ⟨⟨τ₁, k₁, m₁⟩, he₁, ⟨τ₂, k₂, m₂⟩, he₂, _, hok⟩
    dsimp only at hok
    injection hok with h; injection h with _ h; injection h with _ h; subst h
    simp [Expr.labels, checkExpr_labels he₁, checkExpr_labels he₂]
  | .or e₁ e₂, τ, k, m, h => by
    unfold checkExpr at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_eq_ok,
      except_ite_err_else] at h
    rcases h with ⟨⟨τ₁, k₁, m₁⟩, he₁, ⟨τ₂, k₂, m₂⟩, he₂, _, hok⟩
    dsimp only at hok
    injection hok with h; injection h with _ h; injection h with _ h; subst h
    simp [Expr.labels, checkExpr_labels he₁, checkExpr_labels he₂]
  | .cond e₁ e₂ e₃ ι, τ, k, m, h => by
    unfold checkExpr at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_error,
      except_bind_eq_ok, except_ite_bne_err] at h
    rcases h with ⟨⟨τ₁, k₁, m₁⟩, he₁, _, ⟨τ₂, k₂, m₂⟩, he₂, ⟨τ₃, k₃, m₃⟩, he₃, h⟩
    dsimp only at h
    have ih₁ := checkExpr_labels he₁
    have ih₂ := checkExpr_labels he₂
    have ih₃ := checkExpr_labels he₃
    split at h
    · injection h with h; injection h with _ h; injection h with _ h; subst h
      simp [Expr.labels, ih₁, ih₂, ih₃]
    · split at h
      · injection h with h; injection h with _ h; injection h with _ h; subst h
        simp [Expr.labels, ih₁, ih₂, ih₃]
      · split at h
        · injection h with h; injection h with _ h; injection h with _ h; subst h
          simp [Expr.labels, ih₁, ih₂, ih₃]
        · split at h
          · injection h with h; injection h with _ h; injection h with _ h; subst h
            simp [Expr.labels, ih₁, ih₂, ih₃]
          · cases h
  | .call f es ι, τ, k, m, h => by
    unfold checkExpr at h
    simp only [bind, except_bind_eq_ok] at h
    rcases h with ⟨⟨args, mArgs⟩, hes, ⟨ps, ret⟩, _, hok⟩
    dsimp only at hok
    injection hok with h; injection h with _ h; injection h with _ h; subst h
    simp [Expr.labels, checkExprs_labels hes]
  | .methodCall e mName es ι, τ, k, m, h => by
    unfold checkExpr at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_error,
      except_bind_eq_ok] at h
    rcases h with ⟨⟨τ₁, k₁, mRecv⟩, he, h⟩
    dsimp only at h
    split at h
    · rw [except_ite_not_err] at h
      rcases h with ⟨_, h⟩
      rw [except_bind_eq_ok] at h
      rcases h with ⟨⟨args, mArgs⟩, hes, h⟩
      dsimp only at h
      split at h
      · rw [except_bind_eq_ok] at h
        rcases h with ⟨md, _, h⟩
        rw [except_ite_not_err] at h
        rcases h with ⟨_, hok⟩
        injection hok with h; injection h with _ h; injection h with _ h; subst h
        simp [Expr.labels, checkExpr_labels he, checkExprs_labels hes]
      · cases h
      · cases h
    · cases h
  | .index e₁ e₂ ι, τ, k, m, h => by
    unfold checkExpr at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_error,
      except_bind_eq_ok] at h
    rcases h with ⟨⟨τ₁, k₁, m₁⟩, he₁, ⟨τ₂, k₂, m₂⟩, he₂, h⟩
    dsimp only at h
    have ih₁ := checkExpr_labels he₁
    have ih₂ := checkExpr_labels he₂
    split at h
    · simp only [except_ite_not_err, except_ite_bne_err] at h
      rcases h with ⟨_, _, hok⟩
      injection hok with h; injection h with _ h; injection h with _ h; subst h
      simp [Expr.labels, ih₁, ih₂]
    · rw [except_ite_not_err] at h
      rcases h with ⟨_, h⟩
      split at h
      · cases h
      · rw [except_bind_eq_ok] at h
        rcases h with ⟨md, _, h⟩
        rw [except_ite_not_err] at h
        rcases h with ⟨_, hok⟩
        injection hok with h; injection h with _ h; injection h with _ h; subst h
        simp [Expr.labels, ih₁, ih₂]
    · cases h
  | .newObj t es ι, τ, k, m, h => by
    unfold checkExpr at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_error,
      except_ite_not_err] at h
    rcases h with ⟨_, h⟩
    split at h
    · rw [except_ite_not_err] at h
      rcases h with ⟨_, h⟩
      split at h
      · cases h
      · rw [except_ite_not_err] at h
        rcases h with ⟨_, h⟩
        rw [except_bind_eq_ok] at h
        rcases h with ⟨⟨args, mArgs⟩, hes, h⟩
        dsimp only at h
        rw [except_ite_not_err] at h
        rcases h with ⟨_, hok⟩
        injection hok with h; injection h with _ h; injection h with _ h; subst h
        simp [Expr.labels, checkExprs_labels hes]
    · cases h
  | .newArr t e ι, τ, k, m, h => by
    unfold checkExpr at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_error,
      except_ite_not_err] at h
    rcases h with ⟨_, _, h⟩
    split at h
    · cases h
    · rw [except_bind_eq_ok] at h
      rcases h with ⟨⟨τe, ke, me⟩, he, h⟩
      dsimp only at h
      rw [except_ite_bne_err] at h
      rcases h with ⟨_, h⟩
      have ih := checkExpr_labels he
      split at h
      · rw [except_ite_err_then] at h
        rcases h with ⟨_, hok⟩
        injection hok with h; injection h with _ h; injection h with _ h; subst h
        simp [Expr.labels, ih]
      · injection h with h; injection h with _ h; injection h with _ h; subst h
        simp [Expr.labels, ih]

/--
Synthesized {lit}`DeltaMap` keys for an expression list match its AST labels.

$$`\dfrac{\mathrm{checkExprs}(\mathrm{fp}, \mathcal{C}, F, \Gamma, \bar{e}) = \mathsf{ok}\,(\mathit{args}, m)}{\mathrm{map}(\pi_1, m) = \mathrm{map}((F, \cdot), \mathrm{labels}(\bar{e}))}\;\textsf{(CheckExprs-Labels)}`

Proof. By mutual structural induction on $`\bar{e}` with {name}`checkExpr_labels`.
-/
theorem checkExprs_labels {fp : FlatProgram} {ct : ClassTable} {entry : FunEntry}
    {Γ : TyEnv} : ∀ {es : List Expr} {args : List (Ty × ValCat)} {m : DeltaMap},
    checkExprs fp ct entry Γ es = .ok (args, m) →
    m.map Prod.fst = (Expr.labelsList es).map (entry.sig, ·)
  | [], args, m, h => by
    unfold checkExprs at h
    injection h with h; injection h with _ h; subst h; rfl
  | e :: es, args, m, h => by
    unfold checkExprs at h
    simp only [bind, except_bind_eq_ok] at h
    rcases h with ⟨⟨τ, k, m₁⟩, he, ⟨rest, m₂⟩, hes, hok⟩
    dsimp only at hok
    injection hok with h; injection h with _ h; subst h
    simp [Expr.labelsList, checkExpr_labels he, checkExprs_labels hes]

end

mutual

/--
Synthesized {lit}`DeltaMap` keys for a command match its AST labels in order.

$$`\dfrac{\mathrm{checkCmd}(\mathrm{fp}, \mathcal{C}, F, \Gamma, c) = \mathsf{ok}\,(\Gamma', m)}{\mathrm{map}(\pi_1, m) = \mathrm{map}((F, \cdot), \mathrm{labels}(c))}\;\textsf{(CheckCmd-Labels)}`

Proof. By mutual structural induction on $`c` with {lit}`checkCmds_labels`,
invoking {name}`checkExpr_labels` on subexpressions. Every command concatenates
its subterm maps in the exact order of {name}`CoreCpp.Bare.Cmd.labels`, with
$`(\mathtt{delete}\ e)^\iota` prepending $`(F, \iota)`.
-/
theorem checkCmd_labels {fp : FlatProgram} {ct : ClassTable} {entry : FunEntry} :
    ∀ {Γ Γ' : TyEnv} {c : Cmd} {m : DeltaMap},
    checkCmd fp ct entry Γ c = .ok (Γ', m) →
    m.map Prod.fst = c.labels.map (entry.sig, ·)
  | Γ, Γ', .block cs, m, h => by
    unfold checkCmd at h
    simp only [bind, except_bind_eq_ok] at h
    rcases h with ⟨⟨Γ₁, m₁⟩, hcs, hok⟩
    dsimp only at hok
    injection hok with h; injection h with _ h; subst h
    exact checkCmds_labels hcs
  | Γ, Γ', .ite e t eBranch, m, h => by
    unfold checkCmd at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_error,
      except_bind_eq_ok, except_ite_bne_err] at h
    rcases h with ⟨⟨τ, k, mCond⟩, he, _, ⟨Γ₁, mT⟩, ht, ⟨Γ₂, mE⟩, heB, hok⟩
    dsimp only at hok
    injection hok with h; injection h with _ h; subst h
    simp [Cmd.labels, checkExpr_labels he, checkCmds_labels ht, checkCmds_labels heB]
  | Γ, Γ', .while e body, m, h => by
    unfold checkCmd at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_error,
      except_bind_eq_ok, except_ite_bne_err] at h
    rcases h with ⟨⟨τ, k, mCond⟩, he, _, ⟨Γ₁, mB⟩, hb, hok⟩
    dsimp only at hok
    injection hok with h; injection h with _ h; subst h
    simp [Cmd.labels, checkExpr_labels he, checkCmds_labels hb]
  | Γ, Γ', .retVoid, m, h => by
    unfold checkCmd at h
    simp only [throw, throwThe, MonadExceptOf.throw, except_ite_err_else] at h
    rcases h with ⟨_, hok⟩
    injection hok with h; injection h with _ h; subst h; rfl
  | Γ, Γ', .ret e, m, h => by
    unfold checkCmd at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_eq_ok] at h
    rcases h with ⟨⟨τe, ke, me⟩, he, h⟩
    dsimp only at h
    have ih := checkExpr_labels he
    split at h
    · rw [except_ite_err_else] at h
      rcases h with ⟨_, hok⟩
      injection hok with h; injection h with _ h; subst h; exact ih
    · split at h
      · split at h
        · injection h with h; injection h with _ h; subst h; exact ih
        · split at h <;> cases h
      · rw [except_ite_err_else] at h
        rcases h with ⟨_, hok⟩
        injection hok with h; injection h with _ h; subst h; exact ih
  | Γ, Γ', .decl τ x e, m, h => by
    unfold checkCmd at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_error,
      except_bind_eq_ok, except_ite_not_err] at h
    rcases h with ⟨_, _, ⟨τe, ke, me⟩, he, _, hok⟩
    dsimp only at hok
    injection hok with h; injection h with _ h; subst h
    exact checkExpr_labels he
  | Γ, Γ', .declRef τ x e, m, h => by
    unfold checkCmd at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_error,
      except_bind_eq_ok, except_ite_not_err, except_ite_or_bne_err] at h
    rcases h with ⟨_, _, ⟨τe, ke, me⟩, he, _, _, hok⟩
    dsimp only at hok
    injection hok with h; injection h with _ h; subst h
    exact checkExpr_labels he
  | Γ, Γ', .declAuto x e, m, h => by
    unfold checkCmd at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_error,
      except_bind_eq_ok, except_ite_not_err] at h
    rcases h with ⟨⟨τe, ke, me⟩, he, _, hok⟩
    dsimp only at hok
    injection hok with h; injection h with _ h; subst h
    exact checkExpr_labels he
  | Γ, Γ', .assign e₁ e₂, m, h => by
    unfold checkCmd at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_error,
      except_bind_eq_ok, except_ite_bne_err, except_ite_not_err] at h
    rcases h with ⟨⟨τ₁, k₁, m₁⟩, he₁, _, _, ⟨τ₂, k₂, m₂⟩, he₂, _, hok⟩
    dsimp only at hok
    injection hok with h; injection h with _ h; subst h
    simp [Cmd.labels, checkExpr_labels he₁, checkExpr_labels he₂]
  | Γ, Γ', .exprStmt e, m, h => by
    unfold checkCmd at h
    simp only [bind, except_bind_eq_ok] at h
    rcases h with ⟨⟨τ, k, me⟩, he, hok⟩
    dsimp only at hok
    injection hok with h; injection h with _ h; subst h
    exact checkExpr_labels he
  | Γ, Γ', .delete e ι, m, h => by
    unfold checkCmd at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_error,
      except_bind_eq_ok] at h
    rcases h with ⟨⟨τ, k, me⟩, he, h⟩
    dsimp only at h
    split at h
    · rw [except_ite_not_err] at h
      rcases h with ⟨_, h⟩
      split at h
      · cases h
      · rw [except_ite_not_err] at h
        rcases h with ⟨_, hok⟩
        injection hok with h; injection h with _ h; subst h
        simp [Cmd.labels, checkExpr_labels he]
    · cases h
  | Γ, Γ', .deleteArr e, m, h => by
    unfold checkCmd at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_eq_ok] at h
    rcases h with ⟨⟨τ, k, me⟩, he, h⟩
    dsimp only at h
    split at h
    · rw [except_ite_err_else] at h
      rcases h with ⟨_, hok⟩
      injection hok with h; injection h with _ h; subst h
      exact checkExpr_labels he
    · cases h

/--
Synthesized {lit}`DeltaMap` keys for a command list match its AST labels.

$$`\dfrac{\mathrm{checkCmds}(\mathrm{fp}, \mathcal{C}, F, \Gamma, \bar{c}) = \mathsf{ok}\,(\Gamma', m)}{\mathrm{map}(\pi_1, m) = \mathrm{map}((F, \cdot), \mathrm{labels}(\bar{c}))}\;\textsf{(CheckCmds-Labels)}`

Proof. By mutual structural induction on $`\bar{c}` with {name}`checkCmd_labels`.
-/
theorem checkCmds_labels {fp : FlatProgram} {ct : ClassTable} {entry : FunEntry} :
    ∀ {Γ Γ' : TyEnv} {cs : List Cmd} {m : DeltaMap},
    checkCmds fp ct entry Γ cs = .ok (Γ', m) →
    m.map Prod.fst = (Cmd.labelsList cs).map (entry.sig, ·)
  | Γ, Γ', [], m, h => by
    unfold checkCmds at h
    injection h with h; injection h with _ h; subst h; rfl
  | Γ, Γ', c :: cs, m, h => by
    unfold checkCmds at h
    simp only [bind, except_bind_eq_ok] at h
    rcases h with ⟨⟨Γ₁, m₁⟩, hc, ⟨Γ₂, m₂⟩, hcs, hok⟩
    dsimp only at hok
    injection hok with h; injection h with _ h; subst h
    simp [Cmd.labelsList, checkCmd_labels hc, checkCmds_labels hcs]

end

/--
Synthesized {lit}`DeltaMap` keys across all function table entries equal
$`\mathrm{labels}(\Phi)`.

$$`\dfrac{\mathrm{checkEntries}(\mathrm{fp}, \mathcal{C}, \Phi) = \mathsf{ok}\,m}{\mathrm{map}(\pi_1, m) = \mathrm{labels}(\Phi)}\;\textsf{(CheckEntries-Labels)}`

Proof. By structural induction on the list of entries, applying
{name}`checkCmds_labels` to each entry body and concatenating.
-/
theorem checkEntries_labels {fp : FlatProgram} {ct : ClassTable} :
    ∀ {entries : List FunEntry} {m : DeltaMap},
    checkEntries fp ct entries = .ok m →
    m.map Prod.fst = labelsOf entries
  | [], m, h => by
    unfold checkEntries at h
    injection h with h; subst h; rfl
  | entry :: rest, m, h => by
    unfold checkEntries at h
    simp only [bind, except_bind_eq_ok] at h
    rcases h with ⟨⟨Γ', m₁⟩, hcmds, m₂, hrest, hok⟩
    dsimp only at hok
    injection hok with h; subst h
    simp [labelsOf, checkCmds_labels hcmds, checkEntries_labels hrest]

/-! ## Expression and command soundness -/

mutual

/--
Soundness of executable expression type checking.

$$`\dfrac{\mathrm{checkExpr}(\mathrm{fp}, \mathcal{C}, F, \Gamma, e) = \mathsf{ok}\,(\tau, k, m) \qquad \forall (key, r) \in m,\ \Delta(key) = \mathsf{some}\,r}{\Gamma \vdash_{\Delta, F} e : \tau, k}\;\textsf{(CheckExpr-Sound)}`

Proof. By mutual structural induction on $`e` with {lit}`checkExprs_sound`.
At each expression constructor, invert the guards of
{name}`CoreCpp.Bare.Check.checkExpr`, project the agreement hypothesis
$`\forall (key, r) \in m,\ \Delta(key) = \mathsf{some}\,r` onto each subterm
map and onto the prepended label entry $`(F, \iota)` when present, convert
auxiliary checks via {name}`convertsBool_sound`, {name}`compositePtr?_sound`,
{name}`argsAcceptBool_sound`, {name}`accessibleBool_sound`,
{name}`resolveFn_sound` and {name}`resolveMethod_sound`, and apply the matching
constructor of {name}`CoreCpp.Bare.Static.HasType`.
-/
theorem checkExpr_sound {fp : FlatProgram} {ct : ClassTable} {entry : FunEntry}
    {Γ : TyEnv} : ∀ {e : Expr} {τ : Ty} {k : ValCat} {m : DeltaMap},
    checkExpr fp ct entry Γ e = .ok (τ, k, m) →
    ∀ (Δ : Delta), (∀ x ∈ m, Δ x.1 = some x.2) →
      HasType fp ct Δ entry Γ e τ k
  | .intLit z, τ, k, m, h, Δ, _ => by
    unfold checkExpr at h
    simp only [throw, throwThe, MonadExceptOf.throw, except_ite_err_else] at h
    rcases h with ⟨hz, hok⟩
    injection hok with h; injection h with hτ h; injection h with hk _
    subst hτ; subst hk
    exact .tIntLit Γ z hz
  | .boolLit b, τ, k, m, h, Δ, _ => by
    unfold checkExpr at h
    injection h with h; injection h with hτ h; injection h with hk _
    subst hτ; subst hk
    exact .tBoolLit Γ b
  | .nullptr, τ, k, m, h, Δ, _ => by
    unfold checkExpr at h
    injection h with h; injection h with hτ h; injection h with hk _
    subst hτ; subst hk
    exact .tNullptr Γ
  | .var x, τ, k, m, h, Δ, _ => by
    unfold checkExpr at h
    split at h
    · rename_i τ' hlook
      injection h with h; injection h with hτ h; injection h with hk _
      subst hτ; subst hk
      exact .tVar Γ x τ' hlook
    · cases h
  | .this, τ, k, m, h, Δ, _ => by
    unfold checkExpr at h
    split at h
    · rename_i C hown
      injection h with h; injection h with hτ h; injection h with hk _
      subst hτ; subst hk
      exact .tThis Γ C hown
    · cases h
  | .unop op e, τ, k, m, h, Δ, hΔ => by
    cases op with
    | neg =>
      unfold checkExpr at h
      simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_eq_ok,
        except_ite_err_else] at h
      rcases h with ⟨⟨τ₁, k₁, m₁⟩, he, hτ₁, hok⟩
      dsimp only at hτ₁ hok
      have hτ₁ : τ₁ = .int := eq_of_beq hτ₁
      subst hτ₁
      injection hok with h; injection h with hτ h; injection h with hk hm
      subst hτ; subst hk; subst hm
      exact .tNeg Γ e k₁ (checkExpr_sound he Δ hΔ)
    | not =>
      unfold checkExpr at h
      simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_eq_ok,
        except_ite_err_else] at h
      rcases h with ⟨⟨τ₁, k₁, m₁⟩, he, hτ₁, hok⟩
      dsimp only at hτ₁ hok
      have hτ₁ : τ₁ = .bool := eq_of_beq hτ₁
      subst hτ₁
      injection hok with h; injection h with hτ h; injection h with hk hm
      subst hτ; subst hk; subst hm
      exact .tNot Γ e k₁ (checkExpr_sound he Δ hΔ)
  | .deref e, τ, k, m, h, Δ, hΔ => by
    unfold checkExpr at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_eq_ok] at h
    rcases h with ⟨⟨τ₁, k₁, m₁⟩, he, h⟩
    dsimp only at h
    split at h
    · rename_i t
      rw [except_ite_err_else] at h
      rcases h with ⟨hval, hok⟩
      injection hok with h; injection h with hτ h; injection h with hk hm
      subst hτ; subst hk; subst hm
      exact .tDeref Γ e t k₁ (checkExpr_sound he Δ hΔ) hval
    · cases h
  | .field e g, τ, k, m, h, Δ, hΔ => by
    unfold checkExpr at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_error,
      except_bind_eq_ok] at h
    rcases h with ⟨⟨τ₁, k₁, m₁⟩, he, h⟩
    dsimp only at h
    split at h
    · rename_i qn ts
      rw [except_ite_not_err] at h
      rcases h with ⟨hcompOk, h⟩
      split at h
      · rename_i S fi hmem
        rw [except_ite_not_err] at h
        rcases h with ⟨haccOk, hok⟩
        injection hok with h; injection h with hτ h; injection h with hk hm
        subst hτ; subst hk; subst hm
        exact .tField Γ e ⟨qn, ts⟩ S k₁ g fi (checkExpr_sound he Δ hΔ) hcompOk hmem
          (accessibleBool_sound haccOk)
      · cases h
      · cases h
    · cases h
  | .binop op e₁ e₂ ι, τ, k, m, h, Δ, hΔ => by
    unfold checkExpr at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_error,
      except_bind_eq_ok] at h
    rcases h with ⟨⟨τ₁, k₁, m₁⟩, he₁, ⟨τ₂, k₂, m₂⟩, he₂, h⟩
    dsimp only at h
    split at h
    · rename_i qn ts
      rw [except_ite_not_err] at h
      rcases h with ⟨hcompOk, h⟩
      split at h
      · cases h
      · rename_i S ms hop
        rw [except_bind_eq_ok] at h
        rcases h with ⟨md, hres, h⟩
        rw [except_ite_not_err] at h
        rcases h with ⟨haccOk, hok⟩
        injection hok with h; injection h with hτ h; injection h with hk hm
        subst hτ; subst hk; subst hm
        have hΔ₁ : ∀ x ∈ m₁, Δ x.1 = some x.2 := fun x hx =>
          hΔ x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
        have hΔ₂ : ∀ x ∈ m₂, Δ x.1 = some x.2 := fun x hx =>
          hΔ x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
        have hΔι : Δ (entry.sig, ι) = some (.opMember (.method S (.op op) md.paramTys)) :=
          hΔ _ List.mem_cons_self
        exact .tBinOpMember Γ op e₁ e₂ ⟨qn, ts⟩ S k₁ k₂ τ₂ ms md ι
          (checkExpr_sound he₁ Δ hΔ₁) hcompOk (checkExpr_sound he₂ Δ hΔ₂) hop
          (resolveMethod_sound hres) (accessibleBool_sound haccOk) hΔι
    · split at h
      · rename_i harith
        rw [except_ite_err_else] at h
        rcases h with ⟨hint, hok⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hint
        rcases hint with ⟨rfl, rfl⟩
        injection hok with h; injection h with hτ h; injection h with hk hm
        subst hτ; subst hk; subst hm
        have hΔ₁ : ∀ x ∈ m₁, Δ x.1 = some x.2 := fun x hx =>
          hΔ x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
        have hΔ₂ : ∀ x ∈ m₂, Δ x.1 = some x.2 := fun x hx =>
          hΔ x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
        have hΔι : Δ (entry.sig, ι) = some (.builtinOp op) := hΔ _ List.mem_cons_self
        exact .tBinOpArith Γ op e₁ e₂ k₁ k₂ ι harith
          (checkExpr_sound he₁ Δ hΔ₁) (checkExpr_sound he₂ Δ hΔ₂) hΔι
      · split at h
        · rename_i hrel
          rw [except_ite_err_else] at h
          rcases h with ⟨hint, hok⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at hint
          rcases hint with ⟨rfl, rfl⟩
          injection hok with h; injection h with hτ h; injection h with hk hm
          subst hτ; subst hk; subst hm
          have hΔ₁ : ∀ x ∈ m₁, Δ x.1 = some x.2 := fun x hx =>
            hΔ x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
          have hΔ₂ : ∀ x ∈ m₂, Δ x.1 = some x.2 := fun x hx =>
            hΔ x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
          have hΔι : Δ (entry.sig, ι) = some (.builtinOp op) := hΔ _ List.mem_cons_self
          exact .tBinOpRel Γ op e₁ e₂ k₁ k₂ ι hrel
            (checkExpr_sound he₁ Δ hΔ₁) (checkExpr_sound he₂ Δ hΔ₂) hΔι
        · split at h
          · rename_i heqOp
            split at h
            · rename_i hbasic
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hbasic
              rcases hbasic with ⟨hτ₁, rfl⟩
              injection h with h; injection h with hτ h; injection h with hk hm
              subst hτ; subst hk; subst hm
              have hΔ₁ : ∀ x ∈ m₁, Δ x.1 = some x.2 := fun x hx =>
                hΔ x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
              have hΔ₂ : ∀ x ∈ m₂, Δ x.1 = some x.2 := fun x hx =>
                hΔ x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
              have hΔι : Δ (entry.sig, ι) = some (.builtinOp op) := hΔ _ List.mem_cons_self
              have hbasic' : τ₁ = .int ∨ τ₁ = .bool ∨ τ₁ = .nullT := by
                rcases hτ₁ with (h1 | h2) | h3
                · exact Or.inl h1
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr h3)
              exact .tBinOpEqBasic Γ op e₁ e₂ τ₁ k₁ k₂ ι heqOp hbasic'
                (checkExpr_sound he₁ Δ hΔ₁) (checkExpr_sound he₂ Δ hΔ₂) hΔι
            · split at h
              · rename_i τc hcompPtr
                injection h with h; injection h with hτ h; injection h with hk hm
                subst hτ; subst hk; subst hm
                have hΔ₁ : ∀ x ∈ m₁, Δ x.1 = some x.2 := fun x hx =>
                  hΔ x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
                have hΔ₂ : ∀ x ∈ m₂, Δ x.1 = some x.2 := fun x hx =>
                  hΔ x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
                have hΔι : Δ (entry.sig, ι) = some (.builtinOp op) := hΔ _ List.mem_cons_self
                exact .tBinOpEqPtr Γ op e₁ e₂ τ₁ τ₂ τc k₁ k₂ ι heqOp
                  (checkExpr_sound he₁ Δ hΔ₁) (checkExpr_sound he₂ Δ hΔ₂)
                  (compositePtr?_sound hcompPtr) hΔι
              · cases h
          · cases h
  | .and e₁ e₂, τ, k, m, h, Δ, hΔ => by
    unfold checkExpr at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_eq_ok,
      except_ite_err_else] at h
    rcases h with ⟨⟨τ₁, k₁, m₁⟩, he₁, ⟨τ₂, k₂, m₂⟩, he₂, hbool, hok⟩
    dsimp only at hbool hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hbool
    rcases hbool with ⟨rfl, rfl⟩
    injection hok with h; injection h with hτ h; injection h with hk hm
    subst hτ; subst hk; subst hm
    have hΔ₁ : ∀ x ∈ m₁, Δ x.1 = some x.2 := fun x hx => hΔ x (List.mem_append_left _ hx)
    have hΔ₂ : ∀ x ∈ m₂, Δ x.1 = some x.2 := fun x hx => hΔ x (List.mem_append_right _ hx)
    exact .tAnd Γ e₁ e₂ k₁ k₂ (checkExpr_sound he₁ Δ hΔ₁) (checkExpr_sound he₂ Δ hΔ₂)
  | .or e₁ e₂, τ, k, m, h, Δ, hΔ => by
    unfold checkExpr at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_eq_ok,
      except_ite_err_else] at h
    rcases h with ⟨⟨τ₁, k₁, m₁⟩, he₁, ⟨τ₂, k₂, m₂⟩, he₂, hbool, hok⟩
    dsimp only at hbool hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hbool
    rcases hbool with ⟨rfl, rfl⟩
    injection hok with h; injection h with hτ h; injection h with hk hm
    subst hτ; subst hk; subst hm
    have hΔ₁ : ∀ x ∈ m₁, Δ x.1 = some x.2 := fun x hx => hΔ x (List.mem_append_left _ hx)
    have hΔ₂ : ∀ x ∈ m₂, Δ x.1 = some x.2 := fun x hx => hΔ x (List.mem_append_right _ hx)
    exact .tOr Γ e₁ e₂ k₁ k₂ (checkExpr_sound he₁ Δ hΔ₁) (checkExpr_sound he₂ Δ hΔ₂)
  | .cond e₁ e₂ e₃ ι, τ, k, m, h, Δ, hΔ => by
    unfold checkExpr at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_error,
      except_bind_eq_ok, except_ite_bne_err] at h
    rcases h with ⟨⟨τ₁, k₁, m₁⟩, he₁, hτ₁, ⟨τ₂, k₂, m₂⟩, he₂, ⟨τ₃, k₃, m₃⟩, he₃, h⟩
    dsimp only at hτ₁ h
    subst hτ₁
    split at h
    · rename_i hvoid
      simp only [Bool.and_eq_true, beq_iff_eq] at hvoid
      rcases hvoid with ⟨rfl, rfl⟩
      injection h with h; injection h with hτ h; injection h with hk hm
      subst hτ; subst hk; subst hm
      have hΔ₁ : ∀ x ∈ m₁, Δ x.1 = some x.2 := fun x hx =>
        hΔ x (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hx)))
      have hΔ₂ : ∀ x ∈ m₂, Δ x.1 = some x.2 := fun x hx =>
        hΔ x (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hx)))
      have hΔ₃ : ∀ x ∈ m₃, Δ x.1 = some x.2 := fun x hx =>
        hΔ x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
      have hΔι : Δ (entry.sig, ι) = some (.condCat .pr) := hΔ _ List.mem_cons_self
      exact .tCondVoid Γ e₁ e₂ e₃ k₁ k₂ k₃ ι
        (checkExpr_sound he₁ Δ hΔ₁) (checkExpr_sound he₂ Δ hΔ₂) (checkExpr_sound he₃ Δ hΔ₃) hΔι
    · split at h
      · rename_i hlv
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hlv
        rcases hlv with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hneVoid⟩
        injection h with h; injection h with hτ h; injection h with hk hm
        subst hτ; subst hk; subst hm
        have hΔ₁ : ∀ x ∈ m₁, Δ x.1 = some x.2 := fun x hx =>
          hΔ x (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hx)))
        have hΔ₂ : ∀ x ∈ m₂, Δ x.1 = some x.2 := fun x hx =>
          hΔ x (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hx)))
        have hΔ₃ : ∀ x ∈ m₃, Δ x.1 = some x.2 := fun x hx =>
          hΔ x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
        have hΔι : Δ (entry.sig, ι) = some (.condCat .lv) := hΔ _ List.mem_cons_self
        exact .tCondLval Γ e₁ e₂ e₃ τ₂ k₁ ι
          (checkExpr_sound he₁ Δ hΔ₁) (checkExpr_sound he₂ Δ hΔ₂) (checkExpr_sound he₃ Δ hΔ₃)
          hneVoid hΔι
      · rename_i hnotLv
        split at h
        · rename_i hbasic
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hbasic
          rcases hbasic with ⟨hτ₂, rfl⟩
          injection h with h; injection h with hτ h; injection h with hk hm
          subst hτ; subst hk; subst hm
          have hΔ₁ : ∀ x ∈ m₁, Δ x.1 = some x.2 := fun x hx =>
            hΔ x (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hx)))
          have hΔ₂ : ∀ x ∈ m₂, Δ x.1 = some x.2 := fun x hx =>
            hΔ x (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hx)))
          have hΔ₃ : ∀ x ∈ m₃, Δ x.1 = some x.2 := fun x hx =>
            hΔ x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
          have hΔι : Δ (entry.sig, ι) = some (.condCat .pr) := hΔ _ List.mem_cons_self
          have hbasic' : τ₂ = .int ∨ τ₂ = .bool ∨ τ₂ = .nullT := by
            rcases hτ₂ with (h1 | h2) | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr h3)
          have hneVoid : τ₂ ≠ .void := by
            rcases hbasic' with rfl | rfl | rfl <;> intro heq <;> cases heq
          have hnotBothLv : ¬(k₂ = .lv ∧ k₃ = .lv) := by
            rintro ⟨rfl, rfl⟩
            apply hnotLv
            simp [hneVoid]
          exact .tCondPrBasic Γ e₁ e₂ e₃ τ₂ k₁ k₂ k₃ ι
            (checkExpr_sound he₁ Δ hΔ₁) (checkExpr_sound he₂ Δ hΔ₂) (checkExpr_sound he₃ Δ hΔ₃)
            hbasic' hnotBothLv hΔι
        · split at h
          · rename_i τc hcompPtr
            injection h with h; injection h with hτ h; injection h with hk hm
            subst hτ; subst hk; subst hm
            have hΔ₁ : ∀ x ∈ m₁, Δ x.1 = some x.2 := fun x hx =>
              hΔ x (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hx)))
            have hΔ₂ : ∀ x ∈ m₂, Δ x.1 = some x.2 := fun x hx =>
              hΔ x (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hx)))
            have hΔ₃ : ∀ x ∈ m₃, Δ x.1 = some x.2 := fun x hx =>
              hΔ x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
            have hΔι : Δ (entry.sig, ι) = some (.condCat .pr) := hΔ _ List.mem_cons_self
            have hcp := compositePtr?_sound hcompPtr
            have hneVoid := CompositePtr.left_ne_void hcp
            have hnotLv' : ¬(τ₂ = τ₃ ∧ k₂ = .lv ∧ k₃ = .lv) := by
              rintro ⟨rfl, rfl, rfl⟩
              apply hnotLv
              simp [hneVoid]
            exact .tCondPrPtr Γ e₁ e₂ e₃ τ₂ τ₃ τc k₁ k₂ k₃ ι
              (checkExpr_sound he₁ Δ hΔ₁) (checkExpr_sound he₂ Δ hΔ₂) (checkExpr_sound he₃ Δ hΔ₃)
              hcp hnotLv' hΔι
          · cases h
  | .call f es ι, τ, k, m, h, Δ, hΔ => by
    unfold checkExpr at h
    simp only [bind, except_bind_eq_ok] at h
    rcases h with ⟨⟨args, mArgs⟩, hes, ⟨ps, ret⟩, hres, hok⟩
    dsimp only at hres hok
    injection hok with h; injection h with hτ h; injection h with hk hm
    subst hτ; subst hk; subst hm
    have hΔa : ∀ x ∈ mArgs, Δ x.1 = some x.2 := fun x hx => hΔ x (List.mem_cons_of_mem _ hx)
    have hΔι : Δ (entry.sig, ι) = some (.fnCall (.fn f ps)) := hΔ _ List.mem_cons_self
    exact .tCall Γ f es args ps ret ι (checkExprs_sound hes Δ hΔa) (resolveFn_sound hres) hΔι
  | .methodCall e mName es ι, τ, k, m, h, Δ, hΔ => by
    unfold checkExpr at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_error,
      except_bind_eq_ok] at h
    rcases h with ⟨⟨τ₁, k₁, mRecv⟩, he, h⟩
    dsimp only at h
    split at h
    · rename_i qn ts
      rw [except_ite_not_err] at h
      rcases h with ⟨hcompOk, h⟩
      rw [except_bind_eq_ok] at h
      rcases h with ⟨⟨args, mArgs⟩, hes, h⟩
      dsimp only at h
      split at h
      · rename_i S ms hmem
        rw [except_bind_eq_ok] at h
        rcases h with ⟨md, hres, h⟩
        rw [except_ite_not_err] at h
        rcases h with ⟨haccOk, hok⟩
        injection hok with h; injection h with hτ h; injection h with hk hm
        subst hτ; subst hk; subst hm
        have hΔr : ∀ x ∈ mRecv, Δ x.1 = some x.2 := fun x hx =>
          hΔ x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
        have hΔa : ∀ x ∈ mArgs, Δ x.1 = some x.2 := fun x hx =>
          hΔ x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
        have hΔι := hΔ _ List.mem_cons_self
        exact .tMethodCall Γ e ⟨qn, ts⟩ S k₁ mName es args ms md ι
          (checkExpr_sound he Δ hΔr) hcompOk (checkExprs_sound hes Δ hΔa) hmem
          (resolveMethod_sound hres) (accessibleBool_sound haccOk) hΔι
      · cases h
      · cases h
    · cases h
  | .index e₁ e₂ ι, τ, k, m, h, Δ, hΔ => by
    unfold checkExpr at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_error,
      except_bind_eq_ok] at h
    rcases h with ⟨⟨τ₁, k₁, m₁⟩, he₁, ⟨τ₂, k₂, m₂⟩, he₂, h⟩
    dsimp only at h
    split at h
    · rename_i t
      simp only [except_ite_not_err, except_ite_bne_err] at h
      rcases h with ⟨hvalOk, hτ₂, hok⟩
      subst hτ₂
      injection hok with h; injection h with hτ h; injection h with hk hm
      subst hτ; subst hk; subst hm
      have hΔ₁ : ∀ x ∈ m₁, Δ x.1 = some x.2 := fun x hx =>
        hΔ x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
      have hΔ₂ : ∀ x ∈ m₂, Δ x.1 = some x.2 := fun x hx =>
        hΔ x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
      have hΔι : Δ (entry.sig, ι) = some .builtinSub := hΔ _ List.mem_cons_self
      exact .tIndexBuiltin Γ e₁ e₂ t k₁ k₂ ι
        (checkExpr_sound he₁ Δ hΔ₁) hvalOk (checkExpr_sound he₂ Δ hΔ₂) hΔι
    · rename_i qn ts
      rw [except_ite_not_err] at h
      rcases h with ⟨hcompOk, h⟩
      split at h
      · cases h
      · rename_i S ms hop
        rw [except_bind_eq_ok] at h
        rcases h with ⟨md, hres, h⟩
        rw [except_ite_not_err] at h
        rcases h with ⟨haccOk, hok⟩
        injection hok with h; injection h with hτ h; injection h with hk hm
        subst hτ; subst hk; subst hm
        have hΔ₁ : ∀ x ∈ m₁, Δ x.1 = some x.2 := fun x hx =>
          hΔ x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
        have hΔ₂ : ∀ x ∈ m₂, Δ x.1 = some x.2 := fun x hx =>
          hΔ x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
        have hΔι : Δ (entry.sig, ι) = some (.subMember (.method S .index md.paramTys)) :=
          hΔ _ List.mem_cons_self
        exact .tIndexMember Γ e₁ e₂ ⟨qn, ts⟩ S k₁ k₂ τ₂ ms md ι
          (checkExpr_sound he₁ Δ hΔ₁) hcompOk (checkExpr_sound he₂ Δ hΔ₂) hop
          (resolveMethod_sound hres) (accessibleBool_sound haccOk) hΔι
    · cases h
  | .newObj t es ι, τ, k, m, h, Δ, hΔ => by
    unfold checkExpr at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_error,
      except_ite_not_err] at h
    rcases h with ⟨hdeclOk, h⟩
    split at h
    · rename_i qn ts hsub
      rw [except_ite_not_err] at h
      rcases h with ⟨hcompOk, h⟩
      split at h
      · cases h
      · rename_i ctor hctor
        rw [except_ite_not_err] at h
        rcases h with ⟨haccOk, h⟩
        rw [except_bind_eq_ok] at h
        rcases h with ⟨⟨args, mArgs⟩, hes, h⟩
        dsimp only at h
        rw [except_ite_not_err] at h
        rcases h with ⟨hargsOk, hok⟩
        injection hok with h; injection h with hτ h; injection h with hk hm
        subst hτ; subst hk; subst hm
        have hΔa : ∀ x ∈ mArgs, Δ x.1 = some x.2 := fun x hx => hΔ x (List.mem_cons_of_mem _ hx)
        have hΔι : Δ (entry.sig, ι) = some (.newObj ⟨qn, ts⟩) := hΔ _ List.mem_cons_self
        exact .tNewObj Γ t ⟨qn, ts⟩ ctor es args ι hdeclOk hsub hcompOk hctor
          (accessibleBool_sound haccOk) (checkExprs_sound hes Δ hΔa)
          (argsAcceptBool_sound hargsOk) hΔι
    · cases h
  | .newArr t e ι, τ, k, m, h, Δ, hΔ => by
    unfold checkExpr at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_error,
      except_ite_not_err] at h
    rcases h with ⟨hdeclOk, hvalOk, h⟩
    split at h
    · cases h
    · rename_i iv hiv
      rw [except_bind_eq_ok] at h
      rcases h with ⟨⟨τe, ke, me⟩, he, h⟩
      dsimp only at h
      rw [except_ite_bne_err] at h
      rcases h with ⟨hτe, h⟩
      subst hτe
      split at h
      · rename_i n hconst
        rw [except_ite_err_then] at h
        rcases h with ⟨hneg, hok⟩
        injection hok with h; injection h with hτ h; injection h with hk hm
        subst hτ; subst hk; subst hm
        have hΔe : ∀ x ∈ me, Δ x.1 = some x.2 := fun x hx => hΔ x (List.mem_cons_of_mem _ hx)
        have hΔι : Δ (entry.sig, ι) = some (.newArr iv) := hΔ _ List.mem_cons_self
        have hnonneg : ∀ n', constEval e = some (.int n') → 0 ≤ n' := by
          intro n' hn'
          rw [hconst] at hn'
          injection hn' with hn'
          injection hn' with hn'
          subst hn'
          omega
        exact .tNewArr Γ t (t.subst entry.tSubst) iv e ke ι hdeclOk rfl hvalOk hiv
          (checkExpr_sound he Δ hΔe) hnonneg hΔι
      · rename_i hnotInt
        injection h with h; injection h with hτ h; injection h with hk hm
        subst hτ; subst hk; subst hm
        have hΔe : ∀ x ∈ me, Δ x.1 = some x.2 := fun x hx => hΔ x (List.mem_cons_of_mem _ hx)
        have hΔι : Δ (entry.sig, ι) = some (.newArr iv) := hΔ _ List.mem_cons_self
        have hnonneg : ∀ n', constEval e = some (.int n') → 0 ≤ n' := by
          intro n' hn'
          exact absurd hn' (hnotInt n')
        exact .tNewArr Γ t (t.subst entry.tSubst) iv e ke ι hdeclOk rfl hvalOk hiv
          (checkExpr_sound he Δ hΔe) hnonneg hΔι

/--
Soundness of executable expression list type checking.

$$`\dfrac{\mathrm{checkExprs}(\mathrm{fp}, \mathcal{C}, F, \Gamma, \bar{e}) = \mathsf{ok}\,(\mathit{args}, m) \qquad \forall (key, r) \in m,\ \Delta(key) = \mathsf{some}\,r}{\Gamma \vdash_{\Delta, F} \bar{e} :^* \mathit{args}}\;\textsf{(CheckExprs-Sound)}`

Proof. By mutual structural induction on $`\bar{e}` with {name}`checkExpr_sound`,
splitting the agreement hypothesis across map concatenation in the cons case.
-/
theorem checkExprs_sound {fp : FlatProgram} {ct : ClassTable} {entry : FunEntry}
    {Γ : TyEnv} : ∀ {es : List Expr} {args : List (Ty × ValCat)} {m : DeltaMap},
    checkExprs fp ct entry Γ es = .ok (args, m) →
    ∀ (Δ : Delta), (∀ x ∈ m, Δ x.1 = some x.2) →
      ExprsType fp ct Δ entry Γ es args
  | [], args, m, h, Δ, _ => by
    unfold checkExprs at h
    injection h with h; injection h with hargs _; subst hargs
    exact .nil Γ
  | e :: es, args, m, h, Δ, hΔ => by
    unfold checkExprs at h
    simp only [bind, except_bind_eq_ok] at h
    rcases h with ⟨⟨τ, k, m₁⟩, he, ⟨rest, m₂⟩, hes, hok⟩
    dsimp only at hok
    injection hok with h; injection h with hargs hm; subst hargs; subst hm
    have hΔ₁ : ∀ x ∈ m₁, Δ x.1 = some x.2 := fun x hx => hΔ x (List.mem_append_left _ hx)
    have hΔ₂ : ∀ x ∈ m₂, Δ x.1 = some x.2 := fun x hx => hΔ x (List.mem_append_right _ hx)
    exact .cons Γ e es τ k rest (checkExpr_sound he Δ hΔ₁) (checkExprs_sound hes Δ hΔ₂)

end

mutual

/--
Soundness of executable command type checking.

$$`\dfrac{\mathrm{checkCmd}(\mathrm{fp}, \mathcal{C}, F, \Gamma, c) = \mathsf{ok}\,(\Gamma', m) \qquad \forall (key, r) \in m,\ \Delta(key) = \mathsf{some}\,r}{\Gamma \vdash_{\Delta, F} c \dashv \Gamma'}\;\textsf{(CheckCmd-Sound)}`

Proof. By mutual structural induction on $`c` with {lit}`checkCmds_sound`,
applying {name}`checkExpr_sound` to subexpressions, {name}`convertsBool_sound`
and {name}`accessibleBool_sound` to side conditions, and splitting the
agreement hypothesis over concatenated maps and any prepended label entry on
$`(\mathtt{delete}\ e)^\iota`.
-/
theorem checkCmd_sound {fp : FlatProgram} {ct : ClassTable} {entry : FunEntry} :
    ∀ {Γ Γ' : TyEnv} {c : Cmd} {m : DeltaMap},
    checkCmd fp ct entry Γ c = .ok (Γ', m) →
    ∀ (Δ : Delta), (∀ x ∈ m, Δ x.1 = some x.2) →
      CmdCheck fp ct Δ entry Γ c Γ'
  | Γ, Γ', .block cs, m, h, Δ, hΔ => by
    unfold checkCmd at h
    simp only [bind, except_bind_eq_ok] at h
    rcases h with ⟨⟨Γ₁, m₁⟩, hcs, hok⟩
    dsimp only at hok
    injection hok with h; injection h with hΓ hm; subst hΓ; subst hm
    exact .tBlock Γ Γ₁ cs (checkCmds_sound hcs Δ hΔ)
  | Γ, Γ', .ite e t eBranch, m, h, Δ, hΔ => by
    unfold checkCmd at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_error,
      except_bind_eq_ok, except_ite_bne_err] at h
    rcases h with ⟨⟨τ, k, mCond⟩, he, hτ, ⟨Γ₁, mT⟩, ht, ⟨Γ₂, mE⟩, heB, hok⟩
    dsimp only at hτ hok
    subst hτ
    injection hok with h; injection h with hΓ hm; subst hΓ; subst hm
    have hΔc : ∀ x ∈ mCond, Δ x.1 = some x.2 := fun x hx =>
      hΔ x (List.mem_append_left _ (List.mem_append_left _ hx))
    have hΔt : ∀ x ∈ mT, Δ x.1 = some x.2 := fun x hx =>
      hΔ x (List.mem_append_left _ (List.mem_append_right _ hx))
    have hΔe : ∀ x ∈ mE, Δ x.1 = some x.2 := fun x hx =>
      hΔ x (List.mem_append_right _ hx)
    exact .tIte Γ Γ₁ Γ₂ e k t eBranch
      (checkExpr_sound he Δ hΔc) (checkCmds_sound ht Δ hΔt) (checkCmds_sound heB Δ hΔe)
  | Γ, Γ', .while e body, m, h, Δ, hΔ => by
    unfold checkCmd at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_error,
      except_bind_eq_ok, except_ite_bne_err] at h
    rcases h with ⟨⟨τ, k, mCond⟩, he, hτ, ⟨Γ₁, mB⟩, hb, hok⟩
    dsimp only at hτ hok
    subst hτ
    injection hok with h; injection h with hΓ hm; subst hΓ; subst hm
    have hΔc : ∀ x ∈ mCond, Δ x.1 = some x.2 := fun x hx => hΔ x (List.mem_append_left _ hx)
    have hΔb : ∀ x ∈ mB, Δ x.1 = some x.2 := fun x hx => hΔ x (List.mem_append_right _ hx)
    exact .tWhile Γ Γ₁ e k body (checkExpr_sound he Δ hΔc) (checkCmds_sound hb Δ hΔb)
  | Γ, Γ', .retVoid, m, h, Δ, _ => by
    unfold checkCmd at h
    simp only [throw, throwThe, MonadExceptOf.throw, except_ite_err_else] at h
    rcases h with ⟨hret, hok⟩
    injection hok with h; injection h with hΓ _; subst hΓ
    exact .tRetVoid Γ (eq_of_beq hret)
  | Γ, Γ', .ret e, m, h, Δ, hΔ => by
    unfold checkCmd at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_eq_ok] at h
    rcases h with ⟨⟨τe, ke, me⟩, he, h⟩
    dsimp only at h
    split at h
    · rename_i hbyRef
      rw [except_ite_err_else] at h
      rcases h with ⟨hlv, hok⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hlv
      rcases hlv with ⟨rfl, rfl⟩
      injection hok with h; injection h with hΓ hm; subst hΓ; subst hm
      have hret : entry.ret = ⟨entry.ret.ty, true⟩ := by
        cases hr : entry.ret with | mk ty br =>
        simp [hr] at hbyRef; simp [hbyRef]
      exact .tRetRef Γ e entry.ret.ty hret (checkExpr_sound he Δ hΔ)
    · rename_i hnotRef
      simp only [Bool.not_eq_true] at hnotRef
      split at h
      · rename_i hvoid
        have hvoid : entry.ret.ty = .void := eq_of_beq hvoid
        split at h
        · rename_i hokCond
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hokCond
          rcases hokCond with ⟨hcd, rfl⟩
          injection h with h; injection h with hΓ hm; subst hΓ; subst hm
          have hret : entry.ret = ⟨.void, false⟩ := by
            cases hr : entry.ret with | mk ty br =>
            simp [hr] at hnotRef hvoid; simp [hnotRef, hvoid]
          exact .tRetVoidExpr Γ e ke hret hcd (checkExpr_sound he Δ hΔ)
        · split at h <;> cases h
      · rename_i hnotVoid
        simp only [beq_iff_eq] at hnotVoid
        rw [except_ite_err_else] at h
        rcases h with ⟨hconv, hok⟩
        injection hok with h; injection h with hΓ hm; subst hΓ; subst hm
        have hret : entry.ret = ⟨entry.ret.ty, false⟩ := by
          cases hr : entry.ret with | mk ty br =>
          simp [hr] at hnotRef; simp [hnotRef]
        exact .tRetVal Γ e entry.ret.ty τe ke hret hnotVoid
          (checkExpr_sound he Δ hΔ) (convertsBool_sound hconv)
  | Γ, Γ', .decl τ x e, m, h, Δ, hΔ => by
    unfold checkCmd at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_error,
      except_bind_eq_ok, except_ite_not_err] at h
    rcases h with ⟨hdeclOk, hvalOk, ⟨τe, ke, me⟩, he, hconvOk, hok⟩
    dsimp only at hconvOk hok
    injection hok with h; injection h with hΓ hm; subst hΓ; subst hm
    exact .tDecl Γ τ (τ.subst entry.tSubst) τe x e ke hdeclOk rfl hvalOk
      (checkExpr_sound he Δ hΔ) (convertsBool_sound hconvOk)
  | Γ, Γ', .declRef τ x e, m, h, Δ, hΔ => by
    unfold checkCmd at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_error,
      except_bind_eq_ok, except_ite_not_err, except_ite_or_bne_err] at h
    rcases h with ⟨hdeclOk, hvalOk, ⟨τe, ke, me⟩, he, hk, hτe, hok⟩
    dsimp only at hk hτe hok
    subst hk; subst hτe
    injection hok with h; injection h with hΓ hm; subst hΓ; subst hm
    exact .tDeclRef Γ τ (τ.subst entry.tSubst) x e hdeclOk rfl hvalOk (checkExpr_sound he Δ hΔ)
  | Γ, Γ', .declAuto x e, m, h, Δ, hΔ => by
    unfold checkCmd at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_error,
      except_bind_eq_ok, except_ite_not_err] at h
    rcases h with ⟨⟨τe, ke, me⟩, he, hvalOk, hok⟩
    dsimp only at hvalOk hok
    injection hok with h; injection h with hΓ hm; subst hΓ; subst hm
    exact .tDeclAuto Γ x e τe ke (checkExpr_sound he Δ hΔ) hvalOk
  | Γ, Γ', .assign e₁ e₂, m, h, Δ, hΔ => by
    unfold checkCmd at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_error,
      except_bind_eq_ok, except_ite_bne_err, except_ite_not_err] at h
    rcases h with ⟨⟨τ₁, k₁, m₁⟩, he₁, hk₁, hvalOk, ⟨τ₂, k₂, m₂⟩, he₂, hconvOk, hok⟩
    dsimp only at hk₁ hvalOk hconvOk hok
    subst hk₁
    injection hok with h; injection h with hΓ hm; subst hΓ; subst hm
    have hΔ₁ : ∀ x ∈ m₁, Δ x.1 = some x.2 := fun x hx => hΔ x (List.mem_append_left _ hx)
    have hΔ₂ : ∀ x ∈ m₂, Δ x.1 = some x.2 := fun x hx => hΔ x (List.mem_append_right _ hx)
    exact .tAssign Γ e₁ e₂ τ₁ τ₂ k₂ (checkExpr_sound he₁ Δ hΔ₁) hvalOk
      (checkExpr_sound he₂ Δ hΔ₂) (convertsBool_sound hconvOk)
  | Γ, Γ', .exprStmt e, m, h, Δ, hΔ => by
    unfold checkCmd at h
    simp only [bind, except_bind_eq_ok] at h
    rcases h with ⟨⟨τ, k, me⟩, he, hok⟩
    dsimp only at hok
    injection hok with h; injection h with hΓ hm; subst hΓ; subst hm
    exact .tExprStmt Γ e τ k (checkExpr_sound he Δ hΔ)
  | Γ, Γ', .delete e ι, m, h, Δ, hΔ => by
    unfold checkCmd at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_error,
      except_bind_eq_ok] at h
    rcases h with ⟨⟨τ, k, me⟩, he, h⟩
    dsimp only at h
    split at h
    · rename_i qn ts
      rw [except_ite_not_err] at h
      rcases h with ⟨hcompOk, h⟩
      split at h
      · cases h
      · rename_i dtor hdtor
        rw [except_ite_not_err] at h
        rcases h with ⟨haccOk, hok⟩
        injection hok with h; injection h with hΓ hm; subst hΓ; subst hm
        have hΔe : ∀ x ∈ me, Δ x.1 = some x.2 := fun x hx => hΔ x (List.mem_cons_of_mem _ hx)
        have hΔι : Δ (entry.sig, ι) = some (.deleteCls ⟨qn, ts⟩) := hΔ _ List.mem_cons_self
        exact .tDelete Γ e ⟨qn, ts⟩ k dtor ι (checkExpr_sound he Δ hΔe) hcompOk hdtor
          (accessibleBool_sound haccOk) hΔι
    · cases h
  | Γ, Γ', .deleteArr e, m, h, Δ, hΔ => by
    unfold checkCmd at h
    simp only [bind, throw, throwThe, MonadExceptOf.throw, except_bind_eq_ok] at h
    rcases h with ⟨⟨τ, k, me⟩, he, h⟩
    dsimp only at h
    split at h
    · rename_i t
      rw [except_ite_err_else] at h
      rcases h with ⟨hval, hok⟩
      injection hok with h; injection h with hΓ hm; subst hΓ; subst hm
      exact .tDeleteArr Γ e t k (checkExpr_sound he Δ hΔ) hval
    · cases h

/--
Soundness of executable sequential command list checking.

$$`\dfrac{\mathrm{checkCmds}(\mathrm{fp}, \mathcal{C}, F, \Gamma, \bar{c}) = \mathsf{ok}\,(\Gamma', m) \qquad \forall (key, r) \in m,\ \Delta(key) = \mathsf{some}\,r}{\Gamma \vdash_{\Delta, F} \bar{c} \dashv^* \Gamma'}\;\textsf{(CheckCmds-Sound)}`

Proof. By mutual structural induction on $`\bar{c}` with {name}`checkCmd_sound`,
threading the intermediate environment $`\Gamma_1` and splitting map agreement
across $`m_1 \mathbin{++} m_2`.
-/
theorem checkCmds_sound {fp : FlatProgram} {ct : ClassTable} {entry : FunEntry} :
    ∀ {Γ Γ' : TyEnv} {cs : List Cmd} {m : DeltaMap},
    checkCmds fp ct entry Γ cs = .ok (Γ', m) →
    ∀ (Δ : Delta), (∀ x ∈ m, Δ x.1 = some x.2) →
      CmdsCheck fp ct Δ entry Γ cs Γ'
  | Γ, Γ', [], m, h, Δ, _ => by
    unfold checkCmds at h
    injection h with h; injection h with hΓ _; subst hΓ
    exact .nil Γ
  | Γ, Γ', c :: cs, m, h, Δ, hΔ => by
    unfold checkCmds at h
    simp only [bind, except_bind_eq_ok] at h
    rcases h with ⟨⟨Γ₁, m₁⟩, hc, ⟨Γ₂, m₂⟩, hcs, hok⟩
    dsimp only at hok
    injection hok with h; injection h with hΓ hm; subst hΓ; subst hm
    have hΔ₁ : ∀ x ∈ m₁, Δ x.1 = some x.2 := fun x hx => hΔ x (List.mem_append_left _ hx)
    have hΔ₂ : ∀ x ∈ m₂, Δ x.1 = some x.2 := fun x hx => hΔ x (List.mem_append_right _ hx)
    exact .cons Γ Γ₁ Γ₂ c cs (checkCmd_sound hc Δ hΔ₁) (checkCmds_sound hcs Δ hΔ₂)

end

/--
Soundness of executable function table body checking.

$$`\dfrac{\mathrm{checkEntries}(\mathrm{fp}, \mathcal{C}, \Phi) = \mathsf{ok}\,m \qquad \forall (key, r) \in m,\ \Delta(key) = \mathsf{some}\,r}{\forall F \in \Phi,\ \exists \Gamma',\ \Gamma_F \vdash_{\Delta, F} \mathrm{body}(F) \dashv^* \Gamma'}\;\textsf{(CheckEntries-Sound)}`

Proof. By structural induction on $`\Phi`. For $`F \mathbin{::} \Phi'`, split
map agreement across $`m_1 \mathbin{++} m_2`, applying {name}`checkCmds_sound`
when the target entry is $`F` and the induction hypothesis otherwise.
-/
theorem checkEntries_sound {fp : FlatProgram} {ct : ClassTable} :
    ∀ {entries : List FunEntry} {m : DeltaMap},
    checkEntries fp ct entries = .ok m →
    ∀ (Δ : Delta), (∀ x ∈ m, Δ x.1 = some x.2) →
      ∀ entry ∈ entries, ∃ Γ',
        CmdsCheck fp ct Δ entry (paramEnv entry.params) entry.body Γ'
  | [], m, _, _, _, _, hmem => nomatch hmem
  | entry :: rest, m, h, Δ, hΔ, entry', hmem => by
    unfold checkEntries at h
    simp only [bind, except_bind_eq_ok] at h
    rcases h with ⟨⟨Γ₁, m₁⟩, hcmds, m₂, hrest, hok⟩
    dsimp only at hok
    injection hok with hm; subst hm
    have hΔ₁ : ∀ x ∈ m₁, Δ x.1 = some x.2 := fun x hx => hΔ x (List.mem_append_left _ hx)
    have hΔ₂ : ∀ x ∈ m₂, Δ x.1 = some x.2 := fun x hx => hΔ x (List.mem_append_right _ hx)
    rw [List.mem_cons] at hmem
    rcases hmem with rfl | hmem'
    · exact ⟨Γ₁, checkCmds_sound hcmds Δ hΔ₁⟩
    · exact checkEntries_sound hrest Δ hΔ₂ entry' hmem'

/-! ## Top-level soundness theorem -/

/--
Soundness of the executable Bare Core C++ type checker with respect to the
relational static semantics.

$$`\dfrac{\mathrm{check}(P) = \mathsf{ok}\,\Delta}{\vdash P \Rightarrow \Delta}\;\textsf{(Check-Sound)}`

Proof. Unfold {name}`CoreCpp.Bare.Check.check`. Success yields specialization
set $`I = \mathrm{Inst}(P)`, well formedness
$`\mathrm{checkWellFormed}(P, I, \mathcal{C}, \Phi) = \mathsf{ok}\,()`, body map
$`\mathrm{checkEntries}(\mathrm{fp}, \mathcal{C}, \Phi) = \mathsf{ok}\,m`,
consistency $`\mathrm{isConsistent}(m) = \mathsf{true}`, entry
$`\Phi(\mathtt{main}()) = F_m` with $`\mathrm{ret}(F_m) = \mathsf{int}`, and
$`\Delta = \mathrm{toDelta}(m)`.

* {name}`checkWellFormed_sound` establishes $`\mathrm{wf}(P, I, \mathcal{C}, \Phi)`.
* {name}`DeltaMap.isConsistent_sound` gives agreement of $`\mathrm{toDelta}(m)`
  on every pair in $`m`, so {name}`checkEntries_sound` derives
  $`\Gamma_F \vdash_{\Delta, F} \mathrm{body}(F) \dashv^* \Gamma'` for every
  $`F \in \Phi`.
* {name}`DeltaMap.toDelta_isSome_iff` combined with {name}`checkEntries_labels`
  establishes $`\mathrm{dom}(\Delta) = \mathrm{labels}(\Phi)`.

Rule {lit}`Prog` concludes $`\vdash P \Rightarrow \Delta`.
-/
theorem check_sound {p : Program} {Δ : Delta} :
    Check.check p = .ok Δ → Static.ProgCheck p Δ := by
  intro h
  unfold Check.check at h
  cases hinst : computeInst p with
  | none => simp [hinst, throw, throwThe, MonadExceptOf.throw] at h
  | some insts =>
    simp only [hinst, bind, throw, throwThe, MonadExceptOf.throw,
      except_bind_error, except_bind_eq_ok, except_ite_not_err] at h
    rcases h with ⟨⟨⟩, hwf, m, hentries, hconsOk, h⟩
    cases hmain : (buildFunTable p (buildClassTable p insts)).lookup (.fn "main" []) with
    | none => simp [hmain] at h
    | some e =>
      simp only [hmain, except_ite_err_else] at h
      rcases h with ⟨hret, hok⟩
      injection hok with hΔ; subst hΔ
      have hagree : ∀ x ∈ m, m.toDelta x.1 = some x.2 := DeltaMap.isConsistent_sound hconsOk
      have hdom : ∀ F ι, (m.toDelta (F, ι)).isSome ↔
          (F, ι) ∈ labelsOf (buildFunTable p (buildClassTable p insts)) := by
        intro F ι
        rw [DeltaMap.toDelta_isSome_iff, checkEntries_labels hentries]
      exact .prog p m.toDelta insts hinst (checkWellFormed_sound hwf)
        (checkEntries_sound hentries m.toDelta hagree) hdom ⟨e, hmain, eq_of_beq hret⟩

end CoreCpp.Bare.CheckSound
