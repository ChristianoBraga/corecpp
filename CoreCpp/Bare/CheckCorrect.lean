import CoreCpp.Bare.Static
import CoreCpp.Bare.StaticDeterminism
import CoreCpp.Bare.Check
import CoreCpp.Bare.CheckSound
import CoreCpp.Bare.CheckComplete

set_option doc.verso true

/-!
# Correctness of the executable Bare Core C++ type checker

Packages the preservation diagram between the executable Bare Core C++ type
checker ({name}`CoreCpp.Bare.Check.check`) and the relational static semantics
({name}`CoreCpp.Bare.Static.ProgCheck`), so every arrow in the diagram maps to
an explicit Lean theorem.

## Preservation diagram

```
                          Bare.Program (P')
                         /                 \
        Bare.Check.check                     Bare.Static.ProgCheck
        (executable)                         (relational: ⊢_B P' ⇒ Δ)
               |                                       |
               v                                       v
        .ok Δ  <==== Bare.CheckComplete.check_complete ====  ⊢_B P' ⇒ Δ
        .ok Δ  ===== Bare.CheckSound.check_sound =========>  ⊢_B P' ⇒ Δ
               <==== check_iff_progCheck =================>
                                       |
                       Bare.StaticDeterminism.progCheck_det
                       (⊢_B P' ⇒ Δ₁ ∧ ⊢_B P' ⇒ Δ₂ ⇒ Δ₁ = Δ₂)
```

## Proof dependency arrows

* Determinism ({lit}`CoreCpp.Bare.StaticDeterminism`):
  {name}`CoreCpp.Bare.StaticDeterminism.chain_antisymm` ->
  {name}`CoreCpp.Bare.StaticDeterminism.compositePtr_det` ->
  {name}`CoreCpp.Bare.StaticDeterminism.hasType_det` /
  {name}`CoreCpp.Bare.StaticDeterminism.exprsType_det` ->
  {name}`CoreCpp.Bare.StaticDeterminism.cmdCheck_det` /
  {name}`CoreCpp.Bare.StaticDeterminism.cmdsCheck_det` ->
  {name}`CoreCpp.Bare.StaticDeterminism.progCheck_det`.
* Soundness ({lit}`CoreCpp.Bare.CheckSound`):
  decidable helper reflections +
  {name}`CoreCpp.Bare.CheckSound.resolveFn_sound` /
  {name}`CoreCpp.Bare.CheckSound.resolveMethod_sound` +
  {name}`CoreCpp.Bare.CheckSound.checkWellFormed_sound` +
  {name}`CoreCpp.Bare.CheckSound.checkExpr_labels` /
  {name}`CoreCpp.Bare.CheckSound.checkCmd_labels` /
  {name}`CoreCpp.Bare.CheckSound.checkEntries_labels` +
  {name}`CoreCpp.Bare.CheckSound.checkExpr_sound` /
  {name}`CoreCpp.Bare.CheckSound.checkCmd_sound` /
  {name}`CoreCpp.Bare.CheckSound.checkEntries_sound` +
  {name}`CoreCpp.Bare.CheckSound.DeltaMap.isConsistent_sound` ->
  {name}`CoreCpp.Bare.CheckSound.check_sound`.
* Completeness ({lit}`CoreCpp.Bare.CheckComplete`):
  decidable helper reflections +
  {name}`CoreCpp.Bare.CheckComplete.chain_antisymm` ->
  {name}`CoreCpp.Bare.CheckComplete.compositePtr?_complete` +
  {name}`CoreCpp.Bare.CheckComplete.resolveFn_complete` /
  {name}`CoreCpp.Bare.CheckComplete.resolveMethod_complete` +
  {name}`CoreCpp.Bare.CheckComplete.checkWellFormed_complete` +
  {name}`CoreCpp.Bare.CheckComplete.checkExpr_complete` /
  {name}`CoreCpp.Bare.CheckComplete.checkCmd_complete` /
  {name}`CoreCpp.Bare.CheckComplete.checkEntries_complete` +
  {name}`CoreCpp.Bare.CheckComplete.DeltaMap.isConsistent_of_agree` ->
  {name}`CoreCpp.Bare.CheckComplete.check_complete`.
-/

namespace CoreCpp.Bare.CheckCorrect

open CoreCpp.Bare

/--
Soundness arrow of the Bare preservation diagram.

$$`\dfrac{\mathrm{check}_B(P') = \mathsf{ok}\,\Delta}{\vdash_B P' \Rightarrow \Delta}\;\textsf{(Bare-Arrow-Sound)}`

Proof. Direct application of {name}`CoreCpp.Bare.CheckSound.check_sound`.
-/
theorem sound {p' : Program} {Δ : Delta} :
    Check.check p' = .ok Δ → Static.ProgCheck p' Δ :=
  CheckSound.check_sound

/--
Completeness arrow of the Bare preservation diagram (extensional form).

$$`\dfrac{\vdash_B P' \Rightarrow \Delta}{\exists \Delta',\ \mathrm{check}_B(P') = \mathsf{ok}\,\Delta' \land \forall k,\ \Delta'(k) = \Delta(k)}\;\textsf{(Bare-Arrow-Complete)}`

Proof. Direct application of {name}`CoreCpp.Bare.CheckComplete.check_complete`.
-/
theorem complete {p' : Program} {Δ : Delta} :
    Static.ProgCheck p' Δ → ∃ Δ', Check.check p' = .ok Δ' ∧ ∀ k, Δ' k = Δ k :=
  CheckComplete.check_complete

/--
Uniqueness arrow of the Bare preservation diagram.

$$`\dfrac{\vdash_B P' \Rightarrow \Delta_1 \qquad \vdash_B P' \Rightarrow \Delta_2}{\forall k,\ \Delta_1(k) = \Delta_2(k)}\;\textsf{(Bare-Arrow-Det)}`

Proof. Direct application of {name}`CoreCpp.Bare.StaticDeterminism.progCheck_det`.
-/
theorem det {p' : Program} {Δ₁ Δ₂ : Delta} :
    Static.ProgCheck p' Δ₁ → Static.ProgCheck p' Δ₂ → ∀ k, Δ₁ k = Δ₂ k :=
  StaticDeterminism.progCheck_det

/--
Full biconditional equivalence between the executable Bare type checker and
the Bare relational static semantics.

$$`\dfrac{}{\mathrm{check}_B(P') = \mathsf{ok}\,\Delta \iff \vdash_B P' \Rightarrow \Delta}\;\textsf{(Bare-Check-Iff)}`

Proof. The forward direction is {name}`sound`. For the backward direction,
{name}`complete` yields $`\Delta'` with
$`\mathrm{check}_B(P') = \mathsf{ok}\,\Delta'` and
$`\forall k,\ \Delta'(k) = \Delta(k)`; function extensionality gives
$`\Delta' = \Delta`.
-/
theorem check_iff_progCheck {p' : Program} {Δ : Delta} :
    Check.check p' = .ok Δ ↔ Static.ProgCheck p' Δ := by
  constructor
  · exact sound
  · intro h
    obtain ⟨Δ', hchk, heq⟩ := complete h
    have hfun : Δ' = Δ := funext heq
    rwa [hfun] at hchk

/--
Acceptance equivalence for Bare Core C++ programs.

$$`\dfrac{}{\mathrm{isOk}(\mathrm{check}_B(P')) = \mathsf{true} \iff \exists \Delta,\ \vdash_B P' \Rightarrow \Delta}\;\textsf{(Bare-Check-Ok-Iff)}`

Proof. Case split on {lean}`Check.check p'` and apply {name}`check_iff_progCheck`.
-/
theorem check_isOk_iff {p' : Program} :
    (Check.check p').isOk = true ↔ ∃ Δ, Static.ProgCheck p' Δ := by
  cases h : Check.check p' with
  | error e =>
    simp only [Except.isOk, Except.toBool, Bool.false_eq_true, false_iff, not_exists]
    intro Δ hprog
    have hok := check_iff_progCheck.mpr hprog
    rw [h] at hok
    cases hok
  | ok Δ =>
    simp only [Except.isOk, Except.toBool, true_iff]
    exact ⟨Δ, sound h⟩

/--
Rejection equivalence for Bare Core C++ programs.

$$`\dfrac{}{(\exists e,\ \mathrm{check}_B(P') = \mathsf{error}\,e) \iff \forall \Delta,\ \neg(\vdash_B P' \Rightarrow \Delta)}\;\textsf{(Bare-Check-Err-Iff)}`

Proof. Case split on {lean}`Check.check p'`. On {lit}`error e`, any derivation
$`\vdash_B P' \Rightarrow \Delta` would contradict {name}`check_iff_progCheck`.
On {lit}`ok Δ`, {name}`sound` produces a derivation contradicting
$`\forall \Delta,\ \neg(\vdash_B P' \Rightarrow \Delta)`.
-/
theorem check_error_iff {p' : Program} :
    (∃ e, Check.check p' = .error e) ↔ ∀ Δ, ¬ Static.ProgCheck p' Δ := by
  cases h : Check.check p' with
  | error e =>
    constructor
    · intro _ Δ hprog
      have hok := check_iff_progCheck.mpr hprog
      rw [h] at hok
      cases hok
    · intro _
      exact ⟨e, rfl⟩
  | ok Δ =>
    constructor
    · rintro ⟨_, herr⟩
      cases herr
    · intro hno
      exact absurd (sound h) (hno Δ)

end CoreCpp.Bare.CheckCorrect
