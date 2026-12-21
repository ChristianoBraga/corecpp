import CoreCpp.Static
import CoreCpp.StaticDeterminism
import CoreCpp.Check
import CoreCpp.CheckSound
import CoreCpp.CheckComplete
import CoreCpp.Bare.CheckCorrect

set_option doc.verso true

/-!
# Correctness of the executable Core C++ type checker

Formalizes the complete commuting preservation diagram linking surface Core C++
({name}`CoreCpp.Check.check`, {name}`CoreCpp.Static.ProgCheck`) and Bare Core
C++ ({name}`CoreCpp.Bare.Check.check`, {name}`CoreCpp.Bare.Static.ProgCheck`)
through {name}`CoreCpp.Transform.transform`. Every arrow in the diagram below
is proved explicitly as a theorem in this module or in
{lit}`CoreCpp.Bare.CheckCorrect`.

## Commuting preservation diagram

```
                           CoreCpp.Program (P)
                      /                           \
    Transform.transform                             Transform.transform
    (check_eq_transform_bind)                       (progCheck_iff_transform)
            |                                               |
            v                                               v
      Bare.Program (P')                               Bare.Program (P')
            |                                               |
     Bare.Check.check                              Bare.Static.ProgCheck
            |                                               |
            v                                               v
         .ok Δ  <==== Bare.CheckCorrect.complete =====  ⊢_B P' ⇒ Δ
         .ok Δ  ===== Bare.CheckCorrect.sound =======>  ⊢_B P' ⇒ Δ
            |                                               |
      (lift by Transform)                             (rule Core-Prog)
            |                                               |
            v                                               v
         .ok Δ  <========= check_complete ============   ⊢ P ⇒ Δ
         .ok Δ  ========== check_sound ==============>   ⊢ P ⇒ Δ
                <========= check_iff_progCheck ======>
                                    |
                          progCheck_det
                   (⊢ P ⇒ Δ₁ ∧ ⊢ P ⇒ Δ₂ ⇒ Δ₁ = Δ₂)
```

## Arrows to Lean theorems

* Left decomposition ({lit}`check_eq_transform_bind`):
  $`\mathrm{check}(P) = \llbracket P \rrbracket \mathbin{\gg\!=} \mathrm{check}_B`.
* Right decomposition ({lit}`progCheck_iff_transform`):
  $`\vdash P \Rightarrow \Delta \iff \exists P',\ \llbracket P \rrbracket = P' \land \vdash_B P' \Rightarrow \Delta`.
* Soundness arrow ({lit}`sound` via {name}`CoreCpp.CheckSound.check_sound`):
  $`\mathrm{check}(P) = \mathsf{ok}\,\Delta \to \vdash P \Rightarrow \Delta`.
* Completeness arrow ({lit}`complete` via {name}`CoreCpp.CheckComplete.check_complete`):
  $`\vdash P \Rightarrow \Delta \to \exists \Delta',\ \mathrm{check}(P) = \mathsf{ok}\,\Delta' \land \forall k,\ \Delta'(k) = \Delta(k)`.
* Determinism arrow ({lit}`det` via {name}`CoreCpp.StaticDeterminism.progCheck_det`):
  $`\vdash P \Rightarrow \Delta_1 \to \vdash P \Rightarrow \Delta_2 \to \forall k,\ \Delta_1(k) = \Delta_2(k)`.
* Exact equivalence ({lit}`check_iff_progCheck`, {lit}`check_isOk_iff`, {lit}`check_error_iff`):
  $`\mathrm{check}(P) = \mathsf{ok}\,\Delta \iff \vdash P \Rightarrow \Delta`.
-/

namespace CoreCpp.CheckCorrect

open CoreCpp

/--
Left side of the commuting diagram. The executable Core C++ type checker
decomposes into transformation followed by the Bare Core C++ type checker.

$$`\dfrac{}{\mathrm{check}(P) = \llbracket P \rrbracket \mathbin{\gg\!=} \mathrm{check}_B}\;\textsf{(Core-Arrow-Check-Decomp)}`

Proof. Direct by unfolding {name}`CoreCpp.Check.check`.
-/
theorem check_eq_transform_bind (p : Program) :
    Check.check p = (Transform.transform p >>= Bare.Check.check) :=
  rfl

/--
Right side of the commuting diagram. The Core C++ relational static judgment
decomposes into transformation followed by the Bare relational static judgment.

$$`\dfrac{}{\vdash P \Rightarrow \Delta \iff \exists P',\ \llbracket P \rrbracket = P' \land \vdash_B P' \Rightarrow \Delta}\;\textsf{(Core-Arrow-Spec-Decomp)}`

Proof. The forward direction inverts {lit}`Core-Prog`; the backward direction
applies {lit}`Core-Prog`.
-/
theorem progCheck_iff_transform {p : Program} {Δ : Bare.Delta} :
    Static.ProgCheck p Δ ↔
      ∃ p', Transform.transform p = .ok p' ∧ Bare.Static.ProgCheck p' Δ := by
  constructor
  · intro h
    match h with
    | .prog _ p' _ htr hbare => exact ⟨p', htr, hbare⟩
  · rintro ⟨p', htr, hbare⟩
    exact .prog p p' Δ htr hbare

/--
Soundness arrow of the Core C++ preservation diagram.

$$`\dfrac{\mathrm{check}(P) = \mathsf{ok}\,\Delta}{\vdash P \Rightarrow \Delta}\;\textsf{(Core-Arrow-Sound)}`

Proof. Direct application of {name}`CoreCpp.CheckSound.check_sound`.
-/
theorem sound {p : Program} {Δ : Bare.Delta} :
    Check.check p = .ok Δ → Static.ProgCheck p Δ :=
  CheckSound.check_sound

/--
Completeness arrow of the Core C++ preservation diagram (extensional form).

$$`\dfrac{\vdash P \Rightarrow \Delta}{\exists \Delta',\ \mathrm{check}(P) = \mathsf{ok}\,\Delta' \land \forall k,\ \Delta'(k) = \Delta(k)}\;\textsf{(Core-Arrow-Complete)}`

Proof. Direct application of {name}`CoreCpp.CheckComplete.check_complete`.
-/
theorem complete {p : Program} {Δ : Bare.Delta} :
    Static.ProgCheck p Δ → ∃ Δ', Check.check p = .ok Δ' ∧ ∀ k, Δ' k = Δ k :=
  CheckComplete.check_complete

/--
Uniqueness arrow of the Core C++ preservation diagram.

$$`\dfrac{\vdash P \Rightarrow \Delta_1 \qquad \vdash P \Rightarrow \Delta_2}{\forall k,\ \Delta_1(k) = \Delta_2(k)}\;\textsf{(Core-Arrow-Det)}`

Proof. Direct application of {name}`CoreCpp.StaticDeterminism.progCheck_det`.
-/
theorem det {p : Program} {Δ₁ Δ₂ : Bare.Delta} :
    Static.ProgCheck p Δ₁ → Static.ProgCheck p Δ₂ → ∀ k, Δ₁ k = Δ₂ k :=
  StaticDeterminism.progCheck_det

/--
Full biconditional equivalence between the executable Core C++ type checker and
the Core C++ relational static semantics.

$$`\dfrac{}{\mathrm{check}(P) = \mathsf{ok}\,\Delta \iff \vdash P \Rightarrow \Delta}\;\textsf{(Core-Check-Iff)}`

Proof. The forward direction is {name}`sound`. For the backward direction,
{name}`complete` yields $`\Delta'` with
$`\mathrm{check}(P) = \mathsf{ok}\,\Delta'` and
$`\forall k,\ \Delta'(k) = \Delta(k)`; function extensionality gives
$`\Delta' = \Delta`.
-/
theorem check_iff_progCheck {p : Program} {Δ : Bare.Delta} :
    Check.check p = .ok Δ ↔ Static.ProgCheck p Δ := by
  constructor
  · exact sound
  · intro h
    obtain ⟨Δ', hchk, heq⟩ := complete h
    have hfun : Δ' = Δ := funext heq
    rwa [hfun] at hchk

/--
Acceptance equivalence for Core C++ programs.

$$`\dfrac{}{\mathrm{isOk}(\mathrm{check}(P)) = \mathsf{true} \iff \exists \Delta,\ \vdash P \Rightarrow \Delta}\;\textsf{(Core-Check-Ok-Iff)}`

Proof. Case split on {lean}`Check.check p` and apply {name}`check_iff_progCheck`.
-/
theorem check_isOk_iff {p : Program} :
    (Check.check p).isOk = true ↔ ∃ Δ, Static.ProgCheck p Δ := by
  cases h : Check.check p with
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
Rejection equivalence for Core C++ programs.

$$`\dfrac{}{(\exists e,\ \mathrm{check}(P) = \mathsf{error}\,e) \iff \forall \Delta,\ \neg(\vdash P \Rightarrow \Delta)}\;\textsf{(Core-Check-Err-Iff)}`

Proof. Case split on {lean}`Check.check p`. On {lit}`error e`, any derivation
$`\vdash P \Rightarrow \Delta` would contradict {name}`check_iff_progCheck`.
On {lit}`ok Δ`, {name}`sound` produces a derivation contradicting
$`\forall \Delta,\ \neg(\vdash P \Rightarrow \Delta)`.
-/
theorem check_error_iff {p : Program} :
    (∃ e, Check.check p = .error e) ↔ ∀ Δ, ¬ Static.ProgCheck p Δ := by
  cases h : Check.check p with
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

end CoreCpp.CheckCorrect
