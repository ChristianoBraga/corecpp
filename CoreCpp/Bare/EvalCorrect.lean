import CoreCpp.Bare.Dynamic
import CoreCpp.Bare.DynamicDeterminism
import CoreCpp.Bare.Eval
import CoreCpp.Bare.EvalSound
import CoreCpp.Bare.EvalComplete
import CoreCpp.Bare.TypeSoundness

set_option doc.verso true

/-!
# Correctness of the executable Bare Core C++ evaluator

Packages the commuting correctness diagram between the executable fuel-indexed
Bare Core C++ evaluator ({name}`CoreCpp.Bare.Eval.evalProgram`) and the
relational dynamic semantics ({name}`CoreCpp.Bare.Dynamic.ProgEval`), together
with determinism and type soundness.

## Correctness diagram

```
                          Bare.Program (P')
                         /                 \
        Bare.Eval.evalProgram                Bare.Dynamic.ProgEval
        (executable, fuel-indexed)           (relational: ⊢_B P' ⇓ o)
               |                                       |
               v                                       v
     ∃ f, .ok o  <==== Bare.EvalComplete.evalProgram_complete ====  ⊢_B P' ⇓ o
     ∃ f, .ok o  ===== Bare.EvalSound.evalProgram_sound =========>  ⊢_B P' ⇓ o
                 <==== eval_iff_progEval ========================>
                                       |
                     Bare.DynamicDeterminism.progEval_det
                     (⊢_B P' ⇓ o₁ ∧ ⊢_B P' ⇓ o₂ ⇒ o₁ = o₂)
                                       |
                     Bare.TypeSoundness.type_soundness
                     (⊢_B P' ⇒ Δ ⇒ ∀ f, evalProgram f P' ≠ stuck _)
```
-/

namespace CoreCpp.Bare.EvalCorrect

open CoreCpp.Bare
open CoreCpp.Bare.Dynamic
open CoreCpp.Bare.Eval

/--
Soundness arrow of the Bare dynamic correctness diagram.

$$`\dfrac{\mathrm{eval}_B(\mathrm{fuel}, P') = \mathsf{ok}\,o}{\vdash_B P' \Downarrow o}\;\textsf{(Bare-Eval-Arrow-Sound)}`

Proof. Direct application of {name}`CoreCpp.Bare.EvalSound.evalProgram_sound`.
-/
theorem sound {fuel : Nat} {p' : Program} {o : Outcome} :
    evalProgram fuel p' = .ok o → ProgEval p' o :=
  EvalSound.evalProgram_sound

/--
Completeness arrow of the Bare dynamic correctness diagram.

$$`\dfrac{\vdash_B P' \Downarrow o}{\exists \mathrm{fuel},\ \mathrm{eval}_B(\mathrm{fuel}, P') = \mathsf{ok}\,o}\;\textsf{(Bare-Eval-Arrow-Complete)}`

Proof. Direct application of
{name}`CoreCpp.Bare.EvalComplete.evalProgram_complete`.
-/
theorem complete {p' : Program} {o : Outcome} :
    ProgEval p' o → ∃ fuel, evalProgram fuel p' = .ok o :=
  EvalComplete.evalProgram_complete

/--
Determinism arrow of the Bare dynamic correctness diagram.

$$`\dfrac{\vdash_B P' \Downarrow o_1 \qquad \vdash_B P' \Downarrow o_2}{o_1 = o_2}\;\textsf{(Bare-Eval-Arrow-Det)}`

Proof. Direct application of
{name}`CoreCpp.Bare.DynamicDeterminism.progEval_det`.
-/
theorem det {p' : Program} {o₁ o₂ : Outcome} :
    ProgEval p' o₁ → ProgEval p' o₂ → o₁ = o₂ :=
  DynamicDeterminism.progEval_det

/--
Type soundness arrow of the Bare dynamic correctness diagram.

$$`\dfrac{\vdash_B P' \Rightarrow \Delta}{\forall \mathrm{fuel},\ \mathrm{eval}_B(\mathrm{fuel}, P') \neq \mathsf{stuck}\,m \land \mathrm{eval}_B(\mathrm{fuel}, P') \neq \mathsf{staticError}\,m \land (\mathrm{eval}_B(\mathrm{fuel}, P') = \mathsf{ok}\,r \to \exists n,\ r = \mathsf{val}\,n \land -2^{31} \le n \le 2^{31}-1)}\;\textsf{(Bare-Eval-Arrow-Soundness)}`

Proof. Direct application of
{name}`CoreCpp.Bare.TypeSoundness.type_soundness`.
-/
theorem type_soundness {p' : Program} {Δ : Delta}
    (hchk : Static.ProgCheck p' Δ) (fuel : Nat) :
    (∀ msg, evalProgram fuel p' ≠ .stuck msg) ∧
    (∀ msg, evalProgram fuel p' ≠ .staticError msg) ∧
    (∀ r, evalProgram fuel p' = .ok (.res r) →
      ∃ n, r = .val (.int n) ∧ Static.int32Min ≤ n ∧ n ≤ Static.int32Max) :=
  TypeSoundness.type_soundness hchk fuel

/-- Never-stuck corollary of {name}`type_soundness`. -/
theorem never_stuck {p' : Program} {Δ : Delta}
    (hchk : Static.ProgCheck p' Δ) (fuel : Nat) (msg : String) :
    evalProgram fuel p' ≠ .stuck msg :=
  TypeSoundness.never_stuck hchk fuel msg

/--
Exact biconditional equivalence between the executable Bare evaluator (for some
sufficient fuel budget) and the Bare relational dynamic semantics.

$$`\dfrac{}{(\exists \mathrm{fuel},\ \mathrm{eval}_B(\mathrm{fuel}, P') = \mathsf{ok}\,o) \iff \vdash_B P' \Downarrow o}\;\textsf{(Bare-Eval-Iff)}`

Proof. The forward direction applies {name}`sound`; the backward direction
applies {name}`complete`.
-/
theorem eval_iff_progEval {p' : Program} {o : Outcome} :
    (∃ fuel, evalProgram fuel p' = .ok o) ↔ ProgEval p' o :=
  ⟨fun ⟨_, h⟩ => sound h, complete⟩

end CoreCpp.Bare.EvalCorrect
