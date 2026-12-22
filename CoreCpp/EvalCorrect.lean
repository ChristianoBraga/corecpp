import CoreCpp.Dynamic
import CoreCpp.DynamicDeterminism
import CoreCpp.Eval
import CoreCpp.EvalSound
import CoreCpp.EvalComplete
import CoreCpp.TypeSoundness
import CoreCpp.Bare.EvalCorrect

set_option doc.verso true

/-!
# Correctness of the executable Core C++ evaluator

Formalizes the complete commuting correctness diagram linking surface Core C++
({name}`CoreCpp.Eval.eval`, {name}`CoreCpp.Dynamic.ProgEval`) and Bare Core C++
({name}`CoreCpp.Bare.Eval.evalProgram`, {name}`CoreCpp.Bare.Dynamic.ProgEval`)
through {name}`CoreCpp.Transform.transform`.

## Commuting correctness diagram

```
                           CoreCpp.Program (P)
                      /                           \
    Transform.transform                             Transform.transform
    (eval_eq_transform_match)                       (progEval_iff_transform)
            |                                               |
            v                                               v
      Bare.Program (P')                               Bare.Program (P')
            |                                               |
  Bare.Eval.evalProgram                            Bare.Dynamic.ProgEval
            |                                               |
            v                                               v
     ∃ f, .ok o  <==== Bare.EvalCorrect.complete =====  ⊢_B P' ⇓ o
     ∃ f, .ok o  ===== Bare.EvalCorrect.sound =======>  ⊢_B P' ⇓ o
            |                                               |
      (lift by Transform)                             (rule Core-Run)
            |                                               |
            v                                               v
     ∃ f, .ok o  <========= eval_complete ============   ⊢ P ⇓ o
     ∃ f, .ok o  ========== eval_sound ==============>   ⊢ P ⇓ o
                 <========= eval_iff_progEval =======>
                                    |
                          progEval_det & type_soundness
```
-/

namespace CoreCpp.EvalCorrect

open CoreCpp

/--
Left side of the commuting diagram: the executable surface evaluator decomposes
into transformation followed by the Bare evaluator.

$$`\dfrac{}{\mathrm{eval}(\mathrm{fuel}, P) = \text{match}\ \llbracket P \rrbracket\ \text{with}\ \mathsf{error}\,m \Rightarrow \mathsf{staticError}\,m \mid \mathsf{ok}\,P' \Rightarrow \mathrm{eval}_B(\mathrm{fuel}, P')}\;\textsf{(Core-Arrow-Eval-Decomp)}`

Proof. Direct by unfolding {name}`CoreCpp.Eval.eval`.
-/
theorem eval_eq_transform_match (fuel : Nat) (p : Program) :
    Eval.eval fuel p =
      match Transform.transform p with
      | .error msg => .staticError msg
      | .ok b => Bare.Eval.evalProgram fuel b :=
  rfl

/--
Right side of the commuting diagram: surface relational evaluation decomposes
into transformation followed by Bare relational evaluation.

$$`\dfrac{}{\vdash P \Downarrow o \iff \exists P',\ \llbracket P \rrbracket = P' \land \vdash_B P' \Downarrow o}\;\textsf{(Core-Arrow-Run-Decomp)}`

Proof. Forward direction inverts {lit}`Core-Run`; backward direction applies
{lit}`Core-Run`.
-/
theorem progEval_iff_transform {p : Program} {o : Bare.Dynamic.Outcome} :
    Dynamic.ProgEval p o ↔
      ∃ b, Transform.transform p = .ok b ∧ Bare.Dynamic.ProgEval b o := by
  constructor
  · intro h
    match h with
    | .run _ b _ htr hb => exact ⟨b, htr, hb⟩
  · rintro ⟨b, htr, hb⟩
    exact .run p b o htr hb

/-- Soundness arrow ({name}`CoreCpp.EvalSound.eval_sound`). -/
theorem sound {fuel : Nat} {p : Program} {o : Bare.Dynamic.Outcome} :
    Eval.eval fuel p = .ok o → Dynamic.ProgEval p o :=
  EvalSound.eval_sound

/-- Completeness arrow ({name}`CoreCpp.EvalComplete.eval_complete`). -/
theorem complete {p : Program} {o : Bare.Dynamic.Outcome} :
    Dynamic.ProgEval p o → ∃ fuel, Eval.eval fuel p = .ok o :=
  EvalComplete.eval_complete

/-- Determinism arrow ({name}`CoreCpp.DynamicDeterminism.progEval_det`). -/
theorem det {p : Program} {o₁ o₂ : Bare.Dynamic.Outcome} :
    Dynamic.ProgEval p o₁ → Dynamic.ProgEval p o₂ → o₁ = o₂ :=
  DynamicDeterminism.progEval_det

/-- Type soundness arrow ({name}`CoreCpp.TypeSoundness.type_soundness`). -/
theorem type_soundness {p : Program} {Δ : Bare.Delta}
    (hchk : Static.ProgCheck p Δ) (fuel : Nat) :
    (∀ msg, Eval.eval fuel p ≠ .stuck msg) ∧
    (∀ msg, Eval.eval fuel p ≠ .staticError msg) ∧
    (∀ r, Eval.eval fuel p = .ok (.res r) →
      ∃ n, r = .val (.int n) ∧ Bare.Static.int32Min ≤ n ∧ n ≤ Bare.Static.int32Max) :=
  TypeSoundness.type_soundness hchk fuel

/-- Never-stuck corollary ({name}`CoreCpp.TypeSoundness.never_stuck`). -/
theorem never_stuck {p : Program} {Δ : Bare.Delta}
    (hchk : Static.ProgCheck p Δ) (fuel : Nat) (msg : String) :
    Eval.eval fuel p ≠ .stuck msg :=
  TypeSoundness.never_stuck hchk fuel msg

/--
Exact biconditional equivalence between the executable surface evaluator (for
some sufficient fuel budget) and the surface relational dynamic semantics.

$$`\dfrac{}{(\exists \mathrm{fuel},\ \mathrm{eval}(\mathrm{fuel}, P) = \mathsf{ok}\,o) \iff \vdash P \Downarrow o}\;\textsf{(Core-Eval-Iff)}`

Proof. Forward direction applies {name}`sound`; backward direction applies
{name}`complete`.
-/
theorem eval_iff_progEval {p : Program} {o : Bare.Dynamic.Outcome} :
    (∃ fuel, Eval.eval fuel p = .ok o) ↔ Dynamic.ProgEval p o :=
  ⟨fun ⟨_, h⟩ => sound h, complete⟩

end CoreCpp.EvalCorrect
