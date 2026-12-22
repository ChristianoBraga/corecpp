import CoreCpp.Dynamic
import CoreCpp.Eval
import CoreCpp.Bare.EvalSound

set_option doc.verso true

/-!
# Soundness of the executable Core C++ evaluator

Lifts {name}`CoreCpp.Bare.EvalSound.evalProgram_sound` across
{name}`CoreCpp.Transform.transform` to prove that every {lit}`.ok o` result of
{name}`CoreCpp.Eval.eval` derives {name}`CoreCpp.Dynamic.ProgEval`.
-/

namespace CoreCpp.EvalSound

open CoreCpp

/--
Soundness of the executable surface Core C++ evaluator.

$$`\dfrac{\mathrm{eval}(\mathrm{fuel}, P) = \mathsf{ok}\,o}{\vdash P \Downarrow o}\;\textsf{(Core-Eval-Sound)}`

Proof. Unfold {name}`CoreCpp.Eval.eval`; {name}`CoreCpp.Transform.transform`
must succeed with some $`P'` and {name}`CoreCpp.Bare.Eval.evalProgram` returns
$`\mathsf{ok}\,o`. Apply {name}`CoreCpp.Bare.EvalSound.evalProgram_sound` and
rule {lit}`Core-Run`.
-/
theorem eval_sound {fuel : Nat} {p : Program} {o : Bare.Dynamic.Outcome}
    (h : Eval.eval fuel p = .ok o) :
    Dynamic.ProgEval p o := by
  unfold Eval.eval at h
  cases htr : Transform.transform p with
  | error msg => simp [htr] at h
  | ok b =>
    simp only [htr] at h
    exact .run p b o htr (Bare.EvalSound.evalProgram_sound h)

end CoreCpp.EvalSound
