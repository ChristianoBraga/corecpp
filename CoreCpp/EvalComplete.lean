import CoreCpp.Dynamic
import CoreCpp.Eval
import CoreCpp.Bare.EvalComplete

set_option doc.verso true

/-!
# Completeness of the executable Core C++ evaluator

Lifts {name}`CoreCpp.Bare.EvalComplete.evalProgram_complete` across
{name}`CoreCpp.Transform.transform` to prove that every relational derivation
of {name}`CoreCpp.Dynamic.ProgEval` is witnessed by {name}`CoreCpp.Eval.eval`
for some sufficient fuel budget.
-/

namespace CoreCpp.EvalComplete

open CoreCpp

/--
Completeness of the executable surface Core C++ evaluator.

$$`\dfrac{\vdash P \Downarrow o}{\exists \mathrm{fuel},\ \mathrm{eval}(\mathrm{fuel}, P) = \mathsf{ok}\,o}\;\textsf{(Core-Eval-Complete)}`

Proof. Invert {lit}`Core-Run` to obtain $`\llbracket P \rrbracket = P'` and
$`\vdash_B P' \Downarrow o`, then apply
{name}`CoreCpp.Bare.EvalComplete.evalProgram_complete`.
-/
theorem eval_complete {p : Program} {o : Bare.Dynamic.Outcome}
    (h : Dynamic.ProgEval p o) :
    ∃ fuel, Eval.eval fuel p = .ok o := by
  match h with
  | .run _ b _ htr hb =>
    obtain ⟨fuel, he⟩ := Bare.EvalComplete.evalProgram_complete hb
    exact ⟨fuel, by simp [Eval.eval, htr, he]⟩

end CoreCpp.EvalComplete
