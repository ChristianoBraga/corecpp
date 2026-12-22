import CoreCpp.Parser
import CoreCpp.Transform
import CoreCpp.Bare.Eval

set_option doc.verso true

/-!
# Executable evaluator for Core C++

Algorithmic interpreter of the Core C++ relational dynamic semantics
({lit}`CoreCpp.Dynamic.ProgEval`). Transforms a surface Core C++ abstract
syntax tree into Bare Core C++ via {name}`CoreCpp.Transform.transform` and runs
{name}`CoreCpp.Bare.Eval.evalProgram` with the supplied step budget
{lit}`fuel`.

Soundness, completeness, and type soundness with respect to
{lit}`CoreCpp.Dynamic.ProgEval` are proved in {lit}`CoreCpp.EvalSound`,
{lit}`CoreCpp.EvalComplete`, and {lit}`CoreCpp.TypeSoundness`.
-/

namespace CoreCpp.Eval

open CoreCpp

/-- Evaluate a parsed surface Core C++ program {lean}`p` under budget
{lean}`fuel`, transforming it into Bare Core C++ and delegating to
{name}`CoreCpp.Bare.Eval.evalProgram`. -/
def eval (fuel : Nat) (p : Program) : Bare.Eval.ProgEvalRes :=
  match Transform.transform p with
  | .error msg => .staticError msg
  | .ok bareProg => Bare.Eval.evalProgram fuel bareProg

/-- Lex, parse, transform, type-check, and evaluate a Core C++ source string
{lean}`src` under budget {lean}`fuel`. -/
def evalSource (fuel : Nat) (src : String) : Bare.Eval.ProgEvalRes :=
  match CoreCpp.parse src with
  | .error msg => .staticError msg
  | .ok prog => eval fuel prog

end CoreCpp.Eval
