import CoreCpp.Dynamic
import CoreCpp.Bare.DynamicDeterminism

set_option doc.verso true

/-!
# Determinism of the dynamic semantics of Core C++

Lifts {name}`CoreCpp.Bare.DynamicDeterminism.progEval_det` across
{name}`CoreCpp.Transform.transform` to establish determinism of
{name}`CoreCpp.Dynamic.ProgEval`.
-/

namespace CoreCpp.DynamicDeterminism

open CoreCpp

/--
Determinism of surface Core C++ program evaluation $`\vdash P \Downarrow o`.

$$`\dfrac{\vdash P \Downarrow o_1 \qquad \vdash P \Downarrow o_2}{o_1 = o_2}\;\textsf{(Core-Run-Det)}`

Proof. Invert both derivations of {lit}`Core-Run`; because
{name}`CoreCpp.Transform.transform` is a deterministic function, both yield the
same Bare program $`P'`. Apply
{name}`CoreCpp.Bare.DynamicDeterminism.progEval_det`.
-/
theorem progEval_det {p : Program} {o₁ o₂ : Bare.Dynamic.Outcome}
    (h₁ : Dynamic.ProgEval p o₁) (h₂ : Dynamic.ProgEval p o₂) :
    o₁ = o₂ := by
  match h₁, h₂ with
  | .run _ b₁ _ htr₁ hb₁, .run _ b₂ _ htr₂ hb₂ =>
    rw [htr₁] at htr₂
    cases htr₂
    exact Bare.DynamicDeterminism.progEval_det hb₁ hb₂

end CoreCpp.DynamicDeterminism
