import CoreCpp.Static
import CoreCpp.Bare.StaticDeterminism

set_option doc.verso true

/-!
# Determinism of Core C++ static semantics

Proves that the relational static semantics of Core C++
({name}`CoreCpp.Static.ProgCheck`) uniquely determines the static resolution
map $`\Delta` up to pointwise equality.
-/

namespace CoreCpp.StaticDeterminism

open CoreCpp

/--
Determinism of the Core C++ static semantics.

$$`\dfrac{\vdash P \Rightarrow \Delta_1 \qquad \vdash P \Rightarrow \Delta_2}{\forall k,\ \Delta_1(k) = \Delta_2(k)}\;\textsf{(Core-Static-Det)}`

Proof. Invert both derivations by {lit}`Core-Prog` to obtain transformed programs
$`P'_1` and $`P'_2` in $`B` satisfying $`\llbracket P \rrbracket = P'_1`,
$`\llbracket P \rrbracket = P'_2`, $`\vdash_B P'_1 \Rightarrow \Delta_1` and
$`\vdash_B P'_2 \Rightarrow \Delta_2`. Since {name}`CoreCpp.Transform.transform`
is a deterministic function, $`P'_1 = P'_2`. Applying Bare static determinism
({name}`CoreCpp.Bare.StaticDeterminism.progCheck_det`) to
$`\vdash_B P'_1 \Rightarrow \Delta_1` and $`\vdash_B P'_1 \Rightarrow \Delta_2`
yields $`\Delta_1(k) = \Delta_2(k)` for every key $`k`.
-/
theorem progCheck_det {p : Program} {Δ₁ Δ₂ : Bare.Delta} :
    Static.ProgCheck p Δ₁ → Static.ProgCheck p Δ₂ → ∀ k, Δ₁ k = Δ₂ k := by
  intro h₁ h₂
  match h₁, h₂ with
  | .prog _ b₁ _ htr₁ hbare₁, .prog _ b₂ _ htr₂ hbare₂ =>
    rw [htr₁] at htr₂
    injection htr₂ with hb
    subst hb
    exact Bare.StaticDeterminism.progCheck_det hbare₁ hbare₂

end CoreCpp.StaticDeterminism
