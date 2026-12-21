import CoreCpp.Static
import CoreCpp.Check
import CoreCpp.Bare.CheckSound

set_option doc.verso true

/-!
# Soundness of the executable Core C++ type checker

Proves that every Core C++ program accepted by {name}`CoreCpp.Check.check` has a
derivation in the Core C++ relational static semantics
({name}`CoreCpp.Static.ProgCheck`).
-/

namespace CoreCpp.CheckSound

open CoreCpp

/--
Soundness of the executable Core C++ type checker.

$$`\dfrac{\mathrm{check}(P) = \mathsf{ok}\,\Delta}{\vdash P \Rightarrow \Delta}\;\textsf{(Core-Check-Sound)}`

Proof. Unfold {name}`CoreCpp.Check.check`. Because the monadic bind succeeds with
$`\mathsf{ok}\,\Delta`, transformation succeeds with some program $`P'` in $`B`
such that $`\llbracket P \rrbracket = P'` and
$`\mathrm{check}_B(P') = \mathsf{ok}\,\Delta`. By Bare checker soundness
({name}`CoreCpp.Bare.CheckSound.check_sound`), $`\vdash_B P' \Rightarrow \Delta`.
Applying rule {lit}`Core-Prog` derives $`\vdash P \Rightarrow \Delta`.
-/
theorem check_sound {p : Program} {Δ : Bare.Delta} :
    Check.check p = .ok Δ → Static.ProgCheck p Δ := by
  intro h
  unfold Check.check at h
  cases htr : Transform.transform p with
  | error e =>
    simp [htr, bind, Except.bind] at h
  | ok b =>
    simp [htr, bind, Except.bind] at h
    exact .prog p b Δ htr (Bare.CheckSound.check_sound h)

end CoreCpp.CheckSound
