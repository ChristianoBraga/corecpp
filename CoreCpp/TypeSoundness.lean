import CoreCpp.Static
import CoreCpp.Eval
import CoreCpp.Bare.TypeSoundness

set_option doc.verso true

/-!
# Type soundness of Core C++

Lifts {name}`CoreCpp.Bare.TypeSoundness.type_soundness` across
{name}`CoreCpp.Transform.transform`: any well-typed surface Core C++ program
($`\vdash P \Rightarrow \Delta`) never gets stuck or fails static checking in
{name}`CoreCpp.Eval.eval`, and every normal return value is a 32-bit signed
integer.
-/

namespace CoreCpp.TypeSoundness

open CoreCpp

/--
Type soundness of surface Core C++.

$$`\dfrac{\vdash P \Rightarrow \Delta}{\forall \mathrm{fuel},\ \mathrm{eval}(\mathrm{fuel}, P) \neq \mathsf{stuck}\,m \land \mathrm{eval}(\mathrm{fuel}, P) \neq \mathsf{staticError}\,m \land (\mathrm{eval}(\mathrm{fuel}, P) = \mathsf{ok}\,r \to \exists n,\ r = \mathsf{val}\,n \land -2^{31} \le n \le 2^{31}-1)}\;\textsf{(Core-Type-Soundness)}`

Proof. Invert {lit}`Core-Prog` to obtain $`\llbracket P \rrbracket = P'` and
$`\vdash_B P' \Rightarrow \Delta`, then apply
{name}`CoreCpp.Bare.TypeSoundness.type_soundness`.
-/
theorem type_soundness {p : Program} {Δ : Bare.Delta}
    (hchk : Static.ProgCheck p Δ) (fuel : Nat) :
    (∀ msg, Eval.eval fuel p ≠ .stuck msg) ∧
    (∀ msg, Eval.eval fuel p ≠ .staticError msg) ∧
    (∀ r, Eval.eval fuel p = .ok (.res r) →
      ∃ n, r = .val (.int n) ∧ Bare.Static.int32Min ≤ n ∧ n ≤ Bare.Static.int32Max) := by
  match hchk with
  | .prog _ b _ htr hb =>
    simpa [Eval.eval, htr] using Bare.TypeSoundness.type_soundness hb fuel

/-- Never-stuck corollary of {name}`type_soundness` for surface Core C++. -/
theorem never_stuck {p : Program} {Δ : Bare.Delta}
    (hchk : Static.ProgCheck p Δ) (fuel : Nat) (msg : String) :
    Eval.eval fuel p ≠ .stuck msg :=
  (type_soundness hchk fuel).1 msg

end CoreCpp.TypeSoundness
