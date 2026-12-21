import CoreCpp.Static
import CoreCpp.Check
import CoreCpp.Bare.CheckComplete

set_option doc.verso true

/-!
# Completeness of the executable Core C++ type checker

Proves that every Core C++ program accepted by the relational static semantics
({name}`CoreCpp.Static.ProgCheck`) is accepted by {name}`CoreCpp.Check.check`,
yielding a static resolution map extensionally equal to $`\Delta`.
-/

namespace CoreCpp.CheckComplete

open CoreCpp

/--
Completeness of the executable Core C++ type checker.

$$`\dfrac{\vdash P \Rightarrow \Delta}{\exists \Delta',\ \mathrm{check}(P) = \mathsf{ok}\,\Delta' \land \forall k,\ \Delta'(k) = \Delta(k)}\;\textsf{(Core-Check-Complete)}`

Proof. Invert $`\vdash P \Rightarrow \Delta` by {lit}`Core-Prog` to obtain a
program $`P'` in $`B` with $`\llbracket P \rrbracket = P'` and
$`\vdash_B P' \Rightarrow \Delta`. By Bare checker completeness
({name}`CoreCpp.Bare.CheckComplete.check_complete`), there exists $`\Delta'`
such that $`\mathrm{check}_B(P') = \mathsf{ok}\,\Delta'` and
$`\Delta'(k) = \Delta(k)` for every key $`k`. Substituting
$`\llbracket P \rrbracket = P'` and $`\mathrm{check}_B(P') = \mathsf{ok}\,\Delta'`
into {name}`CoreCpp.Check.check` yields $`\mathrm{check}(P) = \mathsf{ok}\,\Delta'`.
-/
theorem check_complete {p : Program} {Δ : Bare.Delta} :
    Static.ProgCheck p Δ → ∃ Δ', Check.check p = .ok Δ' ∧ ∀ k, Δ' k = Δ k := by
  intro h
  match h with
  | .prog _ b _ htr hbare =>
    obtain ⟨Δ', hchk, heq⟩ := Bare.CheckComplete.check_complete hbare
    refine ⟨Δ', ?_, heq⟩
    unfold Check.check
    simp [htr, hchk, bind, Except.bind]

end CoreCpp.CheckComplete
