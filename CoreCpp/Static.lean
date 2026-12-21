import CoreCpp.Transform
import CoreCpp.Bare.Static

set_option doc.verso true

/-!
# Static semantics of Core C++

The relational static semantics of Core C++, defining $`\vdash P \Rightarrow \Delta`
via transformation $`\llbracket P \rrbracket = P'` ({name}`CoreCpp.Transform.transform`)
into Bare Core C++ ($`B`) and the relational static semantics of $`B`
($`\vdash_B P' \Rightarrow \Delta`, {name}`CoreCpp.Bare.Static.ProgCheck`).

## Judgment

* $`\vdash P \Rightarrow \Delta` ({lit}`ProgCheck`), Core C++ program $`P` checks
  with static resolution map $`\Delta`.
-/

namespace CoreCpp.Static

open CoreCpp

/-- Program static judgment $`\vdash P \Rightarrow \Delta` for surface Core C++. -/
inductive ProgCheck : Program → Bare.Delta → Prop where
  /--
  $$`\dfrac{\llbracket P \rrbracket = P' \qquad \vdash_B P' \Rightarrow \Delta}{\vdash P \Rightarrow \Delta}\;\textsf{(Core-Prog)}`
  -/
  | prog (p : Program) (b : Bare.Program) (Δ : Bare.Delta) :
      Transform.transform p = .ok b →
      Bare.Static.ProgCheck b Δ →
      ProgCheck p Δ

end CoreCpp.Static
