import CoreCpp.Transform
import CoreCpp.Bare.Dynamic

set_option doc.verso true

/-!
# Dynamic semantics of Core C++

The relational dynamic semantics of surface Core C++, defining
$`\vdash P \Downarrow o` via transformation $`\llbracket P \rrbracket = P'`
({name}`CoreCpp.Transform.transform`) into Bare Core C++ ($`B`) and the
relational dynamic semantics of $`B` ($`\vdash_B P' \Downarrow o`,
{name}`CoreCpp.Bare.Dynamic.ProgEval`).

## Judgment

* $`\vdash P \Downarrow o` ({lit}`ProgEval`), surface Core C++ program $`P`
  transforms to Bare Core C++ and evaluates to outcome $`o`.
-/

namespace CoreCpp.Dynamic

open CoreCpp

/-- Program dynamic judgment $`\vdash P \Downarrow o` for surface Core C++. -/
inductive ProgEval : Program → Bare.Dynamic.Outcome → Prop where
  /--
  $$`\dfrac{\llbracket P \rrbracket = P' \qquad \vdash_B P' \Downarrow o}{\vdash P \Downarrow o}\;\textsf{(Core-Run)}`
  -/
  | run (p : Program) (b : Bare.Program) (o : Bare.Dynamic.Outcome) :
      Transform.transform p = .ok b →
      Bare.Dynamic.ProgEval b o →
      ProgEval p o

end CoreCpp.Dynamic
