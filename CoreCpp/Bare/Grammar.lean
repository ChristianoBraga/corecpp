import LL1
import CoreCpp.Bare.GrammarTerm
import CoreCpp.Bare.GrammarRules

/-!
# The grammar of Bare Core C++ as an LL(1) grammar

The grammar lives in `grammar/bare-core-cpp.ebnf`. `lake exe ebnf2lean` writes
it as `CoreCpp/Bare/GrammarRules.lean`, which defines `rules`. The theorem
`isLL1_grammar` proves that its predictive parsing table has no conflict.
-/

namespace CoreCpp.Bare.Grammar

open LL1

/-- The grammar of Bare Core C++ in BNF. -/
def grammar : LL1.Grammar Term := translate "Program" rules

/-- The predictive parsing table of the grammar of Bare Core C++. -/
def table : Table Term := grammar.table

/-- The grammar of Bare Core C++ is LL(1). -/
theorem isLL1_grammar : grammar.isLL1 = true := by native_decide

end CoreCpp.Bare.Grammar
