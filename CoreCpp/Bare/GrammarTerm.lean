import LL1

/-!
# Terminals of the grammar of Bare Core C++

The token classes of `grammar/bare-core-cpp.ebnf` and their conversion to and
from `LL1.EbnfFile`. This module imports only `LL1`.
-/

namespace CoreCpp.Bare.Grammar

open LL1

/-- A terminal of the grammar of Bare Core C++. -/
inductive Term where
  | kw (s : String)
  | sym (s : String)
  | typeId
  | varId
  | nsId
  | intLit
  deriving Repr, BEq, DecidableEq, Hashable

/-- The token classes of the EBNF file. -/
def classes : List String := ["TypeId", "VarId", "NsId", "IntLit"]

/-- The terminal corresponding to a string terminal of the EBNF file. -/
def Term.ofString (a : String) : Term :=
  if a == "TypeId" then .typeId
  else if a == "VarId" then .varId
  else if a == "NsId" then .nsId
  else if a == "IntLit" then .intLit
  else if a.any Char.isAlpha then .kw a
  else .sym a

/-- The string terminal of the EBNF file for a terminal. -/
def Term.toStr : Term → String
  | .kw s | .sym s => s
  | .typeId => "TypeId"
  | .varId => "VarId"
  | .nsId => "NsId"
  | .intLit => "IntLit"

mutual

def Ebnf.map (f : α → β) : Ebnf α → Ebnf β
  | .t a => .t (f a)
  | .n A => .n A
  | .seq es => .seq (Ebnf.mapAll f es)
  | .alt es => .alt (Ebnf.mapAll f es)
  | .star e => .star (Ebnf.map f e)
  | .opt e => .opt (Ebnf.map f e)

def Ebnf.mapAll (f : α → β) : List (Ebnf α) → List (Ebnf β)
  | [] => []
  | e :: es => Ebnf.map f e :: Ebnf.mapAll f es

end

/-- The rules of the EBNF file over `Term`. -/
def ofEbnf (rs : List (Rule String)) : List (Rule Term) :=
  rs.map fun r => ⟨r.lhs, Ebnf.map Term.ofString r.rhs⟩

/-- The rules over string terminals of the EBNF file. -/
def toEbnf (rs : List (Rule Term)) : List (Rule String) :=
  rs.map fun r => ⟨r.lhs, Ebnf.map Term.toStr r.rhs⟩

end CoreCpp.Bare.Grammar
