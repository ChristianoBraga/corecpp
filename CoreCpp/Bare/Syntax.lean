/-!
# Bare Core C++ abstract syntax

The abstract syntax of Bare Core C++ (`B`), from `.claude/bare-core-cpp.md`.
Every type, expression, command, member and declaration of `B` appears here,
together with signatures `Sig`, value categories `ValCat`, static resolutions
`Res`, the resolution map `Delta`, type substitution and label extraction.
This module imports no other project module.
-/

namespace CoreCpp.Bare

/-- A globally qualified name `::N₁::…::Nₖ::C`. When `ns` is empty it denotes
`::C`. -/
structure QualName where
  ns   : List String := []
  name : String
  deriving Repr, BEq, DecidableEq, Inhabited

def QualName.toString (q : QualName) : String :=
  let prefix_ := if q.ns.isEmpty then "" else "::".intercalate q.ns ++ "::"
  s!"::{prefix_}{q.name}"

instance : ToString QualName := ⟨QualName.toString⟩

/-- Types of Bare Core C++. `cls qn []` is a non-template class `::N̄::C` and
`cls qn τ̄` (non-empty `τ̄`) is a specialization `::N̄::C<τ̄>`. `tparam T` is a
template type parameter. `nullT` (`nullptr_t`) belongs to the static semantics
only and never appears in a program of `B`. -/
inductive Ty where
  | int
  | bool
  | void
  | cls (qn : QualName) (targs : List Ty)
  | tparam (name : String)
  | ptr (t : Ty)
  | nullT
  deriving Repr, Inhabited

mutual
def Ty.beq : Ty → Ty → Bool
  | .int, .int | .bool, .bool | .void, .void | .nullT, .nullT => true
  | .cls q₁ as₁, .cls q₂ as₂ => decide (q₁ = q₂) && Ty.beqList as₁ as₂
  | .tparam a, .tparam b => a == b
  | .ptr a, .ptr b => Ty.beq a b
  | _, _ => false

def Ty.beqList : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as, b :: bs => Ty.beq a b && Ty.beqList as bs
  | _, _ => false
end

mutual
theorem Ty.eq_of_beq : ∀ {a b : Ty}, Ty.beq a b = true → a = b
  | .int, .int, _ | .bool, .bool, _ | .void, .void, _ | .nullT, .nullT, _ => rfl
  | .cls q₁ as₁, .cls q₂ as₂, h => by
    simp [Ty.beq] at h; rw [h.1, Ty.eqList_of_beqList h.2]
  | .tparam a, .tparam b, h => by simp [Ty.beq] at h; rw [h]
  | .ptr a, .ptr b, h => by simp [Ty.beq] at h; rw [Ty.eq_of_beq h]
  | .int, .bool, h | .int, .void, h | .int, .cls .., h | .int, .tparam _, h | .int, .ptr _, h | .int, .nullT, h
  | .bool, .int, h | .bool, .void, h | .bool, .cls .., h | .bool, .tparam _, h | .bool, .ptr _, h | .bool, .nullT, h
  | .void, .int, h | .void, .bool, h | .void, .cls .., h | .void, .tparam _, h | .void, .ptr _, h | .void, .nullT, h
  | .cls .., .int, h | .cls .., .bool, h | .cls .., .void, h | .cls .., .tparam _, h | .cls .., .ptr _, h | .cls .., .nullT, h
  | .tparam _, .int, h | .tparam _, .bool, h | .tparam _, .void, h | .tparam _, .cls .., h | .tparam _, .ptr _, h | .tparam _, .nullT, h
  | .ptr _, .int, h | .ptr _, .bool, h | .ptr _, .void, h | .ptr _, .cls .., h | .ptr _, .tparam _, h | .ptr _, .nullT, h
  | .nullT, .int, h | .nullT, .bool, h | .nullT, .void, h | .nullT, .cls .., h | .nullT, .tparam _, h | .nullT, .ptr _, h => by
    simp [Ty.beq] at h

theorem Ty.eqList_of_beqList : ∀ {as bs : List Ty}, Ty.beqList as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp [Ty.beqList] at h; rw [Ty.eq_of_beq h.1, Ty.eqList_of_beqList h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Ty.beqList] at h
end

mutual
theorem Ty.beq_refl : ∀ a : Ty, Ty.beq a a = true
  | .int | .bool | .void | .nullT => rfl
  | .cls q as => by simp [Ty.beq, Ty.beqList_refl as]
  | .tparam _ => by simp [Ty.beq]
  | .ptr a => by simp [Ty.beq, Ty.beq_refl a]

theorem Ty.beqList_refl : ∀ as : List Ty, Ty.beqList as as = true
  | [] => rfl
  | a :: as => by simp [Ty.beqList, Ty.beq_refl a, Ty.beqList_refl as]
end

instance : BEq Ty := ⟨Ty.beq⟩

instance : LawfulBEq Ty where
  eq_of_beq := Ty.eq_of_beq
  rfl := Ty.beq_refl _

instance : DecidableEq Ty := fun a b =>
  if h : Ty.beq a b then isTrue (Ty.eq_of_beq h) else isFalse fun e => h (e ▸ Ty.beq_refl a)

mutual
def Ty.noVoid : Ty → Bool
  | .void => false
  | .int | .bool | .tparam _ | .nullT => true
  | .cls _ as => Ty.noVoidList as
  | .ptr t => Ty.noVoid t

def Ty.noVoidList : List Ty → Bool
  | [] => true
  | a :: as => Ty.noVoid a && Ty.noVoidList as
end

mutual
/-- Whether a type contains no `tparam` and no `nullT`. -/
def Ty.isConcrete : Ty → Bool
  | .int | .bool | .void => true
  | .cls _ as => Ty.isConcreteList as
  | .ptr t => Ty.isConcrete t
  | .tparam _ | .nullT => false

def Ty.isConcreteList : List Ty → Bool
  | [] => true
  | a :: as => Ty.isConcrete a && Ty.isConcreteList as
end

/-- Whether a type is a valid value or array element type (`int`, `bool` or
non-`void` pointer). -/
def Ty.isValueTy : Ty → Bool
  | .int | .bool => true
  | .ptr t => t.noVoid && t.isConcrete
  | _ => false

/-- Whether a type is an array element type (`int`, `bool` or non-`void`
pointer). -/
abbrev Ty.isElem : Ty → Bool := Ty.isValueTy

/-- A concrete class or template specialization key `::N̄::C` or `::N̄::C<τ̄>`. -/
structure ClassKey where
  qn    : QualName
  targs : List Ty := []
  deriving Repr, BEq, DecidableEq, Inhabited

def ClassKey.toTy (c : ClassKey) : Ty := .cls c.qn c.targs

def Ty.asClassKey? : Ty → Option ClassKey
  | .cls qn ts => some ⟨qn, ts⟩
  | _ => none

/-! ## Type substitution -/

mutual
/-- Substitute template type parameters `θ` into a type. -/
def Ty.subst (θ : List (String × Ty)) : Ty → Ty
  | .int => .int
  | .bool => .bool
  | .void => .void
  | .nullT => .nullT
  | .tparam name =>
    match θ.find? (·.1 == name) with
    | some (_, t) => t
    | none => .tparam name
  | .cls qn ts => .cls qn (Ty.substList θ ts)
  | .ptr t => .ptr (Ty.subst θ t)

def Ty.substList (θ : List (String × Ty)) : List Ty → List Ty
  | [] => []
  | t :: ts => Ty.subst θ t :: Ty.substList θ ts
end

def ClassKey.subst (θ : List (String × Ty)) (c : ClassKey) : ClassKey :=
  ⟨c.qn, Ty.substList θ c.targs⟩

/-- A value or reference type `υ ::= τ | τ&`, used for parameter types (and
signatures) and for method result types. -/
structure ParamTy where
  ty    : Ty
  byRef : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

def ParamTy.subst (θ : List (String × Ty)) (p : ParamTy) : ParamTy :=
  ⟨p.ty.subst θ, p.byRef⟩

/-- Unary operators `⊖ ∈ {!, -}`. -/
inductive UnOp where
  | not
  | neg
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Binary operators `⊕ ∈ {+, -, *, /, %, ==, !=, <, <=, >, >=}`. -/
inductive BinOp where
  | add | sub | mul | div | mod
  | eq | ne | lt | le | gt | ge
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Method names `m`: identifiers, `operator⊕`, and `operator[]`. -/
inductive MethodName where
  | ident (name : String)
  | op (op : BinOp)
  | index
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Label `ι` identifying a node whose evaluation depends on `Δ`. -/
abbrev Label := Nat

/-- Function, method, constructor and destructor keys `F`. Parameter-type-lists
preserve `byRef`, keeping `f(int)` and `f(int&)` distinct. -/
inductive Sig where
  | fn (name : String) (params : List ParamTy)
  | method (cls : ClassKey) (m : MethodName) (params : List ParamTy)
  | ctor (cls : ClassKey) (params : List ParamTy)
  | dtor (cls : ClassKey)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Value category `k ∈ {lv, pr}`. -/
inductive ValCat where
  | lv
  | pr
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Zero-initialization value for array elements and implicit-ctor fields. -/
inductive InitVal where
  | zero
  | fals
  | null
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The initial value for a value/element type `τ`. -/
def Ty.initVal? : Ty → Option InitVal
  | .int => some .zero
  | .bool => some .fals
  | .ptr _ => some .null
  | _ => none

/-- Static resolutions stored in `Δ(F, ι)`. -/
inductive Res where
  | fnCall (sig : Sig)
  | methodStatic (sig : Sig)
  | methodVirtual (sig : Sig)
  | builtinOp (op : BinOp)
  | opMember (sig : Sig)
  | builtinSub
  | subMember (sig : Sig)
  | condCat (k : ValCat)
  | newObj (cls : ClassKey)
  | newArr (init : InitVal)
  | deleteCls (cls : ClassKey)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The static semantic object `Δ`, mapping `(F, ι)` to its resolution. -/
abbrev Delta := Sig × Label → Option Res

/-- Parameter `π ::= τ x | τ& x`. -/
structure Param where
  pty  : ParamTy
  name : String
  deriving Repr, BEq, DecidableEq, Inhabited

def Param.subst (θ : List (String × Ty)) (p : Param) : Param :=
  ⟨p.pty.subst θ, p.name⟩

/-- Visibility `a ::= public | private`. -/
inductive Vis where
  | pub
  | priv
  deriving Repr, BEq, DecidableEq, Inhabited

mutual

/-- Expressions of `B`. -/
inductive Expr where
  | intLit (z : Nat)
  | boolLit (b : Bool)
  | nullptr
  | var (x : String)
  | this
  | unop (op : UnOp) (e : Expr)
  | binop (op : BinOp) (l r : Expr) (lbl : Label)
  | and (l r : Expr)
  | or (l r : Expr)
  | cond (c t e : Expr) (lbl : Label)
  | call (f : String) (args : List Expr) (lbl : Label)
  | methodCall (recv : Expr) (m : String) (args : List Expr) (lbl : Label)
  | field (e : Expr) (g : String)
  | deref (e : Expr)
  | index (e i : Expr) (lbl : Label)
  | newObj (ty : Ty) (args : List Expr) (lbl : Label)
  | newArr (ty : Ty) (size : Expr) (lbl : Label)
  deriving Repr, Inhabited

/-- Commands of `B`. -/
inductive Cmd where
  | block (cs : List Cmd)
  | ite (c : Expr) (t e : List Cmd)
  | while (c : Expr) (body : List Cmd)
  | retVoid
  | ret (e : Expr)
  | decl (ty : Ty) (x : String) (init : Expr)
  | declRef (ty : Ty) (x : String) (init : Expr)
  | declAuto (x : String) (init : Expr)
  | assign (lhs rhs : Expr)
  | exprStmt (e : Expr)
  | delete (e : Expr) (lbl : Label)
  | deleteArr (e : Expr)
  deriving Repr, Inhabited

end

/-- Class members `μ` of `B`, each carrying explicit visibility. -/
inductive Member where
  | field (vis : Vis) (ty : Ty) (name : String)
  | method (vis : Vis) (isVirtual : Bool) (ret : ParamTy) (name : MethodName)
      (params : List Param) (isOverride : Bool) (body : List Cmd)
  | ctor (vis : Vis) (name : String) (params : List Param) (body : List Cmd)
  | dtor (vis : Vis) (isVirtual : Bool) (name : String) (body : List Cmd)
  deriving Repr, Inhabited

/-- Top-level and namespace declarations `d` of `B`. -/
inductive Decl where
  | ns (name : String) (decls : List Decl)
  | clsFwd (name : String)
  | clsDef (name : String) (base : Option ClassKey) (members : List Member)
  | tmplDef (tparams : List String) (name : String) (base : Option ClassKey) (members : List Member)
  | fnDecl (ret : Ty) (name : String) (params : List Param)
  | fnDef (ret : Ty) (name : String) (params : List Param) (body : List Cmd)
  deriving Repr, Inhabited

/-- A program `P ::= d̄` of `B`. -/
abbrev Program := List Decl

/-! ## Label extraction -/

mutual

def Expr.labels : Expr → List Label
  | .intLit _ | .boolLit _ | .nullptr | .var _ | .this => []
  | .unop _ e | .field e _ | .deref e => e.labels
  | .binop _ l r ι => ι :: l.labels ++ r.labels
  | .and l r | .or l r => l.labels ++ r.labels
  | .cond c t e ι => ι :: c.labels ++ t.labels ++ e.labels
  | .call _ es ι => ι :: Expr.labelsList es
  | .methodCall r _ es ι => ι :: r.labels ++ Expr.labelsList es
  | .index e i ι => ι :: e.labels ++ i.labels
  | .newObj _ es ι => ι :: Expr.labelsList es
  | .newArr _ s ι => ι :: s.labels

def Expr.labelsList : List Expr → List Label
  | [] => []
  | e :: es => e.labels ++ Expr.labelsList es

def Cmd.labels : Cmd → List Label
  | .block cs => Cmd.labelsList cs
  | .ite c t e => c.labels ++ Cmd.labelsList t ++ Cmd.labelsList e
  | .while c b => c.labels ++ Cmd.labelsList b
  | .retVoid => []
  | .ret e | .decl _ _ e | .declRef _ _ e | .declAuto _ e | .exprStmt e | .deleteArr e => e.labels
  | .assign l r => l.labels ++ r.labels
  | .delete e ι => ι :: e.labels

def Cmd.labelsList : List Cmd → List Label
  | [] => []
  | c :: cs => c.labels ++ Cmd.labelsList cs

end

/-! ## Extracting types mentioned in terms -/

mutual

def Expr.types : Expr → List Ty
  | .intLit _ | .boolLit _ | .nullptr | .var _ | .this => []
  | .unop _ e | .field e _ | .deref e => e.types
  | .binop _ l r _ | .and l r | .or l r | .index l r _ => l.types ++ r.types
  | .cond c t e _ => c.types ++ t.types ++ e.types
  | .call _ es _ => Expr.typesList es
  | .methodCall r _ es _ => r.types ++ Expr.typesList es
  | .newObj t es _ => t :: Expr.typesList es
  | .newArr t s _ => t :: s.types

def Expr.typesList : List Expr → List Ty
  | [] => []
  | e :: es => e.types ++ Expr.typesList es

def Cmd.types : Cmd → List Ty
  | .block cs => Cmd.typesList cs
  | .ite c t e => c.types ++ Cmd.typesList t ++ Cmd.typesList e
  | .while c b => c.types ++ Cmd.typesList b
  | .retVoid => []
  | .ret e | .declAuto _ e | .exprStmt e | .delete e _ | .deleteArr e => e.types
  | .decl t _ e | .declRef t _ e => t :: e.types
  | .assign l r => l.types ++ r.types

def Cmd.typesList : List Cmd → List Ty
  | [] => []
  | c :: cs => c.types ++ Cmd.typesList cs

end

/-! ## Template specializations occurring in types -/

mutual

/-- All template specializations `C<τ̄>` (with `τ̄` non-empty) occurring inside
a type, including nested inside template arguments. -/
def Ty.specializations : Ty → List ClassKey
  | .cls qn ts =>
    let nested := Ty.specializationsList ts
    if ts.isEmpty then nested else ⟨qn, ts⟩ :: nested
  | .ptr t => t.specializations
  | _ => []

def Ty.specializationsList : List Ty → List ClassKey
  | [] => []
  | t :: ts => t.specializations ++ Ty.specializationsList ts

end

end CoreCpp.Bare
