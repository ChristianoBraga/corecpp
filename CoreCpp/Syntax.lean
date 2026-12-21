import CoreCpp.Bare.Syntax

/-!
# Core C++ source abstract syntax

Unexpanded abstract syntax produced by `CoreCpp.Parser` for `grammar/core-cpp.ebnf`.
Preserves `namespace` blocks, unqualified and partially qualified class
references, `if` without `else`, `for`, and `->` for `CoreCpp.Transform` to
desugar and resolve into `CoreCpp.Bare.Program`. Reuses `Bare.UnOp`,
`Bare.BinOp`, `Bare.MethodName` and `Bare.Vis`.
-/

namespace CoreCpp

/-- Qualification form of a written class or template name. -/
inductive QualKind where
  /-- Unqualified name `C` or `C<τ̄>`. -/
  | unqual
  /-- Partially qualified name `M₁::…::Mⱼ::C` (non-empty `ns`). -/
  | rel (ns : List String)
  /-- Globally qualified name `::C` or `::N₁::…::Nₖ::C`. -/
  | global (ns : List String)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Source types of Core C++. `targs = none` means no angle brackets were
written; `targs = some ts` means `<ts>` was written. -/
inductive Ty where
  | int
  | bool
  | void
  | cls (qual : QualKind) (name : String) (targs : Option (List Ty))
  | ptr (t : Ty)
  deriving Repr, Inhabited

/-- A written reference to a class, class template specialization, or type
parameter (used in base clauses and `new C(args)`). -/
structure ClassRef where
  qual  : QualKind
  name  : String
  targs : Option (List Ty) := none
  deriving Repr, Inhabited

def ClassRef.toTy (r : ClassRef) : Ty := .cls r.qual r.name r.targs

/-- Value or reference parameter or method return type `τ` or `τ&`. -/
structure ParamTy where
  ty    : Ty
  byRef : Bool := false
  deriving Repr, Inhabited

/-- A parameter `τ x` or `τ& x`. -/
structure Param where
  pty  : ParamTy
  name : String
  deriving Repr, Inhabited

mutual

/-- Source expressions of Core C++. -/
inductive Expr where
  | intLit     (z : Nat)
  | boolLit    (b : Bool)
  | nullptr
  | var        (x : String)
  | this
  | unop       (op : Bare.UnOp) (e : Expr)
  | binop      (op : Bare.BinOp) (l r : Expr)
  | and        (l r : Expr)
  | or         (l r : Expr)
  | cond       (c t e : Expr)
  | call       (f : String) (args : List Expr)
  | methodCall (recv : Expr) (arrow : Bool) (m : String) (args : List Expr)
  | field      (recv : Expr) (arrow : Bool) (g : String)
  | deref      (e : Expr)
  | index      (e i : Expr)
  | newObj     (ref : ClassRef) (args : List Expr)
  | newArr     (ty : Ty) (size : Expr)
  deriving Repr, Inhabited

/-- Source commands of Core C++. -/
inductive Cmd where
  | block     (cs : List Cmd)
  | ite       (c : Expr) (t : List Cmd) (e : Option (List Cmd))
  | while     (c : Expr) (body : List Cmd)
  | for       (init : Cmd) (c : Expr) (step : Cmd) (body : List Cmd)
  | retVoid
  | ret       (e : Expr)
  | decl      (ty : Ty) (x : String) (init : Expr)
  | declRef   (ty : Ty) (x : String) (init : Expr)
  | declAuto  (x : String) (init : Expr)
  | assign    (lhs rhs : Expr)
  | exprStmt  (e : Expr)
  | delete    (e : Expr)
  | deleteArr (e : Expr)
  deriving Repr, Inhabited

end

/-- Source class members, each carrying the visibility of its section. -/
inductive Member where
  | field  (vis : Bare.Vis) (ty : Ty) (name : String)
  | method (vis : Bare.Vis) (isVirtual : Bool) (ret : ParamTy)
           (name : Bare.MethodName) (params : List Param)
           (isOverride : Bool) (body : List Cmd)
  | ctor   (vis : Bare.Vis) (name : String) (params : List Param) (body : List Cmd)
  | dtor   (vis : Bare.Vis) (isVirtual : Bool) (name : String) (body : List Cmd)
  deriving Repr, Inhabited

/-- Top-level and namespace declarations of Core C++. -/
inductive Decl where
  | ns      (name : String) (decls : List Decl)
  | clsFwd  (name : String)
  | clsDef  (name : String) (base : Option ClassRef) (members : List Member)
  | tmplDef (tparams : List String) (name : String)
            (base : Option ClassRef) (members : List Member)
  | fnDecl  (ret : Ty) (name : String) (params : List Param)
  | fnDef   (ret : Ty) (name : String) (params : List Param) (body : List Cmd)
  deriving Repr, Inhabited

/-- A Core C++ program. -/
abbrev Program := List Decl

end CoreCpp
