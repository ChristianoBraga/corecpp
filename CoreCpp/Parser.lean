import CoreCpp.Token
import CoreCpp.Lexer
import CoreCpp.Syntax

/-!
# Core C++ parser

LL(1) recursive descent parser over the `Array Token` produced by
`CoreCpp.lex`, matching `grammar/core-cpp.ebnf`. Preserves `namespace` blocks
and unresolved `ClassRef` nodes for `CoreCpp.Transform`.
-/

namespace CoreCpp

/-- Parser state: token array and current cursor index. -/
structure PState where
  toks : Array Token
  pos  : Nat := 0

/-- Parser monad. -/
abbrev P := StateT PState (Except String)

namespace P

def peek : P Token := do
  let s ← get
  return s.toks.getD s.pos .eof

def peekAt (k : Nat) : P Token := do
  let s ← get
  return s.toks.getD (s.pos + k) .eof

def advance : P Unit := modify fun s => { s with pos := s.pos + 1 }

def fail (msg : String) : P α := do
  let t ← peek
  let s ← get
  throw s!"syntax error at token {s.pos} ('{t}'): {msg}"

def expect (t : Token) : P Unit := do
  if (← peek) == t then advance else fail s!"expected '{t}'"

def expectSym (s : String) : P Unit := expect (.sym s)

def accept (t : Token) : P Bool := do
  if (← peek) == t then advance; return true else return false

def acceptSym (s : String) : P Bool := accept (.sym s)

def varId : P String := do
  match ← peek with
  | .varId x => advance; return x
  | _ => fail "expected variable identifier"

def typeId : P String := do
  match ← peek with
  | .typeId x => advance; return x
  | _ => fail "expected type identifier"

def nsId : P String := do
  match ← peek with
  | .nsId x => advance; return x
  | _ => fail "expected namespace identifier"

/--
```
Name = TypeId | VarId ;
```
-/
def name : P String := do
  match ← peek with
  | .typeId x | .varId x => advance; return x
  | _ => fail "expected a name"

end P

open P

/--
```
BasicType = "int" | "bool" | "void" ;
```
-/
def basicType : P Ty := do
  match ← peek with
  | .kw "int"  => advance; return .int
  | .kw "bool" => advance; return .bool
  | .kw "void" => advance; return .void
  | _ => fail "expected basic type"

/-- Whether a token opens `Type` (and therefore `LocalDecl`). Disjoint from
`FIRST(Expr)`. -/
def isTypeStart : Token → Bool
  | .kw "int" | .kw "bool" | .kw "void" | .sym "::" | .nsId _ | .typeId _ => true
  | _ => false

/-- Consume zero or more `*` tokens and wrap `t` in `Ty.ptr`. -/
partial def ptrStars (t : Ty) : P Ty := do
  let mut acc := t
  while ← acceptSym "*" do
    acc := .ptr acc
  return acc

mutual

/--
```
TemplateArgs = "<" Type { "," Type } ">" ;
```
-/
partial def templateArgs : P (List Ty) := do
  expectSym "<"
  let mut ts := [← type]
  while ← acceptSym "," do
    ts := ts ++ [← type]
  expectSym ">"
  return ts

/--
```
QualTail = NsId "::" QualTail | TypeId [ TemplateArgs ] ;
```
-/
partial def qualTail (accNs : List String) : P (List String × String × Option (List Ty)) := do
  match ← peek with
  | .nsId n =>
    advance
    expectSym "::"
    qualTail (accNs ++ [n])
  | .typeId n =>
    advance
    let targs ← if (← peek) == .sym "<" then some <$> templateArgs else pure none
    return (accNs, n, targs)
  | _ => fail "expected qualified type name after ::"

/--
```
ClassType = "::" QualTail | NsId "::" QualTail | TypeId [ TemplateArgs ] ;
```
-/
partial def classType : P ClassRef := do
  match ← peek with
  | .sym "::" =>
    advance
    let (ns, n, targs) ← qualTail []
    return ⟨.global ns, n, targs⟩
  | .nsId first =>
    advance
    expectSym "::"
    let (ns, n, targs) ← qualTail [first]
    return ⟨.rel ns, n, targs⟩
  | .typeId n =>
    advance
    let targs ← if (← peek) == .sym "<" then some <$> templateArgs else pure none
    return ⟨.unqual, n, targs⟩
  | _ => fail "expected class type"

/--
```
Type = BasicType { "*" } | ClassType { "*" } ;
```
-/
partial def type : P Ty := do
  match ← peek with
  | .kw "int" | .kw "bool" | .kw "void" =>
    ptrStars (← basicType)
  | .sym "::" | .nsId _ | .typeId _ =>
    ptrStars (← classType).toTy
  | _ => fail "expected type"

end

mutual

/--
```
Expr = OrExpr [ "?" Expr ":" Expr ] ;
```
-/
partial def expr : P Expr := do
  let c ← orExpr
  if ← acceptSym "?" then
    let t ← expr
    expectSym ":"
    let e ← expr
    return .cond c t e
  else return c

/--
```
OrExpr = AndExpr { "||" AndExpr } ;
```
-/
partial def orExpr : P Expr := do
  let mut l ← andExpr
  while ← acceptSym "||" do
    let r ← andExpr
    l := .or l r
  return l

/--
```
AndExpr = EqExpr { "&&" EqExpr } ;
```
-/
partial def andExpr : P Expr := do
  let mut l ← eqExpr
  while ← acceptSym "&&" do
    let r ← eqExpr
    l := .and l r
  return l

/--
```
EqExpr = RelExpr { ( "==" | "!=" ) RelExpr } ;
```
-/
partial def eqExpr : P Expr := do
  let mut l ← relExpr
  repeat
    match ← peek with
    | .sym "==" => advance; let r ← relExpr; l := .binop .eq l r
    | .sym "!=" => advance; let r ← relExpr; l := .binop .ne l r
    | _ => break
  return l

/--
```
RelExpr = AddExpr { ( "<" | "<=" | ">" | ">=" ) AddExpr } ;
```
-/
partial def relExpr : P Expr := do
  let mut l ← addExpr
  repeat
    match ← peek with
    | .sym "<"  => advance; let r ← addExpr; l := .binop .lt l r
    | .sym "<=" => advance; let r ← addExpr; l := .binop .le l r
    | .sym ">"  => advance; let r ← addExpr; l := .binop .gt l r
    | .sym ">=" => advance; let r ← addExpr; l := .binop .ge l r
    | _ => break
  return l

/--
```
AddExpr = MulExpr { ( "+" | "-" ) MulExpr } ;
```
-/
partial def addExpr : P Expr := do
  let mut l ← mulExpr
  repeat
    match ← peek with
    | .sym "+" => advance; let r ← mulExpr; l := .binop .add l r
    | .sym "-" => advance; let r ← mulExpr; l := .binop .sub l r
    | _ => break
  return l

/--
```
MulExpr = UnaryExpr { ( "*" | "/" | "%" ) UnaryExpr } ;
```
-/
partial def mulExpr : P Expr := do
  let mut l ← unaryExpr
  repeat
    match ← peek with
    | .sym "*" => advance; let r ← unaryExpr; l := .binop .mul l r
    | .sym "/" => advance; let r ← unaryExpr; l := .binop .div l r
    | .sym "%" => advance; let r ← unaryExpr; l := .binop .mod l r
    | _ => break
  return l

/--
```
UnaryExpr = ( "!" | "-" | "*" ) UnaryExpr
          | "new" NewTarget
          | PostfixExpr ;
```
-/
partial def unaryExpr : P Expr := do
  match ← peek with
  | .sym "!" => advance; return .unop .not (← unaryExpr)
  | .sym "-" => advance; return .unop .neg (← unaryExpr)
  | .sym "*" => advance; return .deref (← unaryExpr)
  | .kw "new" => advance; newTarget
  | _ => postfixExpr

/--
```
NewTarget = BasicType { "*" } "[" Expr "]" "(" ")"
          | ClassType ( Args | { "*" } "[" Expr "]" "(" ")" ) ;
```
-/
partial def newTarget : P Expr := do
  match ← peek with
  | .kw "int" | .kw "bool" | .kw "void" =>
    let ty ← ptrStars (← basicType)
    expectSym "["
    let sz ← expr
    expectSym "]"
    expectSym "("
    expectSym ")"
    return .newArr ty sz
  | .sym "::" | .nsId _ | .typeId _ =>
    let ref ← classType
    if (← peek) == .sym "(" then
      return .newObj ref (← args)
    else
      let ty ← ptrStars ref.toTy
      expectSym "["
      let sz ← expr
      expectSym "]"
      expectSym "("
      expectSym ")"
      return .newArr ty sz
  | _ => fail "expected type after new"

/--
```
PostfixExpr = Primary Chain ;
Chain = [ ( "[" Expr "]" Chain | "." VarId After | "->" VarId After ) ] ;
After = Args Chain | Chain ;
```
-/
partial def postfixExpr : P Expr := do
  let mut e ← primary
  repeat
    match ← peek with
    | .sym "[" =>
      advance
      let i ← expr
      expectSym "]"
      e := .index e i
    | .sym "." =>
      advance
      let f ← varId
      if (← peek) == .sym "(" then
        e := .methodCall e false f (← args)
      else
        e := .field e false f
    | .sym "->" =>
      advance
      let f ← varId
      if (← peek) == .sym "(" then
        e := .methodCall e true f (← args)
      else
        e := .field e true f
    | _ => break
  return e

/--
```
Primary = IntLit | "true" | "false" | "nullptr" | "this"
        | VarId [ Args ] | "(" Expr ")" ;
```
-/
partial def primary : P Expr := do
  match ← peek with
  | .intLit n     => advance; return .intLit n
  | .kw "true"    => advance; return .boolLit true
  | .kw "false"   => advance; return .boolLit false
  | .kw "nullptr" => advance; return .nullptr
  | .kw "this"    => advance; return .this
  | .varId x =>
    advance
    if (← peek) == .sym "(" then
      return .call x (← args)
    else
      return .var x
  | .sym "(" =>
    advance
    let e ← expr
    expectSym ")"
    return e
  | _ => fail "expected primary expression"

/--
```
Args = "(" [ Expr { "," Expr } ] ")" ;
```
-/
partial def args : P (List Expr) := do
  expectSym "("
  if ← acceptSym ")" then return []
  let mut acc := [← expr]
  while ← acceptSym "," do
    acc := acc ++ [← expr]
  expectSym ")"
  return acc

/--
```
Param = Type [ "&" ] VarId ;
```
-/
partial def param : P Param := do
  let t ← type
  let isRef ← acceptSym "&"
  let x ← varId
  return ⟨⟨t, isRef⟩, x⟩

/--
```
Params = "(" [ Param { "," Param } ] ")" ;
```
-/
partial def params : P (List Param) := do
  expectSym "("
  if ← acceptSym ")" then return []
  let mut acc := [← param]
  while ← acceptSym "," do
    acc := acc ++ [← param]
  expectSym ")"
  return acc

/--
```
ExprStatement = OrExpr ( "?" Expr ":" Expr | [ "=" Expr ] ) ;
```
-/
partial def exprStatement : P Cmd := do
  let l ← orExpr
  if ← acceptSym "?" then
    let t ← expr
    expectSym ":"
    let e ← expr
    return .exprStmt (.cond l t e)
  else if ← acceptSym "=" then
    let r ← expr
    return .assign l r
  else
    return .exprStmt l

/--
```
LocalDecl = "auto" VarId "=" Expr
          | Type [ "&" ] VarId "=" Expr ;
```
-/
partial def localDecl : P Cmd := do
  if ← accept (.kw "auto") then
    let x ← varId
    expectSym "="
    return .declAuto x (← expr)
  else
    let t ← type
    let isRef ← acceptSym "&"
    let x ← varId
    expectSym "="
    let e ← expr
    return if isRef then .declRef t x e else .decl t x e

/--
```
ForInit = LocalDecl | ExprStatement ;
```
-/
partial def forInit : P Cmd := do
  match ← peek with
  | .kw "auto" => localDecl
  | t => if isTypeStart t then localDecl else exprStatement

/--
```
Block = "{" { Statement } "}" ;
```
-/
partial def block : P (List Cmd) := do
  expectSym "{"
  let mut acc : List Cmd := []
  while (← peek) != .sym "}" do
    if (← peek) == .eof then fail "unclosed block"
    acc := acc ++ [← statement]
  expectSym "}"
  return acc

/--
```
Statement = Block
          | "if" "(" Expr ")" Block [ "else" Block ]
          | "while" "(" Expr ")" Block
          | "for" "(" ForInit ";" Expr ";" ExprStatement ")" Block
          | "return" [ Expr ] ";"
          | "delete" [ "[" "]" ] Expr ";"
          | LocalDecl ";"
          | ExprStatement ";" ;
```
-/
partial def statement : P Cmd := do
  match ← peek with
  | .sym "{" => return .block (← block)
  | .kw "if" =>
    advance; expectSym "("
    let c ← expr
    expectSym ")"
    let t ← block
    let e ← if ← accept (.kw "else") then some <$> block else pure none
    return .ite c t e
  | .kw "while" =>
    advance; expectSym "("
    let c ← expr
    expectSym ")"
    return .while c (← block)
  | .kw "for" =>
    advance; expectSym "("
    let i ← forInit
    expectSym ";"
    let c ← expr
    expectSym ";"
    let s ← exprStatement
    expectSym ")"
    return .for i c s (← block)
  | .kw "return" =>
    advance
    if ← acceptSym ";" then return .retVoid
    let e ← expr
    expectSym ";"
    return .ret e
  | .kw "delete" =>
    advance
    if ← acceptSym "[" then
      expectSym "]"
      let e ← expr
      expectSym ";"
      return .deleteArr e
    else
      let e ← expr
      expectSym ";"
      return .delete e
  | .kw "auto" =>
    let d ← localDecl
    expectSym ";"
    return d
  | t =>
    if isTypeStart t then
      let d ← localDecl
      expectSym ";"
      return d
    else
      let s ← exprStatement
      expectSym ";"
      return s

end

/--
```
Op = "+" | "-" | "*" | "/" | "%" | "==" | "!="
   | "<" | "<=" | ">" | ">=" | "[" "]" ;
```
-/
def opName : P Bare.MethodName := do
  match ← peek with
  | .sym "["  => advance; expectSym "]"; return .index
  | .sym "+"  => advance; return .op .add
  | .sym "-"  => advance; return .op .sub
  | .sym "*"  => advance; return .op .mul
  | .sym "/"  => advance; return .op .div
  | .sym "%"  => advance; return .op .mod
  | .sym "==" => advance; return .op .eq
  | .sym "!=" => advance; return .op .ne
  | .sym "<"  => advance; return .op .lt
  | .sym "<=" => advance; return .op .le
  | .sym ">"  => advance; return .op .gt
  | .sym ">=" => advance; return .op .ge
  | _ => fail "expected an overloadable operator"

/--
```
MemberRest = "&" ( VarId Params [ "override" ] Block | "operator" Op Params Block )
           | VarId ( ";" | Params [ "override" ] Block )
           | "operator" Op Params Block ;
```
-/
partial def memberRest (vis : Bare.Vis) (t : Ty) : P Member := do
  if ← acceptSym "&" then
    if ← accept (.kw "operator") then
      let m ← opName
      let ps ← params
      let b ← block
      return .method vis false ⟨t, true⟩ m ps false b
    else
      let name ← varId
      let ps ← params
      let ovr ← accept (.kw "override")
      let b ← block
      return .method vis false ⟨t, true⟩ (.ident name) ps ovr b
  else if ← accept (.kw "operator") then
    let m ← opName
    let ps ← params
    let b ← block
    return .method vis false ⟨t, false⟩ m ps false b
  else
    let name ← varId
    if ← acceptSym ";" then
      return .field vis t name
    else
      let ps ← params
      let ovr ← accept (.kw "override")
      let b ← block
      return .method vis false ⟨t, false⟩ (.ident name) ps ovr b

/--
```
Member = "virtual" ( Type [ "&" ] VarId Params [ "override" ] Block | "~" TypeId "(" ")" Block )
       | "~" TypeId "(" ")" Block
       | ( BasicType | "::" QualTail | NsId "::" QualTail ) { "*" } MemberRest
       | TypeId ( Params Block | [ TemplateArgs ] { "*" } MemberRest ) ;
```
-/
partial def member (vis : Bare.Vis) : P Member := do
  match ← peek with
  | .kw "virtual" =>
    advance
    if ← acceptSym "~" then
      let n ← typeId
      expectSym "("; expectSym ")"
      return .dtor vis true n (← block)
    else
      let t ← type
      let isRef ← acceptSym "&"
      let name ← varId
      let ps ← params
      let ovr ← accept (.kw "override")
      let b ← block
      return .method vis true ⟨t, isRef⟩ (.ident name) ps ovr b
  | .sym "~" =>
    advance
    let n ← typeId
    expectSym "("; expectSym ")"
    return .dtor vis false n (← block)
  | .typeId n =>
    if (← peekAt 1) == .sym "(" then
      advance
      let ps ← params
      let b ← block
      return .ctor vis n ps b
    else
      advance
      let targs ← if (← peek) == .sym "<" then some <$> templateArgs else pure none
      let t ← ptrStars (.cls .unqual n targs)
      memberRest vis t
  | .kw "int" | .kw "bool" | .kw "void" =>
    let t ← ptrStars (← basicType)
    memberRest vis t
  | .sym "::" | .nsId _ =>
    let t ← ptrStars (← classType).toTy
    memberRest vis t
  | _ => fail "expected class member"

/--
```
ClassBody = [ ":" "public" ClassType ] "{" { Member } { Section } "}" ";" ;
Section = ( "public" | "private" ) ":" { Member } ;
```
-/
partial def classBody : P (Option ClassRef × List Member) := do
  let base ← if ← acceptSym ":" then
      expect (.kw "public")
      pure (some (← classType))
    else pure none
  expectSym "{"
  let mut vis : Bare.Vis := .priv
  let mut members : List Member := []
  while (← peek) != .sym "}" do
    match ← peek with
    | .eof => fail "unclosed class"
    | .kw "public" => advance; expectSym ":"; vis := .pub
    | .kw "private" => advance; expectSym ":"; vis := .priv
    | _ => members := members ++ [← member vis]
  expectSym "}"
  expectSym ";"
  return (base, members)

/--
```
Class = "class" TypeId ( ";" | ClassBody ) ;
```
-/
partial def classDecl : P Decl := do
  expect (.kw "class")
  let n ← typeId
  if ← acceptSym ";" then
    return .clsFwd n
  else
    let (base, ms) ← classBody
    return .clsDef n base ms

/--
```
TemplateClass = "template" "<" "typename" TypeId { "," "typename" TypeId } ">" "class" TypeId ClassBody ;
```
-/
partial def templateClass : P Decl := do
  expect (.kw "template")
  expectSym "<"
  expect (.kw "typename")
  let mut tps := [← typeId]
  while ← acceptSym "," do
    expect (.kw "typename")
    tps := tps ++ [← typeId]
  expectSym ">"
  expect (.kw "class")
  let n ← typeId
  let (base, ms) ← classBody
  return .tmplDef tps n base ms

/--
```
Function = Type VarId Params ( Block | ";" ) ;
```
-/
def functionDecl : P Decl := do
  let t ← type
  let f ← varId
  let ps ← params
  if ← acceptSym ";" then
    return .fnDecl t f ps
  else
    return .fnDef t f ps (← block)

mutual

/--
```
Namespace = "namespace" Name "{" { NsDeclaration } "}" ;
```
-/
partial def namespaceDecl : P Decl := do
  expect (.kw "namespace")
  let n ← P.name
  expectSym "{"
  let mut ds : List Decl := []
  while (← peek) != .sym "}" do
    if (← peek) == .eof then fail s!"unclosed namespace {n}"
    ds := ds ++ [← nsDeclaration]
  expectSym "}"
  return .ns n ds

/--
```
NsDeclaration = Namespace | TemplateClass | Class ;
```
-/
partial def nsDeclaration : P Decl := do
  match ← peek with
  | .kw "namespace" => namespaceDecl
  | .kw "template"  => templateClass
  | .kw "class"     => classDecl
  | _ => fail "expected namespace, class template or class inside namespace"

end

/--
```
Declaration = Namespace | TemplateClass | Class | Function ;
```
-/
partial def declaration : P Decl := do
  match ← peek with
  | .kw "namespace" => namespaceDecl
  | .kw "template"  => templateClass
  | .kw "class"     => classDecl
  | _ => functionDecl

/--
```
Program = { Declaration } ;
```
-/
partial def program : P Program := do
  let mut ds : List Decl := []
  while (← peek) != .eof do
    ds := ds ++ [← declaration]
  return ds

/-- Lex and parse a Core C++ program. -/
def parse (input : String) : Except String Program := do
  let toks ← lex input
  let (p, _) ← program.run { toks }
  return p

end CoreCpp
