import CoreCpp.Bare.Syntax

/-!
# Pretty-printer for Bare Core C++ (`B`)

Prints a `CoreCpp.Bare.Program` as concrete syntax accepted by both
`grammar/bare-core-cpp.ebnf` and `g++ -std=c++17`, ignoring all labels `ι`.

Precedence levels:
1: `cond` (`?:`)
2: `or` (`||`)
3: `and` (`&&`)
4: `eq`, `ne`
5: `lt`, `le`, `gt`, `ge`
6: `add`, `sub`
7: `mul`, `div`, `mod`
8: `unop`, `deref`, `newObj`, `newArr`
9: `field`, `methodCall`, `index`
10: `intLit`, `boolLit`, `nullptr`, `var`, `this`, `call`
-/

namespace CoreCpp.Bare.Pretty

open CoreCpp.Bare

def indent (n : Nat) : String :=
  String.ofList (List.replicate (2 * n) ' ')

def printUnOp : UnOp → String
  | .not => "!"
  | .neg => "-"

def printBinOp : BinOp → String
  | .add => "+"
  | .sub => "-"
  | .mul => "*"
  | .div => "/"
  | .mod => "%"
  | .eq  => "=="
  | .ne  => "!="
  | .lt  => "<"
  | .le  => "<="
  | .gt  => ">"
  | .ge  => ">="

def binOpPrec : BinOp → Nat
  | .eq | .ne => 4
  | .lt | .le | .gt | .ge => 5
  | .add | .sub => 6
  | .mul | .div | .mod => 7

def printMethodName : MethodName → String
  | .ident s => s
  | .op op   => s!"operator{printBinOp op}"
  | .index   => "operator[]"

mutual

/-- Print a `Bare.Ty`. Inserts a space after `<` when the first template
argument starts with `::` to avoid `<:` digraph ambiguity. -/
def printTy : Ty → String
  | .int => "int"
  | .bool => "bool"
  | .void => "void"
  | .tparam name => name
  | .nullT => "nullptr_t"
  | .ptr t => s!"{printTy t}*"
  | .cls qn [] => qn.toString
  | .cls qn ts =>
    let argsStr := ", ".intercalate (printTyList ts)
    let lead := if argsStr.startsWith ":" then " " else ""
    s!"{qn.toString}<{lead}{argsStr}>"

def printTyList : List Ty → List String
  | [] => []
  | t :: ts => printTy t :: printTyList ts

end

def printClassKey (c : ClassKey) : String :=
  printTy c.toTy

def printParamTy (u : ParamTy) : String :=
  if u.byRef then s!"{printTy u.ty}&" else printTy u.ty

def printParam (p : Param) : String :=
  s!"{printParamTy p.pty} {p.name}"

def printParams (ps : List Param) : String :=
  s!"({", ".intercalate (ps.map printParam)})"

def exprPrec : Expr → Nat
  | .cond .. => 1
  | .or .. => 2
  | .and .. => 3
  | .binop op .. => binOpPrec op
  | .unop .. | .deref .. | .newObj .. | .newArr .. => 8
  | .field .. | .methodCall .. | .index .. => 9
  | .intLit _ | .boolLit _ | .nullptr | .var _ | .this | .call .. => 10

def wrapIf (cond : Bool) (s : String) : String :=
  if cond then s!"({s})" else s

mutual

/-- Print `e`, parenthesizing whenever its precedence is below `minPrec`. -/
def printExpr (minPrec : Nat) (e : Expr) : String :=
  let p := exprPrec e
  let body := match e with
    | .intLit z => Nat.repr z
    | .boolLit true => "true"
    | .boolLit false => "false"
    | .nullptr => "nullptr"
    | .var x => x
    | .this => "this"
    | .unop .not sub => s!"!{printExpr 8 sub}"
    | .unop .neg sub =>
      match sub with
      | .unop .neg _ => s!"-({printExpr 0 sub})"
      | _ => s!"-{printExpr 8 sub}"
    | .deref sub => s!"*{printExpr 8 sub}"
    | .binop op l r _ =>
      let bp := binOpPrec op
      s!"{printExpr bp l} {printBinOp op} {printExpr (bp + 1) r}"
    | .and l r => s!"{printExpr 3 l} && {printExpr 4 r}"
    | .or l r => s!"{printExpr 2 l} || {printExpr 3 r}"
    | .cond c t el _ =>
      s!"{printExpr 2 c} ? {printExpr 0 t} : {printExpr 1 el}"
    | .call f es _ =>
      s!"{f}({", ".intercalate (printExprList es)})"
    | .methodCall recv m es _ =>
      s!"{printExpr 9 recv}.{m}({", ".intercalate (printExprList es)})"
    | .field recv g =>
      s!"{printExpr 9 recv}.{g}"
    | .index recv i _ =>
      s!"{printExpr 9 recv}[{printExpr 0 i}]"
    | .newObj ty es _ =>
      s!"new {printTy ty}({", ".intercalate (printExprList es)})"
    | .newArr ty sz _ =>
      s!"new {printTy ty}[{printExpr 0 sz}]()"
  wrapIf (p < minPrec) body

def printExprList : List Expr → List String
  | [] => []
  | e :: es => printExpr 0 e :: printExprList es

end

mutual

def printBlock (lvl : Nat) (cs : List Cmd) : String :=
  if cs.isEmpty then "{ }"
  else
    let inner := "\n".intercalate (printCmdList (lvl + 1) cs)
    s!"\{\n{inner}\n{indent lvl}}"

def printCmd (lvl : Nat) : Cmd → String
  | .block cs => s!"{indent lvl}{printBlock lvl cs}"
  | .ite c t e =>
    s!"{indent lvl}if ({printExpr 0 c}) {printBlock lvl t} else {printBlock lvl e}"
  | .while c body =>
    s!"{indent lvl}while ({printExpr 0 c}) {printBlock lvl body}"
  | .retVoid => s!"{indent lvl}return;"
  | .ret e => s!"{indent lvl}return {printExpr 0 e};"
  | .decl ty x e => s!"{indent lvl}{printTy ty} {x} = {printExpr 0 e};"
  | .declRef ty x e => s!"{indent lvl}{printTy ty}& {x} = {printExpr 0 e};"
  | .declAuto x e => s!"{indent lvl}auto {x} = {printExpr 0 e};"
  | .assign l r =>
    -- LHS printed at min precedence 2 so `(c ? a : b) = r` stays parenthesized.
    s!"{indent lvl}{printExpr 2 l} = {printExpr 0 r};"
  | .exprStmt e => s!"{indent lvl}{printExpr 0 e};"
  | .delete e _ => s!"{indent lvl}delete {printExpr 0 e};"
  | .deleteArr e => s!"{indent lvl}delete[] {printExpr 0 e};"

def printCmdList (lvl : Nat) : List Cmd → List String
  | [] => []
  | c :: cs => printCmd lvl c :: printCmdList lvl cs

end

def memberVis : Member → Vis
  | .field v .. | .method v .. | .ctor v .. | .dtor v .. => v

def printMember (lvl : Nat) : Member → String
  | .field _ ty name => s!"{indent lvl}{printTy ty} {name};"
  | .method _ isV ret name params isO body =>
    let vStr := if isV then "virtual " else ""
    let oStr := if isO then " override" else ""
    s!"{indent lvl}{vStr}{printParamTy ret} {printMethodName name}{printParams params}{oStr} {printBlock lvl body}"
  | .ctor _ name params body =>
    s!"{indent lvl}{name}{printParams params} {printBlock lvl body}"
  | .dtor _ isV name body =>
    let vStr := if isV then "virtual " else ""
    s!"{indent lvl}{vStr}~{name}() {printBlock lvl body}"

def printMembers (lvl : Nat) (ms : List Member) : String :=
  if ms.isEmpty then "{ };"
  else
    let rec go (curVis : Vis) : List Member → List String
      | [] => []
      | m :: rest =>
        let v := memberVis m
        let hdr :=
          if v == curVis then []
          else [s!"{indent lvl}{if v == .pub then "public:" else "private:"}"]
        hdr ++ [printMember (lvl + 1) m] ++ go v rest
    let lines := go .priv ms
    s!"\{\n{"\n".intercalate lines}\n{indent lvl}};"

def printBase (base : Option ClassKey) : String :=
  match base with
  | none => ""
  | some b => s!" : public {printClassKey b}"

mutual

def printDecl (lvl : Nat) : Decl → String
  | .ns name ds =>
    if ds.isEmpty then s!"{indent lvl}namespace {name} \{ }"
    else
      let inner := "\n".intercalate (printDeclList (lvl + 1) ds)
      s!"{indent lvl}namespace {name} \{\n{inner}\n{indent lvl}}"
  | .clsFwd name => s!"{indent lvl}class {name};"
  | .clsDef name base ms =>
    s!"{indent lvl}class {name}{printBase base} {printMembers lvl ms}"
  | .tmplDef tparams name base ms =>
    let tps := ", ".intercalate (tparams.map fun t => s!"typename {t}")
    s!"{indent lvl}template <{tps}> class {name}{printBase base} {printMembers lvl ms}"
  | .fnDecl ret name params =>
    s!"{indent lvl}{printTy ret} {name}{printParams params};"
  | .fnDef ret name params body =>
    s!"{indent lvl}{printTy ret} {name}{printParams params} {printBlock lvl body}"

def printDeclList (lvl : Nat) : List Decl → List String
  | [] => []
  | d :: ds => printDecl lvl d :: printDeclList lvl ds

end

/-- Print a `Bare.Program` to concrete syntax. -/
def print (p : Program) : String :=
  "\n".intercalate (printDeclList 0 p)

end CoreCpp.Bare.Pretty
