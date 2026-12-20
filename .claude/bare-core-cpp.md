# Bare Core C++

Design note, 2026-12-20, branch `prepared-semantics`. This note defines Bare
Core C++, written S below, the language on which the static semantics is
stated. Its Lean namespace is `CoreCpp.Bare`. The language supersedes
`prepare` and `Typing.annotate` as the interface between the two semantics.
The dynamic language D is designed afterwards.

## Pipeline

1. The parser builds the abstract syntax tree of Core C++. It already
   flattens namespaces into qualified names, `Geometry::Shape`.
2. Desugaring maps the tree to S. It is a total function. It needs no typing
   context.
3. The static semantics checks the program in S. Its rules also resolve every
   name of a function, method, operator or destructor and replace it by the
   signature of the function that the name denotes.
4. Evaluation runs only on the program with every name resolved. The program
   has that form only after the static semantics accepts it, so execution
   follows the check by construction.

Every program of S is a Core C++ program. Desugaring of a program of S gives
the same program. S is the bare language of Core C++, in the sense of the
treatment of derived forms in *The Definition of Standard ML (Revised)*,
Milner, Tofte, Harper and MacQueen, MIT Press, 1997, Appendix A.

## Desugaring

Desugaring removes the derived forms. Each row needs no type.

| Core C++ | S | Condition |
|---|---|---|
| `for (c₀; e; cₛ) { b }` | `{ c₀; while (e) { b; cₛ } }` | Core C++ has no `break` and no `continue` |
| `e->f` | `(*e).f` | none |
| `e->m(ē)` | `(*e).m(ē)` | none |
| `if (e) { c̄ }` | `if (e) { c̄ } else { }` | already done by the parser |
| `template <typename T₁, …, typename Tₙ> class C`, instance `C<τ₁, …, τₙ>` | class named `C<τ₁, …, τₙ>`, the body with τᵢ for `Tᵢ` | the substitution of `Templates.instantiate` |
| `namespace N { … }` | qualified names `N::x` | already done by the parser |

An uninstantiated template is not part of S and is never checked. C++17 also
checks a template only on instantiation, up to the names that do not depend
on the parameter.

## Abstract syntax of S

The metavariable x ranges over variables, f over function names, C over class
names and L over class templates of the library. The metavariable m ranges
over method names, the identifiers and `operator⊕` with ⊕ an arithmetic or
relational operator, and `operator[]`. A bar denotes a finite sequence, so c̄
is c₁ … cₙ and ē is e₁, …, eₙ, with n ≥ 0.

```
τ  ::= β | κ | κ*                  type
β  ::= int | bool | void            basic type
κ  ::= C | L<θ̄>                     class type
θ  ::= τ | τ(τ̄)                     template argument, a type or a function type

e  ::= n | b | nullptr | x | this
     | ⊖ e                          ⊖ ∈ {!, -}
     | e ⊕ e                        ⊕ ∈ {+, -, *, /, %, ==, !=, <, <=, >, >=, &&, ||}
     | e ? e : e
     | f(ē)                         call, also unqualified method call in a member body
     | e.m(ē)                       method call, the receiver is the object e denotes
     | e.f  |  *e  |  e[e]
     | new κ(ē)                     object creation
     | [=](p̄) -> τ { c̄ }            only as argument of new std::function<F>(…)
     | e(ē)                         call of a std::function, e not a name

c  ::= { c̄ } | if (e) { c̄ } else { c̄ } | while (e) { c̄ }
     | return | return e
     | τ x = e | τ& x = e | auto x = e
     | e = e | e; | delete e

p  ::= τ x | τ& x

d  ::= class C [: public C′] { μ̄ }
     | τ f(p̄) { c̄ }                  function
     | template <typename T₁, …, typename Tₙ> class L;
                                     library class template, no body
     | τ f(p̄);                       library function, no body

μ  ::= a τ x;                        field
     | a [virtual] r m(p̄) [override] { c̄ }
                                     method
     | a C(p̄) { c̄ }                  constructor
     | a [virtual] ~C() { c̄ }        destructor

a  ::= public | private              visibility
r  ::= τ | τ&                        result type, by value or by reference
```

Compared with the current `Syntax.lean`, S has no `for`, no `arrow` and no
`tmpl`. The constructors `call`, `methodCall` and `delete` lose
the fields `sig` and `static`, and `methodCall` loses the flag `arrow`.
Visibility, `virtual` and `override` stay, since the static semantics needs
them. In the concrete syntax a member takes its visibility from the section
`public:` or `private:` that contains it. In S every member carries it. A class
has at most one constructor and at most one destructor, a condition of the
static semantics. A method marked `override` is virtual, N4659 §13.3 ¶2. Only
a method returns a reference. A function returns by value. The type
`nullptr_t` of `nullptr` belongs to the static semantics only. No program
writes it.

## Constructions that stay in S

Each of these depends on a type, so desugaring cannot remove it.

| Construction | Dependence on types |
|---|---|
| `e ⊕ e` | a basic operator for `int` and `bool`, a member `operator⊕` for a class operand |
| `e[i]` | indexing of a vector, or a member `operator[]` |
| `f(ē)` | the overload, by the types of ē |
| `f(ē)` in a member body | a method of the chain of bases of the class, or a function |
| `e.m(ē)` | the static type of `e`, the overload, whether `m` is virtual |
| `auto x = e` | the type of `e` |
| `delete e` | the static type of `*e`, for the check of the virtual destructor |

## Resolution and signatures

C++17 identifies a function by its signature. For a function, `[defns.signature]`
defines it as the name, the parameter-type-list and the enclosing namespace.
For a member function, `[defns.signature.member]` adds the class, the
cv-qualifiers and the ref-qualifier. Core C++ has no cv-qualifiers and no
ref-qualifiers. Overload resolution, `[over.match]`, selects one function, and
the call then denotes it. The return type is not part of the signature of a
function that is not a template.

The static semantics fixes each name of the previous table and replaces it by
the signature of the function that overload resolution selects. The standard
encodes no signature as a string. Implementations do, by an encoding of their
ABI called mangling. S only needs the signature itself.

| Construction in S | Resolved name |
|---|---|
| `f(3, p)` | `f(int,Node*)` |
| `e.m(x)`, `m` nonvirtual in the static type `Shape` | `Shape::m(int)` |
| `e.area()`, `area` virtual | `area()` |
| `a + b`, `a` of class type `Vec` | `Vec::operator+(Vec*)` |
| `a + b`, `a : int` | the built-in operator `+`, `[over.built]` |
| `m(x)` in a member body of `C`, `m` a method | `C::m(int)` or `m(int)`, as above, receiver `this` |
| `delete e`, `*e` of static type `Shape` | `Shape::~Shape()` |
| `new Stack<int>(n)` | `Stack<int>::Stack<int>(int)` |

A signature with its class marks static binding to the method of the static
type. A name with its parameter-type-list and without a class marks dynamic
dispatch, the lookup from the dynamic type of the object up the chain of
bases. By `[class.virtual]` ¶2, a member function overrides a virtual one of a
base when it has the same name and parameter-type-list, so the lookup finds
the overrider. The virtual mark needs no field of its own.

After resolution no name is overloaded. The program becomes a table from
signatures to declarations, and the dynamic semantics reads it without
types.

## Open choices

1. An unqualified call `m(ē)` in a member body. Desugaring could rewrite it to
   `(*this).m(ē)` by consulting the table of classes, or it could stay for a
   static rule. The lookup walks the chain of bases, and a method hides a
   function of the same name, N4659 §6.4.1 ¶8 and §6.4.2 ¶3.
2. `this` stays a keyword of S, or it becomes a reserved variable bound in Γ.
3. How the phase shows in the Lean type. Either one inductive type indexed by
   the phase, after Najd and Peyton Jones, "Trees that Grow", *J. UCS* 23(1),
   2017, a reference that still needs checking, or one type with a
   well formedness predicate that requires every name to be resolved.
4. The design of D, the language of the resolved program.
