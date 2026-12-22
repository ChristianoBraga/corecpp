import CoreCpp.Bare.SourceFmt

/-!
# Board-style natural semantics derivation renderer and ANSI styling engine

Provides a shared, ANSI-aware layout engine for rendering textbook/blackboard
natural semantics derivations for both:
* Static semantics (`CoreCpp.Bare.StaticTrace`)
* Dynamic semantics (`CoreCpp.Bare.Trace`)

Key design invariants:
* Visual widths are tracked purely on unstyled text (`StyledLine.visWidth`),
  guaranteeing `stripAnsi (render { opts with color := true }) == render { opts with color := false }`.
* Conclusions and premises are mutually centered over tight horizontal inference
  bars (`─`) with right-aligned rule names (`(Rule)`).
* Wide subtrees are factored greedily (widest non-leaf child first) so small
  subderivations stay inline, and factored blocks `𝒟₁, 𝒟₂, ...` are numbered in
  top-down preorder reading order starting from the root derivation.
* Legends adapt responsively to `maxWidth` (two-column when both columns fit,
  cleanly stacked when wide).
-/

namespace CoreCpp.Bare.DerivRender

open CoreCpp.Bare.SourceFmt

/-- Rendering options shared by static/dynamic tracers and the CLI. -/
structure RenderOpts where
  maxWidth : Nat := 100
  color    : Bool := false
  deriving Repr, BEq, Inhabited

/-! ## ANSI-safe styled spans -/

inductive SpanKind where
  | plain
  | bar
  | rule
  | ruleErr
  | turnstile
  | arrow
  | env
  | store
  | subject
  | result
  | valCat
  | err
  | derivRef (rawId : Nat) (slotWidth : Nat)
  | derivLabel
  | header
  | dim
  | keyword
  | tyName
  | literal
  deriving Repr, BEq, Inhabited

structure Span where
  kind : SpanKind
  text : String
  deriving Repr, BEq, Inhabited

def Span.plain (s : String) : Span := ⟨.plain, s⟩
def Span.bar (s : String) : Span := ⟨.bar, s⟩
def Span.rule (s : String) : Span := ⟨.rule, s⟩
def Span.ruleErr (s : String) : Span := ⟨.ruleErr, s⟩
def Span.turnstile (s : String) : Span := ⟨.turnstile, s⟩
def Span.arrow (s : String) : Span := ⟨.arrow, s⟩
def Span.env (s : String) : Span := ⟨.env, s⟩
def Span.store (s : String) : Span := ⟨.store, s⟩
def Span.subject (s : String) : Span := ⟨.subject, s⟩
def Span.result (s : String) : Span := ⟨.result, s⟩
def Span.valCat (s : String) : Span := ⟨.valCat, s⟩
def Span.err (s : String) : Span := ⟨.err, s⟩
def Span.derivLabel (s : String) : Span := ⟨.derivLabel, s⟩
def Span.header (s : String) : Span := ⟨.header, s⟩
def Span.dim (s : String) : Span := ⟨.dim, s⟩

def Span.visWidth (sp : Span) : Nat :=
  match sp.kind with
  | .derivRef _ slotW => slotW
  | _ => sp.text.length

/-- Tasteful 16-color ANSI codes readable on both dark and light terminals. -/
def ansiCode? : SpanKind → Option String
  | .plain        => none
  | .bar          => some "2"      -- dim horizontal rule
  | .rule         => some "36"     -- cyan rule name
  | .ruleErr      => some "1;31"   -- bold red failing rule name
  | .turnstile    => some "2"      -- dim ⊢
  | .arrow        => some "36"     -- cyan ⇒ / ⊣ / :
  | .env          => some "34"     -- blue Γᵢ / ρᵢ
  | .store        => some "35"     -- magenta σⱼ
  | .subject      => none          -- crisp default foreground for C++ syntax
  | .result       => some "32"     -- green values / types / outcomes
  | .valCat       => some "2"      -- dim lv / pr
  | .err          => some "1;31"   -- bold red errors & ✗
  | .derivRef ..  => some "1;33"   -- bold yellow 𝒟ₖ
  | .derivLabel   => some "1;33"   -- bold yellow 𝒟ₖ
  | .header       => some "1"      -- bold section title
  | .dim          => some "2"      -- dim metadata
  | .keyword      => some "1;34"   -- bold blue C++ keywords (Bare printer)
  | .tyName       => some "36"     -- cyan types (Bare printer)
  | .literal      => some "32"     -- green literals (Bare printer)

def wrapAnsi (code? : Option String) (text : String) (color : Bool) : String :=
  if !color || text.isEmpty then text
  else match code? with
    | none => text
    | some c => s!"\x1b[{c}m{text}\x1b[0m"

/-- Strip all ANSI SGR escape sequences (`\x1b[...m`) from a string. -/
def stripAnsi (s : String) : String :=
  String.ofList (go s.toList false)
where
  go : List Char → Bool → List Char
    | [], _ => []
    | '\x1b' :: '[' :: rest, false => go rest true
    | c :: rest, true => if c == 'm' then go rest false else go rest true
    | c :: rest, false => c :: go rest false

/-! ## Styled lines with exact visual widths -/

abbrev StyledLine := List Span

def StyledLine.visWidth (line : StyledLine) : Nat :=
  line.foldl (fun acc sp => acc + sp.visWidth) 0

def StyledLine.ofPlain (s : String) : StyledLine :=
  if s.isEmpty then [] else [Span.plain s]

def StyledLine.spaces (n : Nat) : StyledLine :=
  if n == 0 then [] else [Span.plain ("".pushn ' ' n)]

def StyledLine.shiftRight (n : Nat) (line : StyledLine) : StyledLine :=
  if n == 0 then line else Span.plain ("".pushn ' ' n) :: line

def StyledLine.padRight (n : Nat) (line : StyledLine) : StyledLine :=
  let w := line.visWidth
  if n ≤ w then line else line ++ [Span.plain ("".pushn ' ' (n - w))]

def StyledLine.centerIn (n : Nat) (line : StyledLine) : StyledLine :=
  let w := line.visWidth
  if n ≤ w then line else line.shiftRight ((n - w) / 2)

private def trimTrailingPlain : List Span → List Span
  | [] => []
  | sp :: rest =>
    let rest' := trimTrailingPlain rest
    if rest'.isEmpty && sp.kind == .plain then
      let t := sp.text.trimAsciiEnd.toString
      if t.isEmpty then [] else [⟨.plain, t⟩]
    else
      sp :: rest'

def StyledLine.render (color : Bool) (line : StyledLine) : String :=
  let trimmed := trimTrailingPlain line
  String.join (trimmed.map fun sp => wrapAnsi (ansiCode? sp.kind) sp.text color)

/-! ## Proof tree blocks -/

/-- A rendered derivation block whose `barWidth` tracks the right edge of its
conclusions and inference bars (excluding any trailing ` (Rule)` label) while
`totalWidth` tracks the full horizontal extent including all rule labels. -/
structure Block where
  lines      : Array StyledLine
  barWidth   : Nat
  totalWidth : Nat
  deriving Inhabited

def Block.shiftRight (n : Nat) (b : Block) : Block :=
  if n == 0 then b
  else
    { lines := b.lines.map (StyledLine.shiftRight n)
      barWidth := b.barWidth + n
      totalWidth := b.totalWidth + n }

/-- Horizontally concatenate premise blocks bottom-aligned with `gap` spaces
between each adjacent pair. -/
def Block.hcat (gap : Nat) (bs : List Block) : Block :=
  match bs with
  | [] => ⟨#[], 0, 0⟩
  | [b] => b
  | _ =>
    let h := bs.foldl (fun acc b => max acc b.lines.size) 0
    let padded : List (Array StyledLine × Nat × Nat) := bs.map fun b =>
      let topPad := Array.replicate (h - b.lines.size) ([] : StyledLine)
      (topPad ++ b.lines, b.barWidth, b.totalWidth)
    let rec combine : List (Array StyledLine × Nat × Nat) → Array StyledLine × Nat × Nat
      | [] => (#[], 0, 0)
      | [(ls, bw, tw)] => (ls, bw, tw)
      | (ls, _, tw) :: rest =>
        let (rls, rbw, rtw) := combine rest
        let merged := (List.range h).toArray.map fun i =>
          (ls[i]!.padRight tw) ++ StyledLine.spaces gap ++ rls[i]!
        (merged, tw + gap + rbw, tw + gap + rtw)
    let (lines, bw, tw) := combine padded
    let maxRowW := lines.foldl (fun acc l => max acc l.visWidth) tw
    ⟨lines, bw, maxRowW⟩

/-- Vertically stack multiple premise rows, centering each row over the maximum
bar width with one blank separator line between rows. -/
def Block.vstack (rows : List Block) : Block :=
  match rows with
  | [] => ⟨#[], 0, 0⟩
  | [r] => r
  | _ =>
    let maxBarW := rows.foldl (fun acc r => max acc r.barWidth) 0
    let centered := rows.map fun r =>
      let shift := if r.barWidth < maxBarW then (maxBarW - r.barWidth) / 2 else 0
      r.shiftRight shift
    let lines := centered.zipIdx.foldl (init := (#[] : Array StyledLine)) fun acc (r, idx) =>
      let acc' := if idx == 0 then acc else acc.push []
      acc' ++ r.lines
    let maxTotW := centered.foldl (fun acc r => max acc r.totalWidth) maxBarW
    ⟨lines, maxBarW, maxTotW⟩

/-- Pack premise blocks left-to-right into horizontal rows of width at most
`maxWidth`, returning a single horizontally joined block when all fit on one
row or centered stacked rows otherwise. -/
def Block.wrapPremises (gap maxWidth : Nat) (bs : List Block) : Block :=
  let rec pack (cur : List Block) (curW : Nat) (rows : List (List Block)) :
      List Block → List (List Block)
    | [] => if cur.isEmpty then rows else rows ++ [cur]
    | b :: rest =>
      if cur.isEmpty then
        pack [b] b.totalWidth rows rest
      else if curW + gap + b.totalWidth ≤ maxWidth then
        pack (cur ++ [b]) (curW + gap + b.totalWidth) rows rest
      else
        pack [b] b.totalWidth (rows ++ [cur]) rest
  let packed := pack [] 0 [] bs
  Block.vstack (packed.map (Block.hcat gap))

/-- Close a derivation step with a horizontal inference bar (`─`) and
right-aligned rule name, mutually centering premises and conclusion over the
bar. -/
def closeRule (rule : String) (isErr : Bool) (concl : StyledLine)
    (above? : Option Block) : Block :=
  let ruleSpan :=
    if isErr then Span.ruleErr s!" ({rule})"
    else Span.rule s!" ({rule})"
  let conclW := concl.visWidth
  match above? with
  | none =>
    let w := max conclW 1
    let barLine : StyledLine := [Span.bar ("".pushn '─' w), ruleSpan]
    let cLine := concl.centerIn w
    let tw := max barLine.visWidth cLine.visWidth
    ⟨#[barLine, cLine], w, tw⟩
  | some ab =>
    let w := max ab.barWidth conclW
    let abShift := if ab.barWidth < w then (w - ab.barWidth) / 2 else 0
    let ab' := ab.shiftRight abShift
    let barLine : StyledLine := [Span.bar ("".pushn '─' w), ruleSpan]
    let cLine := concl.centerIn w
    let tw := max ab'.totalWidth (max barLine.visWidth cLine.visWidth)
    ⟨(ab'.lines.push barLine).push cLine, w, tw⟩

/-! ## Generic layout tree with greedy factoring & top-down `𝒟ₖ` numbering -/

/-- A language-independent derivation tree node ready for board-style layout. -/
structure LayoutNode where
  rule  : String
  isErr : Bool := false
  concl : StyledLine
  kids  : List LayoutNode := []
  deriving Inhabited

private def mkDerivStub (rawId : Nat) (concl : StyledLine) : Block :=
  let slotW := max concl.visWidth 4
  let topLine : StyledLine := [⟨.derivRef rawId slotW, "𝒟₀"⟩]
  let botLine := concl.centerIn slotW
  ⟨#[topLine, botLine], slotW, slotW⟩

private def premiseGap : Nat := 3

private partial def layoutNode (maxWidth : Nat) (n : LayoutNode) :
    StateM (Array Block) Block := do
  if n.kids.isEmpty then
    return closeRule n.rule n.isErr n.concl none
  let childBlocks ← n.kids.mapM (layoutNode maxWidth)
  let joined := Block.hcat premiseGap childBlocks
  let cand := closeRule n.rule n.isErr n.concl (some joined)
  if cand.totalWidth ≤ maxWidth then
    return cand
  -- Greedily factor the widest unfactored non-leaf child until within maxWidth
  let kidsArr := n.kids.toArray
  let mut curBlocks := childBlocks.toArray
  let mut factored := Array.replicate kidsArr.size false
  let mut best := cand
  for _ in List.range kidsArr.size do
    if best.totalWidth ≤ maxWidth then
      break
    let mut pick? : Option (Nat × Nat) := none
    for i in List.range kidsArr.size do
      if !factored[i]! && !kidsArr[i]!.kids.isEmpty then
        let w := curBlocks[i]!.totalWidth
        match pick? with
        | none => pick? := some (i, w)
        | some (_, bestW) => if w > bestW then pick? := some (i, w)
    match pick? with
    | none => break
    | some (idx, _) =>
      let rawId := (← get).size
      modify (·.push curBlocks[idx]!)
      curBlocks := curBlocks.set! idx (mkDerivStub rawId kidsArr[idx]!.concl)
      factored := factored.set! idx true
      let j := Block.hcat premiseGap curBlocks.toList
      best := closeRule n.rule n.isErr n.concl (some j)
  if best.totalWidth > maxWidth && curBlocks.size ≥ 2 then
    let rowBudget := if maxWidth > n.rule.length + 6 then maxWidth - n.rule.length - 4 else maxWidth
    let wrapped := Block.wrapPremises premiseGap rowBudget curBlocks.toList
    return closeRule n.rule n.isErr n.concl (some wrapped)
  return best

/-- Collect all `derivRef` raw IDs referenced in a block in top-to-bottom,
left-to-right order. -/
private def blockRefs (b : Block) : List Nat :=
  b.lines.foldl (init := []) fun acc line =>
    line.foldl (init := acc) fun acc' sp =>
      match sp.kind with
      | .derivRef rawId _ => if acc'.contains rawId then acc' else acc' ++ [rawId]
      | _ => acc'

/-- Compute top-down preorder display order of factored subtrees starting from
the root block, so `𝒟₁` appears first in the root and expands immediately
below it. -/
private partial def preorderIds (rawSubs : Array Block) (startRefs : List Nat) : Array Nat :=
  let rec visit (seen : Array Nat) : List Nat → Array Nat
    | [] => seen
    | id :: rest =>
      if seen.contains id then
        visit seen rest
      else
        let seen' := seen.push id
        let childRefs := match rawSubs[id]? with
          | some b => blockRefs b
          | none => []
        let seen'' := visit seen' childRefs
        visit seen'' rest
  visit #[] startRefs

/-- Resolve every `derivRef` placeholder span into a centered `𝒟ₖ` label
preserving exact slot width. -/
private def resolveDerivRefs (numOf : Nat → Nat) (b : Block) : Block :=
  let mapSpan (sp : Span) : List Span :=
    match sp.kind with
    | .derivRef rawId slotW =>
      let lbl := s!"𝒟{sub (numOf rawId)}"
      let leftPad := (slotW - lbl.length) / 2
      let rightPad := slotW - lbl.length - leftPad
      (if leftPad == 0 then [] else [Span.plain ("".pushn ' ' leftPad)]) ++
      [Span.derivLabel lbl] ++
      (if rightPad == 0 then [] else [Span.plain ("".pushn ' ' rightPad)])
    | _ => [sp]
  { b with lines := b.lines.map fun line => line.flatMap mapSpan }

/-! ## Legend, header, and document rendering -/

/-- A single labeled legend entry (`label = value`, or a free-form line when
`value` is empty). -/
structure LegendEntry where
  label : StyledLine
  sep   : String := " = "
  value : StyledLine
  deriving Inhabited

/-- A named section in the derivation legend. -/
structure LegendSection where
  title   : String
  entries : List LegendEntry
  deriving Inhabited

def renderSectionHeader (title : String) (maxWidth : Nat) (color : Bool) : String :=
  let lead := s!"── {title} "
  let rem := if maxWidth > lead.length + 2 then min (maxWidth - lead.length) 60 else 2
  let line : StyledLine :=
    [Span.bar "── ", Span.header title, Span.bar (" " ++ "".pushn '─' rem)]
  StyledLine.render color line

def renderLegendEntries (entries : List LegendEntry) : Array StyledLine :=
  let maxLbl := entries.foldl (fun acc e => max acc (StyledLine.visWidth e.label)) 0
  entries.toArray.map fun e =>
    if e.value.isEmpty then
      StyledLine.spaces 2 ++ e.label
    else
      StyledLine.spaces 2 ++ StyledLine.padRight maxLbl e.label ++ [Span.dim e.sep] ++ e.value

/-- Render two legend sections side-by-side when they fit within `maxWidth`,
or stacked cleanly otherwise. -/
def renderPairedSections (left right : LegendSection) (opts : RenderOpts) : List String :=
  let lLines := renderLegendEntries left.entries
  let rLines := renderLegendEntries right.entries
  if lLines.isEmpty && rLines.isEmpty then []
  else if lLines.isEmpty then
    [StyledLine.render opts.color [Span.header right.title]] ++
      (rLines.toList.map (StyledLine.render opts.color))
  else if rLines.isEmpty then
    [StyledLine.render opts.color [Span.header left.title]] ++
      (lLines.toList.map (StyledLine.render opts.color))
  else
    let lw := max (left.title.length + 2) (lLines.foldl (fun w l => max w (StyledLine.visWidth l)) 0)
    let rw := max (right.title.length + 2) (rLines.foldl (fun w l => max w (StyledLine.visWidth l)) 0)
    let gap := 4
    if lw + gap + rw ≤ opts.maxWidth then
      let hdr : StyledLine :=
        StyledLine.padRight lw [Span.header left.title] ++
        StyledLine.spaces gap ++ [Span.header right.title]
      let h := max lLines.size rLines.size
      let rows := (List.range h).map fun i =>
        let l := lLines.getD i []
        let r := rLines.getD i []
        let row := if r.isEmpty then l else StyledLine.padRight lw l ++ StyledLine.spaces gap ++ r
        StyledLine.render opts.color row
      StyledLine.render opts.color hdr :: rows
    else
      [StyledLine.render opts.color [Span.header left.title]] ++
      (lLines.toList.map (StyledLine.render opts.color)) ++
      [""] ++
      [StyledLine.render opts.color [Span.header right.title]] ++
      (rLines.toList.map (StyledLine.render opts.color))

def renderSingleSection (sec : LegendSection) (opts : RenderOpts) : List String :=
  if sec.entries.isEmpty then []
  else
    [StyledLine.render opts.color [Span.header sec.title]] ++
    ((renderLegendEntries sec.entries).toList.map (StyledLine.render opts.color))

/-- Render a complete derivation document: title banner, legend sections, root
derivation(s), and top-down numbered factored subderivations `𝒟₁, 𝒟₂, ...`. -/
def renderDocument (title : String) (legendBlocks : List (List String))
    (roots : List LayoutNode) (opts : RenderOpts) : String :=
  let (mainBlocks, rawSubs) := (roots.mapM (layoutNode opts.maxWidth)).run #[]
  let rootRefs := mainBlocks.foldl (fun acc b =>
    (blockRefs b).foldl (fun a id => if a.contains id then a else a ++ [id]) acc) []
  let ordered := preorderIds rawSubs rootRefs
  let numOf (rawId : Nat) : Nat :=
    ((ordered.findIdx? (· == rawId)).getD 0) + 1
  let resolvedMains := mainBlocks.map (resolveDerivRefs numOf)
  let resolvedSubs := ordered.toList.zipIdx.map fun (rawId, idx) =>
    let b := resolveDerivRefs numOf (rawSubs.getD rawId ⟨#[], 0, 0⟩)
    (idx + 1, b)
  let fmtBlock (indent : Nat) (b : Block) : String :=
    let pref := StyledLine.spaces indent
    "\n".intercalate (b.lines.toList.map fun l => StyledLine.render opts.color (pref ++ l))
  let banner := renderSectionHeader title opts.maxWidth opts.color
  let legendStrs := legendBlocks.filter (!·.isEmpty) |>.map ("\n".intercalate ·)
  let derivHdr := StyledLine.render opts.color [Span.header "Derivation"]
  let mainStr := "\n\n".intercalate (resolvedMains.map (fmtBlock 2))
  let derivSection := s!"{derivHdr}\n{mainStr}"
  let subStrs := resolvedSubs.map fun (k, b) =>
    let hdr := StyledLine.render opts.color [Span.derivLabel s!"𝒟{sub k}"]
    s!"{hdr}\n{fmtBlock 2 b}"
  let sections := [banner] ++ legendStrs ++ [derivSection] ++ subStrs
  "\n\n".intercalate sections

/-! ## Structured diagnostic panels -/

/-- Word-wrap a paragraph of text to at most `avail` columns per line. -/
private def wrapWords (avail : Nat) (s : String) : List String :=
  let width := max avail 24
  let words := (s.splitOn " ").filter (!·.isEmpty)
  let rec go (cur : String) (acc : List String) : List String → List String
    | [] => if cur.isEmpty then acc else acc ++ [cur]
    | w :: ws =>
      if cur.isEmpty then
        go w acc ws
      else if cur.length + 1 + w.length ≤ width then
        go (cur ++ " " ++ w) acc ws
      else
        go w (acc ++ [cur]) ws
  let lines := go "" [] words
  if lines.isEmpty then [s] else lines

/-- Render a clean, structured error diagnostic panel (for static or runtime
errors) with consistent indentation, clean word-wrapping, and optional ANSI
styling. -/
def renderDiagnosticPanel (heading : String) (fields : List (String × String))
    (opts : RenderOpts) : String :=
  let hdr := StyledLine.render opts.color [Span.err s!"✗ {heading}"]
  let maxKey := fields.foldl (fun acc (k, _) => max acc k.length) 0
  let prefixW := 2 + maxKey + 2
  let avail := if opts.maxWidth > prefixW + 16 then opts.maxWidth - prefixW else 56
  let body := fields.flatMap fun (k, v) =>
    let wrapped := wrapWords avail v
    wrapped.zipIdx.map fun (lineTxt, idx) =>
      let kSpan :=
        if idx == 0 then StyledLine.padRight (maxKey + 2) [Span.dim (k ++ ":")]
        else StyledLine.spaces (maxKey + 2)
      let vSpan := if k == "judgment" || k == "trap" then [Span.err lineTxt] else [Span.plain lineTxt]
      StyledLine.render opts.color (StyledLine.spaces 2 ++ kSpan ++ vSpan)
  "\n".intercalate (hdr :: body)

/-! ## Character-preserving syntax highlighter for Bare Core C++ (`B`) -/

private def bareKeywords : List String :=
  [ "namespace", "class", "template", "typename", "public", "private"
  , "virtual", "override", "if", "else", "while", "for", "return"
  , "new", "delete", "auto", "this" ]

private def barePrimTypes : List String :=
  [ "int", "bool", "void" ]

private def bareLiterals : List String :=
  [ "true", "false", "nullptr" ]

private def isIdentStart (c : Char) : Bool :=
  c.isAlpha || c == '_'

private def isIdentCont (c : Char) : Bool :=
  c.isAlphanum || c == '_'

private partial def highlightBareGo : List Char → List String
  | [] => []
  | c :: cs =>
    if isIdentStart c then
      let (rest, tail) := takeWhile isIdentCont cs
      let word := String.ofList (c :: rest)
      let styled :=
        if bareKeywords.contains word then wrapAnsi (ansiCode? .keyword) word true
        else if barePrimTypes.contains word then wrapAnsi (ansiCode? .tyName) word true
        else if bareLiterals.contains word then wrapAnsi (ansiCode? .literal) word true
        else if c.isUpper then wrapAnsi (ansiCode? .tyName) word true
        else word
      styled :: highlightBareGo tail
    else if c.isDigit then
      let (rest, tail) := takeWhile Char.isDigit cs
      let num := String.ofList (c :: rest)
      wrapAnsi (ansiCode? .literal) num true :: highlightBareGo tail
    else if c == ':' then
      match cs with
      | ':' :: tail => wrapAnsi (ansiCode? .dim) "::" true :: highlightBareGo tail
      | _ => ":" :: highlightBareGo cs
    else
      String.singleton c :: highlightBareGo cs
where
  takeWhile (p : Char → Bool) : List Char → List Char × List Char
    | [] => ([], [])
    | c :: cs =>
      if p c then
        let (a, b) := takeWhile p cs
        (c :: a, b)
      else ([], c :: cs)

/-- Highlight Bare Core C++ concrete syntax with ANSI codes when `color = true`.
Preserves every non-ANSI character verbatim (`stripAnsi (highlightBare s true) == s`). -/
def highlightBare (src : String) (color : Bool) : String :=
  if !color then src
  else String.join (highlightBareGo src.toList)

end CoreCpp.Bare.DerivRender
