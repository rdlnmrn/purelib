module

/-
Copyright (c) 2018 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
The layout rules follow the Lean formatter by Leonardo de Moura.
-/

public import Init.Data.Format.Basic
import Purelib.Data.String.Basic
import Purelib.Data.List.Prefix.Take
import Purelib.Tactic.QuotientFreeOmega

/-!
# Finite rendering of format documents

The renderer follows the pure layout rules of the pinned `Std.Format` printer.
It caches each original text fragment and consumes a finite work list. The
bound counts the remaining layout nodes, pending frames and text scalars.
-/

namespace Purelib.Data.Format

open Std (Format)
open Std.Format (FlattenAllowability FlattenBehavior)
open Purelib.Data.String (decodeScalars)

set_option genInjectivity false in
/-- The actual finite scalars of one pending text fragment, with their cached length. -/
private structure Scalars where
  chars : List Char
  count : Nat
  count_eq : chars.length = count

set_option genInjectivity false in
/-- The scalar prefix length and actual remaining list at the first hard line. -/
private inductive Break (sourceCount : Nat) where
  | whole
  | split (before : Nat) (after : Scalars) (count_eq : before + 1 + after.count = sourceCount)

/-- Locate the first LF without constructing a prefix. -/
private def splitFrom (total : Nat) : (items : List Char) → (seen count : Nat) →
    items.length = count → seen + count = total → Break total
  | [], _, _, _, _ => .whole
  | c :: rest, seen, count, count_eq, total_eq =>
    have remaining : rest.length = count - 1 := by
      change rest.length + 1 = count at count_eq
      omega0
    have same : seen + 1 + (count - 1) = total := by
      change rest.length + 1 = count at count_eq
      omega0
    if c = '\n' then
      .split seen ⟨rest, count - 1, remaining⟩ same
    else
      splitFrom total rest (seen + 1) (count - 1) remaining same

/-- Locate the first hard line in the actual cached text. -/
private def split (input : Scalars) : Break input.count :=
  splitFrom input.count input.chars 0 input.count input.count_eq (Nat.zero_add _)

set_option genInjectivity false in
/-- Text and the exact original UTF8 decoding consumed by the renderer. -/
private structure Text where
  original : String
  scalars : Scalars
  decoded : scalars.chars = decodeScalars original

set_option genInjectivity false in
/-- The original layout with the actual decoded text retained at each occurrence. -/
private inductive Layout where
  | nil
  | line
  | align (force : Bool)
  | text (value : Text)
  | nest (indent : Int) (inside : Layout)
  | append (left right : Layout)
  | group (inside : Layout) (behavior : FlattenBehavior)
  | tag (inside : Layout)

/-- Cache each original text fragment while preserving the original layout tree. -/
private def prepare : Format → Layout
  | .nil => .nil
  | .line => .line
  | .align force => .align force
  | .text original =>
    let chars := decodeScalars original
    .text ⟨original, ⟨chars, chars.lengthTR,
      (Purelib.Data.List.Prefix.Take.lengthTR_eq_length chars).symm⟩, rfl⟩
  | .nest indent inside => .nest indent (prepare inside)
  | .append left right => .append (prepare left) (prepare right)
  | .group inside behavior => .group (prepare inside) behavior
  | .tag _ inside => .tag (prepare inside)

set_option genInjectivity false in
/-- Pending original format or continuation of a split text fragment. -/
private inductive Job where
  | layout (format : Layout)
  | suffix (text : Scalars)

set_option genInjectivity false in
/-- Layout task at its retained indentation. -/
private structure Item where
  job : Job
  indent : Int

set_option genInjectivity false in
/-- The original flattening decisions for a pending list. -/
private structure Group where
  flatten : FlattenAllowability
  behavior : FlattenBehavior
  items : List Item

set_option genInjectivity false in
/-- Prefix width and stopping conditions for lookahead. -/
private structure Space where
  foundLine : Bool := false
  hard : Bool := false
  width : Nat := 0

/-- Merge prefixes until a real break or width overflow. -/
private def merge (w : Nat) (left : Space) (right : Nat → Space) : Space :=
  if left.width > w || left.foundLine then left else
    let next := right (w - left.width)
    { next with width := left.width + next.width }

/-- Inspect the first line of a retained text fragment. -/
private def textSpace (source : Scalars) (flat : Bool) : Space :=
  match split source with
  | .whole => { width := source.count }
  | .split before _ _ => { foundLine := true, hard := flat, width := before }

/-- Measure the existing format with the original flattening equations. -/
private def lookLayout : Layout → Bool → Int → Nat → Space
  | .nil, _, _, _ => {}
  | .line, flat, _, _ => if flat then { width := 1 } else { foundLine := true }
  | .align force, flat, margin, w =>
    if flat && !force then {}
    else if (w : Int) < margin then { width := (margin - w).toNat }
    else { foundLine := true }
  | .text s, flat, _, _ => textSpace s.scalars flat
  | .append a b, flat, margin, w => merge w (lookLayout a flat margin w)
      (fun remaining => lookLayout b flat margin remaining)
  | .nest n f, flat, margin, w => lookLayout f flat (margin - n) w
  | .group f _, _, margin, w => lookLayout f true margin w
  | .tag f, flat, margin, w => lookLayout f flat margin w

/-- Inspect retained pending items before asking the remainder for its prefix. -/
private def lookItems (flat : Bool) (column : Nat) (tail : Nat → Space) :
    List Item → Nat → Space
  | [], w => tail w
  | i :: rest, w =>
    let first := match i.job with
      | .layout f => lookLayout f flat ((w : Int) + column - i.indent) w
      | .suffix chars => textSpace chars flat
    merge w first (fun remaining => lookItems flat column tail rest remaining)

/-- Inspect the original pending groups in order. -/
private def lookGroups (column : Nat) : List Group → Nat → Space
  | [], _ => {}
  | group :: rest, w =>
    lookItems group.flatten.shouldFlatten column
      (fun remaining => lookGroups column rest remaining) group.items w

/-- Decide the original group fit against its following pending groups. -/
private def group (behavior : FlattenBehavior) (items : List Item) (rest : List Group)
    (width column : Nat) : Group :=
  let available := width - column
  let first := lookItems (behavior == .allOrNone) column (fun _ => {}) items available
  let complete := merge available first (fun w => lookGroups column rest w)
  ⟨.allow (!first.hard && complete.width <= available), behavior, items⟩

set_option genInjectivity false in
/-- The retained output and Unicode scalar column. -/
private structure Output where
  text : String := ""
  column : Nat := 0

/-- Append one emitted string and advance by its scalar width. -/
private def emit (output : Output) (s : String) (length : Nat) : Output :=
  ⟨output.text ++ s, output.column + length⟩

/-- Emit a hard line at the requested indentation. -/
private def newline (output : Output) (indent : Int) : Output :=
  ⟨output.text ++ String.ofList ('\n' :: List.replicateTR indent.toNat ' '), indent.toNat⟩

/-- The weight of a format occurrence, including room for a new group frame. -/
private def layoutWeight : Layout → Nat
  | .nil | .line | .align _ => 1
  | .text s => 2 + s.scalars.count
  | .append a b => 1 + layoutWeight a + layoutWeight b
  | .nest _ f | .tag f => 1 + layoutWeight f
  | .group f _ => 2 + layoutWeight f

/-- The weight of a pending format or continued text. -/
private def jobWeight : Job → Nat
  | .layout f => layoutWeight f
  | .suffix text => 1 + text.count

/-- Sum the weights of pending items. -/
private def itemsWeight : List Item → Nat
  | [] => 0
  | i :: rest => jobWeight i.job + itemsWeight rest

/-- The remaining fuel demand, including each pending frame. -/
private def pendingWeight : List Group → Nat
  | [] => 0
  | g :: rest => 1 + itemsWeight g.items + pendingWeight rest

/-- Every layout occurrence contributes at least one unit of pending work. -/
private theorem layoutPositive (f : Layout) : 0 < layoutWeight f := by
  cases f <;> (simp only [layoutWeight]; omega0)

/-- Every pending item contributes at least one unit of work. -/
private theorem jobPositive (j : Job) : 0 < jobWeight j := by
  cases j with
  | layout f => exact layoutPositive f
  | suffix text => change 0 < 1 + text.count; omega0

set_option genInjectivity false in
/-- A formatter transition with its strict decrease certificate. -/
private structure Advance (before : List Group) where
  next : List Group
  output : Output
  decreases : pendingWeight next < pendingWeight before

/-- Change the current frame when its pending weight strictly decreases. -/
private def replace (flat : FlattenAllowability) (behavior : FlattenBehavior)
    (i : Item) (is : List Item) (rest : List Group) (frame : Group) (output : Output)
    (less : itemsWeight frame.items < itemsWeight (i :: is)) :
    Advance (⟨flat, behavior, i :: is⟩ :: rest) :=
  ⟨frame :: rest, output, by simp only [pendingWeight]; omega0⟩

/-- Execute the original pending work transition and certify its progress. -/
private def advance (width : Nat) (output : Output) : (work : List Group) → Option (Advance work)
  | [] => none
  | ⟨_, _, []⟩ :: rest =>
    some ⟨rest, output, by simp only [pendingWeight, itemsWeight]; omega0⟩
  | ⟨flat, behavior, i :: is⟩ :: rest =>
    let current (items : List Item) : Group := ⟨flat, behavior, items⟩
    let descend (frame : Group) (output : Output)
        (less : itemsWeight frame.items < itemsWeight (i :: is)) :=
      some (replace flat behavior i is rest frame output less)
    let pop (output : Output) := descend (current is) output (by
      have positive := jobPositive i.job
      change itemsWeight is < jobWeight i.job + itemsWeight is
      omega0)
    let textStep (source : Scalars) (original : Option String)
        (enough : source.count < jobWeight i.job) :=
      match split source with
      | .whole =>
        let outputText := match original with
          | some text => text
          | none => String.ofList source.chars
        pop (emit output outputText source.count)
      | .split before after conserved =>
        let beforeText := String.ofList (Purelib.Data.List.Prefix.Take.takeTR before source.chars)
        let output := newline (emit output beforeText before) i.indent
        let items := ⟨.suffix after, i.indent⟩ :: is
        let frame : Group := match flat with
          | .disallow => current items
          | .allow _ => group behavior items rest width output.column
        have same : frame.items = items := by cases flat <;> rfl
        descend frame output (by
          rewrite [same]
          change 1 + after.count + itemsWeight is < jobWeight i.job + itemsWeight is
          omega0)
    match h : i.job with
    | .suffix text =>
      textStep text none (by simp only [h, jobWeight]; omega0)
    | .layout f =>
      match f with
      | .nil => pop output
      | .text text =>
        textStep text.scalars (some text.original) (by simp only [h, jobWeight, layoutWeight]; omega0)
      | .line =>
        if behavior == .allOrNone then
          pop (if flat.shouldFlatten then emit output " " 1 else newline output i.indent)
        else
          let fit (candidate : Group) (changed : Output) (same : candidate.items = is) :=
            descend candidate changed (by
              rewrite [same]
              simp only [itemsWeight, h, jobWeight, layoutWeight]
              omega0)
          let breakHere (_ : Unit) :=
            let changed := newline output i.indent
            fit (group .fill is rest width changed.column) changed rfl
          if flat.shouldFlatten then
            let candidate := group .fill is rest (width - 1) output.column
            if candidate.flatten.shouldFlatten then fit candidate (emit output " " 1) rfl
            else breakHere ()
          else breakHere ()
      | .align force =>
        if flat.shouldFlatten && !force then pop output
        else if (output.column : Int) < i.indent then
          let length := (i.indent - output.column).toNat
          pop (emit output (String.ofList (List.replicateTR length ' ')) length)
        else pop (newline output i.indent)
      | .tag inner =>
        descend (current (⟨.layout inner, i.indent⟩ :: is)) output (by
          simp only [current, itemsWeight, h, jobWeight, layoutWeight]
          omega0)
      | .nest n inner =>
        descend (current (⟨.layout inner, i.indent + n⟩ :: is)) output (by
          simp only [current, itemsWeight, h, jobWeight, layoutWeight]
          omega0)
      | .append a b =>
        descend (current (⟨.layout a, i.indent⟩ :: ⟨.layout b, i.indent⟩ :: is)) output (by
          simp only [current, itemsWeight, h, jobWeight, layoutWeight]
          omega0)
      | .group f selected =>
        let item := ⟨Job.layout f, i.indent⟩
        if flat.shouldFlatten then
          descend (current (item :: is)) output (by
            simp only [current, item, itemsWeight, h, jobWeight, layoutWeight]
            omega0)
        else
          let frame := group selected [item] (current is :: rest) width output.column
          some ⟨frame :: current is :: rest, output, by
            have same : frame.items = [item] := rfl
            simp only [current, item, pendingWeight, same, itemsWeight, h, jobWeight, layoutWeight]
            omega0⟩

/-- Run the pending work with sufficient structural natural fuel. -/
private def run (width : Nat) :
    (fuel : Nat) → (work : List Group) → Output → pendingWeight work ≤ fuel → Output
  | 0, [], output, _ => output
  | 0, _ :: _, _, enough => False.elim (by simp only [pendingWeight] at enough; omega0)
  | fuel + 1, work, output, enough =>
    match advance width output work with
    | none => output
    | some transition => run width fuel transition.next transition.output
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le transition.decreases enough))

/-- Render a format with the original group fitting, indentation and scalar widths.

The supplied column is the starting position for fitting the first line. Hard
line breaks use the indentation of the selected original layout item. The
budget covers every remaining work frame, layout node and split text fragment. -/
public def pretty (format : Format) (width : Nat := Std.Format.defWidth)
    (indent column : Nat := 0) : String :=
  let work := [Group.mk .disallow .allOrNone [⟨.layout (prepare format), indent⟩]]
  (run width (pendingWeight work) work ⟨"", column⟩ (Nat.le_refl _)).text

end Purelib.Data.Format
