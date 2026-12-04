module

-- Printing clients retain this original JSON value owner and its scalar fields.
public import Purelib.Data.Json.Basic
import Purelib.Data.Json.Number
import Init.Data.String.Defs
import Init.Data.String.Bootstrap
import Purelib.Data.Format

/-!
# JSON rendering

Compact output retains canonical object-key order and ordered array entries.
Pretty output uses the original format layout with a default width of eighty.
Decimal fields and string escapes keep their original JSON wire conventions.
-/

namespace Purelib.Data.Json

open _root_.String (append)

/-- Detect bytes requiring the original JSON string escape path.

ASCII controls, quotes and backslashes require escaping. Non-ASCII UTF-8 bytes
select the character path, which retains their original Unicode scalar values. -/
private def needEscape (value : String) : Bool :=
  value.toByteArray.data.toList.any fun byte =>
    byte.toNat < 32 || byte.toNat == 34 || byte.toNat == 92 || 128 ≤ byte.toNat

/-- Append one JSON-escaped character to the retained output string.

Quote, backslash, newline and carriage return use the original short escapes.
Other controls use four hexadecimal digits; ordinary Unicode scalars remain literal. -/
private def escapeChar (output : String) (character : Char) : String :=
  let value := character.toNat
  if value == 34 then append output "\\\""
  else if value == 92 then append output "\\\\"
  else if value == 10 then append output "\\n"
  else if value == 13 then append output "\\r"
  else if 32 ≤ value && value ≤ 0x10ffff then
    String.Internal.pushn output character 1
  else
    let output := append output "\\u"
    let output := String.Internal.pushn output (Nat.digitChar (value / 4096)) 1
    let output := String.Internal.pushn output (Nat.digitChar ((value % 4096) / 256)) 1
    let output := String.Internal.pushn output (Nat.digitChar ((value % 256) / 16)) 1
    String.Internal.pushn output (Nat.digitChar (value % 16)) 1

/-- Append a JSON string's escaped contents to the retained output.

The ASCII fast path appends the input string directly. The character path visits
the original UTF-8 scalar boundaries in order. The original byte count bounds
that scan because each cursor advance consumes at least one byte. -/
private def escape (value output : String) : String :=
  if needEscape value then scan value.utf8ByteSize ⟨0⟩ output
  else append output value
where
  /-- Escape the remaining scalars of the original string into the same accumulator. -/
  scan : Nat → String.Pos.Raw → String → String
    | 0, _, retained => retained
    | fuel + 1, position, retained =>
        if String.Internal.atEnd value position then retained
        else
          let character := String.Internal.get value position
          let next := String.Internal.next value position
          scan fuel next (escapeChar retained character)

/-- Append the quoted and escaped representation of a JSON string.

Both quote bytes enclose the original scalar contents after JSON escaping.
The supplied output prefix is retained before those bytes. -/
private def renderString (value : String) (output : String := "") : String :=
  append (escape value (append output "\"")) "\""

/-- Fold the original entries, providing a proof for each selected entry.

The accumulator advances in list order. Membership and the supplied bound are
erased, and the fold consumes the original list spine. -/
@[specialize] private def foldEntries {Entry Accumulator : Type} {Ready : Entry → Prop}
    (step : Accumulator → (entry : Entry) → Ready entry → Accumulator) (output : Accumulator)
    (entries : List Entry) (ready : ∀ entry, entry ∈ entries → Ready entry) : Accumulator :=
  match entries with
  | [] => output
  | entry :: rest =>
      foldEntries step (step output entry (ready entry (.head _))) rest
        (fun candidate member => ready candidate (.tail _ member))
termination_by structural entries

/-- A selected child fits in the predecessor of its parent's bound. -/
private theorem childFuel {child parent : Json} {fuel : Nat}
    (bound : parent.depth ≤ fuel + 1) (strict : child.depth < parent.depth) : child.depth ≤ fuel :=
  Nat.le_of_succ_le_succ (Nat.le_trans strict bound)

set_option backward.match.sparseCases false in
/-- Build the original grouped pretty layout under the supplied depth bound.

Arrays retain their entry order. Object fields use decreasing canonical key order,
as in the original format fold, independently of the compact printer's key order. -/
private def render (fuel : Nat) (value : Json) (bound : value.depth ≤ fuel) : Std.Format :=
  match fuel with
  | 0 => False.elim (Nat.not_lt_of_ge bound (depthPositive value))
  | fuel + 1 =>
    match value with
    | .null => .text "null"
    | .bool true => .text "true"
    | .bool false => .text "false"
    | .num number => .text (Number.repr number)
    | .str value => .text (renderString value)
    | .arr entries =>
        let layouts := foldEntries (fun layouts entry ready => render fuel entry ready :: layouts)
          [] entries.toList (fun _ member => childFuel bound (depthArray member))
        let separator := Std.Format.append (.text ",") .line
        Std.Format.bracket "[" (Std.Format.joinSep layouts.reverse separator) "]"
    | .obj fields =>
        let layouts := foldEntries (fun retained field ready =>
          let layout := Std.Format.group
            (Std.Format.append (.text (renderString field.1))
              (Std.Format.append (.text ":") (Std.Format.append .line (render fuel field.2 ready))))
          layout :: retained) [] (objectFields fields)
          (fun _ member => childFuel bound (depthObjectField member))
        let separator := Std.Format.append (.text ",") .line
        Std.Format.bracket "{" (Std.Format.joinSep layouts separator) "}"
termination_by structural fuel

/-- Render a finite JSON value using the original grouped pretty layout.

The default line width is eighty, matching the original JSON display convention.
Nested layout groups retain the original formatter's indentation and line choices. -/
public def pretty (value : Json) (lineWidth : Nat := 80) : String :=
  Format.pretty (render value.depth value (Nat.le_refl _)) lineWidth

set_option backward.match.sparseCases false in
/-- Render a finite JSON value without insignificant whitespace.

Arrays retain their original order, and normalized objects retain increasing key
order with the last input value at each key. String escapes and decimal scalars
use the same wire representation as the original JSON encoder. -/
public def compress (value : Json) : String :=
  write value.depth value (Nat.le_refl _) ""
where
  /-- Append one retained JSON value under its supplied depth bound.

  Scalar contents append their encoded bytes directly. Arrays and canonical
  objects fold their retained entries in order with explicit comma separators.
  Every selected child fits in the predecessor fuel. -/
  write (fuel : Nat) (value : Json) (bound : value.depth ≤ fuel) (output : String) : String :=
    match fuel with
    | 0 => False.elim (Nat.not_lt_of_ge bound (depthPositive value))
    | fuel + 1 =>
      match value with
      | .null => append output "null"
      | .bool true => append output "true"
      | .bool false => append output "false"
      | .num number => append output (Number.repr number)
      | .str value => renderString value output
      | .arr entries =>
          let output := append output "["
          let output := match original : entries.toList with
            | [] => output
            | first :: rest =>
                let ready : ∀ entry, entry ∈ first :: rest → entry.depth ≤ fuel :=
                  fun _ member => childFuel bound (depthArray (original.symm ▸ member))
                let output := write fuel first (ready first (.head _)) output
                foldEntries (fun output entry evidence => write fuel entry evidence (append output ","))
                  output rest (fun entry member => ready entry (.tail _ member))
          append output "]"
      | .obj fields =>
          let output := append output "{"
          let output := match original : objectFields fields with
            | [] => output
            | first :: rest =>
                let ready : ∀ field, field ∈ first :: rest → field.2.depth ≤ fuel :=
                  fun _ member => childFuel bound (depthObjectField (original.symm ▸ member))
                let output := write fuel first.2 (ready first (.head _))
                  (append (renderString first.1 output) ":")
                foldEntries (fun output field evidence =>
                  write fuel field.2 evidence (append (renderString field.1 (append output ",")) ":"))
                  output rest (fun field member => ready field (.tail _ member))
          append output "}"
  termination_by structural fuel

/-- Display JSON using the original default-width pretty representation.

Scalar decoder errors retain that representation when they include a complete
JSON value. Compact wire output remains available through compress separately. -/
public instance : ToString Json where
  toString := pretty

end Purelib.Data.Json
