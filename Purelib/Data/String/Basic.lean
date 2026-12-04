module

public import Init.Data.String.Defs
import Init.Data.String.Bootstrap
import Init.Data.List.Basic
-- The retained conversion and scalar count use the original decoder owner.
public import Purelib.Data.ByteArray.UTF8
-- Exposed bytewise comparison retains this original byte-list operation.
public import Purelib.Data.ByteArray.Basic

/-!
# String comparison, decoding and retained pattern operations

Comparison consumes the original UTF8 byte arrays directly. The retained decoder
provides exact conversion and scalar counts. Splitting scans decoded scalars
and keeps the original order of all pieces.
-/

namespace Purelib.Data.String

set_option backward.match.sparseCases false

open _root_.String (append)
open Purelib.Data.ByteArray

open Purelib.Data.ByteArray (compareBytes) in
/-- Compare the original UTF8 byte encodings of two strings lexicographically.

Both original byte arrays are read directly, without decoding either string.
The first unequal byte decides the order; equal prefixes retain the order of the
remaining encodings. No generic ordered carrier or comparison instance is retained. -/
@[expose] public def compare (left right : _root_.String) : Ordering :=
  compareBytes (ByteArray.toList left.toByteArray) (ByteArray.toList right.toByteArray)

/-- Test equality of the complete original UTF8 byte encodings. -/
public def beq (left right : _root_.String) : Bool :=
  match compare left right with
  | .eq => true
  | .lt | .gt => false

/-- Compare a retained byte prefix with the beginning of the original byte input.

Every successful step retains the same byte equality and original tails.
An empty prefix matches any input; a remaining prefix cannot match an empty input. -/
private def bytePrefix : List UInt8 → List UInt8 → Bool
  | [], _ => true
  | _ :: _, [] => false
  | first :: pattern, head :: input => Nat.beq first.toNat head.toNat && bytePrefix pattern input

/-- Test whether the original String begins with the displayed String prefix.

Both complete valid UTF8 encodings are compared in order. This is the same
byte comparison used by the pinned String-pattern implementation, and an empty
prefix matches every input without constructing or slicing a UTF8 encoding. -/
public def startsWith (text pattern : _root_.String) : Bool :=
  bytePrefix (ByteArray.toList pattern.toByteArray) (ByteArray.toList text.toByteArray)

/-- Test whether the original String ends with the displayed String suffix.

Reverse byte comparison retains the same complete UTF8 encodings and scalar
suffix length. An empty suffix matches every input; a longer suffix cannot match.
No byte sequence is decoded or materialized as a potentially invalid String. -/
public def endsWith (text suffix : _root_.String) : Bool :=
  bytePrefix (ByteArray.toList suffix.toByteArray).reverse (ByteArray.toList text.toByteArray).reverse

/-- Read the Unicode scalars of an original UTF8 string in their stored order.

The certified byte decoder produces the scalar list. The original string's
validity excludes decoder failure. -/
public def decodeScalars (text : _root_.String) : List Char :=
  match decoded : UTF8.decode? text.toByteArray with
  | some characters => characters.val
  | none => False.elim
      (((UTF8.decode_none_iff text.toByteArray).mp decoded) text.isValidUTF8)

/-- Scan for whole, non-overlapping occurrences of a nonempty scalar separator.

Each step consumes at least one scalar. The original scalar count bounds the
scan. A successful prefix search supplies its own unconsumed tail. Pieces and
the contents of the current piece accumulate in reverse order.
-/
private def splitScalars (separator : List Char) :
    Nat → List Char → List Char → List _root_.String → List _root_.String
  | fuel + 1, first :: tail, current, pieces =>
      match @List.isPrefixOf? Char ⟨fun left right => Nat.beq left.toNat right.toNat⟩ separator (first :: tail) with
      | some after =>
          splitScalars separator fuel after [] (_root_.String.ofList current.reverse :: pieces)
      | none => splitScalars separator fuel tail (first :: current) pieces
  | _, remaining, current, pieces =>
      (_root_.String.ofList (current.reverseAux remaining) :: pieces).reverse

/-- Split at the first non-overlapping occurrences of a Unicode separator.

An empty separator returns the original string as its only piece. A nonempty
separator retains empty leading, trailing and adjacent pieces in their
original order.
-/
public def splitOn (text : _root_.String) (separator : _root_.String := " ") :
    List _root_.String :=
  if @decide _ (instDecidableEqNat separator.toByteArray.size 0) then [text]
  else
    let input := decodeScalars text
    splitScalars (decodeScalars separator) input.length input [] []

/-- An empty separator returns the original string as the only piece. -/
public theorem splitOn_empty (text : _root_.String) : splitOn text "" = [text] := (rfl)

/-- Retain the first and last non-whitespace scalar boundaries of an original String.

The scan advances the original bootstrap cursor once per scalar. Its byte size
bounds the number of steps; four ASCII whitespace scalars leave the retained
start and end unchanged, while each other scalar advances the final boundary. -/
private def trimBounds (text : _root_.String) :
    Nat → _root_.String.Pos.Raw → Option _root_.String.Pos.Raw →
      _root_.String.Pos.Raw → _root_.String.Pos.Raw × _root_.String.Pos.Raw
  | 0, position, first, last =>
      match first with
      | none => (position, position)
      | some start => (start, last)
  | fuel + 1, position, first, last =>
      if _root_.String.Internal.atEnd text position then
        match first with
        | none => (position, position)
        | some start => (start, last)
      else
        let character := (_root_.String.Internal.get text position).toNat
        let next := _root_.String.Internal.next text position
        if Nat.beq character ' '.toNat || Nat.beq character '\t'.toNat ||
            Nat.beq character '\r'.toNat || Nat.beq character '\n'.toNat then
          trimBounds text fuel next first last
        else
          match first with
          | none => trimBounds text fuel next (some position) next
          | some start => trimBounds text fuel next (some start) next

/-- Remove leading and trailing ASCII whitespace from an original String.

Only space, tab, carriage return and newline are removed, matching the original
ASCII whitespace grammar. The original scalar boundaries delimit the retained
substring; empty or entirely whitespace inputs yield the original empty slice. -/
public def trimAscii (text : _root_.String) : _root_.String :=
  let bounds := trimBounds text text.utf8ByteSize ⟨0⟩ none ⟨0⟩
  _root_.String.Internal.extract text bounds.1 bounds.2

/-- Count the original String's decoded Unicode scalar characters.

The certified decoder is observed once and its retained character list supplies
its length. Failure contradicts the original String's own UTF8 validity field;
no invalid branch returns a guessed count or counts encoded bytes instead. -/
public def length (text : _root_.String) : Nat := (decodeScalars text).length

/-- The length of an original String is the length of its original UTF8 scalar list.

Every supplied finite character list whose encoding is the original stored byte
array yields the same count, including multibyte scalars and embedded NUL. The
statement concerns the original String and Char carriers without an ASCII premise. -/
public theorem length_of_utf8_encoding (text : _root_.String) (characters : List Char)
    (same : text.toByteArray = characters.utf8Encode) :
    length text = characters.length := by
  have readback : (UTF8.decode? text.toByteArray).map (fun decoded => decoded.val) =
      some characters := by
    rw [same]
    exact UTF8.decode_utf8Encode characters
  unfold length decodeScalars
  split
  · rename_i retained accepted
    rw [accepted] at readback
    change some retained.val = some characters at readback
    exact congrArg List.length (Option.some.inj readback)
  · rename_i rejected
    exact False.elim (((UTF8.decode_none_iff text.toByteArray).mp rejected) text.isValidUTF8)

/-- Construct an original string from exactly certified finite UTF8 bytes.

Successful decoding retains the original byte array in the original String
constructor. The original finite validity procedure supplies its proof field
and may materialize decoded characters; the result retains the input byte
array itself rather than rebuilding its bytes.
Failure returns none without a replacement character or accepting invalid bytes. -/
@[expose] public def fromUTF8? (bytes : _root_.ByteArray) : Option _root_.String :=
  match UTF8.decValid bytes with
  | .isFalse _ => none
  | .isTrue valid => some ⟨bytes, valid⟩

/-- Certified validity conversion preserves the complete original decoder result.

Both procedures return none exactly for invalid bytes. On success they retain
the same original byte array and differ only in the proof of its UTF8 validity;
this all-input equality includes embedded NULs and malformed encodings. -/
private theorem fromUTF8?_eq_decode (bytes : _root_.ByteArray) :
    fromUTF8? bytes = (match UTF8.decode? bytes with
      | none => none
      | some decoded => some ⟨bytes, UTF8.valid decoded⟩) := by
  unfold fromUTF8?
  cases decoded : UTF8.decode? bytes with
  | none =>
      cases UTF8.decValid bytes with
      | isFalse _ => rfl
      | isTrue valid => exact False.elim (((UTF8.decode_none_iff bytes).mp decoded) valid)
  | some witness =>
      cases UTF8.decValid bytes with
      | isFalse invalid => exact False.elim (invalid (UTF8.valid witness))
      | isTrue _ => rfl

/-- A successful certified conversion retains every original input byte.

The returned original String stores the supplied byte array itself. Its decoded
character witness changes only the proof of validity, never the stored encoding. -/
public theorem fromUTF8?_toByteArray {bytes : _root_.ByteArray} {text : _root_.String}
    (retained : fromUTF8? bytes = some text) : text.toByteArray = bytes := by
  rewrite [fromUTF8?_eq_decode] at retained
  cases decoded : UTF8.decode? bytes with
  | none =>
      rw [decoded] at retained
      cases retained
  | some witness =>
      rw [decoded] at retained
      exact congrArg _root_.String.toByteArray (Option.some.inj retained.symm)

/-- Join an ordered list of strings with one retained separator between entries.

The original first string initializes the accumulator. Each remaining string
appends the same separator and original entry, in order; an empty list returns
the original empty string without evaluating an append.
-/
@[expose] public def intercalate (separator : _root_.String) : List _root_.String → _root_.String
  | [] => ""
  | first :: remaining => go first separator remaining
where
  go (accumulator separator : _root_.String) : List _root_.String → _root_.String
    | first :: remaining => go (append (append accumulator separator) first) separator remaining
    | [] => accumulator

end Purelib.Data.String
