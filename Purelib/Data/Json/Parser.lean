module

/-
Copyright (c) 2019 Gabriel Ebner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Ebner, Marc Huisinga

The grammar and diagnostic conventions follow the pinned Lean JSON parser.
Private cursor operations retain the original input without Std.Parsec wrappers.
-/

-- Public parsing retains this exact JSON value owner and original decimal fields.
public import Purelib.Data.Json.Basic
import Purelib.Data.ByteArray.UTF8
import Purelib.Data.Nat.Decimal.Power
import Init.Data.Repr
import Init.Data.String.Defs
import Init.Data.String.Basic

/-!
# Finite JSON parsing

Parsing retains the original input String, original byte-offset positions and
original decimal mantissa/scale convention. Private cursor operations consume
only that input; public failures retain the original offset and diagnostic text.
-/

namespace Purelib.Data.Json

open _root_.String (append)

/-- A private parser result retaining its original position and success or error data. -/
private abbrev ParseResult (Alpha : Type) :=
  Except (String.Pos.Raw × String) (Alpha × String.Pos.Raw)

/-- A private parser retaining one original input String and its raw byte position. -/
private abbrev Parser (Alpha : Type) := String → String.Pos.Raw → ParseResult Alpha

/-- Sequence private parsing without changing the original input owner. -/
private instance : Monad Parser where
  pure value := fun _ position => .ok (value, position)
  bind action next := fun input position =>
    match action input position with
    | .error error => .error error
    | .ok (value, position) => next value input position

/-- Retain the current input position together with a parsing failure. -/
private def fail {Alpha : Type} (message : String) : Parser Alpha :=
  fun _ position => .error (position, message)

/-- Recognize the end of the original input at its retained byte position. -/
private def isEof : Parser Bool :=
  fun input position => .ok (String.Pos.Raw.atEnd input position, position)

/-- Peek at the original Unicode scalar without consuming its byte position. -/
private def peek : Parser Char := fun input position =>
  if String.Pos.Raw.atEnd input position then
    .error (position, "unexpected end of input")
  else
    .ok (String.Pos.Raw.get input position, position)

/-- Consume one original Unicode scalar and retain its next byte position. -/
private def consume : Parser Char := fun input position =>
  if String.Pos.Raw.atEnd input position then
    .error (position, "unexpected end of input")
  else
    .ok (String.Pos.Raw.get input position, String.Pos.Raw.next input position)

/-- Advance past one original scalar or retain the end-of-input error. -/
private def skip : Parser Unit := do
  let _ ← consume
  return ()

/-- Require a scalar predicate without consuming the original input.

A missing scalar retains the original end-of-input error. A present scalar that
fails the predicate retains the original expected-description diagnostic. -/
private def lookahead (predicate : Char → Bool) (description : String) : Parser Unit := do
  if predicate (← peek) then return ()
  else fail (append "expected " description)

/-- Consume exactly a retained ASCII keyword or fail at its original start position.

The keyword's input position is restored on mismatch, matching the original
prefix check. A success advances across each original keyword character once. -/
private def keyword (characters : List Nat) (text : String) : Parser Unit :=
  fun input start =>
    let rec loop (characters : List Nat) (position : String.Pos.Raw) : ParseResult Unit :=
      match characters with
      | [] => .ok ((), position)
      | character :: rest =>
          if String.Pos.Raw.atEnd input position then
            .error (start, append "expected: " text)
          else if (String.Pos.Raw.get input position).toNat == character then
            loop rest (String.Pos.Raw.next input position)
          else
            .error (start, append "expected: " text)
    loop characters start

/-- The number of original input bytes remaining from the current cursor. -/
private def remainingBytes (input : String) (position : String.Pos.Raw) : Nat :=
  input.utf8ByteSize - position.byteIdx

/-- Consume exactly JSON's four ASCII whitespace characters.

Space, tab, newline and carriage return advance the original byte cursor. Every
other Unicode scalar remains available to the following grammar operation. The
remaining bytes bound the scan since each advance consumes at least one byte. -/
private def whitespace : Parser Unit := fun input position =>
  scan input (remainingBytes input position) position
where
  /-- Read whitespace from the original cursor with the supplied byte bound. -/
  scan (input : String) : Nat → String.Pos.Raw → ParseResult Unit
    | 0, position => .ok ((), position)
    | fuel + 1, position =>
      if String.Pos.Raw.atEnd input position then .ok ((), position)
      else
        let character := (String.Pos.Raw.get input position).toNat
        if character == 9 || character == 10 || character == 13 || character == 32 then
          scan input fuel (String.Pos.Raw.next input position)
        else .ok ((), position)

/-- Decode one consumed hexadecimal digit with the original failure position.

Decimal digits and both ASCII letter cases retain their values from zero to
fifteen. An invalid consumed character reports the original hexadecimal error. -/
private def hexDigit : Parser Nat := do
  let value := (← consume).toNat
  if 48 ≤ value && value ≤ 57 then return value - 48
  else if 97 ≤ value && value ≤ 102 then return value - 97 + 10
  else if 65 ≤ value && value ≤ 70 then return value - 65 + 10
  else fail "invalid hex character"

/-- Construct the original Char carrier from its directly checked scalar value.

The Char proof field certifies that the retained UInt32 value is a Unicode scalar.
Failure preserves the supplied grammar error without inventing a replacement value. -/
private def checkedCharacter (value : Nat) (message : String := "") : Parser Char := do
  let scalar := UInt32.ofNat value
  if valid : scalar.isValidChar then return ⟨scalar, valid⟩
  else fail message

/-- Finish an escaped surrogate pair with its original consumed-character checks.

The second escape must begin with backslash, u and d or D, followed by a low
surrogate suffix. The result retains the original supplementary Unicode scalar. -/
private def surrogatePair (leading : Nat) : Parser Char := do
  if (← consume).toNat != 92 then fail ""
  if (← consume).toNat != 117 then fail ""
  let first := (← consume).toNat
  if first != 100 && first != 68 then fail ""
  let second ← hexDigit
  let third ← hexDigit
  let fourth ← hexDigit
  let trailing := second * 256 + third * 16 + fourth
  if trailing < 0xC00 then fail ""
  checkedCharacter ((leading - 0xD800) * 0x400 + (trailing - 0xC00) + 0x10000)

set_option backward.match.sparseCases false in
/-- Decode one escaped JSON character with the original surrogate fallback.

Unmatched surrogate escapes produce U+FFFD. A failed pair attempt restores its
initial position before returning that replacement, so later string parsing sees
all unconsumed following characters and preserves their own errors. -/
private def escapedCharacter : Parser Char := do
  let value := (← consume).toNat
  if value == 92 then return '\\'
  else if value == 34 then return '"'
  else if value == 47 then return '/'
  else if value == 98 then return '\x08'
  else if value == 102 then return '\x0c'
  else if value == 110 then return '\n'
  else if value == 114 then return '\x0d'
  else if value == 116 then return '\t'
  else if value == 117 then
    let first ← hexDigit
    let second ← hexDigit
    let third ← hexDigit
    let fourth ← hexDigit
    let scalar := first * 4096 + second * 256 + third * 16 + fourth
    if scalar < 0xD800 then checkedCharacter scalar
    else if scalar < 0xE000 then
      if scalar < 0xDC00 then
        fun input position =>
          match surrogatePair scalar input position with
          | .ok retained => .ok retained
          | .error _ => .ok ('\ufffd', position)
      else return '\ufffd'
    else checkedCharacter scalar
  else fail "illegal \\u escape"

/-- Locate the next quote, escape, control or end in one original string span.

The cursor advances at original Unicode scalar boundaries. Ordinary scalars
need no intermediate parser result or reconstructed character buffer. Each
advance consumes at least one byte of the remaining span. -/
private def stringSpanEnd (input : String) (position : String.Pos.Raw) :
    String.Pos.Raw :=
  scan (remainingBytes input position) position
where
  /-- Follow the original span by consuming the supplied byte bound. -/
  scan : Nat → String.Pos.Raw → String.Pos.Raw
    | 0, position => position
    | fuel + 1, position =>
      if String.Pos.Raw.atEnd input position then position
      else
        let character := (String.Pos.Raw.get input position).toNat
        if character != 34 && character != 92 && 32 ≤ character && character ≤ 0x10ffff then
          scan fuel (String.Pos.Raw.next input position)
        else position

/-- Read a quoted string after its opening quote, retaining original escape rules.

Ordinary Unicode spans are copied directly from the original input. Unescaped
controls fail after consumption; escapes retain their original rollback and the
closing quote is consumed exactly once. Every recursive escape consumes at
least one of the remaining input bytes, including after surrogate rollback. -/
private def stringContents (retained : String) : Parser String := fun input position =>
  scan input (remainingBytes input position) retained position
where
  /-- Append decoded spans and escapes while advancing the original byte cursor. -/
  scan (input : String) : Nat → String → String.Pos.Raw → ParseResult String
    | 0, _, position => .error (position, "unexpected end of input")
    | fuel + 1, retained, position =>
      let stop := stringSpanEnd input position
      let retained := append retained (String.Pos.Raw.extract input position stop)
      if String.Pos.Raw.atEnd input stop then
        .error (stop, "unexpected end of input")
      else
        let character := (String.Pos.Raw.get input stop).toNat
        let after := String.Pos.Raw.next input stop
        if character == 34 then .ok (retained, after)
        else if character == 92 then
          match escapedCharacter input after with
          | .error error => .error error
          | .ok (decoded, after) =>
              scan input fuel (String.append retained (String.ofList [decoded])) after
        else .error (after, "unexpected character in string")

/-- Consume decimal digits while retaining their magnitude and exact digit count.

The first nondigit remains unconsumed. Each digit updates the original magnitude
by multiplication by ten and retains one additional decimal scale position.
The remaining input bytes bound the number of digits. -/
private def digits (magnitude count : Nat) : Parser (Nat × Nat) := fun input position =>
  scan (remainingBytes input position) magnitude count input position
where
  /-- Accumulate the displayed digits within the supplied byte bound. -/
  scan : Nat → Nat → Nat → Parser (Nat × Nat)
    | 0, magnitude, count => pure (magnitude, count)
    | fuel + 1, magnitude, count => do
      if ← isEof then return (magnitude, count)
      else
        let value := (← peek).toNat
        if 48 ≤ value && value ≤ 57 then
          skip
          scan fuel (10 * magnitude + (value - 48)) (count + 1)
        else return (magnitude, count)

/-- Require and consume at least one decimal digit with its original description.

The description distinguishes fractional digits, exponent digits and the leading
nonzero digit requirement. Failure retains the original unconsumed position. -/
private def requiredDigits (minimum : Nat) (description : String) : Parser (Nat × Nat) := do
  lookahead (fun character => minimum ≤ character.toNat && character.toNat ≤ 57) description
  digits 0 0

/-- Parse a decimal number with the original mantissa and scale convention.

A leading zero consumes only that digit. Fractional digits retain their exact
count; signed exponent translation uses the original mantissa multiplication and
scale subtraction, including the existing platform-size checks. A zero mantissa
needs only the scale update. -/
private def number : Parser Lean.JsonNumber := do
  let negative := (← peek).toNat == 45
  if negative then skip
  let first := (← peek).toNat
  let whole ← if first == 48 then do
      skip
      pure 0
    else do
      let (whole, _) ← requiredDigits 49 "1-9"
      pure whole
  let (magnitude, scale) ← if ← isEof then pure (whole, 0)
    else do
      let character ← peek
      if character.toNat == 46 then do
        skip
        let (fraction, places) ← requiredDigits 48 "digit"
        if places > USize.size then fail "too many decimals"
        pure (whole * Nat.Decimal.power places + fraction, places)
      else pure (whole, 0)
  let mantissa := if negative then Int.neg (Int.ofNat magnitude) else Int.ofNat magnitude
  if ← isEof then return ⟨mantissa, scale⟩
  else
    let character := (← peek).toNat
    if character == 101 || character == 69 then
      skip
      let sign := (← peek).toNat
      if sign == 45 then
        skip
        let (shift, _) ← requiredDigits 48 "0-9"
        return ⟨mantissa, scale + shift⟩
      else
        if sign == 43 then skip
        let (shift, _) ← requiredDigits 48 "0-9"
        if shift > USize.size then fail "exp too large"
        let adjusted := if magnitude == 0 then mantissa
          else mantissa * Int.ofNat (Nat.Decimal.power (shift - scale))
        return ⟨adjusted, scale - shift⟩
    else return ⟨mantissa, scale⟩

-- At the original cursor, a value needs at most twice the remaining byte count
-- plus one unit of fuel. Array and object contents need one additional unit.
-- An array can start its first value at the same cursor. Opening a container or
-- moving to a sibling consumes a delimiter, which pays for that extra unit.
mutual

/-- Read one finite JSON value and consume its following JSON whitespace.

Each constructor retains the original grammar's dispatch and consumed input.
Objects retain original key strings and the final value at repeated keys; arrays
retain their original ordered entries and initial capacity convention. -/
private def value (fuel : Nat) : Parser Json :=
  match fuel with
  | 0 => fail "unexpected end of input"
  | fuel + 1 => do
    let character := (← peek).toNat
    if character == 91 then
      skip
      whitespace
      if (← peek).toNat == 93 then
        skip
        whitespace
        return .arr (Array.mkEmpty 0)
      else
        return .arr (← arrayContents fuel (Array.mkEmpty 4))
    else if character == 123 then
      skip
      whitespace
      if (← peek).toNat == 125 then
        skip
        whitespace
        return .obj []
      else
        return .obj (← objectContents fuel [])
    else if character == 34 then
      skip
      let text ← stringContents ""
      whitespace
      return .str text
    else if character == 102 then
      keyword [102, 97, 108, 115, 101] "false"
      whitespace
      return .bool false
    else if character == 116 then
      keyword [116, 114, 117, 101] "true"
      whitespace
      return .bool true
    else if character == 110 then
      keyword [110, 117, 108, 108] "null"
      whitespace
      return .null
    else if character == 45 || (48 ≤ character && character ≤ 57) then
      let scalar ← number
      whitespace
      return .num scalar
    else fail "unexpected input"
termination_by structural fuel

/-- Read nonempty ordered array entries after the original opening bracket.

Each successful value is pushed once into the retained array cache. A closing
bracket finishes the original array; every other consumed separator except comma
retains the original unexpected-character failure and its byte position. -/
private def arrayContents (fuel : Nat) (retained : Array Json) : Parser (Array Json) :=
  match fuel with
  | 0 => fail "unexpected end of input"
  | fuel + 1 => do
    let entry ← value fuel
    let retained := retained.push entry
    let separator := (← consume).toNat
    if separator == 93 then
      whitespace
      return retained
    else if separator == 44 then
      whitespace
      arrayContents fuel retained
    else fail "unexpected character in array"
termination_by structural fuel

/-- Read nonempty object fields after the original opening brace.

A field is inserted only after its following comma or closing brace is checked.
Insertion retains original key strings and the latest value at each key; malformed
input retains the original grammar's lookahead and consumed-separator failures. -/
private def objectContents (fuel : Nat) (retained : List (String × Json)) :
    Parser (List (String × Json)) :=
  match fuel with
  | 0 => fail "unexpected end of input"
  | fuel + 1 => do
    lookahead (fun character => character.toNat == 34) "\""
    skip
    let key ← stringContents ""
    whitespace
    lookahead (fun character => character.toNat == 58) ":"
    skip
    whitespace
    let entry ← value fuel
    let separator := (← consume).toNat
    if separator == 125 then
      whitespace
      return insertField key entry retained
    else if separator == 44 then
      whitespace
      objectContents fuel (insertField key entry retained)
    else fail "unexpected character in object"
termination_by structural fuel

end

/-- Parse exactly one JSON value, retaining original byte-offset failures.

The complete original input String is consumed except for allowed JSON whitespace.
Success retains finite typed JSON data; failure reports the original grammar
message and byte offset without asserting any mathematical invalidity beyond it. -/
public def parse (input : String) : Except String Json :=
  match (do
    whitespace
    let parsed ← fun input position => value (2 * remainingBytes input position + 1) input position
    unless ← isEof do fail "expected end of input"
    return parsed) input ⟨0⟩ with
  | .ok (parsed, _) => .ok parsed
  | .error (position, message) =>
      .error (append (append (append "offset "
        (String.ofList (Nat.toDigits 10 position.byteIdx))) ": ") message)

/-- Moving an original byte cursor forward cannot increase its remaining budget. -/
private theorem remainingBytes_le_of_cursor_le (input : String) {start stop : String.Pos.Raw}
    (advance : start.byteIdx ≤ stop.byteIdx) :
    remainingBytes input stop ≤ remainingBytes input start :=
  Nat.sub_le_sub_left advance _

/-- Moving strictly forward from an in-range cursor decreases the remaining budget. -/
private theorem remainingBytes_lt_of_cursor_lt (input : String) {start stop : String.Pos.Raw}
    (inRange : start.byteIdx < input.utf8ByteSize) (advance : start.byteIdx < stop.byteIdx) :
    remainingBytes input stop < remainingBytes input start :=
  Nat.sub_lt_sub_left inRange advance

/-- The original end test is false exactly when the byte cursor lies inside the input. -/
private theorem atEnd_false_iff (input : String) (position : String.Pos.Raw) :
    String.Pos.Raw.atEnd input position = false ↔ position.byteIdx < input.utf8ByteSize := by
  change decide (input.utf8ByteSize ≤ position.byteIdx) = false ↔ position.byteIdx < input.utf8ByteSize
  exact ⟨fun ended => Nat.lt_of_not_ge (of_decide_eq_false ended),
    fun inside => decide_eq_false (Nat.not_le_of_gt inside)⟩

/-- An original in-range scalar boundary advances to another valid boundary. -/
private theorem rawNext_valid (input : String) (position : String.Pos.Raw)
    (valid : position.IsValid input) (ended : String.Pos.Raw.atEnd input position = false) :
    (String.Pos.Raw.next input position).IsValid input :=
  ByteArray.UTF8.rawNextValid valid ((atEnd_false_iff input position).mp ended)

/-- The original successor advances by a positive scalar width. -/
private theorem rawNext_byteIdx_lt (input : String) (position : String.Pos.Raw) :
    position.byteIdx < (String.Pos.Raw.next input position).byteIdx :=
  Nat.lt_add_of_pos_right (Char.utf8Size_pos (String.Pos.Raw.get input position))

/-- An ASCII scalar advances by exactly one byte. -/
private theorem rawNext_ascii (input : String) (position : String.Pos.Raw)
    (ascii : (String.Pos.Raw.get input position).toNat < 0x80) :
    (String.Pos.Raw.next input position).byteIdx = position.byteIdx + 1 := by
  have small : (String.Pos.Raw.get input position).val ≤ 127 :=
    Nat.le_of_lt_succ ascii
  exact congrArg (position.byteIdx + ·) (Char.utf8Size_eq_one_iff.mpr small)

/-- The four character codes accepted as JSON whitespace are at most 32. -/
private theorem whitespace_code_le (code : Nat)
    (accepted : (code == 9 || code == 10 || code == 13 || code == 32) = true) :
    code ≤ 32 := by
  have either {left right : Bool} (matching : (left || right) = true) :
      left = true ∨ right = true := by
    cases left with
    | false => exact Or.inr matching
    | true => exact Or.inl rfl
  have sameCode (target : Nat) (matching : (code == target) = true) : code = target := by
    change decide (code = target) = true at matching
    exact of_decide_eq_true matching
  rcases either accepted with first | space
  · rcases either first with second | carriageReturn
    · rcases either second with tab | lineFeed
      · rw [sameCode _ tab]
        decide
      · rw [sameCode _ lineFeed]
        decide
    · rw [sameCode _ carriageReturn]
      decide
  · rw [sameCode _ space]
    decide

/-- The four character codes accepted as JSON whitespace fit in ASCII. -/
private theorem whitespace_code_ascii (code : Nat)
    (accepted : (code == 9 || code == 10 || code == 13 || code == 32) = true) :
    code < 0x80 :=
  Nat.lt_of_le_of_lt (whitespace_code_le code accepted) (by decide)

/-- An accepted whitespace scalar is the original indexed byte and consumes it once. -/
private theorem whitespace_ascii_step (input : String) (position : String.Pos.Raw)
    (ended : String.Pos.Raw.atEnd input position = false)
    (accepted : ((String.Pos.Raw.get input position).toNat == 9 ||
      (String.Pos.Raw.get input position).toNat == 10 || (String.Pos.Raw.get input position).toNat == 13 ||
      (String.Pos.Raw.get input position).toNat == 32) = true) :
    ∃ inside : position.byteIdx < input.toByteArray.size,
      (String.Pos.Raw.get input position).toNat = input.toByteArray[position.byteIdx].toNat ∧
        (String.Pos.Raw.next input position).byteIdx = position.byteIdx + 1 := by
  have inside : position.byteIdx < input.toByteArray.size := (atEnd_false_iff input position).mp ended
  have nonfallback : (String.Pos.Raw.get input position).toNat ≠ 65 := by
    intro same
    rw [same] at accepted
    cases accepted
  exact ⟨inside, ByteArray.UTF8.rawAsciiReadback inside (whitespace_code_ascii _ accepted) nonfallback⟩

/-- The successor scan inspects the original cursor and uses the predecessor after whitespace. -/
private theorem whitespace_scan_succ (input : String) (fuel : Nat) (position : String.Pos.Raw) :
    whitespace.scan input (fuel + 1) position =
      if String.Pos.Raw.atEnd input position then .ok ((), position)
      else
        let character := (String.Pos.Raw.get input position).toNat
        if character == 9 || character == 10 || character == 13 || character == 32 then
          whitespace.scan input fuel (String.Pos.Raw.next input position)
        else .ok ((), position) :=
  rfl

/-- Whitespace scanning returns the original cursor at an observed end of input. -/
private theorem whitespace_scan_atEnd (input : String) (fuel : Nat) (position : String.Pos.Raw)
    (ended : String.Pos.Raw.atEnd input position = true) :
    whitespace.scan input fuel position = .ok ((), position) := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [whitespace_scan_succ, ended]
    rfl

/-- Every finite whitespace scan returns its original success pair. -/
private theorem whitespace_scan_success (input : String) (fuel : Nat) (position : String.Pos.Raw) :
    ∃ stop, whitespace.scan input fuel position = .ok ((), stop) := by
  induction fuel generalizing position with
  | zero => exact ⟨position, rfl⟩
  | succ fuel ih =>
    cases ended : String.Pos.Raw.atEnd input position with
    | true => exact ⟨position, whitespace_scan_atEnd input _ position ended⟩
    | false =>
      rw [whitespace_scan_succ, ended]
      let character := (String.Pos.Raw.get input position).toNat
      let space := character == 9 || character == 10 || character == 13 || character == 32
      change ∃ stop, (if space then whitespace.scan input fuel (String.Pos.Raw.next input position)
        else .ok ((), position)) = .ok ((), stop)
      cases space with
      | true =>
        exact ih (String.Pos.Raw.next input position)
      | false =>
        exact ⟨position, rfl⟩

/-- Whitespace at the original remaining-byte budget returns a success pair. -/
private theorem whitespace_success (input : String) (position : String.Pos.Raw) :
    ∃ stop, whitespace input position = .ok ((), stop) :=
  whitespace_scan_success input (remainingBytes input position) position

/-- A whitespace scan that has fuel for all remaining bytes is stable under extra fuel.

The end test gives the byte bound. The original successor's positive width
reduces that bound, so both scans follow the same scalar decisions and retain
their full result, including the stopping cursor. -/
private theorem whitespace_scan_stable (input : String)
    (fuel extra : Nat) (position : String.Pos.Raw)
    (enough : remainingBytes input position ≤ fuel) :
    whitespace.scan input fuel position = whitespace.scan input (fuel + extra) position := by
  induction fuel generalizing position with
  | zero =>
    cases ended : String.Pos.Raw.atEnd input position with
    | false =>
      have positive : 0 < remainingBytes input position := Nat.sub_pos_of_lt ((atEnd_false_iff input position).mp ended)
      exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le positive enough)).elim
    | true => exact (whitespace_scan_atEnd input _ position ended).symm
  | succ fuel ih =>
    cases ended : String.Pos.Raw.atEnd input position with
    | true =>
      exact (whitespace_scan_atEnd input _ position ended).trans
        (whitespace_scan_atEnd input _ position ended).symm
    | false =>
      let character := (String.Pos.Raw.get input position).toNat
      let space := character == 9 || character == 10 || character == 13 || character == 32
      have successor : fuel.succ + extra = (fuel + extra).succ := Nat.succ_add fuel extra
      rw [successor, whitespace_scan_succ, whitespace_scan_succ, ended]
      change (if space then whitespace.scan input fuel (String.Pos.Raw.next input position)
        else .ok ((), position)) =
        (if space then whitespace.scan input (fuel + extra) (String.Pos.Raw.next input position)
        else .ok ((), position))
      cases decision : space with
      | false => rfl
      | true =>
        have decreases := remainingBytes_lt_of_cursor_lt input ((atEnd_false_iff input position).mp ended)
          (rawNext_byteIdx_lt input position)
        have budget := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le decreases enough)
        exact ih (String.Pos.Raw.next input position) budget

/-- Successful whitespace scanning composes the original cursor steps. -/
private theorem whitespace_scan_cursorRel (input : String)
    {rel : String.Pos.Raw → String.Pos.Raw → Prop} (refl : ∀ cursor, rel cursor cursor)
    (trans : ∀ {p q r}, rel p q → rel q r → rel p r)
    (next : ∀ position, String.Pos.Raw.atEnd input position = false →
      rel position (String.Pos.Raw.next input position))
    (fuel : Nat) (position stop : String.Pos.Raw)
    (result : whitespace.scan input fuel position = .ok ((), stop)) :
    rel position stop := by
  induction fuel generalizing position with
  | zero =>
    change Except.ok ((), position) = Except.ok ((), stop) at result
    cases result
    exact refl _
  | succ fuel ih =>
    cases ended : String.Pos.Raw.atEnd input position with
    | true =>
      have same := (whitespace_scan_atEnd input (fuel + 1) position ended).symm.trans result
      cases same
      exact refl _
    | false =>
      let character := (String.Pos.Raw.get input position).toNat
      let space := character == 9 || character == 10 || character == 13 || character == 32
      rw [whitespace_scan_succ, ended] at result
      change (if space then whitespace.scan input fuel (String.Pos.Raw.next input position)
        else .ok ((), position)) = .ok ((), stop) at result
      cases decision : space with
      | false =>
        rw [decision] at result
        change Except.ok ((), position) = Except.ok ((), stop) at result
        cases result
        exact refl _
      | true =>
        rw [decision] at result
        exact trans (next position ended)
          (ih (String.Pos.Raw.next input position) result)

/-- A successful whitespace scan retains a cursor at or after its original input cursor. -/
private theorem whitespace_scan_cursor_le (input : String)
    (fuel : Nat) (position stop : String.Pos.Raw)
    (result : whitespace.scan input fuel position = .ok ((), stop)) :
    position.byteIdx ≤ stop.byteIdx :=
  whitespace_scan_cursorRel input (rel := fun start stop => start.byteIdx ≤ stop.byteIdx)
    (fun _ => Nat.le_refl _) Nat.le_trans (fun cursor _ => Nat.le_of_lt (rawNext_byteIdx_lt input cursor))
    fuel position stop result

/-- A successful consume comes from a non-end cursor and retains its original next cursor. -/
private theorem consume_cursor_next (input : String) {position stop : String.Pos.Raw}
    {character : Char} (result : consume input position = .ok (character, stop)) :
    String.Pos.Raw.atEnd input position = false ∧ stop = String.Pos.Raw.next input position := by
  unfold consume at result
  cases ended : String.Pos.Raw.atEnd input position with
  | true =>
    rw [ended] at result
    change Except.error (position, "unexpected end of input") = Except.ok (character, stop) at result
    cases result
  | false =>
    rw [ended] at result
    change Except.ok (String.Pos.Raw.get input position, String.Pos.Raw.next input position) =
      Except.ok (character, stop) at result
    cases result
    exact ⟨rfl, rfl⟩

/-- A successful scalar consume strictly advances its original cursor. -/
private theorem consume_cursor_lt (input : String)
    {start stop : String.Pos.Raw} {value : Char}
    (result : consume input start = .ok (value, stop)) :
    start.byteIdx < stop.byteIdx := by
  obtain ⟨_, rfl⟩ := consume_cursor_next input result
  exact rawNext_byteIdx_lt input start

/-- A successful consume makes strict progress and decreases the original byte budget. -/
private theorem consume_cursor_progress (input : String)
    {position stop : String.Pos.Raw} {character : Char}
    (result : consume input position = .ok (character, stop)) :
    position.byteIdx < stop.byteIdx ∧ remainingBytes input stop < remainingBytes input position := by
  obtain ⟨ended, rfl⟩ := consume_cursor_next input result
  have advanced := rawNext_byteIdx_lt input position
  exact ⟨advanced, remainingBytes_lt_of_cursor_lt input ((atEnd_false_iff input position).mp ended) advanced⟩

/-- A successful skip returns the exact cursor of its successful consume. -/
private theorem skip_consumes (input : String) {position stop : String.Pos.Raw}
    (result : skip input position = .ok ((), stop)) :
    ∃ character, consume input position = .ok (character, stop) := by
  unfold skip Bind.bind Pure.pure instMonadParser at result
  dsimp only at result
  cases consumed : consume input position with
  | error error =>
    rw [consumed] at result
    cases result
  | ok retained =>
    cases retained with
    | mk character cursor =>
      rw [consumed] at result
      cases result
      exact ⟨character, rfl⟩

/-- A consumed delimiter pays for the contents rank after any following whitespace. -/
private theorem contents_rank_after_delimiter (input : String)
    {start before after stop : String.Pos.Raw} {delimiter : Char}
    (forward : start.byteIdx ≤ before.byteIdx)
    (consumed : consume input before = .ok (delimiter, after))
    (spaces : whitespace input after = .ok ((), stop)) :
    2 * remainingBytes input stop + 2 ≤ 2 * remainingBytes input start := by
  have whitespaceForward :=
    whitespace_scan_cursor_le input (remainingBytes input after) after stop spaces
  have endBudget := remainingBytes_le_of_cursor_le input whitespaceForward
  have delimiterBudget := (consume_cursor_progress input consumed).2
  have startBudget := remainingBytes_le_of_cursor_le input forward
  have budget := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt endBudget delimiterBudget) startBudget
  have bothBytes := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt budget)
  rw [Nat.mul_succ] at bothBytes
  exact bothBytes

/-- A value's successful opening skip and whitespace fit the contents call at predecessor fuel. -/
private theorem value_contents_rank (input : String)
    {start after stop : String.Pos.Raw} {fuel : Nat}
    (opening : skip input start = .ok ((), after))
    (spaces : whitespace input after = .ok ((), stop))
    (enough : 2 * remainingBytes input start + 1 ≤ fuel + 1) :
    2 * remainingBytes input stop + 2 ≤ fuel := by
  obtain ⟨_, consumed⟩ := skip_consumes input opening
  exact Nat.le_trans (contents_rank_after_delimiter input (Nat.le_refl _) consumed spaces)
    (Nat.le_of_succ_le_succ enough)

/-- A contents worker can call value at predecessor fuel even at the same cursor. -/
private theorem contents_value_rank (input : String) {start child : String.Pos.Raw} {fuel : Nat}
    (forward : start.byteIdx ≤ child.byteIdx)
    (enough : 2 * remainingBytes input start + 2 ≤ fuel + 1) :
    2 * remainingBytes input child + 1 ≤ fuel :=
  Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2
    (remainingBytes_le_of_cursor_le input forward)) 1) (Nat.le_of_succ_le_succ enough)

/-- A contents worker can call its next sibling at predecessor fuel after consuming a comma.

The child's successful cursor must preserve or advance the contents worker's
starting cursor. The separator and following whitespace are the original
successful parser operations. -/
private theorem contents_sibling_rank (input : String)
    {start before after stop : String.Pos.Raw} {separator : Char} {fuel : Nat}
    (childForward : start.byteIdx ≤ before.byteIdx)
    (comma : consume input before = .ok (separator, after))
    (spaces : whitespace input after = .ok ((), stop))
    (enough : 2 * remainingBytes input start + 2 ≤ fuel + 1) :
    2 * remainingBytes input stop + 2 ≤ fuel :=
  Nat.le_trans (contents_rank_after_delimiter input childForward comma spaces)
    (Nat.le_trans (Nat.le_succ _) (Nat.le_of_succ_le_succ enough))

/-- The successor span scan tests the original scalar before using predecessor fuel. -/
private theorem stringSpanEnd_scan_succ (input : String) (fuel : Nat)
    (position : String.Pos.Raw) :
    stringSpanEnd.scan input (fuel + 1) position =
      (if String.Pos.Raw.atEnd input position then position
       else
         let character := (String.Pos.Raw.get input position).toNat
         if character != 34 && character != 92 && 32 ≤ character && character ≤ 0x10ffff then
           stringSpanEnd.scan input fuel (String.Pos.Raw.next input position)
         else position) :=
  Eq.refl _

/-- A span scan preserves or advances its original byte cursor. -/
private theorem stringSpanEnd_scan_cursor_le (input : String)
    (fuel : Nat) (position : String.Pos.Raw) :
    position.byteIdx ≤ (stringSpanEnd.scan input fuel position).byteIdx := by
  induction fuel generalizing position with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    cases ended : String.Pos.Raw.atEnd input position with
    | true =>
      rw [stringSpanEnd_scan_succ, ended]
      exact Nat.le_refl _
    | false =>
      rw [stringSpanEnd_scan_succ, ended]
      let character := (String.Pos.Raw.get input position).toNat
      change position.byteIdx ≤ (if
        character != 34 && character != 92 && 32 ≤ character && character ≤ 0x10ffff then
          stringSpanEnd.scan input fuel (String.Pos.Raw.next input position)
        else position).byteIdx
      split
      · exact Nat.le_trans (Nat.le_of_lt (rawNext_byteIdx_lt input position))
          (ih (String.Pos.Raw.next input position))
      · exact Nat.le_refl _

/-- The successor contents scan retains its exact span, quote and escape branches. -/
private theorem stringContents_scan_succ (input : String) (fuel : Nat) (retained : String)
    (position : String.Pos.Raw) :
    stringContents.scan input (fuel + 1) retained position =
      (let stop := stringSpanEnd input position
       let retained := append retained (String.Pos.Raw.extract input position stop)
       if String.Pos.Raw.atEnd input stop then
         .error (stop, "unexpected end of input")
       else
         let character := (String.Pos.Raw.get input stop).toNat
         let after := String.Pos.Raw.next input stop
         if character == 34 then .ok (retained, after)
         else if character == 92 then
           match escapedCharacter input after with
           | .error error => .error error
           | .ok (decoded, after) =>
               stringContents.scan input fuel (String.append retained (String.ofList [decoded])) after
         else .error (after, "unexpected character in string")) :=
  Eq.refl _

/-- A successful parser relates its two original cursors. -/
private abbrev CursorRel (input : String) (rel : String.Pos.Raw → String.Pos.Raw → Prop)
    {Alpha : Type} (parser : Parser Alpha) : Prop :=
  ∀ {start stop : String.Pos.Raw} {value}, parser input start = .ok (value, stop) → rel start stop

/-- A successful parser retains a cursor at or after its starting byte position. -/
private abbrev CursorForward (input : String) {Alpha : Type} (parser : Parser Alpha) : Prop :=
  CursorRel input (fun start stop => start.byteIdx ≤ stop.byteIdx) parser

/-- A successful parser preserves a valid boundary of its original input. -/
private abbrev CursorValid (input : String) {Alpha : Type} (parser : Parser Alpha) : Prop :=
  CursorRel input (fun start stop => start.IsValid input → stop.IsValid input) parser

/-- Relations preserved by the original scalar advance compose across parser binds. -/
private structure CursorLaws (input : String) (rel : String.Pos.Raw → String.Pos.Raw → Prop) : Prop where
  /-- An observation that leaves a cursor in place preserves the relation. -/
  refl : ∀ cursor, rel cursor cursor
  /-- The relation composes through the exact intermediate cursor. -/
  trans : ∀ {p q r}, rel p q → rel q r → rel p r
  /-- The original non-end scalar advance supplies one step of the relation. -/
  next : ∀ position, String.Pos.Raw.atEnd input position = false →
    rel position (String.Pos.Raw.next input position)

/-- The forward ordering relation follows from the original successor width. -/
private theorem cursorForward_laws (input : String) :
    CursorLaws input (fun p q : String.Pos.Raw => p.byteIdx ≤ q.byteIdx) where
  refl := fun _ => Nat.le_refl _
  trans := Nat.le_trans
  next := fun cursor _ => Nat.le_of_lt (rawNext_byteIdx_lt input cursor)

/-- The original valid-boundary relation follows from the original successor validity theorem. -/
private theorem cursorValid_laws (input : String) :
    CursorLaws input (fun p q : String.Pos.Raw => p.IsValid input → q.IsValid input) where
  refl := fun _ proof => proof
  trans := fun first second proof => second (first proof)
  next := fun cursor ended proof => rawNext_valid input cursor proof ended

/-- A successful consume uses the relation of its exact original non-end successor. -/
private theorem cursorRel_consume (input : String) {rel : String.Pos.Raw → String.Pos.Raw → Prop}
    (laws : CursorLaws input rel) : CursorRel input rel consume := by
  intro start stop actual observed
  obtain ⟨ended, rfl⟩ := consume_cursor_next input observed
  exact laws.next start ended

/-- Skipping a scalar uses the relation of its exact successful consume. -/
private theorem cursorRel_skip (input : String) {rel : String.Pos.Raw → String.Pos.Raw → Prop}
    (laws : CursorLaws input rel) : CursorRel input rel skip := by
  intro start stop value observed
  cases value
  obtain ⟨_, consumed⟩ := skip_consumes input observed
  exact cursorRel_consume input laws consumed

/-- Whitespace keeps the relation from its original remaining-byte scan. -/
private theorem cursorRel_whitespace (input : String) {rel : String.Pos.Raw → String.Pos.Raw → Prop}
    (laws : CursorLaws input rel) : CursorRel input rel whitespace := by
  intro start stop value observed
  cases value
  exact whitespace_scan_cursorRel input (rel := rel) laws.refl (@laws.trans) laws.next
    (remainingBytes input start) start stop observed

/-- A pure parser returns at its starting cursor. -/
private theorem cursorRel_pure (input : String) {rel : String.Pos.Raw → String.Pos.Raw → Prop}
    (refl : ∀ cursor, rel cursor cursor) {Alpha : Type} (value : Alpha) :
    CursorRel input rel (pure value : Parser Alpha) := by
  intro start stop actual result
  unfold Pure.pure instMonadParser at result
  cases result
  exact refl _

/-- A failing parser has no successful cursor. -/
private theorem cursorRel_fail (input : String) {rel : String.Pos.Raw → String.Pos.Raw → Prop}
    {Alpha : Type} (message : String) :
    CursorRel input rel (fail message : Parser Alpha) := by
  intro start stop actual result
  unfold fail at result
  cases result

/-- Sequencing composes the relation through the original successful cursor. -/
private theorem cursorRel_bind (input : String) {rel : String.Pos.Raw → String.Pos.Raw → Prop}
    (trans : ∀ {p q r}, rel p q → rel q r → rel p r)
    {Alpha Beta : Type} {action : Parser Alpha} {next : Alpha → Parser Beta}
    (firstRel : CursorRel input rel action)
    (nextRel : ∀ value, CursorRel input rel (next value)) :
    CursorRel input rel (action >>= next) := by
  intro start stop actual result
  unfold Bind.bind instMonadParser at result
  dsimp only at result
  cases first : action input start with
  | error error =>
    rw [first] at result
    cases result
  | ok pair =>
    cases pair with
    | mk value middle =>
      rw [first] at result
      exact trans (firstRel first) (nextRel value result)

/-- A failed guard prevents its original continuation from running. -/
private theorem cursorRel_fail_bind (input : String) {rel : String.Pos.Raw → String.Pos.Raw → Prop}
    {Alpha Beta : Type} (message : String) (next : Alpha → Parser Beta) :
    CursorRel input rel (fail message >>= next) := by
  intro start stop actual result
  unfold Bind.bind instMonadParser fail at result
  cases result

/-- A branch preserves a relation when each of its original alternatives does. -/
private theorem cursorRel_if (input : String) {rel : String.Pos.Raw → String.Pos.Raw → Prop}
    {Alpha : Type} {condition : Prop} [Decidable condition] {yes no : Parser Alpha}
    (yesRel : CursorRel input rel yes) (noRel : CursorRel input rel no) :
    CursorRel input rel (if condition then yes else no) := by
  by_cases h : condition
  · rw [ite_eq_left h]
    exact yesRel
  · rw [ite_eq_right h]
    exact noRel

/-- A failing parser has no successful cursor. -/
private theorem cursorForward_fail (input : String) {Alpha : Type} (message : String) :
    CursorForward input (fail message : Parser Alpha) :=
  cursorRel_fail input (rel := fun start stop => start.byteIdx ≤ stop.byteIdx) message

/-- Reading a hexadecimal digit preserves the relation of its successful consumed cursor. -/
private theorem hexDigit_cursorRel (input : String) {rel : String.Pos.Raw → String.Pos.Raw → Prop}
    (refl : ∀ cursor, rel cursor cursor) (trans : ∀ {p q r}, rel p q → rel q r → rel p r)
    (consumeRel : CursorRel input rel consume) : CursorRel input rel hexDigit := by
  delta hexDigit
  apply cursorRel_bind input (rel := rel) trans consumeRel
  intro scalar
  repeat' first
    | apply cursorRel_if (rel := rel)
    | apply cursorRel_pure input (rel := rel) refl
    | apply cursorRel_fail (rel := rel)

/-- Checking an already constructed scalar leaves the input cursor unchanged on success. -/
private theorem checkedCharacter_cursorRel (input : String)
    {rel : String.Pos.Raw → String.Pos.Raw → Prop} (refl : ∀ cursor, rel cursor cursor) (value : Nat) :
    CursorRel input rel (checkedCharacter value) := by
  delta checkedCharacter
  dsimp only
  by_cases valid : (UInt32.ofNat value).isValidChar
  · rw [dite_eq_left valid]
    apply cursorRel_pure input (rel := rel) refl
  · rw [dite_eq_right valid]
    apply cursorRel_fail (rel := rel)

/-- A successful surrogate pair retains the related cursor after its original consumed suffix. -/
private theorem surrogatePair_cursorRel (input : String) {rel : String.Pos.Raw → String.Pos.Raw → Prop}
    (refl : ∀ cursor, rel cursor cursor) (trans : ∀ {p q r}, rel p q → rel q r → rel p r)
    (consumeRel : CursorRel input rel consume) (leading : Nat) :
    CursorRel input rel (surrogatePair leading) := by
  delta surrogatePair
  apply cursorRel_bind input (rel := rel) trans consumeRel
  intro slash
  apply cursorRel_if (rel := rel)
  · exact cursorRel_fail_bind input (rel := rel) "" _
  · apply cursorRel_bind input (rel := rel) trans consumeRel
    intro escape
    apply cursorRel_if (rel := rel)
    · exact cursorRel_fail_bind input (rel := rel) "" _
    · apply cursorRel_bind input (rel := rel) trans consumeRel
      intro leadingDigit
      apply cursorRel_if (rel := rel)
      · exact cursorRel_fail_bind input (rel := rel) "" _
      · apply cursorRel_bind input (rel := rel) trans (hexDigit_cursorRel input (rel := rel) refl trans consumeRel)
        intro second
        apply cursorRel_bind input (rel := rel) trans (hexDigit_cursorRel input (rel := rel) refl trans consumeRel)
        intro third
        apply cursorRel_bind input (rel := rel) trans (hexDigit_cursorRel input (rel := rel) refl trans consumeRel)
        intro fourth
        apply cursorRel_if (rel := rel)
        · exact cursorRel_fail_bind input (rel := rel) "" _
        · apply checkedCharacter_cursorRel input (rel := rel) refl

/-- A failed surrogate attempt restores its exact local starting cursor. -/
private theorem surrogateFallback_cursorRel (input : String)
    {rel : String.Pos.Raw → String.Pos.Raw → Prop}
    (refl : ∀ cursor, rel cursor cursor) (trans : ∀ {p q r}, rel p q → rel q r → rel p r)
    (consumeRel : CursorRel input rel consume) (leading : Nat) :
    CursorRel input rel (fun input position =>
      match surrogatePair leading input position with
      | .ok retained => .ok retained
      | .error _ => .ok ('\ufffd', position)) := by
  intro start stop actual result
  dsimp only at result
  cases performed : surrogatePair leading input start with
  | ok retained =>
    rw [performed] at result
    exact surrogatePair_cursorRel input (rel := rel) refl trans consumeRel leading (performed.trans result)
  | error error =>
    rw [performed] at result
    cases result
    exact refl _

/-- A successful escape composes the relation of its original scalar consumes, including rollback. -/
private theorem escapedCharacter_cursorRel (input : String)
    {rel : String.Pos.Raw → String.Pos.Raw → Prop}
    (refl : ∀ cursor, rel cursor cursor) (trans : ∀ {p q r}, rel p q → rel q r → rel p r)
    (consumeRel : CursorRel input rel consume) : CursorRel input rel escapedCharacter := by
  have hexRel : CursorRel input rel hexDigit := hexDigit_cursorRel input refl trans consumeRel
  delta escapedCharacter
  repeat' first
    | apply cursorRel_bind input (rel := rel) trans consumeRel; intro scalar
    | apply cursorRel_bind input (rel := rel) trans hexRel; intro digit
    | apply cursorRel_if (rel := rel)
    | apply cursorRel_pure input (rel := rel) refl
    | apply cursorRel_fail (rel := rel)
    | apply checkedCharacter_cursorRel input (rel := rel) refl
    | apply surrogateFallback_cursorRel input (rel := rel) refl trans consumeRel

/-- A successful escape preserves or advances its original cursor, including after rollback. -/
private theorem escapedCharacter_cursorForward (input : String) :
    CursorForward input escapedCharacter :=
  escapedCharacter_cursorRel input (rel := fun start stop => start.byteIdx ≤ stop.byteIdx)
    (fun _ => Nat.le_refl _) Nat.le_trans
    (fun result => Nat.le_of_lt (consume_cursor_lt input result))

/-- A successful consume retains the next valid boundary of the same original string. -/
private theorem consume_cursorValid (input : String) :
    CursorValid input consume :=
  cursorRel_consume input (cursorValid_laws input)

/-- A successful escape retains a valid boundary after any original surrogate rollback. -/
private theorem escapedCharacter_cursorValid (input : String) :
    CursorValid input escapedCharacter :=
  escapedCharacter_cursorRel input (rel := fun start stop => start.IsValid input → stop.IsValid input)
    (fun _ valid => valid)
    (fun first next valid => next (first valid)) (consume_cursorValid input)

/-- A successful string contents scan advances beyond its original byte cursor.

The original span and escape decoder retain the cursor into the same input,
including its post-escape rollback point. A complete string consumes its
closing quote. -/
private theorem stringContents_scan_cursor_lt (input : String)
    (fuel : Nat) (retained : String) (position : String.Pos.Raw)
    {decoded : String} {stop : String.Pos.Raw}
    (result : stringContents.scan input fuel retained position = .ok (decoded, stop)) :
    position.byteIdx < stop.byteIdx := by
  induction fuel generalizing retained position with
  | zero =>
    change Except.error (position, "unexpected end of input") = Except.ok (decoded, stop) at result
    cases result
  | succ fuel ih =>
    let span := stringSpanEnd input position
    have spanForward : position.byteIdx ≤ span.byteIdx :=
      stringSpanEnd_scan_cursor_le input (remainingBytes input position) position
    rw [stringContents_scan_succ] at result
    change (if String.Pos.Raw.atEnd input span then
      Except.error (span, "unexpected end of input")
    else
      let character := (String.Pos.Raw.get input span).toNat
      let after := String.Pos.Raw.next input span
      let kept := append retained (String.Pos.Raw.extract input position span)
      if character == 34 then Except.ok (kept, after)
      else if character == 92 then
        match escapedCharacter input after with
        | .error error => Except.error error
        | .ok (scalar, cursor) => stringContents.scan input fuel (String.append kept (String.ofList [scalar])) cursor
      else Except.error (after, "unexpected character in string")) = .ok (decoded, stop) at result
    cases ended : String.Pos.Raw.atEnd input span with
    | true =>
      rw [ended] at result
      change Except.error (span, "unexpected end of input") = Except.ok (decoded, stop) at result
      cases result
    | false =>
      rw [ended] at result
      let after := String.Pos.Raw.next input span
      have pastSpan : position.byteIdx < after.byteIdx :=
        Nat.lt_of_le_of_lt spanForward (rawNext_byteIdx_lt input span)
      let character := (String.Pos.Raw.get input span).toNat
      let kept := append retained (String.Pos.Raw.extract input position span)
      change (if character == 34 then Except.ok (kept, after)
        else if character == 92 then
          match escapedCharacter input after with
          | .error error => Except.error error
          | .ok (scalar, cursor) => stringContents.scan input fuel (String.append kept (String.ofList [scalar])) cursor
        else Except.error (after, "unexpected character in string")) = .ok (decoded, stop) at result
      split at result
      · have cursor := congrArg (fun retained : ParseResult String =>
          match retained with
          | .error (cursor, _) => cursor
          | .ok (_, cursor) => cursor) result
        change after = stop at cursor
        exact cursor ▸ pastSpan
      · split at result
        · cases escape : escapedCharacter input after with
          | error error =>
            rw [escape] at result
            cases result
          | ok value =>
            cases value with
            | mk scalar cursor =>
              rw [escape] at result
              have escapeForward := escapedCharacter_cursorForward input escape
              have pastEscape := Nat.lt_of_lt_of_le pastSpan escapeForward
              exact Nat.lt_trans pastEscape (ih (String.append kept (String.ofList [scalar])) cursor result)
        · cases result

/-- Sequencing forwards the exact first error or runs the continuation at the returned cursor. -/
private theorem bind_at {Alpha Beta : Type} (action : Parser Alpha) (next : Alpha → Parser Beta)
    (input : String) (position : String.Pos.Raw) :
    (action >>= next) input position =
      match action input position with
      | .error error => .error error
      | .ok (value, cursor) => next value input cursor :=
  rfl

/-- The successor array worker runs one value before consuming its original separator. -/
private theorem arrayContents_succ (fuel : Nat) (retained : Array Json) (input : String)
    (position : String.Pos.Raw) :
    arrayContents (fuel + 1) retained input position =
      (do
        let entry ← value fuel
        let retained := retained.push entry
        let separator := (← consume).toNat
        if separator == 93 then
          whitespace
          return retained
        else if separator == 44 then
          whitespace
          arrayContents fuel retained
        else fail "unexpected character in array") input position :=
  rfl

/-- The array step preserves its complete result when both predecessor calls do. -/
private theorem arrayContents_stable_step (input : String)
    (fuel extra : Nat) (retained : Array Json) (position : String.Pos.Raw)
    (enough : 2 * remainingBytes input position + 2 ≤ fuel + 1)
    (valueStable : ∀ cursor, 2 * remainingBytes input cursor + 1 ≤ fuel →
      value fuel input cursor = value (fuel + extra) input cursor)
    (valueForward : CursorForward input (value fuel))
    (arrayStable : ∀ aggregate cursor, 2 * remainingBytes input cursor + 2 ≤ fuel →
      arrayContents fuel aggregate input cursor = arrayContents (fuel + extra) aggregate input cursor) :
    arrayContents (fuel + 1) retained input position =
      arrayContents (fuel + extra + 1) retained input position := by
  rw [arrayContents_succ, arrayContents_succ, bind_at, bind_at]
  rw [← valueStable position (contents_value_rank input (Nat.le_refl _) enough)]
  cases child : value fuel input position with
  | error error => rfl
  | ok result =>
    cases result with
    | mk entry cursor =>
      dsimp only
      rw [bind_at, bind_at]
      cases separator : consume input cursor with
      | error error => rfl
      | ok result =>
        cases result with
        | mk character after =>
          dsimp only
          split
          · rfl
          · split
            · rw [bind_at, bind_at]
              cases spaces : whitespace input after with
              | error error => rfl
              | ok stopped =>
                cases stopped with
                | mk marker stop =>
                  cases marker
                  exact arrayStable (retained.push entry) stop
                    (contents_sibling_rank input (valueForward child)
                      separator spaces enough)
            · rfl

/-- Successful string contents preserve the cursor order for the original input. -/
private theorem stringContents_cursorForward (input : String)
    (retained : String) : CursorForward input (stringContents retained) := by
  intro start stop actual observed
  exact Nat.le_of_lt
    (stringContents_scan_cursor_lt input (remainingBytes input start) retained start observed)

/-- The array step composes the cursor relation through its child and separator. -/
private theorem arrayContents_cursorRel_step (input : String)
    {rel : String.Pos.Raw → String.Pos.Raw → Prop} (laws : CursorLaws input rel)
    (fuel : Nat) (retained : Array Json)
    (valueRel : CursorRel input rel (value fuel))
    (arrayRel : ∀ aggregate, CursorRel input rel (arrayContents fuel aggregate)) :
    CursorRel input rel (arrayContents (fuel + 1) retained) := by
  intro position stop parsed result
  rw [arrayContents_succ] at result
  have whitespaceRel : CursorRel input rel whitespace := cursorRel_whitespace input laws
  refine (cursorRel_bind input (rel := rel) (@laws.trans) valueRel ?_) result
  intro entry
  apply cursorRel_bind input (rel := rel) (@laws.trans) (cursorRel_consume input laws)
  intro separator
  apply cursorRel_if input (rel := rel)
  · exact cursorRel_bind input (rel := rel) (@laws.trans) whitespaceRel
      (fun _ => cursorRel_pure input (rel := rel) laws.refl (retained.push entry))
  · apply cursorRel_if input (rel := rel)
    · exact cursorRel_bind input (rel := rel) (@laws.trans) whitespaceRel (fun _ => arrayRel (retained.push entry))
    · exact cursorRel_fail input (rel := rel) _

/-- The array step preserves cursor ordering through the exact retained children. -/
private theorem arrayContents_forward_step (input : String)
    (fuel : Nat) (retained : Array Json)
    (valueForward : CursorForward input (value fuel))
    (arrayForward : ∀ aggregate, CursorForward input (arrayContents fuel aggregate)) :
    CursorForward input (arrayContents (fuel + 1) retained) :=
  arrayContents_cursorRel_step input (cursorForward_laws input) fuel retained
    valueForward arrayForward

/-- A successful lookahead leaves the original input cursor unchanged. -/
private theorem lookahead_cursor_eq (input : String) (predicate : Char → Bool) (description : String)
    {start stop : String.Pos.Raw}
    (result : lookahead predicate description input start = .ok ((), stop)) :
    stop = start := by
  unfold lookahead at result
  rw [bind_at] at result
  cases ended : String.Pos.Raw.atEnd input start with
  | true =>
    have failure : peek input start = .error (start, "unexpected end of input") := by
      unfold peek
      rw [ended]
      rfl
    rw [failure] at result
    cases result
  | false =>
    have observed : peek input start = .ok (String.Pos.Raw.get input start, start) := by
      unfold peek
      rw [ended]
      rfl
    rw [observed] at result
    dsimp only at result
    split at result
    · change Except.ok ((), start) = Except.ok ((), stop) at result
      cases result
      rfl
    · change Except.error (start, append "expected " description) = Except.ok ((), stop) at result
      cases result

/-- End-of-input observation leaves the cursor in place. -/
private theorem isEof_cursorRel (input : String) {rel : String.Pos.Raw → String.Pos.Raw → Prop}
    (laws : CursorLaws input rel) : CursorRel input rel isEof := by
  intro start stop value result
  change Except.ok (String.Pos.Raw.atEnd input start, start) = Except.ok (value, stop) at result
  cases result
  exact laws.refl _

/-- A successful peek reports a scalar at its unchanged original cursor. -/
private theorem peek_cursor_eq (input : String) {start stop : String.Pos.Raw} {scalar : Char}
    (result : peek input start = .ok (scalar, stop)) :
    stop = start := by
  unfold peek at result
  cases ended : String.Pos.Raw.atEnd input start with
  | true =>
    rw [ended] at result
    change Except.error (start, "unexpected end of input") = Except.ok (scalar, stop) at result
    cases result
  | false =>
    rw [ended] at result
    change Except.ok (String.Pos.Raw.get input start, start) = Except.ok (scalar, stop) at result
    cases result
    rfl

/-- A successful peek preserves the relation at its unchanged cursor. -/
private theorem peek_cursorRel (input : String) {rel : String.Pos.Raw → String.Pos.Raw → Prop}
    (laws : CursorLaws input rel) : CursorRel input rel peek := by
  intro start stop scalar result
  cases peek_cursor_eq input result
  exact laws.refl _

/-- Predicate lookahead keeps its original cursor whenever it succeeds. -/
private theorem lookahead_cursorRel (input : String) {rel : String.Pos.Raw → String.Pos.Raw → Prop}
    (laws : CursorLaws input rel) (predicate : Char → Bool)
    (description : String) : CursorRel input rel (lookahead predicate description) := by
  intro start stop value result
  cases value
  have same := lookahead_cursor_eq input predicate description result
  cases same
  exact laws.refl _

/-- Success in the decimal digit scan composes the original cursor relation.

Each consumed digit advances through the original skip and decrements the
retained scan fuel. Success in every other branch leaves that cursor in place. -/
private theorem digits_scan_cursorRel (input : String)
    {rel : String.Pos.Raw → String.Pos.Raw → Prop} (laws : CursorLaws input rel)
    (fuel magnitude count : Nat) : CursorRel input rel (digits.scan fuel magnitude count) := by
  induction fuel generalizing magnitude count with
  | zero => exact cursorRel_pure input (rel := rel) laws.refl (magnitude, count)
  | succ fuel ih =>
    apply cursorRel_bind input (rel := rel) (@laws.trans) (isEof_cursorRel input laws)
    intro ended
    apply cursorRel_if input (rel := rel)
    · exact cursorRel_pure input (rel := rel) laws.refl _
    · apply cursorRel_bind input (rel := rel) (@laws.trans) (peek_cursorRel input laws)
      intro character
      apply cursorRel_if input (rel := rel)
      · exact cursorRel_bind input (rel := rel) (@laws.trans) (cursorRel_skip input laws) (fun _ => ih _ _)
      · exact cursorRel_pure input (rel := rel) laws.refl _

/-- The decimal scan relates cursors at its original remaining-byte budget. -/
private theorem digits_cursorRel (input : String)
    {rel : String.Pos.Raw → String.Pos.Raw → Prop} (laws : CursorLaws input rel)
    (magnitude count : Nat) : CursorRel input rel (digits magnitude count) := by
  intro start stop value result
  exact digits_scan_cursorRel input laws (remainingBytes input start) magnitude count result

/-- Successful required digits preserve the relation after the original lookahead. -/
private theorem requiredDigits_cursorRel (input : String)
    {rel : String.Pos.Raw → String.Pos.Raw → Prop} (laws : CursorLaws input rel)
    (minimum : Nat) (description : String) :
    CursorRel input rel (requiredDigits minimum description) := by
  delta requiredDigits
  exact cursorRel_bind input (rel := rel) (@laws.trans) (lookahead_cursorRel input laws _ _)
    (fun _ => digits_cursorRel input laws 0 0)

/-- A successful JSON number composes the relation along its original cursor operations.

Both sign branches, the optional fraction and the optional exponent use the
same successful skip and digit contracts. Bounds and arithmetic change only
the parsed number or error while preserving the original cursor relation. -/
private theorem number_cursorRel (input : String)
    {rel : String.Pos.Raw → String.Pos.Raw → Prop} (laws : CursorLaws input rel) :
    CursorRel input rel number := by
  unfold number
  repeat' first
    | exact @peek_cursorRel input rel laws
    | exact @isEof_cursorRel input rel laws
    | exact @cursorRel_skip input rel laws
    | exact @requiredDigits_cursorRel input rel laws _ _
    | exact @cursorRel_pure input (rel := rel) laws.refl _ _
    | exact @cursorRel_fail input (rel := rel) _ _
    | apply cursorRel_bind input (rel := rel) (@laws.trans)
      case' nextRel => rintro ⟨_, _⟩
    | refine @cursorRel_if input (rel := rel) _ _ _ _ _ ?_ ?_

/-- A successful JSON number preserves its original cursor ordering. -/
private theorem number_cursorForward (input : String) :
    CursorForward input number :=
  number_cursorRel input (cursorForward_laws input)

/-- A successful key and colon prefix advances to the cursor of its original child call.

The two lookahead checks preserve their cursors. The key, delimiters and JSON
whitespace advance within the same original input. -/
private theorem object_key_prefix_cursor_lt (input : String)
    {start quote keyStart keyEnd colon colonSeen afterColon child : String.Pos.Raw} {key : String}
    (keyCheck : lookahead (fun character => character.toNat == 34) "\"" input start = .ok ((), quote))
    (keyOpen : skip input quote = .ok ((), keyStart))
    (keyRead : stringContents "" input keyStart = .ok (key, keyEnd))
    (beforeColon : whitespace input keyEnd = .ok ((), colon))
    (colonCheck : lookahead (fun character => character.toNat == 58) ":" input colon = .ok ((), colonSeen))
    (colonOpen : skip input colonSeen = .ok ((), afterColon))
    (childSpaces : whitespace input afterColon = .ok ((), child)) :
    start.byteIdx < child.byteIdx := by
  have quoteSame := lookahead_cursor_eq input _ _ keyCheck
  have colonSame := lookahead_cursor_eq input _ _ colonCheck
  obtain ⟨_, consumedQuote⟩ := skip_consumes input keyOpen
  obtain ⟨_, consumedColon⟩ := skip_consumes input colonOpen
  have pastQuote := consume_cursor_lt input (quoteSame ▸ consumedQuote)
  have pastKey := stringContents_scan_cursor_lt input
    (remainingBytes input keyStart) "" keyStart keyRead
  have pastKeySpaces := whitespace_scan_cursor_le input
    (remainingBytes input keyEnd) keyEnd colon beforeColon
  have pastColon := consume_cursor_lt input (colonSame ▸ consumedColon)
  have pastColonSpaces := whitespace_scan_cursor_le input
    (remainingBytes input afterColon) afterColon child childSpaces
  exact Nat.lt_of_lt_of_le (Nat.lt_trans
    (Nat.lt_of_lt_of_le (Nat.lt_trans pastQuote pastKey) pastKeySpaces) pastColon) pastColonSpaces

/-- The successor object worker preserves the original key, value and sibling operations. -/
private theorem objectContents_succ (fuel : Nat) (retained : List (String × Json)) (input : String)
    (position : String.Pos.Raw) :
    objectContents (fuel + 1) retained input position =
      (do
        lookahead (fun character => character.toNat == 34) "\""
        skip
        let key ← stringContents ""
        whitespace
        lookahead (fun character => character.toNat == 58) ":"
        skip
        whitespace
        let entry ← value fuel
        let separator := (← consume).toNat
        if separator == 125 then
          whitespace
          return insertField key entry retained
        else if separator == 44 then
          whitespace
          objectContents fuel (insertField key entry retained)
        else fail "unexpected character in object") input position :=
  rfl

/-- Bind results agree when both continuations agree at the original success. -/
private theorem bind_agrees_at {Alpha Beta : Type} (input : String) (start : String.Pos.Raw)
    {action : Parser Alpha} {left right : Alpha → Parser Beta}
    (continuations : ∀ {actual stop}, action input start = .ok (actual, stop) →
      left actual input stop = right actual input stop) :
    (action >>= left) input start = (action >>= right) input start := by
  rw [bind_at, bind_at]
  cases observed : action input start with
  | error error => rfl
  | ok result =>
    cases result with
    | mk actual stop => exact continuations observed

/-- The object step composes the cursor relation through its key, child and separator. -/
private theorem objectContents_cursorRel_step (input : String)
    {rel : String.Pos.Raw → String.Pos.Raw → Prop} (laws : CursorLaws input rel)
    (stringRel : CursorRel input rel (stringContents ""))
    (fuel : Nat) (retained : List (String × Json))
    (valueRel : CursorRel input rel (value fuel))
    (objectRel : ∀ aggregate, CursorRel input rel (objectContents fuel aggregate)) :
    CursorRel input rel (objectContents (fuel + 1) retained) := by
  intro position stop parsed result
  rw [objectContents_succ] at result
  have whitespaceRel : CursorRel input rel whitespace := cursorRel_whitespace input laws
  refine (cursorRel_bind input (rel := rel) (@laws.trans) (lookahead_cursorRel input laws _ _) ?_) result
  intro _
  apply cursorRel_bind input (rel := rel) (@laws.trans) (cursorRel_skip input laws)
  intro _
  apply cursorRel_bind input (rel := rel) (@laws.trans) (stringRel)
  intro key
  apply cursorRel_bind input (rel := rel) (@laws.trans) whitespaceRel
  intro _
  apply cursorRel_bind input (rel := rel) (@laws.trans) (lookahead_cursorRel input laws _ _)
  intro _
  apply cursorRel_bind input (rel := rel) (@laws.trans) (cursorRel_skip input laws)
  intro _
  apply cursorRel_bind input (rel := rel) (@laws.trans) whitespaceRel
  intro _
  apply cursorRel_bind input (rel := rel) (@laws.trans) valueRel
  intro entry
  apply cursorRel_bind input (rel := rel) (@laws.trans) (cursorRel_consume input laws)
  intro separator
  apply cursorRel_if input (rel := rel)
  · exact cursorRel_bind input (rel := rel) (@laws.trans) whitespaceRel
      (fun _ => cursorRel_pure input (rel := rel) laws.refl (insertField key entry retained))
  · apply cursorRel_if input (rel := rel)
    · exact cursorRel_bind input (rel := rel) (@laws.trans) whitespaceRel
        (fun _ => objectRel (insertField key entry retained))
    · exact cursorRel_fail input (rel := rel) _

/-- The object step preserves cursor ordering through the exact retained children. -/
private theorem objectContents_forward_step (input : String)
    (fuel : Nat) (retained : List (String × Json))
    (valueForward : CursorForward input (value fuel))
    (objectForward : ∀ aggregate, CursorForward input (objectContents fuel aggregate)) :
    CursorForward input (objectContents (fuel + 1) retained) :=
  objectContents_cursorRel_step input (cursorForward_laws input)
    (stringContents_cursorForward input "") fuel retained valueForward objectForward

/-- The object step preserves its complete result when both predecessor calls do. -/
private theorem objectContents_stable_step (input : String)
    (fuel extra : Nat) (retained : List (String × Json)) (position : String.Pos.Raw)
    (enough : 2 * remainingBytes input position + 2 ≤ fuel + 1)
    (valueStable : ∀ cursor, 2 * remainingBytes input cursor + 1 ≤ fuel →
      value fuel input cursor = value (fuel + extra) input cursor)
    (valueForward : CursorForward input (value fuel))
    (objectStable : ∀ aggregate cursor, 2 * remainingBytes input cursor + 2 ≤ fuel →
      objectContents fuel aggregate input cursor = objectContents (fuel + extra) aggregate input cursor) :
    objectContents (fuel + 1) retained input position =
      objectContents (fuel + extra + 1) retained input position := by
  rw [objectContents_succ, objectContents_succ]
  apply bind_agrees_at
  intro marker quote keyCheck
  cases marker
  apply bind_agrees_at
  intro marker keyStart keyOpen
  cases marker
  apply bind_agrees_at
  intro key keyEnd keyRead
  apply bind_agrees_at
  intro marker colon beforeColon
  cases marker
  apply bind_agrees_at
  intro marker colonSeen colonCheck
  cases marker
  apply bind_agrees_at
  intro marker afterColon colonOpen
  cases marker
  apply bind_agrees_at
  intro marker child childSpaces
  cases marker
  have childForward := Nat.le_of_lt (object_key_prefix_cursor_lt input keyCheck keyOpen
    keyRead beforeColon colonCheck colonOpen childSpaces)
  rw [bind_at, bind_at, ← valueStable child (contents_value_rank input childForward enough)]
  cases parsed : value fuel input child with
  | error error => rfl
  | ok result =>
    cases result with
    | mk entry cursor =>
      dsimp only
      apply bind_agrees_at
      intro separator after consumed
      split
      · rfl
      · split
        · apply bind_agrees_at
          intro marker stop spaces
          cases marker
          exact objectStable (insertField key entry retained) stop
            (contents_sibling_rank input
              (Nat.le_trans childForward (valueForward parsed)) consumed spaces enough)
        · rfl

/-- The successor value parser follows the original dispatch and uses predecessor fuel for contents. -/
private theorem value_succ (fuel : Nat) (input : String) (position : String.Pos.Raw) :
    value (fuel + 1) input position =
      ((do
        let character := (← peek).toNat
        if character == 91 then
          skip
          whitespace
          if (← peek).toNat == 93 then
            skip
            whitespace
            return .arr (Array.mkEmpty 0)
          else
            return .arr (← arrayContents fuel (Array.mkEmpty 4))
        else if character == 123 then
          skip
          whitespace
          if (← peek).toNat == 125 then
            skip
            whitespace
            return .obj []
          else
            return .obj (← objectContents fuel [])
        else if character == 34 then
          skip
          let text ← stringContents ""
          whitespace
          return .str text
        else if character == 102 then
          keyword [102, 97, 108, 115, 101] "false"
          whitespace
          return .bool false
        else if character == 116 then
          keyword [116, 114, 117, 101] "true"
          whitespace
          return .bool true
        else if character == 110 then
          keyword [110, 117, 108, 108] "null"
          whitespace
          return .null
        else if character == 45 || (48 ≤ character && character ≤ 57) then
          let scalar ← number
          whitespace
          return .num scalar
        else fail "unexpected input") : Parser Json) input position :=
  Eq.refl _

/-- A value step retains its complete result when the two predecessor contents parsers do. -/
private theorem value_stable_step (input : String)
    (fuel extra : Nat) (position : String.Pos.Raw)
    (enough : 2 * remainingBytes input position + 1 ≤ fuel + 1)
    (arrayStable : ∀ aggregate cursor, 2 * remainingBytes input cursor + 2 ≤ fuel →
      arrayContents fuel aggregate input cursor = arrayContents (fuel + extra) aggregate input cursor)
    (objectStable : ∀ aggregate cursor, 2 * remainingBytes input cursor + 2 ≤ fuel →
      objectContents fuel aggregate input cursor = objectContents (fuel + extra) aggregate input cursor) :
    value (fuel + 1) input position = value (fuel + extra + 1) input position := by
  have containerStable {Contents : Type} (close : Nat) (empty : Json)
      (wrap : Contents → Json) (left right : Parser Contents)
      (contentsStable : ∀ cursor, 2 * remainingBytes input cursor + 2 ≤ fuel →
        left input cursor = right input cursor) :
      ((do
        skip
        whitespace
        if (← peek).toNat == close then
          skip
          whitespace
          return empty
        else return wrap (← left)) : Parser Json) input position =
      ((do
        skip
        whitespace
        if (← peek).toNat == close then
          skip
          whitespace
          return empty
        else return wrap (← right)) : Parser Json) input position := by
    apply bind_agrees_at
    intro marker after opening
    cases marker
    apply bind_agrees_at
    intro marker cursor spaces
    cases marker
    apply bind_agrees_at
    intro ending read observed
    cases peek_cursor_eq input observed
    split
    · rfl
    · rw [bind_at, bind_at, contentsStable cursor (value_contents_rank input
        opening spaces enough)]
  rw [value_succ, value_succ]
  apply bind_agrees_at
  intro character peeked observed
  cases peek_cursor_eq input observed
  split
  · exact containerStable 93 (.arr (Array.mkEmpty 0)) Json.arr _ _ (arrayStable (Array.mkEmpty 4))
  · split
    · exact containerStable 125 (.obj []) Json.obj _ _ (objectStable [])
    · rfl

/-- The keyword scanner checks one original scalar before scanning the remaining list. -/
private theorem keyword_loop_cons (text input : String) (origin position : String.Pos.Raw)
    (character : Nat) (rest : List Nat) :
    keyword.loop text input origin (character :: rest) position =
      (if String.Pos.Raw.atEnd input position then .error (origin, append "expected: " text)
       else if (String.Pos.Raw.get input position).toNat == character then
         keyword.loop text input origin rest (String.Pos.Raw.next input position)
       else .error (origin, append "expected: " text)) :=
  Eq.refl _

/-- A keyword prefix matches the original scalar observations and exact successor cursors. -/
private def KeywordMatches (input : String) :
    List Nat → String.Pos.Raw → String.Pos.Raw → Prop
  | [], start, stop => stop = start
  | character :: rest, start, stop =>
    String.Pos.Raw.atEnd input start = false ∧
      ((String.Pos.Raw.get input start).toNat == character) = true ∧
      KeywordMatches input rest (String.Pos.Raw.next input start) stop

/-- Rejection identifies the first unaccepted observation after the exact matched prefix. -/
private abbrev KeywordRejected (input : String) (characters : List Nat) (start : String.Pos.Raw) : Prop :=
  ∃ (matched : List Nat) (expected : Nat) (rest : List Nat) (cursor : String.Pos.Raw),
    characters = matched ++ expected :: rest ∧ KeywordMatches input matched start cursor ∧
      (String.Pos.Raw.atEnd input cursor = true ∨
        (String.Pos.Raw.atEnd input cursor = false ∧
          ((String.Pos.Raw.get input cursor).toNat == expected) = false))

/-- The original keyword result includes either the matched cursor or the restored cursor and diagnostic. -/
private abbrev KeywordResult (input text : String) (origin : String.Pos.Raw)
    (characters : List Nat) (start : String.Pos.Raw) : ParseResult Unit → Prop
  | .ok (_, stop) => KeywordMatches input characters start stop
  | .error (restored, message) =>
    restored = origin ∧ message = append "expected: " text ∧ KeywordRejected input characters start

/-- Matching a prefix advances the original worker to its exact residual call. -/
private theorem keyword_loop_after_matches (text input : String) (origin : String.Pos.Raw)
    (matched pending : List Nat) {start cursor : String.Pos.Raw}
    (observed : KeywordMatches input matched start cursor) :
    keyword.loop text input origin (matched ++ pending) start = keyword.loop text input origin pending cursor := by
  induction matched generalizing start with
  | nil =>
    change cursor = start at observed
    cases observed
    rfl
  | cons character rest ih =>
    obtain ⟨ended, compared, next⟩ := observed
    change keyword.loop text input origin (character :: (rest ++ pending)) start =
      keyword.loop text input origin pending cursor
    rw [keyword_loop_cons, ended, ite_eq_right Bool.false_ne_true, compared]
    exact ih next

/-- The keyword worker records the complete match or earliest rejected original observation. -/
private theorem keyword_loop_observations (text input : String) (origin : String.Pos.Raw)
    (characters : List Nat) (start : String.Pos.Raw) :
    KeywordResult input text origin characters start (keyword.loop text input origin characters start) := by
  induction characters generalizing start with
  | nil =>
    rfl
  | cons character rest ih =>
    rw [keyword_loop_cons]
    cases ended : String.Pos.Raw.atEnd input start with
    | true =>
      exact ⟨rfl, rfl, [], character, rest, start, rfl, rfl, Or.inl ended⟩
    | false =>
      rw [ite_eq_right Bool.false_ne_true]
      cases compared : ((String.Pos.Raw.get input start).toNat == character) with
      | false =>
        rw [ite_eq_right Bool.false_ne_true]
        exact ⟨rfl, rfl, [], character, rest, start, rfl, rfl, Or.inr ⟨ended, compared⟩⟩
      | true =>
        let next := String.Pos.Raw.next input start
        change KeywordResult input text origin (character :: rest) start
          (keyword.loop text input origin rest next)
        have retained := ih next
        cases result : keyword.loop text input origin rest next with
        | error failure =>
          cases failure with
          | mk restored message =>
            rw [result] at retained
            obtain ⟨sameCursor, sameMessage, matched, expected, pending, cursor, whole, matchedRead, rejected⟩ :=
              retained
            exact ⟨sameCursor, sameMessage, character :: matched, expected, pending, cursor,
              congrArg (List.cons character) whole, ⟨ended, compared, matchedRead⟩, rejected⟩
        | ok pair =>
          cases pair with
          | mk marker stop =>
            rw [result] at retained
            exact ⟨ended, compared, retained⟩

/-- Original keyword results are exactly the complete match or restored earliest rejection. -/
private theorem keyword_loop_result (text input : String) (origin : String.Pos.Raw)
    (characters : List Nat) (start : String.Pos.Raw) (result : ParseResult Unit) :
    keyword.loop text input origin characters start = result ↔
      KeywordResult input text origin characters start result := by
  constructor
  · intro same
    exact same ▸ keyword_loop_observations text input origin characters start
  · intro evidence
    cases result with
    | ok result =>
      cases result with
      | mk marker stop =>
        cases marker
        have finished := keyword_loop_after_matches text input origin characters [] evidence
        rw [List.append_nil] at finished
        exact finished
    | error failure =>
      cases failure with
      | mk restored message =>
        obtain ⟨sameCursor, sameMessage, matched, expected, pending, cursor, whole, matchedRead, rejected⟩ :=
          evidence
        cases sameCursor
        cases sameMessage
        rw [whole, keyword_loop_after_matches text input origin matched (expected :: pending) matchedRead,
          keyword_loop_cons]
        cases rejected with
        | inl ended =>
          rw [ended]
          rfl
        | inr unequal =>
          rw [unequal.1, ite_eq_right Bool.false_ne_true, unequal.2]
          rfl

/-- The parser's original keyword entry uses its input cursor as the rollback cursor. -/
private theorem keyword_result (text input : String) (characters : List Nat)
    (start : String.Pos.Raw) (result : ParseResult Unit) :
    keyword characters text input start = result ↔ KeywordResult input text start characters start result :=
  keyword_loop_result text input start characters start result

/-- The original keyword diagnostic retains the exact prefix and original expected text bytes. -/
private theorem keyword_error_bytes (text : String) :
    (append "expected: " text).toByteArray =
      ("expected: " : String).toByteArray ++ text.toByteArray :=
  rfl

/-- Successful matches compose the original cursor relation once per expected scalar. -/
private theorem keywordMatches_cursorRel (input : String)
    {rel : String.Pos.Raw → String.Pos.Raw → Prop} (laws : CursorLaws input rel)
    (characters : List Nat) {start stop : String.Pos.Raw}
    (observed : KeywordMatches input characters start stop) :
    rel start stop := by
  induction characters generalizing start with
  | nil =>
    change stop = start at observed
    cases observed
    exact laws.refl _
  | cons character rest ih =>
    obtain ⟨ended, _, next⟩ := observed
    exact laws.trans (laws.next start ended) (ih next)

/-- The keyword's successful prefix has exactly its ASCII scalar count in bytes. -/
private theorem keywordMatches_ascii_bytes (input : String)
    (characters : List Nat) {start stop : String.Pos.Raw}
    (ascii : ∀ {character}, character ∈ characters → character < 0x80)
    (observed : KeywordMatches input characters start stop) :
    stop.byteIdx = start.byteIdx + characters.length := by
  induction characters generalizing start with
  | nil =>
    change stop = start at observed
    cases observed
    rfl
  | cons character rest ih =>
    obtain ⟨_, compared, next⟩ := observed
    have scalar : (String.Pos.Raw.get input start).toNat = character := of_decide_eq_true compared
    have first := rawNext_ascii input start (scalar.symm ▸ ascii (.head _))
    have remaining := ih (fun retained => ascii (.tail character retained)) next
    rw [remaining, first]
    exact (Nat.add_assoc _ _ _).trans (congrArg (fun n => start.byteIdx + n) (Nat.add_comm _ _))

/-- A matched nonfallback ASCII keyword scalar is the original indexed byte and consumes it once. -/
private theorem keyword_ascii_step (input : String) (position : String.Pos.Raw) (character : Nat)
    (ended : String.Pos.Raw.atEnd input position = false)
    (compared : ((String.Pos.Raw.get input position).toNat == character) = true)
    (ascii : character < 128) (nonfallback : character ≠ 65) :
    ∃ inside : position.byteIdx < input.toByteArray.size,
      input.toByteArray[position.byteIdx].toNat = character ∧
        (String.Pos.Raw.next input position).byteIdx = position.byteIdx + 1 := by
  have inside : position.byteIdx < input.toByteArray.size := (atEnd_false_iff input position).mp ended
  have matched : (String.Pos.Raw.get input position).toNat = character := of_decide_eq_true compared
  obtain ⟨same, next⟩ := ByteArray.UTF8.rawAsciiReadback inside
    (matched.symm ▸ ascii) (matched.symm ▸ nonfallback)
  exact ⟨inside, same.symm.trans matched, next⟩

/-- A successful original keyword consumes exactly one byte per expected ASCII character. -/
private theorem keyword_ascii_bytes (text input : String)
    (characters : List Nat) {start stop : String.Pos.Raw}
    (ascii : ∀ {character}, character ∈ characters → character < 0x80)
    (observed : keyword characters text input start = .ok ((), stop)) :
    stop.byteIdx = start.byteIdx + characters.length :=
  keywordMatches_ascii_bytes input characters ascii
    ((keyword_result text input characters start (.ok ((), stop))).mp observed)

/-- Successful keyword scanning follows the original cursor across the retained list of scalars. -/
private theorem keyword_loop_cursorRel (input : String)
    {rel : String.Pos.Raw → String.Pos.Raw → Prop} (laws : CursorLaws input rel)
    (text : String) (origin : String.Pos.Raw) (characters : List Nat) (position stop : String.Pos.Raw)
    (result : keyword.loop text input origin characters position = .ok ((), stop)) :
    rel position stop :=
  keywordMatches_cursorRel input laws characters
    ((keyword_loop_result text input origin characters position (.ok ((), stop))).mp result)

/-- On success a keyword retains the cursor reached by the complete original scan. -/
private theorem keyword_cursorRel (input : String)
    {rel : String.Pos.Raw → String.Pos.Raw → Prop} (laws : CursorLaws input rel)
    (characters : List Nat) (text : String) :
    CursorRel input rel (keyword characters text) := by
  intro start stop marker result
  cases marker
  exact keyword_loop_cursorRel input laws text start characters start stop result

/-- A value step composes the cursor relation along each original successful branch. -/
private theorem value_cursorRel_step (input : String)
    {rel : String.Pos.Raw → String.Pos.Raw → Prop} (laws : CursorLaws input rel)
    (stringRel : CursorRel input rel (stringContents ""))
    (fuel : Nat) (numberRel : CursorRel input rel number)
    (arrayRel : ∀ aggregate, CursorRel input rel (arrayContents fuel aggregate))
    (objectRel : ∀ aggregate, CursorRel input rel (objectContents fuel aggregate)) :
    CursorRel input rel (value (fuel + 1)) := by
  have peekRel : CursorRel input rel peek := peek_cursorRel input laws
  have skipRel : CursorRel input rel skip := cursorRel_skip input laws
  have whitespaceRel : CursorRel input rel whitespace := cursorRel_whitespace input laws
  have containerRel {Contents : Type} (close : Nat) (empty : Json)
      (wrap : Contents → Json) {contents : Parser Contents}
      (forward : CursorRel input rel contents) :
      CursorRel input rel (do
        skip
        whitespace
        if (← peek).toNat == close then
          skip
          whitespace
          return empty
        else return wrap (← contents)) := by
    apply cursorRel_bind input (rel := rel) (@laws.trans) skipRel
    intro _
    apply cursorRel_bind input (rel := rel) (@laws.trans) whitespaceRel
    intro _
    apply cursorRel_bind input (rel := rel) (@laws.trans) peekRel
    intro _
    apply cursorRel_if input (rel := rel)
    · exact cursorRel_bind input (rel := rel) (@laws.trans) skipRel (fun _ =>
        cursorRel_bind input (rel := rel) (@laws.trans) whitespaceRel
          (fun _ => cursorRel_pure input (rel := rel) laws.refl empty))
    · exact cursorRel_bind input (rel := rel) (@laws.trans) forward
        (fun value => cursorRel_pure input (rel := rel) laws.refl (wrap value))
  have finishWith {Alpha : Type} {action : Parser Alpha} (forward : CursorRel input rel action)
      (wrap : Alpha → Json) :
      CursorRel input rel (do
        let result ← action
        whitespace
        return wrap result) :=
    cursorRel_bind input (rel := rel) (@laws.trans) forward
      (fun value => cursorRel_bind input (rel := rel) (@laws.trans) whitespaceRel
        (fun _ => cursorRel_pure input (rel := rel) laws.refl (wrap value)))
  intro position stop parsed result
  rw [value_succ] at result
  refine (cursorRel_bind input (rel := rel) (@laws.trans) peekRel ?_) result
  intro scalar
  apply cursorRel_if input (rel := rel)
  · exact containerRel 93 (.arr (Array.mkEmpty 0)) Json.arr (arrayRel (Array.mkEmpty 4))
  · apply cursorRel_if input (rel := rel)
    · exact containerRel 125 (.obj []) Json.obj (objectRel [])
    · apply cursorRel_if input (rel := rel)
      · exact cursorRel_bind input (rel := rel) (@laws.trans) skipRel (fun _ => finishWith stringRel Json.str)
      · apply cursorRel_if input (rel := rel)
        · exact finishWith (keyword_cursorRel input laws _ _) (fun _ => Json.bool false)
        · apply cursorRel_if input (rel := rel)
          · exact finishWith (keyword_cursorRel input laws _ _) (fun _ => Json.bool true)
          · apply cursorRel_if input (rel := rel)
            · exact finishWith (keyword_cursorRel input laws _ _) (fun _ => Json.null)
            · apply cursorRel_if input (rel := rel)
              · exact finishWith numberRel Json.num
              · exact cursorRel_fail input (rel := rel) _

/-- The value step preserves cursor ordering at each original grammar branch. -/
private theorem value_forward_step (input : String)
    (fuel : Nat) (numberForward : CursorForward input number)
    (arrayForward : ∀ aggregate, CursorForward input (arrayContents fuel aggregate))
    (objectForward : ∀ aggregate, CursorForward input (objectContents fuel aggregate)) :
    CursorForward input (value (fuel + 1)) :=
  value_cursorRel_step input (cursorForward_laws input)
    (stringContents_cursorForward input "") fuel numberForward arrayForward objectForward

/-- The three grammar workers preserve their success cursor and stabilize above their local bounds. -/
private structure GrammarFuel (input : String) (fuel : Nat) : Prop where
  /-- A retained value does not move the input cursor backwards. -/
  valueForward : CursorForward input (value fuel)
  /-- A value's full result is unchanged above the bound for its starting cursor. -/
  valueStable : ∀ extra position, 2 * remainingBytes input position + 1 ≤ fuel →
    value fuel input position = value (fuel + extra) input position
  /-- Retained array contents do not move the input cursor backwards. -/
  arrayForward : ∀ retained, CursorForward input (arrayContents fuel retained)
  /-- Array contents retain their full result and original accumulator above the contents bound. -/
  arrayStable : ∀ extra retained position, 2 * remainingBytes input position + 2 ≤ fuel →
    arrayContents fuel retained input position = arrayContents (fuel + extra) retained input position
  /-- Retained object contents do not move the input cursor backwards. -/
  objectForward : ∀ retained, CursorForward input (objectContents fuel retained)
  /-- Object contents retain their full result and original accumulator above the contents bound. -/
  objectStable : ∀ extra retained position, 2 * remainingBytes input position + 2 ≤ fuel →
    objectContents fuel retained input position = objectContents (fuel + extra) retained input position

/-- The original value and contents bounds suffice for all three grammar workers.

The induction follows the same immediate predecessor as the grammar. Success
retains the exact value and cursor. Failure retains the exact message and cursor. -/
private theorem grammarFuel (input : String)
    (fuel : Nat) : GrammarFuel input fuel := by
  induction fuel with
  | zero =>
    exact {
      valueForward := cursorForward_fail input "unexpected end of input"
      valueStable := fun _ _ enough => (Nat.not_succ_le_zero _ enough).elim
      arrayForward := fun _ => cursorForward_fail input "unexpected end of input"
      arrayStable := fun _ _ _ enough => (Nat.not_succ_le_zero _ enough).elim
      objectForward := fun _ => cursorForward_fail input "unexpected end of input"
      objectStable := fun _ _ _ enough => (Nat.not_succ_le_zero _ enough).elim }
  | succ fuel ih =>
    refine {
      valueForward := value_forward_step input fuel (number_cursorForward input)
        ih.arrayForward ih.objectForward
      valueStable := ?_
      arrayForward := fun retained => arrayContents_forward_step input fuel retained
        ih.valueForward ih.arrayForward
      arrayStable := ?_
      objectForward := fun retained => objectContents_forward_step input fuel retained
        ih.valueForward ih.objectForward
      objectStable := ?_ }
    · intro extra position enough
      have same : fuel.succ + extra = (fuel + extra).succ := Nat.succ_add fuel extra
      rw [same]
      exact value_stable_step input fuel extra position enough
        (ih.arrayStable extra) (ih.objectStable extra)
    · intro extra retained position enough
      have same : fuel.succ + extra = (fuel + extra).succ := Nat.succ_add fuel extra
      rw [same]
      exact arrayContents_stable_step input fuel extra retained position enough
        (ih.valueStable extra) ih.valueForward (ih.arrayStable extra)
    · intro extra retained position enough
      have same : fuel.succ + extra = (fuel + extra).succ := Nat.succ_add fuel extra
      rw [same]
      exact objectContents_stable_step input fuel extra retained position enough
        (ih.valueStable extra) ih.valueForward (ih.objectStable extra)

/-- Giving the original value entry extra fuel preserves its exact result. -/
private theorem value_originalFuel_stable (input : String)
    (position : String.Pos.Raw) (extra : Nat) :
    value (2 * remainingBytes input position + 1) input position =
      value (2 * remainingBytes input position + 1 + extra) input position :=
  (grammarFuel input (2 * remainingBytes input position + 1)).valueStable
    extra position (Nat.le_refl _)

/-- A span scan carries the original boundary witness through each successful cursor step. -/
private theorem stringSpanEnd_scan_valid (input : String)
    (fuel : Nat) (position : String.Pos.Raw) (valid : position.IsValid input) :
    (stringSpanEnd.scan input fuel position).IsValid input := by
  induction fuel generalizing position with
  | zero => exact valid
  | succ fuel ih =>
    cases ended : String.Pos.Raw.atEnd input position with
    | true =>
      rw [stringSpanEnd_scan_succ, ended]
      exact valid
    | false =>
      rw [stringSpanEnd_scan_succ, ended]
      let character := (String.Pos.Raw.get input position).toNat
      change (if character != 34 && character != 92 && 32 ≤ character && character ≤ 0x10ffff then
          stringSpanEnd.scan input fuel (String.Pos.Raw.next input position)
        else position).IsValid input
      split
      · exact ih _ (rawNext_valid input position valid ended)
      · exact valid

/-- The ordinary span keeps a valid boundary in the same original string. -/
private theorem stringSpanEnd_valid (input : String)
    (start : String.Pos.Raw) (valid : start.IsValid input) :
    (stringSpanEnd input start).IsValid input :=
  stringSpanEnd_scan_valid input (remainingBytes input start) start valid

/-- One original span returns the exact bytes between its starting and stopping cursors. -/
private theorem stringSpan_bytes (input : String) (start : String.Pos.Raw) (valid : start.IsValid input) :
    (String.Pos.Raw.extract input start (stringSpanEnd input start)).toByteArray =
      input.toByteArray.extract start.byteIdx (stringSpanEnd input start).byteIdx := by
  exact ByteArray.UTF8.rawExtractReadback input start (stringSpanEnd input start) valid
    (stringSpanEnd_valid input start valid)

/-- The original recursive string scan enters at the valid boundary returned by an escape.

The initial span and the backslash consume retain their original cursors. The
escape supplies the exact cursor for the predecessor-fuel scan, including when
it restores the local position after a failed surrogate attempt. -/
private theorem stringContents_escape_entry_valid (input : String)
    {start cursor : String.Pos.Raw} {scalar : Char} (valid : start.IsValid input)
    (ended : String.Pos.Raw.atEnd input (stringSpanEnd input start) = false)
    (escape : escapedCharacter input (String.Pos.Raw.next input (stringSpanEnd input start)) =
      .ok (scalar, cursor)) :
    cursor.IsValid input :=
  escapedCharacter_cursorValid input escape
    (rawNext_valid input _ (stringSpanEnd_valid input start valid) ended)

/-- A successful string scan retains a valid boundary in the same original input.

Each visited span starts at a valid cursor. The recursive escape branch uses
the exact cursor returned by the escape, and the closing quote advances the
valid span boundary once. -/
private theorem stringContents_scan_cursorValid (input : String)
    (fuel : Nat) (retained : String) (start : String.Pos.Raw) (valid : start.IsValid input)
    {decoded : String} {stop : String.Pos.Raw}
    (result : stringContents.scan input fuel retained start = .ok (decoded, stop)) :
    stop.IsValid input := by
  induction fuel generalizing retained start with
  | zero =>
    change Except.error (start, "unexpected end of input") = Except.ok (decoded, stop) at result
    cases result
  | succ fuel ih =>
    rw [stringContents_scan_succ] at result
    dsimp only at result
    cases ended : String.Pos.Raw.atEnd input (stringSpanEnd input start) with
    | true =>
      rw [ended] at result
      change Except.error (stringSpanEnd input start, "unexpected end of input") = _ at result
      cases result
    | false =>
      rw [ended, ite_eq_right Bool.false_ne_true] at result
      split at result
      · cases result
        exact rawNext_valid input _ (stringSpanEnd_valid input start valid) ended
      · split at result
        · cases escape : escapedCharacter input (String.Pos.Raw.next input (stringSpanEnd input start)) with
          | error error =>
            rw [escape] at result
            cases result
          | ok success =>
            cases success with
            | mk scalar cursor =>
              rw [escape] at result
              exact ih _ _ (stringContents_escape_entry_valid input valid ended escape) result
        · cases result

/-- A quoted string preserves a valid boundary at its original remaining-byte budget. -/
private theorem stringContents_cursorValid (input : String)
    (retained : String) : CursorValid input (stringContents retained) := by
  intro start stop decoded result valid
  exact stringContents_scan_cursorValid input (remainingBytes input start)
    retained start valid result

/-- Leading or later whitespace preserves the original valid boundary. -/
private theorem whitespace_cursorValid (input : String) :
    CursorValid input whitespace :=
  cursorRel_whitespace input (cursorValid_laws input)

/-- The original leading whitespace scan supplies a valid boundary at the entry to value parsing. -/
private theorem parse_value_entry_valid (input : String)
    {cursor : String.Pos.Raw} (observed : whitespace input ⟨0⟩ = .ok ((), cursor)) :
    cursor.IsValid input :=
  whitespace_cursorValid input observed String.Pos.Raw.isValid_zero

/-- Skipping a scalar retains the valid boundary of that exact successful consume. -/
private theorem skip_cursorValid (input : String) :
    CursorValid input skip :=
  cursorRel_skip input (cursorValid_laws input)

/-- The value branch's original quote skip supplies a valid string entry cursor. -/
private theorem value_string_entry_valid (input : String)
    {start quote entry : String.Pos.Raw} {character : Char} (valid : start.IsValid input)
    (observed : peek input start = .ok (character, quote))
    (opened : skip input quote = .ok ((), entry)) :
    entry.IsValid input := by
  cases peek_cursor_eq input observed
  exact skip_cursorValid input opened valid

/-- The object branch's original key quote skip supplies a valid string entry cursor. -/
private theorem object_key_string_entry_valid (input : String)
    {start quote entry : String.Pos.Raw} (valid : start.IsValid input)
    (observed : lookahead (fun character => character.toNat == 34) "\"" input start = .ok ((), quote))
    (opened : skip input quote = .ok ((), entry)) :
    entry.IsValid input := by
  cases lookahead_cursor_eq input _ _ observed
  exact skip_cursorValid input opened valid

/-- The original three grammar workers preserve a valid cursor on success. -/
private structure GrammarCursorValid (input : String) (fuel : Nat) : Prop where
  /-- Value parsing retains a valid boundary in the same original input. -/
  valueValid : CursorValid input (value fuel)
  /-- Array parsing retains a valid boundary with the supplied entries. -/
  arrayValid : ∀ retained, CursorValid input (arrayContents fuel retained)
  /-- Object parsing retains a valid boundary with the supplied fields. -/
  objectValid : ∀ retained, CursorValid input (objectContents fuel retained)

/-- The grammar's actual mutually fuelled workers preserve valid boundaries.

The shared predecessor of the three original operations supplies each value,
array and object handoff. A successful separator or whitespace scan supplies
its exact next input to the original continuation. -/
private theorem grammarCursorValid (input : String)
    (fuel : Nat) : GrammarCursorValid input fuel := by
  let laws := cursorValid_laws input
  have stringValid : CursorValid input (stringContents "") := stringContents_cursorValid input ""
  have numberValid : CursorValid input number := number_cursorRel input laws
  have stopped {Alpha : Type} : CursorValid input (fail "unexpected end of input" : Parser Alpha) :=
    cursorRel_fail input (rel := fun p q => p.IsValid input → q.IsValid input) "unexpected end of input"
  induction fuel with
  | zero =>
    exact {
      valueValid := stopped
      arrayValid := fun _ => stopped
      objectValid := fun _ => stopped }
  | succ fuel ih =>
    exact {
      valueValid := value_cursorRel_step input laws stringValid fuel numberValid ih.arrayValid ih.objectValid
      arrayValid := fun retained =>
        arrayContents_cursorRel_step input laws fuel retained ih.valueValid ih.arrayValid
      objectValid := fun retained =>
        objectContents_cursorRel_step input laws stringValid fuel retained ih.valueValid ih.objectValid }

/-- A value passes a valid cursor to its original array or object contents worker.

The original opening delimiter advances once. Whitespace supplies the exact
cursor for the closing-delimiter peek, which leaves that cursor in place. -/
private theorem value_contents_entry_valid (input : String)
    {start delimiter afterOpening read entry : String.Pos.Raw} {opening closing : Char}
    (valid : start.IsValid input)
    (dispatch : peek input start = .ok (opening, delimiter))
    (opened : skip input delimiter = .ok ((), afterOpening))
    (spaces : whitespace input afterOpening = .ok ((), read))
    (observed : peek input read = .ok (closing, entry)) :
    entry.IsValid input := by
  cases peek_cursor_eq input dispatch
  cases peek_cursor_eq input observed
  exact whitespace_cursorValid input spaces
    (skip_cursorValid input opened valid)

/-- The original key and colon prefix passes a valid boundary to its field's value parser. -/
private theorem object_value_entry_valid (input : String)
    {start quote keyStart keyEnd colon colonSeen afterColon entry : String.Pos.Raw} {key : String}
    (valid : start.IsValid input)
    (keyCheck : lookahead (fun character => character.toNat == 34) "\"" input start = .ok ((), quote))
    (keyOpen : skip input quote = .ok ((), keyStart))
    (keyRead : stringContents "" input keyStart = .ok (key, keyEnd))
    (beforeColon : whitespace input keyEnd = .ok ((), colon))
    (colonCheck : lookahead (fun character => character.toNat == 58) ":" input colon = .ok ((), colonSeen))
    (colonOpen : skip input colonSeen = .ok ((), afterColon))
    (childSpaces : whitespace input afterColon = .ok ((), entry)) :
    entry.IsValid input := by
  have keyBoundary := object_key_string_entry_valid input valid keyCheck keyOpen
  have keyStop := stringContents_cursorValid input "" keyRead keyBoundary
  have colonBoundary := whitespace_cursorValid input beforeColon keyStop
  cases lookahead_cursor_eq input _ _ colonCheck
  exact whitespace_cursorValid input childSpaces
    (skip_cursorValid input colonOpen colonBoundary)

/-- Both contents workers pass a valid cursor to an original sibling continuation.

The successful child supplies the retained separator start. A successful
separator consume and whitespace scan supply the exact recursive cursor. -/
private theorem contents_sibling_entry_valid (input : String)
    (fuel : Nat) {start beforeSeparator afterSeparator entry : String.Pos.Raw}
    {child : Json} {separator : Char} (valid : start.IsValid input)
    (parsed : value fuel input start = .ok (child, beforeSeparator))
    (consumed : consume input beforeSeparator = .ok (separator, afterSeparator))
    (spaces : whitespace input afterSeparator = .ok ((), entry)) :
    entry.IsValid input :=
  whitespace_cursorValid input spaces
    (consume_cursorValid input consumed
      ((grammarCursorValid input fuel).valueValid parsed valid))

/-- The original value call after leading whitespace preserves the supplied zero-start boundary. -/
private theorem parse_value_success_valid (input : String)
    {start stop : String.Pos.Raw} {result : Json}
    (spaces : whitespace input ⟨0⟩ = .ok ((), start))
    (observed : value (2 * remainingBytes input start + 1) input start = .ok (result, stop)) :
    stop.IsValid input :=
  (grammarCursorValid input (2 * remainingBytes input start + 1)).valueValid observed
    (parse_value_entry_valid input spaces)

/-- Appending the escaped scalar retains every original byte and adds its UTF-8 encoding. -/
private theorem appendEscapedScalar_bytes (retained : String) (scalar : Char) :
    (String.append retained (String.ofList [scalar])).toByteArray =
      retained.toByteArray ++ (String.utf8EncodeChar scalar).toByteArray := by
  change retained.toByteArray ++ [scalar].utf8Encode =
    retained.toByteArray ++ (String.utf8EncodeChar scalar).toByteArray
  exact congrArg (fun bytes => retained.toByteArray ++ bytes) List.utf8Encode_singleton

/-- A hexadecimal digit reads the exact value and cursor of its original consume.

An unsuccessful consume propagates its complete failure. A consumed non-digit
returns the hexadecimal error at that consumed character's successor. -/
private theorem hexDigit_result (input : String) (start : String.Pos.Raw) :
    hexDigit input start =
      match consume input start with
      | .error error => .error error
      | .ok (character, stop) =>
        let value := character.toNat
        if 48 ≤ value && value ≤ 57 then .ok (value - 48, stop)
        else if 97 ≤ value && value ≤ 102 then .ok (value - 97 + 10, stop)
        else if 65 ≤ value && value ≤ 70 then .ok (value - 65 + 10, stop)
        else .error (stop, "invalid hex character") := by
  delta hexDigit
  rw [bind_at]
  cases consume input start with
  | error failure => rfl
  | ok result =>
    cases result with
    | mk character stop =>
      dsimp only
      let value := character.toNat
      by_cases numeric : (decide (48 ≤ value) && decide (value ≤ 57)) = true
      · (repeat' rw [ite_eq_left numeric]); rfl
      · repeat' rw [ite_eq_right numeric]
        by_cases lower : (decide (97 ≤ value) && decide (value ≤ 102)) = true
        · (repeat' rw [ite_eq_left lower]); rfl
        · repeat' rw [ite_eq_right lower]
          by_cases upper : (decide (65 ≤ value) && decide (value ≤ 70)) = true
          · (repeat' rw [ite_eq_left upper]); rfl
          · (repeat' rw [ite_eq_right upper]); rfl

/-- A true conjunction retains its true final test. -/
private theorem hexDigit_upper_test {left right : Bool} (observed : (left && right) = true) :
    right = true := by
  cases left
  · cases observed
  · exact observed

/-- A successful hexadecimal result is one of the original sixteen digit values. -/
private theorem hexDigit_value_lt (input : String) {start stop : String.Pos.Raw} {digit : Nat}
    (observed : hexDigit input start = .ok (digit, stop)) : digit < 16 := by
  rw [hexDigit_result] at observed
  cases read : consume input start with
  | error error =>
    rw [read] at observed
    cases observed
  | ok result =>
    cases result with
    | mk character cursor =>
      rw [read] at observed
      dsimp only at observed
      split at observed
      · rename_i numeric
        have upper : character.toNat ≤ 57 :=
          of_decide_eq_true (hexDigit_upper_test numeric)
        cases observed
        exact Nat.lt_of_le_of_lt (Nat.sub_le_sub_right upper 48) (by decide)
      · split at observed
        · rename_i lowerCase
          have upper : character.toNat ≤ 102 :=
            of_decide_eq_true (hexDigit_upper_test lowerCase)
          cases observed
          exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.sub_le_sub_right upper 97) 10)
            (by decide)
        · split at observed
          · rename_i upperCase
            have upper : character.toNat ≤ 70 :=
              of_decide_eq_true (hexDigit_upper_test upperCase)
            cases observed
            exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.sub_le_sub_right upper 65) 10)
              (by decide)
          · cases observed

/-- Three bounded hexadecimal digits fit within the original twelve-bit polynomial. -/
private theorem hexTriple_value_lt {second third fourth : Nat}
    (secondBound : second < 16) (thirdBound : third < 16) (fourthBound : fourth < 16) :
    second * 256 + third * 16 + fourth < 0x1000 := by
  have secondTerm := Nat.mul_le_mul_right 256 (Nat.le_of_lt_succ secondBound)
  have thirdTerm := Nat.mul_le_mul_right 16 (Nat.le_of_lt_succ thirdBound)
  exact Nat.lt_of_le_of_lt
    (Nat.add_le_add (Nat.add_le_add secondTerm thirdTerm) (Nat.le_of_lt_succ fourthBound))
    (by decide)

/-- Four bounded hexadecimal digits fit within the original sixteen-bit polynomial. -/
private theorem hexQuad_value_lt {first second third fourth : Nat}
    (firstBound : first < 16) (secondBound : second < 16) (thirdBound : third < 16)
    (fourthBound : fourth < 16) :
    first * 4096 + second * 256 + third * 16 + fourth < 0x10000 := by
  have firstTerm := Nat.mul_le_mul_right 4096 (Nat.le_of_lt_succ firstBound)
  have remaining := Nat.le_of_lt_succ (hexTriple_value_lt secondBound thirdBound fourthBound)
  rw [Nat.add_assoc (first * 4096) (second * 256), Nat.add_assoc (first * 4096)]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add firstTerm remaining) (by decide)

/-- The scalar check returns the exact original character or supplied failure.

The original UInt32 constructor and its checked proof field are retained.
Both outcomes keep the input cursor because the scalar check consumes nothing. -/
private theorem checkedCharacter_result (value : Nat) (message : String) (input : String)
    (position : String.Pos.Raw) :
    checkedCharacter value message input position =
      if valid : (UInt32.ofNat value).isValidChar then
        .ok (⟨UInt32.ofNat value, valid⟩, position)
      else .error (position, message) := by
  delta checkedCharacter
  by_cases valid : (UInt32.ofNat value).isValidChar
  · (repeat' rw [dite_eq_left valid]); rfl
  · (repeat' rw [dite_eq_right valid]); rfl

/-- A representable input to the checked scalar constructor has exact natural readback.

Failure is precisely the original Unicode-scalar predicate's rejection and
preserves the supplied diagnostic and cursor. -/
private theorem checkedCharacter_bounded_readback (value : Nat) (message : String) (input : String)
    (position : String.Pos.Raw) (bounded : value < 4294967296) :
    (match checkedCharacter value message input position with
     | .ok (character, stop) => Except.ok (character.toNat, stop)
     | .error error => Except.error error) =
      if value.isValidChar then .ok (value, position) else .error (position, message) := by
  have code : (UInt32.ofNat value).toNat = value := by
    change value % 4294967296 = value
    exact Nat.mod_eq_of_lt bounded
  have guard : (UInt32.ofNat value).isValidChar ↔ value.isValidChar := by
    change (UInt32.ofNat value).toNat.isValidChar ↔ value.isValidChar
    rw [code]
  rw [checkedCharacter_result]
  by_cases valid : value.isValidChar
  · rw [ite_eq_left valid, dite_eq_left (guard.mpr valid)]
    exact congrArg (fun scalar => Except.ok (scalar, position)) code
  · rw [ite_eq_right valid, dite_eq_right (fun actual => valid (guard.mp actual))]

/-- A leading code in the high-surrogate range and a low-surrogate suffix give a supplementary scalar.

Both original offsets are at most 1023. The resulting natural value lies
between U+10000 and U+10FFFF, inclusive. -/
private theorem surrogatePair_value_range {leading trailing : Nat}
    (leadingBound : leading < 0xdc00) (trailingBound : trailing < 0x1000) :
    let value := (leading - 0xd800) * 0x400 + (trailing - 0xc00) + 0x10000
    0x10000 ≤ value ∧ value < 0x110000 := by
  refine ⟨Nat.le_add_left _ _, ?_⟩
  have leadingOffset : leading - 0xd800 ≤ 0x3ff :=
    Nat.sub_le_sub_right (Nat.le_of_lt_succ leadingBound) 0xd800
  have trailingOffset : trailing - 0xc00 ≤ 0x3ff :=
    Nat.sub_le_sub_right (Nat.le_of_lt_succ trailingBound) 0xc00
  have offset := Nat.add_le_add (Nat.mul_le_mul_right 0x400 leadingOffset) trailingOffset
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right offset 0x10000) (by decide)

/-- The surrogate attempt observes exactly its original three prefix and three digit calls.

A consume or digit error propagates unchanged. A rejected prefix or suffix uses
the empty diagnostic at the cursor reached by that check. An accepted suffix
passes the original arithmetic result and cursor to the checked constructor. -/
private theorem surrogatePair_result (leading : Nat) (input : String) (start : String.Pos.Raw) :
    surrogatePair leading input start =
      match consume input start with
      | .error error => .error error
      | .ok (slash, slashEnd) =>
        if slash.toNat != 92 then .error (slashEnd, "") else
          match consume input slashEnd with
          | .error error => .error error
          | .ok (code, codeEnd) =>
            if code.toNat != 117 then .error (codeEnd, "") else
              match consume input codeEnd with
              | .error error => .error error
              | .ok (first, firstEnd) =>
                if first.toNat != 100 && first.toNat != 68 then .error (firstEnd, "") else
                  match hexDigit input firstEnd with
                  | .error error => .error error
                  | .ok (second, secondEnd) =>
                    match hexDigit input secondEnd with
                    | .error error => .error error
                    | .ok (third, thirdEnd) =>
                      match hexDigit input thirdEnd with
                      | .error error => .error error
                      | .ok (fourth, fourthEnd) =>
                        let trailing := second * 256 + third * 16 + fourth
                        if trailing < 0xc00 then .error (fourthEnd, "") else
                          checkedCharacter
                            ((leading - 0xd800) * 0x400 + (trailing - 0xc00) + 0x10000) "" input fourthEnd := by
  delta surrogatePair
  rw [bind_at]
  cases consume input start with
  | error failure => rfl
  | ok read =>
    cases read with
    | mk slash slashEnd =>
      dsimp only
      by_cases wrong : (slash.toNat != 92) = true
      · (repeat' rw [ite_eq_left wrong]); rfl
      · repeat' rw [ite_eq_right wrong]
        rw [bind_at]
        cases consume input slashEnd with
        | error failure => rfl
        | ok read =>
          cases read with
          | mk code codeEnd =>
            dsimp only
            by_cases wrong : (code.toNat != 117) = true
            · (repeat' rw [ite_eq_left wrong]); rfl
            · repeat' rw [ite_eq_right wrong]
              rw [bind_at]
              cases consume input codeEnd with
              | error failure => rfl
              | ok read =>
                cases read with
                | mk first firstEnd =>
                  dsimp only
                  by_cases wrong : (first.toNat != 100 && first.toNat != 68) = true
                  · (repeat' rw [ite_eq_left wrong]); rfl
                  · repeat' rw [ite_eq_right wrong]
                    rw [bind_at]
                    cases hexDigit input firstEnd with
                    | error failure => rfl
                    | ok read =>
                      cases read with
                      | mk second secondEnd =>
                        dsimp only
                        rw [bind_at]
                        cases hexDigit input secondEnd with
                        | error failure => rfl
                        | ok read =>
                          cases read with
                          | mk third thirdEnd =>
                            dsimp only
                            rw [bind_at]
                            cases hexDigit input thirdEnd with
                            | error failure => rfl
                            | ok read =>
                              cases read with
                              | mk fourth fourthEnd =>
                                dsimp only
                                by_cases below : second * 256 + third * 16 + fourth < 0xc00
                                · (repeat' rw [ite_eq_left below]); rfl
                                · repeat' rw [ite_eq_right below]

/-- The accepted surrogate prefix and three digit reads fix the exact suffix branch.

A low-surrogate suffix gives a valid supplementary scalar in the original
checked-carrier result. A numeric suffix below the low-surrogate range fails at
the fourth digit's cursor. -/
private theorem surrogatePair_suffix_readback (leading : Nat) (input : String)
    (leadingBound : leading < 0xdc00)
    {start slashEnd codeEnd firstEnd secondEnd thirdEnd fourthEnd : String.Pos.Raw}
    {first : Char} {second third fourth : Nat}
    (slashRead : consume input start = .ok ('\\', slashEnd))
    (codeRead : consume input slashEnd = .ok ('u', codeEnd))
    (firstRead : consume input codeEnd = .ok (first, firstEnd))
    (firstAccepted : first.toNat = 100 ∨ first.toNat = 68)
    (secondRead : hexDigit input firstEnd = .ok (second, secondEnd))
    (thirdRead : hexDigit input secondEnd = .ok (third, thirdEnd))
    (fourthRead : hexDigit input thirdEnd = .ok (fourth, fourthEnd)) :
    let trailing := second * 256 + third * 16 + fourth
    let value := (leading - 0xd800) * 0x400 + (trailing - 0xc00) + 0x10000
    trailing < 0x1000 ∧
    (match surrogatePair leading input start with
     | .ok (character, stop) => Except.ok (character.toNat, stop)
     | .error error => Except.error error) =
      if trailing < 0xc00 then .error (fourthEnd, "") else .ok (value, fourthEnd) := by
  intro trailing value
  have trailingBound := hexTriple_value_lt (hexDigit_value_lt input secondRead)
    (hexDigit_value_lt input thirdRead) (hexDigit_value_lt input fourthRead)
  refine ⟨trailingBound, ?_⟩
  have firstOk : ¬ (first.toNat != 100 && first.toNat != 68) = true := by
    cases firstAccepted with
    | inl lower => rw [lower]; decide
    | inr upper => rw [upper]; decide
  rw [surrogatePair_result, slashRead]
  dsimp only
  rw [ite_eq_right (show ¬ (('\\' : Char).toNat != 92) = true by decide), codeRead]
  dsimp only
  rw [ite_eq_right (show ¬ (('u' : Char).toNat != 117) = true by decide), firstRead]
  dsimp only
  rw [ite_eq_right firstOk, secondRead]
  dsimp only
  rw [thirdRead]
  dsimp only
  rw [fourthRead]
  dsimp only
  change (match (if trailing < 0xc00 then .error (fourthEnd, "") else
        checkedCharacter value "" input fourthEnd) with
      | .ok (character, stop) => Except.ok (character.toNat, stop)
      | .error error => Except.error error) =
    if trailing < 0xc00 then .error (fourthEnd, "") else .ok (value, fourthEnd)
  by_cases below : trailing < 0xc00
  · rw [ite_eq_left below, ite_eq_left below]
  · rw [ite_eq_right below, ite_eq_right below]
    obtain ⟨lower, upper⟩ := surrogatePair_value_range leadingBound trailingBound
    have valid : value.isValidChar :=
      Or.inr ⟨Nat.lt_of_lt_of_le (by decide) lower, upper⟩
    rw [checkedCharacter_bounded_readback value "" input fourthEnd
      (Nat.lt_trans upper (by decide)), ite_eq_left valid]

/-- Exhausted input propagates the original escape-code consume error. -/
private theorem escapedCharacter_consume_error (input : String) (start : String.Pos.Raw)
    (failure : String.Pos.Raw × String) (observed : consume input start = .error failure) :
    escapedCharacter input start = .error failure := by
  delta escapedCharacter
  rw [bind_at, observed]

/-- A consumed non-Unicode escape code selects the exact literal or illegal-code error.

Every literal retains the post-consume cursor. An unknown code retains that same
cursor in the original illegality diagnostic. -/
private theorem escapedCharacter_literal_result (input : String)
    {start stop : String.Pos.Raw} {character : Char}
    (observed : consume input start = .ok (character, stop))
    (nonUnicode : (character.toNat == 117) = false) :
    escapedCharacter input start =
      let value := character.toNat
      if value == 92 then .ok ('\\', stop)
      else if value == 34 then .ok ('"', stop)
      else if value == 47 then .ok ('/', stop)
      else if value == 98 then .ok ('\x08', stop)
      else if value == 102 then .ok ('\x0c', stop)
      else if value == 110 then .ok ('\n', stop)
      else if value == 114 then .ok ('\x0d', stop)
      else if value == 116 then .ok ('\t', stop)
      else .error (stop, "illegal \\u escape") := by
  delta escapedCharacter
  rw [bind_at, observed]
  dsimp only
  let value := character.toNat
  have noUnicode : ¬ (value == 117) = true :=
    fun same => Bool.false_ne_true (nonUnicode.symm.trans same)
  by_cases slash : (value == 92) = true
  · (repeat' rw [ite_eq_left slash]); rfl
  · repeat' rw [ite_eq_right slash]
    by_cases quote : (value == 34) = true
    · (repeat' rw [ite_eq_left quote]); rfl
    · repeat' rw [ite_eq_right quote]
      by_cases forwardSlash : (value == 47) = true
      · (repeat' rw [ite_eq_left forwardSlash]); rfl
      · repeat' rw [ite_eq_right forwardSlash]
        by_cases backspace : (value == 98) = true
        · (repeat' rw [ite_eq_left backspace]); rfl
        · repeat' rw [ite_eq_right backspace]
          by_cases formFeed : (value == 102) = true
          · (repeat' rw [ite_eq_left formFeed]); rfl
          · repeat' rw [ite_eq_right formFeed]
            by_cases lineFeed : (value == 110) = true
            · (repeat' rw [ite_eq_left lineFeed]); rfl
            · repeat' rw [ite_eq_right lineFeed]
              by_cases carriageReturn : (value == 114) = true
              · (repeat' rw [ite_eq_left carriageReturn]); rfl
              · repeat' rw [ite_eq_right carriageReturn]
                by_cases tab : (value == 116) = true
                · (repeat' rw [ite_eq_left tab]); rfl
                · repeat' rw [ite_eq_right tab]
                  (repeat' rw [ite_eq_right noUnicode]); rfl

/-- A consumed Unicode escape code follows the original four individual reads.

The first failed read propagates its actual cursor and diagnostic. Four
successes use the exact polynomial, original scalar check, or surrogate
choice at the fourth read's returned cursor. -/
private theorem escapedCharacter_unicode_result (input : String)
    {start code : String.Pos.Raw} {character : Char}
    (codeRead : consume input start = .ok (character, code)) (unicode : (character.toNat == 117) = true) :
    escapedCharacter input start =
      match hexDigit input code with
      | .error error => .error error
      | .ok (first, firstEnd) =>
        match hexDigit input firstEnd with
        | .error error => .error error
        | .ok (second, secondEnd) =>
          match hexDigit input secondEnd with
          | .error error => .error error
          | .ok (third, thirdEnd) =>
            match hexDigit input thirdEnd with
            | .error error => .error error
            | .ok (fourth, saved) =>
              let scalar := first * 4096 + second * 256 + third * 16 + fourth
              if scalar < 0xd800 then checkedCharacter scalar "" input saved
              else if scalar < 0xe000 then
                if scalar < 0xdc00 then
                  match surrogatePair scalar input saved with
                  | .ok result => .ok result
                  | .error _ => .ok ('\ufffd', saved)
                else .ok ('\ufffd', saved)
              else checkedCharacter scalar "" input saved := by
  have actualCode : character.toNat = 117 := of_decide_eq_true unicode
  delta escapedCharacter
  rw [bind_at, codeRead]
  dsimp only
  rw [actualCode]
  rw [ite_eq_right (show ¬ ((117 : Nat) == 92) = true by decide),
    ite_eq_right (show ¬ ((117 : Nat) == 34) = true by decide),
    ite_eq_right (show ¬ ((117 : Nat) == 47) = true by decide),
    ite_eq_right (show ¬ ((117 : Nat) == 98) = true by decide),
    ite_eq_right (show ¬ ((117 : Nat) == 102) = true by decide),
    ite_eq_right (show ¬ ((117 : Nat) == 110) = true by decide),
    ite_eq_right (show ¬ ((117 : Nat) == 114) = true by decide),
    ite_eq_right (show ¬ ((117 : Nat) == 116) = true by decide),
    ite_eq_left (show ((117 : Nat) == 117) = true by decide)]
  rw [bind_at]
  cases hexDigit input code with
  | error failure => rfl
  | ok result =>
    cases result with
    | mk first firstEnd =>
      dsimp only
      rw [bind_at]
      cases hexDigit input firstEnd with
      | error failure => rfl
      | ok result =>
        cases result with
        | mk second secondEnd =>
          dsimp only
          rw [bind_at]
          cases hexDigit input secondEnd with
          | error failure => rfl
          | ok result =>
            cases result with
            | mk third thirdEnd =>
              dsimp only
              rw [bind_at]
              cases hexDigit input thirdEnd with
              | error failure => rfl
              | ok result =>
                cases result with
                | mk fourth saved =>
                  dsimp only
                  let scalar := first * 4096 + second * 256 + third * 16 + fourth
                  by_cases small : scalar < 0xd800
                  · repeat' rw [ite_eq_left small]
                  · repeat' rw [ite_eq_right small]
                    by_cases surrogate : scalar < 0xe000
                    · repeat' rw [ite_eq_left surrogate]
                      by_cases leading : scalar < 0xdc00
                      · repeat' rw [ite_eq_left leading]
                      · (repeat' rw [ite_eq_right leading]); rfl
                    · repeat' rw [ite_eq_right surrogate]

/-- Four original hexadecimal reads select the exact Unicode escape result.

The retained polynomial stays below 65536. The original scalar check decides
non-surrogates. A lone low surrogate retains the last digit's cursor, and a
failed leading-surrogate attempt restores that same cursor. -/
private theorem escapedCharacter_unicode_quad_result (input : String)
    {start code firstEnd secondEnd thirdEnd saved : String.Pos.Raw}
    {first second third fourth : Nat}
    (codeRead : consume input start = .ok ('u', code))
    (firstRead : hexDigit input code = .ok (first, firstEnd))
    (secondRead : hexDigit input firstEnd = .ok (second, secondEnd))
    (thirdRead : hexDigit input secondEnd = .ok (third, thirdEnd))
    (fourthRead : hexDigit input thirdEnd = .ok (fourth, saved)) :
    let scalar := first * 4096 + second * 256 + third * 16 + fourth
    scalar < 0x10000 ∧
      escapedCharacter input start =
        if scalar < 0xd800 then checkedCharacter scalar "" input saved
        else if scalar < 0xe000 then
          if scalar < 0xdc00 then
            match surrogatePair scalar input saved with
            | .ok result => .ok result
            | .error _ => .ok ('\ufffd', saved)
          else .ok ('\ufffd', saved)
        else checkedCharacter scalar "" input saved := by
  intro scalar
  refine ⟨hexQuad_value_lt (hexDigit_value_lt input firstRead) (hexDigit_value_lt input secondRead)
    (hexDigit_value_lt input thirdRead) (hexDigit_value_lt input fourthRead), ?_⟩
  rw [escapedCharacter_unicode_result input codeRead (by decide), firstRead]
  dsimp only
  rw [secondRead]
  dsimp only
  rw [thirdRead]
  dsimp only
  rw [fourthRead]

/-- A leading surrogate uses the exact post-quad cursor for its pair attempt and rollback.

The original four digit results determine the leading scalar. A successful pair
returns its own character and cursor. A failed attempt returns U+FFFD at the saved
cursor from the fourth digit. -/
private theorem escapedCharacter_leading_surrogate (input : String)
    {start code firstEnd secondEnd thirdEnd saved : String.Pos.Raw}
    {first second third fourth : Nat}
    (codeRead : consume input start = .ok ('u', code))
    (firstRead : hexDigit input code = .ok (first, firstEnd))
    (secondRead : hexDigit input firstEnd = .ok (second, secondEnd))
    (thirdRead : hexDigit input secondEnd = .ok (third, thirdEnd))
    (fourthRead : hexDigit input thirdEnd = .ok (fourth, saved)) :
    let scalar := first * 4096 + second * 256 + third * 16 + fourth
    0xd800 ≤ scalar → scalar < 0xdc00 →
      escapedCharacter input start =
        match surrogatePair scalar input saved with
        | .ok result => .ok result
        | .error _ => .ok ('\ufffd', saved) := by
  intro scalar atLeast beforeLow
  have outcome := (escapedCharacter_unicode_quad_result input codeRead firstRead secondRead thirdRead fourthRead).2
  rw [outcome]
  have beforeScalars := Nat.lt_trans beforeLow (show 0xdc00 < 0xe000 by decide)
  rw [ite_eq_right (Nat.not_lt_of_ge atLeast), ite_eq_left beforeScalars, ite_eq_left beforeLow]

/-- Peek returns the original scalar and cursor, or the original end error. -/
private theorem peek_result (input : String) (position : String.Pos.Raw) :
    peek input position =
      if String.Pos.Raw.atEnd input position then .error (position, "unexpected end of input")
      else .ok (String.Pos.Raw.get input position, position) :=
  rfl

/-- Consume returns the original scalar and its successor, or the original end error. -/
private theorem consume_result (input : String) (position : String.Pos.Raw) :
    consume input position =
      if String.Pos.Raw.atEnd input position then .error (position, "unexpected end of input")
      else .ok (String.Pos.Raw.get input position, String.Pos.Raw.next input position) :=
  rfl

/-- Skipping a scalar exposes the original successor or the original end error. -/
private theorem skip_result (input : String) (position : String.Pos.Raw) :
    skip input position =
      if String.Pos.Raw.atEnd input position then .error (position, "unexpected end of input")
      else .ok ((), String.Pos.Raw.next input position) := by
  delta skip
  rw [bind_at, consume_result]
  cases ended : String.Pos.Raw.atEnd input position with
  | false => rfl
  | true => rfl

/-- A terminal opening quote retains the exact end position and missing-content error.

The original value branch consumes the quote before entering the contents
parser with zero remaining bytes. The failure carries the original successor
cursor. -/
private theorem value_terminal_quote_result (input : String) (fuel : Nat)
    (position : String.Pos.Raw) (ended : String.Pos.Raw.atEnd input position = false)
    (quote : (String.Pos.Raw.get input position).toNat = 34)
    (terminal : position.byteIdx + 1 = input.utf8ByteSize) :
    value (fuel + 1) input position =
      .error (String.Pos.Raw.next input position, "unexpected end of input") := by
  have ascii : (String.Pos.Raw.get input position).toNat < 0x80 :=
    quote.symm ▸ (show (34 : Nat) < 0x80 by decide)
  have nextAtEnd : (String.Pos.Raw.next input position).byteIdx = input.utf8ByteSize :=
    (rawNext_ascii input position ascii).trans terminal
  have emptyBudget : remainingBytes input (String.Pos.Raw.next input position) = 0 := by
    unfold remainingBytes
    rw [nextAtEnd, Nat.sub_self]
  have content : stringContents "" input (String.Pos.Raw.next input position) =
      .error (String.Pos.Raw.next input position, "unexpected end of input") := by
    unfold stringContents
    rw [emptyBudget]
    rfl
  have peeked : peek input position = .ok (String.Pos.Raw.get input position, position) := by
    rw [peek_result, ended]
    rfl
  have opened : skip input position = .ok ((), String.Pos.Raw.next input position) := by
    rw [skip_result, ended]
    rfl
  rw [value_succ, bind_at, peeked]
  dsimp only
  rw [quote]
  have array : ((34 : Nat) == 91) ≠ true := by decide
  have object : ((34 : Nat) == 123) ≠ true := by decide
  have quoted : ((34 : Nat) == 34) = true := by decide
  rw [ite_eq_right array, ite_eq_right object, ite_eq_left quoted, bind_at, opened]
  dsimp only
  rw [bind_at, content]

/-- A final opening quote reports the original byte end and missing-content message.

The successful leading whitespace scan retains the quote position. The original
value worker then consumes that scalar and returns its missing-content error. -/
private theorem parse_terminal_quote_result (input : String) (position : String.Pos.Raw)
    (spaces : whitespace input ⟨0⟩ = .ok ((), position))
    (ended : String.Pos.Raw.atEnd input position = false)
    (quote : (String.Pos.Raw.get input position).toNat = 34)
    (terminal : position.byteIdx + 1 = input.utf8ByteSize) :
    parse input =
      .error (append (append (append "offset "
        (String.ofList (Nat.toDigits 10 input.utf8ByteSize))) ": ") "unexpected end of input") := by
  have ascii : (String.Pos.Raw.get input position).toNat < 0x80 :=
    quote.symm ▸ (show (34 : Nat) < 0x80 by decide)
  have nextAtEnd : (String.Pos.Raw.next input position).byteIdx = input.utf8ByteSize :=
    (rawNext_ascii input position ascii).trans terminal
  have missing := value_terminal_quote_result input (2 * remainingBytes input position)
    position ended quote terminal
  unfold parse
  rw [bind_at, spaces]
  dsimp only
  rw [bind_at, missing]
  dsimp only
  rw [nextAtEnd]

/-- A leading whitespace stop at the input end retains the exact byte offset.

The first value uses one unit of fuel and forwards the original `peek` error.
The public parser formats the error at the unchanged whitespace stop. -/
private theorem parse_initial_eof_result (input : String) (position : String.Pos.Raw)
    (spaces : whitespace input ⟨0⟩ = .ok ((), position))
    (atEnd : position.byteIdx = input.utf8ByteSize) :
    parse input =
      .error (append (append (append "offset "
        (String.ofList (Nat.toDigits 10 input.utf8ByteSize))) ": ") "unexpected end of input") := by
  have ended : String.Pos.Raw.atEnd input position = true := by
    change decide (input.utf8ByteSize ≤ position.byteIdx) = true
    rw [atEnd]
    exact decide_eq_true (Nat.le_refl _)
  have remaining : remainingBytes input position = 0 := by
    unfold remainingBytes
    rw [atEnd, Nat.sub_self]
  have peeked : peek input position = .error (position, "unexpected end of input") := by
    rw [peek_result, ended]
    rfl
  have missing : value (2 * remainingBytes input position + 1) input position =
      .error (position, "unexpected end of input") := by
    rw [remaining, value_succ, bind_at, peeked]
  unfold parse
  rw [bind_at, spaces]
  dsimp only
  rw [bind_at, missing]
  dsimp only
  rw [atEnd]

/-- An exhausted decimal worker retains its exact magnitude, count, and cursor. -/
private theorem digits_scan_zero (magnitude count : Nat) (input : String)
    (position : String.Pos.Raw) :
    digits.scan 0 magnitude count input position = .ok ((magnitude, count), position) :=
  rfl

/-- A funded decimal worker consumes precisely its original leading decimal digit.

At the end or the first non-digit, it returns its retained magnitude and count
at the original cursor. Otherwise it appends the original digit value, counts
one digit, and uses the predecessor at the exact scalar successor. -/
private theorem digits_scan_succ (fuel magnitude count : Nat) (input : String)
    (position : String.Pos.Raw) :
    digits.scan (fuel + 1) magnitude count input position =
      if String.Pos.Raw.atEnd input position then .ok ((magnitude, count), position)
      else
        let code := (String.Pos.Raw.get input position).toNat
        if 48 ≤ code && code ≤ 57 then
          digits.scan fuel (10 * magnitude + (code - 48)) (count + 1) input
            (String.Pos.Raw.next input position)
        else .ok ((magnitude, count), position) := by
  change ((do
    if ← isEof then return (magnitude, count)
    else
      let code := (← peek).toNat
      if 48 ≤ code && code ≤ 57 then
        skip
        digits.scan fuel (10 * magnitude + (code - 48)) (count + 1)
      else return (magnitude, count)) : Parser (Nat × Nat)) input position = _
  rw [bind_at]
  delta isEof
  cases ended : String.Pos.Raw.atEnd input position with
  | true => rfl
  | false =>
    dsimp only
    repeat' rw [ite_eq_right (by decide : (false : Bool) ≠ true)]
    rw [bind_at, peek_result, ended, ite_eq_right (by decide : (false : Bool) ≠ true)]
    dsimp only
    let code := (String.Pos.Raw.get input position).toNat
    by_cases digit : (decide (48 ≤ code) && decide (code ≤ 57)) = true
    · repeat' rw [ite_eq_left digit]
      rw [bind_at, skip_result, ended]
      rfl
    · repeat' rw [ite_eq_right digit]
      rfl

/-- Required digits report the original initial lookahead result.

End of input has priority over the digit description. A non-end code outside
the requested range fails at the unconsumed cursor. An admitted code starts
the original zero-based worker at the same cursor with the remaining byte fuel. -/
private theorem requiredDigits_result (minimum : Nat) (description : String)
    (input : String) (position : String.Pos.Raw) :
    requiredDigits minimum description input position =
      if String.Pos.Raw.atEnd input position then .error (position, "unexpected end of input")
      else
        let code := (String.Pos.Raw.get input position).toNat
        if minimum ≤ code && code ≤ 57 then
          digits.scan (remainingBytes input position) 0 0 input position
        else .error (position, append "expected " description) := by
  delta requiredDigits
  rw [bind_at]
  delta lookahead
  rw [bind_at, peek_result]
  cases ended : String.Pos.Raw.atEnd input position with
  | true => rfl
  | false =>
    repeat' rw [ite_eq_right (by decide : (false : Bool) ≠ true)]
    dsimp only
    let code := (String.Pos.Raw.get input position).toNat
    by_cases digit : (decide (minimum ≤ code) && decide (code ≤ 57)) = true
    · repeat' rw [ite_eq_left digit]
      rfl
    · repeat' rw [ite_eq_right digit]
      rfl

/-- An accepted leading decimal digit uses the original successor and count one.

This applies to each number subgrammar's minimum, at least forty-eight. A
positive byte budget follows when the original non-end cursor is in range. -/
private theorem requiredDigits_first (minimum : Nat) (description : String) (input : String)
    (position : String.Pos.Raw) (minimumDigit : 48 ≤ minimum)
    (ended : String.Pos.Raw.atEnd input position = false)
    (lower : minimum ≤ (String.Pos.Raw.get input position).toNat)
    (upper : (String.Pos.Raw.get input position).toNat ≤ 57) :
    requiredDigits minimum description input position =
      digits.scan (remainingBytes input position - 1) ((String.Pos.Raw.get input position).toNat - 48) 1
        input (String.Pos.Raw.next input position) := by
  let code := (String.Pos.Raw.get input position).toNat
  have accepted : (decide (minimum ≤ code) && decide (code ≤ 57)) = true := by
    rw [decide_eq_true lower, decide_eq_true upper]
    rfl
  have digit : (decide (48 ≤ code) && decide (code ≤ 57)) = true := by
    rw [decide_eq_true (Nat.le_trans minimumDigit lower), decide_eq_true upper]
    rfl
  rw [requiredDigits_result, ended]
  change (if minimum ≤ code && code ≤ 57 then digits.scan (remainingBytes input position) 0 0 input position
      else .error (position, append "expected " description)) =
    digits.scan (remainingBytes input position - 1) (code - 48) 1 input (String.Pos.Raw.next input position)
  rw [ite_eq_left accepted]
  have positive : 0 < remainingBytes input position := Nat.sub_pos_of_lt ((atEnd_false_iff input position).mp ended)
  have successor : ∃ fuel, remainingBytes input position = fuel + 1 := by
    cases h : remainingBytes input position with
    | zero => exact (Nat.not_lt_zero 0 (h ▸ positive)).elim
    | succ fuel => exact ⟨fuel, rfl⟩
  obtain ⟨fuel, budget⟩ := successor
  rw [budget, digits_scan_succ, ended]
  change (if 48 ≤ code && code ≤ 57 then
      digits.scan fuel (10 * 0 + (code - 48)) (0 + 1) input (String.Pos.Raw.next input position)
    else .ok ((0, 0), position)) =
    digits.scan (fuel + 1 - 1) (code - 48) 1 input (String.Pos.Raw.next input position)
  rw [ite_eq_left digit, Nat.add_sub_cancel, Nat.mul_zero, Nat.zero_add]

/-- The decimal worker always returns the counted prefix within its supplied fuel.

The accumulated number is bounded by its original magnitude plus one scaled by
ten to the counted length. Early success retains the original first non-digit or
end cursor. No unsuccessful branch can arise within the worker's own guards. -/
private theorem digits_scan_readback (input : String) (fuel magnitude count : Nat)
    (position : String.Pos.Raw) :
    ∃ added output stop,
      digits.scan fuel magnitude count input position = .ok ((output, count + added), stop) ∧
      added ≤ fuel ∧ output < (magnitude + 1) * 10 ^ added ∧
      (added = fuel ∨ String.Pos.Raw.atEnd input stop = true ∨
        ¬ (48 ≤ (String.Pos.Raw.get input stop).toNat &&
          (String.Pos.Raw.get input stop).toNat ≤ 57) = true) := by
  induction fuel generalizing magnitude count position with
  | zero =>
    refine ⟨0, magnitude, position, digits_scan_zero magnitude count input position,
      Nat.le_refl _, ?_, Or.inl rfl⟩
    rw [Nat.pow_zero, Nat.mul_one]
    exact Nat.lt_succ_self _
  | succ fuel ih =>
    have unchangedBound : magnitude < (magnitude + 1) * 10 ^ 0 := by
      rw [Nat.pow_zero, Nat.mul_one]
      exact Nat.lt_succ_self _
    rw [digits_scan_succ]
    cases ended : String.Pos.Raw.atEnd input position with
    | true =>
      exact ⟨0, magnitude, position, rfl, Nat.zero_le _, unchangedBound, Or.inr (Or.inl ended)⟩
    | false =>
      have notEnd : (false : Bool) ≠ true := by decide
      rw [ite_eq_right notEnd]
      let code := (String.Pos.Raw.get input position).toNat
      let step := String.Pos.Raw.next input position
      by_cases digit : (decide (48 ≤ code) && decide (code ≤ 57)) = true
      · rw [ite_eq_left digit]
        obtain ⟨added, output, stop, result, countBound, magnitudeBound, terminal⟩ :=
          ih (10 * magnitude + (code - 48)) (count + 1) step
        have upperTest : decide (code ≤ 57) = true := hexDigit_upper_test digit
        have digitBound : code - 48 + 1 ≤ 10 :=
          Nat.succ_le_succ (Nat.sub_le_sub_right (of_decide_eq_true upperTest) 48)
        have accumulated : 10 * magnitude + (code - 48) + 1 ≤ 10 * (magnitude + 1) := by
          rw [Nat.add_assoc, Nat.mul_succ]
          exact Nat.add_le_add_left digitBound _
        have scaled := Nat.mul_le_mul_right (10 ^ added) accumulated
        rw [Nat.mul_comm 10 (magnitude + 1), Nat.mul_assoc, Nat.mul_comm 10 (10 ^ added),
          ← Nat.pow_succ] at scaled
        have exactCount : count + 1 + added = count + (added + 1) := by
          rw [Nat.add_assoc, Nat.add_comm 1 added]
        refine ⟨added + 1, output, stop, exactCount ▸ result,
          Nat.succ_le_succ countBound, Nat.lt_of_lt_of_le magnitudeBound scaled, ?_⟩
        cases terminal with
        | inl exhausted => exact Or.inl (congrArg Nat.succ exhausted)
        | inr stopped => exact Or.inr stopped
      · rw [ite_eq_right digit]
        exact ⟨0, magnitude, position, rfl, Nat.zero_le _, unchangedBound, Or.inr (Or.inr digit)⟩

/-- Applying a parser branch selects the same branch at the original cursor. -/
private theorem parserIf_at {Alpha : Type} (condition : Prop) [Decidable condition]
    (yes no : Parser Alpha) (input : String) (position : String.Pos.Raw) :
    (if condition then yes else no) input position =
      if condition then yes input position else no input position := by
  by_cases selected : condition
  · rw [ite_eq_left selected, ite_eq_left selected]
  · rw [ite_eq_right selected, ite_eq_right selected]

/-- A pure parser returns its retained value at the original cursor. -/
private theorem parserPure_at {Alpha : Type} (value : Alpha) (input : String)
    (position : String.Pos.Raw) :
    (pure value : Parser Alpha) input position = .ok (value, position) :=
  rfl

/-- An end test returns the exact Bootstrap observation without consuming. -/
private theorem isEof_result (input : String) (position : String.Pos.Raw) :
    isEof input position = .ok (String.Pos.Raw.atEnd input position, position) :=
  rfl

/-- A decimal number returns the exact result of its original component observations.

The first peek failure wins. A minus is consumed before the mandatory whole
part, while a leading zero consumes only that scalar. A dot requires its
original digits before the scale check. An exponent marker requires its
optional sign and mandatory digits before shift handling. Each failure retains
its actual cursor and diagnostic. A negative exponent only adds scale. A
successful nonnegative exponent checks its bound even at a zero magnitude. -/
private theorem number_result (input : String) (start : String.Pos.Raw) :
    let exponentDigits (negativeExponent : Bool) (mantissa : Int) (magnitude scale : Nat)
        (position : String.Pos.Raw) :=
      match requiredDigits 48 "0-9" input position with
      | .error error => Except.error error
      | .ok (digits, after) =>
        let shift := digits.1
        if negativeExponent then Except.ok (Lean.JsonNumber.mk mantissa (scale + shift), after)
        else if shift > USize.size then Except.error (after, "exp too large")
        else
          let adjusted := if magnitude == 0 then mantissa
            else mantissa * Int.ofNat (Nat.Decimal.power (shift - scale))
          Except.ok (Lean.JsonNumber.mk adjusted (scale - shift), after)
    let exponent (negative : Bool) (magnitude scale : Nat) (position : String.Pos.Raw) :=
      let mantissa := if negative then Int.neg (Int.ofNat magnitude) else Int.ofNat magnitude
      if String.Pos.Raw.atEnd input position then
        Except.ok (Lean.JsonNumber.mk mantissa scale, position)
      else
        match peek input position with
        | .error error => Except.error error
        | .ok (character, position) =>
          if character.toNat == 101 || character.toNat == 69 then
            match skip input position with
            | .error error => Except.error error
            | .ok (_, afterMarker) =>
              match peek input afterMarker with
              | .error error => Except.error error
              | .ok (sign, position) =>
                if sign.toNat == 45 then
                  match skip input position with
                  | .error error => Except.error error
                  | .ok (_, afterSign) => exponentDigits true mantissa magnitude scale afterSign
                else if sign.toNat == 43 then
                  match skip input position with
                  | .error error => Except.error error
                  | .ok (_, afterSign) => exponentDigits false mantissa magnitude scale afterSign
                else exponentDigits false mantissa magnitude scale position
          else Except.ok (Lean.JsonNumber.mk mantissa scale, position)
    let fraction (negative : Bool) (whole : Nat) (position : String.Pos.Raw) :=
      if String.Pos.Raw.atEnd input position then exponent negative whole 0 position
      else
        match peek input position with
        | .error error => Except.error error
        | .ok (character, position) =>
          if character.toNat == 46 then
            match skip input position with
            | .error error => Except.error error
            | .ok (_, afterDot) =>
              match requiredDigits 48 "digit" input afterDot with
              | .error error => Except.error error
              | .ok (decimal, position) =>
                let places := decimal.2
                if places > USize.size then Except.error (position, "too many decimals")
                else exponent negative (whole * Nat.Decimal.power places + decimal.1) places position
          else exponent negative whole 0 position
    let whole (negative : Bool) (position : String.Pos.Raw) :=
      match peek input position with
      | .error error => Except.error error
      | .ok (first, position) =>
        if first.toNat == 48 then
          match skip input position with
          | .error error => Except.error error
          | .ok (_, afterZero) => fraction negative 0 afterZero
        else
          match requiredDigits 49 "1-9" input position with
          | .error error => Except.error error
          | .ok (digits, position) => fraction negative digits.1 position
    number input start =
      match peek input start with
      | .error error => Except.error error
      | .ok (first, position) =>
        let negative := first.toNat == 45
        if negative then
          match skip input position with
          | .error error => Except.error error
          | .ok (_, afterSign) => whole negative afterSign
        else whole negative position := by
  intro exponentDigits exponent fraction whole
  let minusExponent (mantissa : Int) (scale : Nat) : Parser Lean.JsonNumber := do
    let (shift, _) ← requiredDigits 48 "0-9"
    return ⟨mantissa, scale + shift⟩
  let plusExponent (mantissa : Int) (magnitude scale : Nat) : Parser Lean.JsonNumber := do
    let (shift, _) ← requiredDigits 48 "0-9"
    if shift > USize.size then fail "exp too large"
    let adjusted := if magnitude == 0 then mantissa
      else mantissa * Int.ofNat (Nat.Decimal.power (shift - scale))
    return ⟨adjusted, scale - shift⟩
  have minusAt (mantissa : Int) (magnitude scale : Nat) (position : String.Pos.Raw) :
      minusExponent mantissa scale input position = exponentDigits true mantissa magnitude scale position := by
    dsimp only [minusExponent, exponentDigits]
    rw [bind_at]
    cases requiredDigits 48 "0-9" input position with
    | error error => rfl
    | ok result =>
      cases result with
      | mk digits cursor =>
        cases digits
        rfl
  have plusAt (mantissa : Int) (magnitude scale : Nat) (position : String.Pos.Raw) :
      plusExponent mantissa magnitude scale input position =
        exponentDigits false mantissa magnitude scale position := by
    dsimp only [plusExponent, exponentDigits]
    rw [bind_at]
    cases requiredDigits 48 "0-9" input position with
    | error error => rfl
    | ok result =>
      cases result with
      | mk digits cursor =>
        cases digits with
        | mk shift count =>
          dsimp only
          rw [parserIf_at]
          by_cases exceeds : shift > USize.size
          · repeat' rw [ite_eq_left exceeds]
            rw [bind_at]
            rfl
          · repeat' rw [ite_eq_right exceeds]
            rfl
  let exponentParser (negative : Bool) (magnitude scale : Nat) : Parser Lean.JsonNumber := do
    let mantissa := if negative then Int.neg (Int.ofNat magnitude) else Int.ofNat magnitude
    if ← isEof then return ⟨mantissa, scale⟩
    else
      let character := (← peek).toNat
      if character == 101 || character == 69 then
        skip
        let sign := (← peek).toNat
        if sign == 45 then
          skip
          minusExponent mantissa scale
        else
          if sign == 43 then skip
          plusExponent mantissa magnitude scale
      else return ⟨mantissa, scale⟩
  have exponentAt (negative : Bool) (magnitude scale : Nat) (position : String.Pos.Raw) :
      exponentParser negative magnitude scale input position = exponent negative magnitude scale position := by
    dsimp only [exponentParser, exponent]
    rw [bind_at, isEof_result]
    dsimp only
    rw [parserIf_at]
    by_cases ended : String.Pos.Raw.atEnd input position = true
    · repeat' rw [ite_eq_left ended]
      rfl
    · repeat' rw [ite_eq_right ended]
      rw [bind_at]
      cases peek input position with
      | error error => rfl
      | ok result =>
        cases result with
        | mk character cursor =>
          dsimp only
          rw [parserIf_at]
          by_cases marker : (character.toNat == 101 || character.toNat == 69) = true
          · repeat' rw [ite_eq_left marker]
            rw [bind_at]
            cases skip input cursor with
            | error error => rfl
            | ok result =>
              cases result with
              | mk skipped afterMarker =>
                dsimp only
                rw [bind_at]
                cases peek input afterMarker with
                | error error => rfl
                | ok result =>
                  cases result with
                  | mk sign cursor =>
                    dsimp only
                    rw [parserIf_at]
                    by_cases minus : (sign.toNat == 45) = true
                    · repeat' rw [ite_eq_left minus]
                      rw [bind_at]
                      cases skip input cursor with
                      | error error => rfl
                      | ok result =>
                        cases result with
                        | mk skipped afterSign => exact minusAt _ magnitude scale afterSign
                    · repeat' rw [ite_eq_right minus]
                      rw [parserIf_at]
                      by_cases plus : (sign.toNat == 43) = true
                      · repeat' rw [ite_eq_left plus]
                        rw [bind_at]
                        cases skip input cursor with
                        | error error => rfl
                        | ok result =>
                          cases result with
                          | mk skipped afterSign => exact plusAt _ magnitude scale afterSign
                      · repeat' rw [ite_eq_right plus]
                        exact plusAt _ magnitude scale cursor
          · repeat' rw [ite_eq_right marker]
            rfl
  let fractionParser (negative : Bool) (whole : Nat) : Parser Lean.JsonNumber := do
    let (magnitude, scale) ← if ← isEof then pure (whole, 0)
      else do
        let character ← peek
        if character.toNat == 46 then do
          skip
          let (fraction, places) ← requiredDigits 48 "digit"
          if places > USize.size then fail "too many decimals"
          pure (whole * Nat.Decimal.power places + fraction, places)
        else pure (whole, 0)
    exponentParser negative magnitude scale
  have fractionAt (negative : Bool) (whole : Nat) (position : String.Pos.Raw) :
      fractionParser negative whole input position = fraction negative whole position := by
    dsimp only [fractionParser, fraction]
    rw [bind_at, isEof_result]
    dsimp only
    rw [parserIf_at]
    by_cases ended : String.Pos.Raw.atEnd input position = true
    · repeat' rw [ite_eq_left ended]
      rw [bind_at, parserPure_at]
      exact exponentAt negative whole 0 position
    · repeat' rw [ite_eq_right ended]
      rw [bind_at]
      cases peek input position with
      | error error => rfl
      | ok result =>
        cases result with
        | mk character cursor =>
          dsimp only
          rw [parserIf_at]
          by_cases dot : (character.toNat == 46) = true
          · repeat' rw [ite_eq_left dot]
            rw [bind_at]
            cases skip input cursor with
            | error error => rfl
            | ok result =>
              cases result with
              | mk skipped afterDot =>
                dsimp only
                rw [bind_at]
                cases requiredDigits 48 "digit" input afterDot with
                | error error => rfl
                | ok result =>
                  cases result with
                  | mk digits cursor =>
                    cases digits with
                    | mk decimal places =>
                      dsimp only
                      rw [parserIf_at]
                      by_cases exceeds : places > USize.size
                      · repeat' rw [ite_eq_left exceeds]
                        rw [bind_at]
                        rfl
                      · repeat' rw [ite_eq_right exceeds]
                        rw [bind_at, parserPure_at]
                        exact exponentAt negative _ places cursor
          · repeat' rw [ite_eq_right dot]
            rw [bind_at, parserPure_at]
            exact exponentAt negative whole 0 cursor
  let wholeParser (negative : Bool) : Parser Lean.JsonNumber := do
    let first := (← peek).toNat
    let whole ← if first == 48 then do
        skip
        pure 0
      else do
        let (whole, _) ← requiredDigits 49 "1-9"
        pure whole
    fractionParser negative whole
  have wholeAt (negative : Bool) (position : String.Pos.Raw) :
      wholeParser negative input position = whole negative position := by
    dsimp only [wholeParser, whole]
    rw [bind_at]
    cases peek input position with
    | error error => rfl
    | ok result =>
      cases result with
      | mk first cursor =>
        dsimp only
        rw [parserIf_at]
        by_cases zero : (first.toNat == 48) = true
        · repeat' rw [ite_eq_left zero]
          rw [bind_at]
          cases skip input cursor with
          | error error => rfl
          | ok result =>
            cases result with
            | mk skipped afterZero =>
              dsimp only
              rw [bind_at, parserPure_at]
              exact fractionAt negative 0 afterZero
        · repeat' rw [ite_eq_right zero]
          rw [bind_at]
          cases requiredDigits 49 "1-9" input cursor with
          | error error => rfl
          | ok result =>
            cases result with
            | mk digits cursor =>
              cases digits with
              | mk digits count =>
                dsimp only
                rw [bind_at, parserPure_at]
                exact fractionAt negative digits cursor
  change ((do
    let negative := (← peek).toNat == 45
    if negative then skip
    wholeParser negative) : Parser Lean.JsonNumber) input start = _
  rw [bind_at]
  cases peek input start with
  | error error => rfl
  | ok result =>
    cases result with
    | mk first cursor =>
      dsimp only
      rw [parserIf_at]
      by_cases negative : (first.toNat == 45) = true
      · repeat' rw [ite_eq_left negative]
        rw [bind_at]
        cases skip input cursor with
        | error error => rfl
        | ok result =>
          cases result with
          | mk skipped afterSign => exact wholeAt (first.toNat == 45) afterSign
      · repeat' rw [ite_eq_right negative]
        exact wholeAt (first.toNat == 45) cursor

/-- An unsigned zero at the last byte returns the original successor with scale zero.

The whole-part zero branch consumes exactly that scalar. Both following
end tests use the same successor and leave the mantissa and scale unchanged. -/
private theorem number_terminal_zero_result (input : String) (start : String.Pos.Raw)
    (started : String.Pos.Raw.atEnd input start = false)
    (zeroDigit : (String.Pos.Raw.get input start).toNat = 48)
    (ended : String.Pos.Raw.atEnd input (String.Pos.Raw.next input start) = true) :
    number input start = .ok (Lean.JsonNumber.mk 0 0, String.Pos.Raw.next input start) := by
  have read : peek input start = .ok (String.Pos.Raw.get input start, start) := by
    rw [peek_result, started]
    rfl
  have step : skip input start = .ok ((), String.Pos.Raw.next input start) := by
    rw [skip_result, started]
    rfl
  rw [number_result, read]
  dsimp only
  rw [zeroDigit]
  rw [ite_eq_right (show ((48 : Nat) == 45) ≠ true from by decide)]
  rw [read]
  dsimp only
  rw [zeroDigit, ite_eq_left (show ((48 : Nat) == 48) = true from rfl), step]
  dsimp only
  rw [ended]
  rfl

/-- A zero before an original ASCII whitespace scalar retains its successor.

The two lookaheads at the successor exclude the decimal point and exponent
markers without consuming the observed whitespace. -/
private theorem number_zero_before_whitespace_result (input : String) (start : String.Pos.Raw)
    (started : String.Pos.Raw.atEnd input start = false)
    (zeroDigit : (String.Pos.Raw.get input start).toNat = 48)
    (more : String.Pos.Raw.atEnd input (String.Pos.Raw.next input start) = false)
    (white : ((String.Pos.Raw.get input (String.Pos.Raw.next input start)).toNat == 9 ||
      (String.Pos.Raw.get input (String.Pos.Raw.next input start)).toNat == 10 ||
      (String.Pos.Raw.get input (String.Pos.Raw.next input start)).toNat == 13 ||
      (String.Pos.Raw.get input (String.Pos.Raw.next input start)).toNat == 32) = true) :
    number input start = .ok (Lean.JsonNumber.mk 0 0, String.Pos.Raw.next input start) := by
  let stop := String.Pos.Raw.next input start
  let code := (String.Pos.Raw.get input stop).toNat
  have bounded : code ≤ 32 := whitespace_code_le _ white
  have distinct (target : Nat) (large : 32 < target) : (code == target) = false :=
    decide_eq_false (fun eq => Nat.not_lt_of_ge (eq ▸ bounded) large)
  have noDot : (code == 46) = false := distinct _ (by decide)
  have noSmallE : (code == 101) = false := distinct _ (by decide)
  have noCapitalE : (code == 69) = false := distinct _ (by decide)
  have read : peek input start = .ok (String.Pos.Raw.get input start, start) := by
    rw [peek_result, started]
    rfl
  have step : skip input start = .ok ((), stop) := by
    rw [skip_result, started]
    rfl
  have after : peek input stop = .ok (String.Pos.Raw.get input stop, stop) := by
    rw [peek_result, more]
    rfl
  rw [number_result, read]
  dsimp only
  rw [zeroDigit, ite_eq_right (show ((48 : Nat) == 45) ≠ true from by decide), read]
  dsimp only
  rw [zeroDigit, ite_eq_left (show ((48 : Nat) == 48) = true from rfl), step]
  dsimp only
  rw [more, ite_eq_right (show (false : Bool) ≠ true from by decide), after]
  dsimp only
  rw [noDot, ite_eq_right (show (false : Bool) ≠ true from by decide)]
  rw [more, ite_eq_right (show (false : Bool) ≠ true from by decide), after]
  dsimp only
  rw [noSmallE, noCapitalE]
  rfl

/-- Transport an unchanged zero number and a successful suffix scan through public parsing. -/
private theorem parse_unsigned_zero_of_results (input : String) (start stop last : String.Pos.Raw)
    (spaces : whitespace input ⟨0⟩ = .ok ((), start))
    (started : String.Pos.Raw.atEnd input start = false)
    (zeroDigit : (String.Pos.Raw.get input start).toNat = 48)
    (numeric : number input start = .ok (Lean.JsonNumber.mk 0 0, stop))
    (suffix : whitespace input stop = .ok ((), last))
    (ended : String.Pos.Raw.atEnd input last = true) :
    parse input = .ok (.num (Lean.JsonNumber.mk 0 0)) := by
  have peeked : peek input start = .ok (String.Pos.Raw.get input start, start) := by
    rw [peek_result, started]
    rfl
  have parsed (fuel : Nat) : value (fuel + 1) input start = .ok (.num (Lean.JsonNumber.mk 0 0), last) := by
    rw [value_succ, bind_at, peeked]
    dsimp only
    rw [zeroDigit]
    change ((do
      let scalar ← number
      whitespace
      return Json.num scalar) : Parser Json) input start = _
    rw [bind_at, numeric]
    dsimp only
    rw [bind_at, suffix]
    rfl
  unfold parse
  rw [bind_at, spaces]
  dsimp only
  rw [bind_at, parsed]
  dsimp only
  rw [bind_at, isEof_result, ended]
  rfl

/-- A terminal unsigned zero after leading whitespace returns the original JSON number.

The numeric value keeps the number worker's mantissa, scale and successor.
At that successor the trailing whitespace parser and the public end guard
both succeed at the original byte end. -/
private theorem parse_terminal_zero_result (input : String) (start : String.Pos.Raw)
    (spaces : whitespace input ⟨0⟩ = .ok ((), start))
    (started : String.Pos.Raw.atEnd input start = false)
    (zeroDigit : (String.Pos.Raw.get input start).toNat = 48)
    (terminal : (String.Pos.Raw.next input start).byteIdx = input.utf8ByteSize) :
    parse input = .ok (.num (Lean.JsonNumber.mk 0 0)) := by
  let stop := String.Pos.Raw.next input start
  have ended : String.Pos.Raw.atEnd input stop = true := by
    change decide (input.utf8ByteSize ≤ stop.byteIdx) = true
    rw [terminal]
    exact decide_eq_true (Nat.le_refl _)
  have suffix : whitespace input stop = .ok ((), stop) :=
    whitespace_scan_atEnd input (remainingBytes input stop) stop ended
  exact parse_unsigned_zero_of_results input start stop stop spaces started zeroDigit
    (number_terminal_zero_result input start started zeroDigit ended) suffix ended

/-- A zero with an original nonempty ASCII JSON whitespace suffix is a complete value.

Each original suffix cursor lies inside the remaining byte budget until the
scanner reaches the original byte end. The number worker leaves that suffix
untouched and the value worker scans it before the public end check. -/
private theorem parse_zero_with_whitespace_result (input : String) (start : String.Pos.Raw)
    (spaces : whitespace input ⟨0⟩ = .ok ((), start))
    (started : String.Pos.Raw.atEnd input start = false)
    (zeroDigit : (String.Pos.Raw.get input start).toNat = 48)
    (more : (String.Pos.Raw.next input start).byteIdx < input.utf8ByteSize)
    (trailing : ∀ position : String.Pos.Raw,
      (String.Pos.Raw.next input start).byteIdx ≤ position.byteIdx → position.byteIdx < input.utf8ByteSize →
      ((String.Pos.Raw.get input position).toNat == 9 || (String.Pos.Raw.get input position).toNat == 10 ||
        (String.Pos.Raw.get input position).toNat == 13 || (String.Pos.Raw.get input position).toNat == 32) = true) :
    parse input = .ok (.num (Lean.JsonNumber.mk 0 0)) := by
  let stop := String.Pos.Raw.next input start
  let last : String.Pos.Raw := ⟨input.utf8ByteSize⟩
  have scan (fuel : Nat) (cursor : String.Pos.Raw) (atLeast : stop.byteIdx ≤ cursor.byteIdx)
      (budget : cursor.byteIdx + fuel = input.utf8ByteSize) :
      whitespace.scan input fuel cursor = .ok ((), last) := by
    induction fuel generalizing cursor with
    | zero =>
      have final : cursor = last := by
        cases cursor
        exact congrArg String.Pos.Raw.mk budget
      subst final
      rfl
    | succ fuel ih =>
      have inside : cursor.byteIdx < input.utf8ByteSize :=
        Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)) budget
      have accepted := trailing cursor atLeast inside
      rw [whitespace_scan_succ, (atEnd_false_iff input cursor).mpr inside]
      dsimp only
      rw [ite_eq_right (show (false : Bool) ≠ true from by decide), ite_eq_left accepted]
      apply ih (String.Pos.Raw.next input cursor)
      · exact Nat.le_trans atLeast (Nat.le_of_lt (rawNext_byteIdx_lt input cursor))
      · rw [rawNext_ascii input cursor (whitespace_code_ascii _ accepted), Nat.add_assoc, Nat.add_comm 1 fuel]
        exact budget
  have suffix : whitespace input stop = .ok ((), last) :=
    scan (remainingBytes input stop) stop (Nat.le_refl _) (Nat.add_sub_of_le (Nat.le_of_lt more))
  have numeric := number_zero_before_whitespace_result input start started zeroDigit
    ((atEnd_false_iff input stop).mpr more) (trailing stop (Nat.le_refl _) more)
  have ended : String.Pos.Raw.atEnd input last = true :=
    decide_eq_true (Nat.le_refl input.utf8ByteSize)
  exact parse_unsigned_zero_of_results input start stop last spaces started zeroDigit numeric suffix ended

/-- A first array child followed by a terminal closing bracket returns one retained entry.

The recursive child supplies the original value and separator cursor. The
original closing consume and its trailing whitespace scan retain the byte end. -/
private theorem arrayContents_first_closed_result (input : String) (fuel : Nat)
    (start separator : String.Pos.Raw) (entry : Json)
    (child : value fuel input start = .ok (entry, separator))
    (inside : String.Pos.Raw.atEnd input separator = false)
    (closing : (String.Pos.Raw.get input separator).toNat = 93)
    (terminal : (String.Pos.Raw.next input separator).byteIdx = input.utf8ByteSize) :
    arrayContents (fuel + 1) (Array.mkEmpty 4) input start =
      .ok (Array.mk [entry], String.Pos.Raw.next input separator) := by
  let after := String.Pos.Raw.next input separator
  have ended : String.Pos.Raw.atEnd input after = true := by
    change decide (input.utf8ByteSize ≤ after.byteIdx) = true
    rw [terminal]
    exact decide_eq_true (Nat.le_refl _)
  have suffix : whitespace input after = .ok ((), after) :=
    whitespace_scan_atEnd input (remainingBytes input after) after ended
  have consumed : consume input separator = .ok (String.Pos.Raw.get input separator, after) := by
    rw [consume_result, inside]
    rfl
  rw [arrayContents_succ, bind_at, child]
  dsimp only
  rw [bind_at, consumed]
  dsimp only
  rw [closing, ite_eq_left (show ((93 : Nat) == 93) = true from rfl), bind_at, suffix]
  rfl

/-- The original singleton null array retains its nested result and byte end. -/
private theorem parse_singleton_null_result :
    value 11 "[null]" ⟨1⟩ = .ok (Json.null, ⟨5⟩) ∧
    arrayContents 12 (Array.mkEmpty 4) "[null]" ⟨1⟩ = .ok (Array.mk [Json.null], ⟨6⟩) ∧
    parse "[null]" = .ok (Json.arr (Array.mk [Json.null])) :=
  ⟨rfl, rfl, rfl⟩

/-- A comma hands the original updated array and cursor to the sibling worker.

The finite predecessor receives the same accumulated prefix with the original
child appended once, and starts at the original postcomma whitespace stop. -/
private theorem arrayContents_comma_handoff_result (input : String) (fuel : Nat)
    (retained : Array Json) (start separator next : String.Pos.Raw) (entry : Json)
    (child : value fuel input start = .ok (entry, separator))
    (inside : String.Pos.Raw.atEnd input separator = false)
    (comma : (String.Pos.Raw.get input separator).toNat = 44)
    (spaces : whitespace input (String.Pos.Raw.next input separator) = .ok ((), next)) :
    arrayContents (fuel + 1) retained input start =
      arrayContents fuel (Array.mk (List.append retained.toList [entry])) input next := by
  have consumed : consume input separator =
      .ok (String.Pos.Raw.get input separator, String.Pos.Raw.next input separator) := by
    rw [consume_result, inside]
    rfl
  rw [arrayContents_succ, bind_at, child]
  dsimp only
  rw [bind_at, consumed]
  dsimp only
  rw [comma, ite_eq_right (show ((44 : Nat) == 93) ≠ true from by decide),
    ite_eq_left (show ((44 : Nat) == 44) = true from rfl), bind_at, spaces]
  have updated : retained.push entry = Array.mk (List.append retained.toList [entry]) :=
    congrArg Array.mk Array.toList_push
  rw [updated]

end Purelib.Data.Json
