module

public import Init.Data.String.Defs
import Init.Data.String.Basic
import Init.Data.ByteArray.Lemmas
import Init.Data.Fin.Lemmas
-- The aligned payload proof unfolds the original Nat.bitwise recursion.
import all Init.Data.Nat.Bitwise.Basic
import Init.Data.UInt.Bitwise
import Init.Data.UInt.Lemmas
public import Purelib.Data.ByteArray.Basic
import Purelib.Data.List.Append
import Purelib.Data.List.Reverse
import Purelib.Data.Nat.Remainder
import Purelib.Data.Nat.Division
import Purelib.Tactic.QuotientFreeOmega

/-!
# Certified UTF8 decoding

The finite decoder consumes original byte tails with a retained reverse scalar
accumulator and certifies their exact original character-list encoding.
-/

namespace Purelib.Data.ByteArray.UTF8

open Purelib.Data.List
open Purelib.Data.Nat
open _root_.String (Pos)

/-- A bounded byte constructor retains its original natural value.

No wrap occurs below the original UInt8 range; the original modulo operation
reduces to its supplied bounded dividend. -/
private theorem byte_value {value : Nat} (bound : value < 256) :
    (UInt8.ofNat value).toNat = value := by
  change value % 256 = value
  exact Remainder.mod_eq_of_lt bound

/-- A bounded scalar constructor retains its original natural value.

No wrap occurs below the original UInt32 range. The comparison concerns the
original value and original constructor rather than a replacement scalar type. -/
private theorem scalar_value {value : Nat} (bound : value < 4294967296) :
    (UInt32.ofNat value).toNat = value := by
  change value % 4294967296 = value
  exact Remainder.mod_eq_of_lt bound

/-- The original UInt32 record is determined by its retained natural value.

Direct transport of its UInt32, BitVec and Fin layers preserves all fields;
only the correctness-bearing bound proof is propositionally irrelevant. -/
private theorem scalar_eq {left right : UInt32} (same : left.toNat = right.toNat) :
    left = right := by
  cases left with
  | ofBitVec left =>
      cases right with
      | ofBitVec right =>
          cases left with
          | ofFin left =>
              cases right with
              | ofFin right =>
                  cases left with
                  | mk left leftBound =>
                      cases right with
                      | mk right rightBound =>
                          change left = right at same
                          cases same
                          rfl

/-- Repacking an original Unicode scalar retains its original UInt32 value.

The original character's finite bound rules out overflow in UInt32.ofNat.
The result is equality of the complete original scalar record. -/
private theorem repack_scalar (character : Char) :
    UInt32.ofNat character.toNat = character.val := by
  apply scalar_eq
  exact scalar_value character.val.toBitVec.toFin.isLt

/-- Check a scalar before constructing its original character proof field.

The predicate is the original UInt32 Unicode-scalar predicate. Invalid values
produce no character and never use a replacement scalar. -/
@[expose] public def scalar? (value : Nat) : Option Char :=
  let scalar := UInt32.ofNat value
  if valid : scalar.isValidChar then some ⟨scalar, valid⟩ else none

/-- Checking an original character value returns that same complete character.

The original scalar bound ensures repacking is exact, and its retained validity
proof supplies the successful check without selecting another witness. -/
private theorem repack_character (character : Char) :
    scalar? character.toNat = some character := by
  unfold scalar?
  rw [repack_scalar character, dite_eq_left character.valid]

/-- Two retained base-64 digit values reconstruct a bounded scalar.

The quotient and remainder are supplied scalar observations with their exact
reconstruction equation. No division expression is reinterpreted by this proof. -/
private theorem two_linear {value quotient remainder : Nat}
    (bound : value < 2048) (retained : remainder + 64 * quotient = value) :
    quotient < 32 ∧ quotient * 64 + remainder = value := by
  constructor <;> omega0

/-- Three retained digit observations reconstruct their bounded scalar.

The displayed quotient and remainder equations relate the original successive
base-64 readings. Their scalar bounds identify the same highest digit. -/
private theorem three_linear {value lowQuotient lowRemainder middleQuotient
    middleRemainder highQuotient highRemainder : Nat}
    (bound : value < 65536)
    (low : lowRemainder + 64 * lowQuotient = value)
    (middle : middleRemainder + 64 * middleQuotient = lowQuotient)
    (high : highRemainder + 4096 * highQuotient = value)
    (lowBound : lowRemainder < 64) (middleBound : middleRemainder < 64)
    (highBound : highRemainder < 4096) :
    highQuotient < 16 ∧ highQuotient * 4096 + middleRemainder * 64 + lowRemainder = value := by
  constructor <;> omega0

/-- Four retained digit observations reconstruct their bounded scalar.

All original low, middle and highest quotient/remainder readings occur with
explicit reconstruction equations and bounds. These identify their common
base-64 hierarchy without adding a second division procedure. -/
private theorem four_linear {value lowQuotient lowRemainder middleQuotient
    middleRemainder highQuotient highRemainder highMiddleQuotient highMiddleRemainder
    topQuotient topRemainder : Nat}
    (bound : value < 0x110000)
    (low : lowRemainder + 64 * lowQuotient = value)
    (middle : middleRemainder + 64 * middleQuotient = lowQuotient)
    (high : highRemainder + 4096 * highQuotient = value)
    (highMiddle : highMiddleRemainder + 64 * highMiddleQuotient = highQuotient)
    (top : topRemainder + 262144 * topQuotient = value)
    (lowBound : lowRemainder < 64) (middleBound : middleRemainder < 64)
    (highBound : highRemainder < 4096) (highMiddleBound : highMiddleRemainder < 64)
    (topBound : topRemainder < 262144) :
    topQuotient < 8 ∧ topQuotient * 262144 + highMiddleRemainder * 4096 +
      middleRemainder * 64 + lowRemainder = value := by
  constructor <;> omega0

/-- The original quotient gives the high digit of a two-byte scalar.

For values below 2048 the base-64 quotient fits in the original five-bit high
digit. The original remainder equation reconstructs the complete scalar. -/
private theorem two_byte_digits {value : Nat} (bound : value < 2048) :
    (value / 64) % 32 * 64 + value % 64 = value := by
  have retained := two_linear bound (Division.mod_add_div value 64)
  rw [Remainder.mod_eq_of_lt retained.1]
  exact retained.2

/-- Three original base-64 digits reconstruct a scalar below 65536.

The retained quotient and remainder identities cover both low digits. Their
bounds show that the high quotient fits the encoder's four-bit high digit. -/
private theorem three_byte_digits {value : Nat} (bound : value < 65536) :
    (value / 4096) % 16 * 4096 +
      (value / 64) % 64 * 64 + value % 64 = value := by
  have retained := three_linear bound
    (Division.mod_add_div value 64) (Division.mod_add_div (value / 64) 64)
    (Division.mod_add_div value 4096)
    (Nat.mod_lt value (show 0 < 64 from by decide))
    (Nat.mod_lt (value / 64) (show 0 < 64 from by decide))
    (Nat.mod_lt value (show 0 < 4096 from by decide))
  rw [Remainder.mod_eq_of_lt retained.1]
  exact retained.2

/-- Four original base-64 digits reconstruct a scalar below U+110000.

The retained original division equations distinguish each finite base-64 digit.
The leading quotient fits the original encoder's three-bit high digit. -/
private theorem four_byte_digits {value : Nat} (bound : value < 0x110000) :
    (value / 262144) % 8 * 262144 +
      (value / 4096) % 64 * 4096 +
      (value / 64) % 64 * 64 + value % 64 = value := by
  have retained := four_linear bound
    (Division.mod_add_div value 64) (Division.mod_add_div (value / 64) 64)
    (Division.mod_add_div value 4096) (Division.mod_add_div (value / 4096) 64)
    (Division.mod_add_div value 262144)
    (Nat.mod_lt value (show 0 < 64 from by decide))
    (Nat.mod_lt (value / 64) (show 0 < 64 from by decide))
    (Nat.mod_lt value (show 0 < 4096 from by decide))
    (Nat.mod_lt (value / 4096) (show 0 < 64 from by decide))
    (Nat.mod_lt value (show 0 < 262144 from by decide))
  rw [Remainder.mod_eq_of_lt retained.1]
  exact retained.2

/-- Recognize one continuation byte in the original UTF8 representation. -/
public abbrev continuation (byte : UInt8) : Prop :=
  0x80 ≤ byte.toNat ∧ byte.toNat ≤ 0xBF

/-- Decode the original finite byte list into candidate Unicode scalar values.

Each successful step consumes exactly one original UTF8 sequence and retains
its scalar in the original reverse accumulator. The final original reversal
returns those same scalars in their input order. The leading
and continuation ranges reject overlong encodings, surrogates and values above
U+10FFFF; truncated sequences retain failure rather than replacement characters. -/
@[expose] public def decodeLoop : List UInt8 → List Char → Option (List Char)
  | [], retained => some retained.reverse
  | first :: rest, retained =>
      let leading := first.toNat
      if leading < 0x80 then do
        let character ← scalar? leading
        decodeLoop rest (character :: retained)
      else if leading < 0xC2 then none
      else match rest with
      | [] => none
      | second :: tail =>
          let next := second.toNat
          if leading ≤ 0xDF then
            if continuation second then do
              let character ← scalar? ((leading - 0xC0) * 64 + (next - 0x80))
              decodeLoop tail (character :: retained)
            else none
          else match tail with
          | [] => none
          | third :: tail =>
              let nextNext := third.toNat
              if leading ≤ 0xEF then
                let lower := if leading = 0xE0 then 0xA0 else 0x80
                let upper := if leading = 0xED then 0x9F else 0xBF
                if lower ≤ next ∧ next ≤ upper ∧ continuation third then do
                  let character ← scalar?
                    ((leading - 0xE0) * 4096 + (next - 0x80) * 64 + (nextNext - 0x80))
                  decodeLoop tail (character :: retained)
                else none
              else if leading ≤ 0xF4 then
                match tail with
                | [] => none
                | fourth :: tail =>
                    let lower := if leading = 0xF0 then 0x90 else 0x80
                    let upper := if leading = 0xF4 then 0x8F else 0xBF
                    if lower ≤ next ∧ next ≤ upper ∧
                        continuation third ∧ continuation fourth then do
                      let character ← scalar? ((leading - 0xF0) * 262144 +
                        (next - 0x80) * 4096 + (nextNext - 0x80) * 64 +
                        (fourth.toNat - 0x80))
                      decodeLoop tail (character :: retained)
                    else none
              else none

/-- Decoding the original ASCII encoding returns the original character.

A successful step transfers the scalar into the supplied reverse accumulator.
The byte suffix and that same extended accumulator are retained by the recursive
call; only the original one-byte fiber is consumed by this equation. -/
private theorem decodeLoop_ascii (character : Char) (ascii : character.toNat ≤ 0x7F)
    (retained : List Char) (suffix : List UInt8) :
    decodeLoop (_root_.String.utf8EncodeChar character ++ suffix) retained =
      decodeLoop suffix (character :: retained) := by
  have byteBound : character.toNat < 256 := by omega0
  have leadingBound : character.toNat < 0x80 := by omega0
  change character.val.toNat ≤ 0x7F at ascii
  rw [_root_.String.utf8EncodeChar, ite_eq_left ascii]
  change decodeLoop (UInt8.ofNat character.toNat :: suffix) retained =
    decodeLoop suffix (character :: retained)
  conv => lhs; unfold decodeLoop
  dsimp only
  rw [byte_value byteBound, ite_eq_left leadingBound, repack_character]
  rfl

/-- Decoding an original two-byte UTF8 fiber retains its original character.

The original quotient and remainder supply both finite byte values and their
bounds. Decoding consumes that fiber once before retaining the original suffix. -/
private theorem decodeLoop_two (character : Char)
    (notAscii : ¬ character.toNat ≤ 0x7F) (small : character.toNat ≤ 0x7FF)
    (retained : List Char) (suffix : List UInt8) :
    decodeLoop (_root_.String.utf8EncodeChar character ++ suffix) retained =
      decodeLoop suffix (character :: retained) := by
  let value := character.toNat
  let first := (value / 64) % 32 + 0xC0
  let second := value % 64 + 0x80
  have reconstruction := Division.mod_add_div value 64
  have quotientBound : value / 64 < 32 := by omega0
  have quotientReduced := Remainder.mod_eq_of_lt quotientBound
  have lowBound := Nat.mod_lt value (show 0 < 64 from by decide)
  have firstBound : first < 256 := by omega0
  have secondBound : second < 256 := by omega0
  have notFirstAscii : ¬ first < 0x80 := by omega0
  have notFirstInvalid : ¬ first < 0xC2 := by omega0
  have firstSmall : first ≤ 0xDF := by omega0
  have secondContinuation : continuation (UInt8.ofNat second) := by
    change 0x80 ≤ (UInt8.ofNat second).toNat ∧ (UInt8.ofNat second).toNat ≤ 0xBF
    rw [byte_value secondBound]
    constructor <;> omega0
  have scalarIdentity : (first - 0xC0) * 64 + (second - 0x80) = value := by
    have digits := two_byte_digits (show value < 2048 from by omega0)
    omega0
  change ¬ character.val.toNat ≤ 0x7F at notAscii
  change character.val.toNat ≤ 0x7FF at small
  rw [_root_.String.utf8EncodeChar, ite_eq_right notAscii, ite_eq_left small]
  change decodeLoop (UInt8.ofNat first :: UInt8.ofNat second :: suffix) retained =
    decodeLoop suffix (character :: retained)
  conv => lhs; unfold decodeLoop
  dsimp only
  rw [byte_value firstBound, ite_eq_right notFirstAscii,
    ite_eq_right notFirstInvalid]
  rw [ite_eq_left firstSmall, ite_eq_left secondContinuation,
    byte_value secondBound, scalarIdentity, repack_character]
  rfl

/-- Decoding an original three-byte UTF8 fiber retains its original character.

The original scalar validity excludes surrogate values. Together with the
quotient and remainder bounds it supplies the exact E0 and ED second-byte ranges. -/
private theorem decodeLoop_three (character : Char)
    (notAscii : ¬ character.toNat ≤ 0x7F) (notTwo : ¬ character.toNat ≤ 0x7FF)
    (small : character.toNat ≤ 0xFFFF) (retained : List Char) (suffix : List UInt8) :
    decodeLoop (_root_.String.utf8EncodeChar character ++ suffix) retained =
      decodeLoop suffix (character :: retained) := by
  let value := character.toNat
  let first := (value / 4096) % 16 + 0xE0
  let second := (value / 64) % 64 + 0x80
  let third := value % 64 + 0x80
  have low := Division.mod_add_div value 64
  have middle := Division.mod_add_div (value / 64) 64
  have top := Division.mod_add_div value 4096
  have remainderBound := Nat.mod_lt value (show 0 < 4096 from by decide)
  have middleBound := Nat.mod_lt (value / 64) (show 0 < 64 from by decide)
  have lowBound := Nat.mod_lt value (show 0 < 64 from by decide)
  have highBound : value / 4096 < 16 := by omega0
  have quotientIdentity : (value / 64) / 64 = value / 4096 := by omega0
  have quotientReduced := Remainder.mod_eq_of_lt highBound
  have firstBound : first < 256 := by omega0
  have secondBound : second < 256 := by omega0
  have thirdBound : third < 256 := by omega0
  have notFirstAscii : ¬ first < 0x80 := by omega0
  have notFirstInvalid : ¬ first < 0xC2 := by omega0
  have notFirstTwo : ¬ first ≤ 0xDF := by omega0
  have firstSmall : first ≤ 0xEF := by omega0
  have lowerBound : (if first = 0xE0 then 0xA0 else 0x80) ≤ second := by
    by_cases retained : first = 0xE0
    · rw [ite_eq_left retained]
      omega0
    · rw [ite_eq_right retained]
      omega0
  have scalarValid := character.valid
  change value < 0xD800 ∨ (0xDFFF < value ∧ value < 0x110000) at scalarValid
  have upperBound : second ≤ (if first = 0xED then 0x9F else 0xBF) := by
    by_cases retained : first = 0xED
    · rw [ite_eq_left retained]
      omega0
    · rw [ite_eq_right retained]
      omega0
  have thirdContinuation : continuation (UInt8.ofNat third) := by
    change 0x80 ≤ (UInt8.ofNat third).toNat ∧ (UInt8.ofNat third).toNat ≤ 0xBF
    rw [byte_value thirdBound]
    constructor <;> omega0
  have nextBounds :
      (if first = 0xE0 then 0xA0 else 0x80) ≤ (UInt8.ofNat second).toNat ∧
      (UInt8.ofNat second).toNat ≤ (if first = 0xED then 0x9F else 0xBF) ∧
      continuation (UInt8.ofNat third) := by
    rw [byte_value secondBound]
    exact ⟨lowerBound, upperBound, thirdContinuation⟩
  have scalarIdentity :
      (first - 0xE0) * 4096 + (second - 0x80) * 64 + (third - 0x80) = value := by
    have digits := three_byte_digits (show value < 65536 from by omega0)
    omega0
  change ¬ character.val.toNat ≤ 0x7F at notAscii
  change ¬ character.val.toNat ≤ 0x7FF at notTwo
  change character.val.toNat ≤ 0xFFFF at small
  rw [_root_.String.utf8EncodeChar, ite_eq_right notAscii, ite_eq_right notTwo, ite_eq_left small]
  change decodeLoop (UInt8.ofNat first :: UInt8.ofNat second ::
    UInt8.ofNat third :: suffix) retained =
      decodeLoop suffix (character :: retained)
  conv => lhs; unfold decodeLoop
  dsimp only
  rw [byte_value firstBound, ite_eq_right notFirstAscii,
    ite_eq_right notFirstInvalid]
  rw [ite_eq_right notFirstTwo]
  rw [ite_eq_left firstSmall, ite_eq_left nextBounds,
    byte_value secondBound, byte_value thirdBound, scalarIdentity, repack_character]
  rfl

/-- Decoding an original four-byte UTF8 fiber retains its original character.

The original scalar validity bounds the top digit below U+110000. The original
quotient and remainder identities supply the F0 and F4 second-byte restrictions. -/
private theorem decodeLoop_four (character : Char)
    (notAscii : ¬ character.toNat ≤ 0x7F) (notTwo : ¬ character.toNat ≤ 0x7FF)
    (notThree : ¬ character.toNat ≤ 0xFFFF) (retained : List Char) (suffix : List UInt8) :
    decodeLoop (_root_.String.utf8EncodeChar character ++ suffix) retained =
      decodeLoop suffix (character :: retained) := by
  let value := character.toNat
  let first := (value / 262144) % 8 + 0xF0
  let second := (value / 4096) % 64 + 0x80
  let third := (value / 64) % 64 + 0x80
  let fourth := value % 64 + 0x80
  have scalarValid := character.valid
  change value < 0xD800 ∨ (0xDFFF < value ∧ value < 0x110000) at scalarValid
  have valueBound : value < 0x110000 := by omega0
  have low := Division.mod_add_div value 64
  have middle := Division.mod_add_div (value / 64) 64
  have high := Division.mod_add_div (value / 4096) 64
  have top := Division.mod_add_div value 262144
  have base4096 := Division.mod_add_div value 4096
  have lowBound := Nat.mod_lt value (show 0 < 64 from by decide)
  have middleBound := Nat.mod_lt (value / 64) (show 0 < 64 from by decide)
  have highRemainderBound := Nat.mod_lt (value / 4096) (show 0 < 64 from by decide)
  have remainder4096Bound := Nat.mod_lt value (show 0 < 4096 from by decide)
  have remainder262144Bound := Nat.mod_lt value (show 0 < 262144 from by decide)
  have middleIdentity : (value / 64) / 64 = value / 4096 := by omega0
  have highIdentity : (value / 4096) / 64 = value / 262144 := by omega0
  have topBound : value / 262144 < 8 := by omega0
  have quotientReduced := Remainder.mod_eq_of_lt topBound
  have firstBound : first < 256 := by omega0
  have secondBound : second < 256 := by omega0
  have thirdBound : third < 256 := by omega0
  have fourthBound : fourth < 256 := by omega0
  have notFirstAscii : ¬ first < 0x80 := by omega0
  have notFirstInvalid : ¬ first < 0xC2 := by omega0
  have notFirstTwo : ¬ first ≤ 0xDF := by omega0
  have notFirstThree : ¬ first ≤ 0xEF := by omega0
  have firstSmall : first ≤ 0xF4 := by omega0
  have lowerBound : (if first = 0xF0 then 0x90 else 0x80) ≤ second := by
    by_cases retained : first = 0xF0
    · rw [ite_eq_left retained]
      omega0
    · rw [ite_eq_right retained]
      omega0
  have upperBound : second ≤ (if first = 0xF4 then 0x8F else 0xBF) := by
    by_cases retained : first = 0xF4
    · rw [ite_eq_left retained]
      omega0
    · rw [ite_eq_right retained]
      omega0
  have thirdContinuation : continuation (UInt8.ofNat third) := by
    change 0x80 ≤ (UInt8.ofNat third).toNat ∧ (UInt8.ofNat third).toNat ≤ 0xBF
    rw [byte_value thirdBound]
    constructor <;> omega0
  have fourthContinuation : continuation (UInt8.ofNat fourth) := by
    change 0x80 ≤ (UInt8.ofNat fourth).toNat ∧ (UInt8.ofNat fourth).toNat ≤ 0xBF
    rw [byte_value fourthBound]
    constructor <;> omega0
  have nextBounds :
      (if first = 0xF0 then 0x90 else 0x80) ≤ (UInt8.ofNat second).toNat ∧
      (UInt8.ofNat second).toNat ≤ (if first = 0xF4 then 0x8F else 0xBF) ∧
      continuation (UInt8.ofNat third) ∧ continuation (UInt8.ofNat fourth) := by
    rw [byte_value secondBound]
    exact ⟨lowerBound, upperBound, thirdContinuation, fourthContinuation⟩
  have scalarIdentity : (first - 0xF0) * 262144 + (second - 0x80) * 4096 +
      (third - 0x80) * 64 + (fourth - 0x80) = value := by
    have digits := four_byte_digits valueBound
    omega0
  change ¬ character.val.toNat ≤ 0x7F at notAscii
  change ¬ character.val.toNat ≤ 0x7FF at notTwo
  change ¬ character.val.toNat ≤ 0xFFFF at notThree
  rw [_root_.String.utf8EncodeChar, ite_eq_right notAscii, ite_eq_right notTwo, ite_eq_right notThree]
  change decodeLoop (UInt8.ofNat first :: UInt8.ofNat second ::
    UInt8.ofNat third :: UInt8.ofNat fourth :: suffix) retained =
      decodeLoop suffix (character :: retained)
  conv => lhs; unfold decodeLoop
  dsimp only
  rw [byte_value firstBound, ite_eq_right notFirstAscii,
    ite_eq_right notFirstInvalid]
  rw [ite_eq_right notFirstTwo]
  rw [ite_eq_right notFirstThree, ite_eq_left firstSmall]
  rw [ ite_eq_left nextBounds, byte_value secondBound,
    byte_value thirdBound, byte_value fourthBound, scalarIdentity, repack_character]
  rfl

/-- Decoding any original UTF8 character fiber retains its original character.

The four original encoding branches exhaust every Unicode scalar. Each branch
consumes exactly its own original bytes and retains the decoded original suffix. -/
private theorem decodeLoop_character (character : Char) (retained : List Char) (suffix : List UInt8) :
    decodeLoop (_root_.String.utf8EncodeChar character ++ suffix) retained =
      decodeLoop suffix (character :: retained) := by
  by_cases ascii : character.toNat ≤ 0x7F
  · exact decodeLoop_ascii character ascii retained suffix
  · by_cases two : character.toNat ≤ 0x7FF
    · exact decodeLoop_two character ascii two retained suffix
    · by_cases three : character.toNat ≤ 0xFFFF
      · exact decodeLoop_three character ascii two three retained suffix
      · exact decodeLoop_four character ascii two three retained suffix

/-- Decoding an original character encoding retains the exact reverse accumulator.

The original supplied prefix is reversed once at the end. Each supplied scalar
is transferred into that same accumulator, preserving the original list order. -/
private theorem decodeLoop_characters : ∀ (characters retained : List Char),
    decodeLoop (characters.flatMap _root_.String.utf8EncodeChar) retained =
      some (retained.reverse ++ characters)
  | [], retained => by
      change some retained.reverse = some (retained.reverse ++ [])
      rw [Append.append_nil]
  | character :: characters, retained => by
      change decodeLoop (_root_.String.utf8EncodeChar character ++
        characters.flatMap _root_.String.utf8EncodeChar) retained =
          some (retained.reverse ++ (character :: characters))
      rw [decodeLoop_character, decodeLoop_characters characters (character :: retained),
        Reverse.reverse_cons, Append.append_assoc]
      rfl

/-- Decode finite original bytes with one retained reversed-character accumulator.

The tail-recursive loop consumes original byte tails and never recomputes a
prefix. A single original reversal returns the retained scalars in their order. -/
@[expose] public def decodeCharacters (bytes : List UInt8) : Option (List Char) :=
  decodeLoop bytes []

/-- Decoding any original finite character encoding retains that complete list.

The accumulator invariant with the original empty prefix returns every original
character, occurrence and order. No runtime agreement corpus supplies this fact. -/
private theorem decode_characters (characters : List Char) :
    decodeCharacters (characters.flatMap _root_.String.utf8EncodeChar) = some characters :=
  decodeLoop_characters characters []

/-- Encode a retained character list using the original executable byte materializer.

The supplied scalar fibers, finite list order and original materialization loop
are retained exactly, giving the same bytes as the original model encoding. -/
@[expose] public def encode (characters : List Char) : _root_.ByteArray :=
  (characters.flatMap _root_.String.utf8EncodeChar).toByteArray

/-- This executable encoding is the original UTF8 witness encoding.

The equality concerns the same original scalar list and complete original byte
array, rather than a readback approximation or an alternate scalar carrier. -/
public theorem encode_eq_utf8Encode (characters : List Char) :
    encode characters = characters.utf8Encode :=
  Purelib.Data.ByteArray.eq_of_readback_eq
    (Purelib.Data.ByteArray.toList_data_toByteArray _)

/-- Retain the exact original UTF8 encoding witness for the supplied bytes.

The scalar list is executable data and its equation certifies the original bytes.
Its bound and validity proof fields remain those of the original Char carrier. -/
public abbrev Decoded (bytes : _root_.ByteArray) :=
  { characters : List Char // bytes = characters.utf8Encode }

/-- Decode original finite bytes and check the exact retained scalar encoding.

Candidates are computed once from the original byte readback. Structural byte
comparison certifies the original input, without using Core UTF8 decidability. -/
@[expose] public def decode? (bytes : _root_.ByteArray) : Option (Decoded bytes) :=
  match decodeCharacters (Purelib.Data.ByteArray.toList bytes) with
  | none => none
  | some characters =>
      let encoded := encode characters
      match Purelib.Data.ByteArray.decEq bytes encoded with
      | .isFalse _ => none
      | .isTrue same => some ⟨characters, same.trans (encode_eq_utf8Encode characters)⟩

/-- The returned scalar list certifies original-byte UTF8 validity.

The original IsValidUTF8 constructor receives that retained scalar list and its
exact encoding equality, so successful certification cannot accept invalid bytes. -/
public theorem valid {bytes : _root_.ByteArray} (decoded : Decoded bytes) : bytes.IsValidUTF8 :=
  .intro decoded.val decoded.property

/-- Every original finite character encoding succeeds in the certified decoder.

The structural scalar decoder retains the supplied list. Its exact byte check
then succeeds on the same original encoding; the checked equality is proof data. -/
private theorem decode_encoded (characters : List Char) :
    ∃ decoded : Decoded (encode characters),
      decode? (encode characters) = some decoded ∧ decoded.val = characters := by
  cases checked : Purelib.Data.ByteArray.decEq (encode characters) (encode characters) with
  | isFalse different => exact False.elim (different rfl)
  | isTrue same =>
      refine ⟨⟨characters, same.trans (encode_eq_utf8Encode characters)⟩, ?_, rfl⟩
      unfold decode?
      have readback : (encode characters).data.toList =
          characters.flatMap _root_.String.utf8EncodeChar :=
        Purelib.Data.ByteArray.toList_data_toByteArray _
      rw [Purelib.Data.ByteArray.toList_eq_data, readback, decode_characters]
      dsimp only
      rw [checked]

/-- Decoding an original character-list encoding returns that same complete list.

The checked decoder retains every original Unicode scalar, occurrence and order.
Mapping its certified result to the stored list discards only the encoding proof;
no alternate character enumeration or Core String decoder supplies this readback. -/
public theorem decode_utf8Encode (characters : List Char) :
    (decode? characters.utf8Encode).map (fun decoded => decoded.val) = some characters := by
  obtain ⟨decoded, accepted, retained⟩ := decode_encoded characters
  rw [← encode_eq_utf8Encode characters, accepted]
  change some decoded.val = some characters
  exact congrArg some retained

/-- Every input carrying the original UTF8 validity predicate succeeds.

Case elimination retains its displayed finite character list and exact input
encoding equality. The same original input is certified without choosing a witness. -/
public theorem decode_of_valid {bytes : _root_.ByteArray} (retained : bytes.IsValidUTF8) :
    ∃ decoded : Decoded bytes, decode? bytes = some decoded := by
  cases retained with
  | intro characters same =>
      have exactEncoding : bytes = encode characters := same.trans (encode_eq_utf8Encode characters).symm
      cases exactEncoding
      obtain ⟨decoded, accepted, _⟩ := decode_encoded characters
      exact ⟨decoded, accepted⟩

/-- Certified-decoder failure is exactly original UTF8 invalidity.

Success supplies the original validity witness and validity supplies success.
Thus neither a runtime agreement corpus nor a guessed negative predicate is used
as a substitute for all-input acceptance and rejection equivalence. -/
public theorem decode_none_iff (bytes : _root_.ByteArray) :
    decode? bytes = none ↔ ¬ bytes.IsValidUTF8 := by
  constructor
  · intro failed retained
    obtain ⟨decoded, accepted⟩ := decode_of_valid retained
    rw [failed] at accepted
    cases accepted
  · intro invalid
    cases result : decode? bytes with
    | none => rfl
    | some decoded => exact False.elim (invalid (valid decoded))

/-- Decide original-byte UTF8 validity without retaining decoded characters in the result.

Kernel and generated native evaluation consume the same certified decoder:
success supplies its original validity witness and failure supplies its proved
invalidity. The original bytes remain borrowed, and both decision constructors
erase only their proofs. No separate foreign validity override is selected. -/
@[expose] public def decValid
    (bytes : @& _root_.ByteArray) : Decidable bytes.IsValidUTF8 :=
  match decoded : decode? bytes with
  | none => .isFalse ((decode_none_iff bytes).mp decoded)
  | some witness => .isTrue (valid witness)

/-- Natural intervals selected by the original runtime's in-range byte masks. -/
private def widthClass (n : Nat) : Nat :=
  if n < 0xc0 then 1 else if n < 0xe0 then 2
    else if n < 0xf0 then 3 else if n < 0xf8 then 4 else 1

/-- Read the selected UTF8 width from the input's original unsigned byte value. -/
private def leadingWidth (b : UInt8) : Nat := widthClass b.toNat

/-- Read the width of the original bounded byte constructor. -/
private theorem widthClass_nat (n : Nat) (h : n < 256) :
    leadingWidth (UInt8.ofNat n) = widthClass n :=
  congrArg widthClass (byte_value h)

/-- The first byte of an original UTF8 character fiber gives that fiber's length. -/
private theorem width_of_char_head (c : Char) (b : UInt8) (rest : List UInt8)
    (same : String.utf8EncodeChar c = b :: rest) :
    leadingWidth b = (String.utf8EncodeChar c).length := by
  let n := c.val.toNat
  by_cases one : n ≤ 0x7f
  · rw [String.utf8EncodeChar, ite_eq_left one] at same ⊢
    have byteEq := (List.cons.inj same).1
    rw [← byteEq]
    change leadingWidth (UInt8.ofNat n) = 1
    have h : n < 0xc0 := by omega0
    rw [widthClass_nat n (Nat.lt_trans h (by decide)), widthClass, ite_eq_left h]
  · by_cases two : n ≤ 0x7ff
    · rw [String.utf8EncodeChar, ite_eq_right one, ite_eq_left two] at same ⊢
      let first := (n / 64) % 32 + 0xc0
      have byteEq : UInt8.ofNat first = b := (List.cons.inj same).1
      rw [← byteEq]
      change leadingWidth (UInt8.ofNat first) = 2
      have remainder := Nat.mod_lt (n / 64) (show 0 < 32 from by decide)
      have h : first < 0xe0 := by omega0
      have restLow : ¬ first < 0xc0 := by omega0
      rw [widthClass_nat first (Nat.lt_trans h (by decide)), widthClass,
        ite_eq_right restLow, ite_eq_left h]
    · by_cases three : n ≤ 0xffff
      · rw [String.utf8EncodeChar, ite_eq_right one, ite_eq_right two, ite_eq_left three] at same ⊢
        let first := (n / 4096) % 16 + 0xe0
        have byteEq : UInt8.ofNat first = b := (List.cons.inj same).1
        rw [← byteEq]
        change leadingWidth (UInt8.ofNat first) = 3
        have remainder := Nat.mod_lt (n / 4096) (show 0 < 16 from by decide)
        have h : first < 0xf0 := by omega0
        have restLow : ¬ first < 0xc0 := by omega0
        have thirdLow : ¬ first < 0xe0 := by omega0
        rw [widthClass_nat first (Nat.lt_trans h (by decide)), widthClass,
          ite_eq_right restLow, ite_eq_right thirdLow, ite_eq_left h]
      · rw [String.utf8EncodeChar, ite_eq_right one, ite_eq_right two, ite_eq_right three] at same ⊢
        let first := (n / 262144) % 8 + 0xf0
        have byteEq : UInt8.ofNat first = b := (List.cons.inj same).1
        rw [← byteEq]
        change leadingWidth (UInt8.ofNat first) = 4
        have remainder := Nat.mod_lt (n / 262144) (show 0 < 8 from by decide)
        have h : first < 0xf8 := by omega0
        have restLow : ¬ first < 0xc0 := by omega0
        have thirdLow : ¬ first < 0xe0 := by omega0
        have fourthLow : ¬ first < 0xf0 := by omega0
        rw [widthClass_nat first (Nat.lt_trans h (by decide)), widthClass,
          ite_eq_right restLow, ite_eq_right thirdLow, ite_eq_right fourthLow, ite_eq_left h]

/-- A singleton encoding has the same nonempty byte size as its character's original fiber. -/
private theorem char_size (c : Char) : [c].utf8Encode.size = (String.utf8EncodeChar c).length := by
  rw [List.utf8Encode_singleton, List.size_toByteArray]

/-- Each singleton encoding starts with a leading byte. -/
private theorem char_pos (c : Char) : 0 < [c].utf8Encode.size := by
  rw [char_size, String.length_utf8EncodeChar]
  exact Char.utf8Size_pos c

/-- A singleton encoding's leading byte selects its exact byte width. -/
private theorem singleton_width (c : Char) :
    leadingWidth ([c].utf8Encode[0]'(char_pos c)) = [c].utf8Encode.size := by
  have p : 0 < (String.utf8EncodeChar c).length := char_size c ▸ char_pos c
  have same : ([c].utf8Encode[0]'(char_pos c)) = (String.utf8EncodeChar c)[0]'p :=
    (getElem_congr_coll (i := 0) (w := char_pos c) List.utf8Encode_singleton).trans
      List.getElem_toByteArray
  have headWidth : ∀ (bytes : List UInt8) (nonempty : 0 < bytes.length),
      String.utf8EncodeChar c = bytes → leadingWidth bytes[0] = bytes.length := by
    intro bytes nonempty encoding
    cases bytes with
    | nil => exact (Nat.not_lt_zero _ nonempty).elim
    | cons byte rest =>
      change leadingWidth byte = (byte :: rest).length
      rw [← encoding]
      exact width_of_char_head c byte rest encoding
  exact (congrArg leadingWidth same).trans ((headWidth _ p rfl).trans (char_size c).symm)

/-- An input suffix after a complete encoded prefix has an original scalar encoding. -/
private theorem encoded_suffix (leading : List Char) :
    ∀ (all : List Char) (bytes : ByteArray), leading.utf8Encode ++ bytes = all.utf8Encode →
      ∃ suffix : List Char, bytes = suffix.utf8Encode := by
  induction leading with
  | nil =>
    intro all bytes same
    rw [List.utf8Encode_nil, ByteArray.empty_append] at same
    exact ⟨all, same⟩
  | cons c pre ih =>
    intro all bytes same
    cases all with
    | nil =>
      have h := congrArg ByteArray.size same
      rw [List.utf8Encode_cons, ByteArray.size_append, ByteArray.size_append,
        List.utf8Encode_nil, ByteArray.size_empty] at h
      exact (Nat.ne_of_gt (Nat.lt_add_right _ (Nat.lt_add_right _ (char_pos c))) h).elim
    | cons d tail =>
      rw [List.utf8Encode_cons (c := c) (l := pre), List.utf8Encode_cons (c := d) (l := tail),
        ByteArray.append_assoc] at same
      have leftPos : 0 < ([c].utf8Encode ++ (pre.utf8Encode ++ bytes)).size := by
        rw [ByteArray.size_append]
        exact Nat.lt_add_right _ (char_pos c)
      have first := getElem_congr_coll (i := 0) (w := leftPos) same
      have heads := (ByteArray.getElem_append_left (char_pos c)).symm.trans
        (first.trans (ByteArray.getElem_append_left (char_pos d)))
      have widths := (singleton_width c).symm.trans
        ((congrArg leadingWidth heads).trans (singleton_width d))
      exact ih tail bytes (ByteArray.append_inj_right same widths)

/-- The first byte of the original suffix occurs at the previous byte boundary. -/
private theorem first_after_prefix (a b : ByteArray) (offset : Nat) (width : a.size = offset)
    (bound : offset < (a ++ b).size) (positive : 0 < b.size) :
    (a ++ b)[offset]'bound = b[0]'positive := by
  have right := ByteArray.getElem_append_right (h := bound) (Nat.le_of_eq width)
  have zero : offset - a.size = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_eq width.symm)
  exact right.trans (getElem_congr_idx zero)

/-- A valid nonterminal cursor splits the original bytes before their next scalar.

The same single-character encoding supplies the suffix prefix, exact leading
width and finite original byte fibers. -/
private theorem nonterminalScalar_encoding {s : String} {p : String.Pos.Raw} (valid : p.IsValid s)
    (inside : p.byteIdx < s.toByteArray.size) :
    ∃ (pre : List Char) (c : Char) (tail : List Char),
      pre.utf8Encode.size = p.byteIdx ∧
      s.toByteArray = pre.utf8Encode ++ ([c].utf8Encode ++ tail.utf8Encode) ∧
      s.toByteArray.extract p.byteIdx s.toByteArray.size = [c].utf8Encode ++ tail.utf8Encode ∧
      leadingWidth s.toByteArray[p.byteIdx] = [c].utf8Encode.size := by
  obtain ⟨all, input⟩ := s.isValidUTF8
  obtain ⟨pre, prefixBytes⟩ := valid.isValidUTF8_extract_zero
  have good : p.byteIdx ≤ s.toByteArray.size := valid.le_rawEndPos
  have prefixSize : pre.utf8Encode.size = p.byteIdx := by
    have h := congrArg ByteArray.size prefixBytes
    rw [ByteArray.size_extract, Nat.min_eq_left good, Nat.sub_zero] at h
    exact h.symm
  let rest := s.toByteArray.extract p.byteIdx s.toByteArray.size
  have assembled : pre.utf8Encode ++ rest = s.toByteArray := by
    show pre.utf8Encode ++ s.toByteArray.extract p.byteIdx s.toByteArray.size = s.toByteArray
    rw [← prefixBytes, ← ByteArray.extract_eq_extract_append_extract p.byteIdx (Nat.zero_le _) good,
      ByteArray.extract_zero_size]
  obtain ⟨suffix, suffixEq⟩ := encoded_suffix pre all rest (assembled.trans input)
  have original : s.toByteArray = pre.utf8Encode ++ suffix.utf8Encode :=
    assembled.symm.trans (congrArg (fun tail => pre.utf8Encode ++ tail) suffixEq)
  cases suffix with
  | nil =>
    have h := congrArg ByteArray.size original
    rw [ByteArray.size_append, List.utf8Encode_nil, ByteArray.size_empty, Nat.add_zero, prefixSize] at h
    exact (Nat.ne_of_gt inside h).elim
  | cons c tail =>
    rw [List.utf8Encode_cons] at original suffixEq
    have bound : p.byteIdx < (pre.utf8Encode ++ ([c].utf8Encode ++ tail.utf8Encode)).size :=
      Eq.mp (congrArg (fun x : ByteArray => p.byteIdx < x.size) original) inside
    have positive : 0 < ([c].utf8Encode ++ tail.utf8Encode).size := by
      rw [ByteArray.size_append]
      exact Nat.lt_add_right _ (char_pos c)
    have byte := (getElem_congr_coll (i := p.byteIdx) (w := inside) original).trans
      (first_after_prefix _ _ _ prefixSize bound positive)
    have head := byte.trans (ByteArray.getElem_append_left (char_pos c))
    have width := (congrArg leadingWidth head).trans (singleton_width c)
    exact ⟨pre, c, tail, prefixSize, original, suffixEq, width⟩

/-- At a valid nonterminal boundary, the original leading byte selects the next valid boundary.

The original valid prefix and complete input give an exact UTF8 encoding of the
remaining byte suffix. The selected width adds that suffix's first scalar's
entire original UTF8 fiber to the valid prefix. -/
private theorem validSuccessor {s : String} {p : String.Pos.Raw} (valid : p.IsValid s)
    (inside : p.byteIdx < s.toByteArray.size) :
    (⟨p.byteIdx + leadingWidth s.toByteArray[p.byteIdx]⟩ : String.Pos.Raw).IsValid s := by
  obtain ⟨pre, c, tail, prefixSize, original, _, width⟩ := nonterminalScalar_encoding valid inside
  let cut := p.byteIdx + leadingWidth s.toByteArray[p.byteIdx]
  have newSize : (pre ++ [c]).utf8Encode.size = cut := by
    show (pre ++ [c]).utf8Encode.size = p.byteIdx + leadingWidth s.toByteArray[p.byteIdx]
    rw [List.utf8Encode_append, ByteArray.size_append, prefixSize, width]
  have newBytes : s.toByteArray = (pre ++ [c]).utf8Encode ++ tail.utf8Encode := by
    rw [original, List.utf8Encode_append, ByteArray.append_assoc]
  apply String.Pos.Raw.isValid_iff_isValidUTF8_extract_zero.mpr
  change cut ≤ s.toByteArray.size ∧ (s.toByteArray.extract 0 cut).IsValidUTF8
  constructor
  · rw [newBytes, ByteArray.size_append, newSize]
    exact Nat.le_add_right _ _
  · rw [newBytes, ByteArray.extract_append_eq_left newSize.symm]
    exact ByteArray.isValidUTF8_utf8Encode

/-- An original encoded byte exposes its residue below the displayed mask width. -/
private theorem byte_payload {digit modulus factor : Nat} (bounded : digit < modulus)
    (fits : digit + modulus * factor < 256) :
    (UInt8.ofNat (digit + modulus * factor)).toNat % modulus = digit := by
  rw [byte_value fits, Nat.add_comm, Remainder.mul_add_mod, Remainder.mod_eq_of_lt bounded]

/-- A continuation byte retains its original six-bit payload. -/
private theorem continuation_payload {digit : Nat} (bounded : digit < 64) :
    continuation (UInt8.ofNat (digit + 0x80)) ∧
      (UInt8.ofNat (digit + 0x80)).toNat % 64 = digit := by
  have fits : digit + 0x80 < 256 := by omega0
  refine ⟨?_, byte_payload (modulus := 64) (factor := 2) bounded fits⟩
  change 0x80 ≤ (UInt8.ofNat (digit + 0x80)).toNat ∧ (UInt8.ofNat (digit + 0x80)).toNat ≤ 0xbf
  rw [byte_value fits]
  constructor <;> omega0

/-- The original scalar encoding satisfies the selected UTF-8 get branch.

Leading-byte intervals and continuation widths select the original reads.
The high-prefix inequalities are the acceptance guards of the two-, three-,
and four-byte branches. The disjoint base-64 digits recover the same scalar
value without a second decoder or a Core bitwise proof dependency. -/
private abbrev ScalarGet (character : Char) (bytes : List UInt8) : Prop :=
  match bytes with
  | [a] => a.toNat < 0x80 ∧ a.toNat = character.toNat
  | [a, b] =>
      0xc0 ≤ a.toNat ∧ a.toNat < 0xe0 ∧ continuation b ∧
      0x80 ≤ (a.toNat % 32) * 64 ∧ (a.toNat % 32) * 64 + b.toNat % 64 = character.toNat
  | [a, b, c] =>
      0xe0 ≤ a.toNat ∧ a.toNat < 0xf0 ∧ continuation b ∧ continuation c ∧
      let high := (a.toNat % 16) * 4096
      let upper := high + (b.toNat % 64) * 64
      0x800 ≤ upper ∧ (upper < 0xd800 ∨ 0xdfff < high) ∧
        upper + c.toNat % 64 = character.toNat
  | [a, b, c, d] =>
      0xf0 ≤ a.toNat ∧ a.toNat < 0xf8 ∧ continuation b ∧ continuation c ∧ continuation d ∧
      let upper := (a.toNat % 8) * 262144 + (b.toNat % 64) * 4096
      0x10000 ≤ upper ∧ upper < 0x110000 ∧
        upper + (c.toNat % 64) * 64 + d.toNat % 64 = character.toNat
  | _ => False

/-- The original ASCII encoding satisfies its selected scalar rule. -/
private theorem scalarGet_one (character : Char)
    (ascii : character.val.toNat ≤ 0x7f) :
    ScalarGet character (String.utf8EncodeChar character) := by
  let n := character.val.toNat
  unfold ScalarGet
  rw [String.utf8EncodeChar, ite_eq_left ascii]
  change (UInt8.ofNat n).toNat < 0x80 ∧ (UInt8.ofNat n).toNat = n
  have size : n < 256 := by omega0
  rw [byte_value size]
  exact ⟨Nat.lt_succ_of_le ascii, rfl⟩

/-- The original two-byte encoding satisfies its selected scalar rule. -/
private theorem scalarGet_two (character : Char)
    (ascii : ¬ character.val.toNat ≤ 0x7f) (two : character.val.toNat ≤ 0x7ff) :
    ScalarGet character (String.utf8EncodeChar character) := by
  let n := character.val.toNat
  unfold ScalarGet
  let a := (n / 64) % 32 + 0xc0
  let b := n % 64 + 0x80
  have high := Nat.mod_lt (n / 64) (show 0 < 32 by decide)
  have low := Nat.mod_lt n (show 0 < 64 by decide)
  have aSize : a < 256 := by omega0
  have aBits : (UInt8.ofNat a).toNat % 32 = (n / 64) % 32 :=
    byte_payload (factor := 6) high aSize
  have bRead := continuation_payload low
  have result := two_byte_digits (show n < 2048 by omega0)
  rw [String.utf8EncodeChar, ite_eq_right ascii, ite_eq_left two]
  dsimp only
  change 0xc0 ≤ (UInt8.ofNat a).toNat ∧ (UInt8.ofNat a).toNat < 0xe0 ∧
    continuation (UInt8.ofNat b) ∧ 0x80 ≤ ((UInt8.ofNat a).toNat % 32) * 64 ∧ _ = n
  rw [aBits, bRead.2, byte_value aSize]
  exact ⟨by omega0, by omega0, bRead.1, by omega0, result⟩

/-- The original three-byte encoding satisfies its selected scalar rule. -/
private theorem scalarGet_three (character : Char)
    (ascii : ¬ character.val.toNat ≤ 0x7f) (two : ¬ character.val.toNat ≤ 0x7ff)
    (three : character.val.toNat ≤ 0xffff) :
    ScalarGet character (String.utf8EncodeChar character) := by
  let n := character.val.toNat
  unfold ScalarGet
  let a := (n / 4096) % 16 + 0xe0
  let b := (n / 64) % 64 + 0x80
  let c := n % 64 + 0x80
  have high := Nat.mod_lt (n / 4096) (show 0 < 16 by decide)
  have middle := Nat.mod_lt (n / 64) (show 0 < 64 by decide)
  have low := Nat.mod_lt n (show 0 < 64 by decide)
  have aSize : a < 256 := by omega0
  have aBits : (UInt8.ofNat a).toNat % 16 = (n / 4096) % 16 :=
    byte_payload (factor := 14) high aSize
  have bRead := continuation_payload middle
  have cRead := continuation_payload low
  have result := three_byte_digits (show n < 65536 by omega0)
  have decomposition := Division.mod_add_div n 4096
  have remainder := Nat.mod_lt n (show 0 < 4096 by decide)
  have highSize : n / 4096 < 16 := by omega0
  have highExact := Remainder.mod_eq_of_lt highSize
  have unicode := character.valid
  change n < 0xd800 ∨ (0xdfff < n ∧ n < 0x110000) at unicode
  rw [String.utf8EncodeChar, ite_eq_right ascii, ite_eq_right two, ite_eq_left three]
  dsimp only
  change 0xe0 ≤ (UInt8.ofNat a).toNat ∧ (UInt8.ofNat a).toNat < 0xf0 ∧
    continuation (UInt8.ofNat b) ∧ continuation (UInt8.ofNat c) ∧
    0x800 ≤ ((UInt8.ofNat a).toNat % 16) * 4096 + ((UInt8.ofNat b).toNat % 64) * 64 ∧
    (_ ∨ _) ∧ _ = n
  rw [aBits, bRead.2, cRead.2, byte_value aSize]
  refine ⟨by omega0, by omega0, bRead.1, cRead.1, by omega0, ?_, result⟩
  cases unicode with
  | inl lower => exact Or.inl (by omega0)
  | inr higher => exact Or.inr (by omega0)

/-- The original four-byte encoding satisfies its selected scalar rule. -/
private theorem scalarGet_four (character : Char)
    (ascii : ¬ character.val.toNat ≤ 0x7f) (two : ¬ character.val.toNat ≤ 0x7ff)
    (three : ¬ character.val.toNat ≤ 0xffff) :
    ScalarGet character (String.utf8EncodeChar character) := by
  let n := character.val.toNat
  unfold ScalarGet
  let a := (n / 262144) % 8 + 0xf0
  let b := (n / 4096) % 64 + 0x80
  let c := (n / 64) % 64 + 0x80
  let d := n % 64 + 0x80
  have high := Nat.mod_lt (n / 262144) (show 0 < 8 by decide)
  have upper := Nat.mod_lt (n / 4096) (show 0 < 64 by decide)
  have middle := Nat.mod_lt (n / 64) (show 0 < 64 by decide)
  have low := Nat.mod_lt n (show 0 < 64 by decide)
  have aSize : a < 256 := by omega0
  have aBits : (UInt8.ofNat a).toNat % 8 = (n / 262144) % 8 :=
    byte_payload (factor := 30) high aSize
  have bRead := continuation_payload upper
  have cRead := continuation_payload middle
  have dRead := continuation_payload low
  have unicode := character.valid
  change n < 0xd800 ∨ (0xdfff < n ∧ n < 0x110000) at unicode
  have result := four_byte_digits (show n < 0x110000 by omega0)
  rw [String.utf8EncodeChar, ite_eq_right ascii, ite_eq_right two, ite_eq_right three]
  dsimp only
  change 0xf0 ≤ (UInt8.ofNat a).toNat ∧ (UInt8.ofNat a).toNat < 0xf8 ∧
    continuation (UInt8.ofNat b) ∧ continuation (UInt8.ofNat c) ∧ continuation (UInt8.ofNat d) ∧
    0x10000 ≤ ((UInt8.ofNat a).toNat % 8) * 262144 + ((UInt8.ofNat b).toNat % 64) * 4096 ∧
    _ < 0x110000 ∧ _ = n
  rw [aBits, bRead.2, cRead.2, dRead.2, byte_value aSize]
  exact ⟨by omega0, by omega0, bRead.1, cRead.1, dRead.1, by omega0, by omega0, result⟩

/-- The original encoding of each character satisfies its selected scalar rule. -/
private theorem scalarGet_arithmetic (character : Char) :
    ScalarGet character (String.utf8EncodeChar character) := by
  by_cases ascii : character.val.toNat ≤ 0x7f
  · exact scalarGet_one character ascii
  · by_cases two : character.val.toNat ≤ 0x7ff
    · exact scalarGet_two character ascii two
    · by_cases three : character.val.toNat ≤ 0xffff
      · exact scalarGet_three character ascii two three
      · exact scalarGet_four character ascii two three

section
open _root_.ByteArray.utf8DecodeChar?

/-- A zero low operand leaves the original natural-number OR unchanged. -/
private theorem orZero (n : Nat) : n ||| 0 = n := by
  change Nat.bitwise Bool.or n 0 = n
  unfold Nat.bitwise
  split
  · rename_i zero
    exact zero.symm
  · rfl

/-- The original natural OR joins a shifted high word and an independent low word. -/
private theorem or_aligned (a b bits : Nat) (fits : b < 2 ^ bits) :
    (a * 2 ^ bits) ||| b = a * 2 ^ bits + b := by
  induction bits generalizing a b with
  | zero =>
    have zero : b = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ fits)
    rw [zero, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
    exact orZero a
  | succ bits ih =>
    let high := a * 2 ^ bits
    have scaled : a * 2 ^ (bits + 1) = high * 2 := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [scaled]
    have hf : b / 2 < 2 ^ bits := by
      have mulLess : b / 2 * 2 < 2 ^ bits * 2 :=
        Nat.lt_of_le_of_lt (Nat.div_mul_le_self b 2) (Nat.pow_succ 2 bits ▸ fits)
      exact Nat.lt_of_not_ge (fun le => Nat.not_le_of_gt mulLess (Nat.mul_le_mul_right 2 le))
    have hm : (high * 2) % 2 = 0 := Nat.mul_mod_left high 2
    have hd : high * 2 / 2 = high := Nat.mul_div_cancel high (by decide)
    have joined : Nat.bitwise Bool.or high (b / 2) = high + b / 2 := ih a (b / 2) hf
    have tail : b % 2 + 2 * (b / 2) = b := Nat.mod_add_div b 2
    change Nat.bitwise Bool.or (high * 2) b = high * 2 + b
    unfold Nat.bitwise
    split
    · rename_i zero
      rw [zero, Nat.zero_add]
      rfl
    · split
      · rename_i zero
        rw [zero, Nat.add_zero]
        rfl
      · dsimp only
        rw [hm, hd, joined]
        change (if decide (b % 2 = 1) = true then high + b / 2 + (high + b / 2) + 1
          else high + b / 2 + (high + b / 2)) = high * 2 + b
        split
        · rename_i set
          rw [of_decide_eq_true set] at tail
          calc
            _ = high * 2 + (1 + 2 * (b / 2)) := by
              simp only [Nat.mul_two, Nat.two_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, -eq_self, -iff_self]
              rfl
            _ = _ := congrArg (high * 2 + ·) tail
        · rename_i unset
          have one : b % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt b (by decide))
          have zero : b % 2 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
            (Nat.lt_of_le_of_ne one (fun h => unset (decide_eq_true h))))
          rw [zero, Nat.zero_add] at tail
          calc
            _ = high * 2 + 2 * (b / 2) := by
              simp only [Nat.mul_two, Nat.two_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, -eq_self, -iff_self]
              rfl
            _ = _ := congrArg (high * 2 + ·) tail

/-- Scalar wire-byte facts depend on the original byte alone. -/
private theorem wireByte (byte : UInt8) :
    (byte.toNat < 128 → parseFirstByte byte = .done) ∧
    (192 ≤ byte.toNat → byte.toNat < 224 → parseFirstByte byte = .oneMore) ∧
    (224 ≤ byte.toNat → byte.toNat < 240 → parseFirstByte byte = .twoMore) ∧
    (240 ≤ byte.toNat → byte.toNat < 248 → parseFirstByte byte = .threeMore) ∧
    (128 ≤ byte.toNat → byte.toNat ≤ 191 → byte.isUTF8ContinuationByte = true) ∧
    ((byte &&& 31).toNat = byte.toNat % 32) ∧
    ((byte &&& 15).toNat = byte.toNat % 16) ∧
    ((byte &&& 7).toNat = byte.toNat % 8) ∧
    ((byte &&& 63).toNat = byte.toNat % 64) := by
  let : DecidableEq FirstByte := fun first second => by
    cases first <;> cases second <;> first
      | exact isTrue rfl
      | exact isFalse (fun impossible => FirstByte.noConfusion impossible)
  have byteTable : ∀ high low : Fin 16,
      let b := UInt8.ofNat (16 * high.val + low.val)
      (b.toNat < 128 → parseFirstByte b = .done) ∧
      (192 ≤ b.toNat → b.toNat < 224 → parseFirstByte b = .oneMore) ∧
      (224 ≤ b.toNat → b.toNat < 240 → parseFirstByte b = .twoMore) ∧
      (240 ≤ b.toNat → b.toNat < 248 → parseFirstByte b = .threeMore) ∧
      (128 ≤ b.toNat → b.toNat ≤ 191 → b.isUTF8ContinuationByte = true) ∧
      ((b &&& 31).toNat = b.toNat % 32) ∧
      ((b &&& 15).toNat = b.toNat % 16) ∧
      ((b &&& 7).toNat = b.toNat % 8) ∧
      ((b &&& 63).toNat = b.toNat % 64) := by decide
  have highBound : byte.toNat / 16 < 16 := by
    apply Nat.lt_of_not_ge
    intro exceeds
    exact Nat.not_le_of_gt byte.toBitVec.isLt
      (Nat.le_trans (Nat.mul_le_mul_right 16 exceeds) (Nat.div_mul_le_self byte.toNat 16))
  let high : Fin 16 := ⟨byte.toNat / 16, highBound⟩
  let low : Fin 16 := ⟨byte.toNat % 16, Nat.mod_lt _ (by decide)⟩
  have digits : 16 * high.val + low.val = byte.toNat :=
    (Nat.add_comm _ _).trans (Nat.mod_add_div _ _)
  have original : UInt8.ofNat byte.toNat = byte := by
    cases byte with
    | ofBitVec bits =>
      cases bits with
      | ofFin index =>
        exact congrArg UInt8.ofBitVec
          (congrArg BitVec.ofFin (Fin.ext (Nat.mod_eq_of_lt index.isLt)))
  exact ((congrArg UInt8.ofNat digits).trans original) ▸ byteTable high low

/-- Widening an original byte before shifting uses the same exact payload. -/
private theorem shiftedByte (b : UInt8) (bits : UInt32) (small : bits.toNat ≤ 18) :
    (b.toUInt32 <<< bits).toNat = b.toNat * 2 ^ bits.toNat := by
  have belowWord : bits.toNat < 32 := Nat.lt_of_le_of_lt small (by decide)
  rw [UInt32.toNat_shiftLeft, Nat.mod_eq_of_lt belowWord, Nat.shiftLeft_eq, UInt8.toNat_toUInt32]
  refine Nat.mod_eq_of_lt ?_
  have bounded : b.toNat * 2 ^ bits.toNat < 256 * 2 ^ 18 :=
    Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right b.toBitVec.isLt (Nat.two_pow_pos _))
      (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_right (by decide) small))
  exact Nat.lt_trans bounded (by decide)

/-- Combining two original words with disjoint occupied positions adds their payloads. -/
private theorem wordJoin (hi lo : UInt32) (a bits : Nat)
    (high : hi.toNat = a * 2 ^ bits) (small : lo.toNat < 2 ^ bits) :
    (hi ||| lo).toNat = a * 2 ^ bits + lo.toNat := by
  have projected : (hi ||| lo).toNat = hi.toNat ||| lo.toNat := rfl
  rw [projected, high]
  exact or_aligned a lo.toNat bits small

/-- Multiplication distributes over the original sum by structural recursion. -/
private theorem addMul (a b : Nat) : ∀ c : Nat, (a + b) * c = a * c + b * c
  | 0 => rfl
  | c + 1 => by
    rw [Nat.mul_succ, Nat.mul_succ a, Nat.mul_succ b, addMul a b c]
    simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, -eq_self, -iff_self]
    rfl

/-- Joining an original six-bit lane preserves the prefix and the common shift. -/
private theorem appendLane {high low : UInt32} {prefixDigit nextDigit shift : Nat}
    (prefixValue : high.toNat = prefixDigit * 2 ^ (6 + shift))
    (nextValue : low.toNat = nextDigit * 2 ^ shift) (fits : nextDigit < 64) :
    (high ||| low).toNat = (prefixDigit * 64 + nextDigit) * 2 ^ shift := by
  have radix : 2 ^ (6 + shift) = 64 * 2 ^ shift := Nat.pow_add 2 6 shift
  have bound : low.toNat < 2 ^ (6 + shift) :=
    (nextValue.symm ▸ radix.symm ▸ Nat.mul_lt_mul_of_pos_right fits (Nat.two_pow_pos _))
  rw [wordJoin high low prefixDigit (6 + shift) prefixValue bound, nextValue, radix, addMul, Nat.mul_assoc]

/-- Read the original masked byte at the selected bit offset. -/
private theorem maskedShift (byte mask : UInt8) (shift : UInt32) {payload : Nat}
    (fits : shift.toNat ≤ 18) (masked : (byte &&& mask).toNat = payload) :
    ((byte &&& mask).toUInt32 <<< shift).toNat = payload * 2 ^ shift.toNat :=
  (shiftedByte _ shift fits).trans (congrArg (· * 2 ^ shift.toNat) masked)

/-- Read the original unshifted continuation-byte payload. -/
private theorem tailPayload (byte : UInt8) :
    (byte &&& 63).toUInt32.toNat = (byte.toNat % 64) * 2 ^ 0 := by
  rw [Nat.pow_zero, Nat.mul_one]
  exact (UInt8.toNat_toUInt32 _).trans (wireByte byte).2.2.2.2.2.2.2.2

/-- The original two-byte assembler combines its two payloads positionally. -/
private theorem assemble_two_value (a b : UInt8) :
    (assemble₂Unchecked a b).toNat = (a.toNat % 32) * 64 + b.toNat % 64 := by
  have value := appendLane (shift := 0) (maskedShift a 31 6 (by decide) (wireByte a).2.2.2.2.2.1)
    (tailPayload b) (Nat.mod_lt _ (by decide))
  exact value.trans (Nat.mul_one _)

/-- The original three-byte assembler combines its three payloads positionally. -/
private theorem assemble_three_value (a b c : UInt8) :
    (assemble₃Unchecked a b c).toNat = (a.toNat % 16) * 4096 + (b.toNat % 64) * 64 + c.toNat % 64 := by
  have a' := maskedShift a 15 12 (by decide) (wireByte a).2.2.2.2.2.2.1
  have b' := maskedShift b 63 6 (by decide) (wireByte b).2.2.2.2.2.2.2.2
  have joined := appendLane (shift := 6) a' b' (Nat.mod_lt _ (by decide))
  have value := appendLane (shift := 0) joined (tailPayload c) (Nat.mod_lt _ (by decide))
  apply value.trans
  simp only [Nat.pow_zero, Nat.mul_one, addMul, Nat.mul_assoc, -eq_self, -iff_self]
  rfl

/-- The original four-byte assembler combines its four payloads positionally. -/
private theorem assemble_four_value (a b c d : UInt8) :
    (assemble₄Unchecked a b c d).toNat =
      (a.toNat % 8) * 262144 + (b.toNat % 64) * 4096 + (c.toNat % 64) * 64 + d.toNat % 64 := by
  have a' := maskedShift a 7 18 (by decide) (wireByte a).2.2.2.2.2.2.2.1
  have b' := maskedShift b 63 12 (by decide) (wireByte b).2.2.2.2.2.2.2.2
  have c' := maskedShift c 63 6 (by decide) (wireByte c).2.2.2.2.2.2.2.2
  have first := appendLane (shift := 12) a' b' (Nat.mod_lt _ (by decide))
  have second := appendLane (shift := 6) first c' (Nat.mod_lt _ (by decide))
  have value := appendLane (shift := 0) second (tailPayload d) (Nat.mod_lt _ (by decide))
  apply value.trans
  simp only [Nat.pow_zero, Nat.mul_one, addMul, Nat.mul_assoc, -eq_self, -iff_self]
  rfl

/-- Read the original continuation-byte proposition as its original Boolean check. -/
private theorem byteContinuation (b : UInt8) (lo : 128 ≤ b.toNat) (hi : b.toNat ≤ 191) :
    b.isUTF8ContinuationByte = true := (wireByte b).2.2.2.2.1 lo hi

/-- The one-byte checked Core assembler reads the same scalar. -/
private theorem assembledOne (c : Char) (a : UInt8)
    (ascii : a.toNat < 128) (value : a.toNat = c.toNat) :
    ∃ tag : parseFirstByte a = .done, assemble₁ a tag = some c := by
  refine ⟨(wireByte a).1 ascii, ?_⟩
  unfold assemble₁
  apply congrArg some
  apply Char.ext
  apply scalar_eq
  exact (UInt8.toNat_toUInt32 _).trans value

/-- The two-byte checked Core assembler reads the same scalar from accepted bytes. -/
private theorem assembledTwo (c : Char) (a b : UInt8)
    (lo : 128 ≤ b.toNat) (hi : b.toNat ≤ 191)
    (size : 128 ≤ (a.toNat % 32) * 64)
    (value : (a.toNat % 32) * 64 + b.toNat % 64 = c.toNat) :
    assemble₂ a b = some c := by
  have same : assemble₂Unchecked a b = c.val := scalar_eq ((assemble_two_value a b).trans value)
  have sizeC : 128 ≤ c.toNat := value ▸ Nat.le_trans size (Nat.le_add_right _ _)
  have guard : ¬assemble₂Unchecked a b < 0x80 := by
    rw [same]
    exact Nat.not_lt_of_ge sizeC
  unfold assemble₂
  rw [byteContinuation b lo hi]
  rw [ite_eq_right (by decide : ¬(!true) = true), ite_eq_right guard]
  apply congrArg some
  exact Char.ext same

/-- The three-byte checked Core assembler reads the same scalar from accepted bytes. -/
private theorem assembledThree (c : Char) (a b d : UInt8)
    (loB : 128 ≤ b.toNat) (hiB : b.toNat ≤ 191) (loD : 128 ≤ d.toNat) (hiD : d.toNat ≤ 191)
    (size : 2048 ≤ (a.toNat % 16) * 4096 + (b.toNat % 64) * 64)
    (value : (a.toNat % 16) * 4096 + (b.toNat % 64) * 64 + d.toNat % 64 = c.toNat) :
    assemble₃ a b d = some c := by
  have same : assemble₃Unchecked a b d = c.val := scalar_eq ((assemble_three_value a b d).trans value)
  have sizeC : 2048 ≤ c.toNat := value ▸ Nat.le_trans size (Nat.le_add_right _ _)
  have smaller : ¬assemble₃Unchecked a b d < 0x800 := by
    rw [same]
    exact Nat.not_lt_of_ge sizeC
  have surr : ¬(0xd800 ≤ assemble₃Unchecked a b d ∧ assemble₃Unchecked a b d ≤ 0xdfff) := by
    rw [same]
    intro bad
    exact c.valid.elim (fun low => Nat.not_lt_of_ge bad.1 low)
      (fun high => Nat.not_lt_of_ge bad.2 high.1)
  unfold assemble₃
  rw [byteContinuation b loB hiB, byteContinuation d loD hiD]
  rw [ite_eq_right (by decide : ¬(!true || !true) = true), ite_eq_right smaller, dite_eq_right surr]
  apply congrArg some
  exact Char.ext same

/-- The four-byte checked Core assembler reads the same scalar from accepted bytes. -/
private theorem assembledFour (c : Char) (a b d e : UInt8)
    (loB : 128 ≤ b.toNat) (hiB : b.toNat ≤ 191) (loD : 128 ≤ d.toNat) (hiD : d.toNat ≤ 191)
    (loE : 128 ≤ e.toNat) (hiE : e.toNat ≤ 191)
    (size : 65536 ≤ (a.toNat % 8) * 262144 + (b.toNat % 64) * 4096)
    (value : (a.toNat % 8) * 262144 + (b.toNat % 64) * 4096 + (d.toNat % 64) * 64 + e.toNat % 64 = c.toNat) :
    assemble₄ a b d e = some c := by
  have same : assemble₄Unchecked a b d e = c.val := scalar_eq ((assemble_four_value a b d e).trans value)
  have sizeC : 65536 ≤ c.toNat := value ▸ Nat.le_trans size
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have smaller : ¬assemble₄Unchecked a b d e < 0x10000 := by
    rw [same]
    exact Nat.not_lt_of_ge sizeC
  have largest : ¬0x10ffff < assemble₄Unchecked a b d e := by
    rw [same]
    have below : c.toNat < 0x110000 :=
      c.valid.elim (fun low => Nat.lt_trans low (by decide : 55296 < 0x110000)) (fun high => high.2)
    exact Nat.not_lt_of_ge (Nat.le_of_lt_succ below)
  unfold assemble₄
  rw [byteContinuation b loB hiB, byteContinuation d loD hiD, byteContinuation e loE hiE]
  rw [ite_eq_right (by decide : ¬(!true || !true || !true) = true)]
  rw [dite_eq_right smaller, dite_eq_right largest]
  apply congrArg some
  exact Char.ext same

/-- One original list-decoder step consumes the bytes of the selected scalar. -/
private theorem listHeadOfScalar (c : Char) (headBytes suffix : List UInt8) (selected : ScalarGet c headBytes) :
    String.Internal.utf8DecodeList (headBytes ++ suffix) = c :: String.Internal.utf8DecodeList suffix := by
  cases headBytes with
  | nil => exact False.elim selected
  | cons a bs =>
    cases bs with
    | nil =>
      obtain ⟨ascii, value⟩ := selected
      obtain ⟨tag, decoded⟩ := assembledOne c a ascii value
      change String.Internal.utf8DecodeList (a :: suffix) = _
      delta String.Internal.utf8DecodeList
      dsimp only [List.brecOn, List.brecOn.go, String.Internal.utf8DecodeList._f]
      split <;> rename_i actual
      all_goals first
        | rw [decoded]
        | rw [tag] at actual
          exact FirstByte.noConfusion actual
    | cons b bs =>
      cases bs with
      | nil =>
        obtain ⟨lo, hi, ⟨bLo, bHi⟩, size, value⟩ := selected
        have tag := (wireByte a).2.1 lo hi
        have decoded := assembledTwo c a b bLo bHi size value
        change String.Internal.utf8DecodeList (a :: b :: suffix) = _
        delta String.Internal.utf8DecodeList
        dsimp only [List.brecOn, List.brecOn.go, String.Internal.utf8DecodeList._f]
        split <;> rename_i actual
        all_goals first
          | rw [decoded]
          | rw [tag] at actual
            exact FirstByte.noConfusion actual
      | cons d ds =>
        cases ds with
        | nil =>
          obtain ⟨lo, hi, ⟨bLo, bHi⟩, ⟨dLo, dHi⟩, size, _, value⟩ := selected
          have tag := (wireByte a).2.2.1 lo hi
          have decoded := assembledThree c a b d bLo bHi dLo dHi size value
          change String.Internal.utf8DecodeList (a :: b :: d :: suffix) = _
          delta String.Internal.utf8DecodeList
          dsimp only [List.brecOn, List.brecOn.go, String.Internal.utf8DecodeList._f]
          split <;> rename_i actual
          all_goals first
            | rw [decoded]
            | rw [tag] at actual
              exact FirstByte.noConfusion actual
        | cons e es =>
          cases es with
          | nil =>
            obtain ⟨lo, hi, ⟨bLo, bHi⟩, ⟨dLo, dHi⟩, ⟨eLo, eHi⟩, size, _, value⟩ := selected
            have tag := (wireByte a).2.2.2.1 lo hi
            have decoded := assembledFour c a b d e bLo bHi dLo dHi eLo eHi size value
            change String.Internal.utf8DecodeList (a :: b :: d :: e :: suffix) = _
            delta String.Internal.utf8DecodeList
            dsimp only [List.brecOn, List.brecOn.go, String.Internal.utf8DecodeList._f]
            split <;> rename_i actual
            all_goals first
              | rw [decoded]
              | rw [tag] at actual
                exact FirstByte.noConfusion actual
          | cons f fs => exact False.elim selected

/-- The encoded head decodes to the original scalar followed by the unchanged suffix. -/
private theorem encoded_list_head (c : Char) (suffix : List UInt8)
    (selected : ScalarGet c (String.utf8EncodeChar c)) :
    String.Internal.utf8DecodeList (String.utf8EncodeChar c ++ suffix) =
      c :: String.Internal.utf8DecodeList suffix :=
  listHeadOfScalar c _ suffix selected

/-- The original list decoder inverts a complete original encoded list. -/
private theorem toList_ofList (characters : List Char) :
    (String.ofList characters).toList = characters := by
  change String.Internal.utf8DecodeList (characters.flatMap String.utf8EncodeChar) = characters
  induction characters with
  | nil => rfl
  | cons c cs ih =>
    change String.Internal.utf8DecodeList
      (String.utf8EncodeChar c ++ cs.flatMap String.utf8EncodeChar) = c :: cs
    rw [encoded_list_head c _ (scalarGet_arithmetic c), ih]

end

/-- At a valid byte boundary, the original suffix selects the entire fiber of its next scalar.

The leading width bounds the entire slice. Its finite decoder and scalar
arithmetic use the same fiber of the original string. -/
private theorem scalarFiber {s : String} {p : Pos.Raw} (valid : p.IsValid s)
    (inside : p.byteIdx < s.toByteArray.size) (character : Char) (tail : List Char)
    (rest : s.toByteArray.extract p.byteIdx s.toByteArray.size = [character].utf8Encode ++ tail.utf8Encode)
    (width : leadingWidth s.toByteArray[p.byteIdx] = [character].utf8Encode.size) :
    let count := leadingWidth s.toByteArray[p.byteIdx]
    let bytes := s.toByteArray.extract p.byteIdx (p.byteIdx + count)
    p.byteIdx + count ≤ s.toByteArray.size ∧
      bytes = [character].utf8Encode ∧
      (decode? bytes).map (fun decoded => decoded.val) = some [character] ∧
      ScalarGet character (Purelib.Data.ByteArray.toList bytes) := by
  let k := leadingWidth s.toByteArray[p.byteIdx]
  have bounded : p.byteIdx + k ≤ s.toByteArray.size := (validSuccessor valid inside).le_rawEndPos
  have frame : (s.toByteArray.extract p.byteIdx s.toByteArray.size).extract 0 k =
      s.toByteArray.extract p.byteIdx (p.byteIdx + k) := by
    rw [ByteArray.extract_extract, Nat.add_zero, Nat.min_eq_left bounded]
  have bytes : s.toByteArray.extract p.byteIdx (p.byteIdx + k) = [character].utf8Encode := by
    rw [← frame, rest]
    exact ByteArray.extract_append_eq_left width
  refine ⟨bounded, bytes, ?_, ?_⟩
  · change (decode? (s.toByteArray.extract p.byteIdx (p.byteIdx + k))).map (fun decoded => decoded.val) =
      some [character]
    rw [bytes]
    exact decode_utf8Encode [character]
  · change ScalarGet character (Purelib.Data.ByteArray.toList
      (s.toByteArray.extract p.byteIdx (p.byteIdx + k)))
    rw [bytes, List.utf8Encode_singleton, Purelib.Data.ByteArray.toList_eq_data,
      Purelib.Data.ByteArray.toList_data_toByteArray]
    exact scalarGet_arithmetic character

/-- The exact original byte slice at a valid nonterminal cursor encodes its next scalar.

The leading width bounds the entire slice. The finite decoder of that slice
returns the original scalar. The same original slice satisfies the selected
scalar arithmetic branch. -/
private theorem validScalarAt {s : String} {p : String.Pos.Raw} (valid : p.IsValid s)
    (inside : p.byteIdx < s.toByteArray.size) :
    ∃ character : Char,
      let width := leadingWidth s.toByteArray[p.byteIdx]
      let bytes := s.toByteArray.extract p.byteIdx (p.byteIdx + width)
      width = [character].utf8Encode.size ∧
      p.byteIdx + width ≤ s.toByteArray.size ∧
      bytes = [character].utf8Encode ∧
      (decode? bytes).map (fun decoded => decoded.val) = some [character] ∧
      ScalarGet character (Purelib.Data.ByteArray.toList bytes) := by
  obtain ⟨_, character, tail, _, _, rest, width⟩ := nonterminalScalar_encoding valid inside
  exact ⟨character, width, scalarFiber valid inside character tail rest width⟩

/-- An indexed byte in the scalar slice is the byte at the same offset in the original input. -/
private theorem scalarFiber_getElem {s : String} {p : String.Pos.Raw} {width offset : Nat}
    {character : Char} (bytes : s.toByteArray.extract p.byteIdx (p.byteIdx + width) = [character].utf8Encode)
    (inFiber : offset < [character].utf8Encode.size) :
    ∃ inOriginal : p.byteIdx + offset < s.toByteArray.size,
      s.toByteArray[p.byteIdx + offset] = ([character].utf8Encode)[offset] := by
  have inSlice : offset < (s.toByteArray.extract p.byteIdx (p.byteIdx + width)).size :=
    Eq.mp (congrArg (fun array : _root_.ByteArray => offset < array.size) bytes.symm) inFiber
  exact ⟨ByteArray.getElem_extract_aux inSlice,
    (ByteArray.getElem_extract inSlice).symm.trans
      (getElem_congr_coll (i := offset) (w := inSlice) bytes)⟩

/-- An ASCII code can be read from a scalar exactly when it is the leading byte.

The one-byte lane gives the exact code directly. All longer lanes put both
values above the ASCII range, and therefore cannot supply that code. -/
private theorem scalarGet_ascii {character : Char} {head : UInt8} {tail : List UInt8}
    (read : ScalarGet character (head :: tail)) {code : Nat} (ascii : code < 0x80) :
    (character.toNat = code ↔ head.toNat = code) ∧ (character.toNat = code → tail = []) := by
  cases tail with
  | nil =>
    exact ⟨⟨fun observed => read.2.trans observed, fun observed => read.2.symm.trans observed⟩,
      fun _ => rfl⟩
  | cons second tail =>
    have reject (headBound : 0x80 ≤ head.toNat) (scalarBound : 0x80 ≤ character.toNat) :
        (character.toNat = code ↔ head.toNat = code) ∧
          (character.toNat = code → second :: tail = []) := by
      have notHead : head.toNat ≠ code := fun eq => Nat.not_le_of_gt ascii (eq ▸ headBound)
      have notScalar : character.toNat ≠ code := fun eq => Nat.not_le_of_gt ascii (eq ▸ scalarBound)
      exact ⟨⟨fun h => (notScalar h).elim, fun h => (notHead h).elim⟩,
        fun h => (notScalar h).elim⟩
    cases tail with
    | nil =>
      obtain ⟨headBound, _, _, high, value⟩ := read
      apply reject (Nat.le_trans (by decide) headBound)
      rw [← value]
      exact Nat.le_trans high (Nat.le_add_right _ _)
    | cons third tail =>
      cases tail with
      | nil =>
        obtain ⟨headBound, _, _, _, high, _, value⟩ := read
        apply reject (Nat.le_trans (by decide) headBound)
        rw [← value]
        exact Nat.le_trans (by decide) (Nat.le_trans high (Nat.le_add_right _ _))
      | cons fourth tail =>
        cases tail with
        | nil =>
          obtain ⟨headBound, _, _, _, _, high, _, value⟩ := read
          apply reject (Nat.le_trans (by decide) headBound)
          rw [← value]
          exact Nat.le_trans (by decide)
            (Nat.le_trans high (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
        | cons fifth tail =>
          exact False.elim read

/-- Read an ASCII scalar code directly from the original string byte in its fiber.

The supplied slice equality ties the retained scalar to the original cursor.
An ASCII match has width one, so its selected successor is the next byte. -/
private theorem scalarFiber_ascii {s : String} {p : String.Pos.Raw} {width : Nat} {character : Char}
    (inside : p.byteIdx < s.toByteArray.size)
    (bytes : s.toByteArray.extract p.byteIdx (p.byteIdx + width) = [character].utf8Encode)
    (size : width = [character].utf8Encode.size)
    {code : Nat} (ascii : code < 0x80) :
    (character.toNat = code ↔ s.toByteArray[p.byteIdx].toNat = code) ∧
      (character.toNat = code → width = 1) := by
  have read := scalarGet_arithmetic character
  have nonempty := char_pos character
  obtain ⟨_, first⟩ := scalarFiber_getElem (offset := 0) bytes nonempty
  have headRead : s.toByteArray[p.byteIdx] = [character].utf8Encode[0]'nonempty := by
    simpa only [Nat.add_zero] using first
  have listPos : 0 < (String.utf8EncodeChar character).length := char_size character ▸ nonempty
  have listRead : s.toByteArray[p.byteIdx] = (String.utf8EncodeChar character)[0]'listPos :=
    headRead.trans ((getElem_congr_coll (i := 0) (w := nonempty) List.utf8Encode_singleton).trans
      List.getElem_toByteArray)
  cases encoded : String.utf8EncodeChar character with
  | nil =>
    rw [encoded] at read
    exact False.elim read
  | cons head tail =>
    have headRead : s.toByteArray[p.byteIdx] = head :=
      listRead.trans (getElem_congr_coll (i := 0) (w := listPos) encoded)
    rw [encoded] at read
    rw [headRead]
    obtain ⟨codeEq, asciiOne⟩ := scalarGet_ascii read ascii
    refine ⟨codeEq, fun observed => ?_⟩
    rw [size, char_size, encoded, asciiOne observed]
    rfl

/-- An ASCII-supported scalar test agrees with the original byte test.

A true result certifies that the observed scalar occupies exactly one byte. -/
private theorem scalarFiber_asciiTest {s : String} {p : String.Pos.Raw} {width : Nat} {character : Char}
    (inside : p.byteIdx < s.toByteArray.size)
    (bytes : s.toByteArray.extract p.byteIdx (p.byteIdx + width) = [character].utf8Encode)
    (size : width = [character].utf8Encode.size)
    (test : Nat → Bool) (ascii : ∀ code, test code = true → code < 0x80) :
    test character.toNat = test s.toByteArray[p.byteIdx].toNat ∧
      (test character.toNat = true → width = 1) := by
  cases observed : test character.toNat with
  | true =>
    obtain ⟨eq, one⟩ := scalarFiber_ascii inside bytes size (ascii _ observed)
    have matched := eq.mp rfl
    exact ⟨(matched ▸ observed).symm, fun _ => one rfl⟩
  | false =>
    cases original : test s.toByteArray[p.byteIdx].toNat with
    | false => exact ⟨rfl, fun impossible => Bool.noConfusion impossible⟩
    | true =>
      obtain ⟨eq, _⟩ := scalarFiber_ascii inside bytes size (ascii _ original)
      have matched := eq.mpr rfl
      exact False.elim (Bool.false_ne_true (observed.symm.trans (matched.symm ▸ original)))

/-- A valid in-range cursor supplies the original encoded scalar and its ASCII test.

The decoded value is the one in the actual bounded slice. On a true ASCII
predicate the slice width is one, so the successor is the next original byte. -/
private theorem validScalarAt_asciiTest {s : String} {p : String.Pos.Raw} (valid : p.IsValid s)
    (inside : p.byteIdx < s.toByteArray.size)
    (test : Nat → Bool) (ascii : ∀ code, test code = true → code < 0x80) :
    ∃ character : Char,
      let width := leadingWidth s.toByteArray[p.byteIdx]
      let bytes := s.toByteArray.extract p.byteIdx (p.byteIdx + width)
      (decode? bytes).map (fun decoded => decoded.val) = some [character] ∧
      test character.toNat = test s.toByteArray[p.byteIdx].toNat ∧
      (test character.toNat = true →
        width = 1 ∧ (⟨p.byteIdx + 1⟩ : String.Pos.Raw).IsValid s) := by
  obtain ⟨character, size, _, bytes, decoded, _⟩ := validScalarAt valid inside
  obtain ⟨agrees, oneByte⟩ := scalarFiber_asciiTest inside bytes size test ascii
  refine ⟨character, decoded, agrees, fun matched => ?_⟩
  have width := oneByte matched
  have successor := validSuccessor valid inside
  rw [width] at successor
  exact ⟨width, successor⟩

/-- Scan the selected first-byte predicate using no more than the supplied fuel.

The cursor stays in the original array, and a matching byte advances by one. -/
private def asciiPrefixEnd (bytes : ByteArray) (test : Nat → Bool) : Nat → Nat → Nat
  | 0, position => position
  | fuel + 1, position =>
    if inside : position < bytes.size then
      if test bytes[position].toNat then asciiPrefixEnd bytes test fuel (position + 1)
      else position
    else position

/-- The cursor stops after all matching original bytes and before the first rejected byte.

The start and stop are bounded cursors in the same array. -/
private def BytePrefixStopsAt (bytes : ByteArray) (test : Nat → Bool) (position stop : Nat) : Prop :=
  position ≤ stop ∧ stop ≤ bytes.size ∧
    (∀ index, position ≤ index → index < stop →
      ∃ inside : index < bytes.size, test bytes[index].toNat = true) ∧
    (∀ inside : stop < bytes.size, test bytes[stop].toNat = false)

/-- A complete byte budget reaches the end or the first byte rejected by the predicate. -/
private theorem asciiPrefixEnd_stop (bytes : ByteArray) (test : Nat → Bool)
    (fuel position : Nat) (bound : position ≤ bytes.size) (enough : bytes.size - position ≤ fuel) :
    BytePrefixStopsAt bytes test position (asciiPrefixEnd bytes test fuel position) := by
  induction fuel generalizing position with
  | zero =>
    have ended : bytes.size ≤ position := by omega0
    exact ⟨Nat.le_refl _, bound,
      fun index first before => (Nat.not_lt_of_ge first before).elim,
      fun inside => (Nat.not_lt_of_ge ended inside).elim⟩
  | succ fuel ih =>
    by_cases inside : position < bytes.size
    · cases matching : test bytes[position].toNat with
      | false =>
        rw [asciiPrefixEnd, dite_eq_left inside, ite_eq_right (fun h => Bool.false_ne_true (matching.symm.trans h))]
        exact ⟨Nat.le_refl _, bound,
          fun index first before => (Nat.not_lt_of_ge first before).elim, fun _ => matching⟩
      | true =>
        have remaining : bytes.size - (position + 1) ≤ fuel := by omega0
        obtain ⟨forward, bounded, matched, stopped⟩ := ih (position + 1) (Nat.succ_le_of_lt inside) remaining
        rw [asciiPrefixEnd, dite_eq_left inside, ite_eq_left matching]
        refine ⟨Nat.le_trans (Nat.le_succ _) forward, bounded, ?_, stopped⟩
        intro index first before
        by_cases current : index = position
        · cases current
          exact ⟨inside, matching⟩
        · exact matched index (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne first (Ne.symm current))) before
    · rw [asciiPrefixEnd, dite_eq_right inside]
      exact ⟨Nat.le_refl _, bound,
        fun index first before => (Nat.not_lt_of_ge first before).elim,
        fun h => (inside h).elim⟩

/-- The first rejected byte or original end cursor is uniquely determined. -/
private theorem BytePrefixStopsAt.unique {bytes : ByteArray} {test : Nat → Bool} {position left right : Nat}
    (leftStops : BytePrefixStopsAt bytes test position left)
    (rightStops : BytePrefixStopsAt bytes test position right) : left = right := by
  obtain ⟨leftForward, _, leftPrefix, leftEnd⟩ := leftStops
  obtain ⟨rightForward, _, rightPrefix, rightEnd⟩ := rightStops
  rcases Nat.lt_trichotomy left right with earlier | equal | later
  · obtain ⟨inside, accepted⟩ := rightPrefix left leftForward earlier
    exact False.elim (Bool.false_ne_true ((leftEnd inside).symm.trans accepted))
  · exact equal
  · obtain ⟨inside, accepted⟩ := leftPrefix right rightForward later
    exact False.elim (Bool.false_ne_true ((rightEnd inside).symm.trans accepted))

/-- Every visited cursor in an ASCII prefix is a valid original UTF-8 boundary. -/
private theorem BytePrefixStopsAt.valid {s : String} {test : Nat → Bool} {position stop cursor : Nat}
    (stops : BytePrefixStopsAt s.toByteArray test position stop)
    (ascii : ∀ code, test code = true → code < 0x80)
    (valid : (⟨position⟩ : String.Pos.Raw).IsValid s) (first : position ≤ cursor)
    (last : cursor ≤ stop) : (⟨cursor⟩ : String.Pos.Raw).IsValid s := by
  induction cursor with
  | zero =>
    have start := Nat.eq_zero_of_le_zero first
    simpa only [start] using valid
  | succ cursor ih =>
    by_cases start : position = cursor + 1
    · simpa only [start] using valid
    · have lower := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne first start)
      have before := Nat.lt_of_succ_le last
      obtain ⟨inside, accepted⟩ := stops.2.2.1 cursor lower before
      obtain ⟨_, _, agrees, next⟩ := validScalarAt_asciiTest (p := ⟨cursor⟩)
        (ih lower (Nat.le_of_lt before)) inside test ascii
      exact (next (agrees.trans accepted)).2

/-- The finite prefix rule has the same recursion equation as the original scalar read.

The next cursor is computed using the width of the original scalar slice. -/
private theorem validScalarAt_asciiPrefixStep {s : String} {p : String.Pos.Raw}
    (valid : p.IsValid s) (inside : p.byteIdx < s.toByteArray.size)
    (test : Nat → Bool) (ascii : ∀ code, test code = true → code < 0x80) (fuel : Nat) :
    ∃ character : Char,
      let width := leadingWidth s.toByteArray[p.byteIdx]
      let bytes := s.toByteArray.extract p.byteIdx (p.byteIdx + width)
      (decode? bytes).map (fun decoded => decoded.val) = some [character] ∧
      asciiPrefixEnd s.toByteArray test (fuel + 1) p.byteIdx =
        if test character.toNat then asciiPrefixEnd s.toByteArray test fuel (p.byteIdx + width)
        else p.byteIdx := by
  obtain ⟨character, decoded, agrees, next⟩ := validScalarAt_asciiTest valid inside test ascii
  refine ⟨character, decoded, ?_⟩
  rw [asciiPrefixEnd, dite_eq_left inside, ← agrees]
  by_cases accept : test character.toNat = true
  · have sameWidth := congrArg (fun n => asciiPrefixEnd s.toByteArray test fuel (p.byteIdx + n))
      (next accept).1.symm
    exact (ite_eq_left accept).trans (sameWidth.trans (ite_eq_left accept).symm)
  · exact (ite_eq_right accept).trans (ite_eq_right accept).symm

/-- Matching original byte steps determine the finite scan result.

Each step is required only at a valid cursor in the original input. The byte
predicate preserves validity across every accepted step, so these local
observations apply inductively to the complete successful scan. -/
private theorem asciiPrefixEnd_eq_of_steps {s : String} (test : Nat → Bool)
    (ascii : ∀ code, test code = true → code < 0x80) (scan : Nat → Nat → Nat)
    (exhausted : ∀ position, (⟨position⟩ : String.Pos.Raw).IsValid s → scan 0 position = position)
    (ended : ∀ fuel position, (⟨position⟩ : String.Pos.Raw).IsValid s →
      ¬ position < s.toByteArray.size → scan (fuel + 1) position = position)
    (accepted : ∀ fuel position, (⟨position⟩ : String.Pos.Raw).IsValid s →
      ∀ inside : position < s.toByteArray.size,
      test s.toByteArray[position].toNat = true → scan (fuel + 1) position = scan fuel (position + 1))
    (rejected : ∀ fuel position, (⟨position⟩ : String.Pos.Raw).IsValid s →
      ∀ inside : position < s.toByteArray.size,
      test s.toByteArray[position].toNat = false → scan (fuel + 1) position = position)
    (fuel position : Nat) (valid : (⟨position⟩ : String.Pos.Raw).IsValid s) :
    scan fuel position = asciiPrefixEnd s.toByteArray test fuel position := by
  induction fuel generalizing position with
  | zero => exact exhausted position valid
  | succ fuel ih =>
    by_cases inside : position < s.toByteArray.size
    · cases decision : test s.toByteArray[position].toNat with
      | false =>
        rw [asciiPrefixEnd, dite_eq_left inside, ite_eq_right (fun h => Bool.false_ne_true (decision.symm.trans h))]
        exact rejected fuel position valid inside decision
      | true =>
        obtain ⟨_, _, same, next⟩ := validScalarAt_asciiTest (p := ⟨position⟩) valid inside test ascii
        rw [asciiPrefixEnd, dite_eq_left inside, ite_eq_left decision, accepted fuel position valid inside decision]
        exact ih (position + 1) (next (same.trans decision)).2
    · rw [asciiPrefixEnd, dite_eq_right inside]
      exact ended fuel position valid inside

/-- The original nonfallback result occurs at an exact scalar prefix of its input. -/
private theorem selectedRawScalar (scalars : List Char) (cursor target : Pos.Raw)
    (found : Pos.Raw.utf8GetAux scalars cursor target ≠ default) :
    ∃ (leading : List Char) (character : Char) (tail : List Char), scalars = leading ++ character :: tail ∧
      target.byteIdx = cursor.byteIdx + leading.utf8Encode.size ∧
      Pos.Raw.utf8GetAux scalars cursor target = character := by
  induction scalars generalizing cursor with
  | nil => exact (found rfl).elim
  | cons character tail ih =>
    by_cases atTarget : cursor = target
    · refine ⟨[], character, tail, rfl, ?_, ?_⟩
      · rw [List.utf8Encode_nil, ByteArray.size_empty, Nat.add_zero, atTarget]
      · rw [Pos.Raw.utf8GetAux, ite_eq_left atTarget]
    · rw [Pos.Raw.utf8GetAux, ite_eq_right atTarget] at found ⊢
      obtain ⟨leading, located, suffix, order, position, output⟩ := ih (cursor + character) found
      refine ⟨character :: leading, located, suffix, congrArg (List.cons character) order, ?_, output⟩
      rw [List.utf8Encode_cons, ByteArray.size_append, char_size, String.length_utf8EncodeChar,
        ← Nat.add_assoc, ← Pos.Raw.byteIdx_add_char]
      exact position

/-- An ASCII character has one byte with its original scalar value. -/
private theorem asciiByteEncoding (character : Char) (ascii : character.toNat ≤ 0x7f) :
    [character].utf8Encode = [UInt8.ofNat character.toNat].toByteArray := by
  change character.val.toNat ≤ 0x7f at ascii
  rw [List.utf8Encode_singleton, String.utf8EncodeChar]
  dsimp only
  rw [ite_eq_left ascii]
  rfl

/-- A nonfallback ASCII read refers to the original in-range byte and advances once. -/
private theorem rawAsciiReadbackOfEncoding (text : String) (target : Pos.Raw)
    (decoded : text.toByteArray = text.toList.utf8Encode)
    (found : target.get text ≠ default) (ascii : (target.get text).toNat ≤ 0x7f) :
    (∃ inside : target.byteIdx < text.toByteArray.size,
      (text.toByteArray[target.byteIdx]'inside).toNat = (target.get text).toNat) ∧
    (target.next text).byteIdx = target.byteIdx + 1 := by
  obtain ⟨leading, character, tail, split, position, output⟩ := selectedRawScalar text.toList 0 target found
  change target.get text = character at output
  rw [output] at ascii
  rw [Pos.Raw.byteIdx_zero, Nat.zero_add] at position
  let first := leading.utf8Encode
  let last := [UInt8.ofNat character.toNat].toByteArray ++ tail.utf8Encode
  have bytes : text.toByteArray = first ++ last := by
    rw [decoded, split, List.utf8Encode_append, List.utf8Encode_cons, asciiByteEncoding character ascii]
  have firstPos : 0 < [UInt8.ofNat character.toNat].toByteArray.size := by
    rw [List.size_toByteArray]
    exact Nat.zero_lt_succ 0
  have positive : 0 < last.size := by
    dsimp only [last]
    rw [ByteArray.size_append]
    exact Nat.lt_add_right _ firstPos
  have inAppend : target.byteIdx < (first ++ last).size := by
    rw [position, ByteArray.size_append]
    exact Nat.lt_add_of_pos_right positive
  have inside : target.byteIdx < text.toByteArray.size := (congrArg ByteArray.size bytes).symm ▸ inAppend
  refine ⟨⟨inside, ?_⟩, ?_⟩
  · have atSuffix := (getElem_congr_coll (i := target.byteIdx) (w := inside) bytes).trans
      (first_after_prefix first last target.byteIdx position.symm inAppend positive)
    have head := (ByteArray.getElem_append_left (h := positive) firstPos).trans
      (List.getElem_toByteArray.trans rfl)
    have read := atSuffix.trans head
    rw [read, output]
    exact byte_value (Nat.lt_of_le_of_lt ascii (by decide))
  · have width : character.utf8Size = 1 := by
      rw [Char.utf8Size]
      exact ite_eq_left (show character.val ≤ UInt32.ofNatLT 0x7f (by decide) from ascii)
    rw [Pos.Raw.next, Pos.Raw.byteIdx_add_char, output, width]

/-- The original scalar list is determined by an exact encoding of its original bytes. -/
private theorem toList_eq_of_encoding (s : String) (characters : List Char)
    (source : s.toByteArray = characters.utf8Encode) : s.toList = characters := by
  change String.Internal.utf8DecodeList s.toByteArray.data.toList = characters
  rw [source]
  exact toList_ofList characters

/-- Encoding the original decoded list recovers the original byte storage. -/
private theorem toByteArray_eq_utf8Encode (s : String) :
    s.toByteArray = s.toList.utf8Encode := by
  obtain ⟨characters, source⟩ := s.isValidUTF8
  exact source.trans (congrArg List.utf8Encode (toList_eq_of_encoding s characters source).symm)

/-- An observed ASCII scalar distinct from the fallback is the exact original byte and advances one byte. -/
public theorem rawAsciiReadback {s : String} {p : Pos.Raw}
    (inside : p.byteIdx < s.toByteArray.size)
    (ascii : (p.get s).toNat < 128)
    (notFallback : (p.get s).toNat ≠ 65) :
    (p.get s).toNat = s.toByteArray[p.byteIdx].toNat ∧
      (p.next s).byteIdx = p.byteIdx + 1 := by
  have found : p.get s ≠ default := fun same => notFallback (congrArg Char.toNat same)
  obtain ⟨⟨_, exactByte⟩, successor⟩ :=
    rawAsciiReadbackOfEncoding s p (toByteArray_eq_utf8Encode s) found (Nat.le_of_lt_succ ascii)
  exact ⟨exactByte.symm, successor⟩

/-- A nonempty scalar list adds exactly its first character's UTF-8 width. -/
private theorem encodedConsSize (character : Char) (tail : List Char) :
    (character :: tail).utf8Encode.size = character.utf8Size + tail.utf8Encode.size := by
  rw [List.utf8Encode_cons, ByteArray.size_append, List.utf8Encode_singleton,
    List.size_toByteArray, String.length_utf8EncodeChar]

/-- The original collecting worker stops at the supplied segment's end. -/
private theorem collectExtracted (middle suffix : List Char) (cursor stop : Pos.Raw)
    (distance : stop.byteIdx = cursor.byteIdx + middle.utf8Encode.size) :
    Pos.Raw.extract.go₂ (middle ++ suffix) cursor stop = middle := by
  induction middle generalizing cursor with
  | nil =>
    have same : cursor = stop := Pos.Raw.ext (by
      rw [List.utf8Encode_nil, ByteArray.size_empty, Nat.add_zero] at distance
      exact distance.symm)
    rw [List.nil_append, same]
    cases suffix with
    | nil => rfl
    | cons _ _ => rw [Pos.Raw.extract.go₂, ite_eq_left rfl]
  | cons character tail ih =>
    rw [encodedConsSize] at distance
    have advance : cursor.byteIdx < stop.byteIdx := by
      rw [distance]
      exact Nat.lt_add_of_pos_right (Nat.lt_add_right _ (Char.utf8Size_pos character))
    have different : cursor ≠ stop := fun equal =>
      Nat.ne_of_lt advance (congrArg Pos.Raw.byteIdx equal)
    rw [List.cons_append, Pos.Raw.extract.go₂, ite_eq_right different]
    have next : stop.byteIdx = (cursor + character).byteIdx + tail.utf8Encode.size := by
      rw [Pos.Raw.byteIdx_add_char, Nat.add_assoc]
      exact distance
    rw [ih (cursor + character) next]

/-- The original skipping worker reaches the first supplied boundary. -/
private theorem skipToExtract (leading middle suffix : List Char) (cursor start stop : Pos.Raw)
    (before : start.byteIdx = cursor.byteIdx + leading.utf8Encode.size)
    (distance : stop.byteIdx = start.byteIdx + middle.utf8Encode.size) :
    Pos.Raw.extract.go₁ (leading ++ (middle ++ suffix)) cursor start stop = middle := by
  induction leading generalizing cursor with
  | nil =>
    have same : cursor = start := Pos.Raw.ext (by
      rw [List.utf8Encode_nil, ByteArray.size_empty, Nat.add_zero] at before
      exact before.symm)
    rw [List.nil_append, same]
    have result := collectExtracted middle suffix start stop distance
    cases remaining : middle ++ suffix with
    | nil =>
      rw [remaining] at result
      exact result
    | cons _ _ =>
      rw [Pos.Raw.extract.go₁, ite_eq_left rfl]
      rw [remaining] at result
      exact result
  | cons character tail ih =>
    rw [encodedConsSize] at before
    have advance : cursor.byteIdx < start.byteIdx := by
      rw [before]
      exact Nat.lt_add_of_pos_right (Nat.lt_add_right _ (Char.utf8Size_pos character))
    have different : cursor ≠ start := fun equal =>
      Nat.ne_of_lt advance (congrArg Pos.Raw.byteIdx equal)
    rw [List.cons_append, Pos.Raw.extract.go₁, ite_eq_right different]
    have next : start.byteIdx = (cursor + character).byteIdx + tail.utf8Encode.size := by
      rw [Pos.Raw.byteIdx_add_char, Nat.add_assoc]
      exact before
    exact ih (cursor + character) next

/-- Raw extraction reads the original middle segment at its two byte boundaries. -/
private theorem rawExtractMiddle (text : String) (leading middle suffix : List Char)
    (scalars : text.toList = leading ++ (middle ++ suffix)) :
    (Pos.Raw.extract text
      ⟨leading.utf8Encode.size⟩ ⟨leading.utf8Encode.size + middle.utf8Encode.size⟩).toByteArray =
      middle.utf8Encode := by
  cases middle with
  | nil =>
    rw [List.utf8Encode_nil, ByteArray.size_empty, Nat.add_zero,
      Pos.Raw.extract, ite_eq_left (Nat.le_refl _), String.toByteArray_empty]
  | cons character tail =>
    have nonempty : 0 < (character :: tail).utf8Encode.size := by
      rw [encodedConsSize]
      exact Nat.lt_add_right _ (Char.utf8Size_pos character)
    have forward : ¬ leading.utf8Encode.size + (character :: tail).utf8Encode.size ≤ leading.utf8Encode.size :=
      Nat.not_le_of_gt (Nat.lt_add_of_pos_right nonempty)
    rw [Pos.Raw.extract, ite_eq_right forward, scalars]
    rw [skipToExtract leading (character :: tail) suffix 0 _ _ (by rw [Pos.Raw.byteIdx_zero, Nat.zero_add]) rfl,
      String.toByteArray_ofList]

/-- Construct the original scalar segment selected by two valid UTF-8 byte boundaries. -/
public theorem rawExtractReadback (text : String) (start stop : Pos.Raw)
    (startValid : start.IsValid text) (stopValid : stop.IsValid text) :
    (Pos.Raw.extract text start stop).toByteArray = text.toByteArray.extract start.byteIdx stop.byteIdx := by
  by_cases ordered : start.byteIdx ≤ stop.byteIdx
  · let bytes := text.toByteArray
    let prefixBytes := bytes.extract 0 start.byteIdx
    let span := bytes.extract start.byteIdx stop.byteIdx
    let stopBytes := bytes.extract 0 stop.byteIdx
    let suffix := bytes.extract stop.byteIdx bytes.size
    obtain ⟨all, input⟩ := text.isValidUTF8
    obtain ⟨before, encodedPrefix⟩ := startValid.isValidUTF8_extract_zero
    obtain ⟨throughStop, encodedStop⟩ := stopValid.isValidUTF8_extract_zero
    have initial : prefixBytes ++ span = stopBytes :=
      (ByteArray.extract_eq_extract_append_extract start.byteIdx (Nat.zero_le _) ordered).symm
    have complete : stopBytes ++ suffix = bytes :=
      (ByteArray.extract_eq_extract_append_extract stop.byteIdx
        (Nat.zero_le _) stopValid.le_rawEndPos).symm.trans ByteArray.extract_zero_size
    have throughStopEq : before.utf8Encode ++ span = throughStop.utf8Encode :=
      (congrArg (· ++ span) encodedPrefix.symm).trans (initial.trans encodedStop)
    obtain ⟨middle, spanEq⟩ := encoded_suffix before throughStop span throughStopEq
    have entire : throughStop.utf8Encode ++ suffix = all.utf8Encode :=
      (congrArg (· ++ suffix) encodedStop.symm).trans (complete.trans input)
    obtain ⟨after, suffixEq⟩ := encoded_suffix throughStop all suffix entire
    change prefixBytes = _ at encodedPrefix
    have original : bytes = (before ++ (middle ++ after)).utf8Encode := by
      rw [← complete, ← initial, encodedPrefix, spanEq, suffixEq,
        List.utf8Encode_append, List.utf8Encode_append, ByteArray.append_assoc]
    have startWithin : start.byteIdx ≤ text.toByteArray.size := startValid.le_rawEndPos
    have stopWithin : stop.byteIdx ≤ text.toByteArray.size := stopValid.le_rawEndPos
    have beforeSize : before.utf8Encode.size = start.byteIdx := by
      have size := congrArg ByteArray.size encodedPrefix
      change (text.toByteArray.extract 0 start.byteIdx).size = _ at size
      rw [ByteArray.size_extract, Nat.min_eq_left startWithin, Nat.sub_zero] at size
      exact size.symm
    have stopSize : before.utf8Encode.size + middle.utf8Encode.size = stop.byteIdx := by
      have same := congrArg ByteArray.size (throughStopEq.trans (encodedStop.symm : _ = stopBytes))
      rw [spanEq, ByteArray.size_append, ByteArray.size_extract, Nat.min_eq_left stopWithin,
        Nat.sub_zero] at same
      exact same
    have extracted := rawExtractMiddle text before middle after (toList_eq_of_encoding text _ original)
    rw [beforeSize] at stopSize
    rw [beforeSize, stopSize] at extracted
    cases start
    cases stop
    exact extracted.trans spanEq.symm
  · have reverse : stop.byteIdx ≤ start.byteIdx := Nat.le_of_lt (Nat.lt_of_not_ge ordered)
    rw [Pos.Raw.extract, ite_eq_left reverse, String.toByteArray_empty]
    exact (ByteArray.extract_eq_empty_iff.mpr (Nat.le_trans (Nat.min_le_left _ _) reverse)).symm

/-- The original scalar-list getter reaches the scalar after the original encoded prefix. -/
private theorem rawListAtPrefix (pre : List Char) (c : Char) (tail : List Char) (start : Pos.Raw) :
    Pos.Raw.utf8GetAux (pre ++ c :: tail) start ⟨start.byteIdx + pre.utf8Encode.size⟩ = c := by
  induction pre generalizing start with
  | nil =>
    change Pos.Raw.utf8GetAux (c :: tail) start ⟨start.byteIdx + ([] : List Char).utf8Encode.size⟩ = c
    rw [List.utf8Encode_nil, ByteArray.size_empty, Nat.add_zero]
    change (if start = start then c else Pos.Raw.utf8GetAux tail (start + c) start) = c
    exact ite_eq_left rfl
  | cons first pre ih =>
    have size : (first :: pre).utf8Encode.size = first.utf8Size + pre.utf8Encode.size := by
      exact encodedConsSize first pre
    rw [size, ← Nat.add_assoc]
    let position : Pos.Raw := ⟨start.byteIdx + first.utf8Size + pre.utf8Encode.size⟩
    have earlier : start ≠ position := fun equal => by
      have equalByte := congrArg Pos.Raw.byteIdx equal
      have step := Nat.add_lt_add_left (Char.utf8Size_pos first) start.byteIdx
      have before : start.byteIdx < position.byteIdx :=
        Nat.lt_of_lt_of_le step (Nat.le_add_right _ _)
      exact Nat.ne_of_lt before equalByte
    change (if start = position then first
      else Pos.Raw.utf8GetAux (pre ++ c :: tail) (start + first) position) = c
    rw [ite_eq_right earlier]
    exact ih (start + first)

/-- The original logical cursor position is a scalar index after the retained list prefix. -/
private theorem rawListAtCursor {s : String} {p : Pos.Raw} (pre tail : List Char) (c : Char)
    (characters : s.toList = pre ++ c :: tail) (position : p.byteIdx = pre.utf8Encode.size) :
    Pos.Raw.utf8GetAux s.toList 0 p = c := by
  rw [characters]
  cases p with
  | mk index =>
    change index = _ at position
    subst index
    have step := rawListAtPrefix pre c tail 0
    change Pos.Raw.utf8GetAux (pre ++ c :: tail) 0 ⟨0 + pre.utf8Encode.size⟩ = c at step
    rw [Nat.zero_add] at step
    exact step

/-- The original getter reads the scalar after an exact original encoded prefix. -/
private theorem rawGetAtEncoding {s : String} {position : Pos.Raw} (leading tail : List Char)
    (character : Char) (bytes : s.toByteArray = leading.utf8Encode ++ ([character].utf8Encode ++ tail.utf8Encode))
    (cursor : position.byteIdx = leading.utf8Encode.size) : position.get s = character := by
  have encoding : s.toByteArray = (leading ++ character :: tail).utf8Encode := by
    rw [List.utf8Encode_append, List.utf8Encode_cons]
    exact bytes
  exact rawListAtCursor leading tail character (toList_eq_of_encoding s _ encoding) cursor

/-- The getter and successor use the same original scalar fiber selected by the byte cursor.

The original scalar-list readback and finite byte decoder both refer to the
one encoded scalar whose leading byte selects the actual cursor advance. -/
private theorem rawCursorStep {s : String} {position : Pos.Raw} (valid : position.IsValid s)
    (inside : position.byteIdx < s.toByteArray.size) :
    let width := leadingWidth s.toByteArray[position.byteIdx]
    let bytes := s.toByteArray.extract position.byteIdx (position.byteIdx + width)
    (position.next s).byteIdx = position.byteIdx + width ∧
      (position.next s).IsValid s ∧
      (decode? bytes).map (fun decoded => decoded.val) = some [position.get s] ∧
      ScalarGet (position.get s) (Purelib.Data.ByteArray.toList bytes) := by
  obtain ⟨leading, character, tail, before, storage, rest, width⟩ := nonterminalScalar_encoding valid inside
  have read := rawGetAtEncoding leading tail character storage before.symm
  have nextOffset : (position.next s).byteIdx = position.byteIdx + leadingWidth s.toByteArray[position.byteIdx] := by
    rw [Pos.Raw.next, Pos.Raw.byteIdx_add_char, read, width, char_size, String.length_utf8EncodeChar]
  have next : position.next s = ⟨position.byteIdx + leadingWidth s.toByteArray[position.byteIdx]⟩ :=
    Pos.Raw.ext nextOffset
  obtain ⟨_, _, decoded, arithmetic⟩ := scalarFiber valid inside character tail rest width
  exact ⟨nextOffset, next.symm ▸ validSuccessor valid inside,
    read.symm ▸ decoded, read.symm ▸ arithmetic⟩

/-- Advancing from an in-range UTF-8 boundary produces another boundary in the original string. -/
public theorem rawNextValid {s : String} {position : Pos.Raw} (valid : position.IsValid s)
    (inside : position.byteIdx < s.toByteArray.size) : (position.next s).IsValid s :=
  (rawCursorStep valid inside).2.1

end Purelib.Data.ByteArray.UTF8
