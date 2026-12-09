module

public import Purelib.Data.CCL.Name.Boxed.Process
public import Purelib.Data.CCL.Encoding.Parser.Semantics.Prefix
public import Purelib.Data.Gaussian.RationalEmbedding
public import Purelib.Geometry.Rational.Box.Square.Centered
public import Purelib.Geometry.Rational.Box.Interior
public import Purelib.Data.Rat.Interval.Bounds
import Purelib.Data.List.Replicate
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Dyadic
public import Purelib.Data.Rat.Geometric.Depth
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring

/-! Nested raw low-unary CCL cylinders about zero and their finite rational boxes. -/

public section
namespace Purelib.Data.CCL.Name.Boxed.Low

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order.Arithmetic
open Purelib.Data.Gaussian
open RationalEmbedding (realPoint)
open Purelib.Geometry.Rational.Box.Square.Centered
open Encoding.Parser.Semantics.Prefix (Represented represented_low_iff)

/-- The open disk radius obtained after each pair of additional unary bits. -/
@[expose] def radius (depth : Nat) : Rational := (1 / 2 : Rational) ^ depth

/-- Every finite low-unary disk has a positive rational radius. -/
theorem radius_pos (depth : Nat) : 0 < radius depth := pow_pos_direct (by decide) _

/-- The raw low header and unfinished unary counter enclose the open disk of the given dyadic radius. -/
@[expose] def word (depth : Nat) : List Bool := false :: List.replicate (depth + depth + 1) true

/-- Exact squared Euclidean radius of the disk at the retained unary count. -/
@[expose] def radiusSq : Nat → Rational
  | 0 => 2
  | count + 1 => 1 / 2 ^ count

/-- Every low counter, including an unpaired bit, represents exactly its open rational squared-norm disk. -/
theorem represented_radiusSq (count : Nat) (value : Basic.Canonical) :
    Represented (false :: List.replicate count true) value ↔ Norm.Basic.normSq value < radiusSq count := by
  refine (represented_low_iff _ _).trans ?_
  rw [Norm.Basic.normSq_eq_canonical]
  cases count with
  | zero => exact Iff.rfl
  | succ count =>
    change 2 ^ count * value.normSq < 1 ↔ value.normSq < 1 / 2 ^ count
    rw [Fraction.Field.mul_comm (2 ^ count)]
    exact (Fraction.Order.Field.lt_div_iff_pos (pow_pos_direct (by decide : (0 : Rational) < 2) count)).symm

/-- A raw word represents precisely the rationals in its open Gaussian disk, including zero. -/
theorem represented_iff (depth : Nat) (value : Basic.Canonical) :
    Represented (word depth) value ↔ Norm.Basic.normSq value < radius depth ^ 2 := by
  refine (represented_radiusSq (depth + depth + 1) value).trans ?_
  have eq : radiusSq (depth + depth + 1) = radius depth ^ 2 := by
    change 1 / (2 : Rational) ^ (depth + depth) = ((1 / 2 : Rational) ^ depth) ^ 2
    rw [Dyadic.half_pow_sq]
    induction depth with
    | zero => decide
    | succ n ih =>
      rw [Nat.succ_add, Nat.add_succ, pow_succ, pow_succ (2 : Rational) (n + n), pow_succ (1 / 4 : Rational)]
      calc
        1 / ((2 : Rational) ^ (n + n) * 2 * 2) = (1 / (2 : Rational) ^ (n + n)) * (1 / 4) := by
          have h2 : (2 : Rational) ^ (n + n) ≠ 0 := (pow_pos_direct (by decide : (0 : Rational) < 2) _).ne'
          have h22 : (2 : Rational) ^ (n + n) * 2 * 2 ≠ 0 :=
            Fraction.mul_ne_zero (Fraction.mul_ne_zero h2 (by decide)) (by decide)
          apply Fraction.Field.mul_right_cancel_of_ne h22
          rw [Fraction.Field.div_mul_cancel_of_ne _ _ h22]
          calc
            (1 : Rational) = (1 / (2 : Rational) ^ (n + n)) * (2 : Rational) ^ (n + n) * ((1 / 4 : Rational) * 4) := by
              rw [Fraction.Field.div_mul_cancel_of_ne _ _ h2]; decide
            _ = (1 / (2 : Rational) ^ (n + n)) * (1 / 4) * ((2 : Rational) ^ (n + n) * 2 * 2) := by ring1
        _ = (1 / 4 : Rational) ^ n * (1 / 4) := by rw [ih]
  rw [eq]

/-- An inhabited certificate for the entire raw disk, with an explicit nonzero witness halfway along its radius. -/
@[expose] def certificate (depth : Nat) : Boxed.Basic.Certificate where
  word := word depth
  box := BoxTransport.centeredBox 0 (radius depth) (radius_pos _).le
  witness := realPoint (radius depth * (1 / 2))
  witness_nonzero zero := by
    have positive := mul_pos_direct (radius_pos depth) (by decide : (0 : Rational) < 1 / 2)
    exact positive.ne' (congrArg Basic.Canonical.re zero)
  witness_represented := by
    apply (represented_iff _ _).mpr
    rw [RationalEmbedding.normSq_realPoint]
    have strict := mul_lt_mul_of_pos_left_direct (pow_pos_direct (radius_pos depth) 2)
      (by decide : (1 / 2 : Rational) ^ 2 < 1)
    exact (show (radius depth * (1 / 2)) ^ 2 = radius depth ^ 2 * (1 / 2) ^ 2 by ring1).trans_lt
      (strict.trans_eq (by ring1))
  encloses := by
    intro value _ represented
    apply centeredBox_contains_of_normSq_sub_le (radius_pos _).le
    rw [Basic.sub_zero]
    exact ((represented_iff depth value).mp represented).le

/-- Increasing the depth extends the literal word and narrows its enclosing square. -/
theorem refines {first last : Nat} (later : first ≤ last) :
    Refinement.Refines (certificate last) (certificate first) := by
  have counts : first + first + 1 ≤ last + last + 1 := Nat.succ_le_succ (Nat.add_le_add later later)
  have smaller := Geometric.Depth.power_antitone (by decide : (0 : Rational) ≤ 1 / 2)
    (by decide : (1 / 2 : Rational) ≤ 1) later
  refine ⟨?_, ?_⟩
  · refine ⟨List.replicate ((last + last + 1) - (first + first + 1)) true, ?_⟩
    change (false :: List.replicate _ true) ++ List.replicate _ true = false :: List.replicate _ true
    rw [List.cons_append, ← Purelib.Data.List.Replicate.replicate_add, Nat.add_sub_of_le counts]
  · exact ⟨sub_le_sub_left_direct smaller _, add_le_add_direct (Fraction.Order.Basic.le_refl _) smaller,
      sub_le_sub_left_direct smaller _, add_le_add_direct (Fraction.Order.Basic.le_refl _) smaller⟩

/-- The squared diagonal contracts by a factor of four for each pair of additional bits. -/
theorem diagonalSq (depth : Nat) : (certificate depth).box.diagonalSq = (1 / 4 : Rational) ^ depth * 8 := by
  change (BoxTransport.centeredBox 0 (radius depth) (radius_pos _).le).diagonalSq = _
  rw [BoxTransport.centeredBox_diagonalSq, radius, Dyadic.half_pow_sq]
  ring1

/-- A canonical boxed name for the zero input. Each positive request advances only as far as the
retained dyadic depth requires. Its nonzero witnesses certify the inhabited raw cylinders. -/
@[expose] def zero : Process.ProgressiveName where
  State := Nat
  certificate := certificate
  initial := 0
  request saved epsilon _ := Nat.max saved (Geometric.Depth.rateDepth (1 / 4) 8 (epsilon ^ 2))
  request_refines saved _ _ := refines (Purelib.Data.Nat.Order.le_max_left saved _)
  refinesInitial saved := refines (Nat.zero_le saved)
  accurate saved epsilon positive := by
    rw [diagonalSq]
    exact Geometric.Depth.rateDepth_tail (by decide) (by decide) (by decide)
      (pow_pos_direct positive 2) _ (Purelib.Data.Nat.Order.le_max_right saved _)

/-- Every certificate of the canonical zero name represents the original affine zero. -/
theorem zero_represented (depth : Nat) : Represented (zero.certificate depth).word 0 :=
  Encoding.Parser.Semantics.Prefix.represented_zero_low _

/-- The dyadic certificate at this depth supplies a nonzero witness for the original shorter header. -/
theorem witness_represented (count : Nat) :
    Represented (false :: List.replicate count true) (certificate count).witness := by
  apply Encoding.Parser.Semantics.Prefix.represented_of_prefix (word := word count) _
    (certificate count).witness_represented
  refine ⟨List.replicate (count + 1) true, ?_⟩
  change false :: (List.replicate count true ++ List.replicate (count + 1) true) = false :: List.replicate _ true
  rw [← Purelib.Data.List.Replicate.replicate_add, Nat.add_succ]

/-- An open low disk fits the original closed box even when it exactly pays the squared side gap. -/
theorem contains_of_radiusSq {box : Purelib.Geometry.Rational.Box} {count : Nat} (center : box.StrictContains 0)
    (paid : radiusSq count ≤ Purelib.Geometry.Rational.Box.Interior.strictCoordinateGap box 0 ^ 2)
    {value : Basic.Canonical} (represented : Represented (false :: List.replicate count true) value) :
    box.Contains value := by
  if inside : box.Contains value then exact inside
  else
    have cost := Purelib.Geometry.Rational.Box.Interior.strictCoordinateGap_sq_le_normSq_sub_of_outside center inside
    rw [Basic.zero_sub, Norm.Basic.normSq_neg] at cost
    exact ((represented_radiusSq _ _).mp represented).not_ge (paid.trans cost) |>.elim

/-- A common raw low-unary word on a real interval, or an endpoint outside that exact cylinder. -/
inductive IntervalCheck (range : Interval.Bounds) (depth : Nat) (Candidate : Basic.Canonical → Prop) where
  /-- Every original candidate has the same retained raw prefix. -/
  | common (represented : ∀ {value}, Candidate value → Represented (word depth) value)
  /-- A displayed original endpoint fails the exact raw prefix conditions. -/
  | outside (x : Rational) (endpoint : x = range.lower ∨ x = range.upper)
      (excluded : ¬ Represented (word depth) (realPoint x))

/-- Decide a common canonical prefix from the two endpoint squares. Equality with the radius
is outside the open raw disk, even though the enclosing square contains its boundary. -/
@[expose] def checkInterval (range : Interval.Bounds) (depth : Nat) (Candidate : Basic.Canonical → Prop)
    (inside : ∀ {value}, Candidate value → ∃ x, range.Contains x ∧ value = realPoint x) :
    IntervalCheck range depth Candidate := by
  let limit := radius depth ^ 2
  have exactDisk (x : Rational) : Represented (word depth) (realPoint x) ↔ x ^ 2 < limit := by
    refine (represented_iff _ _).trans ?_
    rw [RationalEmbedding.normSq_realPoint]
  if left : range.lower ^ 2 < limit then
    if right : range.upper ^ 2 < limit then
      apply IntervalCheck.common
      intro value possible
      obtain ⟨x, contained, rfl⟩ := inside possible
      exact (exactDisk x).mpr ((Purelib.Geometry.Rational.Box.sq_le_endpoint_max contained.1 contained.2).trans_lt
        (Fraction.Order.Basic.max_lt left right))
    else
      exact .outside range.upper (Or.inr rfl) (fun represented => right ((exactDisk _).mp represented))
  else
    exact .outside range.lower (Or.inl rfl) (fun represented => left ((exactDisk _).mp represented))

end Purelib.Data.CCL.Name.Boxed.Low
