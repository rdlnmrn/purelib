module
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
public import Purelib.Data.Rat.Fraction.Field
import Mathlib.Algebra.Ring.Defs
import Purelib.Data.Rat.Fraction.Arithmetic
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction.Order

open Purelib

open Purelib.Data.Rat

section
public section

/-!
# One-sided rational pairs as ordinary CCL processes

This CCL-side bridge converts a lower/upper rational pair only when it carries
the explicit finite gap modulus in `FiniteMeasure.LocatedPair`.  The bare
one-sided processes remain rate-free.

The requested CCL squared-error target is translated to the strictly smaller
rational gap `target / (target + 1)`.  Its square is below `target`, so the
construction needs no square root, completion, limit, or unbounded search.
-/

namespace Purelib.Approximation.Rational.Request.Square

/-- A positive, subunit rational gap budget computed from a CCL squared-error target without taking a square root. -/
@[expose] def gapTarget (target : Fraction.Rational) : Fraction.Rational :=
  target / (target + 1)

/-- A positive squared-error target gives a positive rational gap target. -/
theorem gapTarget_pos {target : Fraction.Rational} (positive : 0 < target) :
    0 < gapTarget target :=
  Field.div_pos_direct positive
    (Arithmetic.add_pos_of_pos_of_nonneg_direct positive (by decide))

/-- The gap target associated with a positive target is strictly below one. -/
theorem gapTarget_lt_one {target : Fraction.Rational} (positive : 0 < target) :
    gapTarget target < 1 := by
  apply (Field.div_lt_iff_pos
    (Arithmetic.add_pos_of_pos_of_nonneg_direct positive (by decide))).2
  calc
    target < target + 1 :=
      (by
        have shifted := Arithmetic.add_lt_add_left_direct (by decide : (0 : Fraction.Rational) < 1)
          target
        exact (show target = target + 0 by ring1).trans_lt shifted)
    _ = 1 * (target + 1) := by ring1

/-- The gap target is strictly smaller than its positive input target. -/
theorem gapTarget_lt_target {target : Fraction.Rational} (positive : 0 < target) :
    gapTarget target < target := by
  apply (Field.div_lt_iff_pos
    (Arithmetic.add_pos_of_pos_of_nonneg_direct positive (by decide))).2
  have squarePositive : 0 < target ^ 2 := by
    exact Arithmetic.pow_pos_direct positive 2
  calc
    target < target + target ^ 2 := (by
      have shifted := Arithmetic.add_lt_add_left_direct squarePositive target
      exact (show target = target + 0 by ring1).trans_lt shifted)
    _ = target * (target + 1) := by ring1

/-- The square of the gap target lies strictly below its positive input target. -/
theorem gapTarget_sq_lt_target {target : Fraction.Rational} (positive : 0 < target) :
    gapTarget target ^ 2 < target := by
  have gapPositive := gapTarget_pos positive
  have squareLtGap : gapTarget target ^ 2 <
    gapTarget target := by
    rw [pow_two]
    calc
      gapTarget target * gapTarget target <
        1 * gapTarget target :=
        Arithmetic.mul_lt_mul_of_pos_right_direct
          (gapTarget_lt_one positive) gapPositive
      _ = gapTarget target := by ring1
  exact squareLtGap.trans (gapTarget_lt_target positive)

/-- A nonnegative rational below the gap target has square strictly below the positive target. -/
theorem square_lt_target_of_gap_lt {value target : Fraction.Rational}
    (valueNonnegative : 0 ≤ value) (targetPositive : 0 < target)
    (small : value < gapTarget target) : value ^ 2 < target := by
  have gapPositive := gapTarget_pos targetPositive
  have firstStep : value * value ≤ value * gapTarget target :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct
      small.le valueNonnegative
  have secondStep : value * gapTarget target <
      gapTarget target * gapTarget target :=
    Arithmetic.mul_lt_mul_of_pos_right_direct
      small gapPositive
  rw [pow_two]
  exact firstStep.trans_lt
    (secondStep.trans (by
      simpa only [pow_two] using gapTarget_sq_lt_target targetPositive))

/-- A positive floor and finite nonnegative weight choose one rational budget for each of two errors.

Both errors may come from independent finite requests. Their normalized
sum has weighted square below the original target; no square-root value,
completed limit or physical-width request is used by this construction.
-/
def pairTarget (floor weight target : Fraction.Rational) : Fraction.Rational :=
  (floor / 2) * gapTarget (target / (weight + 1))

/-- The paired budget retains its exact original scalar construction. -/
theorem pairTarget_original (floor weight target : Fraction.Rational) :
    pairTarget floor weight target = (floor / 2) * gapTarget (target / (weight + 1)) := by
  rfl

/-- Genuine positive floor/target and nonnegative weight give a positive request for each error. -/
theorem pairTarget_pos {floor weight target : Fraction.Rational}
    (floorPositive : 0 < floor) (weightNonnegative : 0 ≤ weight) (targetPositive : 0 < target) :
    0 < pairTarget floor weight target :=
  Arithmetic.mul_pos_direct (Field.div_pos_direct floorPositive (by decide))
    (gapTarget_pos (Field.div_pos_direct targetPositive
      (Arithmetic.add_pos_of_nonneg_of_pos_direct weightNonnegative (by decide))))

/-- The two actual nonnegative errors pay their normalized weighted square at the genuine requested tolerance.

Each separate error is bounded by the same explicit rational request.
The exact gap-square law and the retained positive floor derive the
payment even when the weight is zero; no desired coefficient or output
comparison is an input.
-/
theorem pairTarget_paid {floor weight target first last : Fraction.Rational}
    (floorPositive : 0 < floor) (weightNonnegative : 0 ≤ weight) (targetPositive : 0 < target)
    (firstNonnegative : 0 ≤ first) (lastNonnegative : 0 ≤ last)
    (firstPaid : first ≤ pairTarget floor weight target) (lastPaid : last ≤ pairTarget floor weight target) :
    ((first + last) / floor) ^ 2 * weight < target := by
  let allocated := target / (weight + 1)
  have denominatorPositive : 0 < weight + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct weightNonnegative (by decide)
  have allocatedPositive : 0 < allocated := Field.div_pos_direct targetPositive denominatorPositive
  have limitReading : pairTarget floor weight target + pairTarget floor weight target =
      gapTarget allocated * floor := by
    have half : floor / 2 + floor / 2 = floor := by
      calc
        _ = (floor / 2) * 2 := by ring1
        _ = floor := Fraction.Field.div_mul_cancel_of_ne floor 2 (by decide)
    change (floor / 2) * gapTarget allocated + (floor / 2) * gapTarget allocated = gapTarget allocated * floor
    calc
      _ = (floor / 2 + floor / 2) * gapTarget allocated := by ring1
      _ = floor * gapTarget allocated := congrArg (fun value => value * gapTarget allocated) half
      _ = _ := Fraction.mul_comm _ _
  have sumPaid := (Arithmetic.add_le_add_direct firstPaid lastPaid).trans_eq limitReading
  have ratioPaid : (first + last) / floor ≤ gapTarget allocated := (Field.div_le_iff_pos floorPositive).mpr sumPaid
  have sumNonnegative : 0 ≤ first + last :=
    (show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct firstNonnegative lastNonnegative)
  have ratioNonnegative := Field.div_nonneg_direct sumNonnegative floorPositive.le
  have squarePaid := (Arithmetic.pow_le_pow_direct ratioNonnegative ratioPaid 2).trans
    (gapTarget_sq_lt_target allocatedPositive).le
  have weighted := Arithmetic.mul_le_mul_of_nonneg_right_direct squarePaid weightNonnegative
  have margin : weight < weight + 1 :=
    (show weight = weight + 0 by ring1).trans_lt
      (Arithmetic.add_lt_add_left_direct (by decide : (0 : Fraction.Rational) < 1) weight)
  have terminal := Arithmetic.mul_lt_mul_of_pos_left_direct allocatedPositive margin
  have reading : allocated * (weight + 1) = target :=
    Fraction.Field.div_mul_cancel_of_ne target (weight + 1) denominatorPositive.ne'
  exact weighted.trans_lt (terminal.trans_eq reading)

end Purelib.Approximation.Rational.Request.Square

end
