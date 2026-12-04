module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Observation
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Integration.Partition.Length
import Purelib.Tactic.Ring

/-! # Finite positive rescaling of two original quarter-period parameters -/

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Data.Rat.Bounds.Abs (abs_add_le_direct abs_mul_direct abs_of_nonnegative abs_sub_comm_direct)

/-- A positive parameter has a positive original quarter reading at every finite grid. -/
private theorem read_positive (grid : Quadrature) {parameter : Rational} (positive : 0 < parameter) :
    0 < grid.read parameter :=
  (Field.inv_pos_direct (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) positive.le)).trans_le
    (grid.read_lower positive le_rfl)

/-- A denominator floor from the actual left tags and positive quadratic parameter. -/
private def leftTagFloor (grid : Quadrature) (source : Rational) : Rational :=
  max (min 1 source / 2) (((1 / 2 : Rational) ^ grid.depth) ^ 2)

/-- A coarse envelope for the two positive readings in a rescaled quarter comparison.

The source uses the larger of its positive parameter floor and the
squared distance of the last left tag from the finishing axis. A target
parameter at least one has quarter reading at most two.
-/
public def scaledReadEnvelope (grid : Quadrature) (source scale : Rational) : Rational :=
  max (scale * (leftTagFloor grid source)⁻¹) 2

/-- The difference of the actual scaled source and target readings fits the left-tag envelope. -/
public theorem scaled_read_error_le_envelope (grid : Quadrature) {source target scale : Rational}
    (sourcePositive : 0 < source) (targetOne : 1 ≤ target) (scaleNonnegative : 0 ≤ scale) :
    Fraction.abs (scale * grid.read source - grid.read target) ≤ grid.scaledReadEnvelope source scale := by
  let width := (1 / 2 : Rational) ^ grid.depth
  let sourceFloor := leftTagFloor grid source
  let stop := (sourceFloor)⁻¹
  have lowerPositive : 0 < min 1 source := Basic.lt_min (by decide +kernel) sourcePositive
  have floorPositive : 0 < sourceFloor :=
    (Field.div_pos_direct lowerPositive (by decide +kernel)).trans_le (Basic.le_max_left _ _)
  have widthPositive : 0 < width := Arithmetic.pow_pos_direct (by decide +kernel) _
  have sourceTags (cell : Cell) (belongs : cell ∈ grid.cells) :
      0 ≤ kernel source cell.start ∧ kernel source cell.start ≤ stop := by
    have finish := (grid.contained belongs).2.2
    change cell.finish ≤ 1 at finish
    have distance := Arithmetic.sub_le_sub_right_direct finish cell.start
    change cell.signedLength ≤ _ at distance
    have width_le : width ≤ 1 - cell.start := (grid.signedLength belongs).symm.le.trans distance
    have squared := Arithmetic.pow_le_pow_direct widthPositive.le width_le 2
    have tagFloor : sourceFloor ≤ norm source cell.start := by
      apply Basic.max_le
      · exact floor_le_norm lowerPositive.le (Basic.min_le_left _ _) (Basic.min_le_right _ _) _
      · calc
          width ^ 2 ≤ (1 - cell.start) ^ 2 := squared
          _ = (1 - cell.start) ^ 2 + 0 := by ring1
          _ ≤ norm source cell.start := Arithmetic.add_le_add_direct le_rfl
            (Arithmetic.mul_nonneg_direct sourcePositive.le (Arithmetic.sq_nonneg_direct _))
    exact ⟨(kernel_pos sourcePositive _).le, Field.inv_le_inv_of_pos_direct floorPositive tagFloor⟩
  have targetPositive : 0 < target := (by decide +kernel : (0 : Rational) < 1).trans_le targetOne
  have targetTags (cell : Cell) (_belongs : cell ∈ grid.cells) :
      0 ≤ kernel target cell.start ∧ kernel target cell.start ≤ 2 :=
    ⟨(kernel_pos targetPositive _).le, (kernel_le (lower := 1) (by decide +kernel) le_rfl targetOne _).trans_eq
      (by decide +kernel)⟩
  have sourceBounds := grid.chain.taggedReading_bounds grid.ordered (kernel source) sourceTags
  have targetBounds := grid.chain.taggedReading_bounds grid.ordered (kernel target) targetTags
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul, Fraction.Field.one_mul] at sourceBounds
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul, Fraction.Field.one_mul] at targetBounds
  let a := scale * grid.read source
  let b := grid.read target
  have firstNonnegative : 0 ≤ a := Arithmetic.mul_nonneg_direct scaleNonnegative sourceBounds.1
  have lastNonnegative : 0 ≤ b := targetBounds.1
  have firstUpper : a ≤ grid.scaledReadEnvelope source scale :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct sourceBounds.2 scaleNonnegative).trans (Basic.le_max_left _ _)
  have lastUpper : b ≤ grid.scaledReadEnvelope source scale := targetBounds.2.trans (Basic.le_max_right _ _)
  change max (a - b) (-(a - b)) ≤ _
  apply Basic.max_le
  · calc
      a - b ≤ a - 0 := Arithmetic.sub_le_sub_direct le_rfl lastNonnegative
      _ = a := by ring1
      _ ≤ _ := firstUpper
  · calc
      -(a - b) = b - a := by ring1
      _ ≤ b - 0 := Arithmetic.sub_le_sub_direct le_rfl firstNonnegative
      _ = b := by ring1
      _ ≤ _ := lastUpper

/-- Two original quarter sums related by a positive rational scale have an explicit finite readback bound.

The original parameters satisfy `source = scale² * target`. The same
retained parameter domain pays both comparisons to the original unit
quarter. Factoring their squared difference removes the extra power.
-/
public theorem scaled_read_error (grid : Quadrature) (domain : Interval.Bounds)
    (positive : 0 < domain.lower) (unit : domain.Contains 1) {source target scale : Rational}
    (sourceIn : domain.Contains source) (targetIn : domain.Contains target) (targetOne : 1 ≤ target)
    (scaleNonnegative : 0 ≤ scale) (same : source = scale ^ 2 * target) :
    Fraction.abs (scale * grid.read source - grid.read target) ≤
      4 * ((1 / 2 : Rational) ^ grid.depth * squareScale domain domain.lower) := by
  let error := (1 / 2 : Rational) ^ grid.depth * squareScale domain domain.lower
  let a := scale * grid.read source
  let b := grid.read target
  let baseline := grid.read 1 ^ 2
  let first := source * grid.read source ^ 2
  let last := target * grid.read target ^ 2
  have sourcePaid : Fraction.abs (first - baseline) ≤ error :=
    grid.parameter_square_to_one_error domain positive unit sourceIn
  have targetPaid : Fraction.abs (baseline - last) ≤ error := by
    rw [abs_sub_comm_direct]
    exact grid.parameter_square_to_one_error domain positive unit targetIn
  have squarePaid : Fraction.abs (first - last) ≤ error + error := by
    rw [show first - last = (first - baseline) + (baseline - last) by ring1]
    exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct sourcePaid targetPaid)
  have aNonnegative : 0 ≤ a := Arithmetic.mul_nonneg_direct scaleNonnegative
    (read_positive grid (positive.trans_le sourceIn.1)).le
  have targetPositive := positive.trans_le targetIn.1
  have bPositive := read_positive grid targetPositive
  have sumPositive : 0 < a + b := Arithmetic.add_pos_of_nonneg_of_pos_direct aNonnegative bPositive
  have half : (1 / 2 : Rational) ≤ target * (a + b) := by
    have divisor := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel : (0 : Rational) < 1)
      targetPositive.le
    have ratio : (1 / 2 : Rational) ≤ target / (1 + target) := by
      apply (Field.le_div_iff_pos divisor).mpr
      calc
        _ = (1 / 2 : Rational) * 1 + (1 / 2 : Rational) * target := by ring1
        _ ≤ (1 / 2 : Rational) * target + (1 / 2 : Rational) * target :=
          Arithmetic.add_le_add_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct targetOne
            (by decide +kernel)) le_rfl
        _ = ((1 / 2 : Rational) + 1 / 2) * target := by ring1
        _ = target := by rw [show (1 / 2 : Rational) + 1 / 2 = 1 by decide +kernel, Fraction.Field.one_mul]
    have density := grid.density_lower targetPositive (lower := target) (upper := target) le_rfl le_rfl
    exact ratio.trans (density.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
      ((show b = 0 + b by ring1).trans_le (Arithmetic.add_le_add_direct aNonnegative le_rfl)) targetPositive.le))
  have factored : first - last = (a - b) * (target * (a + b)) := by
    unfold first last a b
    rw (occs := .pos [1]) [same]
    ring1
  rw [factored, abs_mul_direct, abs_of_nonnegative (Arithmetic.mul_pos_direct targetPositive sumPositive).le]
    at squarePaid
  have paid := (Arithmetic.mul_le_mul_of_nonneg_left_direct half (Arithmetic.abs_nonneg_direct (a - b))).trans
    squarePaid
  apply Arithmetic.le_of_mul_le_mul_right_direct (c := (1 / 2 : Rational)) _ (by decide +kernel)
  apply paid.trans_eq
  change error + error = (4 * error) * (1 / 2)
  calc
    _ = 2 * error := by ring1
    _ = (4 * (1 / 2)) * error := by rw [show (4 : Rational) * (1 / 2) = 2 by decide +kernel]
    _ = _ := by ring1

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
