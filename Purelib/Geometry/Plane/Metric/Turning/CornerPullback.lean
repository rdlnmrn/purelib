module

public import Purelib.Geometry.Plane.Metric.Turning.Axis
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Observation.Scale
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Affine corner readings through the original vertex Jacobian -/

public section

namespace Purelib.Geometry.Plane.Metric.Gram

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane.Point.Affine (affineCombination)
open Purelib.Geometry.Plane.Point.Vector (displacement transform transform_displacement transform_determinant)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod

/-- An actual Gram pullback transports the affine corner coefficient by the same signed Jacobian determinant.

The original affine position and its original constant velocity transform
at the same clock value. The Gram denominator is preserved, and the
alternating numerator uses the determinant of that one vertex Jacobian.
-/
theorem affineTurningForm_pullback (target : Gram Rational) (jacobian : Matrix2 Rational)
    (first last : Point Rational) (time : Rational) :
    target.affineTurningForm (transform jacobian first) (transform jacobian last) time =
      jacobian.determinant * (target.pullback jacobian).affineTurningForm first last time := by
  have position : affineCombination (1 - time) (transform jacobian first) time (transform jacobian last) =
      transform jacobian (affineCombination (1 - time) first time last) := by
    apply Point.ext <;> unfold affineCombination transform <;> ring1
  change target.turningForm
      (affineCombination (1 - time) (transform jacobian first) time (transform jacobian last))
      (displacement (transform jacobian first) (transform jacobian last)) =
    jacobian.determinant * (target.pullback jacobian).turningForm
      (affineCombination (1 - time) first time last) (displacement first last)
  rewrite [position, transform_displacement]
  unfold turningForm
  rewrite [transform_determinant, ← target.pullback_quadrance]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The two finite density coefficients differ by a scalar multiple of the original unweighted corner coefficient. -/
theorem weightedAffineTurning_pullback_sub (source target : Gram Rational) (jacobian : Matrix2 Rational)
    (same : source = target.pullback jacobian) (grid : Quadrature)
    (first last : Point Rational) (time : Rational) :
    grid.density source.determinant * source.affineTurningForm first last time -
      grid.density target.determinant *
        target.affineTurningForm (transform jacobian first) (transform jacobian last) time =
    (grid.density source.determinant - jacobian.determinant * grid.density target.determinant) *
      source.affineTurningForm first last time := by
  have turned := target.affineTurningForm_pullback jacobian first last time
  rewrite [← same] at turned
  rewrite [turned]
  ring1

/-- The two actual weighted corner coefficients pay a pointwise error using the original local Jacobian.

The source and target determinants lie in a common positive interval
containing one. Only the one original vertex Jacobian is used, and both
endpoint vectors are its actual images on the same affine clock.
-/
theorem weightedAffineTurning_pullback_error (source target : Gram Rational) (jacobian : Matrix2 Rational)
    (same : source = target.pullback jacobian) (orientation : 0 < jacobian.determinant)
    (grid : Quadrature) (domain : Interval.Bounds) (positive : 0 < domain.lower)
    (unit : domain.Contains 1) (sourceInside : domain.Contains source.determinant)
    (targetInside : domain.Contains target.determinant) (first last : Point Rational) (time : Rational) :
    Fraction.abs (grid.density source.determinant * source.affineTurningForm first last time -
      grid.density target.determinant *
        target.affineTurningForm (transform jacobian first) (transform jacobian last) time) ≤
      (2 * (1 + domain.upper) * ((1 / 2 : Rational) ^ grid.depth * Quadrature.squareScale domain domain.lower)) *
        Fraction.abs (source.affineTurningForm first last time) := by
  have determinant : source.determinant = jacobian.determinant ^ 2 * target.determinant := by
    rewrite [same, Gram.pullback_determinant]
    ring1
  have paid := grid.density_scale_error domain positive unit targetInside sourceInside orientation determinant
  rewrite [source.weightedAffineTurning_pullback_sub target jacobian same grid first last time,
    Bounds.Abs.abs_mul_direct]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct paid (Arithmetic.abs_nonneg_direct _)

/-- The original weighted tag folds have the same exact local Jacobian correction as their integrands.

Both normalized readings keep the same original cells, signed weights and
period denominator. The correction multiplies that very clock's original
unweighted source reading.
-/
theorem affineCornerReading_pullback_sub (source target : Gram Rational) (jacobian : Matrix2 Rational)
    (same : source = target.pullback jacobian) (grid clock : Quadrature) (first last : Point Rational) :
    source.affineCornerReading grid clock first last -
      target.affineCornerReading grid clock (transform jacobian first) (transform jacobian last) =
    ((grid.density source.determinant - jacobian.determinant * grid.density target.determinant) *
      Cell.taggedReading clock.cells (source.affineTurningForm first last)) / grid.fullTurnDenominator := by
  let scale := grid.density source.determinant - jacobian.determinant * grid.density target.determinant
  let firstRead := fun time => grid.density source.determinant * source.affineTurningForm first last time
  let lastRead := fun time => grid.density target.determinant *
    target.affineTurningForm (transform jacobian first) (transform jacobian last) time
  have split : Cell.taggedReading clock.cells firstRead =
      scale * Cell.taggedReading clock.cells (source.affineTurningForm first last) +
        Cell.taggedReading clock.cells lastRead := by
    calc
      _ = Cell.taggedReading clock.cells (fun time => scale * source.affineTurningForm first last time +
          lastRead time) := by
        apply Cell.taggedReading_congr
        intro cell _
        have point := source.weightedAffineTurning_pullback_sub target jacobian same grid first last cell.start
        change firstRead cell.start - lastRead cell.start = scale * source.affineTurningForm first last cell.start
          at point
        calc
          _ = (firstRead cell.start - lastRead cell.start) + lastRead cell.start := by ring1
          _ = _ := congrArg (· + lastRead cell.start) point
      _ = _ := Cell.taggedReading_linear clock.cells scale (source.affineTurningForm first last) lastRead
  change Cell.taggedReading clock.cells firstRead / grid.fullTurnDenominator -
    Cell.taggedReading clock.cells lastRead / grid.fullTurnDenominator = _
  rewrite [split]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Actual normalized affine corner readings through a positive local Jacobian pay a shared-grid error.

The error is multiplied by the absolute value of the original unweighted
signed fold, divided by the same retained full-turn denominator. Neither
clock, sampled edge, assigned weight nor normalization is replaced.
-/
theorem affineCornerReading_pullback_error (source target : Gram Rational) (jacobian : Matrix2 Rational)
    (same : source = target.pullback jacobian) (orientation : 0 < jacobian.determinant)
    (grid clock : Quadrature) (domain : Interval.Bounds) (positive : 0 < domain.lower)
    (unit : domain.Contains 1) (sourceInside : domain.Contains source.determinant)
    (targetInside : domain.Contains target.determinant) (first last : Point Rational) :
    Fraction.abs (source.affineCornerReading grid clock first last -
      target.affineCornerReading grid clock (transform jacobian first) (transform jacobian last)) ≤
      ((2 * (1 + domain.upper) * ((1 / 2 : Rational) ^ grid.depth *
          Quadrature.squareScale domain domain.lower)) *
        Fraction.abs (Cell.taggedReading clock.cells (source.affineTurningForm first last))) /
          grid.fullTurnDenominator := by
  have determinant : source.determinant = jacobian.determinant ^ 2 * target.determinant := by
    rewrite [same, Gram.pullback_determinant]
    ring1
  have paid := grid.density_scale_error domain positive unit targetInside sourceInside orientation determinant
  have denominator : 0 < grid.fullTurnDenominator :=
    (by decide +kernel : (0 : Rational) < 4).trans_le grid.four_le_fullTurnDenominator
  rewrite [source.affineCornerReading_pullback_sub target jacobian same grid clock first last]
  simp only [Fraction.Field.div_eq_mul_inv_direct, Bounds.Abs.abs_mul_direct,
    Bounds.Abs.abs_of_nonnegative (Field.inv_pos_direct denominator).le]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_right_direct paid (Arithmetic.abs_nonneg_direct _))
    (Field.inv_pos_direct denominator).le

end Purelib.Geometry.Plane.Metric.Gram
