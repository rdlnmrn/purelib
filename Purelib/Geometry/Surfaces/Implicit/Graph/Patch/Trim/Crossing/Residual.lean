module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Crossing
-- The actual sampled sign is read from the symmetric padding in the stored correction.
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Crossing.Read
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Tactic.Ring

/-! # An actual finite original joint residual in a retained transverse crossing -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Slice

open Purelib.Data.Rat
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_neg_direct abs_of_nonnegative abs_of_nonpositive)
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Arithmetic (scale scale_contains)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation trim : Sparse Rational 3} {box : Box} {normal : Fin 3}
  {patch : Patch equation box normal} {fiber : Fiber box}
  {slice : Slice patch trim fiber} {domain : Bounds}

/-- The same stored corrected interval also encloses the actual oriented sample. -/
public theorem Reading.oriented_trim_at_point {time : Rational} (saved : slice.Reading time) :
    saved.corrected.Contains (slice.orientationFactor * trim.eval saved.point) := by
  let padded := Fraction.abs saved.height.lowerValue * (patch.trimResidualRange slice.ranges).magnitude
  let raw := scale slice.orientationFactor saved.range
  have positive : 0 ≤ padded := Arithmetic.mul_nonneg_direct (Arithmetic.abs_nonneg_direct _)
    (patch.trimResidualRange slice.ranges).magnitude_nonneg
  have rawInside := scale_contains slice.orientationFactor saved.range saved.trim_at_point
  rw [saved.corrected_eq]
  change raw.lower + -padded ≤ slice.orientationFactor * trim.eval saved.point ∧
    slice.orientationFactor * trim.eval saved.point ≤ raw.upper + padded
  have negative : -padded ≤ 0 :=
    (Arithmetic.neg_le_neg_direct positive).trans_eq (show -(0 : Rational) = 0 by decide +kernel)
  have lower := (Arithmetic.add_le_add_direct (Basic.le_refl raw.lower) negative).trans_eq
    (show raw.lower + 0 = raw.lower by ring1)
  exact ⟨lower.trans rawInside.1,
    rawInside.2.trans ((show raw.upper = raw.upper + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl raw.upper) positive))⟩

/-- Read the actual trim residual allowance from the transverse width and both cached original height residuals. -/
public def TransverseBracket.trimAllowance (saved : slice.TransverseBracket domain) : Rational :=
  domain.width * (patch.trimSlopeRange slice.ranges fiber.direction).magnitude +
    (Fraction.abs saved.first.height.lowerValue + Fraction.abs saved.last.height.lowerValue) *
      (patch.trimResidualRange slice.ranges).magnitude

/-- The retained lower sample pays both original polynomial residuals.

The original graph residual is the stored lower height value in
absolute units. The trim residual is bounded by the same transverse
span and both original height residuals, using the retained secants.
This provides an actual finite joint sample for a nonrational crossing.
-/
public theorem TransverseBracket.residual_le (saved : slice.TransverseBracket domain) :
    Fraction.abs (equation.eval saved.first.point) = Fraction.abs saved.first.height.lowerValue ∧
      Fraction.abs (trim.eval saved.first.point) ≤ saved.trimAllowance := by
  refine ⟨saved.first.underlying_residual, ?_⟩
  let first := saved.first.point
  let last := saved.last.point
  let c := slice.orientationFactor
  let f₀ := equation.eval first
  let f₁ := equation.eval last
  let g₀ := trim.eval first
  let g₁ := trim.eval last
  have firstNegative : c * g₀ < 0 := saved.first.oriented_trim_at_point.2.trans_lt saved.negative
  have lastPositive : 0 < c * g₁ := saved.positive.trans_le saved.last.oriented_trim_at_point.1
  have orientationAbs : Fraction.abs c = 1 := by
    unfold c orientationFactor
    cases slice.orientation
    · exact (by decide +kernel : Fraction.abs (1 : Rational) = 1)
    · exact (by decide +kernel : Fraction.abs (-1 : Rational) = 1)
  have trimGap : Fraction.abs g₀ ≤ Fraction.abs (g₁ - g₀) := by
    calc
      _ = Fraction.abs (c * g₀) := by rw [abs_mul_direct, orientationAbs, Fraction.Field.one_mul]
      _ = -(c * g₀) := abs_of_nonpositive firstNegative.le
      _ ≤ c * (g₁ - g₀) := by
        have paid := Arithmetic.add_le_add_right_direct lastPositive.le (-(c * g₀))
        exact (show -(c * g₀) = 0 + -(c * g₀) by ring1).trans_le (paid.trans_eq (by ring1))
      _ ≤ Fraction.abs (c * (g₁ - g₀)) := Basic.le_max_left _ _
      _ = _ := by rw [abs_mul_direct, orientationAbs, Fraction.Field.one_mul]
  obtain ⟨slope, residual, slopeInside, residualInside, increment⟩ :=
    patch.trim_factors slice.ranges fiber.direction slice.transverse
      saved.first.point_inside saved.last.point_inside (fun axis offClock offHeight =>
        (saved.first.point_other axis offClock offHeight).trans (saved.last.point_other axis offClock offHeight).symm)
  rw [saved.first.point_clock, saved.last.point_clock] at increment
  have gap : g₁ - g₀ = domain.width * slope + (f₁ - f₀) * residual := increment
  have equationGap : Fraction.abs (f₁ - f₀) ≤ Fraction.abs saved.first.height.lowerValue +
      Fraction.abs saved.last.height.lowerValue := by
    rw [show f₁ - f₀ = -f₀ + f₁ by ring1]
    exact (abs_add_le_direct _ _).trans_eq (by
      rw [abs_neg_direct, show Fraction.abs f₀ = _ from saved.first.underlying_residual,
        show Fraction.abs f₁ = _ from saved.last.underlying_residual])
  have totalNonnegative : 0 ≤ Fraction.abs saved.first.height.lowerValue +
      Fraction.abs saved.last.height.lowerValue :=
    (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.abs_nonneg_direct _) (Arithmetic.abs_nonneg_direct _))
  apply trimGap.trans
  rw [gap]
  apply (abs_add_le_direct _ _).trans
  rw [abs_mul_direct, abs_mul_direct, abs_of_nonnegative domain.width_nonneg]
  exact Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Bounds.abs_le_magnitude slopeInside) domain.width_nonneg)
    (Arithmetic.mul_le_mul_direct equationGap (Bounds.abs_le_magnitude residualInside)
      (Arithmetic.abs_nonneg_direct _) totalNonnegative)

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Slice
