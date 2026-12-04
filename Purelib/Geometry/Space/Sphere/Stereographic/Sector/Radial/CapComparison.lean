module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Radial.Polynomial
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Boundary
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Boundary.Polynomial
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Finite radial and cap boundary comparison

The actual radial rectangle moment and the supplied original cap's right
source sample are compared through their independently retained angular
polynomials. The estimate does not identify their regions or a limiting value.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Radial.CapComparison

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Ascending.Rational
open Purelib.Approximation.Rational
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.Integration.Polynomial.Gaussian.Segment.Basic (PolynomialSegment)

/-- The supplied right source samples the integral of its own retained coefficient cache. -/
theorem right_sample (stage : Nat) (boundary : Cap.Boundary.Model stage) :
    boundary.rightSource.integralSample = Integral.definiteIntegral boundary.right ⟨0, 0⟩ ⟨1, 0⟩ := by
  exact PolynomialSegment.ofRationalInterval_sample boundary.right ⟨0, 0⟩ ⟨1, 0⟩

/-- The actual radial moment and supplied cap right-source sample have a finite squared-error bound.

The prepared original arc pays the radial moment estimate. The supplied cap
cache pays its independently read right integral at the same doubled depth.
-/
theorem moment_right (boundaries : Boundaries) {index : Quadrant}
    (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (stage : Nat) (boundary : Cap.Boundary.Model stage) :
    (Sparse.rectangleIntegral Box.unit (Polynomial.density (2 * stage)) -
      boundary.rightSource.integralSample.re) ^ 2 ≤ quarterRadius 8728 stage := by
  have radial := Polynomial.moment_outer prepared stage
  have cap := Cap.Boundary.right_integral_error_le (2 * stage) boundary
    (Polynomial.outer (2 * stage)) (quarterRadius 1 stage) (Polynomial.outer_error stage)
  have order : stage ≤ 2 * stage := by omega0
  have weak := quarterRadius_antitone (by decide : (0 : Rational) ≤ 1) order
  have capBound :
      ((Integral.definiteIntegral boundary.right ⟨0, 0⟩ ⟨1, 0⟩).re -
        (Integral.definiteIntegral (Polynomial.outer (2 * stage)) ⟨0, 0⟩ ⟨1, 0⟩).re) ^ 2 ≤
        8 * quarterRadius 1 stage := by
    apply cap.trans
    have added := Arithmetic.add_le_add_direct weak (Basic.le_refl (quarterRadius 1 stage))
    have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct added (by decide : (0 : Rational) ≤ 4)
    exact paid.trans_eq (by ring1)
  rewrite [right_sample stage boundary]
  have pair := Bounds.Square.add_sq_le_two
    (Sparse.rectangleIntegral Box.unit (Polynomial.density (2 * stage)) -
      (Integral.definiteIntegral (Polynomial.outer (2 * stage)) ⟨0, 0⟩ ⟨1, 0⟩).re)
    ((Integral.definiteIntegral (Polynomial.outer (2 * stage)) ⟨0, 0⟩ ⟨1, 0⟩).re -
      (Integral.definiteIntegral boundary.right ⟨0, 0⟩ ⟨1, 0⟩).re)
  have symmetric (a b : Rational) : (a - b) ^ 2 = (b - a) ^ 2 := by ring1
  rewrite [symmetric] at capBound
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct radial capBound)
    (by decide : (0 : Rational) ≤ 2)
  calc
    _ = ((Sparse.rectangleIntegral Box.unit (Polynomial.density (2 * stage)) -
          (Integral.definiteIntegral (Polynomial.outer (2 * stage)) ⟨0, 0⟩ ⟨1, 0⟩).re) +
        ((Integral.definiteIntegral (Polynomial.outer (2 * stage)) ⟨0, 0⟩ ⟨1, 0⟩).re -
          (Integral.definiteIntegral boundary.right ⟨0, 0⟩ ⟨1, 0⟩).re)) ^ 2 := by ring1
    _ ≤ 2 * ((Sparse.rectangleIntegral Box.unit (Polynomial.density (2 * stage)) -
          (Integral.definiteIntegral (Polynomial.outer (2 * stage)) ⟨0, 0⟩ ⟨1, 0⟩).re) ^ 2 +
        ((Integral.definiteIntegral (Polynomial.outer (2 * stage)) ⟨0, 0⟩ ⟨1, 0⟩).re -
          (Integral.definiteIntegral boundary.right ⟨0, 0⟩ ⟨1, 0⟩).re) ^ 2) := pair
    _ ≤ 2 * (quarterRadius 4356 stage + 8 * quarterRadius 1 stage) := paid
    _ = _ := by
      rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow,
        quarterRadius_eq_mul_pow, Fraction.Field.one_mul]
      ring1

/-- The comparison allowance strictly decreases at each finite stage. -/
theorem allowance_strict (stage : Nat) :
    quarterRadius 8728 (stage + 1) < quarterRadius 8728 stage := by
  rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, pow_succ]
  have positive : (0 : Rational) < (8728 : Nat) := Fraction.Cast.Order.natCast_pos_direct (by decide)
  have factorPositive : 0 < (8728 : Rational) * (1 / 4 : Rational) ^ stage :=
    Arithmetic.mul_pos_direct positive (Arithmetic.pow_pos_direct (by decide) stage)
  have less := Arithmetic.mul_lt_mul_of_pos_left_direct factorPositive (by decide : (1 / 4 : Rational) < 1)
  calc
    _ = ((8728 : Rational) * (1 / 4 : Rational) ^ stage) * (1 / 4) := by ring1
    _ < ((8728 : Rational) * (1 / 4 : Rational) ^ stage) * 1 := less
    _ = _ := by ring1

/-- Compute a finite stage for a requested squared-error tolerance. -/
@[expose] def stageFor (tolerance : Rational) : Nat :=
  Geometric.Search.firstQuarterBelow 8728 0 tolerance

/-- Every positive tolerance is paid by the computed stage. -/
theorem stageFor_accurate (tolerance : Rational) (positive : 0 < tolerance) :
    quarterRadius 8728 (stageFor tolerance) < tolerance := by
  have scalePositive : (0 : Rational) < (8728 : Nat) := Fraction.Cast.Order.natCast_pos_direct (by decide)
  exact Geometric.Search.firstQuarterBelow_accurate 8728 scalePositive.le 0 tolerance positive

/-- The computed stage compares the actual radial moment with the supplied cap source at any positive tolerance. -/
theorem moment_right_requested (boundaries : Boundaries) {index : Quadrant}
    (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (tolerance : Rational) (positive : 0 < tolerance)
    (boundary : Cap.Boundary.Model (stageFor tolerance)) :
    (Sparse.rectangleIntegral Box.unit (Polynomial.density (2 * stageFor tolerance)) -
      boundary.rightSource.integralSample.re) ^ 2 < tolerance :=
  (moment_right boundaries prepared (stageFor tolerance) boundary).trans_lt (stageFor_accurate tolerance positive)

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Radial.CapComparison

end
