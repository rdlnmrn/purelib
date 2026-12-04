module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial.Map
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Polynomial
public import Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Polynomial.Pullback
public import Purelib.Geometry.Rational.Box.Polynomial.Green
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Boundary.Polynomial
import Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Polynomial.Pullback.Bounds
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Polynomial.Differential
import Purelib.Polynomial.Multivariate.Rational.Integral.Bounds
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Polynomial.Ascending.Rational.Integral.Bounds
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Pure finite moments of the original triangle and cap dissection

The two supplied coefficient banks and their original four-side restriction
caches retain the actual radial triangle and rational cap models. Coefficient
FTC cancels their oppositely oriented shared chord. No programme, source
output, period or assigned region integral enters this exact polynomial law.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Dissection.Polynomial

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Polynomial
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)

variable {map : RationalMap} {index : Quadrant}

/-- The original real-axis polynomial evaluation retains its scalar coefficient reading. -/
private theorem scalar_readback (coefficient : CoefficientPolynomial) (time value : Rational)
    (same : GaussianEvaluation.eval coefficient ⟨time, 0⟩ = (⟨value, 0⟩ : Canonical)) :
    Evaluation.scalarEval time coefficient = value := by
  have actual := congrArg Canonical.re same
  change (GaussianEvaluation.eval coefficient
    (Purelib.Data.Gaussian.RationalEmbedding.ComplexLog.scalar time)).re = value at actual
  rewrite [GaussianEvaluation.eval_scalar] at actual
  exact actual

/-- Actual zero coefficient readings have zero original forward interval integral. -/
private theorem integral_zero (coefficient : CoefficientPolynomial)
    (zero : ∀ time, 0 ≤ time → time ≤ 1 → Evaluation.scalarEval time coefficient = 0) :
    Integral.definiteIntegral coefficient ⟨0, 0⟩ ⟨1, 0⟩ = 0 := by
  have same := Integral.definiteIntegral_eq_of_scalarEval coefficient Basic.zero 0 1 (by decide) (by
    intro time lower upper
    exact (zero time lower upper).trans (by rfl : Evaluation.scalarEval time Basic.zero = 0).symm)
  exact same.trans (Integral.definiteIntegral_zero _ _)

/-- The actual first map partial contracts the same model along the original radial chord. -/
private theorem scale_coefficient (same : map = Triangle.Radial.Map.ofQuadrant index)
    (expressions : RationalMap.Expressions map) (depth : Nat) (point : Point Rational) :
    (PolynomialForm.Pullback.coefficients expressions (Primitive.Polynomial.coefficients depth) 0).eval
      (Point.environment point) =
      PolynomialForm.value (Primitive.Polynomial.coefficients depth)
        (Triangle.Radial.parameterize index point.x point.y) (Triangle.Radial.chord index point.y) := by
  cases same
  have tangent := Triangle.Radial.Map.scale_partial index point
  have first := congrArg Point.x tangent
  have second := congrArg Point.y tangent
  dsimp only at first second
  have actual := PolynomialForm.Pullback.coefficients_eval
    (Triangle.Radial.Map.unit_denominators index) expressions (Primitive.Polynomial.coefficients depth) point 0
  change _ = _ at actual
  rewrite [expressions.first_eq, expressions.first_eq, Point.environment_zero, Point.environment_one,
    Triangle.Radial.Map.eval, first, second] at actual
  exact actual

/-- The actual second map partial contracts the same model with the scaled original chord displacement. -/
private theorem time_coefficient (same : map = Triangle.Radial.Map.ofQuadrant index)
    (expressions : RationalMap.Expressions map) (depth : Nat) (point : Point Rational) :
    (PolynomialForm.Pullback.coefficients expressions (Primitive.Polynomial.coefficients depth) 1).eval
      (Point.environment point) =
      PolynomialForm.value (Primitive.Polynomial.coefficients depth)
        (Triangle.Radial.parameterize index point.x point.y)
        (Point.Vector.scale point.x (Point.Vector.displacement
          (Quadrant.axis index) (Quadrant.axis (Quadrant.next index)))) := by
  cases same
  have tangent := Triangle.Radial.Map.time_partial index point
  have first := congrArg Point.x tangent
  have second := congrArg Point.y tangent
  dsimp only at first second
  have actual := PolynomialForm.Pullback.coefficients_eval
    (Triangle.Radial.Map.unit_denominators index) expressions (Primitive.Polynomial.coefficients depth) point 1
  change _ = _ at actual
  rewrite [expressions.first_eq, expressions.first_eq, Point.environment_zero, Point.environment_one,
    Triangle.Radial.Map.eval, first, second] at actual
  exact actual

/-- Both original axes give the actual determinant one along their same directed chord. -/
private theorem chord_determinant (index : Quadrant) (time : Rational) :
    (Triangle.Radial.chord index time).x *
        (Point.Vector.displacement (Quadrant.axis index) (Quadrant.axis (Quadrant.next index))).y -
      (Triangle.Radial.chord index time).y *
        (Point.Vector.displacement (Quadrant.axis index) (Quadrant.axis (Quadrant.next index))).x = 1 := by
  rewrite [Triangle.Radial.chord, Triangle.parameterize_readback, Quadrant.next_axis]
  have cases : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide
  rcases cases index with rfl | rfl | rfl | rfl <;>
    dsimp only [Quadrant.axis, Point.Vector.displacement, Quadrant.rotate_zero, Quadrant.rotate_one,
      Quadrant.rotate_two, Quadrant.rotate_three] <;> ring1

/-- The two actual original chord points have the same finite reciprocal parameter at the same coordinate. -/
private theorem chord_parameter (index : Quadrant) (time : Rational) :
    Primitive.Polynomial.parameter.eval (Point.environment (Triangle.Radial.chord index time)) =
      Cap.Polynomial.chordParameter.eval (Point.environment (⟨time, 1⟩ : Point Rational)) := by
  rewrite [Primitive.Polynomial.parameter_eval, radiusSquared_eval, Triangle.Radial.chord,
    Triangle.parameterize_readback, Quadrant.rotate_radius, Cap.Polynomial.chord_parameter]
  have two : (2 : Rational) ≠ 0 := by decide
  apply Fraction.Field.mul_right_cancel_of_ne two
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ two]
  ring1

/-- The actual triangle and cap model moments equal their same retained outer coefficient integral.

The supplied coefficient banks are adopted through exact factory equations.
Their original boundary caches retain all four side restrictions. Genuine
map partials give the radial zeros and shared chord coefficient identity;
the original finite polynomial FTC and descending cap endpoint order then
cancel that pair. No source, period, Euler or global balance is an input.
-/
theorem moments_eq_outer (same : map = Triangle.Radial.Map.ofQuadrant index)
    (expressions : RationalMap.Expressions map) (depth : Nat)
    (triangle cap : VectorData (Sparse Rational 2) 2)
    (triangleOriginal : triangle = PolynomialForm.Pullback.coefficients expressions
      (Primitive.Polynomial.coefficients depth))
    (capOriginal : cap = Cap.Polynomial.coefficients depth)
    (triangleBoundary : PolynomialBoundary Box.unit (triangle 0) (triangle 1))
    (capBoundary : PolynomialBoundary Box.unit (cap 0) (cap 1)) :
    (⟨Sparse.rectangleIntegral Box.unit (PolynomialForm.exterior triangle), 0⟩ : Canonical) +
      ⟨Sparse.rectangleIntegral Box.unit (PolynomialForm.exterior cap), 0⟩ =
        Integral.definiteIntegral capBoundary.right ⟨0, 0⟩ ⟨1, 0⟩ := by
  have scaleZero (point : Point Rational) : (triangle 0).eval (Point.environment point) = 0 := by
    rewrite [triangleOriginal, scale_coefficient same, Primitive.Polynomial.value_readback]
    dsimp only [Triangle.Radial.parameterize]
    rewrite [Primitive.Homotopy.contract_readback]
    ring1
  have timeZero (time : Rational) : (triangle 1).eval (Point.environment (⟨0, time⟩ : Point Rational)) = 0 := by
    rewrite [triangleOriginal, time_coefficient same, Primitive.Polynomial.value_readback]
    dsimp only [Point.Vector.scale]
    ring1
  have bottom := integral_zero triangleBoundary.bottom (by
    intro time lower upper
    exact (scalar_readback _ _ _ (triangleBoundary.bottom_eval time)).trans (scaleZero ⟨time, 0⟩))
  have top := integral_zero triangleBoundary.top (by
    intro time lower upper
    exact (scalar_readback _ _ _ (triangleBoundary.top_eval time)).trans (scaleZero ⟨time, 1⟩))
  have left := integral_zero triangleBoundary.left (by
    intro time lower upper
    exact (scalar_readback _ _ _ (triangleBoundary.left_eval time)).trans (timeZero time))
  have capBottom := integral_zero capBoundary.bottom (by
    intro time lower upper
    apply (scalar_readback _ _ _ (capBoundary.bottom_eval time)).trans
    rewrite [capOriginal]
    change (Cap.Polynomial.coefficients depth 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)) = 0
    exact Cap.Polynomial.scale_initial depth time)
  have capLeft := integral_zero capBoundary.left (by
    intro time lower upper
    apply (scalar_readback _ _ _ (capBoundary.left_eval time)).trans
    rewrite [capOriginal]
    change (Cap.Polynomial.coefficients depth 1).eval (Point.environment (⟨0, time⟩ : Point Rational)) = 0
    exact Cap.Polynomial.time_zero depth time)
  have chord : Integral.definiteIntegral triangleBoundary.right ⟨0, 0⟩ ⟨1, 0⟩ =
      Integral.definiteIntegral capBoundary.top ⟨0, 0⟩ ⟨1, 0⟩ := by
    apply Integral.definiteIntegral_eq_of_scalarEval _ _ 0 1 (by decide)
    intro time lower upper
    rewrite [scalar_readback _ _ _ (triangleBoundary.right_eval time),
      scalar_readback _ _ _ (capBoundary.top_eval time)]
    change (triangle 1).eval (Point.environment (⟨1, time⟩ : Point Rational)) =
      (cap 0).eval (Point.environment (⟨time, 1⟩ : Point Rational))
    rewrite [triangleOriginal, capOriginal, time_coefficient same, Triangle.Radial.parameterize_one]
    have tangent : Point.Vector.scale 1
        (Point.Vector.displacement (Quadrant.axis index) (Quadrant.axis (Quadrant.next index))) =
        Point.Vector.displacement (Quadrant.axis index) (Quadrant.axis (Quadrant.next index)) := by
      apply Point.ext <;> dsimp only [Point.Vector.scale] <;> ring1
    rewrite [tangent, Primitive.Polynomial.value_readback, chord_determinant,
      Fraction.Field.mul_one_direct, Cap.Polynomial.coefficients_eval_first]
    change _ = (1 : Rational) * _
    rewrite [Fraction.Field.one_mul]
    exact Sparse.Geometric.sum_eval_congr Primitive.Polynomial.parameter Cap.Polynomial.chordParameter
      _ _ (chord_parameter index time) depth
  have total : triangleBoundary.integral + capBoundary.integral =
      Integral.definiteIntegral capBoundary.right ⟨0, 0⟩ ⟨1, 0⟩ := by
    dsimp only [PolynomialBoundary.integral]
    change Integral.definiteIntegral triangleBoundary.bottom ⟨0, 0⟩ ⟨1, 0⟩ +
      Integral.definiteIntegral triangleBoundary.right ⟨0, 0⟩ ⟨1, 0⟩ +
      Integral.definiteIntegral triangleBoundary.top ⟨1, 0⟩ ⟨0, 0⟩ +
      Integral.definiteIntegral triangleBoundary.left ⟨1, 0⟩ ⟨0, 0⟩ +
      (Integral.definiteIntegral capBoundary.bottom ⟨0, 0⟩ ⟨1, 0⟩ +
        Integral.definiteIntegral capBoundary.right ⟨0, 0⟩ ⟨1, 0⟩ +
        Integral.definiteIntegral capBoundary.top ⟨1, 0⟩ ⟨0, 0⟩ +
        Integral.definiteIntegral capBoundary.left ⟨1, 0⟩ ⟨0, 0⟩) = _
    rewrite [Integral.definiteIntegral_reverse triangleBoundary.top ⟨0, 0⟩ ⟨1, 0⟩,
      Integral.definiteIntegral_reverse triangleBoundary.left ⟨0, 0⟩ ⟨1, 0⟩,
      Integral.definiteIntegral_reverse capBoundary.top ⟨0, 0⟩ ⟨1, 0⟩,
      Integral.definiteIntegral_reverse capBoundary.left ⟨0, 0⟩ ⟨1, 0⟩,
      bottom, top, left, capBottom, capLeft, chord]
    ring1
  rewrite [triangleBoundary.green, capBoundary.green] at total
  exact total

/-- True density and kernel residuals pay the same original triangle/cap dissection moments.

Both original map and formal determinant banks remain the supplied owners.
The actual differentiated finite models and their original four-side caches
cancel the shared chord by coefficient FTC. Comparing independent target
polynomials with those models then reduces their two density moments to
the same original circle kernel test, with only an explicit finite model
remainder. No period, Euler charge or proposed integral balance is supplied.
-/
theorem moments_kernel_error_le {capMap : RationalMap} {boundaries : Boundaries}
    (same : map = Triangle.Radial.Map.ofQuadrant index)
    (expressions : RationalMap.Expressions map)
    (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (capSame : capMap = Cap.Map.ofPrepared prepared)
    (capExpressions : RationalMap.Expressions capMap) (stage : Nat)
    (triangle cap : VectorData (Sparse Rational 2) 2)
    (triangleOriginal : triangle = PolynomialForm.Pullback.coefficients expressions
      (Primitive.Polynomial.coefficients (2 * stage)))
    (capOriginal : cap = Cap.Polynomial.coefficients (2 * stage))
    (triangleBoundary : PolynomialBoundary Box.unit (triangle 0) (triangle 1))
    (capBoundary : PolynomialBoundary Box.unit (cap 0) (cap 1))
    (triangleTarget capTarget : Sparse Rational 2) (outer : CoefficientPolynomial)
    (triangleError capError outerError : Rational)
    (triangleResidual : ∀ scale time, 0 ≤ scale → scale ≤ 1 → 0 ≤ time → time ≤ 1 →
      (density.eval (Point.environment (map.eval ⟨scale, time⟩)) *
          expressions.determinant.eval (Point.environment ⟨scale, time⟩) -
        triangleTarget.eval (Point.environment ⟨scale, time⟩)) ^ 2 ≤ triangleError)
    (capResidual : ∀ scale time, 0 ≤ scale → scale ≤ 1 → 0 ≤ time → time ≤ 1 →
      (density.eval (Point.environment (capMap.eval ⟨scale, time⟩)) *
          capExpressions.determinant.eval (Point.environment ⟨scale, time⟩) -
        capTarget.eval (Point.environment ⟨scale, time⟩)) ^ 2 ≤ capError)
    (outerResidual : ∀ time, 0 ≤ time → time ≤ 1 →
      ((Circle.kernel.eval (Purelib.Data.Gaussian.Cast.Path.ofCoordinate time)).re -
        Evaluation.scalarEval time outer) ^ 2 ≤ outerError) :
    (Sparse.rectangleIntegral Box.unit triangleTarget + Sparse.rectangleIntegral Box.unit capTarget -
      (Integral.definiteIntegral outer ⟨0, 0⟩ ⟨1, 0⟩).re) ^ 2 ≤
        32 * (triangleError + capError) + 8 * outerError + quarterRadius 4104 stage := by
  cases triangleOriginal
  cases capOriginal
  have triangleUnit : map.UnitDenominators := by
    cases same
    exact Triangle.Radial.Map.unit_denominators index
  have triangleModel (scale time : Rational) (scaleLower : 0 ≤ scale) (scaleUpper : scale ≤ 1)
      (timeLower : 0 ≤ time) (timeUpper : time ≤ 1) :
      (density.eval (Point.environment (map.eval ⟨scale, time⟩)) *
          expressions.determinant.eval (Point.environment ⟨scale, time⟩) -
        (PolynomialForm.exterior (PolynomialForm.Pullback.coefficients expressions
          (Primitive.Polynomial.coefficients (2 * stage)))).eval
            (Point.environment ⟨scale, time⟩)) ^ 2 ≤ quarterRadius 64 stage := by
    have disk : InDisk (map.eval ⟨scale, time⟩) := by
      cases same
      exact (Triangle.Radial.Map.contains index ⟨scale, time⟩
        scaleLower scaleUpper timeLower timeUpper).1.1
    have determinant : expressions.determinant.eval (Point.environment (⟨scale, time⟩ : Point Rational)) =
        scale := by
      cases same
      exact Triangle.Radial.Map.determinant_eval index expressions ⟨scale, time⟩
    have paid := Primitive.Polynomial.Pullback.density_error_quarter triangleUnit expressions stage
      ⟨scale, time⟩ disk
    rewrite [determinant] at paid
    rewrite [determinant]
    have square := Arithmetic.pow_le_pow_direct scaleLower scaleUpper 2
    rewrite [one_pow] at square
    have nonnegative : (0 : Rational) ≤ quarterRadius 64 stage :=
      quarterRadius_nonneg
        (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 64) (Nat.zero_le 64)) stage
    have bounded : quarterRadius 64 stage * scale ^ 2 ≤
        quarterRadius 64 stage * 1 :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct square nonnegative
    have scalePaid : quarterRadius 64 stage * scale ^ 2 ≤
        quarterRadius 64 stage :=
      bounded.trans_eq (Fraction.Field.mul_one_direct (quarterRadius 64 stage))
    exact paid.trans scalePaid
  have capModel (scale time : Rational) (scaleLower : 0 ≤ scale) (scaleUpper : scale ≤ 1)
      (timeLower : 0 ≤ time) (timeUpper : time ≤ 1) :
      (density.eval (Point.environment (capMap.eval ⟨scale, time⟩)) *
          capExpressions.determinant.eval (Point.environment ⟨scale, time⟩) -
        (PolynomialForm.exterior (Cap.Polynomial.coefficients (2 * stage))).eval
          (Point.environment ⟨scale, time⟩)) ^ 2 ≤ quarterRadius 64 stage :=
    (Cap.Polynomial.density_error_rate prepared capSame capExpressions stage ⟨scale, time⟩
      scaleLower scaleUpper timeLower timeUpper).trans_eq (Primitive.Polynomial.Pullback.error_quarter stage)
  have moment (target model : Sparse Rational 2) (center : Rational → Rational → Rational)
      (targetError modelError : Rational)
      (targetResidual : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
        (center x y - target.eval (Point.environment ⟨x, y⟩)) ^ 2 ≤ targetError)
      (modelResidual : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
        (center x y - model.eval (Point.environment ⟨x, y⟩)) ^ 2 ≤ modelError) :
      (Sparse.rectangleIntegral Box.unit target - Sparse.rectangleIntegral Box.unit model) ^ 2 ≤
        8 * (targetError + modelError) := by
    have estimate := Sparse.rectangleIntegral_sq_le Box.unit (Sparse.sub target model)
      (2 * (targetError + modelError)) (by
        intro x y xl xu yl yu
        rewrite [Sparse.eval_sub]
        change (target.eval (Point.environment ⟨x, y⟩) - model.eval (Point.environment ⟨x, y⟩)) ^ 2 ≤ _
        have first := targetResidual x y xl xu yl yu
        have last := modelResidual x y xl xu yl yu
        have pair := Bounds.Square.add_sq_le_two
          (-(center x y - target.eval (Point.environment ⟨x, y⟩)))
          (center x y - model.eval (Point.environment ⟨x, y⟩))
        have firstBound := (show (-(center x y - target.eval (Point.environment ⟨x, y⟩))) ^ 2 =
          (center x y - target.eval (Point.environment ⟨x, y⟩)) ^ 2 by ring1).trans_le first
        have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.add_le_add_direct firstBound last) (by decide : (0 : Rational) ≤ 2)
        exact (show (target.eval (Point.environment ⟨x, y⟩) - model.eval (Point.environment ⟨x, y⟩)) ^ 2 =
          (-(center x y - target.eval (Point.environment ⟨x, y⟩)) +
            (center x y - model.eval (Point.environment ⟨x, y⟩))) ^ 2 by ring1).trans_le (pair.trans paid))
    rewrite [Sparse.rectangleIntegral_sub] at estimate
    exact estimate.trans_eq (by change 4 * (2 * (targetError + modelError)) * ((1 - 0) * (1 - 0)) ^ 2 = _; ring1)
  have first := moment triangleTarget
    (PolynomialForm.exterior (PolynomialForm.Pullback.coefficients expressions
      (Primitive.Polynomial.coefficients (2 * stage))))
    (fun x y => density.eval (Point.environment (map.eval ⟨x, y⟩)) *
      expressions.determinant.eval (Point.environment ⟨x, y⟩))
    triangleError (quarterRadius 64 stage) triangleResidual triangleModel
  have last := moment capTarget (PolynomialForm.exterior (Cap.Polynomial.coefficients (2 * stage)))
    (fun x y => density.eval (Point.environment (capMap.eval ⟨x, y⟩)) *
      capExpressions.determinant.eval (Point.environment ⟨x, y⟩))
    capError (quarterRadius 64 stage) capResidual capModel
  have outerPaid := Cap.Boundary.right_integral_error_le (2 * stage) capBoundary outer outerError outerResidual
  have outerRemainder := quarterRadius_antitone (by decide : (0 : Rational) ≤ 1)
    (show stage ≤ 2 * stage by omega0)
  have outerBound := outerPaid.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct outerRemainder (Fraction.Order.Basic.le_refl outerError))
      (by decide : (0 : Rational) ≤ 4))
  have cancellation := congrArg Canonical.re (moments_eq_outer same expressions (2 * stage) _ _ rfl rfl
    triangleBoundary capBoundary)
  change Sparse.rectangleIntegral Box.unit
      (PolynomialForm.exterior (PolynomialForm.Pullback.coefficients expressions
        (Primitive.Polynomial.coefficients (2 * stage)))) +
    Sparse.rectangleIntegral Box.unit (PolynomialForm.exterior (Cap.Polynomial.coefficients (2 * stage))) =
      (Integral.definiteIntegral capBoundary.right ⟨0, 0⟩ ⟨1, 0⟩).re at cancellation
  let dt := Sparse.rectangleIntegral Box.unit triangleTarget - Sparse.rectangleIntegral Box.unit
    (PolynomialForm.exterior (PolynomialForm.Pullback.coefficients expressions
      (Primitive.Polynomial.coefficients (2 * stage))))
  let dc := Sparse.rectangleIntegral Box.unit capTarget - Sparse.rectangleIntegral Box.unit
    (PolynomialForm.exterior (Cap.Polynomial.coefficients (2 * stage)))
  let dk := (Integral.definiteIntegral capBoundary.right ⟨0, 0⟩ ⟨1, 0⟩).re -
    (Integral.definiteIntegral outer ⟨0, 0⟩ ⟨1, 0⟩).re
  have pair := (Bounds.Square.add_sq_le_two dt dc).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct first last)
      (by decide : (0 : Rational) ≤ 2))
  have combined := (Bounds.Square.add_sq_le_two (dt + dc) dk).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct pair outerBound)
      (by decide : (0 : Rational) ≤ 2))
  have decomposition : Sparse.rectangleIntegral Box.unit triangleTarget +
      Sparse.rectangleIntegral Box.unit capTarget - (Integral.definiteIntegral outer ⟨0, 0⟩ ⟨1, 0⟩).re =
      (dt + dc) + dk := by
    dsimp only [dt, dc, dk]
    rewrite [← cancellation]
    ring1
  rewrite [decomposition]
  exact combined.trans_eq (by
    simp only [-eq_self, -iff_self, quarterRadius_eq_mul_pow]
    ring1)

/-- The actual all-stage coefficient/cache family removes only the auxiliary dissection-model remainder.

Every selected finite depth uses the same supplied maps, formal determinant
banks and original coefficient/four-side caches. The gap-selected finite
quarter-radius law removes their model allowance while preserving all
independent true density and kernel residuals. No completed integral,
period value or proposed Stokes balance occurs as an input.
-/
theorem moments_kernel_bound {capMap : RationalMap} {boundaries : Boundaries}
    (same : map = Triangle.Radial.Map.ofQuadrant index)
    (expressions : RationalMap.Expressions map)
    (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (capSame : capMap = Cap.Map.ofPrepared prepared)
    (capExpressions : RationalMap.Expressions capMap)
    (triangle cap : Nat → VectorData (Sparse Rational 2) 2)
    (triangleOriginal : ∀ stage, triangle stage = PolynomialForm.Pullback.coefficients expressions
      (Primitive.Polynomial.coefficients (2 * stage)))
    (capOriginal : ∀ stage, cap stage = Cap.Polynomial.coefficients (2 * stage))
    (triangleBoundary : ∀ stage, PolynomialBoundary Box.unit (triangle stage 0) (triangle stage 1))
    (capBoundary : ∀ stage, PolynomialBoundary Box.unit (cap stage 0) (cap stage 1))
    (triangleTarget capTarget : Sparse Rational 2) (outer : CoefficientPolynomial)
    (triangleError capError outerError : Rational)
    (triangleResidual : ∀ scale time, 0 ≤ scale → scale ≤ 1 → 0 ≤ time → time ≤ 1 →
      (density.eval (Point.environment (map.eval ⟨scale, time⟩)) *
          expressions.determinant.eval (Point.environment ⟨scale, time⟩) -
        triangleTarget.eval (Point.environment ⟨scale, time⟩)) ^ 2 ≤ triangleError)
    (capResidual : ∀ scale time, 0 ≤ scale → scale ≤ 1 → 0 ≤ time → time ≤ 1 →
      (density.eval (Point.environment (capMap.eval ⟨scale, time⟩)) *
          capExpressions.determinant.eval (Point.environment ⟨scale, time⟩) -
        capTarget.eval (Point.environment ⟨scale, time⟩)) ^ 2 ≤ capError)
    (outerResidual : ∀ time, 0 ≤ time → time ≤ 1 →
      ((Circle.kernel.eval (Purelib.Data.Gaussian.Cast.Path.ofCoordinate time)).re -
        Evaluation.scalarEval time outer) ^ 2 ≤ outerError) :
    (Sparse.rectangleIntegral Box.unit triangleTarget + Sparse.rectangleIntegral Box.unit capTarget -
      (Integral.definiteIntegral outer ⟨0, 0⟩ ⟨1, 0⟩).re) ^ 2 ≤
        32 * (triangleError + capError) + 8 * outerError := by
  apply le_of_le_add_quarterRadius _ _ 4104
    (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 4104) (Nat.zero_le 4104))
  intro stage
  exact moments_kernel_error_le same expressions prepared capSame capExpressions stage
    (triangle stage) (cap stage) (triangleOriginal stage) (capOriginal stage)
    (triangleBoundary stage) (capBoundary stage) triangleTarget capTarget outer
    triangleError capError outerError triangleResidual capResidual outerResidual

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Dissection.Polynomial

end
