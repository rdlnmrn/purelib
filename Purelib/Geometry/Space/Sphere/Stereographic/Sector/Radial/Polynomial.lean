module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Radial
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Polynomial
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Boundary.Polynomial
import Purelib.Data.Rat.Bounds.Square
import Purelib.Tactic.QuotientFreeOmega
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Finite polynomial models of the original radial sector

The scale factor is the actual coordinate partial of the finite radial
primitive. The angular factor is the original cap's angular geometric
model. Both factors retain their actual executable sparse coefficient tables.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Radial.Polynomial

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Approximation.Rational
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Rational.Plane
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Geometry.Rational (Box)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The original scale coordinate's dyadic reciprocal parameter. -/
@[expose] def scaleParameter : Sparse Rational 2 :=
  let scale := Sparse.atom 0
  Sparse.mul (Sparse.constant (1 / 2)) (Sparse.sub (Sparse.constant 1) (Sparse.mul scale scale))

/-- The actual finite polynomial primitive in the radial coordinate. -/
@[expose] def scalePrimitive (depth : Nat) : Sparse Rational 2 :=
  let scale := Sparse.atom 0
  Sparse.mul (Sparse.mul scale scale) (Sparse.Geometric.sum scaleParameter depth)

/-- The finite radial density model uses the actual derivative and retained angular model. -/
@[expose] def density (depth : Nat) : Sparse Rational 2 :=
  let radial := Sparse.derivative 0 (scalePrimitive depth)
  let angular := Sparse.Geometric.sum Cap.Polynomial.angularParameter depth
  Sparse.mul radial angular

/-- The scale parameter reads half the complement of the squared radial coordinate. -/
theorem scaleParameter_eval (point : Point Rational) :
    scaleParameter.eval (Point.environment point) = (1 - point.x ^ 2) / 2 := by
  dsimp only [scaleParameter]
  rewrite [Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_sub, Sparse.eval_constant,
    Sparse.eval_mul, Sparse.eval_atom, Point.environment_zero]
  rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The retained radial geometric factor has its exact finite remainder. -/
theorem scale_remainder (depth : Nat) (point : Point Rational) :
    (1 - (1 - point.x ^ 2) / 2) *
        (Sparse.Geometric.sum scaleParameter depth).eval (Point.environment point) =
      1 - ((1 - point.x ^ 2) / 2) ^ (depth + 1) := by
  have actual := Sparse.Geometric.remainder scaleParameter (Point.environment point) depth
  rewrite [scaleParameter_eval] at actual
  exact actual

/-- The retained radial factor's actual derivative obeys its differentiated finite remainder. -/
theorem scale_partial_remainder (depth : Nat) (point : Point Rational) :
    (1 - scaleParameter.eval (Point.environment point)) *
        (Sparse.derivative 0 (Sparse.Geometric.sum scaleParameter depth)).eval (Point.environment point) -
      (Sparse.derivative 0 scaleParameter).eval (Point.environment point) *
        (Sparse.Geometric.sum scaleParameter depth).eval (Point.environment point) =
      -((depth + 1 : Nat) : Rational) * (scaleParameter.eval (Point.environment point)) ^ depth *
        (Sparse.derivative 0 scaleParameter).eval (Point.environment point) :=
  Sparse.Geometric.partial_remainder scaleParameter (Point.environment point) 0 depth

/-- An actual coordinate atom has its matching unit partial. -/
private theorem scale_atom_partial (point : Point Rational) :
    (Sparse.derivative 0 (Sparse.atom 0)).eval (Point.environment point) = 1 := by
  have actual := (RationalFunction.derivative_eval_ofPolynomial 0 (Point.environment point)
    (Sparse.atom 0)).symm.trans
      (RationalFunction.derivative_eval_coordinate (Point.environment point) 0 0)
  exact actual

/-- The actual derivative reads the finite radial product rule at the original coordinates. -/
theorem scalePrimitive_partial (depth : Nat) (point : Point Rational) :
    (Sparse.derivative 0 (scalePrimitive depth)).eval (Point.environment point) =
      2 * point.x * (Sparse.Geometric.sum scaleParameter depth).eval (Point.environment point) +
        point.x ^ 2 * (Sparse.derivative 0 (Sparse.Geometric.sum scaleParameter depth)).eval
          (Point.environment point) := by
  dsimp only [scalePrimitive]
  rewrite [Sparse.eval_partial_mul, Sparse.eval_partial_mul, scale_atom_partial,
    Sparse.eval_mul, Sparse.eval_atom, Point.environment_zero]
  ring1

/-- The scale parameter has the matching negative scale-coordinate partial. -/
theorem scaleParameter_partial (point : Point Rational) :
    (Sparse.derivative 0 scaleParameter).eval (Point.environment point) = -point.x := by
  dsimp only [scaleParameter]
  rewrite [Sparse.eval_partial_mul, Sparse.eval_partial_constant, Sparse.eval_constant,
    Sparse.eval_partial_sub, Sparse.eval_partial_constant, Sparse.eval_partial_mul,
    scale_atom_partial, Sparse.eval_atom, Point.environment_zero]
  have half : (1 / 2 : Rational) * 2 = 1 := by decide
  calc
    _ = -((1 / 2 : Rational) * 2) * point.x := by ring1
    _ = _ := by rewrite [half]; ring1

/-- Equal parameter values and partials give equal partials of their actual finite models. -/
private theorem geometric_partial_congr (left right : Sparse Rational 2)
    (leftEnv rightEnv : Fin 2 → Rational) (same : left.eval leftEnv = right.eval rightEnv)
    (samePartial : (Sparse.derivative 0 left).eval leftEnv = (Sparse.derivative 0 right).eval rightEnv)
    (depth : Nat) :
    (Sparse.derivative 0 (Sparse.Geometric.sum left depth)).eval leftEnv =
      (Sparse.derivative 0 (Sparse.Geometric.sum right depth)).eval rightEnv := by
  induction depth with
  | zero =>
      rewrite [Sparse.Geometric.sum_zero, Sparse.Geometric.sum_zero,
        Sparse.eval_partial_constant, Sparse.eval_partial_constant]
      rfl
  | succ depth induction =>
      rewrite [Sparse.Geometric.partial_succ, Sparse.Geometric.partial_succ, samePartial,
        Sparse.Geometric.sum_eval_congr left right leftEnv rightEnv same depth, same, induction]
      rfl

/-- The derivative model is scale times the original sphere primitive's differentiated model.

The original primitive is evaluated at the point with the same scale and
zero second coordinate. The geometric values and their matching partials
come from the actual finite recurrences, including at the collapsed center.
-/
theorem scalePrimitive_exterior (depth : Nat) (point : Point Rational) :
    (Sparse.derivative 0 (scalePrimitive depth)).eval (Point.environment point) =
      point.x * (Plane.PolynomialForm.exterior (Primitive.Polynomial.coefficients depth)).eval
        (Point.environment (⟨point.x, 0⟩ : Point Rational)) := by
  let radial : Point Rational := ⟨point.x, 0⟩
  have same : scaleParameter.eval (Point.environment point) =
      Primitive.Polynomial.parameter.eval (Point.environment radial) := by
    rewrite [scaleParameter_eval, Primitive.Polynomial.parameter_eval, radiusSquared_eval]
    dsimp only [radial]
    congr 1
    ring1
  have samePartial : (Sparse.derivative 0 scaleParameter).eval (Point.environment point) =
      (Sparse.derivative 0 Primitive.Polynomial.parameter).eval (Point.environment radial) := by
    rewrite [scaleParameter_partial, Primitive.Polynomial.parameter_partial, Point.environment_zero]
    rfl
  have values := Sparse.Geometric.sum_eval_congr scaleParameter Primitive.Polynomial.parameter
    (Point.environment point) (Point.environment radial) same depth
  have partials := geometric_partial_congr scaleParameter Primitive.Polynomial.parameter
    (Point.environment point) (Point.environment radial) same samePartial depth
  rewrite [scalePrimitive_partial, Primitive.Polynomial.exterior_readback, values, partials]
  dsimp only [radial]
  ring1

/-- The genuine radial derivative model inherits the original sphere-density rate on the unit scale interval. -/
theorem scale_error (stage : Nat) (point : Point Rational)
    (lower : 0 ≤ point.x) (upper : point.x ≤ 1) :
    (point.x * Stereographic.density.eval (Point.environment (⟨point.x, 0⟩ : Point Rational)) -
      (Sparse.derivative 0 (scalePrimitive (2 * stage))).eval (Point.environment point)) ^ 2 ≤
      (8 * ((1 / 2 : Rational) ^ stage)) ^ 2 := by
  let radial : Point Rational := ⟨point.x, 0⟩
  have square := Arithmetic.pow_le_pow_direct lower upper 2
  rewrite [one_pow] at square
  have disk : InDisk radial := by
    change radiusSquared.eval (Point.environment radial) ≤ 1
    rewrite [radiusSquared_eval]
    change point.x * point.x + 0 * 0 ≤ 1
    have identity (value : Rational) : value * value + 0 * 0 = value ^ 2 := by ring1
    rewrite [identity]
    exact square
  have paid := Primitive.Polynomial.density_error_rate stage radial disk
  have bound := Arithmetic.mul_le_mul_direct square paid
    (Arithmetic.sq_nonneg_direct _) (by decide : (0 : Rational) ≤ 1)
  rewrite [scalePrimitive_exterior]
  have factor (scale actual model : Rational) :
      (scale * actual - scale * model) ^ 2 = scale ^ 2 * (actual - model) ^ 2 := by ring1
  rewrite [factor]
  exact bound.trans_eq (Fraction.Field.one_mul _)

/-- The actual model reads the product of the retained radial derivative and angular factor. -/
theorem density_eval (depth : Nat) (point : Point Rational) :
    (density depth).eval (Point.environment point) =
      (2 * point.x * (Sparse.Geometric.sum scaleParameter depth).eval (Point.environment point) +
        point.x ^ 2 * (Sparse.derivative 0 (Sparse.Geometric.sum scaleParameter depth)).eval
          (Point.environment point)) *
        (Sparse.Geometric.sum Cap.Polynomial.angularParameter depth).eval (Point.environment point) := by
  dsimp only [density]
  rewrite [Sparse.eval_mul, scalePrimitive_partial]
  rfl

/-- The retained angular model depends only on the original time coordinate. -/
theorem angular_eval (depth : Nat) (scale time : Rational) :
    (Sparse.Geometric.sum Cap.Polynomial.angularParameter depth).eval
        (Point.environment (⟨scale, time⟩ : Point Rational)) =
      (Sparse.Geometric.sum Cap.Polynomial.angularParameter depth).eval
        (Point.environment (⟨1, time⟩ : Point Rational)) := by
  apply Sparse.Geometric.sum_eval_congr
  rewrite [Cap.Polynomial.angularParameter_eval, Cap.Polynomial.angularParameter_eval]
  rfl

/-- The original angular geometric factor remains between zero and two on its unit-time interval. -/
theorem angular_bounds (depth : Nat) (scale time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ (Sparse.Geometric.sum Cap.Polynomial.angularParameter depth).eval
        (Point.environment (⟨scale, time⟩ : Point Rational)) ∧
      (Sparse.Geometric.sum Cap.Polynomial.angularParameter depth).eval
        (Point.environment (⟨scale, time⟩ : Point Rational)) ≤ 2 := by
  let point : Point Rational := ⟨scale, time⟩
  have parameter := Cap.Polynomial.angular_bounds point lower upper
  induction depth with
  | zero =>
      rewrite [Sparse.Geometric.sum_zero, Sparse.eval_constant]
      constructor <;> decide
  | succ depth induction =>
      rewrite [Sparse.Geometric.sum_succ, Sparse.eval_add, Sparse.eval_constant, Sparse.eval_mul]
      constructor
      · exact (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide)
          (Arithmetic.mul_nonneg_direct parameter.1 induction.1)).le
      · have product := Arithmetic.mul_le_mul_direct parameter.2 induction.2 induction.1
          (by decide : (0 : Rational) ≤ 1 / 2)
        have added := Arithmetic.add_le_add_direct (show (1 : Rational) ≤ 1 from Basic.le_refl 1) product
        exact added.trans_eq (by decide : (1 : Rational) + (1 / 2) * 2 = 2)

/-- The genuine scale-weighted sphere density has square at most sixteen on the original unit scale interval. -/
theorem scale_density_square (scale : Rational) (lower : 0 ≤ scale) (upper : scale ≤ 1) :
    (scale * Stereographic.density.eval (Point.environment (⟨scale, 0⟩ : Point Rational))) ^ 2 ≤ 16 := by
  let point : Point Rational := ⟨scale, 0⟩
  have square := Arithmetic.pow_le_pow_direct lower upper 2
  rewrite [one_pow] at square
  have disk : point.x * point.x + point.y * point.y ≤ 1 := by
    change scale * scale + 0 * 0 ≤ 1
    have identity (value : Rational) : value * value + 0 * 0 = value ^ 2 := by ring1
    rewrite [identity]
    exact square
  have densityBound := Stereographic.density_bounds point disk
  have nonnegative : 0 ≤ Stereographic.density.eval (Point.environment point) :=
    (by decide : (0 : Rational) ≤ 1).trans densityBound.1
  have product := Arithmetic.mul_le_mul_direct upper densityBound.2 nonnegative (by decide : (0 : Rational) ≤ 1)
  have productNonnegative := Arithmetic.mul_nonneg_direct lower nonnegative
  have bound : scale * Stereographic.density.eval (Point.environment point) ≤ 4 :=
    product.trans_eq (by decide : (1 : Rational) * 4 = 4)
  exact (Arithmetic.pow_le_pow_direct productNonnegative bound 2).trans_eq (by decide : (4 : Rational) ^ 2 = 16)

/-- The original radial density is the same sphere-density reading at the corresponding axis point. -/
theorem density_axis {boundaries : Boundaries} {index : Quadrant}
    (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (scale time : Rational) :
    Stereographic.density.eval (Point.environment (parameterize prepared scale time)) =
      Stereographic.density.eval (Point.environment (⟨scale, 0⟩ : Point Rational)) := by
  rewrite [density_readback, Stereographic.density_eval]
  have same : 1 + scale * scale + (0 : Rational) * 0 = 1 + scale * scale := by ring1
  rewrite [same]
  rfl

/-- Two scalar factor errors pay their actual product error with a common nonnegative allowance. -/
private theorem product_error (actual model angular kernel allowance : Rational)
    (_allowanceNonnegative : 0 ≤ allowance) (actualSquare : actual ^ 2 ≤ 16)
    (angularSquare : angular ^ 2 ≤ 4) (radialError : (actual - model) ^ 2 ≤ 64 * allowance)
    (angularError : (kernel - angular) ^ 2 ≤ allowance) :
    (actual * kernel - model * angular) ^ 2 ≤ 544 * allowance := by
  have first := Arithmetic.mul_le_mul_direct actualSquare angularError
    (Arithmetic.sq_nonneg_direct _) (by decide : (0 : Rational) ≤ 16)
  have radialNonnegative : 0 ≤ 64 * allowance := (Arithmetic.sq_nonneg_direct _).trans radialError
  have second := Arithmetic.mul_le_mul_direct radialError angularSquare
    (Arithmetic.sq_nonneg_direct _) radialNonnegative
  have combined := Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct first second)
    (by decide : (0 : Rational) ≤ 2)
  have pair := Bounds.Square.add_sq_le_two (actual * (kernel - angular)) ((actual - model) * angular)
  have productSquare (first second : Rational) : (first * second) ^ 2 = first ^ 2 * second ^ 2 := by ring1
  rewrite [productSquare, productSquare] at pair
  calc
    _ = (actual * (kernel - angular) + (actual - model) * angular) ^ 2 := by ring1
    _ ≤ 2 * (actual ^ 2 * (kernel - angular) ^ 2 + (actual - model) ^ 2 * angular ^ 2) := pair
    _ ≤ 2 * (16 * allowance + (64 * allowance) * 4) := combined
    _ = 544 * allowance := by ring1

/-- The doubled radial rate is the same stage's scale-sixty-four quarter allowance. -/
private theorem radial_rate_eq (stage : Nat) :
    (8 * ((1 / 2 : Rational) ^ stage)) ^ 2 = 64 * quarterRadius 1 stage := by
  have power : ((1 / 2 : Rational) ^ stage) ^ 2 = (1 / 4 : Rational) ^ stage := by
    rewrite [← pow_mul, Nat.mul_comm stage 2, pow_mul]
    rfl
  rewrite [quarterRadius_eq_mul_pow, Fraction.Field.one_mul]
  calc
    _ = 64 * ((1 / 2 : Rational) ^ stage) ^ 2 := by ring1
    _ = _ := by rewrite [power]; rfl

/-- Every doubled-depth model controls the genuine radial density residual on the full unit square.

The original prepared arc supplies the actual density and ordered Jacobian.
The bound combines the existing primitive exterior error with the original
cap angular kernel error, including the collapsed radial center.
-/
theorem density_error {boundaries : Boundaries} {index : Quadrant}
    (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (stage : Nat) (scale time : Rational)
    (scaleLower : 0 ≤ scale) (scaleUpper : scale ≤ 1) (timeLower : 0 ≤ time) (timeUpper : time ≤ 1) :
    (Stereographic.density.eval (Point.environment (parameterize prepared scale time)) *
        (jacobian prepared scale time).determinant -
      (density (2 * stage)).eval (Point.environment (⟨scale, time⟩ : Point Rational))) ^ 2 ≤
      quarterRadius 544 stage := by
  let point : Point Rational := ⟨scale, time⟩
  let actual := scale * Stereographic.density.eval (Point.environment (⟨scale, 0⟩ : Point Rational))
  let model := (Sparse.derivative 0 (scalePrimitive (2 * stage))).eval (Point.environment point)
  let angular := (Sparse.Geometric.sum Cap.Polynomial.angularParameter (2 * stage)).eval (Point.environment point)
  let kernel := 2 / (1 + time ^ 2)
  have radial := scale_error stage point scaleLower scaleUpper
  change (actual - model) ^ 2 ≤ (8 * ((1 / 2 : Rational) ^ stage)) ^ 2 at radial
  have scaleSquare := scale_density_square scale scaleLower scaleUpper
  change actual ^ 2 ≤ 16 at scaleSquare
  have angularRange := angular_bounds (2 * stage) scale time timeLower timeUpper
  change 0 ≤ angular ∧ angular ≤ 2 at angularRange
  have angularSquare := Arithmetic.pow_le_pow_direct angularRange.1 angularRange.2 2
  have angularSquareBound : angular ^ 2 ≤ 4 := angularSquare.trans_eq (by decide : (2 : Rational) ^ 2 = 4)
  have angularPaid := Cap.Boundary.angular_error_le (2 * stage) time timeLower timeUpper
  rewrite [Circle.kernel_eval] at angularPaid
  change ((Sparse.Geometric.sum Cap.Polynomial.angularParameter (2 * stage)).eval
    (Point.environment (⟨1, time⟩ : Point Rational)) - kernel) ^ 2 ≤ _ at angularPaid
  have angularSame := angular_eval (2 * stage) scale time
  change angular = _ at angularSame
  rewrite [← angularSame] at angularPaid
  have order : stage ≤ 2 * stage := by omega0
  have angularWeak := angularPaid.trans
    (quarterRadius_antitone (by decide : (0 : Rational) ≤ 1) order)
  have angularError : (kernel - angular) ^ 2 ≤ quarterRadius 1 stage := by
    have symmetric (first second : Rational) : (first - second) ^ 2 = (second - first) ^ 2 := by ring1
    rewrite [symmetric]
    exact angularWeak
  have radialRate : (actual - model) ^ 2 ≤ 64 * quarterRadius 1 stage :=
    radial.trans_eq (radial_rate_eq stage)
  have residual := product_error actual model angular kernel (quarterRadius 1 stage)
    (quarterRadius_nonneg (by decide) stage) scaleSquare angularSquareBound radialRate angularError
  have rate : 544 * quarterRadius 1 stage = quarterRadius 544 stage := by
    rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow,
      Fraction.Field.one_mul]
    rfl
  have residual := residual.trans_eq rate
  rewrite [density_axis, jacobian_kernel]
  dsimp only [density]
  rewrite [Sparse.eval_mul]
  change (Stereographic.density.eval (Point.environment (⟨scale, 0⟩ : Point Rational)) *
    (scale * kernel) - model * angular) ^ 2 ≤ _
  have reassociate : Stereographic.density.eval (Point.environment (⟨scale, 0⟩ : Point Rational)) *
      (scale * kernel) = actual * kernel := by dsimp only [actual]; ring1
  rewrite [reassociate]
  exact residual

/-- A positive tolerance determines a finite stage for the actual radial residual allowance. -/
@[expose] def stageFor (tolerance : Rational) : Nat :=
  Geometric.Search.firstQuarterBelow 544 0 tolerance

/-- The computed radial stage pays every supplied positive squared-error tolerance. -/
theorem stageFor_accurate (tolerance : Rational) (positive : 0 < tolerance) :
    quarterRadius 544 (stageFor tolerance) < tolerance := by
  have nonnegative : (0 : Rational) ≤ 544 := by
    have positive : (0 : Rational) < (544 : Nat) := Fraction.Cast.Order.natCast_pos_direct (by decide)
    exact positive.le
  exact Geometric.Search.firstQuarterBelow_accurate 544 nonnegative 0 tolerance positive

/-- The actual full-square residual at the computed stage meets every positive tolerance. -/
theorem density_error_requested {boundaries : Boundaries} {index : Quadrant}
    (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (tolerance : Rational) (positive : 0 < tolerance)
    (scale time : Rational) (scaleLower : 0 ≤ scale) (scaleUpper : scale ≤ 1)
    (timeLower : 0 ≤ time) (timeUpper : time ≤ 1) :
    (Stereographic.density.eval (Point.environment (parameterize prepared scale time)) *
        (jacobian prepared scale time).determinant -
      (density (2 * stageFor tolerance)).eval (Point.environment (⟨scale, time⟩ : Point Rational))) ^ 2 < tolerance :=
  (density_error prepared (stageFor tolerance) scale time scaleLower scaleUpper timeLower timeUpper).trans_lt
    (stageFor_accurate tolerance positive)

/-- Compute the original candidate's quotient-bound tables on the actual unit scale interval.

The original prepared arc supplies the numerator and denominator tables;
their formal derivatives and the existing finite quotient factory supply
all retained Horner and Taylor caches for that same candidate.
-/
def quotientValues {boundaries : Boundaries} {index : Quadrant}
    (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (time : Rational) :
    Quotient.Values (Dense.toDense (candidate prepared time).numerator)
      (Dense.toDense (candidate prepared time).denominator)
      (Dense.Derivative.derivative (Dense.toDense (candidate prepared time).numerator))
      (Dense.Derivative.derivative (Dense.toDense (candidate prepared time).denominator))
      (⟨0, 1, by decide⟩ : Rat.Interval.Bounds) :=
  let numerator := Dense.toDense (candidate prepared time).numerator
  let denominator := Dense.toDense (candidate prepared time).denominator
  let numeratorDerivative := Dense.Derivative.derivative numerator
  let denominatorDerivative := Dense.Derivative.derivative denominator
  Quotient.Values.ofPolynomials numerator denominator numeratorDerivative denominatorDerivative ⟨0, 1, by decide⟩

/-- The actual finite radial moment compares to a supplied polynomial approximation of the original outer kernel.

The original prepared arc supplies the primitive derivative certificate and
its own numerator, denominator, derivative tables and finite quotient bounds.
The outer polynomial retains its independently supplied kernel error; no
period value or whole-region interpretation is assumed.
-/
theorem moment_compare {boundaries : Boundaries} {index : Quadrant}
    (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (stage : Nat)
    (outer : CoefficientPolynomial) (outerError : Rational)
    (outerResidual : ∀ time, 0 ≤ time → time ≤ 1 →
      ((Circle.kernel.eval (Cast.Path.ofCoordinate time)).re - Evaluation.scalarEval time outer) ^ 2 ≤ outerError) :
    (Sparse.rectangleIntegral Box.unit (density (2 * stage)) -
      (Integral.definiteIntegral outer (Cast.Path.ofCoordinate 0) (Cast.Path.ofCoordinate 1)).re) ^ 2 ≤
        8 * quarterRadius 544 stage + 4 * outerError := by
  let interval : Rat.Interval.Bounds := ⟨0, 1, by decide⟩
  let numerator := fun time => Dense.toDense (candidate prepared time).numerator
  let denominator := fun time => Dense.toDense (candidate prepared time).denominator
  let numeratorDerivative := fun time => Dense.Derivative.derivative (numerator time)
  let denominatorDerivative := fun time => Dense.Derivative.derivative (denominator time)
  have values := quotientValues prepared
  exact Reduction.compare_rectangle_integral prepared (Reduction.ofHomotopy prepared)
    numerator denominator numeratorDerivative denominatorDerivative
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) interval rfl rfl values
    (density (2 * stage)) outer (quarterRadius 544 stage) outerError
    (density_error prepared stage) outerResidual

/-- Restrict the same original finite angular factor to the original outer scale. -/
@[expose] def outer (depth : Nat) : CoefficientPolynomial :=
  Sparse.vertical 1 (Sparse.Geometric.sum Cap.Polynomial.angularParameter depth)

/-- The actual outer coefficient table reads the same retained angular factor. -/
theorem outer_eval (depth : Nat) (time : Rational) :
    Evaluation.scalarEval time (outer depth) =
      (Sparse.Geometric.sum Cap.Polynomial.angularParameter depth).eval
        (Point.environment (⟨1, time⟩ : Point Rational)) := by
  have reading := congrArg Basic.Canonical.re
    (Sparse.vertical_eval 1 time (Sparse.Geometric.sum Cap.Polynomial.angularParameter depth))
  change (GaussianEvaluation.eval (outer depth) (RationalEmbedding.ComplexLog.scalar time)).re = _ at reading
  rewrite [GaussianEvaluation.eval_scalar] at reading
  exact reading

/-- The original outer coefficient table pays its genuine canonical circle-kernel residual. -/
theorem outer_error (stage : Nat) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((Circle.kernel.eval (Cast.Path.ofCoordinate time)).re - Evaluation.scalarEval time (outer (2 * stage))) ^ 2 ≤
      quarterRadius 1 stage := by
  have paid := Cap.Boundary.angular_error_le (2 * stage) time lower upper
  rewrite [← outer_eval] at paid
  have order : stage ≤ 2 * stage := by omega0
  have weak := paid.trans (quarterRadius_antitone (by decide : (0 : Rational) ≤ 1) order)
  have symmetric (first second : Rational) : (first - second) ^ 2 = (second - first) ^ 2 := by ring1
  rewrite [symmetric]
  exact weak

/-- The genuine radial moment and the actual finite outer kernel polynomial have a decreasing error allowance.

Both sides are independently computed finite polynomial integrals. The
original arc supplies the rational primitive and quotient-bound tables;
the cap's original angular table supplies the outer coefficient residual.
-/
theorem moment_outer {boundaries : Boundaries} {index : Quadrant}
    (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (stage : Nat) :
    (Sparse.rectangleIntegral Box.unit (density (2 * stage)) -
      (Integral.definiteIntegral (outer (2 * stage)) (Cast.Path.ofCoordinate 0) (Cast.Path.ofCoordinate 1)).re) ^ 2 ≤
        quarterRadius 4356 stage := by
  have paid := moment_compare prepared stage (outer (2 * stage)) (quarterRadius 1 stage)
    (outer_error stage)
  apply paid.trans_eq
  rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow,
    quarterRadius_eq_mul_pow, Fraction.Field.one_mul]
  ring1

/-- A positive quarter allowance decreases strictly at each successive stage. -/
private theorem quarter_strict (scale : Rational) (positive : 0 < scale) (stage : Nat) :
    quarterRadius scale (stage + 1) < quarterRadius scale stage := by
  rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, pow_succ]
  have factorPositive : 0 < scale * (1 / 4 : Rational) ^ stage :=
    Arithmetic.mul_pos_direct positive (Arithmetic.pow_pos_direct (by decide) stage)
  have less := Arithmetic.mul_lt_mul_of_pos_left_direct factorPositive (by decide : (1 / 4 : Rational) < 1)
  calc
    _ = (scale * (1 / 4 : Rational) ^ stage) * (1 / 4) := by ring1
    _ < (scale * (1 / 4 : Rational) ^ stage) * 1 := less
    _ = _ := by ring1

/-- The displayed full-square residual allowance strictly decreases at every stage. -/
theorem density_error_strict (stage : Nat) :
    quarterRadius 544 (stage + 1) < quarterRadius 544 stage := by
  have positive : (0 : Rational) < (544 : Nat) := Fraction.Cast.Order.natCast_pos_direct (by decide)
  exact quarter_strict 544 positive stage

/-- A positive moment tolerance determines a finite stage for the actual moment comparison. -/
@[expose] def momentStageFor (tolerance : Rational) : Nat :=
  Geometric.Search.firstQuarterBelow 4356 0 tolerance

/-- The computed moment stage pays every supplied positive squared-error tolerance. -/
theorem momentStageFor_accurate (tolerance : Rational) (positive : 0 < tolerance) :
    quarterRadius 4356 (momentStageFor tolerance) < tolerance := by
  have scalePositive : (0 : Rational) < (4356 : Nat) := Fraction.Cast.Order.natCast_pos_direct (by decide)
  exact Geometric.Search.firstQuarterBelow_accurate 4356 scalePositive.le 0 tolerance positive

/-- The actual finite radial and outer moments meet every positive squared-error request at the computed stage. -/
theorem moment_outer_requested {boundaries : Boundaries} {index : Quadrant}
    (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (tolerance : Rational) (positive : 0 < tolerance) :
    (Sparse.rectangleIntegral Box.unit (density (2 * momentStageFor tolerance)) -
      (Integral.definiteIntegral (outer (2 * momentStageFor tolerance))
        (Cast.Path.ofCoordinate 0) (Cast.Path.ofCoordinate 1)).re) ^ 2 < tolerance :=
  (moment_outer prepared (momentStageFor tolerance)).trans_lt (momentStageFor_accurate tolerance positive)

/-- At the collapsed center the finite density model vanishes at every depth. -/
theorem density_center (depth : Nat) (time : Rational) :
    (density depth).eval (Point.environment (⟨0, time⟩ : Point Rational)) = 0 := by
  rewrite [density_eval]
  change (2 * 0 * _ + (0 : Rational) ^ 2 * _) * _ = 0
  ring1

/-- The model and actual radial density agree exactly at the collapsed center. -/
theorem center_residual {boundaries : Boundaries} {index : Quadrant}
    (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (depth : Nat) (time : Rational) :
    Stereographic.density.eval (Point.environment (parameterize prepared 0 time)) *
        (jacobian prepared 0 time).determinant -
      (density depth).eval (Point.environment (⟨0, time⟩ : Point Rational)) = 0 := by
  rewrite [jacobian_zero, density_center]
  ring1

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Radial.Polynomial
