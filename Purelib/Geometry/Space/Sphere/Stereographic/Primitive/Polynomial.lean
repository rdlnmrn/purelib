module

public import Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Homotopy
public import Purelib.Geometry.Plane.PolynomialForm
public import Purelib.Polynomial.Multivariate.Rational.Geometric
public import Purelib.Geometry.Rational.Box.Polynomial.Green
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Original finite polynomial models of the sphere primitive

The original squared-radius numerator supplies the polynomial parameter
q=(1-r²)/2. On the original disk it lies between zero and one half. The same
finite geometric factor is computed once outside the two coefficient entries.
The original sparse Green owner consumes that actual retained model bank.
Exact coefficient/value remainders remain separate from admitted source
integration and its derivative/refinement payment.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Polynomial

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The original retained squared-radius numerator has the actual original coordinate-square reading. -/
theorem radius_numerator (point : Point Rational) :
    radiusSquared.numerator.eval (Point.environment point) = point.x * point.x + point.y * point.y := by
  dsimp only [radiusSquared, RationalFunction.add, RationalFunction.mul, RationalFunction.coordinate,
    RationalFunction.ofPolynomial]
  simp only [-eq_self, -iff_self, Sparse.eval_add, Sparse.eval_mul, Sparse.eval_atom, Sparse.eval_constant]
  change (point.x * point.x) * (1 * 1) + (point.y * point.y) * (1 * 1) = _
  ring1

/-- Retain the original radius numerator in the actual polynomial half-complement parameter. -/
@[expose] def parameter : Sparse Rational 2 :=
  Sparse.mul (Sparse.constant (1 / 2)) (Sparse.sub (Sparse.constant 1) radiusSquared.numerator)

/-- The actual polynomial parameter reads the same original radius at the same original point. -/
theorem parameter_eval (point : Point Rational) :
    parameter.eval (Point.environment point) = (1 - radiusSquared.eval (Point.environment point)) / 2 := by
  dsimp only [parameter]
  rewrite [Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_sub, Sparse.eval_constant,
    radius_numerator, radiusSquared_eval]
  rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The actual model denominator is half the same original nonsingular stereographic denominator. -/
theorem complement (point : Point Rational) :
    1 - parameter.eval (Point.environment point) = denominator.eval (Point.environment point) / 2 := by
  rewrite [parameter_eval, radiusSquared_eval, denominator_eval]
  have two : (2 : Rational) ≠ 0 := by decide
  apply Fraction.Field.mul_right_cancel_of_ne two
  calc
    _ = 2 - ((1 - (point.x * point.x + point.y * point.y)) / 2) * 2 := by ring1
    _ = _ := by rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ two,
      Fraction.Field.div_mul_cancel_of_ne _ _ two]; ring1

/-- The original disk bounds the actual polynomial parameter between zero and one half. -/
theorem parameter_bounds (point : Point Rational) (disk : InDisk point) :
    0 ≤ parameter.eval (Point.environment point) ∧ parameter.eval (Point.environment point) ≤ 1 / 2 := by
  have radius : 0 ≤ radiusSquared.eval (Point.environment point) := by
    rewrite [radiusSquared_eval]
    have sum := Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct point.x)
      (Arithmetic.sq_nonneg_direct point.y)
    rewrite [pow_two, pow_two] at sum
    have zero : (0 : Rational) + 0 = 0 := by ring1
    rewrite [zero] at sum
    exact sum
  rewrite [parameter_eval]
  constructor
  · exact Fraction.Order.Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct disk) (by decide)
  · apply (Fraction.Order.Field.div_le_iff_pos (by decide : (0 : Rational) < 2)).mpr
    have translated := Arithmetic.add_le_add_right_direct (Arithmetic.neg_le_neg_direct radius) 1
    calc
      _ = -radiusSquared.eval (Point.environment point) + 1 := by ring1
      _ ≤ -(0 : Rational) + 1 := translated
      _ = (1 / 2 : Rational) * 2 := by decide

/-- Compute the finite geometric factor once and retain it in both actual original polynomial coefficient entries. -/
@[expose] def coefficients (depth : Nat) : VectorData (Sparse Rational 2) 2 :=
  let factor := Sparse.Geometric.sum parameter depth
  let first := (RationalFunction.coordinate (arity := 2) 0).numerator
  let second := (RationalFunction.coordinate (arity := 2) 1).numerator
  vectorOfFn (fun index => if index = 0 then Sparse.neg (Sparse.mul second factor) else Sparse.mul first factor)

/-- The first model coefficient uses its same original geometric factor and original second coordinate. -/
theorem coefficients_first (depth : Nat) : coefficients depth 0 =
    Sparse.neg (Sparse.mul (RationalFunction.coordinate (arity := 2) 1).numerator
      (Sparse.Geometric.sum parameter depth)) := by
  dsimp only [coefficients]
  rewrite [vectorOfFn_apply]
  rfl

/-- The second actual retained model coefficient uses that same geometric factor and original first coordinate. -/
theorem coefficients_second (depth : Nat) : coefficients depth 1 =
    Sparse.mul (RationalFunction.coordinate (arity := 2) 0).numerator (Sparse.Geometric.sum parameter depth) := by
  dsimp only [coefficients]
  rewrite [vectorOfFn_apply]
  rfl

/-- The actual geometric model contracts its same retained factor with the original directed tangent determinant. -/
theorem value_readback (depth : Nat) (point tangent : Point Rational) :
    PolynomialForm.value (coefficients depth) point tangent =
      (Sparse.Geometric.sum parameter depth).eval (Point.environment point) *
      (point.x * tangent.y - point.y * tangent.x) := by
  dsimp only [PolynomialForm.value]
  rewrite [coefficients_first, coefficients_second, Sparse.eval_neg, Sparse.eval_mul, Sparse.eval_mul]
  have first : (RationalFunction.coordinate (arity := 2) 0).numerator.eval (Point.environment point) = point.x :=
    Sparse.eval_atom (Point.environment point) 0
  have second : (RationalFunction.coordinate (arity := 2) 1).numerator.eval (Point.environment point) = point.y :=
    Sparse.eval_atom (Point.environment point) 1
  rewrite [first, second]
  ring1

/-- Multiplying the actual original primitive by the same positive complement gives its original tangent determinant. -/
theorem value_complement (point tangent : Point Rational) :
    (1 - parameter.eval (Point.environment point)) * Primitive.value point tangent =
      point.x * tangent.y - point.y * tangent.x := by
  rewrite [complement, Homotopy.value_transgression, Homotopy.increment]
  let original := denominator.eval (Point.environment point)
  have defined : original ≠ 0 := (denominator_positive point).ne'
  have two : (2 : Rational) ≠ 0 := by decide
  change (original / 2) * ((2 / original) * (point.x * tangent.y - point.y * tangent.x)) = _
  rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  calc
    _ = (original * original⁻¹) * (2 * (2 : Rational)⁻¹) *
        (point.x * tangent.y - point.y * tangent.x) := by ring1
    _ = _ := by rewrite [Fraction.Field.mul_inv_cancel original defined, Fraction.Field.mul_inv_cancel 2 two]; ring1

/-- The actual finite polynomial model's primitive error is its exact original geometric remainder. -/
theorem value_remainder (depth : Nat) (point tangent : Point Rational) :
    Primitive.value point tangent - PolynomialForm.value (coefficients depth) point tangent =
      (parameter.eval (Point.environment point)) ^ (depth + 1) * Primitive.value point tangent := by
  have actual := value_complement point tangent
  have remainder := Sparse.Geometric.remainder parameter (Point.environment point) depth
  rewrite [value_readback]
  calc
    _ = Primitive.value point tangent -
        ((1 - parameter.eval (Point.environment point)) *
          (Sparse.Geometric.sum parameter depth).eval (Point.environment point)) * Primitive.value point tangent := by
      rewrite [← actual]
      ring1
    _ = _ := by rewrite [remainder]; ring1

/-- The actual original disk gives a finite geometric squared-error payment for each original tangent observation. -/
theorem value_error_le (depth : Nat) (point tangent : Point Rational) (disk : InDisk point) :
    (Primitive.value point tangent - PolynomialForm.value (coefficients depth) point tangent) ^ 2 ≤
      ((1 / 2 : Rational) ^ (depth + 1)) ^ 2 * (Primitive.value point tangent) ^ 2 := by
  have bounds := parameter_bounds point disk
  have powers := Arithmetic.pow_le_pow_direct bounds.1 bounds.2 (depth + 1)
  have squares := Arithmetic.pow_le_pow_direct
    (Arithmetic.pow_nonneg_direct bounds.1 (depth + 1)) powers 2
  have paid := Arithmetic.mul_le_mul_of_nonneg_right_direct squares
    (Arithmetic.sq_nonneg_direct (Primitive.value point tangent))
  rewrite [value_remainder]
  calc
    _ = ((parameter.eval (Point.environment point)) ^ (depth + 1)) ^ 2 *
        (Primitive.value point tangent) ^ 2 := by ring1
    _ ≤ _ := paid

/-- The retained radius numerator has the same actual partial as its original polynomial quotient. -/
theorem radius_partial (point : Point Rational) (direction : Fin 2) :
    (Sparse.derivative direction radiusSquared.numerator).eval (Point.environment point) =
      2 * Point.environment point direction := by
  have original : RationalFunction.ofPolynomial radiusSquared.numerator = radiusSquared := by rfl
  have actual := RationalFunction.derivative_eval_ofPolynomial direction
    (Point.environment point) radiusSquared.numerator
  rewrite [original, radiusSquared_derivative] at actual
  exact actual.symm

/-- The actual polynomial half-complement has the negative original matching coordinate partial. -/
theorem parameter_partial (point : Point Rational) (direction : Fin 2) :
    (Sparse.derivative direction parameter).eval (Point.environment point) = -Point.environment point direction := by
  dsimp only [parameter]
  rewrite [Sparse.eval_partial_mul, Sparse.eval_partial_constant, Sparse.eval_constant,
    Sparse.eval_partial_sub, Sparse.eval_partial_constant, radius_partial]
  have half : (1 / 2 : Rational) * 2 = 1 := by decide
  calc
    _ = -((1 / 2 : Rational) * 2) * Point.environment point direction := by ring1
    _ = _ := by rewrite [half]; ring1

/-- The actual retained polynomial exterior reads its same geometric factor and original coordinate partial caches. -/
theorem exterior_readback (depth : Nat) (point : Point Rational) :
    (PolynomialForm.exterior (coefficients depth)).eval (Point.environment point) =
      2 * (Sparse.Geometric.sum parameter depth).eval (Point.environment point) +
        point.x * (Sparse.derivative 0 (Sparse.Geometric.sum parameter depth)).eval (Point.environment point) +
          point.y * (Sparse.derivative 1 (Sparse.Geometric.sum parameter depth)).eval (Point.environment point) := by
  have first := (RationalFunction.derivative_eval_ofPolynomial 0 (Point.environment point)
    (RationalFunction.coordinate (arity := 2) 0).numerator).symm.trans
      (RationalFunction.derivative_eval_coordinate (Point.environment point) 0 0)
  have second := (RationalFunction.derivative_eval_ofPolynomial 1 (Point.environment point)
    (RationalFunction.coordinate (arity := 2) 1).numerator).symm.trans
      (RationalFunction.derivative_eval_coordinate (Point.environment point) 1 1)
  have firstValue : (RationalFunction.coordinate (arity := 2) 0).numerator.eval (Point.environment point) = point.x :=
    Sparse.eval_atom (Point.environment point) 0
  have secondValue : (RationalFunction.coordinate (arity := 2) 1).numerator.eval (Point.environment point) = point.y :=
    Sparse.eval_atom (Point.environment point) 1
  dsimp only [PolynomialForm.exterior]
  rewrite [Sparse.eval_sub, coefficients_second, coefficients_first, Sparse.eval_partial_neg,
    Sparse.eval_partial_mul, Sparse.eval_partial_mul, first, second, firstValue, secondValue]
  change 1 * _ + point.x * _ - -(1 * _ + point.y * _) = _
  ring1

/-- The original complement and original squared radius retain their exact same affine scalar relation. -/
theorem complement_radius (point : Point Rational) :
    2 * (1 - parameter.eval (Point.environment point)) - radiusSquared.eval (Point.environment point) = 1 := by
  rewrite [complement]
  have two : (2 : Rational) ≠ 0 := by decide
  have actual := Fraction.Field.div_mul_cancel_of_ne (denominator.eval (Point.environment point)) 2 two
  calc
    _ = (denominator.eval (Point.environment point) / 2) * 2 - radiusSquared.eval (Point.environment point) := by ring1
    _ = _ := by rewrite [actual, denominator_eval, radiusSquared_eval]; ring1

/-- The genuine differentiated model has its exact finite density identity after clearing the same original complement.

The coordinate product rule and the actual differentiated geometric
recurrence supply every derivative in this identity. The original radius
cache and model coefficient bank remain the owners throughout.
-/
theorem exterior_product (depth : Nat) (point : Point Rational) :
    (1 - parameter.eval (Point.environment point)) ^ 2 *
        (PolynomialForm.exterior (coefficients depth)).eval (Point.environment point) =
      1 - (parameter.eval (Point.environment point)) ^ (depth + 1) +
        ((depth + 1 : Nat) : Rational) * (parameter.eval (Point.environment point)) ^ depth *
          radiusSquared.eval (Point.environment point) * (1 - parameter.eval (Point.environment point)) := by
  let environment := Point.environment point
  let actual := Sparse.Geometric.sum parameter depth
  let factor := parameter.eval environment
  let radius := radiusSquared.eval environment
  have first := Sparse.Geometric.partial_remainder parameter environment 0 depth
  have second := Sparse.Geometric.partial_remainder parameter environment 1 depth
  rewrite [parameter_partial] at first second
  change (1 - factor) * (Sparse.derivative 0 actual).eval environment -
    (-point.x) * actual.eval environment = -((depth + 1 : Nat) : Rational) * factor ^ depth * (-point.x) at first
  change (1 - factor) * (Sparse.derivative 1 actual).eval environment -
    (-point.y) * actual.eval environment = -((depth + 1 : Nat) : Rational) * factor ^ depth * (-point.y) at second
  have radial : (1 - factor) * (point.x * (Sparse.derivative 0 actual).eval environment +
      point.y * (Sparse.derivative 1 actual).eval environment) =
      ((depth + 1 : Nat) : Rational) * factor ^ depth * radius - radius * actual.eval environment := by
    calc
      _ = point.x * ((1 - factor) * (Sparse.derivative 0 actual).eval environment -
            (-point.x) * actual.eval environment) +
          point.y * ((1 - factor) * (Sparse.derivative 1 actual).eval environment -
            (-point.y) * actual.eval environment) -
          (point.x * point.x + point.y * point.y) * actual.eval environment := by ring1
      _ = _ := by
        rewrite [first, second]
        dsimp only [radius, environment]
        rewrite [radiusSquared_eval]
        ring1
  have sum := Sparse.Geometric.remainder parameter environment depth
  change (1 - factor) * actual.eval environment = 1 - factor ^ (depth + 1) at sum
  have complement := complement_radius point
  change 2 * (1 - factor) - radius = 1 at complement
  rewrite [exterior_readback]
  change (1 - factor) ^ 2 * (2 * actual.eval environment +
    point.x * (Sparse.derivative 0 actual).eval environment +
      point.y * (Sparse.derivative 1 actual).eval environment) = _
  calc
    _ = 2 * (1 - factor) * ((1 - factor) * actual.eval environment) +
        (1 - factor) * ((1 - factor) * (point.x * (Sparse.derivative 0 actual).eval environment +
          point.y * (Sparse.derivative 1 actual).eval environment)) := by ring1
    _ = (2 * (1 - factor) - radius) * ((1 - factor) * actual.eval environment) +
        ((depth + 1 : Nat) : Rational) * factor ^ depth * radius * (1 - factor) := by
      rewrite [radial]
      ring1
    _ = _ := by rewrite [complement, sum]; ring1

/-- Clearing the same original complement in the original sphere density gives exactly one. -/
theorem density_product (point : Point Rational) :
    (1 - parameter.eval (Point.environment point)) ^ 2 * density.eval (Point.environment point) = 1 := by
  rewrite [complement, density_eval, denominator_eval]
  let original := 1 + point.x * point.x + point.y * point.y
  have defined : original ≠ 0 := by
    have actual := (denominator_positive point).ne'
    rewrite [denominator_eval] at actual
    exact actual
  change (original / 2) ^ 2 * (4 / (original * original)) = 1
  rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
    Fraction.Field.inv_mul_direct]
  have half : (4 : Rational) * ((2 : Rational)⁻¹ * (2 : Rational)⁻¹) = 1 := by decide
  calc
    _ = (original * original⁻¹) * (original * original⁻¹) *
        (4 * ((2 : Rational)⁻¹ * (2 : Rational)⁻¹)) := by ring1
    _ = _ := by rewrite [Fraction.Field.mul_inv_cancel original defined, half]; ring1

/-- The original sphere density and actual differentiated model have their exact finite remainder. -/
theorem density_remainder (depth : Nat) (point : Point Rational) :
    (1 - parameter.eval (Point.environment point)) ^ 2 *
        (density.eval (Point.environment point) -
          (PolynomialForm.exterior (coefficients depth)).eval (Point.environment point)) =
      (parameter.eval (Point.environment point)) ^ (depth + 1) -
        ((depth + 1 : Nat) : Rational) * (parameter.eval (Point.environment point)) ^ depth *
          radiusSquared.eval (Point.environment point) * (1 - parameter.eval (Point.environment point)) := by
  calc
    _ = (1 - parameter.eval (Point.environment point)) ^ 2 * density.eval (Point.environment point) -
        (1 - parameter.eval (Point.environment point)) ^ 2 *
          (PolynomialForm.exterior (coefficients depth)).eval (Point.environment point) := by ring1
    _ = _ := by rewrite [density_product, exterior_product]; ring1

/-- Every actual original disk point pays the true differentiated-density error by an explicit finite geometric bound.

The bound uses the actual original sphere density and actual sparse curl
of the retained model. Both original domain conditions and the precise
depth factor remain visible; no source integration is assumed.
-/
theorem density_error_le (depth : Nat) (point : Point Rational) (disk : InDisk point) :
    (density.eval (Point.environment point) -
      (PolynomialForm.exterior (coefficients depth)).eval (Point.environment point)) ^ 2 ≤
      (4 * ((depth + 1 : Nat) : Rational) * ((1 / 2 : Rational) ^ depth)) ^ 2 := by
  let factor := parameter.eval (Point.environment point)
  let radius := radiusSquared.eval (Point.environment point)
  let complement := 1 - factor
  let count : Rational := ((depth + 1 : Nat) : Rational)
  let error := density.eval (Point.environment point) -
    (PolynomialForm.exterior (coefficients depth)).eval (Point.environment point)
  let remainder := factor - count * radius * complement
  have bounds := parameter_bounds point disk
  change 0 ≤ factor ∧ factor ≤ 1 / 2 at bounds
  have radiusLower : 0 ≤ radius := by
    dsimp only [radius]
    rewrite [radiusSquared_eval]
    have sum := Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct point.x)
      (Arithmetic.sq_nonneg_direct point.y)
    rewrite [pow_two, pow_two] at sum
    have zero : (0 : Rational) + 0 = 0 := by ring1
    rewrite [zero] at sum
    exact sum
  have radiusUpper : radius ≤ 1 := disk
  have countLower : 1 ≤ count := by
    have actual := Fraction.Cast.Order.natCast_le_direct (Nat.succ_le_succ (Nat.zero_le depth))
    rewrite [Nat.cast_one] at actual
    exact actual
  have countNonnegative : 0 ≤ count := (show (0 : Rational) ≤ 1 by decide).trans countLower
  have complementLower : (1 / 2 : Rational) ≤ complement := by
    have translated := Arithmetic.add_le_add_right_direct (Arithmetic.neg_le_neg_direct bounds.2) 1
    calc
      (1 / 2 : Rational) = -(1 / 2 : Rational) + 1 := by decide
      _ ≤ -factor + 1 := translated
      _ = complement := by dsimp only [complement]; ring1
  have complementUpper : complement ≤ 1 := by
    have translated := Arithmetic.add_le_add_right_direct (Arithmetic.neg_le_neg_direct bounds.1) 1
    calc
      complement = -factor + 1 := by dsimp only [complement]; ring1
      _ ≤ -(0 : Rational) + 1 := translated
      _ = 1 := by decide
  have complementNonnegative := (show (0 : Rational) ≤ 1 / 2 by decide).trans complementLower
  have productLower : 0 ≤ count * radius * complement :=
    Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct countNonnegative radiusLower) complementNonnegative
  have productUpper : count * radius * complement ≤ count := by
    have multiplied := Arithmetic.mul_le_mul_direct radiusUpper complementUpper complementNonnegative (by decide)
    have one : (1 : Rational) * 1 = 1 := by decide
    rewrite [one] at multiplied
    have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct multiplied countNonnegative
    calc
      _ = count * (radius * complement) := by ring1
      _ ≤ count * 1 := scaled
      _ = count := by ring1
  have remainderUpper : remainder ≤ count := by
    have translated := Arithmetic.add_le_add_right_direct (Arithmetic.neg_le_neg_direct productLower) factor
    calc
      remainder = -(count * radius * complement) + factor := by dsimp only [remainder]; ring1
      _ ≤ -(0 : Rational) + factor := translated
      _ = factor := by ring1
      _ ≤ 1 / 2 := bounds.2
      _ ≤ 1 := by decide
      _ ≤ count := countLower
  have remainderLower : -count ≤ remainder := by
    have translated := Arithmetic.add_le_add_right_direct bounds.1 (-(count * radius * complement))
    calc
      -count ≤ -(count * radius * complement) := Arithmetic.neg_le_neg_direct productUpper
      _ = 0 + -(count * radius * complement) := by ring1
      _ ≤ factor + -(count * radius * complement) := translated
      _ = remainder := by dsimp only [remainder]; ring1
  have remainderSquare : remainder ^ 2 ≤ count ^ 2 := by
    have first := Arithmetic.sub_nonneg_direct remainderUpper
    have second : 0 ≤ count + remainder := by
      have translated := Arithmetic.add_le_add_right_direct remainderLower count
      calc
        0 = -count + count := by ring1
        _ ≤ remainder + count := translated
        _ = count + remainder := by ring1
    apply Arithmetic.le_of_sub_nonneg_direct
    calc
      count ^ 2 - remainder ^ 2 = (count - remainder) * (count + remainder) := by ring1
      _ ≥ 0 := Arithmetic.mul_nonneg_direct first second
  have powers := Arithmetic.pow_le_pow_direct bounds.1 bounds.2 depth
  have squares := Arithmetic.pow_le_pow_direct (Arithmetic.pow_nonneg_direct bounds.1 depth) powers 2
  have paid := Arithmetic.mul_le_mul_direct squares remainderSquare (Arithmetic.sq_nonneg_direct remainder)
    (Arithmetic.sq_nonneg_direct ((1 / 2 : Rational) ^ depth))
  have original := density_remainder depth point
  change complement ^ 2 * error = factor ^ (depth + 1) - count * factor ^ depth * radius * complement at original
  have actual : complement ^ 2 * error = factor ^ depth * remainder := by
    rewrite [original, pow_succ]
    dsimp only [remainder]
    ring1
  have inverseBound := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1 / 2) complementLower 4
  have lowerPaid := Arithmetic.mul_le_mul_of_nonneg_right_direct inverseBound (Arithmetic.sq_nonneg_direct error)
  apply Arithmetic.le_of_mul_le_mul_right_direct (c := (1 / 2 : Rational) ^ 4) _ (by decide)
  calc
    _ = ((1 / 2 : Rational) ^ 4) * error ^ 2 := by ring1
    _ ≤ complement ^ 4 * error ^ 2 := lowerPaid
    _ = (complement ^ 2 * error) ^ 2 := by ring1
    _ = (factor ^ depth) ^ 2 * remainder ^ 2 := by rewrite [actual]; ring1
    _ ≤ ((1 / 2 : Rational) ^ depth) ^ 2 * count ^ 2 := paid
    _ = _ := by
      have payment : (4 : Rational) ^ 2 * ((1 / 2 : Rational) ^ 4) = 1 := by decide
      calc
        _ = 1 * (count * ((1 / 2 : Rational) ^ depth)) ^ 2 := by ring1
        _ = ((4 : Rational) ^ 2 * ((1 / 2 : Rational) ^ 4)) *
            (count * ((1 / 2 : Rational) ^ depth)) ^ 2 := congrArg (fun value =>
              value * (count * ((1 / 2 : Rational) ^ depth)) ^ 2) payment.symm
        _ = _ := by ring1

/-- Actual doubled-depth models pay the true original density error by a uniform geometric request scale.

The original depth is exactly twice the displayed stage. The bound holds
at every original disk point and retains the actual differentiated model;
finite dyadic algebra controls the visible linear depth coefficient.
-/
theorem density_error_rate (stage : Nat) (point : Point Rational) (disk : InDisk point) :
    (density.eval (Point.environment point) -
      (PolynomialForm.exterior (coefficients (2 * stage))).eval (Point.environment point)) ^ 2 ≤
      (8 * ((1 / 2 : Rational) ^ stage)) ^ 2 := by
  have original := density_error_le (2 * stage) point disk
  have weight := doubled_weight stage
  have power : (1 / 2 : Rational) ^ (2 * stage) = (1 / 2 : Rational) ^ stage * (1 / 2 : Rational) ^ stage := by
    rewrite [Nat.mul_comm 2 stage, pow_mul, pow_two]
    rfl
  have nonnegative := Arithmetic.pow_nonneg_direct (by decide : (0 : Rational) ≤ 1 / 2) stage
  have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct weight nonnegative
  have scaledFour := Arithmetic.mul_le_mul_of_nonneg_left_direct scaled (by decide : (0 : Rational) ≤ 4)
  have bound : 4 * ((2 * stage + 1 : Nat) : Rational) * (1 / 2 : Rational) ^ (2 * stage) ≤
      8 * (1 / 2 : Rational) ^ stage := by
    rewrite [power]
    calc
      _ = 4 * ((((2 * stage + 1 : Nat) : Rational) * (1 / 2 : Rational) ^ stage) *
          (1 / 2 : Rational) ^ stage) := by ring1
      _ ≤ 4 * (2 * (1 / 2 : Rational) ^ stage) := scaledFour
      _ = _ := by ring1
  have countNonnegative := (Fraction.Cast.Order.natCast_pos_direct (Nat.succ_pos (2 * stage))).le
  have lower : 0 ≤ 4 * ((2 * stage + 1 : Nat) : Rational) * (1 / 2 : Rational) ^ (2 * stage) :=
    Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide) countNonnegative)
      (Arithmetic.pow_nonneg_direct (by decide) (2 * stage))
  exact original.trans (Arithmetic.pow_le_pow_direct lower bound 2)

/-- The supplied Jacobian reading pays the density-model pullback error with its same squared coefficient. -/
theorem density_pullback_error_rate (stage : Nat) (point : Point Rational) (disk : InDisk point) (jacobian : Rational) :
    ((density.eval (Point.environment point) -
      (PolynomialForm.exterior (coefficients (2 * stage))).eval (Point.environment point)) * jacobian) ^ 2 ≤
      (8 * ((1 / 2 : Rational) ^ stage)) ^ 2 * jacobian ^ 2 := by
  have paid := Arithmetic.mul_le_mul_of_nonneg_right_direct (density_error_rate stage point disk)
    (Arithmetic.sq_nonneg_direct jacobian)
  calc
    _ = (density.eval (Point.environment point) -
        (PolynomialForm.exterior (coefficients (2 * stage))).eval
          (Point.environment point)) ^ 2 * jacobian ^ 2 := by ring1
    _ ≤ _ := paid

/-- Every actual differentiated model has its exact finite geometric reading at the original chart center. -/
theorem exterior_center (depth : Nat) :
    (PolynomialForm.exterior (coefficients depth)).eval (Point.environment (⟨0, 0⟩ : Point Rational)) =
      4 - 4 * (1 / 2 : Rational) ^ (depth + 1) := by
  let center : Point Rational := ⟨0, 0⟩
  have parameterValue : parameter.eval (Point.environment center) = 1 / 2 := by
    rewrite [parameter_eval, radiusSquared_eval]
    decide
  have radiusValue : radiusSquared.eval (Point.environment center) = 0 := by
    rewrite [radiusSquared_eval]
    decide
  have actual := exterior_product depth center
  rewrite [parameterValue, radiusValue] at actual
  change (1 / 2 : Rational) ^ 2 * (PolynomialForm.exterior (coefficients depth)).eval
    (Point.environment center) = _ at actual
  apply Fraction.Field.mul_right_cancel_of_ne (show (1 / 2 : Rational) ^ 2 ≠ 0 by decide)
  calc
    _ = (1 / 2 : Rational) ^ 2 * (PolynomialForm.exterior (coefficients depth)).eval
      (Point.environment center) := by ring1
    _ = 1 - (1 / 2 : Rational) ^ (depth + 1) := by rewrite [actual]; ring1
    _ = _ := by
      have identity : (4 : Rational) * ((1 / 2 : Rational) ^ 2) = 1 := by decide
      calc
        _ = 1 * (1 - (1 / 2 : Rational) ^ (depth + 1)) := by ring1
        _ = (4 * ((1 / 2 : Rational) ^ 2)) * (1 - (1 / 2 : Rational) ^ (depth + 1)) :=
          congrArg (fun value => value * (1 - (1 / 2 : Rational) ^ (depth + 1))) identity.symm
        _ = _ := by ring1

/-- Adopt a supplied original model coefficient bank in the existing original four-side polynomial boundary owner. -/
@[expose] def boundary (box : Box) (original : VectorData (Sparse Rational 2) 2) :
    PolynomialBoundary box (original 0) (original 1) := PolynomialBoundary.ofPolynomials box (original 0) (original 1)

end Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Polynomial
