module

public import Purelib.Geometry.Plane.Metric.Connection
public import Purelib.Geometry.Space.Sphere.Stereographic
import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
public import Purelib.RationalFunctions.Curve.Differential
public import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
public import Purelib.Data.Gaussian.Scale
import Purelib.Polynomial.Dense.Gaussian.Derivative
import Purelib.Tactic.Ring

/-!
# Exact parallel fields along original stereographic rays

The inverse conformal length factor transports an arbitrary starting vector
along an affine ray segment. The quadratic field curve retains its actual
starting vector, and uses the original connection of the round sphere.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.RadialTransport

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Gaussian.Scale (scale scale_re scale_im)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Connection Field Gram)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve (Differential)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The original conformal connection slope before specializing to the unit circle. -/
private theorem connection_slope (point : Point Rational) (direction : Fin 2) :
    Connection.Conformal.slope density point direction =
      (-2 * Point.environment point direction) * (denominator.eval (Point.environment point))⁻¹ := by
  let d := denominator.eval (Point.environment point)
  let weight := density.eval (Point.environment point)
  have weightNonzero : weight ≠ 0 := (density_positive point).ne'
  have twoNonzero : (2 : Rational) ≠ 0 := by decide
  have weightValue : weight = 4 / (d * d) := by
    unfold weight d
    rewrite [density_eval, denominator_eval]
    rfl
  apply Rat.Fraction.Field.mul_right_cancel_of_ne (c := weight * 2)
    (Rat.Fraction.Field.mul_ne_zero_direct weightNonzero twoNonzero)
  calc
    _ = (density.derivative direction).eval (Point.environment point) *
        (weight⁻¹ * weight) * ((2 : Rational)⁻¹ * 2) := by
      change (density.derivative direction).eval (Point.environment point) * weight⁻¹ / 2 * (weight * 2) = _
      rewrite [Rat.Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = (density.derivative direction).eval (Point.environment point) := by
      rewrite [Rat.Fraction.Field.inv_mul_cancel weight weightNonzero,
        Rat.Fraction.Field.inv_mul_cancel _ twoNonzero]
      ring1
    _ = _ := by
      rewrite [density_derivative]
      change _ = ((-2 * Point.environment point direction) * d⁻¹) * (weight * 2)
      rewrite [weightValue, Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.inv_mul_direct]
      ring1

/-- Expand the actual conformal covariant derivative at any admitted original point. -/
private theorem covariantDerivative_eq (point velocity value derivative : Point Rational)
    {admitted : metric.Admitted point} {data : Field.Differential metric point admitted}
    (connection : Connection data) :
    let rate := 2 * (denominator.eval (Point.environment point))⁻¹
    connection.covariantDerivative velocity value derivative =
      ⟨derivative.x - rate * ((point.x * velocity.x + point.y * velocity.y) * value.x +
        (point.x * value.x + point.y * value.y) * velocity.x -
        (velocity.x * value.x + velocity.y * value.y) * point.x),
       derivative.y - rate * ((point.x * velocity.x + point.y * velocity.y) * value.y +
        (point.x * value.x + point.y * value.y) * velocity.y -
        (velocity.x * value.x + velocity.y * value.y) * point.y)⟩ := by
  dsimp only [Connection.covariantDerivative, Connection.along]
  rewrite [Connection.Conformal.coefficients (coefficient := density) connection 0,
    Connection.Conformal.coefficients (coefficient := density) connection 1,
    connection_slope point 0, connection_slope point 1]
  simp only [-eq_self, -iff_self, Point.environment_zero, Point.environment_one,
    ite_eq_left (show (0 : Fin 2).val = 0 from rfl), ite_eq_right (by decide : (1 : Fin 2).val ≠ 0)]
  apply Point.ext <;>
    dsimp only [Connection.formMatrix, Matrix.add, Matrix.scalarScale] <;>
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2).val = 0 from rfl),
      ite_eq_right (by decide : (1 : Fin 2).val ≠ 0)] <;> ring1

/-- Read a Gaussian field value as the original chart vector. -/
private def coordinates (vector : Canonical) : Point Rational := ⟨vector.re, vector.im⟩

/-- The affine radius on the supplied original ray segment. -/
def radius (start finish time : Rational) : Rational := start + (finish - start) * time

/-- The inverse conformal length factor at the supplied ray point, up to the constant factor two. -/
def lengthFactor (ray : Canonical) (value : Rational) : Rational := 1 + normSq ray * value ^ 2

/-- Read the inverse length factor from the original ray quadrance. -/
theorem lengthFactor_eq (ray : Canonical) (value : Rational) :
    lengthFactor ray value = 1 + normSq ray * value ^ 2 := (rfl)

/-- The original chart denominator reads its inverse length factor at every point of the ray. -/
private theorem rayDenominator (ray : Canonical) (value : Rational) :
    denominator.eval (Point.environment ⟨(scale value ray).re, (scale value ray).im⟩) =
      lengthFactor ray value := by
  rewrite [denominator_eval]
  dsimp only [lengthFactor, normSq]
  rewrite [scale_re, scale_im]
  ring1

/-- The original inverse length factor at every point of the ray is strictly positive. -/
theorem lengthFactor_pos (ray : Canonical) (value : Rational) : 0 < lengthFactor ray value :=
  rayDenominator ray value ▸ denominator_positive (coordinates (scale value ray))

/-- Build the exact quadratic coordinate field retaining the supplied initial vector.

The original affine radius goes from `start` to `finish`. Dividing the
inverse length factor by its value at the start keeps the initial vector
rather than reanchoring it at the conformal chart origin.
-/
def fieldCurve (ray : Canonical) (start finish : Rational) (initial : Canonical) : RationalCurve :=
  let step := finish - start
  let startFactor := lengthFactor ray start
  ⟨⟨[scale (normSq ray * step ^ 2 / startFactor) initial,
      scale (2 * normSq ray * start * step / startFactor) initial, initial]⟩, DensePolynomial.constant 1⟩

/-- The actual retained quadratic coordinate field has unit denominator. -/
theorem fieldCurve_denominator (ray : Canonical) (start finish time : Rational) (initial : Canonical) :
    (fieldCurve ray start finish initial).denominatorAt time = 1 := by
  dsimp only [fieldCurve, RationalCurve.denominatorAt]
  rewrite [DensePolynomial.eval_constant]
  rfl

/-- The actual quadratic field is defined at every rational parameter. -/
theorem fieldCurve_defined (ray : Canonical) (start finish time : Rational) (initial : Canonical) :
    (fieldCurve ray start finish initial).denominatorAt time ≠ 0 := by
  rewrite [fieldCurve_denominator]
  exact Gaussian.BoundaryCanonical.one_ne_zero

/-- At every original time the quadratic field reads the correct inverse conformal length factor. -/
theorem fieldCurve_point (ray : Canonical) (start finish time : Rational) (initial : Canonical) :
    (fieldCurve ray start finish initial).point time =
      scale (lengthFactor ray (radius start finish time) / lengthFactor ray start) initial := by
  let invStart := (lengthFactor ray start)⁻¹
  have unit := Rat.Fraction.Field.mul_inv_cancel (lengthFactor ray start) (lengthFactor_pos ray start).ne'
  have inverseOne : (1 : Canonical)⁻¹ = 1 := Gaussian.Field.inv_one_direct
  rewrite [RationalCurve.point, fieldCurve_denominator, inverseOne, Gaussian.Basic.mul_one]
  apply Gaussian.Basic.ext <;>
    simp only [-eq_self, -iff_self, fieldCurve, RationalCurve.numeratorAt, DensePolynomial.eval,
      DensePolynomial.evalCoeffs, List.foldl_cons, List.foldl_nil, Gaussian.Cast.Path.ofCoordinate,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.zero_re, Gaussian.Basic.zero_im, scale_re, scale_im,
      Rat.Fraction.Field.div_eq_mul_inv_direct]
  · calc
      _ = lengthFactor ray (radius start finish time) * invStart * initial.re -
          initial.re * (lengthFactor ray start * invStart) + initial.re := by
        dsimp only [lengthFactor, radius, invStart]
        ring1
      _ = _ := by unfold invStart; rewrite [unit]; ring1
  · calc
      _ = lengthFactor ray (radius start finish time) * invStart * initial.im -
          initial.im * (lengthFactor ray start * invStart) + initial.im := by
        dsimp only [lengthFactor, radius, invStart]
        ring1
      _ = _ := by unfold invStart; rewrite [unit]; ring1

/-- The first and last retained field values use the original affine ray endpoints. -/
theorem fieldCurve_endpoints (ray : Canonical) (start finish : Rational) (initial : Canonical) :
    (fieldCurve ray start finish initial).point 0 = initial ∧
    (fieldCurve ray start finish initial).point 1 =
      scale (lengthFactor ray finish / lengthFactor ray start) initial := by
  have left : radius start finish 0 = start := by unfold radius; ring1
  have right : radius start finish 1 = finish := by unfold radius; ring1
  constructor
  · rewrite [fieldCurve_point, left, Rat.Fraction.Field.div_eq_mul_inv_direct,
      Rat.Fraction.Field.mul_inv_cancel _ (lengthFactor_pos ray start).ne']
    apply Gaussian.Basic.ext
    · rewrite [scale_re]; ring1
    · rewrite [scale_im]; ring1
  · rw [fieldCurve_point, right]

/-- The supplied formal field derivative reads the actual derivative of the affine-radius field.

The quadratic numerator has the original two nonconstant coefficients, and
its constant denominator contributes no derivative term.
-/
theorem fieldCurve_tangent (ray : Canonical) (start finish time : Rational) (initial : Canonical)
    (field : Differential (fieldCurve ray start finish initial)) :
    field.tangent time =
      scale (2 * normSq ray * radius start finish time * (finish - start) /
        lengthFactor ray start) initial := by
  have denominatorJet : (Gaussian.Derivative.derivative (fieldCurve ray start finish initial).denominator).eval
      (Gaussian.Cast.Path.ofCoordinate time) = 0 := by
    change (Derivative.derivative (DensePolynomial.constant (1 : Canonical))).eval _ = 0
    rewrite [Derivative.eval_derivative]
    simp only [-eq_self, -iff_self, DensePolynomial.constant, Derivative.evalDerivativeCoeffs,
      List.foldl_cons, List.foldl_nil, Derivative.evalDerivativeStep, Gaussian.Basic.zero_mul, Gaussian.Basic.zero_add]
    rfl
  rewrite [field.tangent_readback, fieldCurve_denominator, denominatorJet]
  have inverseOne : (1 : Canonical)⁻¹ = 1 := Gaussian.Field.inv_one_direct
  change ((Gaussian.Derivative.derivative (fieldCurve ray start finish initial).numerator).eval _ * 1 -
    (fieldCurve ray start finish initial).numeratorAt time * 0) * (1 * 1)⁻¹ = _
  rewrite [Gaussian.Basic.mul_one, Gaussian.Basic.mul_zero, Gaussian.Basic.sub_zero,
    Gaussian.Basic.one_mul, inverseOne, Gaussian.Basic.mul_one]
  change (Derivative.derivative (fieldCurve ray start finish initial).numerator).eval _ = _
  rewrite [Derivative.eval_derivative]
  apply Gaussian.Basic.ext <;>
    simp only [-eq_self, -iff_self, fieldCurve, Derivative.evalDerivativeCoeffs, Derivative.evalDerivativeStep,
      List.foldl_cons, List.foldl_nil, Gaussian.Cast.Path.ofCoordinate,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.zero_re, Gaussian.Basic.zero_im, scale_re, scale_im,
      Rat.Fraction.Field.div_eq_mul_inv_direct, radius] <;> ring1

/-- Read the actual original ray segment at its affine radius. -/
theorem source_point (ray : Canonical) (start finish time : Rational) {source : RationalCurve}
    (original : source = Line.segment (scale start ray) (scale finish ray)) :
    source.point time = scale (radius start finish time) ray := by
  rewrite [original, Line.segment_point]
  apply Gaussian.Basic.ext <;> simp only [scale_re, scale_im, radius] <;> ring1

/-- Read the supplied original ray segment derivative at its affine velocity. -/
theorem source_tangent (ray : Canonical) (start finish time : Rational) {source : RationalCurve}
    (original : source = Line.segment (scale start ray) (scale finish ray)) (differential : Differential source) :
    differential.tangent time = scale (finish - start) ray := by
  calc
    _ = (differential.cast original).tangent time := (differential.cast_tangent original time).symm
    _ = scale finish ray - scale start ray := Line.segment_tangent _ _ _ _
    _ = _ := by apply Gaussian.Basic.ext <;> simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
      scale_re, scale_im] <;> ring1

/-- The actual quadratic field is parallel along the supplied original affine ray segment.

The caller's original curve and field differential, and its actual sphere
connection at the source point, are used in the covariant derivative.
-/
theorem fieldCurve_parallel (ray : Canonical) (start finish time : Rational) (initial : Canonical)
    {source : RationalCurve} (original : source = Line.segment (scale start ray) (scale finish ray))
    (differential : Differential source) (field : Differential (fieldCurve ray start finish initial))
    {admitted : metric.Admitted ⟨(source.point time).re, (source.point time).im⟩}
    {data : Field.Differential metric ⟨(source.point time).re, (source.point time).im⟩ admitted}
    (connection : Connection data) :
    let velocity := differential.tangent time
    let value := (fieldCurve ray start finish initial).point time
    let tangent := field.tangent time
    connection.covariantDerivative ⟨velocity.re, velocity.im⟩ ⟨value.re, value.im⟩ ⟨tangent.re, tangent.im⟩ =
      ⟨0, 0⟩ := by
  dsimp only
  change connection.covariantDerivative (coordinates (differential.tangent time))
    (coordinates ((fieldCurve ray start finish initial).point time)) (coordinates (field.tangent time)) = _
  rewrite [covariantDerivative_eq, source_point ray start finish time original, rayDenominator,
    source_tangent ray start finish time original differential, fieldCurve_point, fieldCurve_tangent]
  let r := radius start finish time
  let step := finish - start
  let d := lengthFactor ray r
  let first := lengthFactor ray start
  have unit : d⁻¹ * d = 1 := Rat.Fraction.Field.inv_mul_cancel _ (lengthFactor_pos ray r).ne'
  apply Point.ext <;>
    simp only [coordinates, scale_re, scale_im, Rat.Fraction.Field.div_eq_mul_inv_direct]
  · calc
      _ = (2 * normSq ray * r * step * first⁻¹ * initial.re) * (1 - d⁻¹ * d) := by
        unfold r step d first normSq
        ring1
      _ = _ := by rewrite [unit]; ring1
  · calc
      _ = (2 * normSq ray * r * step * first⁻¹ * initial.im) * (1 - d⁻¹ * d) := by
        unfold r step d first normSq
        ring1
      _ = _ := by rewrite [unit]; ring1

/-- The metric quadrance of the actual parallel field equals that of its original initial vector. -/
theorem fieldCurve_quadrance (ray : Canonical) (start finish time : Rational) (initial : Canonical)
    {source : RationalCurve} (original : source = Line.segment (scale start ray) (scale finish ray)) :
    let current := source.point time
    let startPoint := source.point 0
    let value := (fieldCurve ray start finish initial).point time
    (metric.formAt ⟨current.re, current.im⟩).quadrance ⟨value.re, value.im⟩ =
      (metric.formAt ⟨startPoint.re, startPoint.im⟩).quadrance ⟨initial.re, initial.im⟩ := by
  change (metric.formAt (coordinates (source.point time))).quadrance
      (coordinates ((fieldCurve ray start finish initial).point time)) =
    (metric.formAt (coordinates (source.point 0))).quadrance (coordinates initial)
  have initialRadius : radius start finish 0 = start := by unfold radius; ring1
  rewrite [fieldCurve_point, source_point ray start finish time original, source_point ray start finish 0 original,
    initialRadius]
  dsimp only [Field.formAt, metric, Gram.quadrance, Gram.pairing]
  rewrite [Gram.ofCoefficients_matrix, Gram.ofCoefficients_matrix]
  simp only [RationalFunction.eval_constant]
  rewrite [density_eval, ← denominator_eval, density_eval, ← denominator_eval]
  dsimp only [coordinates]
  rewrite [rayDenominator, rayDenominator]
  let r := radius start finish time
  let d := lengthFactor ray r
  let first := lengthFactor ray start
  have unit : d⁻¹ * d = 1 := Rat.Fraction.Field.inv_mul_cancel _ (lengthFactor_pos ray r).ne'
  simp only [scale_re, scale_im, Rat.Fraction.Field.div_eq_mul_inv_direct,
    Rat.Fraction.Field.inv_mul_direct]
  calc
    _ = 4 * first⁻¹ * first⁻¹ * (initial.re * initial.re + initial.im * initial.im) * (d⁻¹ * d) ^ 2 := by
      dsimp only [d, r, first]
      ring1
    _ = _ := by rewrite [unit]; unfold first; ring1

end Purelib.Geometry.Space.Sphere.Stereographic.RadialTransport
