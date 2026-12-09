module
public import Purelib.Geometry.Plane.Point.RationalMap.InverseDerivatives
public import Purelib.Geometry.Surfaces.Atlas
public import Purelib.Geometry.Triangles.Metric.Sector
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap.Composition
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.RationalFunctions.Curve.Differential

public import Purelib.RationalFunctions.Curve.Turning.Map
public import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
public import Purelib.RationalFunctions.Multivariate.Composition.Realization
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.RationalFunctions.Multivariate.Identity
import Purelib.Polynomial.Dense.Gaussian.Components.Differential
import Purelib.Polynomial.Dense.Gaussian.Path.Components
import Purelib.Polynomial.Dense.Rational.Pair.Product
import Purelib.Polynomial.Dense.Rational.Extensionality
import Purelib.Polynomial.Dense.Derivative
import Purelib.RationalFunctions.Path.Polynomial
import Purelib.RationalFunctions.Curve.Basic
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Actual derivatives of the original prepared map conversion

The original cleared-edge and denominator-quadrance coefficient tables are
differentiated by the genuine finite dense calculus. The original supplied
numerator/denominator derivative caches identify the actual quotient tangent.
No differentiation of a pointwise equality is assumed.

For a word-path rotation, each `Preparations.Original` row retains its
occurrence's `rotationDifferential`. The row's derivative bank below may be
formed from that preparation before `Rotations.prepare` consumes its retained
rotation map; the bank uses the same original curve and differential owners.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Components
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Path
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational.Plane
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {curve : RationalCurve} {start stop : Rational}

/-- The original zero-origin unit affine parameter is the same embedded original rational time. -/
private theorem coordinate_time (time : Rational) :
    Geometry.Rational.Affine.line 0 1 time = Gaussian.Cast.Path.ofCoordinate time := by
  dsimp only [Geometry.Rational.Affine.line]
  rewrite [Gaussian.Basic.mul_one, Gaussian.Basic.zero_add]
  rfl

/-- Differentiating the original denominator-quadrance table reads its supplied derivative cache. -/
private theorem denominator_derivative (prepared : Prepared curve start stop) (time : Rational) :
    (Dense.Derivative.derivative (Coordinates.denominatorNormSq curve)).eval time =
      2 * ((curve.denominatorAt time).re *
        (prepared.differential.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time)).re +
          (curve.denominatorAt time).im *
            (prepared.differential.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time)).im) := by
  rewrite [prepared.differential.denominatorDerivative_eq]
  dsimp only [Coordinates.denominatorNormSq, Coordinates.denominatorReal, Coordinates.denominatorImaginary]
  rewrite [Dense.Derivative.eval_derivative_add, Dense.Derivative.eval_derivative_mul,
    Dense.Derivative.eval_derivative_mul, realPart_derivative_eval,
    imagPart_derivative_eval, eval_realPart,
    eval_imagPart]
  dsimp only [RationalCurve.denominatorAt, Dense.Gaussian.Derivative.derivative,
    Dense.Gaussian.Evaluation.eval, Gaussian.Cast.Path.ofCoordinate]
  ring1

/-- The actual original cleared real-coordinate derivative consumes both supplied original curve derivative caches. -/
private theorem edge_real_derivative (prepared : Prepared curve start stop) (time : Rational) :
    (Dense.Derivative.derivative prepared.edge.realPart).eval time =
      (prepared.differential.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time)).re *
          (curve.denominatorAt time).re +
        (prepared.differential.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time)).im *
          (curve.denominatorAt time).im +
        (curve.numeratorAt time).re *
          (prepared.differential.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time)).re +
        (curve.numeratorAt time).im *
          (prepared.differential.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time)).im := by
  rewrite [prepared.edge_eq, prepared.differential.numeratorDerivative_eq,
    prepared.differential.denominatorDerivative_eq]
  change (Dense.Derivative.derivative (Path.Polynomial.quotientPathReal
    curve.numerator curve.denominator 0 1)).eval time = _
  dsimp only [Path.Polynomial.quotientPathReal, Dense.Rational.Pair.Product.productReal]
  simp only [Dense.Derivative.eval_derivative_sub, Dense.Derivative.eval_derivative_mul,
    Dense.Derivative.eval_derivative_neg, DensePolynomial.eval_neg,
    Components.pathReal_derivative_eval, Components.pathImag_derivative_eval,
    Components.eval_pathReal, Components.eval_pathImag, coordinate_time, Gaussian.Basic.mul_one]
  dsimp only [RationalCurve.numeratorAt, RationalCurve.denominatorAt,
    Dense.Gaussian.Derivative.derivative, Dense.Gaussian.Evaluation.eval]
  ring1

/-- The actual original cleared imaginary derivative consumes both supplied original curve derivative caches. -/
private theorem edge_imaginary_derivative (prepared : Prepared curve start stop) (time : Rational) :
    (Dense.Derivative.derivative prepared.edge.imagPart).eval time =
      (prepared.differential.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time)).im *
          (curve.denominatorAt time).re -
        (prepared.differential.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time)).re *
          (curve.denominatorAt time).im +
        (curve.numeratorAt time).im *
          (prepared.differential.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time)).re -
        (curve.numeratorAt time).re *
          (prepared.differential.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time)).im := by
  rewrite [prepared.edge_eq, prepared.differential.numeratorDerivative_eq,
    prepared.differential.denominatorDerivative_eq]
  change (Dense.Derivative.derivative (Path.Polynomial.quotientPathImag
    curve.numerator curve.denominator 0 1)).eval time = _
  dsimp only [Path.Polynomial.quotientPathImag, Dense.Rational.Pair.Product.productImag]
  simp only [Dense.Derivative.eval_derivative_add, Dense.Derivative.eval_derivative_mul,
    Dense.Derivative.eval_derivative_neg, DensePolynomial.eval_neg,
    Components.pathReal_derivative_eval, Components.pathImag_derivative_eval,
    Components.eval_pathReal, Components.eval_pathImag, coordinate_time, Gaussian.Basic.mul_one]
  dsimp only [RationalCurve.numeratorAt, RationalCurve.denominatorAt,
    Dense.Gaussian.Derivative.derivative, Dense.Gaussian.Evaluation.eval]
  ring1

/-- Every finite derivative-state step leaves the derivative component normalized. -/
private theorem derivative_fold_normalized (coefficients : List Rational)
    (state : DensePolynomial Rational × DensePolynomial Rational) (normalized : state.2.normalize = state.2) :
    ((coefficients.foldl Dense.Derivative.derivativeStep state).2).normalize =
      (coefficients.foldl Dense.Derivative.derivativeStep state).2 := by
  induction coefficients generalizing state with
  | nil => exact normalized
  | cons coefficient rest inductionHypothesis =>
      change ((rest.foldl Dense.Derivative.derivativeStep
        (Dense.Derivative.derivativeStep state coefficient)).2).normalize = _
      apply inductionHypothesis
      exact DensePolynomial.normalize_add _ _

/-- The actual finite dense derivative is already a normalized coefficient table. -/
private theorem derivative_normalized (polynomial : DensePolynomial Rational) :
    (Dense.Derivative.derivative polynomial).normalize = Dense.Derivative.derivative polynomial := by
  exact derivative_fold_normalized polynomial.coeffs (0, 0) (DensePolynomial.normalize_zero)

/-- Compute the cleared real-coordinate derivative from the original derivative caches.

The four finite products use the original curve components and the retained
numerator and denominator derivative tables. No assembled edge is differentiated.
-/
@[expose] def realDerivativeTable (prepared : Prepared curve start stop) : DensePolynomial Rational :=
  let nr := realPart curve.numerator
  let ni := imagPart curve.numerator
  let dr := realPart curve.denominator
  let di := imagPart curve.denominator
  let nr' := realPart prepared.differential.numeratorDerivative
  let ni' := imagPart prepared.differential.numeratorDerivative
  let dr' := realPart prepared.differential.denominatorDerivative
  let di' := imagPart prepared.differential.denominatorDerivative
  nr' * dr + ni' * di + nr * dr' + ni * di'

/-- Compute the cleared imaginary-coordinate derivative from the original derivative caches.

The signed products retain the original numerator, denominator and both
supplied formal derivatives, without differentiating the assembled edge.
-/
@[expose] def imaginaryDerivativeTable (prepared : Prepared curve start stop) : DensePolynomial Rational :=
  let nr := realPart curve.numerator
  let ni := imagPart curve.numerator
  let dr := realPart curve.denominator
  let di := imagPart curve.denominator
  let nr' := realPart prepared.differential.numeratorDerivative
  let ni' := imagPart prepared.differential.numeratorDerivative
  let dr' := realPart prepared.differential.denominatorDerivative
  let di' := imagPart prepared.differential.denominatorDerivative
  ni' * dr - nr' * di + ni * dr' - nr * di'

/-- Compute the original denominator-quadrance derivative from its supplied derivative cache.

Both coordinate products use the original denominator and the same retained
denominator derivative table, in their original order.
-/
@[expose] def denominatorDerivativeTable (prepared : Prepared curve start stop) : DensePolynomial Rational :=
  let dr := realPart curve.denominator
  let di := imagPart curve.denominator
  let dr' := realPart prepared.differential.denominatorDerivative
  let di' := imagPart prepared.differential.denominatorDerivative
  dr' * dr + dr * dr' + di' * di + di * di'

/-- The cached real-coordinate product table is the actual derivative after coefficient normalization. -/
theorem realDerivativeTable_normalized (prepared : Prepared curve start stop) :
    prepared.realDerivativeTable.normalize = (Dense.Derivative.derivative prepared.edge.realPart).normalize := by
  apply Dense.Rational.Extensionality.rational_normalized_eq_of_eval_eq
    (DensePolynomial.normalize_normalize _) (DensePolynomial.normalize_normalize _)
  intro time
  rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, edge_real_derivative]
  simp only [-eq_self, -iff_self, realDerivativeTable, DensePolynomial.eval_add, DensePolynomial.eval_mul,
    eval_realPart, eval_imagPart,
    RationalCurve.numeratorAt, RationalCurve.denominatorAt]
  rfl

/-- The cached imaginary-coordinate product table is the actual derivative after coefficient normalization. -/
theorem imaginaryDerivativeTable_normalized (prepared : Prepared curve start stop) :
    prepared.imaginaryDerivativeTable.normalize = (Dense.Derivative.derivative prepared.edge.imagPart).normalize := by
  apply Dense.Rational.Extensionality.rational_normalized_eq_of_eval_eq
    (DensePolynomial.normalize_normalize _) (DensePolynomial.normalize_normalize _)
  intro time
  rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, edge_imaginary_derivative]
  simp only [-eq_self, -iff_self, imaginaryDerivativeTable, DensePolynomial.eval_add, DensePolynomial.eval_sub,
    DensePolynomial.eval_mul,
    eval_realPart, eval_imagPart,
    RationalCurve.numeratorAt, RationalCurve.denominatorAt]
  rfl

/-- The cached denominator-quadrance product table is the actual derivative after coefficient normalization. -/
theorem denominatorDerivativeTable_normalized (prepared : Prepared curve start stop) :
    prepared.denominatorDerivativeTable.normalize =
      (Dense.Derivative.derivative (Coordinates.denominatorNormSq curve)).normalize := by
  apply Dense.Rational.Extensionality.rational_normalized_eq_of_eval_eq
    (DensePolynomial.normalize_normalize _) (DensePolynomial.normalize_normalize _)
  intro time
  rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, denominator_derivative]
  simp only [denominatorDerivativeTable, DensePolynomial.eval_add, DensePolynomial.eval_mul,
    eval_realPart, eval_imagPart,
    RationalCurve.denominatorAt]
  ring1

/-- The cached real-coordinate table is exactly the original cleared-edge derivative table. -/
theorem realDerivativeTable_eq (prepared : Prepared curve start stop) :
    prepared.realDerivativeTable = Dense.Derivative.derivative prepared.edge.realPart := by
  have same := prepared.realDerivativeTable_normalized
  have normalized : prepared.realDerivativeTable.normalize = prepared.realDerivativeTable :=
    DensePolynomial.normalize_add _ _
  rw [normalized, derivative_normalized] at same
  exact same

/-- The cached imaginary-coordinate table is exactly the original cleared-edge derivative table. -/
theorem imaginaryDerivativeTable_eq (prepared : Prepared curve start stop) :
    prepared.imaginaryDerivativeTable = Dense.Derivative.derivative prepared.edge.imagPart := by
  have same := prepared.imaginaryDerivativeTable_normalized
  have normalized : prepared.imaginaryDerivativeTable.normalize = prepared.imaginaryDerivativeTable :=
    DensePolynomial.normalize_sub _ _
  rw [normalized, derivative_normalized] at same
  exact same

/-- The cached denominator-quadrance table is exactly its original dense derivative table. -/
theorem denominatorDerivativeTable_eq (prepared : Prepared curve start stop) :
    prepared.denominatorDerivativeTable = Dense.Derivative.derivative (Coordinates.denominatorNormSq curve) := by
  have same := prepared.denominatorDerivativeTable_normalized
  have normalized : prepared.denominatorDerivativeTable.normalize = prepared.denominatorDerivativeTable :=
    DensePolynomial.normalize_add _ _
  rw [normalized, derivative_normalized] at same
  exact same

/-- Assemble the original edge derivative bank from both cache-derived coordinate tables.

The vector retains the real table first and the imaginary table second, as in
the original polynomial edge derivative bank. Neither entry differentiates
the assembled edge.
-/
@[expose] def edgeDerivativeTables (prepared : Prepared curve start stop) :
    Data.Vector (DensePolynomial Rational) 2 :=
  .cons prepared.realDerivativeTable (.cons prepared.imaginaryDerivativeTable .nil)

/-- The cache-derived bank is exactly the original edge's actual derivative bank. -/
theorem edgeDerivativeTables_eq (prepared : Prepared curve start stop) :
    prepared.edgeDerivativeTables = prepared.edge.derivatives := by
  change Data.Vector.cons prepared.realDerivativeTable (.cons prepared.imaginaryDerivativeTable .nil) = _
  rw [prepared.realDerivativeTable_eq, prepared.imaginaryDerivativeTable_eq]
  rfl

/-- The supplied numerator derivative is its tangent-denominator product plus the denominator remainder. -/
private theorem numerator_derivative (prepared : Prepared curve start stop) (time : Rational)
    (defined : curve.denominatorAt time ≠ 0) :
    prepared.differential.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) =
      prepared.differential.tangent time * curve.denominatorAt time +
        curve.point time * prepared.differential.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) := by
  rewrite [prepared.differential.tangent_mul_denominator time defined]
  ring1

/-- The cleared real-coordinate derivative separates its original quotient tangent and scale derivative. -/
theorem edge_real_tangent (prepared : Prepared curve start stop) (time : Rational)
    (defined : curve.denominatorAt time ≠ 0) :
    (Dense.Derivative.derivative prepared.edge.realPart).eval time =
      (prepared.differential.tangent time).re * (curve.denominatorAt time).normSq +
        (curve.point time).re * (Dense.Derivative.derivative (Coordinates.denominatorNormSq curve)).eval time := by
  rewrite [edge_real_derivative, denominator_derivative,
    curve.numeratorAt_eq_point_mul_denominatorAt time defined, numerator_derivative prepared time defined]
  simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im]
  change _ = _ * ((curve.denominatorAt time).re * (curve.denominatorAt time).re +
    (curve.denominatorAt time).im * (curve.denominatorAt time).im) + _
  ring1

/-- The cleared imaginary derivative separates its original quotient tangent and scale derivative. -/
theorem edge_imaginary_tangent (prepared : Prepared curve start stop) (time : Rational)
    (defined : curve.denominatorAt time ≠ 0) :
    (Dense.Derivative.derivative prepared.edge.imagPart).eval time =
      (prepared.differential.tangent time).im * (curve.denominatorAt time).normSq +
        (curve.point time).im * (Dense.Derivative.derivative (Coordinates.denominatorNormSq curve)).eval time := by
  rewrite [edge_imaginary_derivative, denominator_derivative,
    curve.numeratorAt_eq_point_mul_denominatorAt time defined, numerator_derivative prepared time defined]
  simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im]
  change _ = _ * ((curve.denominatorAt time).re * (curve.denominatorAt time).re +
    (curve.denominatorAt time).im * (curve.denominatorAt time).im) + _
  ring1

/-- The same supplied original edge derivatives read the genuine quotient tangent in any retained quadratic parameter.

The two scalar derivative identities are independent of the parameter. Their
original denominator-quadrance and radial derivative terms therefore assemble
in that same parameter without changing the source curve, prepared edge or
supplied derivative bank. Positivity is only needed for turning cancellation.
-/
theorem edge_tangent_parameter (prepared : Prepared curve start stop) (parameter : Rational)
    (partials : Data.Vector (DensePolynomial Rational) 2) (same : partials = prepared.edge.derivatives)
    (time : Rational) (defined : curve.denominatorAt time ≠ 0) :
    PolynomialEdge.tangent partials parameter time =
      Pair.scale (curve.denominatorAt time).normSq (prepared.tangent parameter time) +
        Pair.scale ((Dense.Derivative.derivative (Coordinates.denominatorNormSq curve)).eval time)
          (prepared.position parameter time) := by
  rewrite [PolynomialEdge.tangent_readback _ _ same]
  apply Pair.ext
  · exact (edge_real_tangent prepared time defined).trans (by
    dsimp only [Pair.scale, tangent, position]
    simp only [Pair.add_re]
    ring1)
  · exact (edge_imaginary_tangent prepared time defined).trans (by
    dsimp only [Pair.scale, tangent, position]
    simp only [Pair.add_im]
    ring1)

/-- Genuine supplied derivatives preserve the original turning pullback in every positive retained parameter.

The actual cleared path is the same original quotient position scaled by its
positive original denominator quadrance. Its derived tangent includes that
scale's actual radial derivative. The original nonzero position and positive
parameter justify cancellation by the genuine turning differential law.
-/
theorem edge_turning_parameter (prepared : Prepared curve start stop) {parameter : Rational}
    (positive : 0 < parameter) (partials : Data.Vector (DensePolynomial Rational) 2)
    (same : partials = prepared.edge.derivatives) (time : Rational) (defined : curve.denominatorAt time ≠ 0)
    (nonzero : prepared.position parameter time ≠ 0) :
    Turn.Path.turning prepared.edge partials parameter time =
      Turn.Differential.eta (prepared.position parameter time) (prepared.tangent parameter time) := by
  dsimp only [Turn.Path.turning]
  rewrite [prepared.value_eq parameter time defined,
    prepared.edge_tangent_parameter parameter partials same time defined]
  exact Turn.Differential.scale_radial positive _ _ nonzero _ _ (prepared.scale_positive time defined).ne'

/-- The same original supplied derivative bank reads the genuine cleared-edge tangent and actual radial normalization.

The original quotient tangent and denominator-quadrance derivative both
come from their existing original polynomial owners. Their exact product
rule identifies this supplied edge derivative bank without differentiating
a pointwise value equality.
-/
theorem edge_tangent (prepared : Prepared curve start stop)
    (partials : Data.Vector (DensePolynomial Rational) 2) (same : partials = prepared.edge.derivatives)
    (time : Rational) (defined : curve.denominatorAt time ≠ 0) :
    PolynomialEdge.tangent partials 1 time =
      Pair.scale (curve.denominatorAt time).normSq (prepared.tangent 1 time) +
        Pair.scale ((Dense.Derivative.derivative (Coordinates.denominatorNormSq curve)).eval time)
          (prepared.position 1 time) := by
  rewrite [PolynomialEdge.tangent_readback _ _ same]
  apply Pair.ext
  · exact (edge_real_tangent prepared time defined).trans (by
    dsimp only [Pair.scale, tangent, position]
    simp only [Pair.add_re]
    ring1)
  · exact (edge_imaginary_tangent prepared time defined).trans (by
    dsimp only [Pair.scale, tangent, position]
    simp only [Pair.add_im]
    ring1)

/-- Genuine derivative and original denominator normalization preserve the supplied curve's actual turning pullback. -/
theorem edge_turning (prepared : Prepared curve start stop)
    (partials : Data.Vector (DensePolynomial Rational) 2) (same : partials = prepared.edge.derivatives)
    (time : Rational) (defined : curve.denominatorAt time ≠ 0) (nonzero : prepared.position 1 time ≠ 0) :
    Geometry.Rational.Plane.Turn.Path.turning prepared.edge partials 1 time =
      Geometry.Rational.Plane.Turn.Differential.eta (prepared.position 1 time) (prepared.tangent 1 time) := by
  dsimp only [Geometry.Rational.Plane.Turn.Path.turning]
  rewrite [prepared.value_eq 1 time defined, prepared.edge_tangent partials same time defined]
  exact Geometry.Rational.Plane.Turn.Differential.scale_radial (by decide) _ _ nonzero _ _
    (prepared.scale_positive time defined).ne'

/-- The original converted dense quotient follows its genuine numerator and denominator derivatives. -/
private theorem converted_partial (numerator denominator : DensePolynomial Rational)
    (coordinate direction : Fin 2) (environment : Fin 2 → Rational) :
    RationalFunction.eval environment (RationalFunction.derivative direction
      (⟨Sparse.ofDense coordinate numerator, Sparse.ofDense coordinate denominator⟩ : RationalFunction 2)) =
      if coordinate = direction then
        ((Dense.Derivative.derivative numerator).eval (environment coordinate) *
            denominator.eval (environment coordinate) -
          numerator.eval (environment coordinate) *
            (Dense.Derivative.derivative denominator).eval (environment coordinate)) /
          (denominator.eval (environment coordinate) * denominator.eval (environment coordinate))
      else 0 := by
  rewrite [RationalFunction.eval_derivative]
  change ((Sparse.derivative direction (Sparse.ofDense coordinate numerator)).eval environment *
      (Sparse.ofDense coordinate denominator).eval environment -
    (Sparse.ofDense coordinate numerator).eval environment *
      (Sparse.derivative direction (Sparse.ofDense coordinate denominator)).eval environment) / _ = _
  rewrite [Sparse.ofDense_partial, Sparse.ofDense_partial, Sparse.ofDense_eval, Sparse.ofDense_eval]
  by_cases same : coordinate = direction
  · simp only [-eq_self, -iff_self, ite_eq_left same]
    rfl
  · simp only [-eq_self, -iff_self, ite_eq_right same]
    rewrite [Fraction.Field.zero_mul_direct, Fraction.Field.mul_zero_direct]
    have zero : (0 : Rational) - 0 = 0 := by ring1
    rewrite [zero, Fraction.Field.zero_div_direct]
    rfl

/-- The exact cleared quotient rule cancels its original nonzero scale and its actual scale derivative. -/
private theorem tangent_quotient (value tangent scale scaleDerivative : Rational) (nonzero : scale ≠ 0) :
    ((tangent * scale + value * scaleDerivative) * scale -
      (scale * value) * scaleDerivative) / (scale * scale) = tangent := by
  apply Fraction.Field.mul_right_cancel_of_ne (Fraction.Field.mul_ne_zero_direct nonzero nonzero)
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ (Fraction.Field.mul_ne_zero_direct nonzero nonzero)]
  ring1

/-- The first actual converted rational-coordinate partial reads the same supplied original quotient tangent.

The matching sparse direction differentiates the original retained dense
coefficient tables. The other direction differentiates their actual zero
coordinate dependence. The original curve denominator witness supplies
cancellation of the same retained denominator quadrance.
-/
theorem rationalMap_partial_x (prepared : Prepared curve start stop) (coordinate direction : Fin 2)
    (point : Point Rational) (defined : curve.denominatorAt (Point.environment point coordinate) ≠ 0) :
    ((prepared.rationalMap coordinate).x.derivative direction).eval (Point.environment point) =
      if coordinate = direction then
        (prepared.differential.tangent (Point.environment point coordinate)).re else 0 := by
  change (RationalFunction.derivative direction
    (⟨Sparse.ofDense coordinate prepared.edge.realPart,
      Sparse.ofDense coordinate (Coordinates.denominatorNormSq curve)⟩ : RationalFunction 2)).eval
        (Point.environment point) = _
  rewrite [converted_partial]
  by_cases same : coordinate = direction
  · simp only [-eq_self, -iff_self, ite_eq_left same]
    let time := Point.environment point coordinate
    have positive := prepared.scale_positive time defined
    have reading := congrArg (fun value => value.re) (prepared.value_eq 1 time defined)
    change prepared.edge.realPart.eval time = (curve.denominatorAt time).normSq * (curve.point time).re at reading
    rewrite [edge_real_tangent prepared _ defined, Coordinates.eval_denominatorNormSq,
      Gaussian.Norm.Basic.normSq_eq_canonical]
    change ((_ * (curve.denominatorAt time).normSq + _ * _) * (curve.denominatorAt time).normSq -
      prepared.edge.realPart.eval time * _) / _ = _
    rewrite [reading]
    exact tangent_quotient _ _ _ _ positive.ne'
  · simp only [-eq_self, -iff_self, ite_eq_right same]
    rfl

/-- The second actual converted rational-coordinate partial reads the same supplied original quotient tangent. -/
theorem rationalMap_partial_y (prepared : Prepared curve start stop) (coordinate direction : Fin 2)
    (point : Point Rational) (defined : curve.denominatorAt (Point.environment point coordinate) ≠ 0) :
    ((prepared.rationalMap coordinate).y.derivative direction).eval (Point.environment point) =
      if coordinate = direction then
        (prepared.differential.tangent (Point.environment point coordinate)).im else 0 := by
  change (RationalFunction.derivative direction
    (⟨Sparse.ofDense coordinate prepared.edge.imagPart,
      Sparse.ofDense coordinate (Coordinates.denominatorNormSq curve)⟩ : RationalFunction 2)).eval
        (Point.environment point) = _
  rewrite [converted_partial]
  by_cases same : coordinate = direction
  · simp only [-eq_self, -iff_self, ite_eq_left same]
    let time := Point.environment point coordinate
    have positive := prepared.scale_positive time defined
    have reading := congrArg (fun value => value.im) (prepared.value_eq 1 time defined)
    change prepared.edge.imagPart.eval time = (curve.denominatorAt time).normSq * (curve.point time).im at reading
    rewrite [edge_imaginary_tangent prepared _ defined, Coordinates.eval_denominatorNormSq,
      Gaussian.Norm.Basic.normSq_eq_canonical]
    change ((_ * (curve.denominatorAt time).normSq + _ * _) * (curve.denominatorAt time).normSq -
      prepared.edge.imagPart.eval time * _) / _ = _
    rewrite [reading]
    exact tangent_quotient _ _ _ _ positive.ne'
  · simp only [-eq_self, -iff_self, ite_eq_right same]
    rfl

/-- The supplied original map partial bank reads the same prepared quotient tangent in its actual coordinate direction.

Both retained first-bank entries differentiate the actual original converted
map coordinates. The other coordinate direction has zero dependence. The
supplied expression bank and original quotient differential remain owners;
neither the map nor its rank-one Jacobian is required to be invertible.
-/
theorem rationalMap_first_of_partials (prepared : Prepared curve start stop) (coordinate : Fin 2)
    (partials : RationalMap.FirstDerivatives)
    (equations : RationalMap.FirstDerivatives.Equations (prepared.rationalMap coordinate) partials)
    (direction : Fin 2)
    (point : Point Rational) (defined : curve.denominatorAt (Point.environment point coordinate) ≠ 0) :
    (⟨((partials.get direction).get 0).eval (Point.environment point),
      ((partials.get direction).get 1).eval (Point.environment point)⟩ : Point Rational) =
      if coordinate = direction then
        ⟨(prepared.differential.tangent (Point.environment point coordinate)).re,
          (prepared.differential.tangent (Point.environment point coordinate)).im⟩ else ⟨0, 0⟩ := by
  rewrite [equations direction 0, equations direction 1,
    Point.environment_zero, Point.environment_one,
    prepared.rationalMap_partial_x coordinate direction point defined,
    prepared.rationalMap_partial_y coordinate direction point defined]
  by_cases same : coordinate = direction
  · simp only [-eq_self, -iff_self, ite_eq_left same]
    rfl
  · simp only [-eq_self, -iff_self, ite_eq_right same]
    rfl

/-- A supplied full map-expression bank retains its exact first projection in the original curve tangent readback. -/
theorem rationalMap_first (prepared : Prepared curve start stop) (coordinate : Fin 2)
    (expressions : RationalMap.Expressions (prepared.rationalMap coordinate)) (direction : Fin 2)
    (point : Point Rational) (defined : curve.denominatorAt (Point.environment point coordinate) ≠ 0) :
    (⟨((expressions.first.get direction).get 0).eval (Point.environment point),
      ((expressions.first.get direction).get 1).eval (Point.environment point)⟩ : Point Rational) =
      if coordinate = direction then
        ⟨(prepared.differential.tangent (Point.environment point coordinate)).re,
          (prepared.differential.tangent (Point.environment point coordinate)).im⟩ else ⟨0, 0⟩ :=
  prepared.rationalMap_first_of_partials coordinate expressions.first expressions.first_eq direction point defined

/-- A horizontal realization of the converted map keeps the original curve point and tangent.

The supplied preparation, restriction, differential and map partials remain
their original owners. The same original nonzero denominator gives the
realized domain, and actual quotient/partial readbacks identify both jets at
every parameter without assuming equality of the curve representations.
-/
theorem horizontal_original (prepared : Prepared curve start stop)
    (horizontal : RationalMap.Horizontal (prepared.rationalMap 0) 0)
    (differential : horizontal.curve.Differential) (partials : RationalMap.FirstDerivatives)
    (equations : RationalMap.FirstDerivatives.Equations (prepared.rationalMap 0) partials)
    (time : Rational) (defined : curve.denominatorAt time ≠ 0) :
    horizontal.curve.denominatorAt time ≠ 0 ∧ horizontal.curve.point time = curve.point time ∧
      differential.tangent time = prepared.differential.tangent time := by
  let point : Point Rational := ⟨time, 0⟩
  have domain : (prepared.rationalMap 0).Defined point := prepared.rationalMap_defined 0 point defined
  have originalPoint := prepared.rationalMap_eval 0 point defined
  have actualPoint := horizontal.point time domain
  have originalTangent := prepared.rationalMap_first_of_partials 0 partials equations 0 point defined
  simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2) = 0 from rfl)] at originalTangent
  have actualTangent := horizontal.tangent_of_partials differential partials equations time domain
  refine ⟨horizontal.defined time domain, ?_, ?_⟩
  · rewrite [actualPoint, originalPoint]
    rfl
  · rewrite [actualTangent]
    apply Gaussian.Basic.ext
    · exact congrArg Point.x originalTangent
    · exact congrArg Point.y originalTangent

section MapIdentities

open Purelib.RationalFunctions.Multivariate.RationalFunction
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- Original coefficient identities identify two retained chart curves and their genuine signed tangents.

The source and target retain their supplied preparations and differentials.
The supplied literal or guarded map realizations retain the original chart,
parameter and clearing caches. Exact cross-product identities identify the same first jets
on both original denominator domains. The parameter's first-coordinate jet
may have any sign or vanish; no tangent or source balance is a premise.
-/
theorem point_tangent_of_map_identities
    {source target : RationalCurve} {sourceStart sourceStop targetStart targetStop : Rational}
    (sourcePrepared : Prepared source sourceStart sourceStop)
    (targetPrepared : Prepared target targetStart targetStop)
    (chart parameter sourceMap targetMap imageMap parameterizedMap : RationalMap)
    (sourceOriginal : sourceMap = sourcePrepared.rationalMap 0)
    (targetOriginal : targetMap = targetPrepared.rationalMap 0)
    (imageSource : Composition.Source (Point.environment sourceMap))
    (parameterSource : Composition.Source (Point.environment parameter))
    (imageOriginal : ∀ component, Composition.Realization (Point.environment chart component)
      imageSource (Point.environment imageMap component))
    (parameterizedOriginal : ∀ component, Composition.Realization (Point.environment targetMap component)
      parameterSource (Point.environment parameterizedMap component))
    (sourcePartials : RationalMap.FirstDerivatives)
    (sourceEquations : RationalMap.FirstDerivatives.Equations sourceMap sourcePartials)
    (targetPartials : RationalMap.FirstDerivatives)
    (targetEquations : RationalMap.FirstDerivatives.Equations targetMap targetPartials)
    (chartExpressions : RationalMap.Expressions chart)
    (parameterPartials : RationalMap.FirstDerivatives)
    (parameterEquations : RationalMap.FirstDerivatives.Equations parameter parameterPartials)
    (imagePartials : RationalMap.FirstDerivatives)
    (imageEquations : RationalMap.FirstDerivatives.Equations imageMap imagePartials)
    (parameterizedPartials : RationalMap.FirstDerivatives)
    (parameterizedEquations : RationalMap.FirstDerivatives.Equations parameterizedMap parameterizedPartials)
    (identities : ∀ component, (Point.environment imageMap component).Identity
      (Point.environment parameterizedMap component))
    (time mappedTime speed : Rational)
    (sourceDefined : source.denominatorAt time ≠ 0)
    (targetDefined : target.denominatorAt mappedTime ≠ 0)
    (chartDefined : chart.Defined (sourcePrepared.chartPoint time))
    (parameterDefined : parameter.Defined (⟨time, 0⟩ : Point Rational))
    (parameterValue : (parameter.eval (⟨time, 0⟩ : Point Rational)).x = mappedTime)
    (parameterJet : ((parameterPartials.get 0).get 0).eval
      (Point.environment (⟨time, 0⟩ : Point Rational)) = speed) :
    chart.eval (sourcePrepared.chartPoint time) = targetPrepared.chartPoint mappedTime ∧
      Point.Vector.transform
        (Matrix.RationalFunctions.eval
          (Point.environment (sourcePrepared.chartPoint time)) chartExpressions.jacobian)
        (sourcePrepared.chartTangent time) =
      Point.Vector.scale speed (targetPrepared.chartTangent mappedTime) := by
  cases sourceOriginal
  cases targetOriginal
  let point : Point Rational := ⟨time, 0⟩
  have sourceDomain := sourcePrepared.rationalMap_defined 0 point sourceDefined
  have sourceValue := sourcePrepared.rationalMap_eval 0 point sourceDefined
  change (sourcePrepared.rationalMap 0).eval point = sourcePrepared.chartPoint time at sourceValue
  have chartDomain : chart.Defined ((sourcePrepared.rationalMap 0).eval point) :=
    sourceValue.symm ▸ chartDefined
  have targetParameterDefined : target.denominatorAt (Point.environment (parameter.eval point) 0) ≠ 0 := by
    rewrite [Point.environment_zero, parameterValue]
    exact targetDefined
  have targetDomain := targetPrepared.rationalMap_defined 0 (parameter.eval point) targetParameterDefined
  have targetValue := targetPrepared.rationalMap_eval 0 (parameter.eval point) targetParameterDefined
  rewrite [Point.environment_zero, parameterValue] at targetValue
  have imageSourceDomain : imageSource.Defined (Point.environment point) :=
    sourceDomain
  have parameterSourceDomain : parameterSource.Defined (Point.environment point) :=
    parameterDefined
  have imageInputDomain (component : Fin 2) : (Point.environment chart component).Defined
      (fun axis => (Point.environment (sourcePrepared.rationalMap 0) axis).eval (Point.environment point)) :=
    RationalFunction.defined_congr _ _ _ ((sourcePrepared.rationalMap 0).coordinate_eval point)
      (chart.coordinate_defined _ chartDomain component)
  have parameterizedInputDomain (component : Fin 2) :
      (Point.environment (targetPrepared.rationalMap 0) component).Defined
        (fun axis => (Point.environment parameter axis).eval (Point.environment point)) :=
    RationalFunction.defined_congr _ _ _ (parameter.coordinate_eval point)
      ((targetPrepared.rationalMap 0).coordinate_defined _ targetDomain component)
  have imageDomain : imageMap.Defined point :=
    ⟨(imageOriginal 0).defined _ imageSourceDomain (imageInputDomain 0),
      (imageOriginal 1).defined _ imageSourceDomain (imageInputDomain 1)⟩
  have parameterizedDomain : parameterizedMap.Defined point :=
    ⟨(parameterizedOriginal 0).defined _ parameterSourceDomain (parameterizedInputDomain 0),
      (parameterizedOriginal 1).defined _ parameterSourceDomain (parameterizedInputDomain 1)⟩
  have imageValue (component : Fin 2) : (Point.environment imageMap component).eval (Point.environment point) =
      (Point.environment chart component).eval
        (Point.environment ((sourcePrepared.rationalMap 0).eval point)) :=
    ((imageOriginal component).eval _ imageSourceDomain (imageInputDomain component)).trans
      (RationalFunction.eval_congr _ _ _
        (fun axis => ((sourcePrepared.rationalMap 0).coordinate_eval point axis).symm))
  have parameterizedValue (component : Fin 2) :
      (Point.environment parameterizedMap component).eval (Point.environment point) =
        (Point.environment (targetPrepared.rationalMap 0) component).eval
          (Point.environment (parameter.eval point)) :=
    ((parameterizedOriginal component).eval _ parameterSourceDomain (parameterizedInputDomain component)).trans
      (RationalFunction.eval_congr _ _ _ (fun axis => (parameter.coordinate_eval point axis).symm))
  have pointReading : chart.eval ((sourcePrepared.rationalMap 0).eval point) =
      (targetPrepared.rationalMap 0).eval (parameter.eval point) := by
    apply Point.ext
    · exact (imageValue 0).symm.trans
        (((identities 0).eval _ imageDomain.1 parameterizedDomain.1).trans (parameterizedValue 0))
    · exact (imageValue 1).symm.trans
        (((identities 1).eval _ imageDomain.2 parameterizedDomain.2).trans (parameterizedValue 1))
  rewrite [sourceValue, targetValue] at pointReading
  refine ⟨pointReading, ?_⟩
  have sourceJet := sourcePrepared.rationalMap_first_of_partials 0 sourcePartials sourceEquations 0 point sourceDefined
  change (⟨((sourcePartials.get 0).get 0).eval (Point.environment point),
    ((sourcePartials.get 0).get 1).eval (Point.environment point)⟩ : Point Rational) =
      sourcePrepared.chartTangent time at sourceJet
  have targetJet := targetPrepared.rationalMap_first_of_partials 0 targetPartials targetEquations 0
    (parameter.eval point) targetParameterDefined
  change (⟨((targetPartials.get 0).get 0).eval (Point.environment (parameter.eval point)),
    ((targetPartials.get 0).get 1).eval (Point.environment (parameter.eval point))⟩ : Point Rational) =
      targetPrepared.chartTangent (Point.environment (parameter.eval point) 0) at targetJet
  rewrite [Point.environment_zero, parameterValue] at targetJet
  have targetStationary := targetPrepared.rationalMap_first_of_partials 0 targetPartials targetEquations 1
    (parameter.eval point) targetParameterDefined
  change (⟨((targetPartials.get 1).get 0).eval (Point.environment (parameter.eval point)),
    ((targetPartials.get 1).get 1).eval (Point.environment (parameter.eval point))⟩ : Point Rational) =
      ⟨0, 0⟩ at targetStationary
  have partialReading (component : Fin 2) :
      ((imagePartials.get 0).get component).eval (Point.environment point) =
        ((parameterizedPartials.get 0).get component).eval (Point.environment point) := by
    rewrite [imageEquations, parameterizedEquations]
    exact (identities component).derivative_eval 0 (Point.environment point)
      (RationalMap.coordinate_defined _ point imageDomain component)
      (RationalMap.coordinate_defined _ point parameterizedDomain component)
  have chain (outer inner composite : RationalMap)
      (outerPartials innerPartials compositePartials : RationalMap.FirstDerivatives)
      (outerEquations : RationalMap.FirstDerivatives.Equations outer outerPartials)
      (innerEquations : RationalMap.FirstDerivatives.Equations inner innerPartials)
      (compositeEquations : RationalMap.FirstDerivatives.Equations composite compositePartials)
      (shared : Composition.Source (Point.environment inner))
      (realized : ∀ component, Composition.Realization (Point.environment outer component)
        shared (Point.environment composite component))
      (sharedDomain : shared.Defined (Point.environment point))
      (outerDomain : outer.Defined (inner.eval point)) (component : Fin 2) :
      ((compositePartials.get 0).get component).eval (Point.environment point) =
        ((outerPartials.get 0).get component).eval (Point.environment (inner.eval point)) *
          ((innerPartials.get 0).get 0).eval (Point.environment point) +
        ((outerPartials.get 1).get component).eval (Point.environment (inner.eval point)) *
          ((innerPartials.get 0).get 1).eval (Point.environment point) := by
    rewrite [compositeEquations,
      (realized component).derivative_eval _ sharedDomain
        (RationalFunction.defined_congr _ _ _ (inner.coordinate_eval point)
          (outer.coordinate_defined _ outerDomain component)) 0,
      outerEquations 0 component, outerEquations 1 component, innerEquations 0 0, innerEquations 0 1]
    have first := RationalFunction.eval_congr ((Point.environment outer component).derivative 0) _ _
      (fun index => (inner.coordinate_eval point index).symm)
    have second := RationalFunction.eval_congr ((Point.environment outer component).derivative 1) _ _
      (fun index => (inner.coordinate_eval point index).symm)
    exact congrArg₂ (fun left right : Rational =>
      left * ((Point.environment inner 0).derivative 0).eval (Point.environment point) +
        right * ((Point.environment inner 1).derivative 0).eval (Point.environment point)) first second
  have real := (chain chart _ imageMap chartExpressions.first sourcePartials imagePartials
    chartExpressions.first_eq sourceEquations imageEquations imageSource imageOriginal
      imageSourceDomain chartDomain 0).symm.trans
      ((partialReading 0).trans (chain _ parameter parameterizedMap targetPartials parameterPartials
        parameterizedPartials
        targetEquations parameterEquations parameterizedEquations parameterSource parameterizedOriginal
          parameterSourceDomain targetDomain 0))
  have imaginary := (chain chart _ imageMap chartExpressions.first sourcePartials imagePartials
    chartExpressions.first_eq sourceEquations imageEquations imageSource imageOriginal
      imageSourceDomain chartDomain 1).symm.trans
      ((partialReading 1).trans (chain _ parameter parameterizedMap targetPartials parameterPartials
        parameterizedPartials
        targetEquations parameterEquations parameterizedEquations parameterSource parameterizedOriginal
          parameterSourceDomain targetDomain 1))
  have sourceReal : ((sourcePartials.get 0).get 0).eval (Point.environment point) =
      (sourcePrepared.chartTangent time).x := congrArg Point.x sourceJet
  have sourceImaginary : ((sourcePartials.get 0).get 1).eval (Point.environment point) =
      (sourcePrepared.chartTangent time).y := congrArg Point.y sourceJet
  have targetReal : ((targetPartials.get 0).get 0).eval (Point.environment (parameter.eval point)) =
      (targetPrepared.chartTangent mappedTime).x := congrArg Point.x targetJet
  have targetImaginary : ((targetPartials.get 0).get 1).eval (Point.environment (parameter.eval point)) =
      (targetPrepared.chartTangent mappedTime).y := congrArg Point.y targetJet
  have stationaryReal : ((targetPartials.get 1).get 0).eval (Point.environment (parameter.eval point)) = 0 :=
    congrArg Point.x targetStationary
  have stationaryImaginary : ((targetPartials.get 1).get 1).eval (Point.environment (parameter.eval point)) = 0 :=
    congrArg Point.y targetStationary
  rewrite [sourceValue, sourceReal, sourceImaginary, targetReal, stationaryReal, parameterJet] at real
  rewrite [sourceValue, sourceReal, sourceImaginary, targetImaginary, stationaryImaginary, parameterJet] at imaginary
  rewrite [chartExpressions.jacobian_eq]
  apply Point.ext
  · exact real.trans (by dsimp only [Point.Vector.scale]; ring1)
  · exact imaginary.trans (by dsimp only [Point.Vector.scale]; ring1)

end MapIdentities

namespace MatrixImage

open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- The actual stored image differential obeys the original matrix product rule.

The source differential and preparation may be independent retained caches.
Their genuine quotient readbacks, the supplied image partials and actual
coordinate/matrix domains derive both product-rule terms. No map, partial
bank or differential factory runs, and signed or zero velocities are allowed.
-/
theorem tangent {matrix : Matrix (RationalFunction 2)} {prepared : Prepared curve start stop}
    (image : MatrixImage prepared matrix) (differential : curve.Differential)
    (partials : RationalMap.FirstDerivatives)
    (equations : RationalMap.FirstDerivatives.Equations
      (RationalMap.matrixAction matrix image.coordinates.val) partials)
    (time : Rational) (defined : curve.denominatorAt time ≠ 0)
    (matrixDefined : Matrix.RationalFunctions.Defined matrix (Point.environment (⟨time, 0⟩ : Point Rational))) :
    (⟨(image.differential.tangent time).re, (image.differential.tangent time).im⟩ : Point Rational) =
      let first := Point.Vector.transform
        (Matrix.RationalFunctions.eval (Point.environment (⟨time, 0⟩ : Point Rational))
          (Matrix.map (RationalFunction.derivative 0) matrix)) (prepared.chartPoint time)
      let last := Point.Vector.transform
        (Matrix.RationalFunctions.eval (Point.environment (⟨time, 0⟩ : Point Rational)) matrix)
        (⟨(differential.tangent time).re, (differential.tangent time).im⟩ : Point Rational)
      (⟨first.x + last.x, first.y + last.y⟩ : Point Rational) := by
  let point : Point Rational := ⟨time, 0⟩
  have domain : image.coordinates.val.Defined point :=
    image.coordinates.property.symm ▸ prepared.rationalMap_defined 0 point defined
  have fieldDomain := RationalMap.matrixAction_defined matrix image.coordinates.val point matrixDefined domain
  have target := image.horizontal.tangent_of_partials image.differential partials equations time fieldDomain
  rewrite [equations 0 0, equations 0 1, Point.environment_zero, Point.environment_one] at target
  have actual := RationalMap.matrixAction_partial matrix image.coordinates.val point matrixDefined domain 0
  have oldPoint : image.coordinates.val.eval point = prepared.chartPoint time :=
    (congrArg (fun coordinates : RationalMap => coordinates.eval point) image.coordinates.property).trans
      (prepared.rationalMap_eval 0 point defined)
  have oldFirst := prepared.rationalMap_partial_x 0 0 point defined
  have oldSecond := prepared.rationalMap_partial_y 0 0 point defined
  simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2) = 0 from rfl)] at oldFirst oldSecond
  have derivatives := (prepared.differential.tangent_readback time).trans (differential.tangent_readback time).symm
  have first := (congrArg (fun coordinates : RationalMap => (coordinates.x.derivative 0).eval
    (Point.environment point)) image.coordinates.property).trans (oldFirst.trans (congrArg Canonical.re derivatives))
  have second := (congrArg (fun coordinates : RationalMap => (coordinates.y.derivative 0).eval
    (Point.environment point)) image.coordinates.property).trans (oldSecond.trans (congrArg Canonical.im derivatives))
  rewrite [oldPoint, first, second] at actual
  exact (Point.ext (congrArg Canonical.re target) (congrArg Canonical.im target)).trans actual

end MatrixImage

/-- A retained polynomial-curve preparation has the same actual whole-edge angular source coefficient.

The original finite normalized coordinate and derivative readbacks identify
both position and formal tangent. The same preparation and positive
quadratic parameter retain the true nonzero edge evidence, including
endpoints; no scan, programme, observation or integral equality is built.
-/
theorem polynomialCurve_turningCoefficient (edge : PolynomialEdge)
    (prepared : Prepared (polynomialCurve edge) 0 1) (parameter : Rational) (positive : 0 < parameter)
    (time : Rational) (nonzero : Turn.Path.value edge parameter time ≠ 0) :
    prepared.turningCoefficient parameter time =
      (⟨Turn.Path.turning edge edge.derivatives parameter time, 0⟩ : Canonical) := by
  have positionNonzero : prepared.position parameter time ≠ 0 := by
    rewrite [polynomialCurve_position edge prepared parameter time]
    exact nonzero
  have actual := prepared.edge_turning_parameter positive prepared.edge.derivatives rfl time
    (polynomialCurve_defined edge time) positionNonzero
  have same : Turn.Path.turning prepared.edge prepared.edge.derivatives parameter time =
      Turn.Path.turning edge edge.derivatives parameter time := by
    dsimp only [Turn.Path.turning]
    rewrite [polynomialCurve_value edge prepared parameter time, polynomialCurve_derivatives edge prepared]
    rfl
  rewrite [turningCoefficient_unit]
  exact congrArg (fun scalar : Rational => (⟨scalar, 0⟩ : Canonical)) (actual.symm.trans same)

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- Original map second partials read the supplied actual tangent-curve differential.

The first and second coefficient banks remain the supplied original map
owners. A proof-only horizontal restriction of its actual first row agrees
with the saved velocity curve on a proper original domain interval. Finite
cross-polynomial identity and formal quotient differentiation then identify
its tangent with the supplied acceleration, including either closed endpoint.
No derivative cache, map or preparation is reconstructed by an executable reader.
-/
theorem rationalMap_second_of_partials {curve velocityCurve : RationalCurve} {start stop : Rational}
    (prepared : Prepared curve start stop) (velocity : velocityCurve.Differential)
    (velocityOriginal : velocityCurve = prepared.differential.tangentCurve)
    (firsts : RationalMap.FirstDerivatives)
    (firstEquations : RationalMap.FirstDerivatives.Equations (prepared.rationalMap 0) firsts)
    (seconds : RationalMap.SecondDerivatives)
    (secondEquations : ∀ direction previous component,
      ((seconds.get direction).get previous).get component = ((firsts.get previous).get component).derivative direction)
    (first last : Rational) (proper : first < last)
    (domains : ∀ time, first ≤ time → time ≤ last → curve.denominatorAt time ≠ 0)
    (time : Rational) (defined : curve.denominatorAt time ≠ 0) :
    (⟨(((seconds.get 0).get 0).get 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)),
      (((seconds.get 0).get 0).get 1).eval (Point.environment (⟨time, 0⟩ : Point Rational))⟩ : Point Rational) =
      ⟨(velocity.tangent time).re, (velocity.tangent time).im⟩ := by
  let partialMap : RationalMap := ⟨(firsts.get 0).get 0, (firsts.get 0).get 1⟩
  let horizontal := RationalMap.Horizontal.ofMap partialMap 0
  let reference := RationalCurve.Differential.ofCurve horizontal.curve
  have component (index : Fin 2) : Point.environment partialMap index = (firsts.get 0).get index := by
    rcases (by decide : ∀ index : Fin 2, index = 0 ∨ index = 1) index with rfl | rfl <;> rfl
  have partialDefined (input : Rational) (domain : curve.denominatorAt input ≠ 0) :
      partialMap.Defined (⟨input, 0⟩ : Point Rational) := by
    have original := prepared.rationalMap_defined 0 (⟨input, 0⟩ : Point Rational) domain
    constructor
    · change ((firsts.get 0).get 0).Defined _
      rewrite [firstEquations 0 0]
      exact RationalFunction.defined_derivative 0 _ _ original.1
    · change ((firsts.get 0).get 1).Defined _
      rewrite [firstEquations 0 1]
      exact RationalFunction.defined_derivative 0 _ _ original.2
  have velocityDefined (input : Rational) (domain : curve.denominatorAt input ≠ 0) :
      velocityCurve.denominatorAt input ≠ 0 :=
    (congrArg (fun curve : RationalCurve => curve.denominatorAt input) velocityOriginal).trans_ne
      (prepared.differential.tangentCurve_defined input domain)
  have samples (input : Rational) (lower : first ≤ input) (upper : input ≤ last) :
      velocityCurve.denominatorAt input ≠ 0 ∧ horizontal.curve.denominatorAt input ≠ 0 ∧
        horizontal.curve.point input = velocityCurve.point input := by
    have domain := domains input lower upper
    have actual := prepared.rationalMap_first_of_partials 0 firsts firstEquations 0
      (⟨input, 0⟩ : Point Rational) domain
    rewrite [ite_eq_left rfl, Point.environment_zero] at actual
    have firstReading := congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Canonical)) actual
    have old := (congrArg (fun curve : RationalCurve => curve.point input) velocityOriginal).trans
      (prepared.differential.tangentCurve_point input)
    exact ⟨velocityDefined input domain, horizontal.defined input (partialDefined input domain),
      (horizontal.point input (partialDefined input domain)).trans (firstReading.trans old.symm)⟩
  have same := RationalCurve.Differential.tangent_eq_of_interval velocity reference first last proper samples time
    (velocityDefined time defined) (horizontal.defined time (partialDefined time defined))
  let partials : RationalMap.FirstDerivatives := vectorOfFn fun direction => (seconds.get direction).get 0
  have equations : RationalMap.FirstDerivatives.Equations partialMap partials := by
    intro direction index
    change ((vectorOfFn fun direction => (seconds.get direction).get 0).get direction).get index = _
    rewrite [vectorOfFn_apply]
    exact (secondEquations direction 0 index).trans
      (congrArg (fun expression : RationalFunction 2 => expression.derivative direction) (component index).symm)
  have jet := horizontal.tangent_of_partials reference partials equations time (partialDefined time defined)
  have row := congrArg (fun values : VectorData (RationalFunction 2) 2 =>
    (⟨(values.get 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)),
      (values.get 1).eval (Point.environment (⟨time, 0⟩ : Point Rational))⟩ : Point Rational))
      (vectorOfFn_apply (fun direction => (seconds.get direction).get 0) 0)
  exact row.symm.trans ((congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational)) jet).symm.trans
    (congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational)) same))

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.Composition

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

variable {curve : RationalCurve} {start stop : Rational} {prepared : Prepared curve start stop} {outer : RationalMap}

/-- The exact retained nonlinear composition transports its target tangent from the old prepared source Differential.

All three first banks remain supplied original owners. The actual source
coordinate factory and formal first-jet readback identify the same old
Prepared.chartTangent; no replacement source Horizontal, Differential or
pointwise differentiation is used. Signed and zero tangents are preserved.
-/
theorem tangent (value : Composition prepared outer)
    (outerFirst : RationalMap.FirstDerivatives)
    (outerEquations : RationalMap.FirstDerivatives.Equations outer outerFirst)
    (sourceFirst : RationalMap.FirstDerivatives)
    (sourceEquations : RationalMap.FirstDerivatives.Equations value.coordinates.val sourceFirst)
    (targetFirst : RationalMap.FirstDerivatives)
    (targetEquations : RationalMap.FirstDerivatives.Equations value.actual.1 targetFirst)
    (time : Rational) (sourceDefined : curve.denominatorAt time ≠ 0)
    (outerDefined : outer.Defined (prepared.chartPoint time)) :
    (⟨(value.differential.tangent time).re, (value.differential.tangent time).im⟩ : Point Rational) =
      transform
        (Matrix.RationalFunctions.eval (Point.environment (prepared.chartPoint time))
          (⟨(outerFirst.get 0).get 0, (outerFirst.get 1).get 0,
            (outerFirst.get 0).get 1, (outerFirst.get 1).get 1⟩ : Matrix (RationalFunction 2)))
        (prepared.chartTangent time) := by
  have equations : RationalMap.FirstDerivatives.Equations (prepared.rationalMap 0) sourceFirst :=
    Eq.mp (congrArg (fun map : RationalMap => RationalMap.FirstDerivatives.Equations map sourceFirst)
      value.coordinates.property) sourceEquations
  have sourceJet := prepared.rationalMap_first_of_partials 0 sourceFirst equations 0
    (⟨time, 0⟩ : Point Rational) sourceDefined
  rewrite [ite_eq_left rfl] at sourceJet
  have sourceX : ((sourceFirst.get 0).get 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
      (prepared.chartTangent time).x := congrArg Point.x sourceJet
  have sourceY : ((sourceFirst.get 0).get 1).eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
      (prepared.chartTangent time).y := congrArg Point.y sourceJet
  have targetJet := value.target.tangent_of_partials value.differential targetFirst targetEquations time
    (value.result_defined time sourceDefined outerDefined)
  have component (index : Fin 2) := value.actual.2.first_compose_of_partials outerFirst outerEquations
    sourceFirst sourceEquations targetFirst targetEquations (⟨time, 0⟩ : Point Rational)
    (value.source_defined time sourceDefined)
    (Eq.mpr (congrArg outer.Defined (value.source_position time sourceDefined)) outerDefined) 0 index
  rewrite [targetJet]
  apply Point.ext
  · have actual := component 0
    rewrite [value.source_position time sourceDefined, sourceX, sourceY] at actual
    exact actual
  · have actual := component 1
    rewrite [value.source_position time sourceDefined, sourceX, sourceY] at actual
    exact actual

/-- A genuine whole-interval constant gate annihilates the same old prepared boundary tangent, including endpoints.

The stored guarded composite and target Differential remain distinct from
the original source preparation. Proper interval constancy and true domains
derive the zero target component through the existing finite coefficient
identity theorem, then the actual three-bank chain rule gives the covector
contraction. No determinant, cone, turn, source or charge equality is input.
-/
theorem gate_annihilates_of_interval (value : Composition prepared outer)
    (outerFirst : RationalMap.FirstDerivatives)
    (outerEquations : RationalMap.FirstDerivatives.Equations outer outerFirst)
    (sourceFirst : RationalMap.FirstDerivatives)
    (sourceEquations : RationalMap.FirstDerivatives.Equations value.coordinates.val sourceFirst)
    (targetFirst : RationalMap.FirstDerivatives)
    (targetEquations : RationalMap.FirstDerivatives.Equations value.actual.1 targetFirst)
    (component : Fin 2) (first last constant : Rational) (proper : first < last)
    (domains : ∀ input, first ≤ input → input ≤ last →
      curve.denominatorAt input ≠ 0 ∧ outer.Defined (prepared.chartPoint input))
    (constantOn : ∀ input, first ≤ input → input ≤ last →
      Point.environment (outer.eval (prepared.chartPoint input)) component = constant)
    (time : Rational) (sourceDefined : curve.denominatorAt time ≠ 0)
    (outerDefined : outer.Defined (prepared.chartPoint time)) :
    ((outerFirst.get 0).get component).eval (Point.environment (prepared.chartPoint time)) *
        (prepared.chartTangent time).x +
      ((outerFirst.get 1).get component).eval (Point.environment (prepared.chartPoint time)) *
        (prepared.chartTangent time).y = 0 := by
  have actualConstant (input : Rational) (lower : first ≤ input) (upper : input ≤ last) :
      Point.environment (value.actual.1.eval (⟨input, 0⟩ : Point Rational)) component = constant :=
    (congrArg (fun point : Point Rational => Point.environment point component)
      (value.result_eval input (domains input lower upper).1 (domains input lower upper).2)).trans
        (constantOn input lower upper)
  have zero := value.target.coordinate_tangent_of_constant_interval value.differential targetFirst targetEquations
    component first last constant proper
    (fun input lower upper => value.result_defined input (domains input lower upper).1 (domains input lower upper).2)
    actualConstant time (value.result_defined time sourceDefined outerDefined)
  have chain := value.tangent outerFirst outerEquations sourceFirst sourceEquations targetFirst targetEquations
    time sourceDefined outerDefined
  have cases : component = 0 ∨ component = 1 := (by decide : ∀ index : Fin 2, index = 0 ∨ index = 1) component
  rcases cases with rfl | rfl
  · exact (congrArg Point.x chain).symm.trans zero
  · exact (congrArg Point.y chain).symm.trans zero

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.Composition

end

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.Composition

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform scale)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Triangles.Metric (Sector)
open Purelib.RationalFunctions.Curve (RationalCurve)

/-- A retained composition reads the same original admitted Jacobian at its actual source-curve point.

The source preparation, target Differential and all supplied first tables
remain original operands. Actual point incidence and denominator admission
identify the stored numeric Jacobian without rebuilding a map or jet bank.
-/
theorem tangent_at {curve : RationalCurve} {start stop : Rational} {prepared : Prepared curve start stop}
    {outer : RationalMap} (value : Composition prepared outer) (expressions : RationalMap.Expressions outer)
    {point : Point Rational} {admitted : expressions.Admitted point}
    (data : RationalMap.Differential expressions point admitted)
    (sourceFirst : RationalMap.FirstDerivatives)
    (sourceEquations : RationalMap.FirstDerivatives.Equations value.coordinates.val sourceFirst)
    (targetFirst : RationalMap.FirstDerivatives)
    (targetEquations : RationalMap.FirstDerivatives.Equations value.actual.1 targetFirst)
    (time : Rational) (sourceDefined : curve.denominatorAt time ≠ 0)
    (pointOriginal : prepared.chartPoint time = point) :
    (⟨(value.differential.tangent time).re, (value.differential.tangent time).im⟩ : Point Rational) =
      transform data.jacobian (prepared.chartTangent time) := by
  have actual := value.tangent expressions.first expressions.first_eq sourceFirst sourceEquations targetFirst
    targetEquations time sourceDefined (Eq.mpr (congrArg outer.Defined pointOriginal) admitted.1)
  rewrite [pointOriginal, ← expressions.jacobian_eq, ← data.jacobian_eq] at actual
  exact actual

/-- Original signed source and target tangent readbacks derive their actual Jacobian ray relation.

The two signed multipliers and their retained relative factor remain
separate operands. Zero and negative multipliers are valid in this linear
law; no nonzero ray, positivity, sector or charge is presumed.
-/
theorem ray_at {curve : RationalCurve} {start stop : Rational} {prepared : Prepared curve start stop}
    {outer : RationalMap} (value : Composition prepared outer) (expressions : RationalMap.Expressions outer)
    {point : Point Rational} {admitted : expressions.Admitted point}
    (data : RationalMap.Differential expressions point admitted)
    (sourceFirst : RationalMap.FirstDerivatives)
    (sourceEquations : RationalMap.FirstDerivatives.Equations value.coordinates.val sourceFirst)
    (targetFirst : RationalMap.FirstDerivatives)
    (targetEquations : RationalMap.FirstDerivatives.Equations value.actual.1 targetFirst)
    (time : Rational) (sourceDefined : curve.denominatorAt time ≠ 0)
    (pointOriginal : prepared.chartPoint time = point)
    (sourceRay targetRay : Point Rational) (sourceSpeed targetSpeed factor : Rational)
    (sourceOriginal : sourceRay = scale sourceSpeed (prepared.chartTangent time))
    (targetOriginal : targetRay = scale targetSpeed
      (⟨(value.differential.tangent time).re, (value.differential.tangent time).im⟩ : Point Rational))
    (speeds : targetSpeed = factor * sourceSpeed) :
    targetRay = scale factor (transform data.jacobian sourceRay) := by
  calc
    targetRay = scale targetSpeed
        (⟨(value.differential.tangent time).re, (value.differential.tangent time).im⟩ : Point Rational) :=
      targetOriginal
    _ = scale (factor * sourceSpeed) (transform data.jacobian (prepared.chartTangent time)) := by
      rewrite [speeds, value.tangent_at expressions data sourceFirst sourceEquations targetFirst targetEquations
        time sourceDefined pointOriginal]
      rfl
    _ = scale factor (transform data.jacobian (scale sourceSpeed (prepared.chartTangent time))) := by
      apply Point.ext <;> dsimp only [scale, transform] <;> ring1
    _ = scale factor (transform data.jacobian sourceRay) :=
      congrArg (fun ray => scale factor (transform data.jacobian ray)) sourceOriginal.symm

section IsometricSectors

variable {sourceForm targetForm : Gram Rational} (source : Sector sourceForm) (target : Sector targetForm)
  {outer : RationalMap} (expressions : RationalMap.Expressions outer)
  {admitted : expressions.Admitted source.base}
  (data : RationalMap.Differential expressions source.base admitted)
  (change : Gram.Isometry sourceForm targetForm data.invertible)
  {outCurve inCurve : RationalCurve} {outStart outStop inStart inStop : Rational}
  {outPrepared : Prepared outCurve outStart outStop} {inPrepared : Prepared inCurve inStart inStop}
  (outgoing : Composition outPrepared outer) (incoming : Composition inPrepared outer)
  (outSourceFirst : RationalMap.FirstDerivatives)
  (outSourceEquations : RationalMap.FirstDerivatives.Equations outgoing.coordinates.val outSourceFirst)
  (outTargetFirst : RationalMap.FirstDerivatives)
  (outTargetEquations : RationalMap.FirstDerivatives.Equations outgoing.actual.1 outTargetFirst)
  (inSourceFirst : RationalMap.FirstDerivatives)
  (inSourceEquations : RationalMap.FirstDerivatives.Equations incoming.coordinates.val inSourceFirst)
  (inTargetFirst : RationalMap.FirstDerivatives)
  (inTargetEquations : RationalMap.FirstDerivatives.Equations incoming.actual.1 inTargetFirst)
  (outTime inTime : Rational) (outDefined : outCurve.denominatorAt outTime ≠ 0)
  (inDefined : inCurve.denominatorAt inTime ≠ 0)
  (outPoint : outPrepared.chartPoint outTime = source.base) (inPoint : inPrepared.chartPoint inTime = source.base)
  (sourceLeftSpeed targetLeftSpeed leftFactor sourceRightSpeed targetRightSpeed rightFactor : Rational)
  (leftPositive : 0 < leftFactor) (rightPositive : 0 < rightFactor)
  (sourceLeft : source.corner.left = scale sourceLeftSpeed (outPrepared.chartTangent outTime))
  (targetLeft : target.corner.left = scale targetLeftSpeed
    (⟨(outgoing.differential.tangent outTime).re, (outgoing.differential.tangent outTime).im⟩ : Point Rational))
  (sourceRight : source.corner.right = scale sourceRightSpeed (inPrepared.chartTangent inTime))
  (targetRight : target.corner.right = scale targetRightSpeed
    (⟨(incoming.differential.tangent inTime).re, (incoming.differential.tangent inTime).im⟩ : Point Rational))
  (leftSpeeds : targetLeftSpeed = leftFactor * sourceLeftSpeed)
  (rightSpeeds : targetRightSpeed = rightFactor * sourceRightSpeed)

/-- Two actual composed boundary germs construct the isometry of their original retained sector caches.

Both original preparations and composed Differentials meet at the same
source point, with their genuine domains and first banks. The stored outer
Jacobian and metric isometry derive both ray images from the signed
Differential readbacks and positive relative factors. Proper source/target
sectors remain required; the lower ray law also retains zero cases.
-/
def sector_isometry (_targetImage : target.base = data.image) : Sector.Isometry source target :=
  Sector.Isometry.ofRays data.invertible change leftFactor rightFactor leftPositive rightPositive
    (outgoing.ray_at expressions data outSourceFirst outSourceEquations outTargetFirst outTargetEquations
      outTime outDefined outPoint source.corner.left target.corner.left sourceLeftSpeed targetLeftSpeed leftFactor
        sourceLeft targetLeft leftSpeeds)
    (incoming.ray_at expressions data inSourceFirst inSourceEquations inTargetFirst inTargetEquations
      inTime inDefined inPoint source.corner.right target.corner.right sourceRightSpeed targetRightSpeed rightFactor
        sourceRight targetRight rightSpeeds)

/-- The complete isometry factory retains the actual numeric Jacobian view, metric cache and both original factors. -/
theorem sector_isometry_original (targetImage : target.base = data.image) :
    sector_isometry (source := source) (target := target) (expressions := expressions) (data := data)
      (change := change) (_targetImage := targetImage) (outgoing := outgoing) (incoming := incoming)
      (outSourceFirst := outSourceFirst) (outSourceEquations := outSourceEquations)
      (outTargetFirst := outTargetFirst) (outTargetEquations := outTargetEquations)
      (inSourceFirst := inSourceFirst) (inSourceEquations := inSourceEquations)
      (inTargetFirst := inTargetFirst) (inTargetEquations := inTargetEquations)
      (outTime := outTime) (inTime := inTime) (outDefined := outDefined) (inDefined := inDefined)
      (outPoint := outPoint) (inPoint := inPoint)
      (sourceLeftSpeed := sourceLeftSpeed) (targetLeftSpeed := targetLeftSpeed) (leftFactor := leftFactor)
      (sourceRightSpeed := sourceRightSpeed) (targetRightSpeed := targetRightSpeed) (rightFactor := rightFactor)
      (leftPositive := leftPositive) (rightPositive := rightPositive)
      (sourceLeft := sourceLeft) (targetLeft := targetLeft) (sourceRight := sourceRight) (targetRight := targetRight)
      (leftSpeeds := leftSpeeds) (rightSpeeds := rightSpeeds) =
      Sector.Isometry.ofRays data.invertible change leftFactor rightFactor leftPositive rightPositive
        (outgoing.ray_at expressions data outSourceFirst outSourceEquations outTargetFirst outTargetEquations
          outTime outDefined outPoint source.corner.left target.corner.left sourceLeftSpeed targetLeftSpeed leftFactor
            sourceLeft targetLeft leftSpeeds)
        (incoming.ray_at expressions data inSourceFirst inSourceEquations inTargetFirst inTargetEquations
          inTime inDefined inPoint source.corner.right target.corner.right sourceRightSpeed targetRightSpeed rightFactor
            sourceRight targetRight rightSpeeds) := by rfl

end IsometricSectors

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.Composition

end

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.Composition

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (scale)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Triangles.Metric (Sector)
open Purelib.Geometry.Surfaces
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

section ChartSeams

universe u

variable {Ambient : Type u}
  {firstCurve lastCurve : RationalCurve} {firstStart firstStop lastStart lastStop : Rational}
  {firstPrepared : Prepared firstCurve firstStart firstStop} {lastPrepared : Prepared lastCurve lastStart lastStop}
  {firstMap lastMap parameterMap resultMap : RationalMap}
  (first : Composition firstPrepared firstMap) (last : Composition lastPrepared lastMap)
  {clearing : RationalFunction.Composition.Source (Point.environment parameterMap)}
  (actual : RationalMap.Composition.Realization last.actual.1 parameterMap clearing resultMap)
  (parameter : RationalMap.Horizontal parameterMap 0) (result : RationalMap.Horizontal resultMap 0)
  (parameterDifferential : parameter.curve.Differential) (resultDifferential : result.curve.Differential)
  (lastFirst : RationalMap.FirstDerivatives)
  (lastEquations : RationalMap.FirstDerivatives.Equations last.actual.1 lastFirst)
  (parameterFirst : RationalMap.FirstDerivatives)
  (parameterEquations : RationalMap.FirstDerivatives.Equations parameterMap parameterFirst)
  (resultFirst : RationalMap.FirstDerivatives)
  (resultEquations : RationalMap.FirstDerivatives.Equations resultMap resultFirst)
  {firstPosition lastPosition : Point Rational → Ambient} {commonCoordinates : Ambient → Point Rational}
  {firstDomain lastDomain : Point Rational → Prop} {commonRegion : Ambient → Prop}
  (firstTransition : Atlas.Transition firstPosition commonCoordinates firstDomain commonRegion firstMap)
  (lastTransition : Atlas.Transition lastPosition commonCoordinates lastDomain commonRegion lastMap)
  (mappedTime : Rational → Rational) (lower upper : Rational) (proper : lower < upper)
  (parameters : ∀ time, lower ≤ time → time ≤ upper →
    parameterMap.Defined (⟨time, 0⟩ : Point Rational) ∧
      parameterMap.eval (⟨time, 0⟩ : Point Rational) = (⟨mappedTime time, 0⟩ : Point Rational))
  (domains : ∀ time, lower ≤ time → time ≤ upper →
    firstCurve.denominatorAt time ≠ 0 ∧ lastCurve.denominatorAt (mappedTime time) ≠ 0 ∧
      firstDomain (firstPrepared.chartPoint time) ∧ lastDomain (lastPrepared.chartPoint (mappedTime time)))
  (physical : ∀ time, lower ≤ time → time ≤ upper →
    firstPosition (firstPrepared.chartPoint time) = lastPosition (lastPrepared.chartPoint (mappedTime time)))
  (common : ∀ time, lower ≤ time → time ≤ upper → commonRegion (firstPosition (firstPrepared.chartPoint time)))
  (time : Rational) (above : lower ≤ time) (below : time ≤ upper) (speed : Rational)
  (parameterJet : parameterDifferential.tangent time = (⟨speed, 0⟩ : Canonical))

include actual parameter result parameterDifferential resultDifferential lastFirst lastEquations
  parameterFirst parameterEquations resultFirst resultEquations firstTransition lastTransition
  lower upper proper parameters domains physical common above below parameterJet

/-- Actual common-chart boundary agreement derives the signed jet of two retained composed curves.

Both original transitions, source domains and physical curve readbacks hold
on a proper finite interval. The independently retained parameter and result
Differentials and actual composition realization derive the signed chain
rule. Finite quotient comparison supplies the other jet, including closed
endpoints; no endpoint-only or projected-direction inference is used.
-/
theorem tangent_eq_of_charts :
    first.differential.tangent time = last.differential.tangent (mappedTime time) * (⟨speed, 0⟩ : Canonical) := by
  have readings (input : Rational) (initial : lower ≤ input) (terminal : input ≤ upper) :
      first.actual.1.Defined (⟨input, 0⟩ : Point Rational) ∧
        last.actual.1.Defined (⟨mappedTime input, 0⟩ : Point Rational) ∧
        first.actual.1.eval (⟨input, 0⟩ : Point Rational) =
          last.actual.1.eval (⟨mappedTime input, 0⟩ : Point Rational) := by
    have source := domains input initial terminal
    have same := physical input initial terminal
    have firstOverlap := common input initial terminal
    have lastOverlap : commonRegion (lastPosition (lastPrepared.chartPoint (mappedTime input))) :=
      same ▸ firstOverlap
    have firstDomain := firstTransition.defined _ source.2.2.1 firstOverlap
    have lastDomain := lastTransition.defined _ source.2.2.2 lastOverlap
    have firstPoint := (first.result_eval input source.1 firstDomain).trans
      (firstTransition.coordinates _ source.2.2.1 firstOverlap)
    have lastPoint := (last.result_eval (mappedTime input) source.2.1 lastDomain).trans
      (lastTransition.coordinates _ source.2.2.2 lastOverlap)
    exact ⟨first.result_defined input source.1 firstDomain,
      last.result_defined (mappedTime input) source.2.1 lastDomain,
      firstPoint.trans ((congrArg commonCoordinates same).trans lastPoint.symm)⟩
  exact RationalMap.Horizontal.tangent_eq_of_reparameterization actual first.target last.target parameter result
    first.differential last.differential parameterDifferential resultDifferential
    lastFirst lastEquations parameterFirst parameterEquations resultFirst resultEquations
    mappedTime lower upper proper parameters
    (fun input initial terminal => ⟨(readings input initial terminal).1, (readings input initial terminal).2.1⟩)
    (fun input initial terminal => (readings input initial terminal).2.2)
    time above below speed parameterJet

/-- A true negative boundary parameter speed derives the positive predecessor factor of the original sector rays.

The same saved sector caches read the negative incoming and outgoing
composed tangents. Physical side agreement and the actual parameter jet
derive their positive ray incidence; neither a fan nor a charge is input.
The underlying signed jet law also remains valid at zero speed.
-/
theorem predecessor_ray_of_charts {form : Gram Rational} (before after : Sector form)
    (incoming : before.corner.right = scale (-1)
      (⟨(first.differential.tangent time).re, (first.differential.tangent time).im⟩ : Point Rational))
    (outgoing : after.corner.left =
      (⟨(last.differential.tangent (mappedTime time)).re,
        (last.differential.tangent (mappedTime time)).im⟩ : Point Rational))
    (negative : speed < 0) :
    0 < (-speed)⁻¹ ∧ after.corner.left = scale (-speed)⁻¹ before.corner.right := by
  have jet := tangent_eq_of_charts first last actual parameter result parameterDifferential resultDifferential
    lastFirst lastEquations parameterFirst parameterEquations resultFirst resultEquations
    firstTransition lastTransition mappedTime lower upper proper parameters domains physical common
    time above below speed parameterJet
  have positive : 0 < -speed :=
    (show (0 : Rational) = -0 by ring1).trans_lt (Arithmetic.neg_lt_neg_direct negative)
  refine ⟨Field.inv_pos_direct positive, ?_⟩
  have ray : before.corner.right = scale (-speed) after.corner.left := by
    rewrite [incoming, outgoing, jet]
    apply Point.ext
    · change (-1 : Rational) * (last.differential.tangent (mappedTime time) * (⟨speed, 0⟩ : Canonical)).re =
        (-speed) * (last.differential.tangent (mappedTime time)).re
      rewrite [Basic.mul_re]
      dsimp only
      ring1
    · change (-1 : Rational) * (last.differential.tangent (mappedTime time) * (⟨speed, 0⟩ : Canonical)).im =
        (-speed) * (last.differential.tangent (mappedTime time)).im
      rewrite [Basic.mul_im]
      dsimp only
      ring1
  rewrite [ray]
  have cancel := Purelib.Algebra.Field.ExplicitField.mul_inv_cancel (-speed) positive.ne'
  apply Point.ext
  · change _ = (-speed)⁻¹ * ((-speed) * _)
    calc
      _ = 1 * after.corner.left.x := by ring1
      _ = ((-speed) * (-speed)⁻¹) * after.corner.left.x := congrArg (· * after.corner.left.x) cancel.symm
      _ = _ := by ring1
  · change _ = (-speed)⁻¹ * ((-speed) * _)
    calc
      _ = 1 * after.corner.left.y := by ring1
      _ = ((-speed) * (-speed)⁻¹) * after.corner.left.y := congrArg (· * after.corner.left.y) cancel.symm
      _ = _ := by ring1

end ChartSeams

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.Composition

end

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.MatrixImage

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The retained inverse image of a genuine pushed field has the original matrix-action position and first jet.

The base map and the ray map remain independent original owners. Actual
coordinate, matrix and curve domains, the base first jet and the forward
field jet derive both image readings using the same inverse-partial bank.
Coefficient identities compare the supplied action with the original
coframe/inverse product, including their actual first partials.
Stationary bases, zero base positions and signed field velocities are allowed.
No image, expression, preparation or derivative bank is constructed.
-/
theorem inverse_pushforward_jet {map : RationalMap} {expressions : RationalMap.Expressions map}
    {curve : RationalCurve} {start stop targetStart targetStop parameter : Rational}
    {along : Matrix (RationalFunction 2)}
    (prepared : Prepared curve start stop) (sourceDifferential : curve.Differential)
    (base : RationalMap) (matrix action : Matrix (RationalFunction 2))
    (alongOriginal : along = Matrix.map
      (fun coefficient => coefficient.compose (Point.environment base))
      action)
    (image : MatrixImage prepared along)
    (imagePartials : RationalMap.FirstDerivatives)
    (imageEquations : RationalMap.FirstDerivatives.Equations
      (RationalMap.matrixAction along image.coordinates.val) imagePartials)
    (imagePrepared : Prepared image.horizontal.curve targetStart targetStop)
    (time : Rational) (defined : curve.denominatorAt time ≠ 0)
    (point velocity field derivative : Point Rational)
    (baseDefined : base.Defined (⟨time, 0⟩ : Point Rational))
    (basePoint : base.eval (⟨time, 0⟩ : Point Rational) = point)
    (baseTangent : (⟨(base.x.derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)),
      (base.y.derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational))⟩ : Point Rational) = velocity)
    (admitted : expressions.Admitted point)
    (data : RationalMap.Differential expressions point admitted)
    (inverse : RationalMap.InverseDerivatives expressions)
    (values : RationalMap.InverseDerivatives.Values inverse data)
    (matrixDefined : Matrix.RationalFunctions.Defined matrix (Point.environment point))
    (actionDefined : Matrix.RationalFunctions.Defined action (Point.environment point))
    (identities : let product := Matrix.mul matrix expressions.inverse
      product.a.Identity action.a ∧ product.b.Identity action.b ∧
        product.c.Identity action.c ∧ product.d.Identity action.d)
    (fieldOriginal : prepared.chartPoint time = transform data.jacobian field)
    (derivativeOriginal : (⟨(sourceDifferential.tangent time).re,
      (sourceDifferential.tangent time).im⟩ : Point Rational) =
        data.pushforwardDerivative velocity field derivative) :
    image.horizontal.curve.denominatorAt time ≠ 0 ∧
    imagePrepared.position parameter time =
      (let result := transform (Matrix.RationalFunctions.eval (Point.environment point) matrix) field
       (⟨result.x, result.y⟩ : Pair Rational parameter)) ∧
    imagePrepared.tangent parameter time =
      let variation := Matrix.add
        (Matrix.scalarScale velocity.x (Matrix.RationalFunctions.eval (Point.environment point)
          (Matrix.map (RationalFunction.derivative 0) matrix)))
        (Matrix.scalarScale velocity.y (Matrix.RationalFunctions.eval (Point.environment point)
          (Matrix.map (RationalFunction.derivative 1) matrix)))
      let first := transform variation field
      let last := transform (Matrix.RationalFunctions.eval (Point.environment point) matrix) derivative
      (⟨first.x + last.x, first.y + last.y⟩ : Pair Rational parameter) := by
  let argument : Point Rational := ⟨time, 0⟩
  let environment := Point.environment point
  let coframe := Matrix.RationalFunctions.eval environment matrix
  let variation := Matrix.add
    (Matrix.scalarScale velocity.x
      (Matrix.RationalFunctions.eval environment (Matrix.map (RationalFunction.derivative 0) matrix)))
    (Matrix.scalarScale velocity.y
      (Matrix.RationalFunctions.eval environment (Matrix.map (RationalFunction.derivative 1) matrix)))
  have coordinatesDefined := base.coordinate_defined argument baseDefined
  have reading (axis : Fin 2) : (Point.environment base axis).eval (Point.environment argument) =
      environment axis :=
    (base.coordinate_eval argument axis).symm.trans
      (congrArg (fun value : Point Rational => Point.environment value axis) basePoint)
  have inverseDefined := expressions.inverse_defined point admitted.1 admitted.2
  have productDefined := Matrix.RationalFunctions.defined_mul environment matrix expressions.inverse
    matrixDefined inverseDefined
  have actionValue : Matrix.RationalFunctions.eval environment action =
      Matrix.RationalFunctions.eval environment (Matrix.mul matrix expressions.inverse) := by
    apply Matrix.ext
    · exact (identities.1.eval environment productDefined.1 actionDefined.1).symm
    · exact (identities.2.1.eval environment productDefined.2.1 actionDefined.2.1).symm
    · exact (identities.2.2.1.eval environment productDefined.2.2.1 actionDefined.2.2.1).symm
    · exact (identities.2.2.2.eval environment productDefined.2.2.2 actionDefined.2.2.2).symm
  have actionDerivative (direction : Fin 2) :
      Matrix.RationalFunctions.eval environment (Matrix.map (RationalFunction.derivative direction) action) =
        Matrix.RationalFunctions.eval environment
          (Matrix.map (RationalFunction.derivative direction) (Matrix.mul matrix expressions.inverse)) := by
    apply Matrix.ext
    · exact (identities.1.derivative_eval direction environment productDefined.1 actionDefined.1).symm
    · exact (identities.2.1.derivative_eval direction environment productDefined.2.1 actionDefined.2.1).symm
    · exact (identities.2.2.1.derivative_eval direction environment productDefined.2.2.1 actionDefined.2.2.1).symm
    · exact (identities.2.2.2.derivative_eval direction environment productDefined.2.2.2 actionDefined.2.2.2).symm
  have alongDefined : Matrix.RationalFunctions.Defined along (Point.environment argument) := by
    rewrite [alongOriginal]
    exact Matrix.RationalFunctions.defined_compose _ _ _ _ coordinatesDefined reading actionDefined
  have alongValue : Matrix.RationalFunctions.eval (Point.environment argument) along =
      Matrix.mul coframe data.inverse := by
    rewrite [alongOriginal]
    exact (Matrix.RationalFunctions.eval_compose _ _ _ _ coordinatesDefined reading actionDefined).trans
      (actionValue.trans ((Matrix.RationalFunctions.eval_mul environment matrix expressions.inverse
        matrixDefined inverseDefined).trans (congrArg (Matrix.mul coframe) data.inverse_eval)))
  have first : (base.x.derivative 0).eval (Point.environment argument) = velocity.x :=
    congrArg Point.x baseTangent
  have last : (base.y.derivative 0).eval (Point.environment argument) = velocity.y :=
    congrArg Point.y baseTangent
  have alongDerivative : Matrix.RationalFunctions.eval (Point.environment argument)
      (Matrix.map (RationalFunction.derivative 0) along) =
      Matrix.add (Matrix.mul variation data.inverse) (Matrix.mul coframe (values.along velocity)) := by
    rewrite [alongOriginal]
    have actual := Matrix.RationalFunctions.derivative_eval_compose
      action (Point.environment base)
      (Point.environment argument) environment coordinatesDefined reading actionDefined 0
    rewrite [Point.environment_zero, Point.environment_one, first, last,
      actionDerivative 0, actionDerivative 1,
      Matrix.RationalFunctions.derivative_eval_mul 0 environment matrix expressions.inverse
        matrixDefined inverseDefined,
      Matrix.RationalFunctions.derivative_eval_mul 1 environment matrix expressions.inverse
        matrixDefined inverseDefined,
      data.inverse_eval, ← values.original 0, ← values.original 1] at actual
    apply actual.trans
    apply Matrix.ext <;>
      dsimp only [variation, coframe, RationalMap.InverseDerivatives.Values.along,
        Matrix.add, Matrix.mul, Matrix.scalarScale] <;> ring1
  have recovered : transform data.inverse (transform data.jacobian field) = field := by
    rewrite [← Point.Vector.transform_mul, data.inverse_mul, Point.Vector.transform_identity]
    rfl
  have position := image.point time defined alongDefined
  rewrite [alongValue, fieldOriginal, Point.Vector.transform_mul, recovered] at position
  have tangent := image.tangent sourceDifferential imagePartials imageEquations time defined alongDefined
  rewrite [alongDerivative, alongValue, fieldOriginal, derivativeOriginal] at tangent
  have inverseJet := values.pullback_pushforward velocity field derivative
  have algebra :
      (let first := transform (Matrix.add (Matrix.mul variation data.inverse)
          (Matrix.mul coframe (values.along velocity))) (transform data.jacobian field)
       let last := transform (Matrix.mul coframe data.inverse)
          (data.pushforwardDerivative velocity field derivative)
       (⟨first.x + last.x, first.y + last.y⟩ : Point Rational)) =
      (let first := transform variation field
       let last := transform coframe derivative
       (⟨first.x + last.x, first.y + last.y⟩ : Point Rational)) := by
    calc
      _ = (let first := transform variation (transform data.inverse (transform data.jacobian field))
           let last := transform coframe
             (⟨(transform (values.along velocity) (transform data.jacobian field)).x +
                 (transform data.inverse (data.pushforwardDerivative velocity field derivative)).x,
               (transform (values.along velocity) (transform data.jacobian field)).y +
                 (transform data.inverse (data.pushforwardDerivative velocity field derivative)).y⟩ : Point Rational)
           (⟨first.x + last.x, first.y + last.y⟩ : Point Rational)) := by
        apply Point.ext <;> dsimp only [transform, Matrix.mul, Matrix.add] <;> ring1
      _ = _ := by rewrite [recovered, inverseJet]; rfl
  refine ⟨image.defined time defined alongDefined, ?_, ?_⟩
  · exact congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Pair Rational parameter)) position
  · have original := (imagePrepared.differential.tangent_readback time).trans
      (image.differential.tangent_readback time).symm
    exact (congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Pair Rational parameter)) original).trans
      (congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Pair Rational parameter))
        (tangent.trans algebra))

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.MatrixImage

end
