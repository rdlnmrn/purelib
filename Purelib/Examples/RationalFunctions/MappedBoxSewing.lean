module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
-- The retained sewing implementation reduces the original private source caches.

public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Sewing
import Purelib.Geometry.Plane.Metric.Connection.Scaled.Conformal
public import Purelib.Geometry.Plane.Metric.Curvature.Values
public import Purelib.Geometry.Plane.Metric.Connection.Scaled.Integral.Sewing
public import Purelib.Geometry.Plane.Metric.Connection.Transport.Boundary
public import Purelib.Geometry.Plane.Metric.Connection.Conformal.Square
public import Purelib.Geometry.Plane.Metric.Field.Conformal.AffineSquare
public import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
public import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Approximation.Gaussian.Arithmetic.Neg
public import Purelib.Geometry.Plane.Point.RationalMap.Curve
public import Purelib.Integration.Program.Gaussian.Rational
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Cast.Order
public import Purelib.Data.Vector.Basic
import Purelib.Data.List.Permutation
public import Purelib.Topology.Surface.Triangulation.Euler
import Purelib.RationalFunctions.Multivariate.Differential
public import Purelib.RationalFunctions.Curve.Differential
public import Purelib.RationalFunctions.Curve.Product
import Purelib.Polynomial.Dense.Gaussian.Components
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.RationalFunctions.Curve.Turning.Scale
import Purelib.RationalFunctions.Curve.Turning.Clearance
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.RationalFunctions.Curve.Canonical.Circle.Source
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
public import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Examples.RationalFunctions.CircleQuarterTurning
import Purelib.Tactic.Ring
import Purelib.Data.Gaussian.Norm.Sum.Bounds

/-!
# Two varying mapped boxes with a genuine nonzero common source

The maps (x/(1+x),y) and (1/2+x/(1+x),y) cover the two
halves of the original unit box. Both pull back the same original form
dY/(1+X). The shared original sides carry the independent nonzero
sources 2/3 and -2/3 with actual complementary parameters.
-/

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Constants (imaginaryUnit)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.List
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Examples.RationalFunctions.CircleQuarterTurning
  (prepared0 prepared1 prepared2 prepared3 reduction0 reduction1 reduction2 reduction3 original_crossings)
open Purelib.Polynomial.Ascending.Rational.Evaluation (scalarEval scalarEvalCoefficients)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.RationalMap
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Geometry.Rational.Box
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Integration
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Topology.Mesh.IndexedQuadrilaterals (IndexedQuadrilateral)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

section MetricConnection

open Purelib.Geometry.Plane.Metric.Field.Conformal
open Purelib.Geometry.Plane.Metric.Connection

/-- The actual original affine metric factor belongs to both retained charts. -/
public def metricScale := AffineSquare.factor 1 1

/-- The same original squared factor is the actual metric coefficient and determinant density. -/
@[expose] public def metricDensity := AffineSquare.coefficient 1 1

/-- The original varying target metric is the square-conformal field on both actual images. -/
@[expose] public def metric := AffineSquare.metric 1 1

/-- Retain the original first/second metric expressions once for both mapped cells. -/
@[expose] public def metricPartials := Metric.Field.Expressions.ofMetric metric

/-- Retain the actual Levi-Civita coefficient and derivative expressions once. -/
@[expose] public def connectionExpressions := Metric.Connection.Expressions.ofPartials metricPartials

/-- Retain the same original curvature expressions before scaling their genuine connection forms. -/
@[expose] public def curvatureExpressions := Metric.Curvature.Expressions.ofConnection connectionExpressions

/-- The original determinant density has its exact polynomial square factor with parameter one. -/
public theorem metricFactor : Metric.Field.DeterminantFactor metric 1 metricDensity :=
  .ofIdentity (by decide)
    (fun point _ => AffineSquare.coefficient_defined 1 1 point)
    (fun point admitted => Metric.Field.Conformal.coefficient_positive metricDensity point admitted)
    (by decide)

/-- Cache the same original scaled form, partial and curvature banks once. -/
@[expose] public def scaled := Scaled.ofCurvature curvatureExpressions metricFactor.factorization

/-- The actual positive first-coordinate factor admits the same original metric at the supplied point. -/
public theorem metric_admitted (point : Point Rational) (positive : 0 < 1 + point.x) : metric.Admitted point := by
  apply AffineSquare.admitted
  exact (show 1 + point.x = 1 + 1 * point.x by ring1) ▸ positive

/-- The original admitted target metric has the fourth power of its affine factor as determinant. -/
public theorem metric_determinant (point : Point Rational) (admitted : metric.Admitted point) :
    (metric.formAt point).determinant = (1 + point.x) ^ 4 := by
  have fact := metricFactor.eval point admitted
  change (metric.formAt point).determinant =
    (AffineSquare.coefficient 1 1).eval (Point.environment point) *
      (AffineSquare.coefficient 1 1).eval (Point.environment point) * 1 at fact
  rewrite [AffineSquare.coefficient_eval] at fact
  exact fact.trans (by ring1)

/-- Each original physical side point is genuinely admitted by the same varying target metric. -/
theorem side_metric_admitted (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) : metric.Admitted
      ⟨(((curves.get cell).get side).point time).re, (((curves.get cell).get side).point time).im⟩ := by
  apply metric_admitted
  rewrite [side_point cell side time lower upper]
  have image := image_contains cell
    ⟨((sourcePoints time).get side).x, ((sourcePoints time).get side).y⟩ (source_inside side time lower upper)
  have nonnegative := (shift_bounds cell).1.trans image.1
  exact (show (0 : Rational) < 1 + 0 by decide).trans_le
    (Arithmetic.add_le_add_direct (Basic.le_refl _) nonnegative)

/-- The same original conformal metric frame multiplies every physical vector by its actual positive density. -/
theorem metric_frame_vector (point : Point Rational) (admitted : metric.Admitted point)
    (data : Metric.Field.Differential metric point admitted)
    (frame : Metric.Gram.Frame data.form (metricFactor.parameterMap data) (⟨1, 0⟩ : Point Rational))
    (vector : Point Rational) :
    Point.Vector.transform frame.map.matrix vector =
      Point.Vector.scale (metricDensity.eval (Point.environment point)) vector := by
  rewrite [Metric.Field.DeterminantFactor.frame_matrix_conformal metricFactor data frame]
  apply Point.ext <;> dsimp only [Point.Vector.transform, Point.Vector.scale,
    metricDensity, Matrix.scalarScale, Matrix.identity] <;> ring1

/-- A Gaussian vector and its unit-parameter pair exclude zero together. -/
private theorem tangent_pair_nonzero (original : Canonical) (nonzero : original ≠ 0) :
    (⟨original.re, original.im⟩ : Pair Rational 1) ≠ 0 := by
  intro zero
  exact nonzero (Purelib.Data.Gaussian.Basic.ext (left := original) (right := 0)
    (congrArg Pair.re zero) (congrArg Pair.im zero))

/-- Positive scaling preserves the normalized direction of a nonzero retained pair. -/
private theorem scaled_normalized (value : Pair Rational 1) (nonzero : value ≠ 0)
    (density : Rational) (positive : 0 < density) :
    Turn.Direction.normalizedPair (Pair.scale density value) = Turn.Direction.normalizedPair value :=
  congrArg Turn.Direction.value (Turn.Direction.ofPair_scale density positive value nonzero)

/-- The same admitted original metric frame preserves the actual physical tangent ray at its original side point. -/
theorem metric_frame_tangent_direction (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1)
    (admitted : metric.Admitted
      ⟨(((curves.get cell).get side).point time).re, (((curves.get cell).get side).point time).im⟩)
    (data : Metric.Field.Differential metric _ admitted)
    (frame : Metric.Gram.Frame data.form (metricFactor.parameterMap data) (⟨1, 0⟩ : Point Rational)) :
    Turn.Direction.normalizedPair (⟨(Point.Vector.transform frame.map.matrix
        ⟨(((differentials.get cell).get side).tangent time).re,
          (((differentials.get cell).get side).tangent time).im⟩).x,
      (Point.Vector.transform frame.map.matrix
        ⟨(((differentials.get cell).get side).tangent time).re,
          (((differentials.get cell).get side).tangent time).im⟩).y⟩ : Pair Rational 1) =
      Turn.Direction.normalizedPair (((tangentPreparations.get cell).get side).position 1 time) := by
  rewrite [metric_frame_vector]
  have same : (⟨(((differentials.get cell).get side).tangent time).re,
      (((differentials.get cell).get side).tangent time).im⟩ : Pair Rational 1) =
      ((tangentPreparations.get cell).get side).position 1 time := by
    apply Pair.ext
    · exact (congrArg Canonical.re (tangent_curve_point cell side time)).symm
    · exact (congrArg Canonical.im (tangent_curve_point cell side time)).symm
  change Turn.Direction.normalizedPair (Pair.scale
    (metricDensity.eval (Point.environment _))
      (⟨(((differentials.get cell).get side).tangent time).re,
        (((differentials.get cell).get side).tangent time).im⟩ : Pair Rational 1)) = _
  let original := ((differentials.get cell).get side).tangent time
  let value : Pair Rational 1 := ⟨original.re, original.im⟩
  have originalNonzero : original ≠ 0 := fun zero =>
    tangent_curve_nonzero cell side time lower upper ((tangent_curve_point cell side time).trans zero)
  have nonzero : value ≠ 0 := tangent_pair_nonzero original originalNonzero
  let position : Point Rational := ⟨(((curves.get cell).get side).point time).re,
    (((curves.get cell).get side).point time).im⟩
  let density := metricDensity.eval (Point.environment position)
  have densityPositive : 0 < density := metricFactor.density_positive _ admitted
  have normalized : Turn.Direction.normalizedPair (Pair.scale density value) =
      Turn.Direction.normalizedPair value :=
    scaled_normalized value nonzero density densityPositive
  have originalNormalized : Turn.Direction.normalizedPair value =
      Turn.Direction.normalizedPair (((tangentPreparations.get cell).get side).position 1 time) :=
    congrArg Turn.Direction.normalizedPair same
  exact normalized.trans originalNormalized

/-- The original affine factor reads the actual nonsingular linear target denominator. -/
private theorem metric_scale_value (point : Point Rational) :
    metricScale.eval (Point.environment point) = 1 + point.x := by
  refine (AffineSquare.factor_eval 1 1 point).trans ?_
  ring1

/-- Both actual original affine coordinate partials retain their genuine coordinate indicator. -/
private theorem metric_scale_partial (point : Point Rational) (direction : Fin 2) :
    (metricScale.derivative direction).eval (Point.environment point) =
      if (0 : Fin 2) = direction then 1 else 0 := by
  refine (AffineSquare.factor_derivative 1 1 point direction).trans ?_
  ring1

/-- The original affine factor has genuine vanishing ordered second partials. -/
private theorem metric_scale_second (point : Point Rational) (outer inner : Fin 2) :
    ((metricScale.derivative inner).derivative outer).eval (Point.environment point) = 0 := by
  have zero : ∀ outer inner : Fin 2,
      ((metricScale.derivative inner).derivative outer).numerator.terms =
        (Sparse.constant 0 : Sparse Rational 2).terms := by decide
  change _ / _ = (0 : Rational)
  rewrite [Sparse.eval_eq_of_terms_eq (Point.environment point) (zero outer inner), Sparse.eval_constant]
  exact Fraction.Field.zero_mul_direct _

/-- The actual squared coefficient retains the genuine two-factor ordered second derivative. -/
private theorem metric_density_second (point : Point Rational) (outer inner : Fin 2) :
    ((metricDensity.derivative inner).derivative outer).eval (Point.environment point) =
      2 * (if (0 : Fin 2) = outer then 1 else 0) * (if (0 : Fin 2) = inner then 1 else 0) := by
  have original := RationalFunction.derivative_eval_second_mul outer inner (Point.environment point)
    metricScale metricScale (AffineSquare.factor_defined 1 1 point)
      (AffineSquare.factor_defined 1 1 point)
  exact original.trans (by
    rewrite [metric_scale_second point outer inner, metric_scale_partial point inner, metric_scale_partial point outer]
    ring1)

/-- The original target metric's Gaussian curvature is the reciprocal fourth power of its affine factor.

The result reads the supplied numeric metric, connection and curvature chain
at the same admitted point. Its conformal derivative identity and positive
affine factor determine the curvature without a selected square root.
-/
public theorem metric_gaussian {partials : Metric.Field.Expressions metric}
    {connection : Metric.Connection.Expressions metric partials} (point : Point Rational)
    (admitted : metric.Admitted point) (values : Metric.Curvature.Values connection point admitted)
    (positive : 0 < 1 + point.x) : values.curvature.gaussian = 1 / (1 + point.x) ^ 4 := by
  have actual := Conformal.gaussian_mul_cube values.curvature
  change values.curvature.gaussian * (metricDensity.eval (Point.environment point) *
      metricDensity.eval (Point.environment point) * metricDensity.eval (Point.environment point)) =
    (((metricDensity.derivative 0).eval (Point.environment point) *
        (metricDensity.derivative 0).eval (Point.environment point) +
      (metricDensity.derivative 1).eval (Point.environment point) *
        (metricDensity.derivative 1).eval (Point.environment point)) -
      metricDensity.eval (Point.environment point) *
        (((metricDensity.derivative 0).derivative 0).eval (Point.environment point) +
          ((metricDensity.derivative 1).derivative 1).eval (Point.environment point))) / 2 at actual
  rewrite [show metricDensity = AffineSquare.coefficient 1 1 from rfl,
    AffineSquare.coefficient_eval, AffineSquare.coefficient_derivative,
    AffineSquare.coefficient_derivative,
    show ((AffineSquare.coefficient 1 1).derivative 0).derivative 0 =
      (metricDensity.derivative 0).derivative 0 from rfl,
    show ((AffineSquare.coefficient 1 1).derivative 1).derivative 1 =
      (metricDensity.derivative 1).derivative 1 from rfl,
    metric_density_second point 0 0, metric_density_second point 1 1] at actual
  have normalized : values.curvature.gaussian * ((1 + point.x) ^ 2 *
      (1 + point.x) ^ 2 * (1 + point.x) ^ 2) = (1 + point.x) ^ 2 := by
    have half : (2 : Rational) * (2 : Rational)⁻¹ = 1 := by decide
    simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct] at actual
    calc
      _ = ((1 + 1 * point.x) * (1 + 1 * point.x)) *
          ((1 + 1 * point.x) * (1 + 1 * point.x)) *
          ((1 + 1 * point.x) * (1 + 1 * point.x)) * values.curvature.gaussian := by ring1
      _ = _ := by
        have scalar := actual
        change values.curvature.gaussian * ((1 + 1 * point.x) * (1 + 1 * point.x) *
          ((1 + 1 * point.x) * (1 + 1 * point.x)) * ((1 + 1 * point.x) * (1 + 1 * point.x))) = _ at scalar
        have rhs : ((2 * 1 * (1 + 1 * point.x) * 1) * (2 * 1 * (1 + 1 * point.x) * 1) +
            (2 * 1 * (1 + 1 * point.x) * 0) * (2 * 1 * (1 + 1 * point.x) * 0) -
            ((1 + 1 * point.x) * (1 + 1 * point.x)) * (2 * 1 * 1 + 2 * 0 * 0)) *
              (2 : Rational)⁻¹ = (1 + point.x) ^ 2 := by
          calc
            _ = (1 + point.x) ^ 2 * (2 * (2 : Rational)⁻¹) := by ring1
            _ = _ := by rewrite [half]; ring1
        exact (by ring1 : _ = values.curvature.gaussian * _).trans (scalar.trans rhs)
  have squareNonzero := (Arithmetic.pow_pos_direct positive 2).ne'
  have fourthNonzero := (Arithmetic.pow_pos_direct positive 4).ne'
  have unit : values.curvature.gaussian * (1 + point.x) ^ 4 = 1 := by
    apply Fraction.Field.mul_right_cancel_of_ne squareNonzero
    calc
      _ = values.curvature.gaussian * ((1 + point.x) ^ 2 *
          (1 + point.x) ^ 2 * (1 + point.x) ^ 2) := by ring1
      _ = (1 + point.x) ^ 2 := normalized
      _ = _ := by ring1
  apply Fraction.Field.mul_right_cancel_of_ne fourthNonzero
  exact unit.trans (Fraction.Field.div_mul_cancel_of_ne 1 _ fourthNonzero).symm

/-- The original square-conformal slope reads the true linear reciprocal and zero transverse slope. -/
private theorem metric_slope (point : Point Rational) (direction : Fin 2) (positive : 0 < 1 + point.x) :
    Conformal.slope metricDensity point direction =
      (if (0 : Fin 2) = direction then 1 else 0) / (1 + point.x) := by
  change Conformal.slope (RationalFunction.mul metricScale metricScale) point direction = _
  rewrite [Conformal.Square.slope metricScale point direction
    (AffineSquare.factor_defined 1 1 point)
    ((fun zero => positive.ne' ((metric_scale_value point).symm.trans zero))), metric_scale_partial, metric_scale_value]
  rfl

/-- The genuine original slope variation is the negative reciprocal square on matching coordinate axes. -/
private theorem metric_slope_variation (point : Point Rational) (outer inner : Fin 2)
    (positive : 0 < 1 + point.x) :
    Conformal.slopeVariation metricDensity point outer inner =
      -((if (0 : Fin 2) = outer then 1 else 0) * (if (0 : Fin 2) = inner then 1 else 0)) /
        ((1 + point.x) * (1 + point.x)) := by
  dsimp only [Conformal.slopeVariation]
  rewrite [metric_density_second,
    show metricDensity = AffineSquare.coefficient 1 1 from rfl,
    AffineSquare.coefficient_eval,
    AffineSquare.coefficient_derivative,
    AffineSquare.coefficient_derivative]
  have factorReadback : 1 + 1 * point.x = 1 + point.x := by ring1
  rewrite [factorReadback, Fraction.Field.inv_mul_direct]
  have cancel := Fraction.Field.mul_inv_cancel _ positive.ne'
  have scalar (d u v : Rational) (cancel : d * d⁻¹ = 1) :
      (2 * u * v * (d⁻¹ * d⁻¹) - (2 * d * v) * (2 * d * u) * (d⁻¹ * d⁻¹) * (d⁻¹ * d⁻¹)) / 2 =
        -(u * v) / (d * d) := by
    rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.inv_mul_direct]
    calc
      _ = u * v * (d⁻¹ * d⁻¹) * (2 * (2 : Rational)⁻¹) * (1 - 2 * (d * d⁻¹) * (d * d⁻¹)) := by ring1
      _ = -(u * v) * (d⁻¹ * d⁻¹) := by rewrite [cancel, show 2 * (2 : Rational)⁻¹ = 1 by decide]; ring1
      _ = _ := rfl
  exact scalar (1 + point.x) _ _ cancel

/-- The same retained scaled connection bank reads the actual simple target form at every original admitted point. -/
private theorem scaled_forms (point : Point Rational) (positive : 0 < 1 + point.x) (direction : Fin 2) :
    (scaled.forms.get direction).eval (Point.environment point) =
      (targetForms.get direction).eval (Point.environment point) := by
  let admitted := metric_admitted point positive
  let data := Metric.Field.Differential.ofPoint metricPartials point admitted
  let pointConnection := Metric.Connection.ofDifferential data
  let differential := Metric.Connection.Differential.ofConnection connectionExpressions data rfl pointConnection
  trans (differential.forms.get direction).c
  · exact Scaled.Conformal.forms (coefficient := metricDensity) differential scaled direction
  rewrite [Conformal.forms (coefficient := metricDensity) differential direction]
  change (if direction.val = 0 then
      (⟨Conformal.slope metricDensity point 0,
        Conformal.slope metricDensity point 1,
        -Conformal.slope metricDensity point 1,
        Conformal.slope metricDensity point 0⟩ : Matrix Rational)
    else ⟨Conformal.slope metricDensity point 1,
      -Conformal.slope metricDensity point 0,
      Conformal.slope metricDensity point 0,
      Conformal.slope metricDensity point 1⟩).c = _
  rewrite [metric_slope point 0 positive, metric_slope point 1 positive]
  have cases : direction = 0 ∨ direction = 1 := by
    have all : ∀ direction : Fin 2, direction = 0 ∨ direction = 1 := by decide
    exact all direction
  cases cases with
  | inl same =>
    cases same
    change -(0 / (1 + point.x)) = _
    rewrite [Fraction.Field.zero_div_direct]
    change -(0 : Rational) = (RationalFunction.constant 0 : RationalFunction 2).eval _
    rewrite [RationalFunction.eval_constant]
    decide
  | inr same =>
    cases same
    change 1 / (1 + point.x) = (targetForms.get 1).eval _
    change 1 / (1 + point.x) = (Sparse.constant 1 : Sparse Rational 2).eval _ / denominator.eval _
    rewrite [Sparse.eval_constant]
    dsimp only [denominator]
    rewrite [Sparse.eval_add, Sparse.eval_constant, Sparse.eval_atom]
    rfl

/-- The original scaled exterior coefficient reads the same genuine varying target curl. -/
private theorem scaled_exterior (point : Point Rational) (positive : 0 < 1 + point.x) :
    scaled.exteriorCoefficient.eval (Point.environment point) = targetCurl.eval (Point.environment point) := by
  let admitted := metric_admitted point positive
  let data := Metric.Field.Differential.ofPoint metricPartials point admitted
  let pointConnection := Metric.Connection.ofDifferential data
  let differential := Metric.Connection.Differential.ofConnection connectionExpressions data rfl pointConnection
  trans Conformal.slopeVariation metricDensity point 0 0 +
    Conformal.slopeVariation metricDensity point 1 1
  · exact Scaled.Conformal.exterior (coefficient := metricDensity) differential scaled
  rewrite [metric_slope_variation point 0 0 positive, metric_slope_variation point 1 1 positive,
    target_curl_value]
  have scalar (d : Rational) : -(1 * 1) / (d * d) + -(0 * 0) / (d * d) = -(1 / d ^ 2) := by
    simp only [Fraction.Field.div_eq_mul_inv_direct, pow_two]
    ring1
  exact scalar (1 + point.x)

/-- The same scaled exterior expression is minus actual Gaussian curvature times the original density. -/
public theorem original_curvature_density (point : Point Rational) (positive : 0 < 1 + point.x) :
    targetCurl.eval (Point.environment point) = -scaled.curvatureCoefficient.eval (Point.environment point) := by
  let admitted := metric_admitted point positive
  let data := Metric.Field.Differential.ofPoint metricPartials point admitted
  let pointConnection := Metric.Connection.ofDifferential data
  let differential := Metric.Connection.Differential.ofConnection connectionExpressions data rfl pointConnection
  let pointCurvature := Metric.Curvature.ofDifferential differential
  exact (scaled_exterior point positive).symm.trans (scaled.exterior_eval admitted.1.1 pointCurvature)

/-- Each actual physical side consumes the SAME original scaled connection forms and its original derivative cache. -/
public theorem scaled_admitted (cell : Fin 2) (side : Fin 4) :
    ((programs.get cell).get side).Admits
      (RationalForm.coefficient scaled.forms ((curves.get cell).get side) ((differentials.get cell).get side)) := by
  apply (physical_admitted cell side).congr
  intro time lower upper
  have inside := source_inside side time lower upper
  have actual := image_contains cell
    ⟨((sourcePoints time).get side).x, ((sourcePoints time).get side).y⟩ inside
  have positive : 0 < 1 + (((curves.get cell).get side).point time).re := by
    rewrite [side_point cell side time lower upper]
    exact Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1)
      ((shift_bounds cell).1.trans actual.1)
  exact (RationalForm.coefficient_eq_of_values_eq scaled.forms targetForms
    ((curves.get cell).get side) ((differentials.get cell).get side) time
      (scaled_forms _ positive)).symm

/-- The actual direction-0 scaled coefficient has the same finite quotient table as the retained simple form. -/
private theorem scaled_identity_0 :
    (targetForms.get 0).Identity (scaled.forms.get 0) := by
  rewrite [scaled.forms_eq, scaled.ratio_eq, curvatureExpressions.forms_eq]
  change (targetForms.get 0).Identity (RationalFunction.mul (RationalFunction.div metricDensity metric.xx)
    (connectionExpressions.coefficients.get 1).xx)
  rewrite [connectionExpressions.coefficients_eq 1]
  dsimp only [Metric.Connection.Expressions.raise]
  rewrite [connectionExpressions.inverse_eq, connectionExpressions.determinant_eq,
    connectionExpressions.lowered_eq 0, connectionExpressions.lowered_eq 1]
  dsimp only [Metric.Connection.Expressions.firstKind, Metric.Field.linearCombination,
    Metric.Field.inverseOfDeterminant]
  rewrite [metricPartials.first_eq 0, metricPartials.first_eq 1]
  decide +kernel

/-- The actual direction-1 scaled coefficient has the same finite quotient table as the retained simple form. -/
private theorem scaled_identity_1 :
    (targetForms.get 1).Identity (scaled.forms.get 1) := by
  rewrite [scaled.forms_eq, scaled.ratio_eq, curvatureExpressions.forms_eq]
  change (targetForms.get 1).Identity (RationalFunction.mul (RationalFunction.div metricDensity metric.xx)
    (connectionExpressions.coefficients.get 1).xy)
  rewrite [connectionExpressions.coefficients_eq 1]
  dsimp only [Metric.Connection.Expressions.raise]
  rewrite [connectionExpressions.inverse_eq, connectionExpressions.determinant_eq,
    connectionExpressions.lowered_eq 0, connectionExpressions.lowered_eq 1]
  dsimp only [Metric.Connection.Expressions.firstKind, Metric.Field.linearCombination,
    Metric.Field.inverseOfDeterminant]
  rewrite [metricPartials.first_eq 0, metricPartials.first_eq 1]
  decide +kernel

/-- Finite cross-product tables identify the retained simple forms with the original scaled connection bank. -/
public theorem scaled_identities (component : Fin 2) :
    (targetForms.get component).Identity (scaled.forms.get component) := by
  rcases cell_cases component with rfl | rfl
  · exact scaled_identity_0
  · exact scaled_identity_1

/-- The original cell integrand is the negative target curvature density times its signed map Jacobian. -/
@[expose] public def curvatureIntegrand (cell : Fin 2) (point : Canonical) : Rational :=
  -scaled.curvatureCoefficient.eval (Point.environment ((maps.get cell).eval ⟨point.re, point.im⟩)) *
    (expressions.get cell).determinant.eval (environment point)

/-- The original negative-curvature integrand reads the target affine factor and the same signed Jacobian. -/
public theorem curvature_integrand_value (cell : Fin 2) (point : Canonical) (inside : box.Contains point) :
    curvatureIntegrand cell point =
      -(1 / (1 + ((maps.get cell).eval ⟨point.re, point.im⟩).x) ^ 2) *
        (expressions.get cell).determinant.eval (Point.environment ⟨point.re, point.im⟩) := by
  have positive : 0 < 1 + ((maps.get cell).eval ⟨point.re, point.im⟩).x :=
    (by decide : (0 : Rational) < 1).trans_le
      ((show (1 : Rational) = 1 + 0 by decide).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl _)
          (map_image_nonnegative cell ⟨point.re, point.im⟩ inside)))
  change -scaled.curvatureCoefficient.eval (Point.environment ((maps.get cell).eval ⟨point.re, point.im⟩)) * _ = _
  rewrite [← original_curvature_density _ positive, target_curl_value]
  rfl

/-- Both original area programs retain their actual negative curvature density and signed Jacobian. -/
public theorem curvature_integrates (cell : Fin 2) : Family.Integrates (boundaries cell)
    (curvatureIntegrand cell) (Family.reciprocalCurlScale data)
    (areaPrograms.get cell) := by
  let admitted (point : Canonical) (inside : box.Contains point) :
      metric.Admitted ((maps.get cell).eval ⟨point.re, point.im⟩) :=
    metric_admitted _ (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1)
      ((shift_bounds cell).1.trans (image_contains cell point inside).1))
  exact Scaled.mapped_integrates scaled (expressions.get cell) scaled_identities
    (composed_original cell) (forms_original cell) (map_defined cell) (target_defined cell)
    targetPartials target_original (densities.get cell) targetCurl (partials_eq cell) (density_eq cell) rfl
    (boundaries cell) (bounds cell) (models cell) (areaPrograms.get cell) (vectorOfFn_apply _ cell) admitted
    (fun point inside => (admitted point inside).1.1)
    (fun point inside => Metric.Curvature.Values.ofExpressions connectionExpressions _ (admitted point inside))

/-- The two actual cells retain their same metric domain witnesses at every original mapped point. -/
public theorem curvatureAdmitted (cell : Fin 2) (point : Canonical) (inside : box.Contains point) :
    metric.Admitted ((maps.get cell).eval ⟨point.re, point.im⟩) :=
  metric_admitted _ (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1)
    ((shift_bounds cell).1.trans (image_contains cell point inside).1))

/-- The exact indexed source view keeps both original mapped area and four-side program banks. -/
public abbrev CurvatureSources := Scaled.Sources (fun _ : Fin 2 => scaled)
  (fun _ => box) horizontal vertical maps.get expressions.get boundaries
    (fun _ => Family.reciprocalCurlScale data) areaPrograms programs

/-- Genuine coefficient and metric constructors certify the already retained original local source bank.

The finite identities, original reciprocal models and independent side
admissions derive each curvature meaning. The proof-only constructor
readback preserves the exact old local comparison controllers and their
supplied area/boundary observations.
-/
public def curvatureSources : CurvatureSources :=
  Scaled.Sources.ofMapped
    (forms := fun _ => targetForms) (composed := composed.get) (pulled := forms.get)
    (sourcePartials := partials.get) (reciprocalParameters := parameters.get) (numerators := numerators.get)
    (parameter_original := parameter_eq) (numerator_original := numerator_eq)
    (scaled := fun _ : Fin 2 => scaled) (expressions := expressions.get)
    (identities := fun _ => scaled_identities) (composed_original := composed_original)
    (pulled_original := forms_original) (mapDefined := map_defined) (formDefined := target_defined)
    (targetPartials := fun _ => targetPartials) (target_original := fun _ => target_original)
    (sourceCurl := densities.get) (targetCurl := fun _ => targetCurl) (source_original := partials_eq)
    (sourceCurl_original := density_eq) (targetCurl_original := fun _ => rfl)
    (bounds := bounds) (models := models) (program_original := fun cell => vectorOfFn_apply _ cell)
    (metricAdmitted := curvatureAdmitted)
    (densityDefined := fun cell point inside => (curvatureAdmitted cell point inside).1.1)
    (values := fun cell point inside =>
      Metric.Curvature.Values.ofExpressions connectionExpressions _ (curvatureAdmitted cell point inside))
    (bottom := fun cell => side_admitted cell 0) (right := fun cell => side_admitted cell 1)
    (top := fun cell => side_admitted cell 2) (left := fun cell => side_admitted cell 3)
    (areaOutputs := areaOutputs) (sideOutputs := sideOutputs)
    (area_original := fun cell => vectorOfFn_apply _ cell) (side_original := side_output_original)
    localComparisons (by
      intro cell
      exact (Purelib.Data.Vector.DependentVector.ofFn_get _ cell).trans
        (Scaled.mapped_source_comparison_eq scaled (expressions.get cell) scaled_identities
          (composed_original cell) (forms_original cell) (map_defined cell) (target_defined cell)
          targetPartials target_original (densities.get cell) targetCurl (partials_eq cell) (density_eq cell) rfl
          (boundaries cell) (bounds cell) (models cell) (areaPrograms.get cell) (vectorOfFn_apply _ cell)
          (curvatureAdmitted cell) (fun point inside => (curvatureAdmitted cell point inside).1.1)
          (fun point inside => Metric.Curvature.Values.ofExpressions connectionExpressions _
            (curvatureAdmitted cell point inside)) (programs.get cell)
          (side_admitted cell 0) (side_admitted cell 1) (side_admitted cell 2) (side_admitted cell 3)
          (areaOutputs.get cell) (sideOutputs.get cell) (vectorOfFn_apply _ cell) (side_output_original cell)
          (mapped_integrates cell)).symm)

/-- The curvature view retains the original complete local comparison bank. -/
public theorem curvatureSources_bank : curvatureSources.bank = localComparisons := by
  apply Scaled.Sources.ofMapped_bank

/-- Original finite occurrence sewing for the SAME retained scaled connection derives its actual outer boundary output.

The two area outputs retain their negative Gaussian-curvature density
semantics. The independent original parent banks are adopted unchanged; the
nonzero common source cancels through the genuine opposite physical paths.
-/
@[expose] public def scaled_stokes : Equivalence.NamedEquivalent summed.area.name outerOutput.name :=
  Family.SourceComparison.sewn cells summed scaled.forms curves differentials scaled_admitted
    sideObservations side_observation_original outer pairs incidence opposite outerOutput outer_output_original

/-- The actual tangent preparation has zero ordinary source coefficient by its proved coordinate-table angular law. -/
private theorem tangent_ordinary_coefficient (cell : Fin 2) (side : Fin 4) (time : Rational) :
    ((tangentPreparations.get cell).get side).turningCoefficient 1 time = 0 := by
  dsimp only [RationalCurve.Turning.Prepared.turningCoefficient]
  rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1,
    show (1 : Rational) - 0 = 1 by decide]
  change (⟨1 * Turn.Differential.eta
    (⟨(((tangentCurves.get cell).get side).point time).re,
      (((tangentCurves.get cell).get side).point time).im⟩ : Pair Rational 1)
    ⟨(((tangentPreparations.get cell).get side).differential.tangent time).re,
      (((tangentPreparations.get cell).get side).differential.tangent time).im⟩, 0⟩ : Canonical) = 0
  rewrite [tangent_ordinary_eta]
  decide

/-- Read the same intrinsic source through the reusable original metric and curve-cache operation. -/
private def geodesicCoefficient (cell : Fin 2) (side : Fin 4) : Rational → Canonical :=
  Metric.Connection.Geodesic.curveCoefficient metricFactor connectionExpressions
    ((differentials.get cell).get side) ((tangentPreparations.get cell).get side)
    (tangentCurves_original cell side)

/-- The unchanged eight source programs admit their genuine geodesic coefficients through the shared source constructor.

The metric point and connection witnesses are the same original expression
readbacks used above. Their proof-only families establish the full shared
angular decomposition; the independently proved ordinary coefficient zero
is specialized afterward. No source program or derivative cache is rebuilt.
-/
private theorem geodesic_admitted (cell : Fin 2) (side : Fin 4) :
    ((programs.get cell).get side).Admits (geodesicCoefficient cell side) := by
  let admitted := side_metric_admitted cell side
  let data (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
    Metric.Field.Differential.ofPoint metricPartials
      ⟨(((curves.get cell).get side).point time).re, (((curves.get cell).get side).point time).im⟩
      (admitted time lower upper)
  let connections (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
    Metric.Connection.ofDifferential (data time lower upper)
  let derivatives (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
    Metric.Connection.Differential.ofConnection connectionExpressions (data time lower upper) rfl
      (connections time lower upper)
  exact Metric.Connection.Geodesic.Source.admitted_of_ordinary_zero
    (expressions := connectionExpressions)
    ((differentials.get cell).get side) ((tangentPreparations.get cell).get side)
    (tangentCurves_original cell side)
    { metricAdmitted := admitted
      data := data
      retained := fun _ _ _ => rfl
      connections := connections
      differentials := derivatives
      defined := curve_defined cell side
      nonzero := side_tangent_nonzero cell side }
    scaled ((programs.get cell).get side)
    (scaled_admitted cell side) (fun time _ _ => tangent_ordinary_coefficient cell side time)

/-- Retain one exact original ordinary-turn program for the independently proved axis-tangent zero coefficient. -/
@[expose] public def ordinaryProgram := constantProgram 0

/-- Read that same ordinary program's output once before all boundary occurrences and comparisons. -/
@[expose] public def ordinaryObservation := ordinaryProgram.output

/-- Each original tangent occurrence admits the same retained zero-ordinary program by its actual geometric law. -/
private theorem ordinary_admitted (occurrence : Fin 2 × Fin 4) : ordinaryProgram.Admits
    (((tangentPreparations.get occurrence.1).get occurrence.2).turningCoefficient 1) :=
  (constant_admitted 0).congr (fun time _ _ =>
    (tangent_ordinary_coefficient occurrence.1 occurrence.2 time).symm)

/-- Fold the same supplied ordinary observation at every retained original outer occurrence. -/
public def ordinaryOutput := Coherent.Additive.Sum.sumList (outer.map (fun _ => ordinaryObservation))

/-- The ordinary output preserves its exact original program word, including repeated occurrences. -/
private theorem ordinary_output_original : ordinaryOutput =
    RefinementProgram.outputSum (outer.map (fun _ => ordinaryProgram)) := rfl

/-- Retain the actual geometric fold of that same original ordinary word once for its finite zero reading. -/
private def ordinaryGeometric := RefinementProgram.geometricSum (outer.map (fun _ => ordinaryProgram))

/-- Every original finite ordinary sample is zero by genuine exact polynomial FTC at each occurrence. -/
private theorem ordinary_sample (stage : Nat) : ordinaryGeometric.sample stage = 0 := by
  rewrite [show ordinaryGeometric = RefinementProgram.geometricSum (outer.map (fun _ => ordinaryProgram)) from rfl,
    RefinementProgram.geometricSum_sample]
  change ((constantProgram 0).model stage).integralSample +
    (((constantProgram 0).model stage).integralSample +
      (((constantProgram 0).model stage).integralSample +
        (((constantProgram 0).model stage).integralSample +
          (((constantProgram 0).model stage).integralSample +
            (((constantProgram 0).model stage).integralSample + 0))))) = 0
  simp only [constant_sample, Basic.zero_add, -eq_self]
  rfl

/-- Actual finite zero samples identify the retained ordinary output without reconstructing its program or fold. -/
private def ordinary_output_zero : Equivalence.NamedEquivalent ordinaryOutput.name
    (CoherentNamed.Coherence.exact 0).name :=
  (RefinementProgram.outputSum_equivalent_geometricSum_ofObservations
    (fun _ : Fin 2 × Fin 4 => ordinaryProgram) (fun _ => ordinaryObservation) (fun _ => rfl)
    outer ordinaryOutput ordinaryGeometric ordinary_output_original rfl).trans
      ((Program.Comparison.geometricNamed_equivalent_of_samples_close ordinaryGeometric
        (Geometric.GeometricApproximation.exact 0) 0 (by decide) (by
          intro stage
          change Norm.Basic.normSq (ordinaryGeometric.sample stage - 0) ≤ _
          rewrite [ordinary_sample, Basic.sub_self, Norm.Basic.normSq_zero,
            quarterRadius_eq_mul_pow, Fraction.Field.zero_mul_direct]
          exact Basic.le_refl 0)).trans
        (Geometric.Coherent.Comparison.geometricExact_equivalent_exact 0))

/-- Read the same original physical curve at one bounded outer occurrence without unfolding its vector producer. -/
@[expose] public def boundaryCurve (occurrence : Fin 2 × Fin 4) : RationalCurve :=
  (curves.get occurrence.1).get occurrence.2

/-- Read the supplied original physical derivative cache with its same occurrence curve as index. -/
public def boundaryDifferential (occurrence : Fin 2 × Fin 4) : (boundaryCurve occurrence).Differential :=
  (differentials.get occurrence.1).get occurrence.2

/-- Read the same original tangent-curve owner at the bounded occurrence. -/
private def boundaryTangentCurve (occurrence : Fin 2 × Fin 4) : RationalCurve :=
  (tangentCurves.get occurrence.1).get occurrence.2

/-- Read the retained tangent preparation and its original acceleration differential. -/
private def boundaryTangentPreparation (occurrence : Fin 2 × Fin 4) :
    RationalCurve.Turning.Prepared (boundaryTangentCurve occurrence) 0 1 :=
  (tangentPreparations.get occurrence.1).get occurrence.2

/-- The three-word source result keeps all supplied whole output objects as exact cache readbacks. -/
public abbrev BoundarySources :=
  { retained : RefinementProgram.OutputSumAddition (Family.SourceComparison.occurrenceProgram programs)
      (fun _ : Fin 2 × Fin 4 => ordinaryProgram) (Family.SourceComparison.occurrenceProgram programs) outer //
    retained.first = outerOutput ∧ retained.second = ordinaryOutput ∧ retained.third = outerOutput }

/-- Genuine curve/metric differentials and independent admissions construct the original three-word source result.

The same six retained outer occurrences are used for the geodesic, ordinary
and connection words. All eight side observation caches and the supplied
three whole folds are adopted. The pointwise metric witnesses occur only in
erased correctness fields, never in a source or output producer.
-/
public def boundarySources : BoundarySources :=
  let domains (occurrence : Fin 2 × Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      (Metric.Field.conformal metricDensity).Admitted
        ⟨((boundaryCurve occurrence).point time).re, ((boundaryCurve occurrence).point time).im⟩ :=
    side_metric_admitted occurrence.1 occurrence.2 time lower upper
  let data (occurrence : Fin 2 × Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      Metric.Field.Differential (Metric.Field.conformal metricDensity)
        ⟨((boundaryCurve occurrence).point time).re, ((boundaryCurve occurrence).point time).im⟩
        (domains occurrence time lower upper) :=
    Metric.Field.Differential.ofPoint metricPartials
      ⟨((boundaryCurve occurrence).point time).re, ((boundaryCurve occurrence).point time).im⟩
      (domains occurrence time lower upper)
  let retained (occurrence : Fin 2 × Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      (data occurrence time lower upper).expressions = metricPartials := rfl
  let connections (occurrence : Fin 2 × Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
    Metric.Connection.ofDifferential (data occurrence time lower upper)
  let derivatives (occurrence : Fin 2 × Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
    Metric.Connection.Differential.ofConnection connectionExpressions (data occurrence time lower upper) rfl
      (connections occurrence time lower upper)
  let actualProgram := Family.SourceComparison.occurrenceProgram programs
  let actualObservation := fun occurrence : Fin 2 × Fin 4 =>
    (sideObservations.get occurrence.1).get occurrence.2
  let original := fun occurrence : Fin 2 × Fin 4 => side_observation_original occurrence.1 occurrence.2
  Metric.Connection.Geodesic.Source.sum
    (coefficient := metricDensity) (partials := metricPartials) (expressions := connectionExpressions)
    (curvature := curvatureExpressions) (factor := metricFactor)
    boundaryCurve boundaryTangentCurve boundaryDifferential boundaryTangentPreparation
    (fun occurrence => tangentCurves_original occurrence.1 occurrence.2)
    domains data retained connections derivatives
    (fun occurrence => curve_defined occurrence.1 occurrence.2)
    (fun occurrence => side_tangent_nonzero occurrence.1 occurrence.2) scaled
    actualProgram (fun _ => ordinaryProgram) actualProgram
    (fun occurrence => geodesic_admitted occurrence.1 occurrence.2) ordinary_admitted
    (fun occurrence => scaled_admitted occurrence.1 occurrence.2)
    actualObservation (fun _ => ordinaryObservation) actualObservation original (fun _ => rfl) original
    outer outerOutput ordinaryOutput outerOutput outer_output_original ordinary_output_original outer_output_original

/-- Retain the actual positive-curvature source as the signed original negative-curvature area observation. -/
@[expose] public def curvatureOutput := CoherentNamed.neg summed.area

/-- Retain the actual curvature and outer geodesic observations before adjoining the original corner source. -/
public def curvatureBoundaryOutput := CoherentNamed.add curvatureOutput outerOutput

/-- Retain the actual three-term curvature, geodesic boundary and corner source assembly once. -/
@[expose] public def gaussBonnetOutput := CoherentNamed.add curvatureBoundaryOutput cornerKernelOutput

/-- Retain the ordinary-tangent plus original corner observation as the general common-frame assembly target. -/
public def ordinaryCornerOutput := CoherentNamed.add ordinaryOutput cornerKernelOutput

/-- Genuine local Stokes, physical reverse incidence and source admissions derive the shared common-frame assembly.

The full ordinary word remains until its independently established actual
zero reading is consumed. The original area, side, metric, tangent,
acceleration, program and output parents all remain unchanged.
-/
private def common_frame_assembly : Equivalence.NamedEquivalent gaussBonnetOutput.name ordinaryCornerOutput.name :=
  Scaled.Sources.assemble curvatureSources cells summed
    scaled.forms curves differentials scaled_admitted
    sideObservations side_observation_original outer pairs incidence opposite boundarySources.val
    curvatureOutput cornerKernelOutput
    gaussBonnetOutput ordinaryCornerOutput rfl
    (congrArg (fun output => CoherentNamed.add (CoherentNamed.add curvatureOutput output) cornerKernelOutput)
      boundarySources.property.1.symm)
    (congrArg (fun output => CoherentNamed.add output cornerKernelOutput) boundarySources.property.2.1.symm)

/-- The identity-frame source adopter retains both physical folds and the actual zero-angular occurrence fold. -/
private def identityFrameBank (word : List (Fin 2 × Fin 4)) (physical angular : CoherentNamed)
    (physicalOriginal : physical =
      RefinementProgram.outputSum (word.map (Family.SourceComparison.occurrenceProgram programs)))
    (angularOriginal : angular = RefinementProgram.outputSum (word.map (fun _ => ordinaryProgram))) :
    { retained : RefinementProgram.OutputSumAddition (Family.SourceComparison.occurrenceProgram programs)
        (Family.SourceComparison.occurrenceProgram programs) (fun _ => ordinaryProgram) word //
      retained.first = physical ∧ retained.second = physical ∧ retained.third = angular } := by
  let actual := Family.SourceComparison.occurrenceProgram programs
  let observations := fun occurrence : Fin 2 × Fin 4 =>
    (sideObservations.get occurrence.1).get occurrence.2
  have original : ∀ occurrence, observations occurrence = (actual occurrence).output :=
    fun occurrence => side_observation_original occurrence.1 occurrence.2
  have admitted : ∀ occurrence, (actual occurrence).Admits
      (RationalForm.coefficient scaled.forms (boundaryCurve occurrence) (boundaryDifferential occurrence)) :=
    fun occurrence => scaled_admitted occurrence.1 occurrence.2
  have localComparison (occurrence : Fin 2 × Fin 4) : Equivalence.NamedEquivalent
      (observations occurrence).name (CoherentNamed.add (observations occurrence) ordinaryObservation).name :=
    (admitted occurrence).add_output_equivalent_ofOutputs (admitted occurrence) (constant_admitted 0)
      (fun time _ _ => (Basic.add_zero _).symm)
      (observations occurrence) (observations occurrence) ordinaryObservation
      (original occurrence) (original occurrence) rfl
  let retained := RefinementProgram.outputSum_add_ofObservations actual actual (fun _ => ordinaryProgram)
    observations observations (fun _ => ordinaryObservation) original original (fun _ => rfl)
    word (fun occurrence _ => localComparison occurrence)
  exact ⟨retained.ofOutputs physical physical angular physicalOriginal physicalOriginal angularOriginal,
    RefinementProgram.OutputSumAddition.ofOutputs_outputs retained physical physical angular
      physicalOriginal physicalOriginal angularOriginal⟩

/-- The full eight original identity-transition occurrences retain their actual angular observations once. -/
public def fullAngularOutput := Coherent.Additive.Sum.sumList
  ((Family.SourceComparison.occurrences cells [0, 1]).map (fun _ => ordinaryObservation))

/-- The actual full side fold is the same source inventory already retained by local Stokes. -/
private theorem full_output_original : summed.sides = RefinementProgram.outputSum
    ((Family.SourceComparison.occurrences cells [0, 1]).map
      (Family.SourceComparison.occurrenceProgram programs)) :=
  summed.sides_eq.trans (congrArg RefinementProgram.outputSum
    (Family.SourceComparison.occurrences_programs cells programs [0, 1])).symm

/-- Retain the full original chart/common/zero-angular folds through genuine local source admissions. -/
public def fullFrameBank := identityFrameBank (Family.SourceComparison.occurrences cells [0, 1])
  summed.sides fullAngularOutput full_output_original rfl

/-- Retain the same physical outer fold and the six actual identity-transition angular occurrences. -/
public def outerFrameBank := identityFrameBank outer outerOutput ordinaryOutput
  outer_output_original ordinary_output_original

/-- The general frame target retains its signed outer-minus-full angular inventory explicitly. -/
@[expose] public def frameTarget := CoherentNamed.add ordinaryCornerOutput
  (CoherentNamed.add outerFrameBank.val.third (CoherentNamed.neg fullFrameBank.val.third))

/-- The same mapped cells instantiate frame sewing with actual source admissions and original physical incidence.

This is the identity-frame specialization of the general signed-charge law.
The genuinely varying-frame nonzero seam is checked separately; no varying
frame-area Stokes comparison is inferred from this specialization.
-/
public def frame_assembly : Equivalence.NamedEquivalent gaussBonnetOutput.name frameTarget.name :=
  Scaled.Sources.assemble_frame curvatureSources cells summed
    (fun _ => scaled.forms) boundaryCurve boundaryDifferential
    (fun occurrence => curve_defined occurrence.1 occurrence.2)
    (fun occurrence => scaled_admitted occurrence.1 occurrence.2)
    (fun occurrence => (sideObservations.get occurrence.1).get occurrence.2)
    (fun occurrence => side_observation_original occurrence.1 occurrence.2)
    outer pairs incidence (by
      intro pair member
      have actual := opposite pair member
      exact ⟨actual.1, rfl, actual.2⟩)
    fullFrameBank.val outerFrameBank.val boundarySources.val
    curvatureOutput cornerKernelOutput gaussBonnetOutput frameTarget rfl
    (congrArg (fun output => CoherentNamed.add (CoherentNamed.add curvatureOutput output) cornerKernelOutput)
      boundarySources.property.1.symm)
    (congrArg (fun output => CoherentNamed.add (CoherentNamed.add output cornerKernelOutput)
      (CoherentNamed.add outerFrameBank.val.third (CoherentNamed.neg fullFrameBank.val.third)))
        boundarySources.property.2.1.symm)

/-- Actual local Stokes, covariant boundary admissions and independent corner source FTC derive the original period.

The signed curvature observation is the negation of the same original area
output already integrating minus Gaussian curvature times density. The
unchanged outer programs genuinely admit their covariant geodesic sources.
Finite source arithmetic cancels those two actual observations, leaving the
same original corner source and its independently proved twelve-program
period comparison. No curvature/boundary balance is assumed.
-/
def gauss_bonnet_source : Equivalence.NamedEquivalent gaussBonnetOutput.name realCornerOutput.name :=
  common_frame_assembly.trans
    ((Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects ordinaryOutput
      (CoherentNamed.Coherence.exact 0) cornerKernelOutput cornerKernelOutput
      ordinary_output_zero (Equivalence.NamedEquivalent.refl _)).trans
        ((Arithmetic.Add.coherentAdd_zero_left cornerKernelOutput).trans corner_source_period))

/-- The same source assembly has the period coefficient independently counted by original Euler incidence. -/
def gauss_bonnet_euler : Equivalence.NamedEquivalent gaussBonnetOutput.name
    (Multiple.intMultiple triangleOwner.eulerCharacteristic realCornerOutput).name := by
  have one : Equivalence.NamedEquivalent realCornerOutput.name
      (Multiple.intMultiple (1 : Int) realCornerOutput).name :=
    (Arithmetic.Add.coherentAdd_zero_right realCornerOutput).symm
  exact gauss_bonnet_source.trans (triangle_euler.symm ▸ one)

section PhysicalTransport

open Metric.Connection.Transport
open Purelib.Polynomial.Ascending.Rational

/-- Read the same supplied side differential at its actual retained horizontal-restriction curve index. -/
public def transportDifferential (cell : Fin 2) (side : Fin 4) :
    ((sideCurves.get cell).get side).curve.Differential :=
  ((differentials.get cell).get side).cast (curves_original cell side)

/-- Cache the eight actual normalized physical connection quotient tables once. -/
private def transportExpressions : VectorData (VectorData RationalPolynomial 4) 2 := vectorOfFn fun cell =>
  vectorOfFn fun side => Step.angularExpression metricScale ((sideMaps.get cell).get side)

/-- Every stored normalized expression retains its original metric and side-map construction. -/
private theorem transport_expressions_original (cell : Fin 2) (side : Fin 4) :
    (transportExpressions.get cell).get side = Step.angularExpression metricScale ((sideMaps.get cell).get side) := by
  rewrite [show transportExpressions.get cell = _ from vectorOfFn_apply _ cell]
  exact vectorOfFn_apply _ side

/-- The original side-map point has the same true full-unit positive metric-scale domain. -/
private theorem transport_domain (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) : Step.Domain metricScale ((sideMaps.get cell).get side) time := by
  have mapDomain := side_defined cell side time lower upper
  refine ⟨mapDomain, AffineSquare.factor_defined 1 1 _, ?_⟩
  rewrite [metric_scale_value]
  have point := ((sideCurves.get cell).get side).point time mapDomain
  have same := (congrArg Canonical.re ((congrArg (fun curve : RationalCurve => curve.point time)
    (curves_original cell side)).trans point)).symm
  change (((sideMaps.get cell).get side).eval ⟨time, 0⟩).x = _ at same
  rewrite [same, side_point cell side time lower upper]
  have inside := image_contains cell _ (source_inside side time lower upper)
  exact Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) ((shift_bounds cell).1.trans inside.1)

/-- The true side coefficients retain both nonzero shared signs and the two exterior vertical values. -/
private def transportFactors : VectorData (VectorData Rational 4) 2 :=
  .cons (.cons 0 (.cons (2 / 3) (.cons 0 (.cons (-1) .nil))))
    (.cons (.cons 0 (.cons (1 / 2) (.cons 0 (.cons (-2 / 3) .nil)))) .nil)

/-- The displayed finite tables read the actual original cubic denominators without changing their owners. -/
private def transportDenominatorTables : VectorData (VectorData (List Rational) 4) 2 :=
  .cons
    (.cons [1, 4, 5, 2] (.cons [12] (.cons [12, -20, 11, -2] (.cons [1] .nil))))
    (.cons (.cons [3 / 2, 11 / 2, 13 / 2, 5 / 2]
      (.cons [16] (.cons [16, -26, 14, -5 / 2] (.cons [3 / 2] .nil)))) .nil)

/-- The genuine raw denominator retains its original signed coefficient table on each oriented side. -/
private theorem transport_denominator_coefficients (cell : Fin 2) (side : Fin 4) :
    ((transportExpressions.get cell).get side).denominator.coefficients =
      ((transportDenominatorTables.get cell).get side) := by
  rcases cell_cases cell with rfl | rfl <;> rcases side_cases side with rfl | rfl | rfl | rfl <;> decide +kernel

/-- The original normalized numerator tables retain their actual zero, increasing and descending entries. -/
private theorem transport_numerator_coefficients (cell : Fin 2) (side : Fin 4) :
    ((transportExpressions.get cell).get side).numerator.coefficients =
      ((.cons [] (.cons [8] (.cons [] (.cons [-1] .nil)))) : VectorData (List Rational) 4).get side := by
  rcases cell_cases cell with rfl | rfl <;> rcases side_cases side with rfl | rfl | rfl | rfl <;> decide +kernel

/-- Actual original numerator tables are coefficientwise proportional to their same retained denominator tables. -/
private theorem transport_proportional (cell : Fin 2) (side : Fin 4) :
    Coefficientwise.CoefficientwiseEqual ((transportExpressions.get cell).get side).numerator
      (Basic.scale ((transportFactors.get cell).get side)
        ((transportExpressions.get cell).get side).denominator) := by
  intro degree
  rewrite [Basic.coefficient_scale]
  change Basic.coefficientCoefficients _ degree =
    _ * Basic.coefficientCoefficients _ degree
  rewrite [transport_numerator_coefficients, transport_denominator_coefficients]
  rcases cell_cases cell with rfl | rfl <;> rcases side_cases side with rfl | rfl | rfl | rfl
  all_goals
    cases degree with
    | zero => decide
    | succ degree =>
      first
      | exact (Fraction.Field.zero_mul_direct _).symm
      | exact (Fraction.Field.mul_zero_direct _).symm

/-- The original source-side abscissae have these exact finite affine coefficient tables. -/
private def transportAbscissae : VectorData Basic.CoefficientPolynomial 4 :=
  .cons ⟨[0, 1]⟩ (.cons (Basic.constant 1) (.cons ⟨[1, -1]⟩ (.cons (Basic.constant 0) .nil)))

/-- Each actual affine abscissa reads the same original source point's first coordinate. -/
private theorem transport_abscissa_value (side : Fin 4) (time : Rational) :
    scalarEval time (transportAbscissae.get side) = ((sourcePoints time).get side).x := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;>
    dsimp only [transportAbscissae, VectorData.get, Basic.constant, sourcePoints,
      scalarEval, Evaluation.scalarEvalCoefficients] <;> ring1

/-- The retained raw denominator factors through the actual source-side abscissa polynomial. -/
private def transportDenominatorFormula (cell : Fin 2) (side : Fin 4) : Basic.CoefficientPolynomial :=
  Basic.mul (Basic.pow (Basic.add (Basic.constant 1) (transportAbscissae.get side)) 2)
    (Basic.add (Basic.constant (1 + shift cell))
      (Basic.scale (2 + shift cell) (transportAbscissae.get side)))

attribute [local irreducible] transportExpressions in
/-- Exact original coefficient tables prove the actual raw denominator factorization. -/
private theorem transport_denominator_formula (cell : Fin 2) (side : Fin 4) :
    ((transportExpressions.get cell).get side).denominator.coefficients =
      (transportDenominatorFormula cell side).coefficients := by
  refine (transport_denominator_coefficients cell side).trans ?_
  rcases cell_cases cell with rfl | rfl <;> rcases side_cases side with rfl | rfl | rfl | rfl <;> decide

/-- Finite Horner readback identifies the actual quotient denominator at the same original oriented side parameter. -/
private theorem transport_denominator_value (cell : Fin 2) (side : Fin 4) (time : Rational) :
    scalarEval time ((transportExpressions.get cell).get side).denominator =
      (1 + ((sourcePoints time).get side).x) ^ 2 *
        ((1 + shift cell) + (2 + shift cell) * ((sourcePoints time).get side).x) := by
  have same := congrArg (Evaluation.scalarEvalCoefficients time) (transport_denominator_formula cell side)
  change scalarEval time ((transportExpressions.get cell).get side).denominator =
    scalarEval time (transportDenominatorFormula cell side) at same
  rewrite [same]
  dsimp only [transportDenominatorFormula]
  rewrite [Evaluation.scalarEval_mul, Evaluation.scalarEval_pow, Evaluation.scalarEval_add,
    Evaluation.scalarEval_constant, transport_abscissa_value, Evaluation.scalarEval_add,
    Evaluation.scalarEval_constant, Evaluation.scalarEval_scale, transport_abscissa_value]
  rfl

/-- The actual raw denominator has a positive whole-unit floor, including the descending signed-coefficient sides. -/
private theorem transport_denominator_bounds (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    1 ≤ scalarEval time ((transportExpressions.get cell).get side).denominator ∧
      scalarEval time ((transportExpressions.get cell).get side).denominator ≤ 16 := by
  have inside := source_inside side time lower upper
  have first : 1 ≤ 1 + ((sourcePoints time).get side).x :=
    (show (1 : Rational) = 1 + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) inside.1)
  have last : 1 + ((sourcePoints time).get side).x ≤ 2 :=
    (Arithmetic.add_le_add_direct (Basic.le_refl _) inside.2.1).trans_eq (by decide)
  have factorLower : 1 ≤ (1 + shift cell) + (2 + shift cell) * ((sourcePoints time).get side).x := by
    have positive := Arithmetic.mul_nonneg_direct
      ((Arithmetic.add_le_add_direct (by decide : (0 : Rational) ≤ 2) (shift_bounds cell).1)) inside.1
    exact (show (1 : Rational) = (1 + 0) + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (Basic.le_refl _) (shift_bounds cell).1) positive)
  have factorUpper : (1 + shift cell) + (2 + shift cell) * ((sourcePoints time).get side).x ≤ 4 := by
    have product := Arithmetic.mul_le_mul_direct
      (Arithmetic.add_le_add_direct (Basic.le_refl (2 : Rational)) (shift_bounds cell).2)
      inside.2.1 inside.1 (by decide : (0 : Rational) ≤ 2 + 1 / 2)
    exact (Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct (Basic.le_refl _) (shift_bounds cell).2) product).trans_eq (by decide)
  rewrite [transport_denominator_value]
  have squares := Arithmetic.pow_le_pow_direct (show (0 : Rational) ≤ 1 by decide) first 2
  have squareUpper := Arithmetic.pow_le_pow_direct ((by decide : (0 : Rational) ≤ 1).trans first) last 2
  constructor
  · exact (show (1 : Rational) = 1 ^ 2 * 1 by decide).trans_le
      (Arithmetic.mul_le_mul_direct squares factorLower (by decide)
        (Arithmetic.pow_nonneg_direct ((by decide : (0 : Rational) ≤ 1).trans first) 2))
  · exact (Arithmetic.mul_le_mul_direct squareUpper factorUpper
      ((by decide : (0 : Rational) ≤ 1).trans factorLower)
      (by decide : (0 : Rational) ≤ 4)).trans_eq (by decide)

/-- The original denominator's actual Gaussian quadrance has the genuine uniform squared bounds one and 256. -/
private theorem transport_denominator_quadrance (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    1 ≤ (GaussianEvaluation.eval ((transportExpressions.get cell).get side).denominator ⟨time, 0⟩).normSq ∧
      (GaussianEvaluation.eval ((transportExpressions.get cell).get side).denominator ⟨time, 0⟩).normSq ≤ 256 := by
  have bounds := transport_denominator_bounds cell side time lower upper
  have reading := GaussianEvaluation.eval_scalar time ((transportExpressions.get cell).get side).denominator
  change GaussianEvaluation.eval _ (⟨time, 0⟩ : Canonical) = _ at reading
  change GaussianEvaluation.eval _ (⟨time, 0⟩ : Canonical) =
    (⟨scalarEval time ((transportExpressions.get cell).get side).denominator, 0⟩ : Canonical) at reading
  rewrite [reading]
  have same : (⟨scalarEval time ((transportExpressions.get cell).get side).denominator, 0⟩ : Canonical).normSq =
      (scalarEval time ((transportExpressions.get cell).get side).denominator) ^ 2 := by
    change _ * _ + 0 * (0 : Rational) = _
    ring1
  rewrite [same]
  have oneNonnegative : (0 : Rational) ≤ 1 := by decide
  have upperSquare : (16 : Rational) ^ 2 = 256 := by
    change ((16 : Nat) : Rational) ^ 2 = ((256 : Nat) : Rational)
    rewrite [Fraction.Cast.natCast_eq_fromInt 16, Fraction.Cast.natCast_eq_fromInt 256]
    decide
  exact ⟨(show (1 : Rational) = 1 ^ 2 by decide).trans_le
      (Arithmetic.pow_le_pow_direct oneNonnegative bounds.1 2),
    (Arithmetic.pow_le_pow_direct (oneNonnegative.trans bounds.1) bounds.2 2).trans_eq upperSquare⟩

/-- Genuine raw-table bounds derive zero physical secant and actual value payments for every retained side. -/
private theorem transport_unit_bounds (cell : Fin 2) (side : Fin 4) :
    Word.UnitBounds metricScale ((sideMaps.get cell).get side) ((transportExpressions.get cell).get side)
      1 0 (((transportFactors.get cell).get side) ^ 2 * 256) := by
  have positive : (0 : Rational) < 1 := by decide
  have nonnegative : (0 : Rational) ≤ 256 := Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 256) (by decide)
  exact Word.unitBounds_proportional_of_denominator metricScale ((sideMaps.get cell).get side)
    ((transportExpressions.get cell).get side) ((transportFactors.get cell).get side) 1 256
    (transport_proportional cell side) positive nonnegative (transport_domain cell side)
    (transport_denominator_quadrance cell side)

/-- The same original casted differential reads the physical normalized connection coefficient. -/
private theorem transport_coefficient (cell : Fin 2) (side : Fin 4) (time : Rational) :
    (⟨Conformal.Square.curveAngular metricScale (transportDifferential cell side) time, 0⟩ : Canonical) =
      physicalCoefficient cell side time := by
  rewrite [physical_value]
  dsimp only [transportDifferential, Conformal.Square.curveAngular, Conformal.Square.angular]
  rewrite [RationalCurve.Differential.cast_tangent]
  have point := congrArg (fun curve : RationalCurve => curve.point time) (curves_original cell side)
  rewrite [← point, metric_scale_partial _ 0, metric_scale_partial _ 1, metric_scale_value]
  change (⟨(1 * _ - 0 * _) / (1 + _), 0⟩ : Canonical) = _
  rewrite [Fraction.Field.one_mul, Fraction.Field.zero_mul_direct]
  have scalar (value : Rational) : value - 0 = value := by ring1
  rewrite [scalar]
  rfl

/-- The actual independent whole-side quotient is the same physical connection source on its original unit domain. -/
public theorem transport_source_value (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((sourceExpressions.get cell).get side).eval ⟨time, 0⟩ =
      (⟨Conformal.Square.curveAngular metricScale (transportDifferential cell side) time, 0⟩ : Canonical) :=
  ((source_physical cell side time lower upper).trans
    (physical_eq_boundary cell side time lower upper).symm).trans
      (transport_coefficient cell side time).symm

/-- The same independent source expression retains its true whole-unit denominator domain. -/
public theorem transport_source_defined (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((sourceExpressions.get cell).get side).Defined ⟨time, 0⟩ := by
  have bounded := (source_bounds cell side).2.2 time lower upper
  have positive := (by decide : (0 : Rational) < 1).trans_le bounded.1
  apply ((sourceExpressions.get cell).get side).defined_scalar
  exact positive.ne'

/-- Materialize one original starting step per existing physical side, adopting each supplied quotient differential. -/
private def transportValues : DependentVector (fun cell => DependentVector (fun side =>
    Word.At metricScale ((sideCurves.get cell).get side) (transportDifferential cell side)
      Partition.Uniform.Grid.unitInterval)) :=
  .ofFn fun cell => .ofFn fun side => Step.Values.ofPath metricScale ((sideCurves.get cell).get side)
    (transportDifferential cell side) Partition.Uniform.Grid.unitInterval.start

/-- Keep the actual original one-occurrence seed bank for each retained physical side. -/
private def transportSeeds : DependentVector (fun cell => DependentVector (fun side =>
    Word.Bank metricScale ((sideCurves.get cell).get side) (transportDifferential cell side))) :=
  .ofFn fun cell => .ofFn fun side => Word.Bank.ofUnit ((transportValues.get cell).get side)

/-- The seed readback preserves its exact original starting-step cache. -/
private theorem transport_seed_original (cell : Fin 2) (side : Fin 4) :
    (transportSeeds.get cell).get side = Word.Bank.ofUnit ((transportValues.get cell).get side) := by
  dsimp only [transportSeeds]
  rewrite [DependentVector.ofFn_get]
  exact DependentVector.ofFn_get _ side

/-- Refine each actual original seed once, sharing its original left step and computing its actual midpoint once. -/
public def transportBanks : DependentVector (fun cell => DependentVector (fun side =>
    Word.Bank metricScale ((sideCurves.get cell).get side) (transportDifferential cell side))) :=
  .ofFn fun cell => .ofFn fun side => ((transportSeeds.get cell).get side).advance 1

/-- Every stored two-occurrence bank retains the original finite dyadic construction. -/
private theorem transport_bank_original (cell : Fin 2) (side : Fin 4) :
    (transportBanks.get cell).get side = ((transportSeeds.get cell).get side).advance 1 := by
  dsimp only [transportBanks]
  rewrite [DependentVector.ofFn_get]
  exact DependentVector.ofFn_get _ side

/-- Both actual original child occurrences retain their genuine enclosing unit-domain certificates. -/
public theorem transport_within (cell : Fin 2) (side : Fin 4) :
    ∀ entry ∈ ((transportBanks.get cell).get side).entries, entry.interval.Within 0 1 := by
  rewrite [transport_bank_original]
  apply Word.Bank.advance_within
  rewrite [transport_seed_original]
  exact Word.Bank.ofUnit_within _

/-- The same two retained original child intervals form the actual zero-to-one parameter chain. -/
public theorem transport_chain (cell : Fin 2) (side : Fin 4) :
    Partition.Interval.Chain 0 1 (((transportBanks.get cell).get side).entries.map Word.Entry.interval) := by
  rewrite [transport_bank_original]
  apply Word.Bank.advance_chain
  rewrite [transport_seed_original]
  exact Word.Bank.ofUnit_chain _

/-- Every physical bank is paid from its own actual proportional quotient and genuine uniform denominator bounds. -/
private theorem transport_adjacent (cell : Fin 2) (side : Fin 4) (depth : Nat) :
    ((((transportSeeds.get cell).get side).advance depth).cached.rotationProduct -
      (((transportSeeds.get cell).get side).advance (depth + 1)).cached.rotationProduct).normSq ≤
        quarterRadius (Word.refinementScale 1 0 (((transportFactors.get cell).get side) ^ 2 * 256)) depth := by
  let seed := (transportSeeds.get cell).get side
  have count : seed.entries.length = 1 := by
    dsimp only [seed]
    rewrite [transport_seed_original]
    exact Word.Bank.ofUnit_length _
  have within : ∀ entry ∈ seed.entries, entry.interval.Within 0 1 := by
    dsimp only [seed]
    rewrite [transport_seed_original]
    exact Word.Bank.ofUnit_within _
  have widths : ∀ entry ∈ seed.entries, entry.interval.finish - entry.interval.start = 1 := by
    dsimp only [seed]
    rewrite [transport_seed_original]
    exact Word.Bank.ofUnit_width _
  exact Word.Bank.adjacent_le seed count within widths (seed.advance depth) (seed.advance (depth + 1)) depth
    rfl rfl ((transportExpressions.get cell).get side) (transport_expressions_original cell side)
    1 0 (((transportFactors.get cell).get side) ^ 2 * 256) (transport_unit_bounds cell side)

/-- Store the actual physical prefix and affine/frozen source tables once on those same refined banks. -/
public def transportSources : DependentVector (fun cell => DependentVector (fun side =>
    Boundary.Sources ((transportBanks.get cell).get side) ((sourceExpressions.get cell).get side) 1 4 4)) :=
  .ofFn fun cell => .ofFn fun side => Boundary.Sources.ofBank ((transportBanks.get cell).get side)
    ((sourceExpressions.get cell).get side) 1 4 4 (source_bounds cell side) (transport_within cell side)

/-- Retain each actual source occurrence index in its original physical bank order. -/
public def transportIndices : DependentVector (fun cell => DependentVector (fun side =>
    List (Word.Path.Index ((transportBanks.get cell).get side)))) :=
  .ofFn fun _ => .ofFn fun _ => List.ofFn (fun index => index)

/-- The stored original occurrence inventory contains every bounded original index in order. -/
public theorem transport_indices_original (cell : Fin 2) (side : Fin 4) :
    (transportIndices.get cell).get side = List.ofFn (fun index => index) := by
  dsimp only [transportIndices]
  rewrite [DependentVector.ofFn_get]
  exact DependentVector.ofFn_get _ side

/-- Materialize every actual affine source observation once at its original two-occurrence bank index. -/
public def transportObservations : DependentVector (fun cell => DependentVector (fun side =>
    VectorData CoherentNamed (((transportBanks.get cell).get side).entries.length))) :=
  .ofFn fun cell => .ofFn fun side => vectorOfFn fun index =>
    (((transportSources.get cell).get side).connectionProgram index).output

/-- Each source-head lookup returns the same once-retained original program observation. -/
public theorem transport_observation_original (cell : Fin 2) (side : Fin 4)
    (index : Word.Path.Index ((transportBanks.get cell).get side)) :
    (((transportObservations.get cell).get side).get index) =
      (((transportSources.get cell).get side).connectionProgram index).output := by
  dsimp only [transportObservations]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  exact vectorOfFn_apply _ index

/-- Fold the same actual stored affine source heads once in their original physical interval order. -/
@[expose] public def transportOutputs : VectorData (VectorData CoherentNamed 4) 2 :=
  vectorOfFn fun cell => vectorOfFn fun side =>
  Coherent.Additive.Sum.sumList (((transportIndices.get cell).get side).map
    (fun index => ((transportObservations.get cell).get side).get index))

/-- Reading the supplied head bank identifies the same ordered original program fold without rebuilding an output. -/
private theorem transport_observed_word (cell : Fin 2) (side : Fin 4) :
    ∀ word : List (Word.Path.Index ((transportBanks.get cell).get side)),
      Coherent.Additive.Sum.sumList (word.map (fun index => ((transportObservations.get cell).get side).get index)) =
        RefinementProgram.outputSum (word.map ((transportSources.get cell).get side).connectionProgram)
  | [] => rfl
  | index :: remaining => congrArg₂ CoherentNamed.add (transport_observation_original cell side index)
      (transport_observed_word cell side remaining)

/-- Each supplied actual whole fold retains its same original affine source-word identity. -/
public theorem transport_output_original (cell : Fin 2) (side : Fin 4) :
    (transportOutputs.get cell).get side = RefinementProgram.outputSum
      (((transportIndices.get cell).get side).map ((transportSources.get cell).get side).connectionProgram) := by
  rewrite [show transportOutputs.get cell = _ from vectorOfFn_apply _ cell, vectorOfFn_apply]
  exact transport_observed_word cell side _

/-- Store the original geometric source folds once, separately from the supplied actual output observations. -/
public def transportGeometric : VectorData (VectorData Geometric.GeometricApproximation 4) 2 :=
  vectorOfFn fun cell => vectorOfFn fun side => RefinementProgram.geometricSum
    (((transportIndices.get cell).get side).map ((transportSources.get cell).get side).connectionProgram)

/-- Each actual geometric fold has its retained original source-word provenance. -/
public theorem transport_geometric_original (cell : Fin 2) (side : Fin 4) :
    (transportGeometric.get cell).get side = RefinementProgram.geometricSum
      (((transportIndices.get cell).get side).map ((transportSources.get cell).get side).connectionProgram) := by
  rewrite [show transportGeometric.get cell = _ from vectorOfFn_apply _ cell]
  exact vectorOfFn_apply _ side

/-- Store the independent whole-side programs' original geometric observations once. -/
public def transportWholeGeometric : VectorData (VectorData Geometric.GeometricApproximation 4) 2 :=
  vectorOfFn fun cell => vectorOfFn fun side => ((programs.get cell).get side).geometric

/-- The same original side source agrees with the physical two-occurrence source word by genuine finite FTC.

The original metric, side curve, supplied quotient differential and true
whole-domain bounds remain unchanged. Actual retained per-head observations
and both output/geometric folds provide choosing, payment and readback;
the comparison constructs no physical path, source or output cache.
-/
@[expose] public def transport_source_equivalent (cell : Fin 2) (side : Fin 4) : Equivalence.NamedEquivalent
    ((sideObservations.get cell).get side).name ((transportOutputs.get cell).get side).name :=
  ((transportSources.get cell).get side).connection_output_equivalent
    ((transportIndices.get cell).get side) (transport_indices_original cell side)
    (transport_chain cell side) (transport_within cell side)
    (transport_source_defined cell side) (transport_source_value cell side)
    ((programs.get cell).get side) (by
      rewrite [programs_original]
      exact RefinementProgram.ofRational_admits _ 1 4 4 (source_bounds cell side))
    (fun index => ((transportObservations.get cell).get side).get index)
    (transport_observation_original cell side)
    ((sideObservations.get cell).get side) ((transportOutputs.get cell).get side)
    (side_observation_original cell side) (transport_output_original cell side)
    ((transportWholeGeometric.get cell).get side) ((transportGeometric.get cell).get side)
    (by rewrite [show transportWholeGeometric.get cell = _ from vectorOfFn_apply _ cell]; exact vectorOfFn_apply _ side)
    (transport_geometric_original cell side)

/-- The two genuine shared transport-source folds remain operationally nonzero with their original opposite signs. -/
private theorem transport_shared_outputs_nonzero :
    (Equivalence.NamedEquivalent ((transportOutputs.get 0).get 1).name
      (CoherentNamed.Coherence.exact 0).name → False) ∧
    (Equivalence.NamedEquivalent ((transportOutputs.get 1).get 3).name
      (CoherentNamed.Coherence.exact 0).name → False) :=
  ⟨fun zero => shared_outputs_nonzero.1 ((transport_source_equivalent 0 1).trans zero),
    fun zero => shared_outputs_nonzero.2 ((transport_source_equivalent 1 3).trans zero)⟩

end PhysicalTransport

section MovingAxis

open Purelib.Geometry.Plane.Metric
open Turn.Path

open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

/-- Read the actual original unit-circle axis at the physical ordinate of the same chart point. -/
@[expose] public def movingAxis (point : Point Rational) : Point Rational :=
  let value := (Circle.circle 1).point point.y
  ⟨value.re, value.im⟩

/-- The same original circle quadrance excludes zero from every actual moving chart axis. -/
public theorem moving_axis_nonzero (point : Point Rational) : movingAxis point ≠ ⟨0, 0⟩ := by
  have nonzero (value : Canonical) (original : value ≠ 0) :
      (⟨value.re, value.im⟩ : Point Rational) ≠ ⟨0, 0⟩ := by
    intro zero
    exact original (Purelib.Data.Gaussian.Basic.ext (left := value) (right := 0)
      (congrArg Point.x zero) (congrArg Point.y zero))
  exact nonzero _ (Circle.point_nonzero 1 (by decide) point.y)

/-- Construct the original metric ray frame on its actual moving unit axis without changing either chart map. -/
@[expose] public def movingFrame {point : Point Rational} {admitted : metric.Admitted point}
    (data : Field.Differential metric point admitted) :
    Metric.Gram.Frame data.form (metricFactor.parameterMap data) (movingAxis point) :=
  Metric.Gram.Frame.ofAxis data.positive (metricFactor.parameterMap data)
    (metricFactor.density_positive point admitted) (movingAxis point) (moving_axis_nonzero point)

/-- The same actual moving-axis frame reads its original density times the genuine ordinate-dependent rotation. -/
private theorem moving_frame_matrix {point : Point Rational} {admitted : metric.Admitted point}
    (data : Field.Differential metric point admitted) :
    (movingFrame data).map.matrix = Matrix.scalarScale (metricDensity.eval (Point.environment point))
      ⟨((Circle.circle 1).point point.y).re, ((Circle.circle 1).point point.y).im,
        -((Circle.circle 1).point point.y).im, ((Circle.circle 1).point point.y).re⟩ :=
  Metric.Field.DeterminantFactor.frame_matrix_axis_conformal metricFactor data (movingAxis point) (movingFrame data)

/-- The shared side genuinely meets two different moving axes at its original physical endpoints. -/
private theorem moving_axis_shared_endpoints : movingAxis ⟨1 / 2, 0⟩ = ⟨1, 0⟩ ∧
    movingAxis ⟨1 / 2, 1⟩ = ⟨0, 1⟩ := by
  constructor
  · dsimp only [movingAxis]
    rewrite [Circle.circle_point_zero]
    rfl
  · dsimp only [movingAxis]
    rewrite [Circle.circle_point_one]
    decide

/-- The actual moving conjugate axis subtracts its nonzero angular kernel from the same physical seam tangent.

Both variation terms use the supplied original circle differential and the
original physical tangent curve's retained acceleration. This is the full
product-rule coordinate expression, before its later source-program and
rotated-curve realization. No frame correction or winding is assumed.
-/
private theorem moving_shared_ordinary (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let axis : Pair Rational 1 := ⟨((Circle.circle 1).point time).re, ((Circle.circle 1).point time).im⟩
    let axisDerivative : Pair Rational 1 :=
      ⟨(prepared0.differential.tangent time).re, (prepared0.differential.tangent time).im⟩
    let position : Pair Rational 1 :=
      ⟨(((tangentCurves.get 0).get 1).point time).re, (((tangentCurves.get 0).get 1).point time).im⟩
    let tangent : Pair Rational 1 :=
      ⟨(((tangentPreparations.get 0).get 1).differential.tangent time).re,
        (((tangentPreparations.get 0).get 1).differential.tangent time).im⟩
    Turn.Differential.eta (axis.conjugate * position)
      (axisDerivative.conjugate * position + axis.conjugate * tangent) = -(2 / (1 + time ^ 2)) := by
  dsimp only
  have axisNonzero :
      (⟨((Circle.circle 1).point time).re, ((Circle.circle 1).point time).im⟩ : Pair Rational 1) ≠ 0 :=
    tangent_pair_nonzero _ (Circle.point_nonzero 1 (by decide) time)
  have positionNonzero : (⟨(((tangentCurves.get 0).get 1).point time).re,
      (((tangentCurves.get 0).get 1).point time).im⟩ : Pair Rational 1) ≠ 0 := by
    exact tangent_pair_nonzero _ (tangent_curve_nonzero 0 1 time lower upper)
  rewrite [Turn.Differential.conjugate_axis (by decide : (0 : Rational) < 1) _ _ _ _
    axisNonzero positionNonzero, tangent_ordinary_eta, Circle.unit_turning_pullback prepared0.differential]
  ring1

/-- Retain the four actual negative-ordinate polynomial maps in the original side order. -/
private def negativeOrdinateMaps : VectorData (DensePolynomial Canonical) 4 :=
  .cons ⟨[0]⟩ (.cons ⟨[-1, 0]⟩ (.cons ⟨[-1]⟩ (.cons ⟨[1, -1]⟩ .nil)))

/-- The genuine derivatives of those four original parameter polynomials are retained once. -/
private def negativeOrdinateDerivatives : VectorData (DensePolynomial Canonical) 4 :=
  vectorOfFn fun side => Derivative.derivative (negativeOrdinateMaps.get side)

/-- Read the original constant, increasing or descending ordinate derivative with its actual sign. -/
@[expose] public def negativeOrdinateSpeeds : VectorData Rational 4 :=
  .cons 0 (.cons (-1) (.cons 0 (.cons 1 .nil)))

/-- Every actual polynomial map evaluates to the negative original source ordinate. -/
private theorem negative_ordinate_value (side : Fin 4) (time : Rational) :
    (negativeOrdinateMaps.get side).eval (Cast.Path.ofCoordinate time) =
      Cast.Path.ofCoordinate (-((sourcePoints time).get side).y) := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> apply Canonical.ext <;>
    dsimp only [negativeOrdinateMaps, sourcePoints, VectorData.get, DensePolynomial.eval,
      DensePolynomial.evalCoeffs, List.foldl, Cast.Path.ofCoordinate] <;>
    simp only [Basic.mul_re, Basic.mul_im, Basic.add_re, Basic.add_im,
      Basic.zero_re, Basic.zero_im, Basic.one_re, Basic.one_im, Basic.neg_re, Basic.neg_im] <;> ring1

/-- The retained derivative table is the actual formal derivative of its original parameter polynomial. -/
private theorem negative_ordinate_derivative_original (side : Fin 4) :
    negativeOrdinateDerivatives.get side = Derivative.derivative (negativeOrdinateMaps.get side) :=
  vectorOfFn_apply _ side

/-- Each stored formal derivative evaluates to its same genuine signed ordinate speed. -/
private theorem negative_ordinate_derivative_value (side : Fin 4) (time : Rational) :
    (negativeOrdinateDerivatives.get side).eval (Cast.Path.ofCoordinate time) =
      Cast.Path.ofCoordinate (negativeOrdinateSpeeds.get side) := by
  rewrite [negative_ordinate_derivative_original]
  have actual := Purelib.Polynomial.Dense.Gaussian.Derivative.eval_derivative
    (negativeOrdinateMaps.get side) (Cast.Path.ofCoordinate time)
  change (Derivative.derivative (negativeOrdinateMaps.get side)).eval (Cast.Path.ofCoordinate time) = _ at actual
  rewrite [actual]
  rcases side_cases side with rfl | rfl | rfl | rfl <;> apply Canonical.ext <;>
    dsimp only [negativeOrdinateMaps, negativeOrdinateSpeeds, VectorData.get,
      Purelib.Polynomial.Dense.Derivative.evalDerivativeCoeffs,
      Purelib.Polynomial.Dense.Derivative.evalDerivativeStep, List.foldl, Cast.Path.ofCoordinate] <;>
    simp only [Basic.mul_re, Basic.mul_im, Basic.add_re, Basic.add_im,
      Basic.zero_re, Basic.zero_im, Basic.one_re, Basic.one_im, Basic.neg_re, Basic.neg_im] <;> ring1

/-- Compose the same original unit circle with each actual negative-ordinate polynomial once. -/
public def conjugateAxisCurves : VectorData RationalCurve 4 :=
  vectorOfFn fun side => (Circle.circle 1).precompose (negativeOrdinateMaps.get side)

/-- Every stored conjugate-axis curve retains its original polynomial composition. -/
private theorem conjugate_axis_curve_original (side : Fin 4) :
    conjugateAxisCurves.get side = (Circle.circle 1).precompose (negativeOrdinateMaps.get side) :=
  vectorOfFn_apply _ side

/-- Retain the genuine quotient-rule derivative bank of each new conjugate-axis curve once. -/
private def conjugateAxisDifferentials : DependentVector
    (fun side => RationalCurve.Differential (conjugateAxisCurves.get side)) :=
  .ofFn fun side => RationalCurve.Differential.ofCurve (conjugateAxisCurves.get side)

/-- Every actual negative-ordinate circle composition is defined on the whole rational parameter line. -/
private theorem conjugate_axis_defined (side : Fin 4) (time : Rational) :
    (conjugateAxisCurves.get side).denominatorAt time ≠ 0 := by
  rewrite [conjugate_axis_curve_original]
  exact (Circle.circle 1).denominatorAt_precompose_ne _ _ _ (negative_ordinate_value side time)
    (Circle.circle_denominator_ne _ _)

/-- The actual composed point is the conjugate of the original circle at the same source ordinate. -/
private theorem conjugate_axis_point (side : Fin 4) (time : Rational) :
    (conjugateAxisCurves.get side).point time =
      ((Circle.circle 1).point ((sourcePoints time).get side).y).conj := by
  rewrite [conjugate_axis_curve_original,
    RationalCurve.point_precompose _ _ _ _ (negative_ordinate_value side time)]
  exact Circle.unit_point_neg _

/-- Every actual retained axis composition is nonzero by its original circle quadrance. -/
private theorem conjugate_axis_nonzero (side : Fin 4) (time : Rational) :
    (conjugateAxisCurves.get side).point time ≠ 0 := by
  rewrite [conjugate_axis_curve_original,
    RationalCurve.point_precompose _ _ _ _ (negative_ordinate_value side time)]
  exact Circle.unit_point_nonzero _

/-- The actual composed tangent reads the original circle derivative and retained signed parameter derivative. -/
private theorem conjugate_axis_tangent (side : Fin 4) (time : Rational) :
    (conjugateAxisDifferentials.get side).tangent time =
      prepared0.differential.tangent (-((sourcePoints time).get side).y) *
        Cast.Path.ofCoordinate (negativeOrdinateSpeeds.get side) := by
  let target := (conjugateAxisDifferentials.get side).cast (conjugate_axis_curve_original side)
  have actual := prepared0.differential.tangent_precompose (negativeOrdinateMaps.get side) target time
    (-((sourcePoints time).get side).y) (negative_ordinate_value side time) (Circle.circle_denominator_ne _ _)
  rewrite [RationalCurve.Differential.cast_tangent] at actual
  rewrite [← negative_ordinate_derivative_original, negative_ordinate_derivative_value] at actual
  exact actual

/-- Actual negative-ordinate traversal derives the signed circle kernel from the original tangent caches. -/
private theorem conjugate_axis_eta (side : Fin 4) (time : Rational) :
    Turn.Differential.eta
      (⟨((conjugateAxisCurves.get side).point time).re,
        ((conjugateAxisCurves.get side).point time).im⟩ : Pair Rational 1)
      ⟨((conjugateAxisDifferentials.get side).tangent time).re,
        ((conjugateAxisDifferentials.get side).tangent time).im⟩ =
      negativeOrdinateSpeeds.get side * (2 / (1 + ((sourcePoints time).get side).y ^ 2)) := by
  have point : (conjugateAxisCurves.get side).point time =
      (Circle.circle 1).point (-((sourcePoints time).get side).y) := by
    rewrite [conjugate_axis_curve_original]
    exact RationalCurve.point_precompose _ _ _ _ (negative_ordinate_value side time)
  rewrite [point, conjugate_axis_tangent]
  have scaled (value : Canonical) (factor : Rational) :
      (⟨(value * Cast.Path.ofCoordinate factor).re, (value * Cast.Path.ofCoordinate factor).im⟩ : Pair Rational 1) =
        Pair.scale factor ⟨value.re, value.im⟩ := by
    apply Pair.ext <;> (dsimp only [Cast.Path.ofCoordinate, Pair.scale, Basic.mul_re, Basic.mul_im]; ring1)
  rewrite [scaled, Turn.Differential.tangent_scale, Circle.unit_turning_pullback prepared0.differential]
  have square : (-((sourcePoints time).get side).y) ^ 2 = ((sourcePoints time).get side).y ^ 2 := by ring1
  rewrite [square]
  rfl

/-- Multiply each original cell-zero tangent curve by its actual retained conjugate-axis curve once. -/
@[expose] public def movingTangentCurves : VectorData RationalCurve 4 :=
  vectorOfFn fun side => (conjugateAxisCurves.get side).mul ((tangentCurves.get 0).get side)

/-- Each actual rotated tangent occurrence retains both original curve factors. -/
private theorem moving_tangent_curve_original (side : Fin 4) :
    movingTangentCurves.get side = (conjugateAxisCurves.get side).mul ((tangentCurves.get 0).get side) :=
  vectorOfFn_apply _ side

/-- Retain genuine product quotient derivatives once without rebuilding either original factor differential. -/
public def movingTangentDifferentials : DependentVector
    (fun side => RationalCurve.Differential (movingTangentCurves.get side)) :=
  .ofFn fun side => RationalCurve.Differential.ofCurve (movingTangentCurves.get side)

/-- Original factor denominator certificates establish every actual rotated tangent domain. -/
private theorem moving_tangent_defined (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (movingTangentCurves.get side).denominatorAt time ≠ 0 := by
  rewrite [moving_tangent_curve_original]
  exact RationalCurve.denominatorAt_mul_ne _ _ _ (conjugate_axis_defined side time)
    (tangent_curve_defined 0 side time lower upper)

/-- Both original factor zero exclusions certify the genuine nonzero rotated tangent point. -/
private theorem moving_tangent_nonzero (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (movingTangentCurves.get side).point time ≠ 0 := by
  rewrite [moving_tangent_curve_original]
  exact RationalCurve.point_mul_ne _ _ _ (conjugate_axis_defined side time)
    (tangent_curve_defined 0 side time lower upper) (conjugate_axis_nonzero side time)
    (tangent_curve_nonzero 0 side time lower upper)

/-- The original product derivative proves the moving tangent's actual signed ordinary angular coefficient.

Both factor curves, their supplied derivative banks, and the actual product
quotient differential remain retained inputs. The original physical tangent
has independently proved zero ordinary coefficient, leaving the genuine
negative-ordinate circle kernel with its original side sign.
-/
private theorem moving_tangent_eta (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Turn.Differential.eta
      (⟨((movingTangentCurves.get side).point time).re,
        ((movingTangentCurves.get side).point time).im⟩ : Pair Rational 1)
      ⟨((movingTangentDifferentials.get side).tangent time).re,
        ((movingTangentDifferentials.get side).tangent time).im⟩ =
      negativeOrdinateSpeeds.get side * (2 / (1 + ((sourcePoints time).get side).y ^ 2)) := by
  let product := (movingTangentDifferentials.get side).cast (moving_tangent_curve_original side)
  have actual := (conjugateAxisDifferentials.get side).turning_mul
    ((tangentPreparations.get 0).get side).differential product time
    (conjugate_axis_defined side time) (tangent_curve_defined 0 side time lower upper)
    (conjugate_axis_nonzero side time) (tangent_curve_nonzero 0 side time lower upper)
  rewrite [RationalCurve.Differential.cast_tangent] at actual
  have points := congrArg (fun curve : RationalCurve => curve.point time) (moving_tangent_curve_original side)
  rewrite [← points] at actual
  rewrite [tangent_ordinary_eta, conjugate_axis_eta] at actual
  exact actual.trans (show _ + (0 : Rational) = _ from by ring1)

/-- Retain the actual rational coefficients of the moving-axis angular form on all four original sides. -/
@[expose] public def angularExpressions : VectorData RationalPolynomial 4 :=
  .cons ⟨⟨[]⟩, ⟨[1]⟩⟩ (.cons Circle.kernel
    (.cons ⟨⟨[]⟩, ⟨[1]⟩⟩ (.cons ⟨⟨[-2]⟩, ⟨[2, -2, 1]⟩⟩ .nil)))

/-- Every stored angular numerator and denominator reads the true signed unit-side kernel. -/
private theorem angular_tables (side : Fin 4) (time : Rational) :
    scalarEval time (angularExpressions.get side).numerator =
      ((.cons 0 (.cons 2 (.cons 0 (.cons (-2) .nil)))) : VectorData Rational 4).get side ∧
    scalarEval time (angularExpressions.get side).denominator =
      ((.cons 1 (.cons (1 + time ^ 2) (.cons 1 (.cons (1 + (1 - time) ^ 2) .nil)))) :
        VectorData Rational 4).get side := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> constructor <;>
    dsimp only [angularExpressions, Circle.kernel, VectorData.get, scalarEval,
      scalarEvalCoefficients] <;> ring1

/-- Each true angular quotient has a positive whole-unit denominator and its actual squared numerator payment. -/
private theorem angular_bounds (side : Fin 4) :
    RefinementProgram.RationalBounds (angularExpressions.get side) 1 2 4 := by
  refine ⟨by decide, by decide, ?_⟩
  intro time lower upper
  have tables := angular_tables side time
  rewrite [tables.1, tables.2]
  have square (value : Rational) (lower : 0 ≤ value) (upper : value ≤ 1) :
      1 ≤ 1 + value ^ 2 ∧ 1 + value ^ 2 ≤ 2 := by
    constructor
    · exact (Arithmetic.add_le_add_direct (Basic.le_refl 1)
        (Arithmetic.sq_nonneg_direct value)).trans_eq (by ring1)
    · have bounded := Arithmetic.pow_le_pow_direct lower upper 2
      rewrite [one_pow] at bounded
      exact (Arithmetic.add_le_add_direct (Basic.le_refl 1) bounded).trans_eq (by decide)
  have forward := square time lower upper
  have reversed := square (1 - time) (Arithmetic.sub_nonneg_direct upper)
    ((Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (show (1 : Rational) - 0 = 1 by ring1))
  rcases side_cases side with rfl | rfl | rfl | rfl
  · change (1 : Rational) ≤ 1 ∧ (1 : Rational) ≤ 2 ∧ (0 : Rational) ^ 2 ≤ 4
    exact ⟨by decide, by decide, by decide⟩
  · exact ⟨forward.1, forward.2, by decide⟩
  · change (1 : Rational) ≤ 1 ∧ (1 : Rational) ≤ 2 ∧ (0 : Rational) ^ 2 ≤ 4
    exact ⟨by decide, by decide, by decide⟩
  · exact ⟨reversed.1, reversed.2, by decide⟩

/-- Read each actual angular source quotient as the negative of the genuine rotated tangent coefficient. -/
public theorem angular_expression_value (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (angularExpressions.get side).eval ⟨time, 0⟩ =
      ⟨-(negativeOrdinateSpeeds.get side) * (2 / (1 + ((sourcePoints time).get side).y ^ 2)), 0⟩ := by
  have denominator := ((angular_bounds side).2.2 time lower upper).1
  have nonzero : scalarEval time (angularExpressions.get side).denominator ≠ 0 := by
    intro zero
    rewrite [zero] at denominator
    exact (show ¬(1 : Rational) ≤ 0 by decide) denominator
  rewrite [RationalPolynomial.eval_scalar _ _ nonzero]
  have tables := angular_tables side time
  rewrite [tables.1, tables.2]
  rcases side_cases side with rfl | rfl | rfl | rfl <;> apply Canonical.ext <;>
    dsimp only [negativeOrdinateSpeeds, sourcePoints, VectorData.get] <;>
    simp only [Fraction.Field.div_eq_mul_inv_direct] <;> ring1

/-- Construct one genuine reversed-parameter source from the already retained original kernel program. -/
@[expose] public def reverseKernelProgram := cornerKernelProgram.reverseParameter

/-- Read the genuine reversed source output once before every occurrence and comparison. -/
@[expose] public def reverseKernelObservation := reverseKernelProgram.output

/-- Retain the four actual moving-cell angular programs, reusing the original zero and forward-kernel owners. -/
@[expose] public def angularPrograms : VectorData RefinementProgram 4 :=
  .cons ordinaryProgram (.cons cornerKernelProgram (.cons ordinaryProgram (.cons reverseKernelProgram .nil)))

/-- Retain the exact corresponding angular observations without rebuilding a kernel or zero output. -/
@[expose] public def angularObservations : VectorData CoherentNamed 4 :=
  .cons ordinaryObservation (.cons cornerKernelObservation
    (.cons ordinaryObservation (.cons reverseKernelObservation .nil)))

/-- Every angular head returns its same retained actual original program output. -/
public theorem angular_observation_original (side : Fin 4) :
    angularObservations.get side = (angularPrograms.get side).output := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> rfl

/-- Genuine forward and reversed source programs admit the actual whole-cell angular quotients. -/
public theorem angular_admitted (side : Fin 4) : (angularPrograms.get side).Admits
    (fun time => (angularExpressions.get side).eval ⟨time, 0⟩) := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  · exact (constant_admitted 0).congr (by
      intro time lower upper
      rewrite [angular_expression_value 0 time lower upper]
      apply Canonical.ext
      · change (0 : Rational) = _
        dsimp only [negativeOrdinateSpeeds, sourcePoints, VectorData.get]
        ring1
      · rfl)
  · exact Circle.Source.admitted
  · exact (constant_admitted 0).congr (by
      intro time lower upper
      rewrite [angular_expression_value 2 time lower upper]
      apply Canonical.ext
      · change (0 : Rational) = _
        dsimp only [negativeOrdinateSpeeds, sourcePoints, VectorData.get]
        ring1
      · rfl)
  · exact Circle.Source.admitted.reverseParameter.congr (by
      intro time lower upper
      rewrite [angular_expression_value 3 time lower upper, Circle.kernel_eval]
      apply Canonical.ext
      · change -(2 / (1 + (1 - time) ^ 2)) = _
        change -(2 / (1 + (1 - time) ^ 2)) = -(1 : Rational) * (2 / (1 + (1 - time) ^ 2))
        ring1
      · change -(0 : Rational) = 0
        decide)

/-- The actual moving tangent admits the negative of the same genuinely traversed angular source.

The source sign comes from the checked product differential of the retained
curves. The descending original side uses actual complementary parameter
reversal before this scalar action, rather than replacing that reversal by
a signed copy of an unrelated forward source.
-/
private theorem moving_ordinary_admitted (side : Fin 4) :
    ((angularPrograms.get side).scale (-1)).Admits (fun time =>
      ⟨Turn.Differential.eta
        (⟨((movingTangentCurves.get side).point time).re,
          ((movingTangentCurves.get side).point time).im⟩ : Pair Rational 1)
        ⟨((movingTangentDifferentials.get side).tangent time).re,
          ((movingTangentDifferentials.get side).tangent time).im⟩, 0⟩) :=
  ((angular_admitted side).scale (-1)).congr (by
    intro time lower upper
    rewrite [angular_expression_value side time lower upper, moving_tangent_eta side time lower upper]
    apply Canonical.ext <;> (simp only [Basic.mul_re, Basic.mul_im, Basic.neg_re, Basic.neg_im,
      Basic.one_re, Basic.one_im]; ring1))

/-- Independent genuine reverse traversal derives cancellation of the two nonhorizontal angular sources. -/
private def angular_reverse_zero : Equivalence.NamedEquivalent
    (CoherentNamed.add cornerKernelObservation reverseKernelObservation).name
      (CoherentNamed.Coherence.exact 0).name :=
  Circle.Source.admitted.reverse_output_zero_ofOutputs Circle.Source.admitted.reverseParameter
    (fun _ _ _ => rfl) cornerKernelObservation reverseKernelObservation rfl rfl

/-- The angular field's original four-side observation fold is retained once. -/
@[expose] public def angularOutput := Coherent.Additive.Sum.sumList
  ([0, 1, 2, 3].map (fun side : Fin 4 => angularObservations.get side))

/-- Its exact original ordered program word includes both separately retained forward and reverse occurrences. -/
public theorem angular_output_original : angularOutput =
    RefinementProgram.outputSum (Family.sidePrograms angularPrograms) := by rfl

/-- The original zero observation has an actual operational zero reading without rebuilding its output. -/
private def moving_zero_observation : Equivalence.NamedEquivalent ordinaryObservation.name
    (CoherentNamed.Coherence.exact 0).name := by
  have cached := Eq.ndrec
    (motive := fun output => Equivalence.NamedEquivalent ordinaryObservation.name output.name)
    (Equivalence.NamedEquivalent.refl ordinaryObservation.name)
      (show ordinaryObservation = ordinaryProgram.output from rfl)
  exact cached.trans (constant_output 0)

/-- Actual finite FTC and genuine reversed traversal derive zero for the complete local angular boundary. -/
private def angular_output_zero : Equivalence.NamedEquivalent angularOutput.name
    (CoherentNamed.Coherence.exact 0).name := by
  let zero := CoherentNamed.Coherence.exact 0
  have tail := (Congruence.coherentAdd_respects ordinaryObservation zero
    (CoherentNamed.add reverseKernelObservation zero) reverseKernelObservation
      moving_zero_observation (Arithmetic.Add.coherentAdd_zero_right reverseKernelObservation)).trans
        (Arithmetic.Add.coherentAdd_zero_left reverseKernelObservation)
  have middle := (Congruence.coherentAdd_respects cornerKernelObservation cornerKernelObservation
    (CoherentNamed.add ordinaryObservation (CoherentNamed.add reverseKernelObservation zero))
    reverseKernelObservation (Equivalence.NamedEquivalent.refl _) tail).trans angular_reverse_zero
  exact (Congruence.coherentAdd_respects ordinaryObservation zero
    (CoherentNamed.add cornerKernelObservation
      (CoherentNamed.add ordinaryObservation (CoherentNamed.add reverseKernelObservation zero))) zero
    moving_zero_observation middle).trans (Arithmetic.Add.coherentAdd_zero_left zero)

/-- The retained backward kernel has its genuine complementary-parameter coefficient on the actual unit cell. -/
private theorem angular_reversed_coefficient (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (angularExpressions.get 3).eval ⟨time, 0⟩ = -(angularExpressions.get 1).eval ⟨1 - time, 0⟩ := by
  have reverseLower := Arithmetic.sub_nonneg_direct upper
  have reverseUpper := (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq
    (show (1 : Rational) - 0 = 1 by decide)
  rewrite [angular_expression_value 3 time lower upper,
    angular_expression_value 1 (1 - time) reverseLower reverseUpper]
  apply Canonical.ext
  · rewrite [Basic.neg_re]
    dsimp only [negativeOrdinateSpeeds, sourcePoints, VectorData.get]
    ring1
  · rfl

/-- Genuine exact polynomial samples certify the SAME retained operational zero controller. -/
private theorem angular_zero_construction : Family.SourceComparison.ZeroConstruction (angularPrograms.get 0)
    (angularObservations.get 0) (angular_observation_original 0) (constant_sample 0) moving_zero_observation := by
  rfl

/-- The SAME original reverse controller is the actual admitted reverse-FTC construction. -/
private theorem angular_reverse_construction : angular_reverse_zero =
    (angular_admitted 1).reverse_output_zero_ofOutputs (angular_admitted 3) angular_reversed_coefficient
      (angularObservations.get 1) (angularObservations.get 3)
      (angular_observation_original 1) (angular_observation_original 3) :=
  Circle.Source.admitted.reverse_output_zero_ofOutputs_eq Circle.Source.admitted.reverseParameter
    (fun _ _ _ => rfl) (angular_admitted 1) (angular_admitted 3) angular_reversed_coefficient
    cornerKernelObservation reverseKernelObservation rfl rfl

/-- The retained angular zero cache is its original four-head zero/removal branch with genuine source provenance. -/
private theorem angular_cancellation_construction : angular_output_zero =
    Family.SourceComparison.fourSideCancellation
      (fun side time => (angularExpressions.get side).eval ⟨time, 0⟩)
      angular_admitted angularObservations angular_observation_original (constant_sample 0)
      angular_reversed_coefficient moving_zero_observation angular_zero_construction
      angular_reverse_zero angular_reverse_construction angularOutput rfl := by
  rfl

/-- The actual circle axis is read at the same physical ordinate of each retained mapped side. -/
public theorem side_ordinate (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (((curves.get cell).get side).point time).im = ((sourcePoints time).get side).y := by
  rewrite [side_point cell side time lower upper, map_value]
  rfl

/-- Retain the nonsingular original angular one-form in physical coordinates. -/
@[expose] public def movingAngularForms : VectorData (RationalFunction 2) 2 :=
  .cons (RationalFunction.constant 0)
    (.cons ⟨Sparse.constant 2, Sparse.add (Sparse.constant 1)
      (Sparse.mul (Sparse.atom 1) (Sparse.atom 1))⟩ .nil)

/-- The angular form's original denominator is positive at every actual physical point. -/
public theorem moving_angular_defined (point : Point Rational) (direction : Fin 2) :
    (movingAngularForms.get direction).Defined (Point.environment point) := by
  have cases : direction = 0 ∨ direction = 1 := by
    have all : ∀ direction : Fin 2, direction = 0 ∨ direction = 1 := by decide
    exact all direction
  rcases cases with rfl | rfl
  · exact RationalFunction.defined_constant _ _
  · change (Sparse.add (Sparse.constant 1) (Sparse.mul (Sparse.atom 1) (Sparse.atom 1))).eval _ ≠ 0
    rewrite [Sparse.eval_add, Sparse.eval_constant, Sparse.eval_mul, Sparse.eval_atom]
    change 1 + point.y * point.y ≠ 0
    have same : 1 + point.y * point.y = 1 + point.y ^ 2 := by ring1
    exact same ▸ Circle.kernel_scalar_denominator_nonzero point.y

/-- The retained physical angular coefficients read their genuine original quotient. -/
public theorem moving_angular_value (point : Point Rational) :
    (movingAngularForms.get 0).eval (Point.environment point) = 0 ∧
      (movingAngularForms.get 1).eval (Point.environment point) = 2 / (1 + point.y ^ 2) := by
  constructor
  · exact eval_constant _ _
  · change (Sparse.constant 2).eval _ /
      (Sparse.add (Sparse.constant 1) (Sparse.mul (Sparse.atom 1) (Sparse.atom 1))).eval _ = _
    rewrite [Sparse.eval_constant, Sparse.eval_add, Sparse.eval_constant, Sparse.eval_mul, Sparse.eval_atom]
    change 2 / (1 + point.y * point.y) = _
    congr 1
    ring1

/-- The actual form contraction reads the same retained side ordinate and true signed physical tangent. -/
private theorem moving_angular_coefficient (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    RationalForm.coefficient movingAngularForms ((curves.get cell).get side)
      ((differentials.get cell).get side) time = (angularExpressions.get side).eval ⟨time, 0⟩ := by
  dsimp only [RationalForm.coefficient, RationalForm.value]
  have values := moving_angular_value
    ⟨(((curves.get cell).get side).point time).re, (((curves.get cell).get side).point time).im⟩
  rewrite [values.1, values.2, side_ordinate cell side time lower upper,
    side_tangent_imaginary cell side time lower upper, angular_expression_value side time lower upper]
  apply Canonical.ext
  · rcases side_cases side with rfl | rfl | rfl | rfl <;>
      dsimp only [negativeOrdinateSpeeds, sourcePoints, VectorData.get] <;> ring1
  · rfl

/-- Every genuine angular source program admits the same physical form on each actual mapped side. -/
private theorem moving_angular_admitted (cell : Fin 2) (side : Fin 4) :
    (angularPrograms.get side).Admits (RationalForm.coefficient movingAngularForms
      ((curves.get cell).get side) ((differentials.get cell).get side)) :=
  (angular_admitted side).congr (fun time lower upper =>
    (moving_angular_coefficient cell side time lower upper).symm)

/-- Retain the actual moving connection coefficients as original physical connection plus angular form. -/
@[expose] public def movingForms : VectorData (RationalFunction 2) 2 :=
  vectorOfFn fun direction => RationalFunction.add (scaled.forms.get direction) (movingAngularForms.get direction)

/-- Every moving coefficient consumes the same original scaled connection and actual angular expression. -/
private theorem moving_forms_original (direction : Fin 2) : movingForms.get direction =
    RationalFunction.add (scaled.forms.get direction) (movingAngularForms.get direction) :=
  vectorOfFn_apply _ direction

/-- The moving form is defined on the same original physical metric domain. -/
private theorem moving_form_defined (point : Point Rational) (admitted : metric.Admitted point)
    (direction : Fin 2) : (movingForms.get direction).Defined (Point.environment point) := by
  rewrite [moving_forms_original]
  exact defined_add _ _ _ (scaled.forms_defined point admitted admitted.1.1 direction)
    (moving_angular_defined point direction)

/-- Actual coefficient contraction adds the unchanged connection source and the genuine moving-axis angular source. -/
public theorem moving_form_coefficient (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    RationalForm.coefficient movingForms ((curves.get cell).get side) ((differentials.get cell).get side) time =
      RationalForm.coefficient scaled.forms ((curves.get cell).get side) ((differentials.get cell).get side) time +
        (angularExpressions.get side).eval ⟨time, 0⟩ := by
  rewrite [← moving_angular_coefficient cell side time lower upper]
  dsimp only [RationalForm.coefficient, RationalForm.value]
  rewrite [moving_forms_original 0, moving_forms_original 1,
    eval_add _ _ _ (scaled.forms_defined _ (side_metric_admitted cell side time lower upper)
      (side_metric_admitted cell side time lower upper).1.1 0)
      (moving_angular_defined _ 0),
    eval_add _ _ _ (scaled.forms_defined _ (side_metric_admitted cell side time lower upper)
      (side_metric_admitted cell side time lower upper).1.1 1)
      (moving_angular_defined _ 1)]
  apply Canonical.ext
  · change _ = _ + _
    ring1
  · change (0 : Rational) = 0 + 0
    decide

/-- Retain the original numerator and denominator cross products of the moving cell's four source sums once. -/
public def movingExpressions : VectorData RationalPolynomial 4 :=
  vectorOfFn fun side => ((sourceExpressions.get 0).get side).add (angularExpressions.get side)

/-- Every new sum retains the same original physical and independently traversed angular source expressions. -/
private theorem moving_expressions_original (side : Fin 4) : movingExpressions.get side =
    ((sourceExpressions.get 0).get side).add (angularExpressions.get side) := vectorOfFn_apply _ side

/-- Genuine raw denominator floors and squared numerator bounds pay the actual new quotient tables. -/
public theorem moving_bounds (side : Fin 4) :
    RefinementProgram.RationalBounds (movingExpressions.get side) 1 8 160 := by
  rewrite [moving_expressions_original]
  have actual := (source_bounds 0 side).add (angular_bounds side)
  have payment : (2 : Rational) * (4 * 2 ^ 2 + 4 * 4 ^ 2) = 160 := by
    change (2 : Rational) * (4 * 2 ^ 2 + 4 * 4 ^ 2) = ((160 : Nat) : Rational)
    rewrite [Fraction.Cast.natCast_eq_fromInt 160]
    decide
  rewrite [show (1 : Rational) * 1 = 1 by decide, show (4 : Rational) * 2 = 8 by decide, payment] at actual
  exact actual

/-- Construct four genuinely admitted moving-connection sources once from their original quotient tables. -/
@[expose] public def movingPrograms : VectorData RefinementProgram 4 := vectorOfFn fun side =>
  RefinementProgram.ofRational (movingExpressions.get side) 1 8 160 (moving_bounds side)

/-- The new program retains its original quotient expression, bounds and source factory. -/
private theorem moving_program_original (side : Fin 4) : movingPrograms.get side =
    RefinementProgram.ofRational (movingExpressions.get side) 1 8 160 (moving_bounds side) :=
  vectorOfFn_apply _ side

/-- The same original side expression reads its actual supplied scaled-connection coefficient. -/
private theorem moving_old_source_value (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((sourceExpressions.get 0).get side).eval ⟨time, 0⟩ =
      RationalForm.coefficient scaled.forms ((curves.get 0).get side) ((differentials.get 0).get side) time := by
  have inside := source_inside side time lower upper
  have actual := image_contains 0
    ⟨((sourcePoints time).get side).x, ((sourcePoints time).get side).y⟩ inside
  have positive : 0 < 1 + (((curves.get 0).get side).point time).re := by
    rewrite [side_point 0 side time lower upper]
    exact Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1)
      ((shift_bounds 0).1.trans actual.1)
  exact ((source_physical 0 side time lower upper).trans
    (physical_eq_boundary 0 side time lower upper).symm).trans
      (RationalForm.coefficient_eq_of_values_eq scaled.forms targetForms
        ((curves.get 0).get side) ((differentials.get 0).get side) time (scaled_forms _ positive)).symm

/-- Every actual new source admits its genuine original moving-connection coefficient. -/
public theorem moving_admitted (side : Fin 4) : (movingPrograms.get side).Admits
    (RationalForm.coefficient movingForms ((curves.get 0).get side) ((differentials.get 0).get side)) := by
  rewrite [moving_program_original]
  apply (RefinementProgram.ofRational_admits _ 1 8 160 (moving_bounds side)).congr
  intro time lower upper
  rewrite [moving_expressions_original, RationalPolynomial.add_eval _ _ _
    (RationalPolynomial.defined_scalar _ _
      (((by decide : (0 : Rational) < 1).trans_le ((source_bounds 0 side).2.2 time lower upper).1).ne'))
    (RationalPolynomial.defined_scalar _ _
      (((by decide : (0 : Rational) < 1).trans_le ((angular_bounds side).2.2 time lower upper).1).ne')),
    moving_form_coefficient 0 side time lower upper]
  exact congrArg (fun value => value + (angularExpressions.get side).eval ⟨time, 0⟩)
    (moving_old_source_value side time lower upper)

/-- Retain the four actual moving-connection observations once before all local and global source comparisons. -/
@[expose] public def movingObservations : VectorData CoherentNamed 4 :=
  vectorOfFn fun side => (movingPrograms.get side).output

/-- Reading each new occurrence returns its same retained actual program output. -/
public theorem moving_observation_original (side : Fin 4) :
    movingObservations.get side = (movingPrograms.get side).output := vectorOfFn_apply _ side

/-- Genuine whole-cell admissions derive moving connection output as old physical source plus actual angular source. -/
@[expose] public def moving_source_addition (side : Fin 4) : Equivalence.NamedEquivalent
    (movingObservations.get side).name
      (CoherentNamed.add ((sideObservations.get 0).get side) (angularObservations.get side)).name :=
  (moving_admitted side).add_output_equivalent_ofOutputs (scaled_admitted 0 side) (angular_admitted side)
    (moving_form_coefficient 0 side) (movingObservations.get side) ((sideObservations.get 0).get side)
    (angularObservations.get side) (moving_observation_original side) (side_observation_original 0 side)
    (angular_observation_original side)

/-- Retain both actual coordinate partials of the angular form's original coefficients once. -/
private def movingAngularPartials : VectorData (VectorData (RationalFunction 2) 2) 2 :=
  vectorOfFn fun direction => vectorOfFn fun component => (movingAngularForms.get component).derivative direction

/-- Each stored angular partial retains its genuine original derivative construction. -/
private theorem moving_angular_partial_original (direction component : Fin 2) :
    (movingAngularPartials.get direction).get component = (movingAngularForms.get component).derivative direction := by
  rewrite [show movingAngularPartials.get direction = _ from vectorOfFn_apply _ direction]
  exact vectorOfFn_apply _ component

/-- The two actual cross partials vanish because the original angular quotient depends only on the ordinate. -/
private theorem moving_angular_cross_zero (point : Point Rational) :
    ((movingAngularPartials.get 0).get 1).eval (Point.environment point) = 0 ∧
      ((movingAngularPartials.get 1).get 0).eval (Point.environment point) = 0 := by
  constructor
  · rewrite [moving_angular_partial_original, eval_derivative]
    have numerator : (Sparse.derivative 0 (movingAngularForms.get 1).numerator).terms =
        (Sparse.zero : Sparse Rational 2).terms := by decide
    have denominator : (Sparse.derivative 0 (movingAngularForms.get 1).denominator).terms =
        (Sparse.zero : Sparse Rational 2).terms := by decide
    rewrite [Sparse.eval_eq_of_terms_eq (Point.environment point) numerator,
      Sparse.eval_eq_of_terms_eq (Point.environment point) denominator, Sparse.eval_zero]
    change (0 * _ - _ * 0) / _ = (0 : Rational)
    have zero : (0 : Rational) * (movingAngularForms.get 1).denominator.eval (Point.environment point) -
        (movingAngularForms.get 1).numerator.eval (Point.environment point) * 0 = 0 := by ring1
    rewrite [zero, Fraction.Field.zero_div_direct]
    rfl
  · rewrite [moving_angular_partial_original]
    exact derivative_eval_constant 1 (Point.environment point) 0

/-- Retain the actual cross-partial bank of the genuine moving-connection expressions once. -/
private def movingPartials : VectorData (VectorData (RationalFunction 2) 2) 2 :=
  vectorOfFn fun direction => vectorOfFn fun component => (movingForms.get component).derivative direction

/-- Each actual moving partial differentiates its same retained form coefficient. -/
private theorem moving_partial_original (direction component : Fin 2) :
    (movingPartials.get direction).get component = (movingForms.get component).derivative direction := by
  rewrite [show movingPartials.get direction = _ from vectorOfFn_apply _ direction]
  exact vectorOfFn_apply _ component

/-- The moving frame's actual exterior expression consumes its same retained cross-partial bank. -/
private def movingExterior := RationalFunction.sub ((movingPartials.get 0).get 1) ((movingPartials.get 1).get 0)

/-- The genuine moving-frame exterior density is unchanged on the same original metric domain.

The angular exterior is derived from the actual sparse partial tables.
Consequently the original curvature density and both original area source
programs remain valid; no area is assigned from a seam or source sum.
-/
private theorem moving_exterior_value (point : Point Rational) (admitted : metric.Admitted point) :
    movingExterior.eval (Point.environment point) = scaled.exteriorCoefficient.eval (Point.environment point) := by
  have firstDefined : ((movingPartials.get 0).get 1).Defined (Point.environment point) := by
    rewrite [moving_partial_original]
    exact defined_derivative 0 (Point.environment point) (movingForms.get 1) (moving_form_defined point admitted 1)
  have secondDefined : ((movingPartials.get 1).get 0).Defined (Point.environment point) := by
    rewrite [moving_partial_original]
    exact defined_derivative 1 (Point.environment point) (movingForms.get 0) (moving_form_defined point admitted 0)
  have angularFirst : ((movingAngularForms.get 1).derivative 0).eval (Point.environment point) = 0 := by
    have original := (moving_angular_cross_zero point).1
    rewrite [moving_angular_partial_original] at original
    exact original
  have angularSecond : ((movingAngularForms.get 0).derivative 1).eval (Point.environment point) = 0 := by
    have original := (moving_angular_cross_zero point).2
    rewrite [moving_angular_partial_original] at original
    exact original
  have first : ((movingPartials.get 0).get 1).eval (Point.environment point) =
      ((scaled.forms.get 1).derivative 0).eval (Point.environment point) := by
    rewrite [moving_partial_original, moving_forms_original]
    have sum := derivative_eval_add 0 (Point.environment point) (scaled.forms.get 1) (movingAngularForms.get 1)
      (scaled.forms_defined point admitted admitted.1.1 1) (moving_angular_defined point 1)
    exact sum.trans (by rewrite [angularFirst]; ring1)
  have second : ((movingPartials.get 1).get 0).eval (Point.environment point) =
      ((scaled.forms.get 0).derivative 1).eval (Point.environment point) := by
    rewrite [moving_partial_original, moving_forms_original]
    have sum := derivative_eval_add 1 (Point.environment point) (scaled.forms.get 0) (movingAngularForms.get 0)
      (scaled.forms_defined point admitted admitted.1.1 0) (moving_angular_defined point 0)
    exact sum.trans (by rewrite [angularSecond]; ring1)
  change (RationalFunction.sub ((movingPartials.get 0).get 1) ((movingPartials.get 1).get 0)).eval
    (Point.environment point) = _
  rewrite [eval_sub (Point.environment point) _ _ firstDefined secondDefined, first, second]
  have original := scaled.exteriorCoefficient_eq
  have left := scaled.derivatives_defined point admitted admitted.1.1 0 1
  have right := scaled.derivatives_defined point admitted admitted.1.1 1 0
  rewrite [original, eval_sub (Point.environment point) _ _ left right,
    scaled.derivatives_eq 0 1, scaled.derivatives_eq 1 0]
  rfl

/-- Fold the four retained actual moving-connection heads once in their original positive side order. -/
@[expose] public def movingOutput := Coherent.Additive.Sum.sumList
  ([0, 1, 2, 3].map (fun side : Fin 4 => movingObservations.get side))

/-- The new whole fold retains the actual original moving source word. -/
public theorem moving_output_original : movingOutput =
    RefinementProgram.outputSum (Family.sidePrograms movingPrograms) := by
  change CoherentNamed.add (movingObservations.get 0)
    (CoherentNamed.add (movingObservations.get 1)
      (CoherentNamed.add (movingObservations.get 2)
        (CoherentNamed.add (movingObservations.get 3) (CoherentNamed.Coherence.exact 0)))) = _
  rewrite [moving_observation_original 0, moving_observation_original 1,
    moving_observation_original 2, moving_observation_original 3]
  rfl

/-- The local additive comparison retains its three actual supplied aggregate observations. -/
public abbrev MovingLocalAddition :=
  { retained : RefinementProgram.OutputSumAddition movingPrograms.get
      (fun side => (programs.get 0).get side) angularPrograms.get [0, 1, 2, 3] //
    retained.first = movingOutput ∧ retained.second = sideOutputs.get 0 ∧ retained.third = angularOutput }

/-- Derive local source addition while adopting all three supplied whole folds and their original head observations. -/
@[expose] public def movingLocalAddition : MovingLocalAddition :=
  let retained := RefinementProgram.outputSum_add_ofObservations movingPrograms.get
    (fun side => (programs.get 0).get side) angularPrograms.get movingObservations.get
    (fun side => (sideObservations.get 0).get side) angularObservations.get moving_observation_original
    (side_observation_original 0) angular_observation_original [0, 1, 2, 3]
    (fun side _ => moving_source_addition side)
  ⟨retained.ofOutputs movingOutput (sideOutputs.get 0) angularOutput moving_output_original
      (side_output_original 0) angular_output_original,
    retained.ofOutputs_outputs movingOutput (sideOutputs.get 0) angularOutput moving_output_original
      (side_output_original 0) angular_output_original⟩

/-- Genuine reversed-source FTC identifies the actual new local boundary with the unchanged old boundary. -/
public def moving_boundary_original : Equivalence.NamedEquivalent movingOutput.name (sideOutputs.get 0).name := by
  let first := movingLocalAddition.val.first
  let second := movingLocalAddition.val.second
  let third := movingLocalAddition.val.third
  have firstRead : Equivalence.NamedEquivalent movingOutput.name first.name :=
    Eq.ndrec (motive := fun output => Equivalence.NamedEquivalent movingOutput.name output.name)
      (Equivalence.NamedEquivalent.refl _) movingLocalAddition.property.1.symm
  have secondRead : Equivalence.NamedEquivalent second.name (sideOutputs.get 0).name :=
    Eq.ndrec (motive := fun output => Equivalence.NamedEquivalent second.name output.name)
      (Equivalence.NamedEquivalent.refl _) movingLocalAddition.property.2.1
  have thirdRead : Equivalence.NamedEquivalent third.name angularOutput.name :=
    Eq.ndrec (motive := fun output => Equivalence.NamedEquivalent third.name output.name)
      (Equivalence.NamedEquivalent.refl _) movingLocalAddition.property.2.2
  have actual : Equivalence.NamedEquivalent first.name (CoherentNamed.add second third).name :=
    movingLocalAddition.val.equivalent
  exact firstRead.trans (actual.trans
    ((Congruence.coherentAdd_respects second (sideOutputs.get 0) third angularOutput secondRead thirdRead).trans
      ((Congruence.coherentAdd_respects (sideOutputs.get 0) (sideOutputs.get 0) angularOutput
        (CoherentNamed.Coherence.exact 0) (Equivalence.NamedEquivalent.refl _) angular_output_zero).trans
          (Arithmetic.Add.coherentAdd_zero_right (sideOutputs.get 0)))))

/-- The local Stokes view retains both actual supplied area and moving-boundary cache identities. -/
public abbrev MovingLocalStokes :=
  { retained : Family.SourceComparison (areaPrograms.get 0) movingPrograms //
    retained.area = (localComparisons.get 0).area ∧ retained.sides = movingOutput }

/-- Adopt the SAME original area cache in the actual moving-frame cell's independently derived local Stokes comparison.

The new boundary is built from genuinely admitted rational quotients and
actual forward/reversed angular programs. Its equality to the unchanged
area observation follows from finite FTC and the original local Green proof;
neither a target balance nor an angular zero reading is an input.
-/
@[expose] public def movingLocalStokes : MovingLocalStokes :=
  let comparison := (localComparisons.get 0).comparison.trans (by
    have original := (localComparisons.get 0).sides_eq.trans (side_output_original 0).symm
    have adopted := Eq.ndrec
      (motive := fun output => Equivalence.NamedEquivalent (localComparisons.get 0).sides.name output.name)
      (Equivalence.NamedEquivalent.refl _) original
    exact adopted.trans moving_boundary_original.symm)
  ⟨Family.SourceComparison.ofOutputs (localComparisons.get 0).area movingOutput
      (localComparisons.get 0).area_eq moving_output_original comparison,
    Family.SourceComparison.ofOutputs_outputs (localComparisons.get 0).area movingOutput
      (localComparisons.get 0).area_eq moving_output_original comparison⟩

/-- Retain the four new moving-frame sources and the exact unchanged original cell-one source bank. -/
@[expose] public def movingAllPrograms : VectorData (VectorData RefinementProgram 4) 2 :=
  .cons movingPrograms (.cons (programs.get 1) .nil)

/-- Keep both original local area owners, replacing only cell zero's independently admitted side comparison. -/
@[expose] public def movingLocalComparisons : Family.SourceComparison.Bank areaPrograms movingAllPrograms :=
  .cons movingLocalStokes.val (.cons (curvatureSources.bank.get 1) .nil)

/-- Read the original independently admitted local area output unchanged in both actual cells. -/
private theorem moving_local_area_original (cell : Fin 2) :
    (movingLocalComparisons.get cell).area = (localComparisons.get cell).area :=
  (movingLocalComparisons.get cell).area_eq.trans (localComparisons.get cell).area_eq.symm

/-- The retained local addition is the original three-source construction. -/
private theorem moving_addition_construction :
    Family.SourceComparison.AdditionConstruction
      (common := programs.get 0) (changed := movingPrograms) (correction := angularPrograms)
      (fun side => RationalForm.coefficient movingForms ((curves.get 0).get side) ((differentials.get 0).get side))
      (fun side => RationalForm.coefficient scaled.forms ((curves.get 0).get side) ((differentials.get 0).get side))
      (fun side time => (angularExpressions.get side).eval ⟨time, 0⟩)
      moving_admitted (scaled_admitted 0) angular_admitted (moving_form_coefficient 0)
      movingObservations (sideObservations.get 0) angularObservations
      moving_observation_original (side_observation_original 0) angular_observation_original
      movingOutput (sideOutputs.get 0) angularOutput moving_output_original (side_output_original 0)
      angular_output_original movingLocalAddition.val := by
  rfl

/-- The changed bank entry is the same closed-correction construction. -/
private theorem moving_changed_construction :
    movingLocalComparisons.get 0 = Family.SourceComparison.closedAdditionOfCache
      (common := programs.get 0) (changed := movingPrograms) (correction := angularPrograms)
      (curvatureSources.bank.get 0)
      (fun side => RationalForm.coefficient movingForms ((curves.get 0).get side) ((differentials.get 0).get side))
      (fun side => RationalForm.coefficient scaled.forms ((curves.get 0).get side) ((differentials.get 0).get side))
      (fun side time => (angularExpressions.get side).eval ⟨time, 0⟩)
      moving_admitted (scaled_admitted 0) angular_admitted (moving_form_coefficient 0)
      movingObservations (sideObservations.get 0) angularObservations
      moving_observation_original (side_observation_original 0) angular_observation_original
      movingOutput (sideOutputs.get 0) angularOutput moving_output_original (side_output_original 0)
      angular_output_original movingLocalAddition.val moving_addition_construction (constant_sample 0)
      angular_reversed_coefficient moving_zero_observation angular_zero_construction
      angular_reverse_zero angular_reverse_construction rfl angular_output_zero
      angular_cancellation_construction := by
  rewrite [curvatureSources_bank]
  rfl

/-- The unchanged cell keeps the original source program bank. -/
public theorem moving_unchanged_programs (other : Fin 2) (different : other ≠ 0) :
    programs.get other = movingAllPrograms.get other := by
  rcases cell_cases other with rfl | rfl
  · exact False.elim (different rfl)
  · rfl

/-- Reading a retained second bank entry commutes with reflexive index transport. -/
public theorem unchanged_second_entry
    (areas : VectorData CachedProgram 2) (programBanks : VectorData (VectorData RefinementProgram 4) 2)
    (first : Family.SourceComparison (areas.get 0) (programBanks.get 0))
    (second : Family.SourceComparison (areas.get 1) (programBanks.get 1))
    (same : programBanks.get 1 = programBanks.get 1) :
    ((.cons first (.cons second .nil)) : Family.SourceComparison.Bank areas programBanks).get 1 =
      Eq.ndrec (motive := fun entries => Family.SourceComparison (areas.get 1) entries) second same := by
  cases same
  rfl

/-- The unchanged cell keeps its original comparison entry. -/
private theorem moving_unchanged_entries (other : Fin 2) (different : other ≠ 0) :
    movingLocalComparisons.get other =
      Eq.ndrec (motive := fun entries => Family.SourceComparison (areaPrograms.get other) entries)
        (curvatureSources.bank.get other) (moving_unchanged_programs other different) := by
  rcases cell_cases other with rfl | rfl
  · exact False.elim (different rfl)
  · exact unchanged_second_entry areaPrograms movingAllPrograms movingLocalStokes.val
      (curvatureSources.bank.get 1) (moving_unchanged_programs 1 different)

/-- The actual moving source bank adopts its SAME closed-correction controller and both original curvature programs.

The changed entry retains the existing source-addition and angular-zero
controllers through their genuine construction equations. Cell one keeps
its literal original comparison. Both original area programs, mapped
metric meanings and actual summed caches are unchanged.
-/
public def movingCurvatureSources : Scaled.Sources (fun _ : Fin 2 => scaled)
    (fun _ => box) horizontal vertical maps.get expressions.get boundaries
    (fun _ => Family.reciprocalCurlScale data) areaPrograms movingAllPrograms :=
  Scaled.Sources.ofClosedCache curvatureSources 0 movingLocalComparisons angularPrograms
    (fun side => RationalForm.coefficient movingForms ((curves.get 0).get side) ((differentials.get 0).get side))
    (fun side => RationalForm.coefficient scaled.forms ((curves.get 0).get side) ((differentials.get 0).get side))
    (fun side time => (angularExpressions.get side).eval ⟨time, 0⟩)
    moving_admitted (scaled_admitted 0) angular_admitted (moving_form_coefficient 0)
    movingObservations (sideObservations.get 0) angularObservations
    moving_observation_original (side_observation_original 0) angular_observation_original
    movingOutput (sideOutputs.get 0) angularOutput moving_output_original (side_output_original 0)
    angular_output_original movingLocalAddition.val moving_addition_construction (constant_sample 0)
    angular_reversed_coefficient
    moving_zero_observation angular_zero_construction angular_reverse_zero angular_reverse_construction
    rfl angular_output_zero angular_cancellation_construction moving_changed_construction
    moving_unchanged_programs moving_unchanged_entries

/-- The SAME original area program admits the moving frame's actual exterior density on its original mapped cell. -/
private theorem moving_curvature_integrates : Family.Integrates (boundaries 0)
    (fun point => movingExterior.eval (Point.environment ((maps.get 0).eval ⟨point.re, point.im⟩)) *
      (expressions.get 0).determinant.eval (environment point)) (Family.reciprocalCurlScale data)
    (areaPrograms.get 0) := by
  have original := curvature_integrates 0
  refine ⟨original.nonnegative, original.scale_le, original.sample, ?_⟩
  intro stage point inside
  have positive : 0 < 1 + ((maps.get 0).eval ⟨point.re, point.im⟩).x :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1)
      ((shift_bounds 0).1.trans (image_contains 0 point inside).1)
  let image := (maps.get 0).eval ⟨point.re, point.im⟩
  have density : movingExterior.eval (Point.environment image) =
      -scaled.curvatureCoefficient.eval (Point.environment image) :=
    (moving_exterior_value image (metric_admitted image positive)).trans
      ((scaled_exterior image positive).trans (original_curvature_density image positive))
  rewrite [density]
  exact original.residual stage point inside

/-- The unchanged original intrinsic geodesic coefficient equals its actual canonical-frame connection contraction. -/
private theorem moving_geodesic_original (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) : geodesicCoefficient 0 side time =
    RationalForm.coefficient scaled.forms ((curves.get 0).get side) ((differentials.get 0).get side) time := by
  let admitted := side_metric_admitted 0 side time lower upper
  let data := Field.Differential.ofPoint metricPartials
    ⟨(((curves.get 0).get side).point time).re, (((curves.get 0).get side).point time).im⟩ admitted
  let connection := Metric.Connection.ofDifferential data
  let differential := Connection.Differential.ofConnection connectionExpressions data rfl connection
  have actual := Connection.Geodesic.curve_decomposition (factor := metricFactor) ((differentials.get 0).get side)
    ((tangentPreparations.get 0).get side) (tangentCurves_original 0 side) time differential scaled
    (curve_defined 0 side time lower upper) (side_tangent_nonzero 0 side time lower upper)
  rewrite [tangent_ordinary_coefficient, Basic.zero_add] at actual
  exact actual

/-- The actual moving tangent and moving connection decompose the SAME original intrinsic geodesic coefficient. -/
private theorem moving_geodesic_coefficients (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) : geodesicCoefficient 0 side time =
    (⟨Turn.Differential.eta
      (⟨((movingTangentCurves.get side).point time).re,
        ((movingTangentCurves.get side).point time).im⟩ : Pair Rational 1)
      ⟨((movingTangentDifferentials.get side).tangent time).re,
        ((movingTangentDifferentials.get side).tangent time).im⟩, 0⟩ : Canonical) +
      RationalForm.coefficient movingForms ((curves.get 0).get side) ((differentials.get 0).get side) time := by
  rewrite [moving_geodesic_original side time lower upper, moving_tangent_eta side time lower upper,
    moving_form_coefficient 0 side time lower upper, angular_expression_value side time lower upper]
  apply Canonical.ext <;> (simp only [Basic.add_re, Basic.add_im]; ring1)

/-- The actual moving Gram frame reads the retained rotated tangent curve up to its same positive metric density.

The point belongs to the same original physical side. Both original
quotient factors remain visible; this equality identifies the actual frame
coordinates rather than attaching a rotation to an unrelated chart owner.
-/
public theorem moving_frame_tangent (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1)
    {admitted : metric.Admitted
      ⟨(((curves.get 0).get side).point time).re, (((curves.get 0).get side).point time).im⟩}
    (data : Field.Differential metric _ admitted) :
    Point.Vector.transform (movingFrame data).map.matrix
      ⟨(((differentials.get 0).get side).tangent time).re,
        (((differentials.get 0).get side).tangent time).im⟩ =
    Point.Vector.scale (metricDensity.eval (Point.environment
      ⟨(((curves.get 0).get side).point time).re, (((curves.get 0).get side).point time).im⟩))
      ⟨((movingTangentCurves.get side).point time).re, ((movingTangentCurves.get side).point time).im⟩ := by
  rewrite [moving_frame_matrix, moving_tangent_curve_original,
    RationalCurve.point_mul _ _ _ (conjugate_axis_defined side time)
      (tangent_curve_defined 0 side time lower upper), conjugate_axis_point,
    ← side_ordinate 0 side time lower upper, tangent_curve_point]
  apply Point.ext <;>
    dsimp only [Point.Vector.transform, Point.Vector.scale, Matrix.scalarScale,
      Basic.mul_re, Basic.mul_im, Canonical.conj] <;> ring1

/-- Retain the same already supplied kernel program's geometric view once for operational separation. -/
@[expose] public def movingKernelGeometric := cornerKernelProgram.geometric

/-- The actual internal angular source is operationally nonzero by genuine finite kernel samples. -/
private theorem moving_angular_nonzero : ¬ Equivalence.Zero.IsZero cornerKernelObservation :=
  Circle.Source.output_not_isZero_ofOutput cornerKernelObservation rfl movingKernelGeometric rfl

/-- Adopt the actual independent moving observations and the unchanged original cell-one observations. -/
private def frameObservations : VectorData (VectorData CoherentNamed 4) 2 :=
  .cons movingObservations (.cons (sideObservations.get 1) .nil)

/-- The signed frame charge uses the genuine traversed angular programs on cell zero and zero on cell one. -/
public def frameAngularPrograms : VectorData (VectorData RefinementProgram 4) 2 :=
  .cons angularPrograms (.cons (vectorOfFn fun _ => ordinaryProgram) .nil)

/-- Keep the actual forward/reversed angular observations and the same original zero observation. -/
private def frameAngularObservations : VectorData (VectorData CoherentNamed 4) 2 :=
  .cons angularObservations (.cons (vectorOfFn fun _ => ordinaryObservation) .nil)

/-- Materialize four actual signed ordinary programs from the checked moving-tangent coefficient once. -/
private def rotatedOrdinaryPrograms : VectorData RefinementProgram 4 :=
  vectorOfFn fun side => (angularPrograms.get side).scale (-1)

/-- Materialize each actual rotated ordinary source output once outside all comparison readers. -/
private def rotatedOrdinaryObservations : VectorData CoherentNamed 4 :=
  vectorOfFn fun side => (rotatedOrdinaryPrograms.get side).output

/-- Preserve the moving ordinary programs and the unchanged original second-cell ordinary program. -/
public def frameOrdinaryPrograms : VectorData (VectorData RefinementProgram 4) 2 :=
  .cons rotatedOrdinaryPrograms (.cons (vectorOfFn fun _ => ordinaryProgram) .nil)

/-- Retain the corresponding actual original ordinary observations at every occurrence. -/
private def frameOrdinaryObservations : VectorData (VectorData CoherentNamed 4) 2 :=
  .cons rotatedOrdinaryObservations (.cons (vectorOfFn fun _ => ordinaryObservation) .nil)

attribute [local irreducible] movingObservations angularObservations angularPrograms sideObservations
  programs ordinaryProgram in
/-- Each bounded occurrence reads the same stored chart, angular and ordinary program output. -/
private theorem frame_observation_original (cell : Fin 2) (side : Fin 4) :
    (frameObservations.get cell).get side = ((movingAllPrograms.get cell).get side).output ∧
      (frameAngularObservations.get cell).get side = ((frameAngularPrograms.get cell).get side).output ∧
      (frameOrdinaryObservations.get cell).get side = ((frameOrdinaryPrograms.get cell).get side).output := by
  rcases cell_cases cell with rfl | rfl
  · refine ⟨moving_observation_original side, angular_observation_original side, ?_⟩
    exact vectorOfFn_apply (fun side => (rotatedOrdinaryPrograms.get side).output) side
  · refine ⟨side_observation_original 1 side, ?_, ?_⟩
    · change (vectorOfFn fun _ => ordinaryObservation).get side =
        ((vectorOfFn fun _ => ordinaryProgram).get side).output
      rewrite [vectorOfFn_apply, vectorOfFn_apply]
      rfl
    · change (vectorOfFn fun _ => ordinaryObservation).get side =
        ((vectorOfFn fun _ => ordinaryProgram).get side).output
      rewrite [vectorOfFn_apply, vectorOfFn_apply]
      rfl

/-- The actual per-occurrence chart/common/angular comparison retains all three original observations. -/
private abbrev FrameSourceAddition (cell : Fin 2) (side : Fin 4) := Equivalence.NamedEquivalent
    ((frameObservations.get cell).get side).name
    (CoherentNamed.add ((sideObservations.get cell).get side)
      ((frameAngularObservations.get cell).get side)).name

attribute [local irreducible] movingObservations angularObservations sideObservations in
/-- Construct the two independently derived comparison families with executable original vector indices. -/
private def frameSourceAdditions : DependentVector (fun cell => ∀ side, FrameSourceAddition cell side) :=
  .cons (fun side => moving_source_addition side) (.cons (fun side => by
    change Equivalence.NamedEquivalent ((sideObservations.get 1).get side).name
      (CoherentNamed.add ((sideObservations.get 1).get side)
        ((vectorOfFn fun _ => ordinaryObservation).get side)).name
    rewrite [vectorOfFn_apply]
    exact (scaled_admitted 1 side).add_output_equivalent_ofOutputs (scaled_admitted 1 side)
      (constant_admitted 0) (fun _ _ _ => (Basic.add_zero _).symm)
      ((sideObservations.get 1).get side) ((sideObservations.get 1).get side) ordinaryObservation
      (side_observation_original 1 side) (side_observation_original 1 side) rfl) .nil)

/-- Read the actual retained per-occurrence chart/common/angular comparison without rebuilding either program bank. -/
private def frame_source_addition (occurrence : Fin 2 × Fin 4) :
    FrameSourceAddition occurrence.1 occurrence.2 := frameSourceAdditions.get occurrence.1 occurrence.2

/-- Read the genuine moving-tangent angular coefficient or the unchanged original tangent preparation. -/
private def frameOrdinaryCoefficient (cell : Fin 2) (side : Fin 4) (time : Rational) : Canonical :=
  if cell.val = 0 then
    ⟨Turn.Differential.eta
      (⟨((movingTangentCurves.get side).point time).re,
        ((movingTangentCurves.get side).point time).im⟩ : Pair Rational 1)
      ⟨((movingTangentDifferentials.get side).tangent time).re,
        ((movingTangentDifferentials.get side).tangent time).im⟩, 0⟩
  else ((tangentPreparations.get cell).get side).turningCoefficient 1 time

/-- Read the actual original chart form on its same physical side and supplied differential. -/
private def frameConnectionCoefficient (cell : Fin 2) (side : Fin 4) : Rational → Canonical :=
  RationalForm.coefficient (if cell.val = 0 then movingForms else scaled.forms)
    ((curves.get cell).get side) ((differentials.get cell).get side)

/-- Both chart families independently admit their actual physical connection coefficients. -/
private theorem frame_connection_admitted (cell : Fin 2) (side : Fin 4) :
    ((movingAllPrograms.get cell).get side).Admits (frameConnectionCoefficient cell side) := by
  rcases cell_cases cell with rfl | rfl
  · exact moving_admitted side
  · exact scaled_admitted 1 side

/-- The same retained ordinary program banks admit their actual original moving or fixed tangent coefficient. -/
private theorem frame_ordinary_admitted (cell : Fin 2) (side : Fin 4) :
    ((frameOrdinaryPrograms.get cell).get side).Admits (frameOrdinaryCoefficient cell side) := by
  rcases cell_cases cell with rfl | rfl
  · have original := moving_ordinary_admitted side
    change ((vectorOfFn fun side => (angularPrograms.get side).scale (-1)).get side).Admits _
    rewrite [vectorOfFn_apply]
    exact original
  · change ((vectorOfFn fun _ => ordinaryProgram).get side).Admits _
    rewrite [vectorOfFn_apply]
    exact ordinary_admitted (1, side)

/-- The intrinsic geodesic coefficient splits into genuine moving ordinary and chart connection coefficients. -/
private theorem frame_geodesic_coefficients (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) : geodesicCoefficient cell side time =
      frameOrdinaryCoefficient cell side time + frameConnectionCoefficient cell side time := by
  rcases cell_cases cell with rfl | rfl
  · exact moving_geodesic_coefficients side time lower upper
  · let admitted := side_metric_admitted 1 side time lower upper
    let data := Field.Differential.ofPoint metricPartials
      ⟨(((curves.get 1).get side).point time).re, (((curves.get 1).get side).point time).im⟩ admitted
    let connection := Metric.Connection.ofDifferential data
    let differential := Connection.Differential.ofConnection connectionExpressions data rfl connection
    exact Connection.Geodesic.curve_decomposition ((differentials.get 1).get side)
      ((tangentPreparations.get 1).get side) (tangentCurves_original 1 side) time differential scaled
      (curve_defined 1 side time lower upper) (side_tangent_nonzero 1 side time lower upper)

/-- Actual independent admissions derive the three physical geodesic/ordinary/chart observations at each occurrence. -/
private def frame_boundary_addition (occurrence : Fin 2 × Fin 4) : Equivalence.NamedEquivalent
    ((sideObservations.get occurrence.1).get occurrence.2).name
    (CoherentNamed.add ((frameOrdinaryObservations.get occurrence.1).get occurrence.2)
      ((frameObservations.get occurrence.1).get occurrence.2)).name :=
  (geodesic_admitted occurrence.1 occurrence.2).add_output_equivalent_ofOutputs
    (frame_ordinary_admitted occurrence.1 occurrence.2) (frame_connection_admitted occurrence.1 occurrence.2)
    (frame_geodesic_coefficients occurrence.1 occurrence.2)
    ((sideObservations.get occurrence.1).get occurrence.2)
    ((frameOrdinaryObservations.get occurrence.1).get occurrence.2)
    ((frameObservations.get occurrence.1).get occurrence.2)
    (side_observation_original occurrence.1 occurrence.2)
    (frame_observation_original occurrence.1 occurrence.2).2.2
    (frame_observation_original occurrence.1 occurrence.2).1

/-- Fold actual chart, angular and ordinary head observations once in the supplied original occurrence order. -/
public def frameWordOutputs (word : List (Fin 2 × Fin 4)) : CoherentNamed × CoherentNamed × CoherentNamed :=
  ⟨Coherent.Additive.Sum.sumList
      (word.map (fun occurrence => (frameObservations.get occurrence.1).get occurrence.2)),
    Coherent.Additive.Sum.sumList
      (word.map (fun occurrence => (frameAngularObservations.get occurrence.1).get occurrence.2)),
    Coherent.Additive.Sum.sumList
      (word.map (fun occurrence => (frameOrdinaryObservations.get occurrence.1).get occurrence.2))⟩

/-- Each actual three-fold cache retains its three exact original ordered program words. -/
private theorem frame_word_original : ∀ word : List (Fin 2 × Fin 4),
    (frameWordOutputs word).1 = RefinementProgram.outputSum
      (word.map (Family.SourceComparison.occurrenceProgram movingAllPrograms)) ∧
    (frameWordOutputs word).2.1 = RefinementProgram.outputSum
      (word.map (Family.SourceComparison.occurrenceProgram frameAngularPrograms)) ∧
    (frameWordOutputs word).2.2 = RefinementProgram.outputSum
      (word.map (Family.SourceComparison.occurrenceProgram frameOrdinaryPrograms))
  | [] => ⟨rfl, rfl, rfl⟩
  | occurrence :: remaining =>
      let head := frame_observation_original occurrence.1 occurrence.2
      let tail := frame_word_original remaining
      ⟨congrArg₂ CoherentNamed.add head.1 tail.1,
        congrArg₂ CoherentNamed.add head.2.1 tail.2.1,
        congrArg₂ CoherentNamed.add head.2.2 tail.2.2⟩

/-- Retain all eight actual chart/angular/ordinary occurrence folds once. -/
@[expose] public def movingFullOutputs := frameWordOutputs (Family.SourceComparison.occurrences cells [0, 1])

/-- Retain the same six actual outer chart/angular/ordinary occurrence folds once. -/
public def movingOuterOutputs := frameWordOutputs outer

/-- The finite frame-source result adopts its actual chart/angular and original common-physical whole folds. -/
public abbrev FrameAddition (word : List (Fin 2 × Fin 4)) (views : CoherentNamed × CoherentNamed × CoherentNamed)
    (common : CoherentNamed) :=
  { retained : RefinementProgram.OutputSumAddition (Family.SourceComparison.occurrenceProgram movingAllPrograms)
      (Family.SourceComparison.occurrenceProgram programs)
      (Family.SourceComparison.occurrenceProgram frameAngularPrograms) word //
    retained.first = views.1 ∧ retained.second = common ∧ retained.third = views.2.1 }

/-- Genuine per-occurrence physical source laws derive signed frame addition on supplied whole-fold caches. -/
private def frameAddition (word : List (Fin 2 × Fin 4)) (views : CoherentNamed × CoherentNamed × CoherentNamed)
    (views_eq : views = frameWordOutputs word) (common : CoherentNamed)
    (common_eq : common = RefinementProgram.outputSum
      (word.map (Family.SourceComparison.occurrenceProgram programs))) :
    FrameAddition word views common := by
  let actual := Family.SourceComparison.occurrenceProgram movingAllPrograms
  let physical := Family.SourceComparison.occurrenceProgram programs
  let angular := Family.SourceComparison.occurrenceProgram frameAngularPrograms
  let retained := RefinementProgram.outputSum_add_ofObservations actual physical angular
    (fun occurrence => (frameObservations.get occurrence.1).get occurrence.2)
    (fun occurrence => (sideObservations.get occurrence.1).get occurrence.2)
    (fun occurrence => (frameAngularObservations.get occurrence.1).get occurrence.2)
    (fun occurrence => (frame_observation_original occurrence.1 occurrence.2).1)
    (fun occurrence => side_observation_original occurrence.1 occurrence.2)
    (fun occurrence => (frame_observation_original occurrence.1 occurrence.2).2.1)
    word (fun occurrence _ => frame_source_addition occurrence)
  have first := (congrArg Prod.fst views_eq).trans (frame_word_original word).1
  have last := (congrArg (fun value : CoherentNamed × CoherentNamed × CoherentNamed => value.2.1) views_eq).trans
    (frame_word_original word).2.1
  exact ⟨retained.ofOutputs views.1 common views.2.1 first common_eq last,
    retained.ofOutputs_outputs views.1 common views.2.1 first common_eq last⟩

/-- The full actual frame bank adopts the original already summed physical inventory. -/
public def movingFullFrame := frameAddition (Family.SourceComparison.occurrences cells [0, 1])
  movingFullOutputs rfl summed.sides full_output_original

/-- The actual outer frame bank adopts the original physical outer fold and its genuine nonzero angular word. -/
public def movingOuterFrame := frameAddition outer movingOuterOutputs rfl outerOutput outer_output_original

/-- The actual boundary result keeps the same geodesic output and both rotated-ordinary and moving-connection folds. -/
public abbrev MovingBoundarySources :=
  { retained : RefinementProgram.OutputSumAddition (Family.SourceComparison.occurrenceProgram programs)
      (Family.SourceComparison.occurrenceProgram frameOrdinaryPrograms)
      (Family.SourceComparison.occurrenceProgram movingAllPrograms) outer //
    retained.first = outerOutput ∧ retained.second = movingOuterOutputs.2.2 ∧
      retained.third = movingOuterOutputs.1 }

/-- Genuine admissions derive the actual boundary decomposition over retained source caches. -/
public def movingBoundarySources : MovingBoundarySources :=
  let retained := RefinementProgram.outputSum_add_ofObservations
    (Family.SourceComparison.occurrenceProgram programs)
    (Family.SourceComparison.occurrenceProgram frameOrdinaryPrograms)
    (Family.SourceComparison.occurrenceProgram movingAllPrograms)
    (fun occurrence => (sideObservations.get occurrence.1).get occurrence.2)
    (fun occurrence => (frameOrdinaryObservations.get occurrence.1).get occurrence.2)
    (fun occurrence => (frameObservations.get occurrence.1).get occurrence.2)
    (fun occurrence => side_observation_original occurrence.1 occurrence.2)
    (fun occurrence => (frame_observation_original occurrence.1 occurrence.2).2.2)
    (fun occurrence => (frame_observation_original occurrence.1 occurrence.2).1)
    outer (fun occurrence _ => frame_boundary_addition occurrence)
  ⟨retained.ofOutputs outerOutput movingOuterOutputs.2.2 movingOuterOutputs.1 outer_output_original
      (frame_word_original outer).2.2 (frame_word_original outer).1,
    retained.ofOutputs_outputs outerOutput movingOuterOutputs.2.2 movingOuterOutputs.1 outer_output_original
      (frame_word_original outer).2.2 (frame_word_original outer).1⟩

/-- Repeated original zero-source occurrences have a genuine zero output by their retained local FTC comparison. -/
private def repeated_ordinary_zero : (word : List (Fin 2 × Fin 4)) → Equivalence.NamedEquivalent
    (Coherent.Additive.Sum.sumList (word.map (fun _ => ordinaryObservation))).name
      (CoherentNamed.Coherence.exact 0).name
  | [] => Equivalence.NamedEquivalent.refl _
  | _ :: remaining =>
      (Congruence.coherentAdd_respects ordinaryObservation (CoherentNamed.Coherence.exact 0)
        (Coherent.Additive.Sum.sumList (remaining.map (fun _ => ordinaryObservation)))
        (CoherentNamed.Coherence.exact 0) moving_zero_observation (repeated_ordinary_zero remaining)).trans
          (Arithmetic.Add.coherentAdd_zero_left (CoherentNamed.Coherence.exact 0))

/-- The actual eight-occurrence angular inventory is zero by genuine local reversed-source FTC. -/
private def moving_inventory_zero : Equivalence.NamedEquivalent movingFullOutputs.2.1.name
    (CoherentNamed.Coherence.exact 0).name := by
  let first := [angularObservations.get 0, angularObservations.get 1,
    angularObservations.get 2, angularObservations.get 3]
  let remaining : List (Fin 2 × Fin 4) := [(1, 0), (1, 1), (1, 2), (1, 3)]
  let zero := CoherentNamed.Coherence.exact 0
  have derived := (Coherent.Additive.Sum.sumList_append first
    (remaining.map (fun _ => ordinaryObservation))).trans
      ((Congruence.coherentAdd_respects angularOutput zero
        (Coherent.Additive.Sum.sumList (remaining.map (fun _ => ordinaryObservation))) zero
        angular_output_zero (repeated_ordinary_zero remaining)).trans
          (Arithmetic.Add.coherentAdd_zero_left zero))
  exact (Equivalence.NamedEquivalent.refl movingFullOutputs.2.1.name).trans derived

/-- Retained full-frame addition is a comparison between the three actual supplied chart/common/angular folds. -/
private def moving_full_addition : Equivalence.NamedEquivalent movingFullOutputs.1.name
    (CoherentNamed.add summed.sides movingFullOutputs.2.1).name := by
  let retained := movingFullFrame.val
  have first := Eq.ndrec
    (motive := fun output : CoherentNamed => Equivalence.NamedEquivalent movingFullOutputs.1.name output.name)
    (Equivalence.NamedEquivalent.refl movingFullOutputs.1.name) movingFullFrame.property.1.symm
  have second := Eq.ndrec
    (motive := fun output : CoherentNamed => Equivalence.NamedEquivalent retained.second.name output.name)
    (Equivalence.NamedEquivalent.refl retained.second.name) movingFullFrame.property.2.1
  have third := Eq.ndrec
    (motive := fun output : CoherentNamed => Equivalence.NamedEquivalent retained.third.name output.name)
    (Equivalence.NamedEquivalent.refl retained.third.name) movingFullFrame.property.2.2
  exact first.trans (retained.equivalent.trans
    (Congruence.coherentAdd_respects retained.second summed.sides retained.third movingFullOutputs.2.1 second third))

/-- The original summed area and actual new full boundary remain supplied aggregate caches of the same local bank. -/
public abbrev MovingSum :=
  { retained : Family.SourceComparison.SumComparison movingLocalComparisons [0, 1] //
    retained.area = summed.area ∧ retained.sides = movingFullOutputs.1 }

/-- The two actual local banks retain the same original ordered area-program observations. -/
public theorem moving_sum_area : summed.area = Coherent.Additive.Sum.sumList
    ([0, 1].map (fun cell : Fin 2 => (movingLocalComparisons.get cell).area)) :=
  (Family.SourceComparison.SumComparison.area_eq
    (locals := localComparisons) (indices := [0, 1]) summed).trans
      ((Family.SourceComparison.Bank.area_word_eq localComparisons [0, 1]).trans
        (Family.SourceComparison.Bank.area_word_eq movingLocalComparisons [0, 1]).symm)

/-- The new full chart observation keeps the exact original flattened two-cell side-program word. -/
public theorem moving_sum_sides : movingFullOutputs.1 = RefinementProgram.outputSum
    ([0, 1].flatMap (fun cell : Fin 2 => Family.sidePrograms (movingAllPrograms.get cell))) :=
  (frame_word_original (Family.SourceComparison.occurrences cells [0, 1])).1.trans
    (congrArg RefinementProgram.outputSum
      (Family.SourceComparison.occurrences_programs cells movingAllPrograms [0, 1]))

/-- Genuine frame addition and local angular FTC identify the original area with the actual new chart inventory. -/
public def moving_sum_comparison : Equivalence.NamedEquivalent summed.area.name movingFullOutputs.1.name :=
  let zero := CoherentNamed.Coherence.exact 0
  let removeAngular := moving_full_addition.trans
    ((Congruence.coherentAdd_respects summed.sides summed.sides movingFullOutputs.2.1 zero
      (Equivalence.NamedEquivalent.refl _) moving_inventory_zero).trans
        (Arithmetic.Add.coherentAdd_zero_right summed.sides))
  (Family.SourceComparison.SumComparison.comparison
    (locals := localComparisons) (indices := [0, 1]) summed).trans removeAngular.symm

/-- Adopt the original area and actual full chart inventory using independently proved finite readbacks. -/
@[expose] public def movingSummed : MovingSum :=
  ⟨Family.SourceComparison.SumComparison.ofOutputs
      (locals := movingLocalComparisons) (indices := [0, 1])
      summed.area movingFullOutputs.1 moving_sum_area moving_sum_sides moving_sum_comparison,
    Family.SourceComparison.SumComparison.ofOutputs_outputs
      (locals := movingLocalComparisons) (indices := [0, 1])
      summed.area movingFullOutputs.1 moving_sum_area moving_sum_sides moving_sum_comparison⟩

/-- The full varying-frame target keeps actual rotated ordinary, corner, outer angular and full angular observations. -/
@[expose]
public def movingFrameTarget := CoherentNamed.add (CoherentNamed.add movingOuterOutputs.2.2 cornerKernelOutput)
  (CoherentNamed.add movingOuterOutputs.2.1 (CoherentNamed.neg movingFullOutputs.2.1))

/-- Actual finite incidence and genuine reverse physical sides sew the two varying-frame cells with their signed charge.

The original area, physical geodesic and corner observations are unchanged.
The target retains the real rotated tangent sources and the outer angular
word minus the full inventory. No inverse-plus-reverse cancellation, period,
scanner result or target global balance is an input.
-/
public def moving_frame_assembly : Equivalence.NamedEquivalent gaussBonnetOutput.name movingFrameTarget.name :=
  Scaled.Sources.assemble_frame movingCurvatureSources cells movingSummed.val
    (fun _ => scaled.forms) boundaryCurve boundaryDifferential
    (fun occurrence => curve_defined occurrence.1 occurrence.2)
    (fun occurrence => scaled_admitted occurrence.1 occurrence.2)
    (fun occurrence => (sideObservations.get occurrence.1).get occurrence.2)
    (fun occurrence => side_observation_original occurrence.1 occurrence.2)
    outer pairs incidence (by
      intro pair member
      have actual := opposite pair member
      exact ⟨actual.1, rfl, actual.2⟩)
    movingFullFrame.val movingOuterFrame.val movingBoundarySources.val
    curvatureOutput cornerKernelOutput gaussBonnetOutput movingFrameTarget
    (congrArg CoherentNamed.neg movingSummed.property.1.symm)
    (congrArg (fun output => CoherentNamed.add (CoherentNamed.add curvatureOutput output) cornerKernelOutput)
      movingBoundarySources.property.1.symm)
    (congrArg₂ CoherentNamed.add
      (congrArg (fun output => CoherentNamed.add output cornerKernelOutput) movingBoundarySources.property.2.1.symm)
      (congrArg₂ CoherentNamed.add movingOuterFrame.property.2.2.symm
        (congrArg CoherentNamed.neg movingFullFrame.property.2.2.symm)))

/-- Prepending any finite list of retained zero observations leaves the actual last observation unchanged. -/
private def ordinary_prefix (word : List (Fin 2 × Fin 4)) (last : CoherentNamed) :
    Equivalence.NamedEquivalent
      (Coherent.Additive.Sum.sumList ((word.map (fun _ => ordinaryObservation)) ++ [last])).name last.name := by
  induction word with
  | nil => exact Arithmetic.Add.coherentAdd_zero_right last
  | cons entry remaining kept =>
      exact (Congruence.coherentAdd_respects ordinaryObservation (CoherentNamed.Coherence.exact 0)
        (Coherent.Additive.Sum.sumList ((remaining.map (fun _ => ordinaryObservation)) ++ [last])) last
        moving_zero_observation kept).trans (Arithmetic.Add.coherentAdd_zero_left last)

/-- The actual nonzero outer angular word is the retained genuine reverse traversal on the original left side. -/
private def moving_outer_angular : Equivalence.NamedEquivalent movingOuterOutputs.2.1.name
    reverseKernelObservation.name :=
  (Equivalence.NamedEquivalent.refl movingOuterOutputs.2.1.name).trans
    (ordinary_prefix [(0, 0), (1, 0), (1, 1), (1, 2), (0, 2)] reverseKernelObservation)

/-- Retain the actual signed angular correction after physical internal-side sewing. -/
private def movingFrameCharge := CoherentNamed.add movingOuterOutputs.2.1
  (CoherentNamed.neg movingFullOutputs.2.1)

/-- Local angular FTC leaves the actual reversed outer angular source as the signed correction. -/
private def moving_frame_charge : Equivalence.NamedEquivalent movingFrameCharge.name reverseKernelObservation.name :=
  let zero := CoherentNamed.Coherence.exact 0
  let negative := (Coherent.Additive.coherentNeg_respects movingFullOutputs.2.1 zero moving_inventory_zero).trans
    Coherent.Additive.zero_equivalent_neg_zero.symm
  (Congruence.coherentAdd_respects movingOuterOutputs.2.1 reverseKernelObservation
    (CoherentNamed.neg movingFullOutputs.2.1) zero moving_outer_angular negative).trans
      (Arithmetic.Add.coherentAdd_zero_right reverseKernelObservation)

/-- The retained reversed angular source is operationally nonzero by its actual independent reverse-FTC comparison. -/
private theorem reversed_angular_nonzero : ¬ Equivalence.Zero.IsZero reverseKernelObservation := by
  intro ⟨zero⟩
  have remove := (Congruence.coherentAdd_respects cornerKernelObservation cornerKernelObservation
    reverseKernelObservation (CoherentNamed.Coherence.exact 0) (Equivalence.NamedEquivalent.refl _) zero).trans
      (Arithmetic.Add.coherentAdd_zero_right cornerKernelObservation)
  exact moving_angular_nonzero ⟨remove.symm.trans angular_reverse_zero⟩

/-- The genuine internal frame charge is nonzero; it has not been cancelled by inverse-plus-reverse bookkeeping. -/
private theorem moving_frame_charge_nonzero : ¬ Equivalence.Zero.IsZero movingFrameCharge := by
  intro zero
  exact reversed_angular_nonzero ((Equivalence.Zero.isZero_respects moving_frame_charge).mp zero)

/-- Retain each actual moving tangent's original acceleration and cleared polynomial edge once. -/
@[expose] public def movingScanPreparations : DependentVector
    (fun side => RationalCurve.Turning.Prepared (movingTangentCurves.get side) 0 1) :=
  .ofFn fun side => RationalCurve.Turning.Prepared.ofDifferential (movingTangentDifferentials.get side) 0 1

/-- The same original tangent denominator keeps its genuine finite real coefficient table. -/
private theorem tangent_denominator_real_coefficients (side : Fin 4) :
    (Components.realPart ((tangentCurves.get 0).get side).denominator).coeffs =
      (((.cons [1, 2, 1] (.cons [4] (.cons [1, -4, 4] (.cons [1] .nil)))) :
        VectorData (List Rational) 4).get side) := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> decide

/-- The actual tangent denominator has its displayed positive real value and zero imaginary coordinate. -/
private theorem tangent_denominator_coordinates (side : Fin 4) (time : Rational) :
    (((tangentCurves.get 0).get side).denominatorAt time).re =
      (((.cons ((1 + time) ^ 2) (.cons 4 (.cons ((2 - time) ^ 2) (.cons 1 .nil)))) :
        VectorData Rational 4).get side) ∧
      (((tangentCurves.get 0).get side).denominatorAt time).im = 0 := by
  constructor
  · change (((tangentCurves.get 0).get side).denominator.eval (Cast.Path.ofCoordinate time)).re = _
    rewrite [← Components.eval_realPart]
    change DensePolynomial.evalCoeffs time _ = _
    rewrite [tangent_denominator_real_coefficients]
    rcases side_cases side with rfl | rfl | rfl | rfl
    · change ((0 * time + 1) * time + 2) * time + 1 = (1 + time) ^ 2
      ring1
    · change 0 * time + (4 : Rational) = 4
      ring1
    · change ((0 * time + 1) * time + (-4)) * time + 4 = (2 - time) ^ 2
      ring1
    · change 0 * time + (1 : Rational) = 1
      ring1
  · exact (Components.eval_imagPart _ time).symm.trans
      (DensePolynomial.eval_eq_zero_of_isZero (tangent_axis_tables 0 side).1 time)

/-- Genuine whole-unit denominator quadrance bounds preserve both original squared quantities. -/
private theorem tangent_denominator_quadrance (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    1 ≤ (((tangentCurves.get 0).get side).denominatorAt time).normSq ∧
      (((tangentCurves.get 0).get side).denominatorAt time).normSq ≤ 16 := by
  have first : (1 : Rational) ≤ 1 + time ∧ 1 + time ≤ 2 :=
    ⟨(show (1 : Rational) = 1 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl 1) lower),
      (Arithmetic.add_le_add_direct (Basic.le_refl 1) upper).trans_eq (by decide)⟩
  have last : (1 : Rational) ≤ 2 - time ∧ 2 - time ≤ 2 :=
    ⟨(show (1 : Rational) = 2 - 1 by decide).trans_le (Arithmetic.sub_le_sub_left_direct upper 2),
      (Arithmetic.sub_le_sub_left_direct lower 2).trans_eq (by ring1)⟩
  have square (value : Rational) (bounds : 1 ≤ value ∧ value ≤ 2) :
      1 ≤ value ^ 2 ∧ value ^ 2 ≤ 4 :=
    ⟨(show (1 : Rational) = 1 ^ 2 by decide).trans_le
      (Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) bounds.1 2),
      (Arithmetic.pow_le_pow_direct ((show (0 : Rational) ≤ 1 by decide).trans bounds.1) bounds.2 2).trans_eq
        (by decide)⟩
  have realBounds : (1 : Rational) ≤ (((tangentCurves.get 0).get side).denominatorAt time).re ∧
      (((tangentCurves.get 0).get side).denominatorAt time).re ≤ 4 := by
    rewrite [(tangent_denominator_coordinates side time).1]
    rcases side_cases side with rfl | rfl | rfl | rfl
    · exact square _ first
    · change (1 : Rational) ≤ 4 ∧ 4 ≤ 4
      exact ⟨by decide, Basic.le_refl _⟩
    · exact square _ last
    · change (1 : Rational) ≤ 1 ∧ 1 ≤ 4
      exact ⟨Basic.le_refl _, by decide⟩
  have scalar : (((tangentCurves.get 0).get side).denominatorAt time).normSq =
      (((tangentCurves.get 0).get side).denominatorAt time).re ^ 2 := by
    dsimp only [Canonical.normSq]
    rewrite [(tangent_denominator_coordinates side time).2]
    ring1
  rewrite [scalar]
  exact ⟨(show (1 : Rational) = 1 ^ 2 by decide).trans_le
    (Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) realBounds.1 2),
    (Arithmetic.pow_le_pow_direct ((show (0 : Rational) ≤ 1 by decide).trans realBounds.1) realBounds.2 2).trans_eq
      (by decide)⟩

/-- Exact scalar payment converts the actual denominator square bound without unfolding a retained curve. -/
private theorem point_floor_scalar (point : Canonical) (bound : (1 : Rational) / 16 ^ 2 ≤ point.normSq) :
    (1 : Rational) / 256 ≤ point.normSq := by
  have square : (16 : Rational) ^ 2 = 256 := by
    change ((16 : Nat) : Rational) ^ 2 = ((256 : Nat) : Rational)
    rewrite [Fraction.Cast.natCast_eq_fromInt 16, Fraction.Cast.natCast_eq_fromInt 256]
    decide
  exact (congrArg (fun value : Rational => 1 / value) square).symm.trans_le bound

/-- Original clearance and the true denominator upper bound give a genuine tangent point-quadrance floor. -/
private theorem tangent_point_floor (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (1 : Rational) / 256 ≤ (((tangentCurves.get 0).get side).point time).normSq := by
  have original := ((tangentPreparations.get 0).get side).point_normSq_lower (tangentClearance 0 side)
    16 (by decide) time ⟨lower, upper⟩ (tangent_curve_defined 0 side time lower upper)
    (tangent_denominator_quadrance side time lower upper).2
  rewrite [tangentClearance_floor] at original
  exact point_floor_scalar _ original

/-- The original circle denominator gives a uniform quadrance floor for each retained conjugate-axis composition. -/
private theorem conjugate_axis_denominator_floor (side : Fin 4) (time : Rational) :
    (1 : Rational) ≤ ((conjugateAxisCurves.get side).denominatorAt time).normSq := by
  rewrite [conjugate_axis_curve_original,
    RationalCurve.denominatorAt_precompose _ _ _ _ (negative_ordinate_value side time), Circle.circle_denominatorAt]
  have positive : (1 : Rational) ≤ (-((sourcePoints time).get side).y) ^ 2 + 1 :=
    (show (1 : Rational) = 0 + 1 by decide).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _) (Basic.le_refl 1))
  have squared := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) positive 2
  change (1 : Rational) ≤ _
  have scalar (value : Rational) : value ^ 2 = (⟨value, 0⟩ : Canonical).normSq := by
    dsimp only [Canonical.normSq]
    ring1
  exact squared.trans_eq (scalar _)

/-- The same retained conjugate-axis curve has actual unit point quadrance. -/
private theorem conjugate_axis_point_normSq (side : Fin 4) (time : Rational) :
    ((conjugateAxisCurves.get side).point time).normSq = 1 := by
  rewrite [conjugate_axis_point]
  have conjugate (value : Canonical) : value.conj.normSq = value.normSq :=
    (Norm.Basic.normSq_eq_canonical value.conj).symm.trans
      ((Norm.Basic.normSq_conj value).trans (Norm.Basic.normSq_eq_canonical value))
  exact (conjugate _).trans ((Circle.normSq_circle_point 1 _).trans (by decide))

/-- The actual product denominator retains a genuine whole-unit quadrance floor from its original two factors. -/
private theorem moving_denominator_floor (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (1 : Rational) ≤ ((movingTangentCurves.get side).denominatorAt time).normSq := by
  rewrite [moving_tangent_curve_original, RationalCurve.denominatorAt_mul, Canonical.normSq_mul]
  exact Arithmetic.mul_le_mul_direct (conjugate_axis_denominator_floor side time)
    (tangent_denominator_quadrance side time lower upper).1 (by decide)
    (Canonical.normSq_nonneg _)

/-- Unit conjugation preserves the actual original tangent's quantitative point-quadrance floor. -/
private theorem moving_point_floor (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (1 : Rational) / 256 ≤ ((movingTangentCurves.get side).point time).normSq := by
  rewrite [moving_tangent_curve_original,
    RationalCurve.point_mul _ _ _ (conjugate_axis_defined side time) (tangent_curve_defined 0 side time lower upper),
    Canonical.normSq_mul, conjugate_axis_point_normSq]
  exact (tangent_point_floor side time lower upper).trans_eq (show _ = (1 : Rational) * _ by ring1)

/-- The retained rational point floor is strictly positive by its exact original scalar cast. -/
private theorem moving_point_floor_positive : (0 : Rational) < 1 / 256 := by
  change (0 : Rational) < 1 / ((256 : Nat) : Rational)
  rewrite [Fraction.Cast.natCast_eq_fromInt 256]
  decide

/-- Each actual moving preparation receives a genuine finite clearance from its own original product geometry. -/
public def movingScanClearance (side : Fin 4) : Purelib.Polynomial.Clearance.Pair.Basic.Certificate
    (movingScanPreparations.get side).edge.realPart (movingScanPreparations.get side).edge.imagPart
    ⟨0, 1, by decide⟩ :=
  (movingScanPreparations.get side).clearance ⟨0, 1, by decide⟩ 1 (1 / 256) (by decide)
    moving_point_floor_positive
    (fun time inside => moving_tangent_defined side time inside.1 inside.2)
    (fun time inside => moving_denominator_floor side time inside.1 inside.2)
    (fun time inside => moving_point_floor side time inside.1 inside.2)

/-- Independently scan actual moving tangent edges with their original whole-cell covers and endpoint caches. -/
@[expose] public def movingScanComparisons : DependentVector (fun side =>
    Winding.Comparison (movingScanPreparations.get side).edge 1) :=
  .ofFn fun side => Winding.Comparison.ofResolution (by decide)
    (movingScanPreparations.get side).edge_start.symm
    (movingScanPreparations.get side).edge_stop.symm
    (Winding.Resolution.scan (movingScanClearance side) (by decide))

/-- Every retained original moving tangent scanner reads the actual closed unit parameter interval. -/
private theorem moving_scan_interval (side : Fin 4) :
    (movingScanComparisons.get side).interval = ⟨0, 1, by decide⟩ := by
  dsimp only [movingScanComparisons]
  rewrite [DependentVector.ofFn_get]
  exact Winding.Comparison.ofResolution_interval _ _ _ _

/-- Independent polynomial references retain the actual rotated tangent rays and original unit endpoints. -/
@[expose] public def movingReferenceEdges : VectorData PolynomialEdge 4 :=
  .cons ⟨⟨[1]⟩, ⟨[]⟩, 0, 1⟩
    (.cons ⟨⟨[2, 0]⟩, ⟨[-1, 0, 1]⟩, 0, 1⟩
      (.cons ⟨⟨[]⟩, ⟨[2]⟩, 0, 1⟩
        (.cons ⟨⟨[2, -2]⟩, ⟨[1, -2, 0]⟩, 0, 1⟩ .nil)))

/-- The same retained reference coefficient tables read their genuine constant and quadratic positions. -/
private theorem moving_reference_value (side : Fin 4) (time : Rational) :
    Turn.Path.value (movingReferenceEdges.get side) 1 time =
      (((.cons ⟨1, 0⟩ (.cons ⟨2 * time, 1 - time ^ 2⟩
        (.cons ⟨0, 2⟩ (.cons ⟨-2 * (1 - time), (1 - time) ^ 2 - 1⟩ .nil)))) :
        VectorData (Pair Rational 1) 4).get side) := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> apply Pair.ext <;>
    dsimp only [movingReferenceEdges, VectorData.get, Turn.Path.value, DensePolynomial.eval,
      DensePolynomial.evalCoeffs, List.foldl] <;> ring1

/-- The actual reference quadratics have squared norm at least one on the whole original interval. -/
public def movingReferenceClearance (side : Fin 4) : Purelib.Polynomial.Clearance.Pair.Basic.Certificate
    (movingReferenceEdges.get side).realPart (movingReferenceEdges.get side).imagPart ⟨0, 1, by decide⟩ := by
  refine ⟨1, by decide, ?_⟩
  intro time _
  have first := congrArg Pair.re (moving_reference_value side time)
  have second := congrArg Pair.im (moving_reference_value side time)
  change (movingReferenceEdges.get side).realPart.eval time = _ at first
  change (movingReferenceEdges.get side).imagPart.eval time = _ at second
  rewrite [first, second]
  have scalar (value : Rational) : (1 : Rational) ≤ (2 * value) ^ 2 + (1 - value ^ 2) ^ 2 := by
    have lower : (1 : Rational) ≤ 1 + value ^ 2 :=
      (show (1 : Rational) = 1 + 0 by decide).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl 1) (Arithmetic.sq_nonneg_direct value))
    exact (Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) lower 2).trans_eq (by ring1)
  rcases side_cases side with rfl | rfl | rfl | rfl
  · change (1 : Rational) ≤ 1 ^ 2 + 0 ^ 2
    decide
  · exact scalar time
  · change (1 : Rational) ≤ 0 ^ 2 + 2 ^ 2
    decide
  · change (1 : Rational) ≤ (-2 * (1 - time)) ^ 2 + ((1 - time) ^ 2 - 1) ^ 2
    exact (scalar (1 - time)).trans_eq (by ring1)

/-- Scan each original quadratic reference independently of the actual moving quotient-path scans. -/
@[expose] public def movingReferenceComparisons : DependentVector (fun side =>
    Winding.Comparison (movingReferenceEdges.get side) 1) :=
  .ofFn fun side => Winding.Comparison.ofResolution (by decide)
    (by rcases side_cases side with rfl | rfl | rfl | rfl <;> rfl)
    (by rcases side_cases side with rfl | rfl | rfl | rfl <;> rfl)
    (Winding.Resolution.scan (movingReferenceClearance side) (by decide))

/-- Each independent original polynomial reference scanner retains its same closed unit parameter interval. -/
private theorem moving_reference_interval (side : Fin 4) :
    (movingReferenceComparisons.get side).interval = ⟨0, 1, by decide⟩ := by
  dsimp only [movingReferenceComparisons]
  rewrite [DependentVector.ofFn_get]
  exact Winding.Comparison.ofResolution_interval _ _ _ _

/-- The genuine original reference positions select two stationary rays and opposite signed coordinate quarters. -/
@[expose] public def movingReferenceTurns : VectorData (Turn.Lifted (1 : Rational)) 4 :=
  .cons (Turn.Lifted.zero (by decide)) (.cons quarterTurn.inverse
    (.cons (Turn.Lifted.zero (by decide)) (.cons quarterTurn .nil)))

/-- Independent reference scans compute actual signed displacements, including the clockwise branch carry. -/
private theorem moving_reference_turn (side : Fin 4) :
    (movingReferenceComparisons.get side).traversal.turn = movingReferenceTurns.get side := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> apply Turn.Lifted.ext
  all_goals try apply Turn.Direction.ext
  all_goals decide

/-- Both original quadratic quarter references avoid the positive-real cut, including their actual axis endpoints. -/
private theorem moving_reference_crossings (side : Fin 4) :
    (movingReferenceComparisons.get side).traversal.crossings = 0 := by
  have all : ∀ side : Fin 4, (movingReferenceComparisons.get side).traversal.crossings = 0 := by decide
  exact all side

/-- The original raw index sees a negative clockwise quarter and a positive counterclockwise quarter. -/
private theorem moving_reference_raw (side : Fin 4) : (movingReferenceEdges.get side).doubledWinding =
    (((.cons 0 (.cons (-1) (.cons 0 (.cons 1 .nil)))) : VectorData Int 4).get side) := by
  have all : ∀ side : Fin 4, (movingReferenceEdges.get side).doubledWinding =
      (((.cons 0 (.cons (-1) (.cons 0 (.cons 1 .nil)))) : VectorData Int 4).get side) := by decide
  exact all side

/-- Each original reference scan caches the actual beginning and terminal axes of its own polynomial path. -/
private theorem moving_reference_directions (side : Fin 4) :
    (movingReferenceComparisons.get side).traversal.initial.direction.value =
      (((.cons ⟨1, 0⟩ (.cons ⟨0, 1⟩ (.cons ⟨0, 1⟩ (.cons ⟨-1, 0⟩ .nil)))) :
        VectorData (Pair Rational 1) 4).get side) ∧
    (movingReferenceComparisons.get side).traversal.terminal.direction.value =
      (((.cons ⟨1, 0⟩ (.cons ⟨1, 0⟩ (.cons ⟨0, 1⟩ (.cons ⟨0, -1⟩ .nil)))) :
        VectorData (Pair Rational 1) 4).get side) := by
  have all : ∀ side : Fin 4,
      (movingReferenceComparisons.get side).traversal.initial.direction.value =
        (((.cons ⟨1, 0⟩ (.cons ⟨0, 1⟩ (.cons ⟨0, 1⟩ (.cons ⟨-1, 0⟩ .nil)))) :
          VectorData (Pair Rational 1) 4).get side) ∧
      (movingReferenceComparisons.get side).traversal.terminal.direction.value =
        (((.cons ⟨1, 0⟩ (.cons ⟨1, 0⟩ (.cons ⟨0, 1⟩ (.cons ⟨0, -1⟩ .nil)))) :
          VectorData (Pair Rational 1) 4).get side) := by decide
  exact all side

/-- The original positive physical speed and original circle denominator give the actual reference-ray factor. -/
@[expose] public def movingRayFactor (side : Fin 4) (time : Rational) : Rational :=
  tangentSpeed side time / (((sourcePoints time).get side).y ^ 2 + 1)

/-- The actual retained quotient factor is positive throughout the original physical unit interval. -/
public theorem moving_ray_positive (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 < movingRayFactor side time :=
  Field.div_pos_direct (tangent_speed_positive side time lower upper)
    (Arithmetic.add_pos_of_nonneg_of_pos_direct (Arithmetic.sq_nonneg_direct _) (by decide))

/-- Actual product geometry identifies each rotated quotient point with its own independent original polynomial ray. -/
public theorem moving_position_scale (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (movingScanPreparations.get side).position 1 time =
      Pair.scale (movingRayFactor side time) (Turn.Path.value (movingReferenceEdges.get side) 1 time) := by
  have coordinates (parameter : Rational) :
      ((Circle.circle 1).point parameter).re = (1 - parameter ^ 2) / (parameter ^ 2 + 1) ∧
      ((Circle.circle 1).point parameter).im = (2 * parameter) / (parameter ^ 2 + 1) := by
    have positive : 0 < parameter ^ 2 + 1 :=
      Arithmetic.add_pos_of_nonneg_of_pos_direct (Arithmetic.sq_nonneg_direct _) (by decide)
    have original := Circle.point_coordinates parameter
    exact ⟨Fraction.Field.mul_right_cancel_of_ne positive.ne'
      (original.1.trans (Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne').symm),
      Fraction.Field.mul_right_cancel_of_ne positive.ne'
        (original.2.trans (Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne').symm)⟩
  change (⟨((movingTangentCurves.get side).point time).re,
    ((movingTangentCurves.get side).point time).im⟩ : Pair Rational 1) = _
  rewrite [moving_tangent_curve_original,
    RationalCurve.point_mul _ _ _ (conjugate_axis_defined side time) (tangent_curve_defined 0 side time lower upper),
    conjugate_axis_point, tangent_curve_point, moving_reference_value]
  apply Pair.ext
  all_goals
    dsimp only [Basic.mul_re, Basic.mul_im, Basic.conj, Canonical.conj, Pair.scale]
    rewrite [side_tangent_real 0 side time lower upper, side_tangent_imaginary 0 side time lower upper,
      (coordinates _).1, (coordinates _).2]
    rcases side_cases side with rfl | rfl | rfl | rfl <;>
      dsimp only [sourcePoints, VectorData.get, movingRayFactor, tangentSpeed]
    all_goals
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1

/-- Both independently scanned original paths keep the same genuine unit interval. -/
private theorem moving_comparison_intervals (side : Fin 4) :
    (movingReferenceComparisons.get side).interval = (movingScanComparisons.get side).interval :=
  (moving_reference_interval side).trans (moving_scan_interval side).symm

/-- Genuine positive-ray geometry transfers signed turn, cut count and raw index between original scan banks. -/
public theorem moving_scanned_readings (side : Fin 4) :
    (movingScanComparisons.get side).traversal.turn = movingReferenceTurns.get side ∧
      (movingScanComparisons.get side).traversal.crossings = 0 ∧
      (movingScanPreparations.get side).edge.doubledWinding =
        (((.cons 0 (.cons (-1) (.cons 0 (.cons 1 .nil)))) : VectorData Int 4).get side) := by
  have defined : ∀ time, (movingReferenceComparisons.get side).interval.Contains time →
      (movingTangentCurves.get side).denominatorAt time ≠ 0 := by
    intro time inside
    rewrite [moving_reference_interval] at inside
    exact moving_tangent_defined side time inside.1 inside.2
  have positive : ∀ time, (movingReferenceComparisons.get side).interval.Contains time →
      0 < movingRayFactor side time := by
    intro time inside
    rewrite [moving_reference_interval] at inside
    exact moving_ray_positive side time inside.1 inside.2
  have same : ∀ time, (movingReferenceComparisons.get side).interval.Contains time →
      (movingScanPreparations.get side).position 1 time =
        Pair.scale (movingRayFactor side time) (Turn.Path.value (movingReferenceEdges.get side) 1 time) := by
    intro time inside
    rewrite [moving_reference_interval] at inside
    exact moving_position_scale side time inside.1 inside.2
  exact ⟨((movingScanPreparations.get side).turn_eq_of_position_scale
    (movingReferenceComparisons.get side) (movingScanComparisons.get side)
    (moving_comparison_intervals side) (movingRayFactor side) defined positive same).trans
      (moving_reference_turn side),
    ((movingScanPreparations.get side).crossings_eq_of_position_scale
      (movingReferenceComparisons.get side) (movingScanComparisons.get side)
      (moving_comparison_intervals side) (movingRayFactor side) defined positive same).trans
        (moving_reference_crossings side),
    ((movingScanPreparations.get side).raw_eq_of_position_scale
      (movingReferenceComparisons.get side) (movingScanComparisons.get side)
      (moving_comparison_intervals side) (movingRayFactor side) defined positive same).trans
        (moving_reference_raw side)⟩

/-- Actual moving tangent endpoint caches keep the original polynomial references' included axis conventions. -/
private theorem moving_scanned_directions (side : Fin 4) :
    (movingScanComparisons.get side).traversal.initial.direction =
      (movingReferenceComparisons.get side).traversal.initial.direction ∧
    (movingScanComparisons.get side).traversal.terminal.direction =
      (movingReferenceComparisons.get side).traversal.terminal.direction :=
  (movingScanPreparations.get side).directions_eq_of_position_scale
    (movingReferenceComparisons.get side) (movingScanComparisons.get side)
    (moving_comparison_intervals side) (movingRayFactor side)
    (fun time inside => by
      rewrite [moving_reference_interval] at inside
      exact moving_tangent_defined side time inside.1 inside.2)
    (fun time inside => by
      rewrite [moving_reference_interval] at inside
      exact moving_ray_positive side time inside.1 inside.2)
    (fun time inside => by
      rewrite [moving_reference_interval] at inside
      exact moving_position_scale side time inside.1 inside.2)

/-- Retain the actual original axis-quarter displacement once as the moving frame's endpoint phase cache. -/
private def movingFrameQuarter := reduction0.turn

/-- The actual original quarter scanner determines the retained phase, including its zero cut count. -/
private theorem moving_frame_quarter : movingFrameQuarter = quarterTurn := by
  have initial : reduction0.1.traversal.initial.direction = Turn.Direction.one := by
    rewrite [reduction0.initial_direction_eq]
    apply Turn.Direction.ext
    have endpoint := reduction0.1.start_eq.trans prepared0.edge_start
    change Turn.Direction.normalizedPair (prepared0.position 1 reduction0.1.interval.lower) = _
    rewrite [endpoint]
    change Turn.Direction.normalizedPair
      (⟨((Circle.circle 1).point 0).re, ((Circle.circle 1).point 0).im⟩ : Pair Rational 1) = _
    rewrite [Circle.circle_point_zero]
    decide
  have terminal : reduction0.1.traversal.terminal.direction = quarterTurn.direction := by
    rewrite [reduction0.terminal_direction_eq]
    apply Turn.Direction.ext
    have endpoint := reduction0.1.stop_eq.trans prepared0.edge_stop
    change Turn.Direction.normalizedPair (prepared0.position 1 reduction0.1.interval.upper) = _
    rewrite [endpoint]
    change Turn.Direction.normalizedPair
      (⟨((Circle.circle 1).point 1).re, ((Circle.circle 1).point 1).im⟩ : Pair Rational 1) = _
    rewrite [Circle.circle_point_one]
    decide
  change reduction0.1.traversal.turn = _
  dsimp only [Turn.Path.Traversal.turn]
  rewrite [initial, terminal, original_crossings.1]
  apply Turn.Lifted.ext
  · apply Turn.Direction.ext
    decide
  · decide

/-- Retain the same original frame-phase caches at all four initial endpoint occurrences. -/
private def movingFrameInitials : VectorData (Turn.Lifted (1 : Rational)) 4 :=
  .cons (Turn.Lifted.zero (by decide)) (.cons (Turn.Lifted.zero (by decide))
    (.cons movingFrameQuarter (.cons movingFrameQuarter .nil)))

/-- Retain the same original frame-phase caches at all four terminal endpoint occurrences. -/
private def movingFrameTerminals : VectorData (Turn.Lifted (1 : Rational)) 4 :=
  .cons (Turn.Lifted.zero (by decide)) (.cons movingFrameQuarter
    (.cons movingFrameQuarter (.cons (Turn.Lifted.zero (by decide)) .nil)))

/-- Read the original endpoint frame lift at the same actual chart/side occurrence and endpoint. -/
private def frameEndpointPhase (endpoint : (Fin 2 × Fin 4) × Bool) : Turn.Lifted (1 : Rational) :=
  if endpoint.1.1.val = 0 then
    if endpoint.2 then movingFrameTerminals.get endpoint.1.2 else movingFrameInitials.get endpoint.1.2
  else Turn.Lifted.zero (by decide)

/-- Every retained endpoint phase projects to the genuine moving Gram axis at the same original physical point. -/
private theorem frame_endpoint_axis (cell : Fin 2) (side : Fin 4) (terminal : Bool) :
    (frameEndpointPhase ((cell, side), terminal)).direction.value =
      if cell.val = 0 then
        (⟨((Circle.circle 1).point
            (((curves.get cell).get side).point (if terminal then 1 else 0)).im).re,
          ((Circle.circle 1).point
            (((curves.get cell).get side).point (if terminal then 1 else 0)).im).im⟩ : Pair Rational 1)
      else ⟨1, 0⟩ := by
  have lower : (0 : Rational) ≤ (if terminal then 1 else 0) := by cases terminal <;> decide
  have upper : (if terminal then 1 else 0 : Rational) ≤ 1 := by cases terminal <;> decide
  rewrite [side_ordinate cell side _ lower upper]
  dsimp only [frameEndpointPhase, movingFrameInitials, movingFrameTerminals]
  rewrite [moving_frame_quarter]
  rcases cell_cases cell with rfl | rfl <;> rcases side_cases side with rfl | rfl | rfl | rfl <;>
    cases terminal <;> change _ = _ <;> decide

/-- Read the same actual initial tangent direction, choosing the retained moving scan only in the moving chart. -/
private def atlasInitial (occurrence : Fin 2 × Fin 4) : Turn.Direction (1 : Rational) :=
  if occurrence.1.val = 0 then (movingScanComparisons.get occurrence.2).traversal.initial.direction
  else ((tangentComparisons.get occurrence.1).get occurrence.2).traversal.initial.direction

/-- Read the same actual terminal tangent direction from the retained original chart occurrence. -/
private def atlasTerminal (occurrence : Fin 2 × Fin 4) : Turn.Direction (1 : Rational) :=
  if occurrence.1.val = 0 then (movingScanComparisons.get occurrence.2).traversal.terminal.direction
  else ((tangentComparisons.get occurrence.1).get occurrence.2).traversal.terminal.direction

/-- Read the independently computed signed displacement of the same actual moving or original tangent occurrence. -/
public def atlasSideTurn (occurrence : Fin 2 × Fin 4) : Turn.Lifted (1 : Rational) :=
  if occurrence.1.val = 0 then (movingScanComparisons.get occurrence.2).traversal.turn
  else ((tangentComparisons.get occurrence.1).get occurrence.2).traversal.turn

/-- Each original side's frame contribution uses its actual initial and terminal phase caches. -/
private def frameSideChange (occurrence : Fin 2 × Fin 4) : Turn.Lifted (1 : Rational) :=
  Turn.Lifted.compose (frameEndpointPhase (occurrence, false))
    (frameEndpointPhase (occurrence, true)).inverse

/-- Original independent scans prove the moving side displacement from the actual two retained endpoint phases. -/
private theorem atlas_side_change (occurrence : Fin 2 × Fin 4) : atlasSideTurn occurrence =
    Turn.Lifted.compose ((tangentComparisons.get occurrence.1).get occurrence.2).traversal.turn
      (frameSideChange occurrence) := by
  have old := (scanned_tangent_readings occurrence.1 occurrence.2).1
  rewrite [old, Turn.Lifted.zero_compose]
  rcases occurrence with ⟨cell, side⟩
  rcases cell_cases cell with rfl | rfl
  · change (movingScanComparisons.get side).traversal.turn = _
    rewrite [(moving_scanned_readings side).1]
    change movingReferenceTurns.get side = Turn.Lifted.compose
      (movingFrameInitials.get side) (movingFrameTerminals.get side).inverse
    dsimp only [movingFrameInitials, movingFrameTerminals]
    rewrite [moving_frame_quarter]
    rcases side_cases side with rfl | rfl | rfl | rfl <;> apply Turn.Lifted.ext
    all_goals try apply Turn.Direction.ext
    all_goals decide
  · change ((tangentComparisons.get 1).get side).traversal.turn = _
    rewrite [(scanned_tangent_readings 1 side).1]
    change Turn.Lifted.zero (by decide : (0 : Rational) < 1) =
      Turn.Lifted.compose (Turn.Lifted.zero (by decide)) (Turn.Lifted.zero (by decide)).inverse
    exact (Turn.Lifted.compose_inverse (Turn.Lifted.zero (by decide))).symm

/-- The actual principal corner keeps both original independently scanned tangent endpoint directions. -/
public def atlasCorner (pair : (Fin 2 × Fin 4) × (Fin 2 × Fin 4)) : Turn.Lifted (1 : Rational) :=
  Turn.Lifted.positiveTurn (by decide)
    (Turn.Direction.multiply (by decide) (atlasTerminal pair.1).conjugate (atlasInitial pair.2))

/-- The signed transported corner retains the original physical corner and both genuine endpoint frame phases. -/
public def signedAtlasCorner (pair : (Fin 2 × Fin 4) × (Fin 2 × Fin 4)) : Turn.Lifted (1 : Rational) :=
  Turn.Lifted.compose (cornerTurn pair)
    (Turn.Lifted.compose (frameEndpointPhase (pair.1, true)) (frameEndpointPhase (pair.2, false)).inverse)

/-- The actual initial reference axes retain their coordinate normalization in each original chart. -/
private def atlasInitialRay (occurrence : Fin 2 × Fin 4) : Turn.Direction (1 : Rational) :=
  ⟨if occurrence.1.val = 0 then
      (((.cons ⟨1, 0⟩ (.cons ⟨0, 1⟩ (.cons ⟨0, 1⟩ (.cons ⟨-1, 0⟩ .nil)))) :
        VectorData (Pair Rational 1) 4).get occurrence.2)
    else tangentAxes.get occurrence.2, by
      rcases occurrence with ⟨cell, side⟩
      rcases cell_cases cell with rfl | rfl <;> rcases side_cases side with rfl | rfl | rfl | rfl <;> decide⟩

/-- The actual terminal reference axes retain their original included-axis conventions in each chart. -/
private def atlasTerminalRay (occurrence : Fin 2 × Fin 4) : Turn.Direction (1 : Rational) :=
  ⟨if occurrence.1.val = 0 then
      (((.cons ⟨1, 0⟩ (.cons ⟨1, 0⟩ (.cons ⟨0, 1⟩ (.cons ⟨0, -1⟩ .nil)))) :
        VectorData (Pair Rational 1) 4).get occurrence.2)
    else tangentAxes.get occurrence.2, by
      rcases occurrence with ⟨cell, side⟩
      rcases cell_cases cell with rfl | rfl <;> rcases side_cases side with rfl | rfl | rfl | rfl <;> decide⟩

/-- The actual retained initial scan cache agrees with its proved original axis readback. -/
private theorem atlas_initial_ray (occurrence : Fin 2 × Fin 4) :
    atlasInitial occurrence = atlasInitialRay occurrence := by
  apply Turn.Direction.ext
  rcases occurrence with ⟨cell, side⟩
  rcases cell_cases cell with rfl | rfl
  · exact (congrArg Turn.Direction.value (moving_scanned_directions side).1).trans (moving_reference_directions side).1
  · exact (tangent_endpoint_directions 1 side).1

/-- The actual retained terminal scan cache agrees with its proved original axis readback. -/
private theorem atlas_terminal_ray (occurrence : Fin 2 × Fin 4) :
    atlasTerminal occurrence = atlasTerminalRay occurrence := by
  apply Turn.Direction.ext
  rcases occurrence with ⟨cell, side⟩
  rcases cell_cases cell with rfl | rfl
  · exact (congrArg Turn.Direction.value (moving_scanned_directions side).2).trans (moving_reference_directions side).2
  · exact (tangent_endpoint_directions 1 side).2

/-- Read the principal exterior turn from the independently proved actual endpoint axes. -/
private def atlasCornerRay (pair : (Fin 2 × Fin 4) × (Fin 2 × Fin 4)) : Turn.Lifted (1 : Rational) :=
  Turn.Lifted.positiveTurn (by decide)
    (Turn.Direction.multiply (by decide) (atlasTerminalRay pair.1).conjugate (atlasInitialRay pair.2))

/-- The actual corner consumes the same independently scanned endpoint directions as its finite axis readback. -/
private theorem atlas_corner_ray (pair : (Fin 2 × Fin 4) × (Fin 2 × Fin 4)) :
    atlasCorner pair = atlasCornerRay pair := by
  dsimp only [atlasCorner, atlasCornerRay]
  rewrite [atlas_initial_ray, atlas_terminal_ray]
  rfl

/-- Read the genuine endpoint phase through its original independently computed signed quarter readback. -/
private def frameEndpointReference (endpoint : (Fin 2 × Fin 4) × Bool) : Turn.Lifted (1 : Rational) :=
  if endpoint.1.1.val = 0 then
    if endpoint.2 then
      (((.cons (Turn.Lifted.zero (by decide)) (.cons quarterTurn
        (.cons quarterTurn (.cons (Turn.Lifted.zero (by decide)) .nil)))) :
        VectorData (Turn.Lifted (1 : Rational)) 4).get endpoint.1.2)
    else
      (((.cons (Turn.Lifted.zero (by decide)) (.cons (Turn.Lifted.zero (by decide))
        (.cons quarterTurn (.cons quarterTurn .nil)))) :
        VectorData (Turn.Lifted (1 : Rational)) 4).get endpoint.1.2)
  else Turn.Lifted.zero (by decide)

/-- The finite phase readback is proved from the same retained original circle-quarter scan. -/
private theorem frame_endpoint_reference (endpoint : (Fin 2 × Fin 4) × Bool) :
    frameEndpointPhase endpoint = frameEndpointReference endpoint := by
  dsimp only [frameEndpointPhase, movingFrameInitials, movingFrameTerminals, frameEndpointReference]
  rewrite [moving_frame_quarter]
  rfl

/-- The signed corner readback keeps the actual old corner and both original endpoint phase signs. -/
private def signedAtlasCornerRay (pair : (Fin 2 × Fin 4) × (Fin 2 × Fin 4)) : Turn.Lifted (1 : Rational) :=
  Turn.Lifted.compose (axisCorner pair)
    (Turn.Lifted.compose (frameEndpointReference (pair.1, true)) (frameEndpointReference (pair.2, false)).inverse)

/-- Original corner and original frame phase readbacks identify the actual signed transported corner. -/
private theorem signed_atlas_corner_ray (pair : (Fin 2 × Fin 4) × (Fin 2 × Fin 4)) :
    signedAtlasCorner pair = signedAtlasCornerRay pair := by
  dsimp only [signedAtlasCorner, signedAtlasCornerRay]
  rewrite [corner_turn_axes, frame_endpoint_reference, frame_endpoint_reference]
  rfl

/-- Both genuine corner branches have the same projected direction from the original frame and tangent endpoint data. -/
private theorem atlas_corner_direction (pair : (Fin 2 × Fin 4) × (Fin 2 × Fin 4)) :
    (atlasCorner pair).direction = (signedAtlasCorner pair).direction := by
  rewrite [atlas_corner_ray, signed_atlas_corner_ray]
  apply Turn.Direction.ext
  have all : ∀ cell side targetCell targetSide,
      (atlasCornerRay ((cell, side), (targetCell, targetSide))).direction.value =
        (signedAtlasCornerRay ((cell, side), (targetCell, targetSide))).direction.value := by decide
  exact all pair.1.1 pair.1.2 pair.2.1 pair.2.2

/-- Compute the target-minus-principal signed corner carry from the actual retained scan and frame endpoint owners. -/
private def atlasCornerCorrection (pair : (Fin 2 × Fin 4) × (Fin 2 × Fin 4)) :
    Turn.Lifted.Correction (atlasCorner pair) (signedAtlasCorner pair) :=
  Turn.Lifted.Correction.ofDirections _ _ (atlas_corner_direction pair)

/-- The actual top straight physical join has correction minus one; the other original corners have correction zero. -/
private theorem atlas_corner_correction (pair : (Fin 2 × Fin 4) × (Fin 2 × Fin 4)) (member : pair ∈ cornerPairs) :
    (atlasCornerCorrection pair).value = if pair = ((1, 2), (0, 2)) then -1 else 0 := by
  have original := (atlasCornerCorrection pair).value_eq
  have same := congrArg₂ (fun target source : Int => target - source)
    (congrArg Turn.Lifted.winding (signed_atlas_corner_ray pair))
    (congrArg Turn.Lifted.winding (atlas_corner_ray pair))
  have all : ∀ pair ∈ cornerPairs,
      (signedAtlasCornerRay pair).winding - (atlasCornerRay pair).winding =
        if pair = ((1, 2), (0, 2)) then -1 else 0 := by decide
  exact original.trans (same.trans (all pair member))

/-- Every actual cyclic corner retains its terminal-to-initial endpoint frame change. -/
private def frameCornerChange (pair : (Fin 2 × Fin 4) × (Fin 2 × Fin 4)) : Turn.Lifted (1 : Rational) :=
  Turn.Lifted.compose (frameEndpointPhase (pair.1, true)) (frameEndpointPhase (pair.2, false)).inverse

/-- Retain each original side endpoint pair and each original cyclic corner pair with their signs. -/
private def frameEndpointPairs : List (((Fin 2 × Fin 4) × Bool) × ((Fin 2 × Fin 4) × Bool)) :=
  outer.map (fun occurrence => ((occurrence, false), (occurrence, true))) ++
    cornerPairs.map (fun pair => ((pair.1, true), (pair.2, false)))

/-- Original cyclic incidence permutes the complete endpoint inventories without dropping repetitions. -/
private theorem frame_endpoint_inventory : List.Perm (frameEndpointPairs.map Prod.fst)
    (frameEndpointPairs.map Prod.snd) :=
  (Permutation.append_swap
    [((0, 0), false), ((1, 0), false), ((1, 1), false), ((1, 2), false), ((0, 2), false), ((0, 3), false)]
    [((0, 0), true), ((1, 0), true), ((1, 1), true), ((1, 2), true), ((0, 2), true), ((0, 3), true)] []).trans
    (Permutation.append_left
      [((0, 0), true), ((1, 0), true), ((1, 1), true), ((1, 2), true), ((0, 2), true), ((0, 3), true)]
      (Permutation.move_head ((0, 0), false)
        [((1, 0), false), ((1, 1), false), ((1, 2), false), ((0, 2), false), ((0, 3), false)] []))

/-- Original finite endpoint incidence cancels the actual signed frame-phase changes over sides and corners. -/
private theorem frame_changes_zero :
    Turn.Lifted.compose (Turn.Lifted.sum (by decide) frameSideChange outer)
      (Turn.Lifted.sum (by decide) frameCornerChange cornerPairs) = Turn.Lifted.zero (by decide) := by
  have original := Turn.Lifted.sum_displacements_eq_zero (by decide : (0 : Rational) < 1)
    frameEndpointPhase frameEndpointPairs frame_endpoint_inventory
  dsimp only [frameEndpointPairs] at original
  rewrite [Turn.Lifted.sum_append, Turn.Lifted.sum_map, Turn.Lifted.sum_map] at original
  exact original

/-- Retain the actual independently scanned moving side turns and signed frame-transported original corners. -/
@[expose] public def signedAtlasTangentCharge : Turn.Lifted (1 : Rational) :=
  Turn.Lifted.compose (Turn.Lifted.sum (by decide) atlasSideTurn outer)
    (Turn.Lifted.sum (by decide) signedAtlasCorner cornerPairs)

/-- Genuine finite endpoint incidence transports the tangent/corner charge back to its original physical owner. -/
private theorem signed_atlas_tangent_charge : signedAtlasTangentCharge = physicalTangentCharge := by
  have regroup := @Turn.Lifted.sum_compose (1 : Rational) (Fin 2 × Fin 4) (by decide)
    (fun occurrence => ((tangentComparisons.get occurrence.1).get occurrence.2).traversal.turn)
    frameSideChange outer
  have perEntry := Turn.Lifted.sum_congr (by decide : (0 : Rational) < 1) outer atlasSideTurn
    (fun occurrence => Turn.Lifted.compose ((tangentComparisons.get occurrence.1).get occurrence.2).traversal.turn
      (frameSideChange occurrence)) (fun occurrence _ => atlas_side_change occurrence)
  have sides := perEntry.trans regroup
  have corners : Turn.Lifted.sum (by decide) signedAtlasCorner cornerPairs =
      Turn.Lifted.compose (Turn.Lifted.sum (by decide) cornerTurn cornerPairs)
        (Turn.Lifted.sum (by decide) frameCornerChange cornerPairs) :=
    Turn.Lifted.sum_compose (by decide) cornerTurn frameCornerChange cornerPairs
  change Turn.Lifted.compose _ _ = _
  rewrite [sides, corners, Turn.Lifted.compose_interchange, frame_changes_zero, Turn.Lifted.compose_zero]
  rfl

/-- The corrected actual moving-frame tangent charge equals the independently counted original Euler normalization. -/
public theorem signed_atlas_euler : signedAtlasTangentCharge =
    Turn.Lifted.integerTurns (by decide) triangleOwner.eulerCharacteristic :=
  signed_atlas_tangent_charge.trans tangent_charge_euler

/-- The same retained original side scans have these finite signed reference displacements. -/
private def atlasSideReference (occurrence : Fin 2 × Fin 4) : Turn.Lifted (1 : Rational) :=
  if occurrence.1.val = 0 then movingReferenceTurns.get occurrence.2 else Turn.Lifted.zero (by decide)

/-- Every finite side readback comes from that occurrence's independently retained original scan. -/
private theorem atlas_side_reference (occurrence : Fin 2 × Fin 4) :
    atlasSideTurn occurrence = atlasSideReference occurrence := by
  rcases occurrence with ⟨cell, side⟩
  rcases cell_cases cell with rfl | rfl
  · exact (moving_scanned_readings side).1
  · exact (scanned_tangent_readings 1 side).1

/-- The principal charge retains the same actual side scans and their genuine principal corner directions. -/
@[expose] public def principalAtlasTangentCharge : Turn.Lifted (1 : Rational) :=
  Turn.Lifted.compose (Turn.Lifted.sum (by decide) atlasSideTurn outer)
    (Turn.Lifted.sum (by decide) atlasCorner cornerPairs)

/-- Retain the actual computed signed carry of every original cyclic corner in order. -/
public def atlasCornerCorrectionValues : List Int := cornerPairs.map (fun pair => (atlasCornerCorrection pair).value)

/-- The original corner computations retain the unique negative carry at the actual top straight chart join. -/
private theorem atlas_corner_correction_values : atlasCornerCorrectionValues = [0, 0, 0, -1, 0, 0] := by
  have same := Map.map_congr_left (values := cornerPairs) atlas_corner_correction
  exact same.trans (by decide)

/-- Sum the same retained original signed corner-carry word once without selecting an integer independently. -/
@[expose]
public def atlasCornerCorrectionSum : Int := atlasCornerCorrectionValues.foldl (fun count entry => count + entry) 0

/-- The geometry-selected corner word contributes exactly one negative full turn. -/
private theorem atlas_corner_correction_sum : atlasCornerCorrectionSum = -1 := by
  dsimp only [atlasCornerCorrectionSum]
  rewrite [atlas_corner_correction_values]
  decide

/-- The principal lower-axis direction retains zero winding as a positive three-quarter turn. -/
private def threeQuarterTurn : Turn.Lifted (1 : Rational) :=
  Turn.Lifted.positiveTurn (by decide) ⟨⟨0, -1⟩, by decide⟩

/-- The same original corner axes determine each actual principal branch separately. -/
private theorem atlas_principal_corner_values :
    atlasCornerRay ((0, 0), (1, 0)) = Turn.Lifted.zero (by decide) ∧
      atlasCornerRay ((1, 0), (1, 1)) = quarterTurn ∧
      atlasCornerRay ((1, 1), (1, 2)) = quarterTurn ∧
      atlasCornerRay ((1, 2), (0, 2)) = threeQuarterTurn ∧
      atlasCornerRay ((0, 2), (0, 3)) = quarterTurn ∧
      atlasCornerRay ((0, 3), (0, 0)) = quarterTurn := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Turn.Lifted.ext
  all_goals try apply Turn.Direction.ext
  all_goals decide

/-- The actual outer side reference inventory has one retained positive quarter displacement. -/
private theorem atlas_side_reference_sum : Turn.Lifted.sum (by decide) atlasSideReference outer = quarterTurn := by
  change Turn.Lifted.compose (Turn.Lifted.zero (by decide))
    (Turn.Lifted.compose (Turn.Lifted.zero (by decide))
    (Turn.Lifted.compose (Turn.Lifted.zero (by decide))
    (Turn.Lifted.compose (Turn.Lifted.zero (by decide))
    (Turn.Lifted.compose (Turn.Lifted.zero (by decide))
    (Turn.Lifted.compose quarterTurn (Turn.Lifted.zero (by decide))))))) = _
  rewrite [Turn.Lifted.zero_compose, Turn.Lifted.zero_compose, Turn.Lifted.zero_compose,
    Turn.Lifted.zero_compose, Turn.Lifted.zero_compose, Turn.Lifted.compose_zero]
  rfl

/-- Principal corners retain one full turn and the top join's actual positive three-quarter branch. -/
private theorem atlas_corner_reference_sum : Turn.Lifted.sum (by decide) atlasCornerRay cornerPairs =
    Turn.Lifted.compose (Turn.Lifted.fullTurn (by decide)) threeQuarterTurn := by
  change Turn.Lifted.compose (atlasCornerRay ((0, 0), (1, 0)))
    (Turn.Lifted.compose (atlasCornerRay ((1, 0), (1, 1)))
    (Turn.Lifted.compose (atlasCornerRay ((1, 1), (1, 2)))
    (Turn.Lifted.compose (atlasCornerRay ((1, 2), (0, 2)))
    (Turn.Lifted.compose (atlasCornerRay ((0, 2), (0, 3)))
    (Turn.Lifted.compose (atlasCornerRay ((0, 3), (0, 0))) (Turn.Lifted.zero (by decide))))))) = _
  rewrite [atlas_principal_corner_values.1, atlas_principal_corner_values.2.1,
    atlas_principal_corner_values.2.2.1, atlas_principal_corner_values.2.2.2.1,
    atlas_principal_corner_values.2.2.2.2.1, atlas_principal_corner_values.2.2.2.2.2,
    Turn.Lifted.zero_compose, Turn.Lifted.compose_zero,
    ← Turn.Lifted.compose_assoc quarterTurn quarterTurn, quarter_half,
    Turn.Lifted.compose_comm threeQuarterTurn (Turn.Lifted.halfTurn (by decide)),
    ← Turn.Lifted.compose_assoc, Turn.Lifted.halfTurn_compose]
  rfl

/-- Actual principal corner selection gives two turns before the independently computed signed corner correction. -/
private theorem principal_atlas_two : principalAtlasTangentCharge = Turn.Lifted.integerTurns (by decide) 2 := by
  have sides := Turn.Lifted.sum_congr (by decide : (0 : Rational) < 1) outer atlasSideTurn atlasSideReference
    (fun occurrence _ => atlas_side_reference occurrence)
  have corners := Turn.Lifted.sum_congr (by decide : (0 : Rational) < 1) cornerPairs atlasCorner atlasCornerRay
    (fun pair _ => atlas_corner_ray pair)
  have quarterThree : Turn.Lifted.compose quarterTurn threeQuarterTurn = Turn.Lifted.fullTurn (by decide) := by
    apply Turn.Lifted.ext
    · apply Turn.Direction.ext
      decide
    · decide
  change Turn.Lifted.compose _ _ = _
  rewrite [sides, corners, atlas_side_reference_sum, atlas_corner_reference_sum,
    ← Turn.Lifted.compose_assoc, Turn.Lifted.compose_comm quarterTurn (Turn.Lifted.fullTurn (by decide)),
    Turn.Lifted.compose_assoc, quarterThree]
  exact Turn.Lifted.integerTurns_compose (by decide) 1 1

/-- Retain the original four circle-quarter displacement readings without constructing another curve or scanner bank. -/
private def retainedQuarterTurns : VectorData (Turn.Lifted (1 : Rational)) 4 :=
  .cons reduction0.turn (.cons reduction1.turn (.cons reduction2.turn (.cons reduction3.turn .nil)))

/-- Actual original quarter endpoint caches read the supplied base and its genuine upper-axis product. -/
private theorem retained_quarter_endpoints {base : Canonical}
    {prepared : RationalCurve.Turning.Prepared (Circle.circle base) 0 1}
    (reduction : RationalCurve.Turning.Reduction prepared Circle.kernel (1 : Rational)) :
    reduction.1.traversal.initial.direction.value =
      Turn.Direction.normalizedPair (⟨base.re, base.im⟩ : Pair Rational 1) ∧
      reduction.1.traversal.terminal.direction.value = Turn.Direction.normalizedPair
        (⟨(base * imaginaryUnit).re, (base * imaginaryUnit).im⟩ : Pair Rational 1) := by
  constructor
  · have actual := congrArg Turn.Direction.value reduction.initial_direction_eq
    change reduction.1.traversal.initial.direction.value =
      Turn.Direction.normalizedPair (prepared.position 1 reduction.1.interval.lower) at actual
    have endpoint := reduction.1.start_eq.trans prepared.edge_start
    have position : prepared.position 1 reduction.1.interval.lower = (⟨base.re, base.im⟩ : Pair Rational 1) := by
      change (⟨((Circle.circle base).point reduction.1.interval.lower).re,
        ((Circle.circle base).point reduction.1.interval.lower).im⟩ : Pair Rational 1) = _
      rewrite [endpoint, Circle.circle_point_zero]
      rfl
    exact actual.trans (congrArg Turn.Direction.normalizedPair position)
  · have actual := congrArg Turn.Direction.value reduction.terminal_direction_eq
    change reduction.1.traversal.terminal.direction.value =
      Turn.Direction.normalizedPair (prepared.position 1 reduction.1.interval.upper) at actual
    have endpoint := reduction.1.stop_eq.trans prepared.edge_stop
    have position : prepared.position 1 reduction.1.interval.upper =
        (⟨(base * imaginaryUnit).re, (base * imaginaryUnit).im⟩ : Pair Rational 1) := by
      change (⟨((Circle.circle base).point reduction.1.interval.upper).re,
        ((Circle.circle base).point reduction.1.interval.upper).im⟩ : Pair Rational 1) = _
      rewrite [endpoint, Circle.circle_point_one]
      rfl
    exact actual.trans (congrArg Turn.Direction.normalizedPair position)

/-- Each retained quarter has positive quarter displacement from actual endpoint and cut-count evidence. -/
private theorem retained_quarter_turn (tag : Fin 4) : retainedQuarterTurns.get tag = quarterTurn := by
  rcases side_cases tag with rfl | rfl | rfl | rfl
  · exact moving_frame_quarter
  · have initial : reduction1.1.traversal.initial.direction = quarterTurn.direction :=
      Turn.Direction.ext ((retained_quarter_endpoints reduction1).1.trans (by decide))
    have terminal : reduction1.1.traversal.terminal.direction = (Turn.Lifted.halfTurn (by decide)).direction :=
      Turn.Direction.ext ((retained_quarter_endpoints reduction1).2.trans (by decide))
    change reduction1.1.traversal.turn = _
    dsimp only [Turn.Path.Traversal.turn]
    rewrite [initial, terminal, original_crossings.2.1]
    apply Turn.Lifted.ext
    · apply Turn.Direction.ext
      decide
    · decide
  · have initial : reduction2.1.traversal.initial.direction = (Turn.Lifted.halfTurn (by decide)).direction :=
      Turn.Direction.ext ((retained_quarter_endpoints reduction2).1.trans (by decide))
    have terminal : reduction2.1.traversal.terminal.direction = threeQuarterTurn.direction :=
      Turn.Direction.ext ((retained_quarter_endpoints reduction2).2.trans (by decide))
    change reduction2.1.traversal.turn = _
    dsimp only [Turn.Path.Traversal.turn]
    rewrite [initial, terminal, original_crossings.2.2.1]
    apply Turn.Lifted.ext
    · apply Turn.Direction.ext
      decide
    · decide
  · have initial : reduction3.1.traversal.initial.direction = threeQuarterTurn.direction :=
      Turn.Direction.ext ((retained_quarter_endpoints reduction3).1.trans (by decide))
    have terminal : reduction3.1.traversal.terminal.direction = Turn.Direction.one :=
      Turn.Direction.ext ((retained_quarter_endpoints reduction3).2.trans (by decide))
    change reduction3.1.traversal.turn = _
    dsimp only [Turn.Path.Traversal.turn]
    rewrite [initial, terminal, original_crossings.2.2.2]
    apply Turn.Lifted.ext
    · apply Turn.Direction.ext
      decide
    · decide

/-- Retain the original four independent raw polynomial quarter readings in their actual order. -/
public def retainedQuarterRaw : VectorData Int 4 :=
  .cons prepared0.edge.doubledWinding (.cons prepared1.edge.doubledWinding
    (.cons prepared2.edge.doubledWinding (.cons prepared3.edge.doubledWinding .nil)))

/-- Every original quarter raw program has its exact positive reading, including the terminal cut occurrence. -/
private theorem retained_quarter_raw (tag : Fin 4) : retainedQuarterRaw.get tag = 1 := by
  rcases side_cases tag with rfl | rfl | rfl | rfl
  · change prepared0.edge.doubledWinding = 1
    rewrite [prepared0.edge_eq]
    decide
  · change prepared1.edge.doubledWinding = 1
    rewrite [prepared1.edge_eq]
    decide
  · change prepared2.edge.doubledWinding = 1
    rewrite [prepared2.edge_eq]
    decide
  · change prepared3.edge.doubledWinding = 1
    rewrite [prepared3.edge_eq]
    decide

/-- Each outer corner selects original circle-quarter occurrences, retaining the actual top three-arc branch. -/
public def atlasCornerQuarters (pair : (Fin 2 × Fin 4) × (Fin 2 × Fin 4)) : List (Fin 4) :=
  if pair = ((0, 0), (1, 0)) then []
  else if pair = ((1, 2), (0, 2)) then [2, 3, 0]
  else if pair = ((1, 0), (1, 1)) then [0]
  else if pair = ((0, 3), (0, 0)) then [3]
  else [1]

/-- Actual endpoint readbacks identify each principal corner with its retained original circle-quarter path word. -/
private theorem atlas_corner_original_quarters (pair : (Fin 2 × Fin 4) × (Fin 2 × Fin 4))
    (member : pair ∈ cornerPairs) : atlasCorner pair =
      Turn.Lifted.sum (by decide) retainedQuarterTurns.get (atlasCornerQuarters pair) := by
  have same := Turn.Lifted.sum_congr (by decide : (0 : Rational) < 1) (atlasCornerQuarters pair)
    retainedQuarterTurns.get (fun _ => quarterTurn) (fun tag _ => retained_quarter_turn tag)
  have projected : ∀ pair ∈ cornerPairs, (atlasCornerRay pair).direction.value =
      (Turn.Lifted.sum (by decide) (fun _ : Fin 4 => quarterTurn) (atlasCornerQuarters pair)).direction.value := by
    decide
  have counted : ∀ pair ∈ cornerPairs, (atlasCornerRay pair).winding =
      (Turn.Lifted.sum (by decide) (fun _ : Fin 4 => quarterTurn) (atlasCornerQuarters pair)).winding := by decide
  exact (atlas_corner_ray pair).trans ((Turn.Lifted.ext
    (Turn.Direction.ext (projected pair member)) (counted pair member)).trans same.symm)

/-- Read each original moving or physical tangent's actual raw polynomial program at the same outer occurrence. -/
public def atlasSideRaw (occurrence : Fin 2 × Fin 4) : Int :=
  if occurrence.1.val = 0 then (movingScanPreparations.get occurrence.2).edge.doubledWinding
  else ((tangentPreparations.get occurrence.1).get occurrence.2).edge.doubledWinding

/-- Original independent scan agreement determines every actual side raw reading. -/
private theorem atlas_side_raw (occurrence : Fin 2 × Fin 4) : atlasSideRaw occurrence =
    if occurrence.1.val = 0 then
      (((.cons 0 (.cons (-1) (.cons 0 (.cons 1 .nil)))) : VectorData Int 4).get occurrence.2)
    else 0 := by
  rcases occurrence with ⟨cell, side⟩
  rcases cell_cases cell with rfl | rfl
  · exact (moving_scanned_readings side).2.2
  · exact (scanned_tangent_readings 1 side).2.2

/-- Retain the actual ordered side raw word and the genuine oriented original circle-quarter raw word. -/
@[expose] public def principalAtlasRaw : Int :=
  (outer.map atlasSideRaw).foldl (fun count entry => count + entry) 0 +
    ((cornerPairs.flatMap atlasCornerQuarters).map retainedQuarterRaw.get).foldl (fun count entry => count + entry) 0

/-- The independently read original raw programs total eight before the geometry-selected negative corner carry. -/
private theorem principal_atlas_raw : principalAtlasRaw = 8 := by
  have sides : outer.map atlasSideRaw = [0, 0, 0, 0, 0, 1] :=
    (Map.map_congr_left (values := outer) (fun occurrence _ => atlas_side_raw occurrence)).trans (by decide)
  have corners : (cornerPairs.flatMap atlasCornerQuarters).map retainedQuarterRaw.get = [1, 1, 1, 1, 1, 1, 1] :=
    (Map.map_congr_left (values := cornerPairs.flatMap atlasCornerQuarters)
      (fun tag _ => retained_quarter_raw tag)).trans (by decide)
  dsimp only [principalAtlasRaw]
  rewrite [sides, corners]
  decide

/-- Original raw index and genuine principal tangent charge have the authoritative factor-four normalization. -/
public theorem principal_atlas_raw_normalization : principalAtlasRaw = 4 * principalAtlasTangentCharge.winding := by
  rewrite [principal_atlas_two]
  exact principal_atlas_raw

/-- The actual computed original corner correction transports the principal charge to the signed physical/Euler lift. -/
private theorem atlas_correction_sound :
    Turn.Lifted.compose principalAtlasTangentCharge
      (Turn.Lifted.integerTurns (by decide) atlasCornerCorrectionSum) = signedAtlasTangentCharge := by
  have corners := Turn.Lifted.sum_corrections (by decide : (0 : Rational) < 1)
    atlasCorner signedAtlasCorner atlasCornerCorrection cornerPairs
  change Turn.Lifted.sum (by decide) signedAtlasCorner cornerPairs =
    Turn.Lifted.compose (Turn.Lifted.sum (by decide) atlasCorner cornerPairs)
      (Turn.Lifted.integerTurns (by decide) atlasCornerCorrectionSum) at corners
  change Turn.Lifted.compose
    (Turn.Lifted.compose (Turn.Lifted.sum (by decide) atlasSideTurn outer)
      (Turn.Lifted.sum (by decide) atlasCorner cornerPairs)) _ = _
  rewrite [Turn.Lifted.compose_assoc, ← corners]
  rfl

/-- Independently retained raw programs and computed signed carries give the same original Euler normalization. -/
public theorem corrected_atlas_raw_euler : principalAtlasRaw + 4 * atlasCornerCorrectionSum =
    4 * triangleOwner.eulerCharacteristic := by
  rewrite [principal_atlas_raw, atlas_corner_correction_sum, triangle_euler]
  decide

/-- The corrected moving-frame source target has the same independently counted geometric/Euler period. -/
public def moving_frame_euler_source : Equivalence.NamedEquivalent movingFrameTarget.name
    (Multiple.intMultiple signedAtlasTangentCharge.winding realCornerOutput).name := by
  have count := congrArg Turn.Lifted.winding signed_atlas_euler
  change signedAtlasTangentCharge.winding = triangleOwner.eulerCharacteristic at count
  exact moving_frame_assembly.symm.trans (count.symm ▸ gauss_bonnet_euler)

end MovingAxis

/-- The actual eight oriented physical coefficients retain their genuine signed rational constants. -/
private def sideValues : VectorData (VectorData Canonical 4) 2 :=
  .cons (.cons 0 (.cons ⟨2 / 3, 0⟩ (.cons 0 (.cons ⟨-1, 0⟩ .nil))))
    (.cons (.cons 0 (.cons ⟨1 / 2, 0⟩ (.cons 0 (.cons ⟨-2 / 3, 0⟩ .nil)))) .nil)

/-- Original physical point and derivative readbacks identify every whole-side coefficient without sampling. -/
private theorem side_coefficient_constant (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    physicalCoefficient cell side time = (sideValues.get cell).get side := by
  rewrite [physical_eq_boundary cell side time lower upper, ← source_physical cell side time lower upper]
  have positive := (by decide : (0 : Rational) < 1).trans_le ((source_bounds cell side).2.2 time lower upper).1
  rewrite [((sourceExpressions.get cell).get side).eval_scalar time positive.ne',
    source_numerator, source_denominator_value]
  have scalar : ∀ cell : Fin 2, ∀ side : Fin 4,
      (⟨((.cons 0 (.cons 2 (.cons 0 (.cons (-1) .nil)))) : VectorData Rational 4).get side /
        ((.cons 1 (.cons (3 + 2 * shift cell) (.cons 1 (.cons (1 + shift cell) .nil)))) :
          VectorData Rational 4).get side, 0⟩ : Canonical) = (sideValues.get cell).get side := by decide
  exact scalar cell side

/-- Whole-side source admissions retain the same original programs and their genuine constant coefficient readings. -/
private theorem side_constant_admitted (cell : Fin 2) (side : Fin 4) :
    ((programs.get cell).get side).Admits (fun _ => (sideValues.get cell).get side) :=
  (physical_admitted cell side).congr (side_coefficient_constant cell side)

/-- The original numerator/floor caches give the same finite error scale for all eight retained sources. -/
private theorem side_errorScale (cell : Fin 2) (side : Fin 4) :
    ((programs.get cell).get side).errorScale = 16 := by
  rewrite [programs_original, RefinementProgram.ofRational_errorScale]
  decide

/-- Genuine constant-side admission pays every original finite model sample with the actual source budget. -/
private theorem side_constant_sample (cell : Fin 2) (side : Fin 4) (stage : Nat) :
    Norm.Basic.normSq ((((programs.get cell).get side).model stage).integralSample -
      (sideValues.get cell).get side) ≤ quarterRadius 64 stage := by
  have paid := (side_constant_admitted cell side).constant_sample_le ((sideValues.get cell).get side) stage
  have product : (4 : Rational) * 16 = 64 := by
    change ((4 : Nat) : Rational) * ((16 : Nat) : Rational) = ((64 : Nat) : Rational)
    rewrite [Fraction.Cast.natCast_eq_fromInt 4, Fraction.Cast.natCast_eq_fromInt 16,
      Fraction.Cast.natCast_eq_fromInt 64]
    decide
  rewrite [side_errorScale, product] at paid
  exact paid

/-- The original ordered source occurrences and retained whole output have their genuine constant finite-FTC sum.

The output is supplied with its original word identity. A single derived
geometric fold reads the same retained model samples; all head observations
come from the original side cache. No area, source, output or stage factory
is rebuilt, and no desired output equality is accepted.
-/
private def constant_word_output (word : List (Fin 2 × Fin 4)) (output : CoherentNamed)
    (original : output = RefinementProgram.outputSum
      (word.map (fun occurrence => (programs.get occurrence.1).get occurrence.2))) :
    Equivalence.NamedEquivalent output.name (CoherentNamed.Coherence.exact
      (Norm.Sum.Basic.gaussianSum
        (word.map (fun occurrence => (sideValues.get occurrence.1).get occurrence.2)))).name := by
  let geometric := RefinementProgram.geometricSum
    (word.map (fun occurrence => (programs.get occurrence.1).get occurrence.2))
  let value := Norm.Sum.Basic.gaussianSum (word.map (fun occurrence => (sideValues.get occurrence.1).get occurrence.2))
  let scale : Rational := 64 * ((word.length : Rational) * (word.length : Rational))
  have nonnegative : 0 ≤ scale := Arithmetic.mul_nonneg_direct
    (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 64) (by decide))
    (Arithmetic.mul_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _))
      (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)))
  have samples (stage : Nat) : Norm.Basic.normSq (geometric.sample stage - value) ≤ quarterRadius scale stage := by
    have paid := Norm.Sum.Bounds.normSq_gaussianSum_map_sub_le word
      (fun occurrence => (((programs.get occurrence.1).get occurrence.2).model stage).integralSample)
      (fun occurrence => (sideValues.get occurrence.1).get occurrence.2)
      (fun occurrence _ => side_constant_sample occurrence.1 occurrence.2 stage)
    have reading : geometric.sample stage = Norm.Sum.Basic.gaussianSum
        (word.map (fun occurrence => (((programs.get occurrence.1).get occurrence.2).model stage).integralSample)) := by
      rewrite [RefinementProgram.geometricSum_sample_eq_gaussianSum, Map.map_map]
      rfl
    rewrite [reading]
    exact paid.trans_eq (by rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]; ring1)
  exact (RefinementProgram.outputSum_equivalent_geometricSum_ofObservations
    (fun occurrence => (programs.get occurrence.1).get occurrence.2)
    (fun occurrence => (sideObservations.get occurrence.1).get occurrence.2)
    (fun occurrence => side_observation_original occurrence.1 occurrence.2) word output geometric original rfl).trans
      ((Program.Comparison.geometricNamed_equivalent_of_samples_close geometric
        (Geometric.GeometricApproximation.exact value) scale nonnegative samples).trans
          (Geometric.Coherent.Comparison.geometricExact_equivalent_exact value))

/-- Local rational Stokes and the genuine four original side sources give each actual retained area reading. -/
private def area_exact (cell : Fin 2) : Equivalence.NamedEquivalent (areaOutputs.get cell).name
    (CoherentNamed.Coherence.exact (if cell.val = 0 then ⟨-1 / 3, 0⟩ else ⟨-1 / 6, 0⟩)).name := by
  let retained := localComparisons.get cell
  have sides := constant_word_output [(cell, 0), (cell, 1), (cell, 2), (cell, 3)]
    (sideOutputs.get cell) (side_output_original cell)
  have value : Norm.Sum.Basic.gaussianSum
      ([(cell, 0), (cell, 1), (cell, 2), (cell, 3)].map
        (fun occurrence => (sideValues.get occurrence.1).get occurrence.2)) =
      (if cell.val = 0 then ⟨-1 / 3, 0⟩ else ⟨-1 / 6, 0⟩) := by
    rcases cell_cases cell with rfl | rfl <;> decide
  have first : retained.area = areaOutputs.get cell := retained.area_eq.trans
    (vectorOfFn_apply (fun index : Fin 2 => (areaPrograms.get index).output) cell).symm
  have last := retained.sides_eq.trans (side_output_original cell).symm
  have comparison := retained.comparison
  have adopted := Eq.ndrec (motive := fun output => Equivalence.NamedEquivalent output.name retained.sides.name)
    comparison first
  have boundary := Eq.ndrec
    (motive := fun output => Equivalence.NamedEquivalent (areaOutputs.get cell).name output.name) adopted last
  exact boundary.trans (value ▸ sides)

/-- Actual finite occurrence sewing and the eight genuine signed side sources give the unchanged total area output. -/
private def total_area_exact : Equivalence.NamedEquivalent summed.area.name
    (CoherentNamed.Coherence.exact ⟨-1 / 2, 0⟩).name := by
  have sides := constant_word_output
    [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3)]
    summed.sides summed.sides_eq
  have value : Norm.Sum.Basic.gaussianSum
      ([(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3)].map
        (fun occurrence : Fin 2 × Fin 4 => (sideValues.get occurrence.1).get occurrence.2)) = ⟨-1 / 2, 0⟩ := by decide
  exact summed.comparison.trans (value ▸ sides)

/-- Both actual area observations and their unchanged original aggregate are operationally nonzero.

The values -1/3, -1/6 and -1/2 follow from genuine source admissions,
finite polynomial FTC and the independently constructed local Stokes
comparisons. The argument does not use any frame angular charge or winding.
-/
public theorem area_outputs_nonzero :
    (∀ cell, Equivalence.NamedEquivalent (areaOutputs.get cell).name
      (CoherentNamed.Coherence.exact 0).name → False) ∧
    (Equivalence.NamedEquivalent summed.area.name (CoherentNamed.Coherence.exact 0).name → False) := by
  have different (value : Canonical) (nonzero : value ≠ 0)
      (same : Equivalence.NamedEquivalent (CoherentNamed.Coherence.exact value).name
        (CoherentNamed.Coherence.exact 0).name) : False :=
    nonzero (same.constant_samples_eq value 0
      (fun stage => Sequence.Name.Exact.exactNamedSample value stage)
      (fun stage => Sequence.Name.Exact.exactNamedSample 0 stage))
  constructor
  · intro cell zero
    exact different _ (by rcases cell_cases cell with rfl | rfl <;> decide) ((area_exact cell).symm.trans zero)
  · intro zero
    exact different _ (by decide) (total_area_exact.symm.trans zero)

/-- The actual signed-curvature output has positive half-unit operational value by original side FTC and Stokes. -/
private def curvature_exact : Equivalence.NamedEquivalent curvatureOutput.name
    (CoherentNamed.Coherence.exact ⟨1 / 2, 0⟩).name := by
  have value : -(⟨-1 / 2, 0⟩ : Canonical) = ⟨1 / 2, 0⟩ := by decide
  exact (coherentNeg_respects summed.area (CoherentNamed.Coherence.exact ⟨-1 / 2, 0⟩)
    total_area_exact).trans (value ▸ Arithmetic.Neg.exactNeg ⟨-1 / 2, 0⟩)

/-- The unchanged actual curvature output is nonzero independently of every frame-angular or winding reading. -/
public theorem curvature_output_nonzero :
    Equivalence.NamedEquivalent curvatureOutput.name (CoherentNamed.Coherence.exact 0).name → False := by
  intro zero
  have different : (⟨1 / 2, 0⟩ : Canonical) ≠ 0 := by decide
  have same := curvature_exact.symm.trans zero
  exact different (same.constant_samples_eq ⟨1 / 2, 0⟩ 0
    (fun stage => Sequence.Name.Exact.exactNamedSample ⟨1 / 2, 0⟩ stage)
    (fun stage => Sequence.Name.Exact.exactNamedSample 0 stage))

end MetricConnection

end Purelib.Examples.RationalFunctions.MappedBoxSewing
