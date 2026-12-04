module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing
public import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Integral
public import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
public import Purelib.RationalFunctions.Multivariate.Identity
public import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Plane.Metric.Euclidean
import Purelib.Geometry.Plane.Metric.Field.Constant
import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Geometry.Rational.Box.Polynomial.Rational
public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source
public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Sewing
public import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-!
# Original mapped-cell chart corrections on the same retained source banks

The original parent is imported with all bodies because finite coefficient
identities must reduce its private retained metric, chart and angular caches.
No original fixture data is copied or promoted to the library. The two
original maps and one genuine polynomial slope chart retain their own actual
expression/pullback/frame data. The latter's nonzero correction adopts the
parent's same angular coefficients, program owners, head bank and whole output.
Only local extension over the original box is asserted; no inverse or
physical image-coverage conclusion follows from it.
-/

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.RationalMap
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.RationalFunctions.Multivariate.RationalFunction
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

/-- The original unit-box ordinate gives the retained positive rational-circle denominator. -/
@[expose] public def slopeDenominator : Sparse Rational 2 :=
  Sparse.add (Sparse.constant 1) (Sparse.pow (Sparse.atom 1) 2)

/-- The actual radial coordinate remains strictly positive on the original closed unit box. -/
@[expose] public def sourceRadius : Sparse Rational 2 := Sparse.add (Sparse.constant 1) (Sparse.atom 0)

/-- A polynomial radial-circle chart retains its genuine varying circle direction as the first Jacobian column. -/
@[expose] public def slopeMap : RationalMap :=
  ⟨⟨Sparse.mul sourceRadius (Sparse.sub (Sparse.constant 1) (Sparse.pow (Sparse.atom 1) 2)), Sparse.constant 1⟩,
    ⟨Sparse.mul (Sparse.mul (Sparse.constant 2) sourceRadius) (Sparse.atom 1), Sparse.constant 1⟩⟩

/-- Materialize the original first, second and Jacobian banks for this additional actual chart once. -/
@[expose] public def slopeExpressions := Expressions.ofMap slopeMap

/-- Both genuine polynomial coordinates keep their actual constant denominator. -/
public theorem slope_defined (point : Canonical) : slopeMap.Defined ⟨point.re, point.im⟩ := by
  constructor <;> change (Sparse.constant (1 : Rational)).eval _ ≠ 0 <;>
    rewrite [Sparse.eval_constant] <;> decide

/-- Finite original coefficient tables identify the varying chart Jacobian with its positive factor. -/
public theorem slope_determinant_identity : slopeExpressions.determinant.Identity
    (⟨Sparse.mul (Sparse.mul (Sparse.constant 2) sourceRadius) slopeDenominator,
      Sparse.constant 1⟩ : RationalFunction 2) := by
  decide

/-- The same actual varying map is genuinely admitted everywhere on the original box. -/
public theorem slope_admitted (point : Canonical) (inside : box.Contains point) :
    slopeExpressions.Admitted ⟨point.re, point.im⟩ := by
  refine ⟨slope_defined point, ?_⟩
  have actual := slope_determinant_identity.eval (environment point)
    (slopeExpressions.determinant_defined _ (slope_defined point)) (by
      change (Sparse.constant (1 : Rational)).eval _ ≠ 0; rewrite [Sparse.eval_constant]; decide)
  change slopeExpressions.determinant.eval (environment point) ≠ 0
  rewrite [actual]
  change (Sparse.mul (Sparse.mul (Sparse.constant 2) sourceRadius) slopeDenominator).eval (environment point) /
    (Sparse.constant (1 : Rational)).eval (environment point) ≠ 0
  rewrite [Sparse.eval_constant]
  change (Sparse.mul (Sparse.mul (Sparse.constant 2) sourceRadius) slopeDenominator).eval (environment point) *
    (1 : Rational)⁻¹ ≠ 0
  rewrite [show (1 : Rational)⁻¹ = 1 from rfl, mul_one, Sparse.eval_mul, Sparse.eval_mul,
    sourceRadius, slopeDenominator, Sparse.eval_add, Sparse.eval_add, Sparse.eval_constant, Sparse.eval_constant,
    Sparse.eval_atom, Sparse.eval_pow, Sparse.eval_atom]
  exact (Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct (by decide)
      (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) inside.1))
    (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct point.im))).ne'

/-- The three actual chart entries preserve both original non-affine maps and the additional radial-circle map. -/
@[expose] public def chartMaps : VectorData RationalMap 3 :=
  .cons (maps.get 0) (.cons (maps.get 1) (.cons slopeMap .nil))

/-- Retain the two original expression pointers and the one genuinely missing polar expression bank. -/
@[expose] public def chartExpressions : DependentVector (fun index => Expressions (chartMaps.get index)) :=
  .cons (expressions.get 0) (.cons (expressions.get 1) (.cons slopeExpressions .nil))

/-- The additional slope chart uses the original Euclidean Gram field, without duplicating a metric representation. -/
@[expose] public def flatMetric := Metric.Field.constant Metric.Gram.euclidean

/-- Cache the genuine constant metric's original first and second banks once. -/
@[expose] public def flatPartials := Metric.Field.Expressions.ofMetric flatMetric

/-- The additional original connection bank is derived from those same actual metric partials. -/
@[expose] public def flatConnection := Metric.Connection.Expressions.ofPartials flatPartials

/-- The additional actual curvature expressions retain that same original connection bank. -/
@[expose] public def flatCurvature := Metric.Curvature.Expressions.ofConnection flatConnection

/-- The original constant field has its genuine determinant-density coefficient identity. -/
public theorem flatFactor : Metric.Field.DeterminantFactor flatMetric 1 (RationalFunction.constant 1) :=
  .ofConstant flatMetric 1 1 (by decide) (by decide) (by decide)

/-- Cache the additional original scaled connection once. -/
@[expose] public def flatScaled := Scaled.ofCurvature flatCurvature flatFactor.factorization

/-- Each original chart retains its actual target metric rather than copying coefficients into a uniform owner. -/
@[expose] public def chartMetrics : VectorData Metric.Field 3 := .cons metric (.cons metric (.cons flatMetric .nil))

/-- Retain each original metric partial bank at its actual target-field index. -/
@[expose]
public def chartMetricPartials : DependentVector (fun index => Metric.Field.Expressions (chartMetrics.get index)) :=
  .cons metricPartials (.cons metricPartials (.cons flatPartials .nil))

/-- Keep each actual target connection bank at its original dependent metric and partial indices. -/
@[expose] public def chartConnections : DependentVector (fun index =>
    Metric.Connection.Expressions (chartMetrics.get index) (chartMetricPartials.get index)) :=
  .cons connectionExpressions (.cons connectionExpressions (.cons flatConnection .nil))

/-- The actual curvature expression owners remain the original corresponding connection refinements. -/
@[expose] public def chartCurvatures :
    DependentVector (fun index => Metric.Curvature.Expressions (chartConnections.get index)) :=
  .cons curvatureExpressions (.cons curvatureExpressions (.cons flatCurvature .nil))

/-- Each chart's supplied original density expression is retained with its metric bank. -/
@[expose] public def chartDensities : VectorData (RationalFunction 2) 3 :=
  .cons metricDensity (.cons metricDensity (.cons (RationalFunction.constant 1) .nil))

/-- Derive each actual retained determinant factor without introducing a second metric certificate owner. -/
public theorem chartFactors (index : Fin 3) :
    Metric.Field.DeterminantFactor (chartMetrics.get index) 1 (chartDensities.get index) := by
  have all : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2 := by decide
  rcases all index with rfl | rfl | rfl
  · exact metricFactor
  · exact metricFactor
  · exact flatFactor

/-- Retain the actual original scaled connection for every heterogeneous target metric. -/
@[expose] public def chartScaleds : DependentVector (fun index =>
    Scaled (chartCurvatures.get index) (chartFactors index).factorization) :=
  .cons scaled (.cons scaled (.cons flatScaled .nil))

/-- Each chart's original nominal metric pullback is materialized once outside point and stage readers. -/
@[expose] public def chartPullbacks : DependentVector (fun index =>
    Metric.Field.Pullback (chartMetrics.get index) (chartExpressions.get index)) :=
  .ofFn fun index => Metric.Field.Pullback.ofMap (chartMetrics.get index) (chartExpressions.get index)

/-- Cache each actual original frame-coordinate, norm and mixed-partial correction bank once. -/
@[expose] public def chartChanges : DependentVector (fun index =>
    Scaled.FrameChange (chartScaleds.get index) (chartPullbacks.get index)) :=
  .ofFn fun index => Scaled.FrameChange.ofPullback (chartScaleds.get index) (chartPullbacks.get index)

/-- The canonical correction on the original diagonal charts retains the exact original zero expressions. -/
@[expose] public def zeroForms : VectorData (RationalFunction 2) 2 :=
  .cons (RationalFunction.constant 0) (.cons (RationalFunction.constant 0) .nil)

/-- The additional actual chart adopts the parent's exact original nonzero angular form bank. -/
public abbrev slopeForms := movingAngularForms

/-- Both original zero forms and the additional actual slope form retain their exact expression banks. -/
@[expose] public def chartForms : VectorData (VectorData (RationalFunction 2) 2) 3 :=
  .cons zeroForms (.cons zeroForms (.cons slopeForms .nil))

/-- Every original three-position occurrence is one of its actual bounded entries. -/
private theorem chart_cases (index : Fin 3) : index = 0 ∨ index = 1 ∨ index = 2 := by
  have all : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2 := by decide
  exact all index

/-- Exact retained coefficient tables identify chart 0's component 0 without expanding unrelated occurrences. -/
private theorem chart_identity_0_0 :
    ((chartForms.get 0).get 0).Identity ((chartChanges.get 0).forms.get 0) := by
  decide

/-- Exact retained coefficient tables identify chart 0's component 1 without expanding unrelated occurrences. -/
private theorem chart_identity_0_1 :
    ((chartForms.get 0).get 1).Identity ((chartChanges.get 0).forms.get 1) := by
  decide

/-- Exact retained coefficient tables identify chart 1's component 0 without expanding unrelated occurrences. -/
private theorem chart_identity_1_0 :
    ((chartForms.get 1).get 0).Identity ((chartChanges.get 1).forms.get 0) := by
  decide

/-- Exact retained coefficient tables identify chart 1's component 1 without expanding unrelated occurrences. -/
private theorem chart_identity_1_1 :
    ((chartForms.get 1).get 1).Identity ((chartChanges.get 1).forms.get 1) := by
  decide

/-- Exact retained coefficient tables identify chart 2's component 0 without expanding unrelated occurrences. -/
private theorem chart_identity_2_0 :
    ((chartForms.get 2).get 0).Identity ((chartChanges.get 2).forms.get 0) := by
  decide

/-- The genuine nonzero slope correction is checked at the actual Euclidean chart-frame expressions. -/
private theorem chart_identity_2_1 :
    ((chartForms.get 2).get 1).Identity ((chartChanges.get 2).forms.get 1) := by
  decide

/-- Genuine finite coefficient identities derive correction meaning from the SAME retained chart banks. -/
public theorem chart_identities (index : Fin 3) (component : Fin 2) :
    ((chartForms.get index).get component).Identity ((chartChanges.get index).forms.get component) := by
  rcases chart_cases index with rfl | rfl | rfl <;> rcases cell_cases component with rfl | rfl
  · exact chart_identity_0_0
  · exact chart_identity_0_1
  · exact chart_identity_1_0
  · exact chart_identity_1_1
  · exact chart_identity_2_0
  · exact chart_identity_2_1

/-- One genuine uniform bound bank pays the constant and slope coefficients on the same original unit box. -/
@[expose] public def correctionData : VectorData (VectorData Rational 5) 2 :=
  let scalar : VectorData Rational 5 := .cons 1 (.cons 4 (.cons 4 (.cons 0 (.cons 0 .nil))))
  .cons scalar (.cons scalar .nil)

/-- The original constant-zero coefficient and both actual coordinate partials satisfy the retained squared bounds. -/
private theorem zero_bounds (direction : Fin 2) :
    Reciprocal.CoefficientBounds box (RationalFunction.constant 0) direction (correctionData.get 0) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro point _
  have derivative : (Sparse.derivative direction (Sparse.constant (1 : Rational) : Sparse Rational 2)).terms =
      (Sparse.zero : Sparse Rational 2).terms := by
    rcases cell_cases direction with rfl | rfl <;> decide
  have numerator : (Sparse.derivative direction (Sparse.constant (0 : Rational) : Sparse Rational 2)).terms =
      (Sparse.zero : Sparse Rational 2).terms := by
    rcases cell_cases direction with rfl | rfl <;> decide
  change 1 ≤ (Sparse.constant (1 : Rational)).eval (environment point) ^ 2 ∧
    (Sparse.constant (1 : Rational)).eval (environment point) ^ 2 ≤ 4 ∧
    (Sparse.constant (0 : Rational)).eval (environment point) ^ 2 ≤ 4 ∧
    (Sparse.derivative direction (Sparse.constant (0 : Rational))).eval (environment point) ^ 2 ≤ 0 ∧
    (Sparse.derivative direction (Sparse.constant (1 : Rational))).eval (environment point) ^ 2 ≤ 0
  rewrite [Sparse.eval_constant, Sparse.eval_constant,
    Sparse.eval_eq_of_terms_eq (environment point) numerator,
    Sparse.eval_eq_of_terms_eq (environment point) derivative, Sparse.eval_zero]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- The genuine nonzero slope form has positive denominator and zero transverse numerator/denominator partials. -/
private theorem slope_bounds : Reciprocal.CoefficientBounds box (slopeForms.get 1) 0 (correctionData.get 1) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro point inside
  have square : point.im ^ 2 ≤ 1 :=
    (Arithmetic.pow_le_pow_direct inside.2.2.1 inside.2.2.2 2).trans_eq (by decide)
  have denominatorLower : 1 ≤ 1 + point.im ^ 2 :=
    (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl (1 : Rational))
      (Arithmetic.sq_nonneg_direct point.im)).trans_eq (by ring1)
  have denominatorUpper : 1 + point.im ^ 2 ≤ 2 :=
    (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl (1 : Rational)) square).trans_eq (by decide)
  have numerator : (Sparse.derivative 0 (slopeForms.get 1).numerator).terms =
      (Sparse.zero : Sparse Rational 2).terms := by decide
  have denominator : (Sparse.derivative 0 (slopeForms.get 1).denominator).terms =
      (Sparse.zero : Sparse Rational 2).terms := by decide
  have denominator_value : (slopeForms.get 1).denominator.eval (environment point) = 1 + point.im ^ 2 := by
    change (Sparse.add (Sparse.constant 1) (Sparse.mul (Sparse.atom 1) (Sparse.atom 1))).eval _ = _
    rewrite [Sparse.eval_add, Sparse.eval_constant, Sparse.eval_mul, Sparse.eval_atom]
    change 1 + point.im * point.im = 1 + point.im ^ 2
    ring1
  change 1 ≤ (slopeForms.get 1).denominator.eval (environment point) ^ 2 ∧
    (slopeForms.get 1).denominator.eval (environment point) ^ 2 ≤ 4 ∧
    (Sparse.constant (2 : Rational)).eval (environment point) ^ 2 ≤ 4 ∧
    (Sparse.derivative 0 (slopeForms.get 1).numerator).eval (environment point) ^ 2 ≤ 0 ∧
    (Sparse.derivative 0 (slopeForms.get 1).denominator).eval (environment point) ^ 2 ≤ 0
  rewrite [denominator_value, Sparse.eval_constant,
    Sparse.eval_eq_of_terms_eq (environment point) numerator,
    Sparse.eval_eq_of_terms_eq (environment point) denominator, Sparse.eval_zero]
  refine ⟨?_, ?_, by decide, by decide, by decide⟩
  · exact (show (1 : Rational) = 1 ^ 2 by decide).trans_le
      (Arithmetic.pow_le_pow_direct (by decide) denominatorLower 2)
  · exact (Arithmetic.pow_le_pow_direct ((by decide : (0 : Rational) ≤ 1).trans denominatorLower)
      denominatorUpper 2).trans_eq (by decide)

/-- Every actual correction coefficient retains its genuine full-box squared bounds. -/
public theorem correction_bounds (index : Fin 3) :
    Family.ReciprocalBounds box (chartForms.get index) correctionData := by
  rcases chart_cases index with rfl | rfl | rfl
  · exact ⟨zero_bounds 1, zero_bounds 0⟩
  · exact ⟨zero_bounds 1, zero_bounds 0⟩
  · exact ⟨zero_bounds 1, slope_bounds⟩

/-- Materialize each genuine coefficient parameter once outside all finite stage callbacks. -/
public def correctionParameters : VectorData (VectorData (Sparse Rational 2) 2) 3 := vectorOfFn fun index =>
  vectorOfFn fun component => Reciprocal.parameter ((chartForms.get index).get component) 4

/-- Materialize the same original scaled numerator factors once before source stages are requested. -/
public def correctionNumerators : VectorData (VectorData (Sparse Rational 2) 2) 3 := vectorOfFn fun index =>
  vectorOfFn fun component => Reciprocal.scaledNumerator ((chartForms.get index).get component) 4

/-- The exact parameter readback retains its original coefficient and uniform denominator-square bound. -/
public theorem correction_parameter (index : Fin 3) (component : Fin 2) :
    (correctionParameters.get index).get component =
      Reciprocal.parameter ((chartForms.get index).get component) ((correctionData.get component).get 1) := by
  rewrite [show correctionParameters.get index = _ from vectorOfFn_apply _ index, vectorOfFn_apply]
  rcases cell_cases component with rfl | rfl <;> rfl

/-- The exact numerator readback retains its same original coefficient and denominator-square bound. -/
public theorem correction_numerator (index : Fin 3) (component : Fin 2) :
    (correctionNumerators.get index).get component =
      Reciprocal.scaledNumerator ((chartForms.get index).get component) ((correctionData.get component).get 1) := by
  rewrite [show correctionNumerators.get index = _ from vectorOfFn_apply _ index, vectorOfFn_apply]
  rcases cell_cases component with rfl | rfl <;> rfl

/-- The actual common finite contraction block is computed once from the retained uniform bounds. -/
private def correctionBlock := Geometric.Contraction.block (1 : Rational) 4

/-- Each requested stage reads the original cached factors and constructs its genuine finite reciprocal prefixes. -/
public def correctionTables (index : Fin 3) (stage : Nat) : VectorData (Sparse Rational 2) 2 :=
  vectorOfFn fun component => Sparse.mul ((correctionNumerators.get index).get component)
    (Sparse.Geometric.sum ((correctionParameters.get index).get component) (correctionBlock * (2 * stage + 2)))

/-- The horizontal stage table is a projection from that original finite reciprocal pair. -/
@[expose] public def correctionHorizontal (index : Fin 3) (stage : Nat) := (correctionTables index stage).get 0

/-- The vertical stage table is a projection from the same original finite reciprocal pair. -/
@[expose] public def correctionVertical (index : Fin 3) (stage : Nat) := (correctionTables index stage).get 1

/-- Both original finite model schedules retain their exact cached parameter and numerator provenance. -/
public theorem correction_models (index : Fin 3) : Family.ReciprocalModels (chartForms.get index) correctionData
    (correctionParameters.get index) (correctionNumerators.get index)
    (correction_parameter index) (correction_numerator index)
    (correctionHorizontal index) (correctionVertical index) := by
  constructor <;> intro stage <;> exact vectorOfFn_apply _ _

/-- Construct each original Green boundary from the one actual pair of retained stage polynomials. -/
@[expose] public def correctionFamily (index : Fin 3) (stage : Nat) :
    PolynomialBoundary box (correctionHorizontal index stage) (correctionVertical index stage) :=
  let tables := correctionTables index stage
  PolynomialBoundary.ofPolynomials box (tables.get 0) (tables.get 1)

/-- Retain the actual two cross partials once for every genuine correction form. -/
public def correctionPartials : VectorData (VectorData (RationalFunction 2) 2) 3 := vectorOfFn fun index =>
  .cons (((chartForms.get index).get 0).derivative 1) (.cons (((chartForms.get index).get 1).derivative 0) .nil)

/-- Retain the actual curl as the difference of those same original partial caches. -/
@[expose] public def correctionCurls : VectorData (RationalFunction 2) 3 := vectorOfFn fun index =>
  RationalFunction.sub ((correctionPartials.get index).get 1) ((correctionPartials.get index).get 0)

/-- The actual partial bank reads its same original two cross derivatives. -/
public theorem correction_partials (index : Fin 3) :
    Family.CurlPartials (chartForms.get index) (correctionPartials.get index) := by
  rewrite [show correctionPartials.get index = _ from vectorOfFn_apply _ index]
  exact ⟨rfl, rfl⟩

/-- True reciprocal residuals derive each original family's actual request coherence. -/
public theorem correction_coherent (index : Fin 3) :
    Family.Coherent (correctionFamily index) (Family.reciprocalProgramScale box correctionData) :=
  Family.reciprocal_coherent (correctionFamily index) (correction_bounds index) (correction_models index)
    (correction_partials index) (correctionCurls.get index) (vectorOfFn_apply _ index)

/-- Cache every independent original correction area program once from its genuine model family and payments. -/
@[expose] public def correctionPrograms : VectorData CachedProgram 3 := vectorOfFn fun index =>
  Family.program (correctionFamily index) (Family.reciprocalProgramScale box correctionData)
    (Family.reciprocalProgramScale_nonnegative (correction_bounds index)) (correction_coherent index)

/-- Every original chart is admitted on the actual retained box, with its genuine determinant sign. -/
public theorem chart_admitted (index : Fin 3) (point : Canonical) (inside : box.Contains point) :
    (chartExpressions.get index).Admitted ⟨point.re, point.im⟩ := by
  rcases chart_cases index with rfl | rfl | rfl
  · exact ⟨map_defined 0 point inside, (determinant_positive 0 point inside).ne'⟩
  · exact ⟨map_defined 1 point inside, (determinant_positive 1 point inside).ne'⟩
  · exact slope_admitted point inside

/-- Read each genuine numeric map differential from its own original expression and point bank. -/
@[expose] public def chartMapData (index : Fin 3) (point : Canonical) (inside : box.Contains point) :=
  Differential.ofPoint (chartExpressions.get index) ⟨point.re, point.im⟩ (chart_admitted index point inside)

/-- Every actual original target metric is admitted at its same retained mapped point. -/
public theorem chart_target_admitted (index : Fin 3) (point : Canonical) (inside : box.Contains point) :
    (chartMetrics.get index).Admitted (chartMapData index point inside).image := by
  rewrite [(chartMapData index point inside).image_eq]
  rcases chart_cases index with rfl | rfl | rfl
  · exact curvatureAdmitted 0 point inside
  · exact curvatureAdmitted 1 point inside
  · exact Metric.Field.constant_admitted _ Metric.Gram.euclidean_positive _

/-- Retain the genuine original target metric differential at that exact map-image index. -/
@[expose] public def chartTargetData (index : Fin 3) (point : Canonical) (inside : box.Contains point) :=
  Metric.Field.Differential.ofPoint (chartMetricPartials.get index) (chartMapData index point inside).image
    (chart_target_admitted index point inside)

/-- The original determinant factor constructs the actual coordinate frame on the same retained metric differential. -/
private def chartFrame (index : Fin 3) (point : Canonical) (inside : box.Contains point) :=
  (chartFactors index).frame (chartTargetData index point inside)

/-- The original map and target metric caches define the same correction coordinates throughout the original box. -/
public theorem chart_coordinates_defined (index : Fin 3) (point : Canonical) (inside : box.Contains point) :
    (chartChanges.get index).coordinates.Defined ⟨point.re, point.im⟩ :=
  (chartChanges.get index).coordinates_defined (factor := chartFactors index)
    (chartMapData index point inside) (chart_target_admitted index point inside)

/-- The same retained image-frame cache excludes zero of the original quadratic correction norm. -/
public theorem chart_norm_nonzero (index : Fin 3) (point : Canonical) (inside : box.Contains point) :
    (chartChanges.get index).norm.eval (Point.environment ⟨point.re, point.im⟩) ≠ 0 :=
  ((chartChanges.get index).norm_positive (chartMapData index point inside) (chartFrame index point inside)).ne'

/-- Each actual frame correction derives zero-integrand meaning from genuine map, metric and frame data over the box. -/
public theorem correction_integrates (index : Fin 3) : Family.Integrates (correctionFamily index) (fun _ => 0)
    (Family.reciprocalCurlScale correctionData) (correctionPrograms.get index) :=
  (chartChanges.get index).integrates (chart_identities index) (correction_partials index) (correctionCurls.get index)
    (vectorOfFn_apply _ index) (correctionFamily index) (correction_bounds index) (correction_models index)
    (correctionPrograms.get index) (vectorOfFn_apply _ index) (chart_admitted index) (chartMapData index)
    (chart_target_admitted index) (chartTargetData index) (chartFrame index)

/-- The constant correction uses the same original zero program at all four ordered side occurrences. -/
@[expose] public def zeroPrograms : VectorData RefinementProgram 4 :=
  .cons ordinaryProgram (.cons ordinaryProgram (.cons ordinaryProgram (.cons ordinaryProgram .nil)))

/-- Retain all genuine per-chart program banks in the original chart order. -/
@[expose] public def sidePrograms : VectorData (VectorData RefinementProgram 4) 3 :=
  .cons zeroPrograms (.cons zeroPrograms (.cons angularPrograms .nil))

/-- Read one original oriented box-side coefficient without changing its physical parameter or displacement. -/
@[expose] public def correctionCoefficient (index : Fin 3) (side : Fin 4) (time : Rational) : Canonical :=
  if side.val = 0 then Box.bottomCoefficient box ((chartForms.get index).get 0) time
  else if side.val = 1 then Box.rightCoefficient box ((chartForms.get index).get 1) time
  else if side.val = 2 then Box.topCoefficient box ((chartForms.get index).get 0) time
  else Box.leftCoefficient box ((chartForms.get index).get 1) time

/-- Every actual side of the two zero correction forms admits its retained original constant program. -/
private theorem zero_side_admitted (index : Fin 3) (zero : index = 0 ∨ index = 1) (side : Fin 4) :
    ((sidePrograms.get index).get side).Admits (correctionCoefficient index side) := by
  rcases zero with rfl | rfl <;> rcases side_cases side with rfl | rfl | rfl | rfl <;>
    apply (constant_admitted 0).congr <;> intro time _ _ <;> apply Canonical.ext <;>
      dsimp [correctionCoefficient, chartForms, zeroForms, VectorData.get,
        Box.bottomCoefficient, Box.rightCoefficient, Box.topCoefficient, Box.leftCoefficient]
  all_goals try rewrite [ite_eq_right (by decide : ¬ ((3 : Fin 4).val = 1))]
  all_goals try rewrite [ite_eq_right (by decide : ¬ ((3 : Fin 4).val = 2))]
  all_goals simp only [RationalFunction.eval_constant, -eq_self, -iff_self]
  all_goals ring1

/-- The actual same angular side expression reads the genuine original radial-circle correction coefficient. -/
public theorem slope_side_value (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (angularExpressions.get side).eval ⟨time, 0⟩ = correctionCoefficient 2 side time := by
  have forward : (0 : Rational) + time * (1 - 0) = time := by ring1
  have backward : (1 : Rational) + time * (0 - 1) = 1 - time := by ring1
  rewrite [angular_expression_value side time lower upper]
  rcases side_cases side with rfl | rfl | rfl | rfl
  · have observed := (moving_angular_value (⟨0 + time * (1 - 0), 0⟩ : Point Rational)).1
    change (⟨-(0 : Rational) * (2 / (1 + (0 : Rational) ^ 2)), 0⟩ : Canonical) =
      ⟨(1 - 0) * (movingAngularForms.get 0).eval
        (Point.environment (⟨0 + time * (1 - 0), 0⟩ : Point Rational)), 0⟩
    rewrite [observed]
    apply Canonical.ext <;> ring1
  · have observed := (moving_angular_value (⟨1, 0 + time * (1 - 0)⟩ : Point Rational)).2
    change (⟨-(-1 : Rational) * (2 / (1 + time ^ 2)), 0⟩ : Canonical) =
      ⟨(1 - 0) * (movingAngularForms.get 1).eval
        (Point.environment (⟨1, 0 + time * (1 - 0)⟩ : Point Rational)), 0⟩
    rewrite [observed, forward]
    apply Canonical.ext <;> ring1
  · have observed := (moving_angular_value (⟨1 + time * (0 - 1), 1⟩ : Point Rational)).1
    change (⟨-(0 : Rational) * (2 / (1 + (1 : Rational) ^ 2)), 0⟩ : Canonical) =
      ⟨(0 - 1) * (movingAngularForms.get 0).eval
        (Point.environment (⟨1 + time * (0 - 1), 1⟩ : Point Rational)), 0⟩
    rewrite [observed]
    apply Canonical.ext <;> ring1
  · have observed := (moving_angular_value (⟨0, 1 + time * (0 - 1)⟩ : Point Rational)).2
    change (⟨-(1 : Rational) * (2 / (1 + (1 - time) ^ 2)), 0⟩ : Canonical) =
      ⟨(0 - 1) * (movingAngularForms.get 1).eval
        (Point.environment (⟨0, 1 + time * (0 - 1)⟩ : Point Rational)), 0⟩
    rewrite [observed, backward]
    apply Canonical.ext <;> ring1

/-- The same original angular programs admit the actual whole boundary of the radial-circle chart correction. -/
private theorem slope_side_admitted (side : Fin 4) :
    ((sidePrograms.get 2).get side).Admits (correctionCoefficient 2 side) :=
  (angular_admitted side).congr (slope_side_value side)

/-- Every genuine correction program bank admits the actual same-box oriented coefficients. -/
private theorem correction_side_admitted (index : Fin 3) (side : Fin 4) :
    ((sidePrograms.get index).get side).Admits (correctionCoefficient index side) := by
  rcases chart_cases index with rfl | rfl | rfl
  · exact zero_side_admitted 0 (Or.inl rfl) side
  · exact zero_side_admitted 1 (Or.inr rfl) side
  · exact slope_side_admitted side

/-- The actual bottom source has the genuine positive horizontal displacement of its original box. -/
public theorem correction_bottom (index : Fin 3) : ((sidePrograms.get index).get 0).Admits
    (Box.bottomCoefficient box ((chartForms.get index).get 0)) := correction_side_admitted index 0

/-- The actual right source has the genuine positive vertical displacement of its original box. -/
public theorem correction_right (index : Fin 3) : ((sidePrograms.get index).get 1).Admits
    (Box.rightCoefficient box ((chartForms.get index).get 1)) := correction_side_admitted index 1

/-- The actual top source has the genuine negative horizontal displacement of its original box. -/
public theorem correction_top (index : Fin 3) : ((sidePrograms.get index).get 2).Admits
    (Box.topCoefficient box ((chartForms.get index).get 0)) := correction_side_admitted index 2

/-- The actual left source has the genuine negative vertical displacement of its original box. -/
public theorem correction_left (index : Fin 3) : ((sidePrograms.get index).get 3).Admits
    (Box.leftCoefficient box ((chartForms.get index).get 1)) := correction_side_admitted index 3

/-- The zero head bank adopts the same original zero observation at all four repeated occurrences. -/
@[expose] public def zeroHeads : VectorData CoherentNamed 4 :=
  .cons ordinaryObservation (.cons ordinaryObservation
    (.cons ordinaryObservation (.cons ordinaryObservation .nil)))

/-- Retain every actual head bank before constructing any whole output or comparison. -/
@[expose] public def correctionHeads : VectorData (VectorData CoherentNamed 4) 3 :=
  .cons zeroHeads (.cons zeroHeads (.cons angularObservations .nil))

/-- Every original side-head cache reads its exact supplied original program output. -/
public theorem correction_head (index : Fin 3) (side : Fin 4) :
    (correctionHeads.get index).get side = ((sidePrograms.get index).get side).output := by
  rcases chart_cases index with rfl | rfl | rfl <;> rcases side_cases side with rfl | rfl | rfl | rfl <;> rfl

/-- The actual area output observations are cached once before all local comparisons. -/
@[expose] public def correctionAreas : VectorData CoherentNamed 3 :=
  vectorOfFn fun index => (correctionPrograms.get index).output

/-- The actual area geometric views are cached once from the same retained original programs. -/
@[expose] public def correctionAreaGeometric := vectorOfFn fun index : Fin 3 => (correctionPrograms.get index).geometric

/-- Compute the zero word once from the same four retained original zero observations. -/
@[expose]
public def zeroOutput := Coherent.Additive.Sum.sumList ([0, 1, 2, 3].map (fun side : Fin 4 => zeroHeads.get side))

/-- Adopt the parent's exact angular whole output and the same repeated zero fold at both old chart occurrences. -/
@[expose] public def correctionSides : VectorData CoherentNamed 3 :=
  .cons zeroOutput (.cons zeroOutput (.cons angularOutput .nil))

/-- Retain the actual whole geometric fold once for each supplied program word. -/
@[expose] public def correctionSideGeometric := vectorOfFn fun index : Fin 3 =>
  RefinementProgram.geometricSum (Family.sidePrograms (sidePrograms.get index))

/-- The retained four-head fold is the original ordered program word, with its exact repeated occurrences. -/
public theorem correction_sides (index : Fin 3) : correctionSides.get index =
    RefinementProgram.outputSum (Family.sidePrograms (sidePrograms.get index)) := by
  rcases chart_cases index with rfl | rfl | rfl <;> rfl

/-- Actual independent full-box residuals and side admissions derive each original retained Stokes comparison. -/
@[expose] public def correctionLocals : Family.SourceComparison.Bank correctionPrograms sidePrograms :=
  .ofFn fun index => Family.reciprocal_source_comparison_ofObservations (correctionFamily index)
    (correction_bounds index) (correction_models index) (correction_integrates index) (sidePrograms.get index)
    (correction_bottom index) (correction_right index) (correction_top index) (correction_left index)
    (correctionHeads.get index) (correction_head index) (correctionAreas.get index) (correctionSides.get index)
    (vectorOfFn_apply _ index) (correction_sides index) (correctionAreaGeometric.get index)
    (correctionSideGeometric.get index) (vectorOfFn_apply _ index) (vectorOfFn_apply _ index)

/-- Retain the three original zero-area controllers before consuming any boundary comparison. -/
public def correctionAreaZeros : DependentVector fun index : Fin 3 =>
    Equivalence.NamedEquivalent (correctionAreas.get index).name (CoherentNamed.Coherence.exact 0).name :=
  .cons ((correction_integrates 0).zero_output_equivalent_ofObservations
    (correctionAreas.get 0) (correctionAreaGeometric.get 0) (vectorOfFn_apply _ 0) (vectorOfFn_apply _ 0))
    (.cons ((correction_integrates 1).zero_output_equivalent_ofObservations
      (correctionAreas.get 1) (correctionAreaGeometric.get 1) (vectorOfFn_apply _ 1) (vectorOfFn_apply _ 1))
      (.cons ((correction_integrates 2).zero_output_equivalent_ofObservations
        (correctionAreas.get 2) (correctionAreaGeometric.get 2) (vectorOfFn_apply _ 2) (vectorOfFn_apply _ 2)) .nil))

/-- Each saved area-zero controller is the complete original construction on its retained area and geometric caches. -/
public theorem correction_area_zero_original (index : Fin 3) : correctionAreaZeros.get index =
    (correction_integrates index).zero_output_equivalent_ofObservations
      (correctionAreas.get index) (correctionAreaGeometric.get index)
      (vectorOfFn_apply _ index) (vectorOfFn_apply _ index) := by
  rcases chart_cases index with rfl | rfl | rfl <;> rfl

/-- Every actual chart correction derives boundary-source zero from its genuine extension over the original box.

The original map/frame identities, reciprocal models and true physical side
admissions supply the proof. The comparison consumes only the actual retained
heads, whole folds, area view and original local controller. No angular
cancellation, desired Stokes relation or output equality is input.
-/
@[expose] public def correction_closed (index : Fin 3) : Equivalence.NamedEquivalent (correctionSides.get index).name
    (CoherentNamed.Coherence.exact 0).name :=
  (chartChanges.get index).source_zero (chart_identities index) (correction_partials index) (correctionCurls.get index)
    (vectorOfFn_apply _ index) (correctionFamily index) (correction_bounds index) (correction_models index)
    (correctionPrograms.get index) (vectorOfFn_apply _ index)
    (chart_coordinates_defined index) (chart_norm_nonzero index) (sidePrograms.get index)
    (correction_bottom index) (correction_right index) (correction_top index) (correction_left index)
    (correctionHeads.get index) (correction_head index) (correctionAreas.get index) (correctionSides.get index)
    (vectorOfFn_apply _ index) (correction_sides index) (correctionAreaGeometric.get index)
    (correctionSideGeometric.get index) (vectorOfFn_apply _ index) (vectorOfFn_apply _ index)
    (correctionAreaZeros.get index) (correction_area_zero_original index)
    (correctionLocals.get index) (DependentVector.ofFn_get _ index)

/-- The additional genuine correction form is nonzero at the retained original source corner. -/
public theorem slope_nonzero : (slopeForms.get 1).eval (Point.environment (⟨0, 0⟩ : Point Rational)) = 2 := by
  decide

/-- Interpret the existing moving addition using the independent nonzero chart-correction area program.

This separate analytic controller keeps the parent's actual addition,
angular heads and whole folds. Its closed correction follows from true
whole-box exterior residuals and the retained correction source comparison.
The parent's original four-head zero controller and all its callers remain
unchanged.
-/
private def integratedMovingLocal : Family.SourceComparison (areaPrograms.get 0) movingPrograms :=
  Family.SourceComparison.closedAdditionOfIntegrates (localComparisons.get 0)
    (fun side => RationalForm.coefficient movingForms ((curves.get 0).get side) ((differentials.get 0).get side))
    (fun side => RationalForm.coefficient scaled.forms ((curves.get 0).get side) ((differentials.get 0).get side))
    (fun side time => (angularExpressions.get side).eval ⟨time, 0⟩)
    moving_admitted (scaled_admitted 0) angular_admitted (moving_form_coefficient 0)
    movingObservations (sideObservations.get 0) angularObservations
    moving_observation_original (side_observation_original 0) angular_observation_original
    movingOutput (sideOutputs.get 0) angularOutput moving_output_original (side_output_original 0)
    angular_output_original movingLocalAddition.val (by rfl)
    (correctionFamily 2) (Family.reciprocalCurlScale correctionData) (correctionPrograms.get 2)
    (correction_integrates 2) (correctionAreas.get 2) (vectorOfFn_apply _ 2)
    (correctionAreaGeometric.get 2) (vectorOfFn_apply _ 2) (correctionLocals.get 2)

/-- Keep the same physical cell-one controller beside the independently interpreted moving cell-zero controller. -/
private def integratedMovingLocals : Family.SourceComparison.Bank areaPrograms movingAllPrograms :=
  .cons integratedMovingLocal (.cons (curvatureSources.bank.get 1) .nil)

/-- The same indexed curvature areas retain their genuine meanings through the independent whole-box correction.

The changed physical source is derived from the original moving-frame
coefficient identity and genuine admissions. The correction uses the actual
nonzero radial-circle form and its independent full-box program, rather
than an assigned angular balance. This does not identify that auxiliary
chart with the parent's moving gauge or assert inverse/image coverage.
-/
private def integratedMovingSources : Scaled.Sources (fun _ : Fin 2 => scaled)
    (fun _ => box) horizontal vertical maps.get expressions.get boundaries
    (fun _ => Family.reciprocalCurlScale data) areaPrograms movingAllPrograms :=
  Scaled.Sources.ofClosedIntegrates curvatureSources 0 integratedMovingLocals angularPrograms
    (fun side => RationalForm.coefficient movingForms ((curves.get 0).get side) ((differentials.get 0).get side))
    (fun side => RationalForm.coefficient scaled.forms ((curves.get 0).get side) ((differentials.get 0).get side))
    (fun side time => (angularExpressions.get side).eval ⟨time, 0⟩)
    moving_admitted (scaled_admitted 0) angular_admitted (moving_form_coefficient 0)
    movingObservations (sideObservations.get 0) angularObservations
    moving_observation_original (side_observation_original 0) angular_observation_original
    movingOutput (sideOutputs.get 0) angularOutput moving_output_original (side_output_original 0)
    angular_output_original movingLocalAddition.val (by rfl)
    (correctionFamily 2) (Family.reciprocalCurlScale correctionData) (correctionPrograms.get 2)
    (correction_integrates 2) (correctionAreas.get 2) (vectorOfFn_apply _ 2)
    (correctionAreaGeometric.get 2) (vectorOfFn_apply _ 2) (correctionLocals.get 2) (by
      rewrite [curvatureSources_bank]
      rfl) moving_unchanged_programs (by
      intro other different
      rcases cell_cases other with rfl | rfl
      · exact False.elim (different rfl)
      · exact unchanged_second_entry areaPrograms movingAllPrograms integratedMovingLocal
          (curvatureSources.bank.get 1) (moving_unchanged_programs 1 different))

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
