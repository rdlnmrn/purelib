module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.RationalFunctions.Curve.Differential

import Purelib.Geometry.Plane.Metric.Frame
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Pullback
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Source.Bank
import Purelib.Geometry.Plane.Metric.Connection.Scaled.Integral.Sewing
import Purelib.Geometry.Plane.Metric.Connection.Scaled.Pullback
import Purelib.Geometry.Plane.Point.RationalMap.ThirdDerivatives
import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.RationalFunctions.Multivariate.Identity
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Geometry.Plane.Metric.Connection.Differential
import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.Conformal
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Pullback
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Box.Polynomial.Integral
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
import Purelib.Integration.Program.Gaussian.Cached.Basic
import Purelib.Approximation.Gaussian.Equivalence

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor Differential)
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
namespace Area
/-- Adopt the two parent's exact original varying-metric pullbacks without running another chart constructor. -/
private def pullbacks : DependentVector (fun cell => Metric.Field.Pullback metric (expressions.get cell)) :=
  .cons (chartPullbacks.get 0) (.cons (chartPullbacks.get 1) .nil)
/-- Retain each original target-density composition once at its actual original chart. -/
private def imageDensities : VectorData (RationalFunction 2) 2 :=
  .cons (RationalFunction.compose metricDensity (Point.environment (maps.get 0)))
    (.cons (RationalFunction.compose metricDensity (Point.environment (maps.get 1))) .nil)
/-- The actual source area factor keeps its original signed Jacobian and same composed target density. -/
private def sourceDensities : VectorData (RationalFunction 2) 2 :=
  .cons (RationalFunction.mul (expressions.get 0).determinant (imageDensities.get 0))
    (.cons (RationalFunction.mul (expressions.get 1).determinant (imageDensities.get 1)) .nil)
/-- Each retained composition uses its same original target density and original coordinate bank. -/
private theorem image_density_original (cell : Fin 2) :
    imageDensities.get cell = RationalFunction.compose metricDensity (Point.environment (maps.get cell)) := by
  rcases cell_cases cell with rfl | rfl <;> rfl
/-- Each retained source density uses its same actual signed Jacobian and composed target reading. -/
private theorem source_density_original (cell : Fin 2) : sourceDensities.get cell =
    RationalFunction.mul (expressions.get cell).determinant (imageDensities.get cell) := by
  rcases cell_cases cell with rfl | rfl <;> rfl
/-- Genuine coefficient algebra certifies both original source metric determinant factorizations. -/
private theorem source_identity (cell : Fin 2) : (pullbacks.get cell).source.determinant.Identity
    (RationalFunction.mul (RationalFunction.mul (sourceDensities.get cell) (sourceDensities.get cell))
      (RationalFunction.constant 1)) := by
  have composed : (pullbacks.get cell).composed = Metric.Field.conformal (imageDensities.get cell) := by
    rewrite [(pullbacks.get cell).composed_eq, image_density_original]
    rfl
  exact (DeterminantFactor.Factorization.conformal_pullback (pullbacks.get cell)
    (imageDensities.get cell) (sourceDensities.get cell) composed (source_density_original cell)).identity
/-- Original target metric admission supplies the composed density's true denominator domain. -/
private theorem image_input_defined (cell : Fin 2) (point : Canonical) (inside : box.Contains point) :
    metricDensity.Defined (fun coordinate => (Point.environment (maps.get cell) coordinate).eval
      (Point.environment (⟨point.re, point.im⟩ : Point Rational))) :=
  RationalFunction.defined_congr metricDensity _ _
    (fun coordinate => (maps.get cell).coordinate_eval ⟨point.re, point.im⟩ coordinate)
    (metricFactor.density_defined _ (curvatureAdmitted cell point inside))
/-- Each original composed target density is defined throughout its original source box. -/
private theorem image_density_defined (cell : Fin 2) (point : Canonical) (inside : box.Contains point) :
    (imageDensities.get cell).Defined (Point.environment (⟨point.re, point.im⟩ : Point Rational)) := by
  rewrite [image_density_original]
  exact RationalFunction.defined_compose _ _ _
    ((maps.get cell).coordinate_defined _ (map_defined cell point inside)) (image_input_defined cell point inside)
/-- The retained composition reads the same density at its actual original map image. -/
private theorem image_density_eval (cell : Fin 2) (point : Canonical) (inside : box.Contains point) :
    (imageDensities.get cell).eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) =
      metricDensity.eval (Point.environment ((maps.get cell).eval ⟨point.re, point.im⟩)) := by
  rewrite [image_density_original,
    RationalFunction.eval_compose _ _ _ ((maps.get cell).coordinate_defined _ (map_defined cell point inside))
      (image_input_defined cell point inside)]
  exact RationalFunction.eval_congr _ _ _
    (fun coordinate => ((maps.get cell).coordinate_eval ⟨point.re, point.im⟩ coordinate).symm)
/-- The original signed source density preserves both actual denominator domains. -/
private theorem source_density_defined (cell : Fin 2) (point : Canonical) (inside : box.Contains point) :
    (sourceDensities.get cell).Defined (Point.environment (⟨point.re, point.im⟩ : Point Rational)) := by
  rewrite [source_density_original]
  exact RationalFunction.defined_mul _ _ _
    ((expressions.get cell).determinant_defined _ (map_defined cell point inside))
    (image_density_defined cell point inside)
/-- The same retained source factor reads its original signed Jacobian times the genuine image density. -/
private theorem source_density_eval (cell : Fin 2) (point : Canonical) (inside : box.Contains point) :
    (sourceDensities.get cell).eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) =
      (expressions.get cell).determinant.eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) *
        metricDensity.eval (Point.environment ((maps.get cell).eval ⟨point.re, point.im⟩)) := by
  rewrite [source_density_original, RationalFunction.eval_mul, image_density_eval cell point inside]
  rfl
/-- Genuine original chart orientation and target positivity give positive source density on the same box. -/
private theorem source_density_positive (cell : Fin 2) (point : Canonical) (inside : box.Contains point) :
    0 < (sourceDensities.get cell).eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) := by
  rewrite [source_density_eval cell point inside]
  exact Arithmetic.mul_pos_direct (determinant_positive cell point inside)
    (metricFactor.density_positive _ (curvatureAdmitted cell point inside))
/-- Each actual pulled metric has its genuine original coefficient factor and local positive domain. -/
private theorem sourceFactors (cell : Fin 2) :
    DeterminantFactor.On (pullbacks.get cell).source 1 (sourceDensities.get cell) domain :=
  DeterminantFactor.On.ofIdentity (by decide)
    (fun point inside _ => source_density_defined cell ⟨point.x, point.y⟩ inside)
    (fun point inside _ => source_density_positive cell ⟨point.x, point.y⟩ inside) (source_identity cell)
/-- Cache both original first/second source metric banks once over the retained pullbacks. -/
private def sourcePartials : DependentVector (fun cell => Metric.Field.Expressions (pullbacks.get cell).source) :=
  .ofFn fun cell => Metric.Field.Expressions.ofMetric (pullbacks.get cell).source
/-- Cache the actual original source connection banks once from their same partial owners. -/
private def sourceConnections : DependentVector (fun cell =>
    Metric.Connection.Expressions (pullbacks.get cell).source (sourcePartials.get cell)) :=
  .ofFn fun cell => Metric.Connection.Expressions.ofPartials (sourcePartials.get cell)
/-- Cache the genuine source curvature expressions once from those retained connection banks. -/
private def sourceCurvatures :
    DependentVector (fun cell => Metric.Curvature.Expressions (sourceConnections.get cell)) :=
  .ofFn fun cell => Metric.Curvature.Expressions.ofConnection (sourceConnections.get cell)
/-- The source scaled coefficients use those same original curvature and local finite factorization indices. -/
private def sourceScaleds : DependentVector (fun cell =>
    Scaled (sourceCurvatures.get cell) (sourceFactors cell).factorization) :=
  .ofFn fun cell => Scaled.ofCurvature (sourceCurvatures.get cell) (sourceFactors cell).factorization
/-- Retain the original ordered third map derivative bank once for each existing chart expression. -/
private def thirds : DependentVector (fun cell => RationalMap.ThirdDerivatives (expressions.get cell)) :=
  .ofFn fun cell => RationalMap.ThirdDerivatives.ofExpressions (expressions.get cell)
/-- Each same original chart is admitted on the original closed source box. -/
private theorem mapAdmission (cell : Fin 2) (point : Canonical) (inside : box.Contains point) :
    (expressions.get cell).Admitted (⟨point.re, point.im⟩ : Point Rational) :=
  ⟨map_defined cell point inside, (determinant_positive cell point inside).ne'⟩
/-- The supplied actual map cache carries the original varying target metric admission at its same image. -/
private theorem targetAdmission (cell : Fin 2) (point : Canonical) (inside : box.Contains point)
    (actual : RationalMap.Differential (expressions.get cell) ⟨point.re, point.im⟩
      (mapAdmission cell point inside)) : metric.Admitted actual.image := by
  rewrite [actual.image_eq]
  exact curvatureAdmitted cell point inside
/-- Genuine target positivity and the same actual invertible map admit the original nominal source metric. -/
private theorem sourceAdmission (cell : Fin 2) (point : Canonical) (inside : box.Contains point)
    (actual : RationalMap.Differential (expressions.get cell) ⟨point.re, point.im⟩
      (mapAdmission cell point inside)) : (pullbacks.get cell).source.Admitted ⟨point.re, point.im⟩ :=
  (pullbacks.get cell).source_admitted actual (targetAdmission cell point inside actual)
set_option genInjectivity false in
/-- Exact numeric cache structures retain the original map and both genuine metric/connection/curvature chains.

The supplied original box membership and map admission fix the actual
source point. Both complete curvature chains and the original third
readings keep that same map cache and genuine metric admissions as indices.
-/
private structure Values (cell : Fin 2) (point : Canonical) (inside : box.Contains point) where
  /-- The retained numeric chart differential at the source point. -/
  actual : RationalMap.Differential (expressions.get cell) ⟨point.re, point.im⟩ (mapAdmission cell point inside)
  /-- The retained target curvature chain at the mapped image point. -/
  target : Metric.Curvature.Values connectionExpressions actual.image (targetAdmission cell point inside actual)
  /-- The retained source curvature chain at the source point. -/
  source : Metric.Curvature.Values (sourceConnections.get cell) ⟨point.re, point.im⟩
    (sourceAdmission cell point inside actual)
  /-- The retained ordered third-derivative values of the chart at the source point. -/
  third : (thirds.get cell).Values actual
/-- Construct each actual numeric stage once from its retained original symbolic bank and same map cache.
The source/image point readings share the original numeric map object.
Target/source curvature values and ordered third readings are constructed
once and retained as their original objects in the exact dependent tuple.
-/
private def values (cell : Fin 2) (point : Canonical) (inside : box.Contains point) : Values cell point inside :=
  let actual := RationalMap.Differential.ofPoint (expressions.get cell) ⟨point.re, point.im⟩
    (mapAdmission cell point inside)
  let target := Metric.Curvature.Values.ofExpressions connectionExpressions actual.image
    (targetAdmission cell point inside actual)
  let source := Metric.Curvature.Values.ofExpressions (sourceConnections.get cell) ⟨point.re, point.im⟩
    (sourceAdmission cell point inside actual)
  let third := RationalMap.ThirdDerivatives.Values.ofPoint (thirds.get cell) actual
  ⟨actual, target, source, third⟩
/-- The same original area programs now integrate actual source-metric curvature in their retained local density units.
The independent target-form primitive construction already supplies the
area meaning. The original map, third derivative and two metric chains
then identify the source curvature coefficient. All programs, samples,
reciprocal models, scales, payments and boundary controllers are unchanged.
-/
private theorem sourceMeaning (cell : Fin 2) : Family.Integrates (boundaries cell)
    (fun point => -(1 : Rational) * (sourceScaleds.get cell).curvatureCoefficient.eval
      (Point.environment (⟨point.re, point.im⟩ : Point Rational)))
    (Family.reciprocalCurlScale MappedBoxSewing.data) (areaPrograms.get cell) :=
  Scaled.Sources.integrates_source curvatureSources (fun index => pullbacks.get index)
    (fun index => thirds.get index) mapAdmission
    (fun index point inside => (values index point inside).actual)
    (fun index point inside => (values index point inside).third)
    (fun index point inside => targetAdmission index point inside (values index point inside).actual)
    (fun index point inside => (values index point inside).target)
    (sourcePartials := fun index => sourcePartials.get index)
    (sourceConnections := fun index => sourceConnections.get index)
    (sourceCurvatures := fun index => sourceCurvatures.get index)
    (sourceFactors := fun index => (sourceFactors index).factorization)
    (fun index => sourceScaleds.get index)
    (fun index point inside => sourceAdmission index point inside (values index point inside).actual)
    (fun index point inside => (values index point inside).source)
    (fun index point inside => metricFactor.density_defined _
      (targetAdmission index point inside (values index point inside).actual))
    source_density_defined
    (fun index point inside => metricFactor.density_positive _
      (targetAdmission index point inside (values index point inside).actual))
    source_density_positive (fun _ => 1) (fun _ => by decide)
    (fun index point inside => by
      rewrite [Purelib.Data.Rat.Fraction.Field.one_mul, (values index point inside).actual.factor_original]
      exact determinant_positive index point inside) cell
/-- The same original closed box admits its actual common source origin. -/
private theorem origin_inside : box.Contains (0 : Canonical) := by decide
/-- Cache both complete numeric source/image chains once at their same original source origin. -/
private def originValues : DependentVector (fun cell => Values cell 0 origin_inside) :=
  .ofFn fun cell => values cell 0 origin_inside
/-- Cache the two genuine source area-density readings once outside downstream curvature readers. -/
private def originDensities : VectorData Rational 2 := vectorOfFn fun cell =>
  (sourceDensities.get cell).eval (Point.environment (⟨0, 0⟩ : Point Rational))
/-- Read actual Gaussian curvature and its supplied retained area-density reading without constructing either cache. -/
private def reading (cell : Fin 2) (actual : Values cell 0 origin_inside) (density : Rational) : Rational :=
  actual.source.curvature.gaussian * density
/-- Read each source curvature-area coefficient from those same original numeric and scalar caches. -/
private def sourceReading (cell : Fin 2) : Rational :=
  reading cell (originValues.get cell) (originDensities.get cell)
/-- Each cached reading belongs to the same original source scaled coefficient, rather than an assigned scalar. -/
private theorem source_reading_original (cell : Fin 2) : sourceReading cell =
    (sourceScaleds.get cell).curvatureCoefficient.eval (Point.environment (⟨0, 0⟩ : Point Rational)) := by
  have densityOriginal : originDensities.get cell = (sourceDensities.get cell).eval
      (Point.environment (⟨0, 0⟩ : Point Rational)) := vectorOfFn_apply _ cell
  calc
    _ = (originValues.get cell).source.curvature.gaussian * (sourceDensities.get cell).eval
        (Point.environment (⟨0, 0⟩ : Point Rational)) :=
      congrArg (fun density => (originValues.get cell).source.curvature.gaussian * density) densityOriginal
    _ = _ := ((sourceScaleds.get cell).curvature_eval (originValues.get cell).source.curvature).symm
/-- The genuine source reading is the target curvature-area reading times the same original chart Jacobian. -/
private theorem source_reading_pulled (cell : Fin 2) : sourceReading cell =
    (expressions.get cell).determinant.eval (Point.environment (⟨0, 0⟩ : Point Rational)) *
      scaled.curvatureCoefficient.eval (Point.environment ((maps.get cell).eval ⟨0, 0⟩)) := by
  rewrite [source_reading_original]
  have orientation : 0 < (1 : Rational) * (originValues.get cell).actual.factor := by
    rewrite [Purelib.Data.Rat.Fraction.Field.one_mul, (originValues.get cell).actual.factor_original]
    exact determinant_positive cell 0 origin_inside
  have actual := Scaled.curvature_pullback_of_positive (originValues.get cell).actual (pullbacks.get cell)
    (thirds.get cell) (originValues.get cell).third
    (originValues.get cell).target.differential (originValues.get cell).source.differential
    scaled (sourceScaleds.get cell)
    (metricFactor.density_defined _ (targetAdmission cell 0 origin_inside (originValues.get cell).actual))
    (source_density_defined cell 0 origin_inside)
    (metricFactor.density_positive _ (targetAdmission cell 0 origin_inside (originValues.get cell).actual))
    (source_density_positive cell 0 origin_inside)
    (originValues.get cell).target.curvature (originValues.get cell).source.curvature 1 (by decide) orientation
  rewrite [Purelib.Data.Rat.Fraction.Field.one_mul, (originValues.get cell).actual.factor_original,
    (originValues.get cell).actual.image_eq] at actual
  exact actual
/-- The original source origin has each actual chart's independently retained horizontal shift as its image. -/
private theorem origin_image (cell : Fin 2) : ((maps.get cell).eval ⟨0, 0⟩).x = shift cell := by
  rcases cell_cases cell with rfl | rfl <;> decide
/-- Actual source density units give the two genuine nonzero curvature-area readings. -/
private theorem source_reading_value (cell : Fin 2) : sourceReading cell = 1 / (1 + shift cell) ^ 2 := by
  have positive : 0 < 1 + ((maps.get cell).eval ⟨0, 0⟩).x :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1)
      ((shift_bounds cell).1.trans (image_contains cell 0 origin_inside).1)
  have target : scaled.curvatureCoefficient.eval (Point.environment ((maps.get cell).eval ⟨0, 0⟩)) =
      -targetCurl.eval (Point.environment ((maps.get cell).eval ⟨0, 0⟩)) := by
    rewrite [original_curvature_density _ positive]
    ring1
  have factor := determinant_value cell (⟨0, 0⟩ : Canonical) origin_inside
  change (expressions.get cell).determinant.eval (Point.environment (⟨0, 0⟩ : Point Rational)) = 1 at factor
  rewrite [source_reading_pulled, factor, target, target_curl_value, origin_image]
  change (1 : Rational) * - -(1 / (1 + shift cell) ^ 2) = 1 / (1 + shift cell) ^ 2
  have cancel (value : Rational) : (1 : Rational) * - -value = value := by ring1
  exact cancel _
/-- The first original non-affine source chart has genuine curvature-area reading one at the source origin. -/
private theorem source_reading_first : sourceReading 0 = 1 :=
  (source_reading_value 0).trans (by decide)
/-- The second original shifted chart has its distinct genuine curvature-area reading at that same source point. -/
private theorem source_reading_last : sourceReading 1 = 4 / 9 :=
  (source_reading_value 1).trans (by decide)
/-- The same retained source-side point lies in the original closed source box. -/
private theorem boundaryInside (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    box.Contains ((sourceSides.get side).curve.point time) :=
  source_domain side time lower upper
/-- The original chart is admitted at that same actual source preparation point. -/
private theorem boundaryMapAdmission (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (expressions.get cell).Admitted ((sourcePreparations.get side).chartPoint time) :=
  mapAdmission cell _ (boundaryInside side time lower upper)
set_option genInjectivity false in
/-- Exact light boundary caches retain the original map and both actual connection chains.

The source and target metric points, connections and differentiated
connections keep their original owners. The same target parameter map and
frame are retained once; curvature and third derivatives are not computed
for this boundary operation.
-/
private structure BoundaryValues (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) where
  /-- The retained numeric chart differential at the boundary preparation point. -/
  actual : RationalMap.Differential (expressions.get cell) ((sourcePreparations.get side).chartPoint time)
    (boundaryMapAdmission cell side time lower upper)
  /-- The retained target connection chain at the mapped image point. -/
  target : Metric.Connection.Values connectionExpressions actual.image
    (targetAdmission cell _ (boundaryInside side time lower upper) actual)
  /-- The retained source connection chain at the boundary preparation point. -/
  source : Metric.Connection.Values (sourceConnections.get cell) ((sourcePreparations.get side).chartPoint time)
    (sourceAdmission cell _ (boundaryInside side time lower upper) actual)
  /-- The retained target parameter map certified against the metric density. -/
  parameterMap : { parameterMap : Pair.ParameterMap Rational target.data.form.determinant 1 //
    parameterMap.factor = metricDensity.eval (Point.environment actual.image) }
  /-- The retained Gram frame built from that target form and parameter map. -/
  frame : Metric.Gram.Frame target.data.form parameterMap.val (⟨1, 0⟩ : Point Rational)
/-- Construct each light boundary stage once while preserving the same nominal source and image owners. -/
private def boundaryValues (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) : BoundaryValues cell side time lower upper :=
  let actual := RationalMap.Differential.ofPoint (expressions.get cell)
    ((sourcePreparations.get side).chartPoint time) (boundaryMapAdmission cell side time lower upper)
  let target := Metric.Connection.Values.ofExpressions connectionExpressions actual.image
    (targetAdmission cell _ (boundaryInside side time lower upper) actual)
  let source := Metric.Connection.Values.ofExpressions (sourceConnections.get cell)
    ((sourcePreparations.get side).chartPoint time)
    (sourceAdmission cell _ (boundaryInside side time lower upper) actual)
  let parameterMap := metricFactor.parameterMap target.data
  let frame := (DeterminantFactor.On.ofFactor metricFactor (fun _ => True)).frameOfMap
    target.data True.intro parameterMap rfl
  ⟨actual, target, source, ⟨parameterMap, rfl⟩, frame⟩
/-- Adopt each exact original chart correction without constructing another frame-change bank. -/
private def boundaryChanges : DependentVector (fun cell => Scaled.FrameChange scaled (pullbacks.get cell)) :=
  .cons (chartChanges.get 0) (.cons (chartChanges.get 1) .nil)
/-- Genuine finite coefficient identities identify both original diagonal chart corrections. -/
private theorem boundary_correction_identity (cell : Fin 2) (direction : Fin 2) :
    (RationalFunction.constant 0).Identity ((boundaryChanges.get cell).forms.get direction) := by
  rcases cell_cases cell with rfl | rfl <;> rcases cell_cases direction with rfl | rfl
  · exact chart_identities 0 0
  · exact chart_identities 0 1
  · exact chart_identities 1 0
  · exact chart_identities 1 1
/-- The actual original physical side point is the image of its same retained source-side map cache. -/
private theorem boundary_point (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (⟨(((curves.get cell).get side).point time).re,
      (((curves.get cell).get side).point time).im⟩ : Point Rational) =
        (boundaryValues cell side time lower upper).actual.image := by
  rewrite [side_point cell side time lower upper,
    (boundaryValues cell side time lower upper).actual.image_eq, source_point]
  rfl
/-- The genuine quotient composition rule identifies the physical tangent through the same retained Jacobian. -/
private theorem boundary_tangent (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (⟨(((differentials.get cell).get side).tangent time).re,
      (((differentials.get cell).get side).tangent time).im⟩ : Point Rational) =
      Point.Vector.transform (boundaryValues cell side time lower upper).actual.jacobian
        ((sourcePreparations.get side).chartTangent time) := by
  have outerDomain : (maps.get cell).Defined ((parameterMaps.get side).eval ⟨time, 0⟩) := by
    rewrite [parameter_value]
    exact map_defined cell _ (source_inside side time lower upper)
  have actual := (sourceSides.get side).tangent_compose (sideMaps_original cell side)
    ((sideCurves.get cell).get side) (sourcePreparations.get side).differential
    (((differentials.get cell).get side).cast (curves_original cell side))
    (expressions.get cell) (sourceExpressions.get side) ((sideExpressions.get cell).get side)
    time (parameter_defined side time) outerDomain
  rewrite [RationalCurve.Differential.cast_tangent, parameter_value] at actual
  rewrite [(boundaryValues cell side time lower upper).actual.jacobian_eq, source_point]
  exact actual
/-- The genuine chart-coordinate identities make the same original correction contraction zero. -/
private theorem boundary_correction (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    RationalForm.value (boundaryChanges.get cell).forms ((sourcePreparations.get side).chartPoint time)
      ((sourcePreparations.get side).chartTangent time) = 0 := by
  let actual := boundaryValues cell side time lower upper
  have forms (direction : Fin 2) : ((boundaryChanges.get cell).forms.get direction).eval
      (Point.environment ((sourcePreparations.get side).chartPoint time)) = 0 :=
    ((boundary_correction_identity cell direction).eval _ (RationalFunction.defined_constant _ _)
      ((boundaryChanges.get cell).forms_defined_of_map actual.actual
        (metricFactor.density_defined _ (targetAdmission cell _ (boundaryInside side time lower upper) actual.actual))
        actual.parameterMap.val actual.parameterMap.property actual.frame direction)).symm.trans
      (RationalFunction.eval_constant _ _)
  dsimp only [RationalForm.value]
  rewrite [forms 0, forms 1]
  ring1
/-- The original physical side coefficient contracts the same target form and actual image velocity. -/
private theorem boundary_target_coefficient (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    RationalForm.coefficient scaled.forms ((curves.get cell).get side) ((differentials.get cell).get side) time =
      ⟨1 * RationalForm.value scaled.forms (boundaryValues cell side time lower upper).actual.image
        (Point.Vector.transform (boundaryValues cell side time lower upper).actual.jacobian
          ((sourcePreparations.get side).chartTangent time)), 0⟩ := by
  dsimp only [RationalForm.coefficient]
  rewrite [boundary_point cell side time lower upper, boundary_tangent cell side time lower upper,
    Fraction.Field.one_mul]
  rfl
/-- The original positive chart and local density derive the own-source contraction on the same whole side. -/
private theorem boundary_source_coefficient (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    RationalForm.coefficient scaled.forms ((curves.get cell).get side) ((differentials.get cell).get side) time =
      ⟨RationalForm.value (sourceScaleds.get cell).forms ((sourcePreparations.get side).chartPoint time)
        ((sourcePreparations.get side).chartTangent time), 0⟩ := by
  let actual := boundaryValues cell side time lower upper
  have orientation : 0 < (1 : Rational) * actual.actual.factor := by
    rewrite [Fraction.Field.one_mul, actual.actual.factor_original]
    exact determinant_positive cell _ (boundaryInside side time lower upper)
  have law := Scaled.FrameChange.forms_pullback_value_of_maps
    (mapData := actual.actual) (pullback := pullbacks.get cell)
    (targetDifferential := actual.target.differential) (sourceDifferential := actual.source.differential)
    (parameterMap := actual.parameterMap.val) (mapFactor := actual.parameterMap.property) (frame := actual.frame)
    (targetScaled := scaled) (sourceScaled := sourceScaleds.get cell) (change := boundaryChanges.get cell)
    (targetDefined := metricFactor.density_defined _
      (targetAdmission cell _ (boundaryInside side time lower upper) actual.actual))
    (sourceDefined := source_density_defined cell _ (boundaryInside side time lower upper))
    (targetPositive := metricFactor.density_positive _
      (targetAdmission cell _ (boundaryInside side time lower upper) actual.actual))
    (sourcePositive := source_density_positive cell _ (boundaryInside side time lower upper))
    1 (by decide) orientation ((sourcePreparations.get side).chartTangent time)
  rewrite [boundary_target_coefficient cell side time lower upper, law,
    boundary_correction cell side time lower upper]
  apply Canonical.ext
  · change 1 * _ = 1 * (_ + 0)
    ring1
  · rfl
/-- The same original physical programs admit the actual nominal-source connection on every retained unit side. -/
private theorem boundary_source_admitted (cell : Fin 2) (side : Fin 4) :
    ((programs.get cell).get side).Admits (fun time =>
      ⟨RationalForm.value (sourceScaleds.get cell).forms ((sourcePreparations.get side).chartPoint time)
        ((sourcePreparations.get side).chartTangent time), 0⟩) :=
  (scaled_admitted cell side).congr (boundary_source_coefficient cell side)
/-- The unchanged zero programs admit the genuine chart correction on those same ordered physical occurrences. -/
private theorem boundary_correction_admitted (cell : Fin 2) (side : Fin 4) :
    (zeroPrograms.get side).Admits (fun time =>
      ⟨1 * RationalForm.value (boundaryChanges.get cell).forms ((sourcePreparations.get side).chartPoint time)
        ((sourcePreparations.get side).chartTangent time), 0⟩) := by
  have zero : (zeroPrograms.get side).Admits (fun _ => (0 : Canonical)) := by
    rcases side_cases side with rfl | rfl | rfl | rfl <;> exact constant_admitted 0
  apply zero.congr
  intro time lower upper
  rewrite [boundary_correction cell side time lower upper]
  apply Canonical.ext
  · change (0 : Rational) = 1 * 0
    decide
  · rfl
/-- The retained boundary addition type fixes the same original source, physical and correction program words. -/
private abbrev BoundaryAddition (cell : Fin 2) :=
  { retained : RefinementProgram.OutputSumAddition
      (fun side => (programs.get cell).get side) (fun side => (programs.get cell).get side)
      (fun side => zeroPrograms.get side) [0, 1, 2, 3] //
    retained.first = sideOutputs.get cell ∧ retained.second = sideOutputs.get cell ∧ retained.third = zeroOutput }
/-- Genuine local density and frame laws adopt all original boundary heads and whole output caches.
The same independently admitted physical program now has its derived
own-source coefficient meaning. The original zero correction programs and
controller remain unchanged, and both actual source and target folds are
the parent's same retained physical boundary observation.
-/
private def boundaryBanks : DependentVector BoundaryAddition := .ofFn fun cell =>
  Scaled.FrameChange.Source.Bank.addition_of_maps
    (prepared := fun side => sourcePreparations.get side) (pullbacks := fun _ => pullbacks.get cell)
    (localTargetScaled := fun _ => scaled) (localSourceScaled := fun _ => sourceScaleds.get cell)
    (localChanges := fun _ => boundaryChanges.get cell) (orientation := fun _ => 1)
    (orientationSquare := fun _ => by decide)
    source_defined (boundaryMapAdmission cell)
    (fun side time lower upper => (boundaryValues cell side time lower upper).actual)
    (fun side time lower upper => targetAdmission cell _ (boundaryInside side time lower upper)
      (boundaryValues cell side time lower upper).actual)
    (fun side time lower upper => (boundaryValues cell side time lower upper).target.data)
    (fun side time lower upper => (boundaryValues cell side time lower upper).target.retained)
    (fun side time lower upper => (boundaryValues cell side time lower upper).target.connection)
    (fun side time lower upper => (boundaryValues cell side time lower upper).target.differential)
    (fun side time lower upper => sourceAdmission cell _ (boundaryInside side time lower upper)
      (boundaryValues cell side time lower upper).actual)
    (fun side time lower upper => (boundaryValues cell side time lower upper).source.data)
    (fun side time lower upper => (boundaryValues cell side time lower upper).source.retained)
    (fun side time lower upper => (boundaryValues cell side time lower upper).source.connection)
    (fun side time lower upper => (boundaryValues cell side time lower upper).source.differential)
    (fun side time lower upper => (boundaryValues cell side time lower upper).parameterMap.val)
    (fun side time lower upper => (boundaryValues cell side time lower upper).parameterMap.property)
    (fun side time lower upper => (boundaryValues cell side time lower upper).frame)
    (fun side time lower upper => metricFactor.density_defined _ (targetAdmission cell _
      (boundaryInside side time lower upper) (boundaryValues cell side time lower upper).actual))
    (fun side time lower upper => source_density_defined cell _ (boundaryInside side time lower upper))
    (fun side time lower upper => metricFactor.density_positive _ (targetAdmission cell _
      (boundaryInside side time lower upper) (boundaryValues cell side time lower upper).actual))
    (fun side time lower upper => source_density_positive cell _ (boundaryInside side time lower upper))
    (fun side time lower upper => by
      rewrite [Fraction.Field.one_mul,
        (boundaryValues cell side time lower upper).actual.factor_original]
      exact determinant_positive cell _ (boundaryInside side time lower upper))
    (fun side => RationalForm.coefficient scaled.forms ((curves.get cell).get side)
      ((differentials.get cell).get side)) (boundary_target_coefficient cell) [0, 1, 2, 3]
    (fun side => (programs.get cell).get side) (fun side => (programs.get cell).get side)
    (fun side => zeroPrograms.get side) (boundary_source_admitted cell) (scaled_admitted cell)
    (boundary_correction_admitted cell)
    (fun side => (sideObservations.get cell).get side) (fun side => (sideObservations.get cell).get side)
    (fun side => zeroHeads.get side) (side_observation_original cell) (side_observation_original cell)
    (fun side => correction_head 0 side)
    (sideOutputs.get cell) (sideOutputs.get cell) zeroOutput
    (side_output_original cell) (side_output_original cell) (by rfl)
/-- Both source and target boundary observations keep the exact original physical fold. -/
private theorem boundary_outputs (cell : Fin 2) :
    (boundaryBanks.get cell).val.first = sideOutputs.get cell ∧
      (boundaryBanks.get cell).val.second = sideOutputs.get cell ∧
        (boundaryBanks.get cell).val.third = zeroOutput := (boundaryBanks.get cell).property
/-- Retain the original independently proved zero-correction controller once for both original charts. -/
private def boundaryClosed := correction_closed 0
/-- The actual chart-source addition closes through the same retained zero-correction controller. -/
private def boundaryReadings : DependentVector (fun cell => Equivalence.NamedEquivalent
    (sideOutputs.get cell).name (sideOutputs.get cell).name) := .ofFn fun cell => by
  let actual := (boundaryBanks.get cell).val
  have first := congrArg CoherentNamed.name (boundary_outputs cell).1
  have last := congrArg (fun pair : CoherentNamed × CoherentNamed =>
    (CoherentNamed.add pair.1 pair.2).name)
    (congrArg₂ Prod.mk (boundary_outputs cell).2.1 (boundary_outputs cell).2.2)
  have observed : Equivalence.NamedEquivalent (sideOutputs.get cell).name
      (CoherentNamed.add (sideOutputs.get cell) zeroOutput).name :=
    Eq.ndrec (motive := fun target => Equivalence.NamedEquivalent (sideOutputs.get cell).name target)
      (Eq.ndrec (motive := fun source => Equivalence.NamedEquivalent source
        (CoherentNamed.add actual.second actual.third).name) actual.equivalent first) last
  exact observed.trans ((Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects
    (sideOutputs.get cell) (sideOutputs.get cell) zeroOutput (CoherentNamed.Coherence.exact 0)
    (Equivalence.NamedEquivalent.refl _) boundaryClosed).trans
      (Arithmetic.Add.coherentAdd_zero_right (sideOutputs.get cell)))
/-- The same original area and source observations retain their derived own-chart connection comparison.
Each area controller is the independently proved original rational-box
Stokes controller. The chart-source addition and genuine whole-box zero
correction identify its boundary reading with the admitted nominal-source
connection. Both actual output objects and all original programs remain
unchanged; no integral or output correspondence is supplied.
-/
private def sourceComparisons : Family.SourceComparison.Bank areaPrograms programs := .ofFn fun cell => by
  let original := localComparisons.get cell
  have first : Equivalence.NamedEquivalent (areaOutputs.get cell).name original.area.name :=
    Eq.ndrec (motive := fun output : CoherentNamed =>
      Equivalence.NamedEquivalent (areaOutputs.get cell).name output.name)
      (Equivalence.NamedEquivalent.refl _)
      ((vectorOfFn_apply _ cell).trans original.area_eq.symm)
  have last : Equivalence.NamedEquivalent original.sides.name (sideOutputs.get cell).name :=
    Eq.ndrec (motive := fun output : CoherentNamed => Equivalence.NamedEquivalent original.sides.name output.name)
      (Equivalence.NamedEquivalent.refl _) (original.sides_eq.trans (side_output_original cell).symm)
  exact Family.SourceComparison.ofOutputs (areaOutputs.get cell) (sideOutputs.get cell)
    (vectorOfFn_apply _ cell) (side_output_original cell)
    (first.trans (original.comparison.trans (last.trans (boundaryReadings.get cell).symm)))
/-- The own-source comparison preserves both original area and boundary whole-fold pointers. -/
private theorem source_comparison_outputs (cell : Fin 2) :
    (sourceComparisons.get cell).area = areaOutputs.get cell ∧
      (sourceComparisons.get cell).sides = sideOutputs.get cell := by
  dsimp only [sourceComparisons]
  rewrite [DependentVector.ofFn_get]
  exact ⟨rfl, rfl⟩
/-- Adopt both original global observations and their original controller for the derived own-source local bank.
The actual area-word equations identify the two local banks through their
same original area programs. The global comparison and both whole folds
remain the original retained objects; no sum or head is rebuilt.
-/
private def sourceSum : Family.SourceComparison.SumComparison sourceComparisons [0, 1] :=
  Family.SourceComparison.SumComparison.ofOutputs summed.area summed.sides
    ((Family.SourceComparison.SumComparison.area_eq summed).trans
      ((localComparisons.area_word_eq [0, 1]).trans (sourceComparisons.area_word_eq [0, 1]).symm))
    summed.sides_eq summed.comparison
/-- The own-source sum adopts both original whole observations unchanged. -/
private theorem source_sum_outputs : sourceSum.area = summed.area ∧ sourceSum.sides = summed.sides := by
  dsimp only [sourceSum]
  exact Family.SourceComparison.SumComparison.ofOutputs_outputs _ _ _ _ _
/-- The same original physical seam controller interprets the derived own-chart curvature and connection banks.
Each original area program has its own-source curvature meaning above,
and every original boundary program admits that same source metric's
connection contraction through the genuine map/frame identity. The actual
physical reverse seams retain their independent target-chart proof and
original controller. This adoption constructs neither coverage nor an
inverse and claims no tangent/reference, Euler or transport result.
-/
private def source_stokes : Equivalence.NamedEquivalent sourceSum.area.name outerOutput.name :=
  Eq.ndrec (motive := fun source => Equivalence.NamedEquivalent source outerOutput.name)
    scaled_stokes (congrArg CoherentNamed.name source_sum_outputs.1).symm
end Area

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
