module
import Purelib.RationalFunctions.Curve.Differential

public import Purelib.Geometry.Plane.Metric.Frame
public import Purelib.RationalFunctions.Curve.Turning
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
public import Purelib.Geometry.Plane.Metric.Connection.Scaled
public import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange
public import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Pullback
public import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Source.Bank
import Purelib.RationalFunctions.Multivariate.Identity
public import Purelib.Geometry.Plane.Point.RationalMap.Curve
public import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
public import Purelib.Geometry.Plane.Metric.Connection.Differential
import Purelib.Geometry.Plane.Metric.Field.Constant
import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
public import Purelib.Geometry.Plane.Metric.Connection.Expressions
public import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Pullback
import Purelib.Geometry.Plane.Metric.Euclidean
import Purelib.Geometry.Plane.Metric.Field.Pullback
public import Purelib.Geometry.Plane.Metric.Field
public import Purelib.Geometry.Plane.Metric.Gram
public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Geometry.Plane.Point.Vector.Matrix
public import Purelib.Geometry.Plane.Point.RationalMap
public import Purelib.Polynomial.Multivariate.Sparse
public import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
public import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Gaussian.Basic
public import Purelib.Approximation.Gaussian.Equivalence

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
/-- The source metric is the same original pullback cache of the radial chart. -/
public abbrev sourceMetric := (chartPullbacks.get 2).source
/-- The actual source density is the retained signed Jacobian expression of that same chart. -/
@[expose] public def sourceDensity := slopeExpressions.determinant
/-- The local predicate retains the original closed unit box without replacing metric admission. -/
public abbrev domain (point : Point Rational) : Prop := box.Contains (⟨point.x, point.y⟩ : Canonical)
/-- The original first source coefficient retains the actual squared circle denominator table. -/
public theorem source_first : sourceMetric.xx =
    RationalFunction.ofPolynomial (Sparse.pow slopeDenominator 2) := by rfl
/-- The original mixed source coefficient reads its actual radial-circle table. -/
public theorem source_mixed : sourceMetric.xy = RationalFunction.ofPolynomial
    (Sparse.mul (Sparse.mul (Sparse.constant 2) sourceRadius) (Sparse.mul (Sparse.atom 1) slopeDenominator)) := by rfl
/-- The original last source coefficient reads the actual radial square and circle denominator. -/
public theorem source_last : sourceMetric.yy = RationalFunction.ofPolynomial
    (Sparse.mul (Sparse.mul (Sparse.constant 4) (Sparse.pow sourceRadius 2)) slopeDenominator) := by rfl
/-- The retained signed Jacobian reads its same original canonical polynomial table. -/
public theorem source_density : sourceDensity = RationalFunction.ofPolynomial
    (Sparse.mul (Sparse.mul (Sparse.constant 2) sourceRadius) slopeDenominator) := by rfl
/-- The original finite coefficient tables identify the source determinant with the signed density square. -/
private theorem determinant_identity : sourceMetric.determinant.Identity
    (RationalFunction.mul (RationalFunction.mul sourceDensity sourceDensity) (RationalFunction.constant 1)) := by
  dsimp only [Metric.Field.determinant]
  rewrite [source_first, source_mixed, source_last, source_density]
  decide
/-- The same signed Jacobian has a genuine positive reading throughout the original box. -/
private theorem density_positive (point : Point Rational) (inside : domain point) :
    0 < sourceDensity.eval (Point.environment point) := by
  have actual := slope_determinant_identity.eval (Point.environment point)
    (slopeExpressions.determinant_defined _ (slope_defined ⟨point.x, point.y⟩)) (by
      change (Sparse.constant (1 : Rational)).eval _ ≠ 0
      rewrite [Sparse.eval_constant]
      decide)
  change 0 < slopeExpressions.determinant.eval (Point.environment point)
  rewrite [actual]
  change 0 < (Sparse.mul (Sparse.mul (Sparse.constant 2) sourceRadius) slopeDenominator).eval
    (Point.environment point) /
    (Sparse.constant (1 : Rational)).eval (Point.environment point)
  rewrite [Sparse.eval_constant]
  change 0 < (Sparse.mul (Sparse.mul (Sparse.constant 2) sourceRadius) slopeDenominator).eval
    (Point.environment point) *
    (1 : Rational)⁻¹
  rewrite [show (1 : Rational)⁻¹ = 1 from rfl, mul_one, Sparse.eval_mul, Sparse.eval_mul,
    sourceRadius, slopeDenominator, Sparse.eval_add, Sparse.eval_add, Sparse.eval_constant, Sparse.eval_constant,
    Sparse.eval_atom, Sparse.eval_pow, Sparse.eval_atom]
  exact Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct (by decide)
      (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) inside.1))
    (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct point.y))
/-- A genuine local factor retains the same metric, density, box and finite determinant identity. -/
public theorem localFactor : DeterminantFactor.On sourceMetric 1 sourceDensity domain :=
  DeterminantFactor.On.ofIdentity (by decide)
    (fun point _ _ => slopeExpressions.determinant_defined point (slope_defined ⟨point.x, point.y⟩))
    (fun point inside _ => density_positive point inside) determinant_identity
/-- This second point lies in another admitted component of the same original pullback metric. -/
private def oppositePoint : Point Rational := ⟨-2, 0⟩
/-- The original coefficient domains and principal minors genuinely admit that opposite-component point. -/
private theorem opposite_admitted : sourceMetric.Admitted oppositePoint := by decide
/-- The same signed Jacobian density is negative on that admitted component. -/
private theorem opposite_density : sourceDensity.eval (Point.environment oppositePoint) = -2 := by decide
/-- This locally positive signed factor cannot satisfy the original global positivity contract. -/
private theorem no_global_factor : ¬ DeterminantFactor sourceMetric 1 sourceDensity := by
  intro factor
  have positive := factor.density_positive oppositePoint opposite_admitted
  rewrite [opposite_density] at positive
  exact (show ¬ 0 < (-2 : Rational) by decide) positive
/-- The actual original chart origin belongs to the retained box. -/
@[expose] public def point : Point Rational := ⟨0, 0⟩
/-- The actual source point retains its genuine box membership. -/
public theorem inside : domain point := by decide
/-- The original pullback coefficient domains and Gram positivity admit this same point. -/
public theorem admitted : sourceMetric.Admitted point := by decide
/-- The same source metric's genuine expression banks are materialized once. -/
@[expose] public def partials := Metric.Field.Expressions.ofMetric sourceMetric
/-- The numeric metric differential retains those original expression banks and point admission. -/
@[expose] public def data := Differential.ofPoint partials point admitted
/-- The actual density reading is retained once independently of the parameter-map and frame constructors. -/
@[expose] public def densityReading := sourceDensity.eval (Point.environment point)
/-- The original parameter map adopts the same retained scalar and metric differential. -/
@[expose] public def parameterMap := localFactor.parameterMapOfValue data inside densityReading rfl
/-- The adopted map's factor is the actual supplied scalar cache. -/
public theorem factor_reading : parameterMap.factor = densityReading :=
  localFactor.parameterMapOfValue_factor data inside densityReading rfl
/-- The original local frame consumes that same retained parameter-map cache. -/
@[expose] public def frame := localFactor.frameOfMap data inside parameterMap factor_reading
/-- The genuine local frame retains the same source metric's first coefficient as quadrance. -/
public theorem frame_quadrance : frame.quadrance = data.form.matrix.a :=
  localFactor.frameOfMap_quadrance data inside parameterMap factor_reading
/-- Its actual coordinate matrix reads the same original metric cache and retained signed density. -/
private theorem frame_matrix : frame.map.matrix =
    (⟨data.form.matrix.a, data.form.matrix.b, 0, densityReading⟩ : Matrix Rational) :=
  localFactor.frame_matrix data inside densityReading rfl frame
/-- Read actual tangent coordinates through the same retained frame without rebuilding its point caches. -/
private def readFrame (vector : Point Rational) : Point Rational := Point.Vector.transform frame.map.matrix vector
/-- The retained coordinate reader maps the actual first axis through its same metric coefficient. -/
private theorem readFrame_first : readFrame ⟨1, 0⟩ = ⟨data.form.matrix.a, 0⟩ := by
  dsimp only [readFrame]
  rewrite [frame_matrix]
  apply Point.ext <;> dsimp only [Point.Vector.transform] <;> ring1
/-- The same original global factor's local view preserves its exact parameter-map object. -/
private theorem global_parameterMap :
    (DeterminantFactor.On.ofFactor flatFactor domain).parameterMap
      (Differential.ofPoint flatPartials point (by decide)) inside =
    flatFactor.parameterMap (Differential.ofPoint flatPartials point (by decide)) :=
  DeterminantFactor.On.parameterMap_ofFactor flatFactor _ inside
/-- The actual source connection expressions consume the retained source metric partials once. -/
@[expose] public def sourceConnection := Metric.Connection.Expressions.ofPartials partials
/-- The actual source curvature expressions retain that same original connection bank. -/
public def sourceCurvature := Metric.Curvature.Expressions.ofConnection sourceConnection
/-- Construct the original scaled coefficients from the same genuinely local determinant factorization.
The source density changes sign on another admitted component, so this
construction cannot use a global positive factor. The same nominal source
metric and all five original scaled expression caches are retained.
-/
@[expose] public def sourceScaled := Scaled.ofCurvature sourceCurvature localFactor.factorization
/-- Complete the numeric curvature chain from the already retained metric point cache. -/
private def sourceValues := Metric.Curvature.Values.ofData sourceConnection data rfl
/-- The completed curvature chain preserves the exact earlier metric differential. -/
private theorem sourceValues_data : sourceValues.data = data :=
  Metric.Curvature.Values.ofData_data sourceConnection data rfl
/-- The curvature reading consumes the same retained numeric curvature object. -/
private def curvatureReading := sourceValues.curvature.gaussian
/-- The exterior reading consumes the same retained scaled coefficient. -/
private def exteriorReading := sourceScaled.exteriorCoefficient.eval (Point.environment point)
/-- The same local source density derives the genuine signed curvature-exterior law. -/
private theorem curvature_exterior : exteriorReading = -curvatureReading * densityReading := by
  have actual := sourceScaled.exterior_eval (localFactor.density_defined point admitted inside) sourceValues.curvature
  exact actual.trans ((congrArg Neg.neg (sourceScaled.curvature_eval sourceValues.curvature)).trans (by
    change -(curvatureReading * densityReading) = -curvatureReading * densityReading
    ring1))
/-- Reading the retained scaled form consumes no connection or metric constructors. -/
private def readScaled (direction : Fin 2) : Rational :=
  (sourceScaled.forms.get direction).eval (Point.environment point)
/-- The same retained numeric connection identifies that actual scaled coefficient reading. -/
private theorem readScaled_connection (direction : Fin 2) :
    readScaled direction = (densityReading / sourceValues.data.form.matrix.a) *
      (sourceValues.differential.forms.get direction).c :=
  sourceScaled.forms_eval (differential := sourceValues.differential) direction
/-- The original non-affine radial chart is genuinely admitted at the same retained source point. -/
private theorem mapAdmitted : slopeExpressions.Admitted point :=
  slope_admitted ⟨point.x, point.y⟩ inside
/-- Materialize its original numeric Jacobian and ordered second bank once at that source point. -/
private def mapData : RationalMap.Differential slopeExpressions point mapAdmitted :=
  RationalMap.Differential.ofPoint slopeExpressions point mapAdmitted
/-- The same retained chart sends this source point to its actual physical image. -/
private theorem image_original : mapData.image = (⟨1, 0⟩ : Point Rational) := by
  rewrite [mapData.image_eq]
  decide
/-- That actual image belongs to the genuine original local-density domain. -/
private theorem image_inside : domain mapData.image := by
  rewrite [image_original]
  decide
/-- The same varying nominal metric genuinely admits this chart image. -/
private theorem image_admitted : sourceMetric.Admitted mapData.image := by
  rewrite [image_original]
  decide
/-- Retain the original local target metric differential with its earlier expression bank. -/
private def imageData : Differential sourceMetric mapData.image image_admitted :=
  Differential.ofPoint partials mapData.image image_admitted
/-- Retain the actual numeric connection of that same original local metric point. -/
private def imageConnection : Metric.Connection imageData := Metric.Connection.ofDifferential imageData
/-- Read the same signed density once at the admitted chart image. -/
private def imageDensity : Rational := sourceDensity.eval (Point.environment mapData.image)
/-- The actual image parameter map adopts that retained density scalar. -/
private def imageParameterMap : Pair.ParameterMap Rational imageData.form.determinant 1 :=
  localFactor.parameterMapOfValue imageData image_inside imageDensity rfl
/-- Its exact original factor is the same supplied scalar cache. -/
private theorem image_factor : imageParameterMap.factor = imageDensity :=
  localFactor.parameterMapOfValue_factor imageData image_inside imageDensity rfl
/-- Construct the original frame at the actual chart image from that same adopted parameter map. -/
private def imageFrame : Metric.Gram.Frame imageData.form imageParameterMap (⟨1, 0⟩ : Point Rational) :=
  localFactor.frameOfMap imageData image_inside imageParameterMap image_factor
/-- The chart pulls back this same varying local metric through its original expression/Jacobian bank. -/
private def repeatedPullback : Metric.Field.Pullback sourceMetric slopeExpressions :=
  Metric.Field.Pullback.ofMap sourceMetric slopeExpressions
/-- The retained original frame-change coefficient bank uses that exact metric, chart and scaled connection. -/
private def localChange : Scaled.FrameChange sourceScaled repeatedPullback :=
  Scaled.FrameChange.ofPullback sourceScaled repeatedPullback
/-- Both retained frame coordinates keep their genuine source and image density domains. -/
private theorem local_coordinates_defined : localChange.coordinates.Defined point :=
  localChange.coordinates_defined_of_defined mapData image_admitted
    (localFactor.density_defined mapData.image image_admitted image_inside)
/-- The same actual coefficient bank reads the original physical Jacobian in the adopted local frame. -/
private theorem local_coordinates : localChange.coordinates.eval point =
    Point.Vector.transform imageFrame.map.matrix (⟨mapData.jacobian.a, mapData.jacobian.c⟩ : Point Rational) :=
  localChange.coordinates_eval_of_map mapData
    (localFactor.density_defined mapData.image image_admitted image_inside)
    imageParameterMap image_factor imageFrame
/-- Its genuine retained derivative reads the same local frame, connection and map second bank. -/
private theorem local_derivative (direction : Fin 2) :
    (⟨((localChange.partials.first.get direction).get 0).eval (Point.environment point),
      ((localChange.partials.first.get direction).get 1).eval (Point.environment point)⟩ : Point Rational) =
      Scaled.FrameChange.coordinateDerivativeFormula mapData imageFrame imageConnection direction :=
  localChange.coordinates_derivative_eval_of_map mapData
    (localFactor.density_defined mapData.image image_admitted image_inside)
    imageParameterMap image_factor imageFrame imageConnection direction
/-- The same original local frame supplies the true correction norm denominator. -/
private theorem local_norm_positive : 0 < localChange.norm.eval (Point.environment point) :=
  localChange.norm_positive_of_map mapData
    (localFactor.density_defined mapData.image image_admitted image_inside)
    imageParameterMap image_factor imageFrame
/-- Both correction coefficients have genuine domains from the retained local metric/frame/map banks. -/
private theorem local_forms_defined (direction : Fin 2) :
    (localChange.forms.get direction).Defined (Point.environment point) :=
  localChange.forms_defined_of_map mapData
    (localFactor.density_defined mapData.image image_admitted image_inside)
    imageParameterMap image_factor imageFrame direction
/-- Read the actual saved local correction form without constructing any chart, metric or frame cache. -/
private def readChange (direction : Fin 2) : Rational :=
  (localChange.forms.get direction).eval (Point.environment point)
/-- This saved reading has its genuine local determinant-over-norm coefficient meaning. -/
private theorem readChange_coefficient (direction : Fin 2) : readChange direction =
    ((localChange.coordinates.eval point).x *
        ((localChange.partials.first.get direction).get 1).eval (Point.environment point) -
      (localChange.coordinates.eval point).y *
        ((localChange.partials.first.get direction).get 0).eval (Point.environment point)) /
      localChange.norm.eval (Point.environment point) :=
  localChange.forms_eval_of_map mapData
    (localFactor.density_defined mapData.image image_admitted image_inside)
    imageParameterMap image_factor imageFrame direction
/-- The actual saved image density reads four through the same original polynomial table. -/
private theorem image_density : imageDensity = 4 := by
  change sourceDensity.eval (Point.environment mapData.image) = 4
  rewrite [image_original, source_density]
  decide
/-- The retained target Gram matrix reads its genuine original metric at the actual image. -/
private theorem image_matrix : imageData.form.matrix = (⟨1, 0, 0, 16⟩ : Matrix Rational) := by
  rewrite [imageData.form_eq, image_original]
  decide
/-- The saved local frame uses that same metric row and positive supplied density. -/
private theorem image_frame_matrix : imageFrame.map.matrix = (⟨1, 0, 0, 4⟩ : Matrix Rational) := by
  rewrite [localFactor.frame_matrix imageData image_inside imageDensity rfl imageFrame,
    image_matrix, image_density]
  rfl
/-- The original chart Jacobian cache reads the actual non-affine chart at the same source point. -/
private theorem map_jacobian : mapData.jacobian = (⟨1, 0, 0, 2⟩ : Matrix Rational) := by
  rewrite [mapData.jacobian_eq]
  decide
/-- The actual second-direction Jacobian variation remains the saved original derivative bank. -/
private theorem map_second_derivative : mapData.derivatives.get 1 = (⟨0, -2, 2, 0⟩ : Matrix Rational) := by
  rewrite [mapData.derivative_original]
  decide
/-- The original target metric's second first-bank entry reads its actual varying mixed coefficient. -/
private theorem image_first_y : imageData.first.get 1 = (⟨0, 4, 4, 0⟩ : Matrix Rational) := by
  rewrite [imageData.first_original, image_original]
  decide
/-- The same retained frame-coordinate bank reads the actual first physical axis at this point. -/
private theorem local_coordinate_value : localChange.coordinates.eval point = (⟨1, 0⟩ : Point Rational) := by
  rewrite [local_coordinates, image_frame_matrix, map_jacobian]
  decide
/-- The genuine local derivative has nonzero second coordinate eight from the same metric and map banks. -/
private theorem local_second_derivative :
    (⟨((localChange.partials.first.get 1).get 0).eval (Point.environment point),
      ((localChange.partials.first.get 1).get 1).eval (Point.environment point)⟩ : Point Rational) = ⟨0, 8⟩ := by
  rewrite [local_derivative]
  dsimp only [Scaled.FrameChange.coordinateDerivativeFormula, Scaled.FrameChange.frameVariation,
    Differential.firstVariation]
  rewrite [image_frame_matrix, map_second_derivative]
  dsimp only [RationalMap.Differential.coordinateDerivative]
  rewrite [map_jacobian, image_first_y, ite_eq_right (show ¬ (1 : Fin 2).val = 0 by decide)]
  apply Point.ext <;> dsimp only [Point.Vector.transform, Matrix.add, Matrix.scalarScale] <;> ring1
/-- The original retained local frame norm reads one, independently of its positive-domain certificate. -/
private theorem local_norm_value : localChange.norm.eval (Point.environment point) = 1 := by
  have actual := localChange.norm_eval_of_map mapData
    (localFactor.density_defined mapData.image image_admitted image_inside)
    imageParameterMap image_factor imageFrame
  have quadrance : imageFrame.quadrance = imageData.form.matrix.a :=
    localFactor.frameOfMap_quadrance imageData image_inside imageParameterMap image_factor
  rewrite [quadrance, image_matrix, map_jacobian] at actual
  dsimp only [Metric.Gram.quadrance, Metric.Gram.pairing] at actual
  rewrite [image_matrix] at actual
  exact actual.trans (by decide)
/-- The actual correction reading is nonzero eight, derived from its genuine local coefficient and derivative laws. -/
private theorem readChange_second : readChange 1 = 8 := by
  have first := congrArg Point.x local_second_derivative
  have second := congrArg Point.y local_second_derivative
  change ((localChange.partials.first.get 1).get 0).eval (Point.environment point) = 0 at first
  change ((localChange.partials.first.get 1).get 1).eval (Point.environment point) = 8 at second
  rewrite [readChange_coefficient, local_coordinate_value, first, second, local_norm_value]
  decide
/-- The same locally positive frame has zero exterior despite its actual nonzero correction coefficient eight. -/
private theorem local_exterior_zero : localChange.exterior.eval (Point.environment point) = 0 :=
  localChange.exterior_zero_of_map mapData
    (localFactor.density_defined mapData.image image_admitted image_inside)
    imageParameterMap image_factor imageFrame
/-- Its actual exterior denominator and derivative banks stay defined at that same admitted local image. -/
private theorem local_exterior_defined : localChange.exterior.Defined (Point.environment point) :=
  localChange.exterior_defined_of_map mapData
    (localFactor.density_defined mapData.image image_admitted image_inside)
    imageParameterMap image_factor imageFrame
/-- The physical chart is the same original radial pullback into the parent's Euclidean metric. -/
public abbrev physicalPullback := chartPullbacks.get 2
/-- The physical correction remains the parent's original nonzero radial chart-change bank. -/
public abbrev physicalChange := chartChanges.get 2
/-- The original global Euclidean factor restricts to a genuine local image view without changing its parents. -/
private theorem flatLocalFactor : DeterminantFactor.On flatMetric 1 (RationalFunction.constant 1)
    (fun _ => True) := .ofFactor flatFactor _
/-- The same original chart image is genuinely admitted by that original constant metric. -/
private theorem flatImageAdmitted : flatMetric.Admitted mapData.image :=
  Metric.Field.constant_admitted _ Metric.Gram.euclidean_positive _
/-- Cache only the genuine missing flat image metric data, retaining the same original chart image. -/
private def flatData : Differential flatMetric mapData.image flatImageAdmitted :=
  Differential.ofPoint flatPartials mapData.image flatImageAdmitted
/-- Cache the actual connection from that same retained flat image metric data. -/
private def flatNumericConnection : Metric.Connection flatData := Metric.Connection.ofDifferential flatData
/-- Retain the actual differentiated connection without eagerly constructing an unused curvature object. -/
private def flatDifferential : Metric.Connection.Differential flatConnection flatData rfl flatNumericConnection :=
  Metric.Connection.Differential.ofConnection flatConnection flatData rfl flatNumericConnection
/-- Retain the actual target density reading at that same cached map image once. -/
private def flatImageDensity := (RationalFunction.constant (1 : Rational)).eval (Point.environment mapData.image)
/-- The actual local target parameter map adopts that same original saved density scalar. -/
private def flatParameterMap : Pair.ParameterMap Rational flatData.form.determinant 1 :=
  flatLocalFactor.parameterMapOfValue flatData trivial flatImageDensity rfl
/-- Its factor reads the same supplied density value without a second evaluation. -/
private theorem flatMapFactor : flatParameterMap.factor = flatImageDensity :=
  flatLocalFactor.parameterMapOfValue_factor flatData trivial flatImageDensity rfl
/-- The missing physical image frame consumes that same original metric data and supplied parameter map. -/
private def flatFrame : Metric.Gram.Frame flatData.form flatParameterMap (⟨1, 0⟩ : Point Rational) :=
  flatLocalFactor.frameOfMap flatData trivial flatParameterMap flatMapFactor
/-- The actual retained chart Jacobian has positive orientation from the source's genuine local density. -/
private theorem physical_orientation : 0 < (1 : Rational) * mapData.factor := by
  rewrite [mapData.factor_original, Purelib.Data.Rat.Fraction.one_mul]
  exact localFactor.density_positive point admitted inside
/-- Genuine source and image local factors derive the original signed density transport. -/
private theorem physical_density : densityReading = 1 * mapData.factor * flatImageDensity :=
  DeterminantFactor.On.density_pullback mapData physicalPullback flatLocalFactor localFactor
    flatImageAdmitted admitted trivial inside 1 (by decide) physical_orientation
/-- The same retained metric/source/frame caches derive the actual physical coefficient.
The genuine local source factor suffices without a global positive extension.
-/
private theorem physical_pullback_coefficient (direction : Fin 2) :
    readScaled direction = 1 *
      ((mapData.coordinateDerivative direction).x *
          (flatScaled.forms.get 0).eval (Point.environment mapData.image) +
        (mapData.coordinateDerivative direction).y *
          (flatScaled.forms.get 1).eval (Point.environment mapData.image) +
        (physicalChange.forms.get direction).eval (Point.environment point)) :=
  Scaled.FrameChange.forms_pullback_of_maps (mapData := mapData) (pullback := physicalPullback)
    (targetDifferential := flatDifferential) (sourceDifferential := sourceValues.differential)
    (parameterMap := flatParameterMap) (mapFactor := flatMapFactor) (frame := flatFrame)
    (targetScaled := flatScaled) (sourceScaled := sourceScaled) (change := physicalChange)
    (targetDefined := flatLocalFactor.density_defined mapData.image flatImageAdmitted trivial)
    (sourceDefined := localFactor.density_defined point admitted inside)
    (targetPositive := flatLocalFactor.density_positive mapData.image flatImageAdmitted trivial)
    (sourcePositive := localFactor.density_positive point admitted inside)
    1 (by decide) physical_orientation direction
/-- The actual retained flat metric first bank vanishes by its original constant-coefficient law. -/
private theorem flat_first_zero (direction : Fin 2) : flatData.first.get direction = ⟨0, 0, 0, 0⟩ :=
  (flatData.first_original direction).trans (Metric.Field.constant_derivative _ _ direction)
/-- The same actual differentiated flat connection derives the zero target scaled form. -/
private theorem flat_scaled_zero (direction : Fin 2) :
    (flatScaled.forms.get direction).eval (Point.environment mapData.image) = 0 := by
  rewrite [flatScaled.forms_eval (differential := flatDifferential), flatDifferential.forms_eq,
    flatNumericConnection.forms_zero_of_first flat_first_zero]
  ring1
/-- Read the original physical correction bank directly, with no metric/frame or chart factory. -/
private def readPhysicalCorrection (direction : Fin 2) : Rational :=
  (physicalChange.forms.get direction).eval (Point.environment point)
/-- Its same actual nonzero coefficient follows from the retained finite form identity and genuine frame domain. -/
private theorem physical_correction_second : readPhysicalCorrection 1 = 2 := by
  have value := (chart_identities 2 1).eval (Point.environment point) (by decide)
    (physicalChange.forms_defined_of_map mapData
      (flatLocalFactor.density_defined mapData.image flatImageAdmitted trivial)
      flatParameterMap flatMapFactor flatFrame 1)
  exact value.symm.trans slope_nonzero
/-- The original locally admitted source metric's physical coefficient is the genuine nonzero correction two. -/
private theorem source_scaled_second : readScaled 1 = 2 := by
  rewrite [physical_pullback_coefficient, flat_scaled_zero, flat_scaled_zero]
  have value := physical_correction_second
  change (physicalChange.forms.get 1).eval (Point.environment point) = 2 at value
  rewrite [value]
  ring1
/-- Retain the four genuine horizontal restrictions of the parent's original ordered source-side maps. -/
@[expose] public def sourceSides : DependentVector
    (fun side => RationalMap.Horizontal (parameterMaps.get side) 0) :=
  .ofFn fun side => RationalMap.Horizontal.ofMap (parameterMaps.get side) 0
/-- Retain one original quotient differential and preparation for every actual source-side occurrence. -/
@[expose] public def sourcePreparations : DependentVector
    (fun side => RationalCurve.Turning.Prepared
      (sourceSides.get side).curve 0 1) :=
  .ofFn fun side => .ofCurve (sourceSides.get side).curve 0 1
/-- The genuine prepared side reads the same parent's actual ordered source point. -/
public theorem source_point (side : Fin 4) (time : Rational) :
    (sourcePreparations.get side).chartPoint time = (sourcePoints time).get side := by
  have actual := (sourceSides.get side).point time (parameter_defined side time)
  rewrite [parameter_value side time] at actual
  exact congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational)) actual
/-- Every original unit side has the genuine denominator domain of its retained parameter map. -/
public theorem source_defined (side : Fin 4) (time : Rational) (_lower : 0 ≤ time) (_upper : time ≤ 1) :
    (sourceSides.get side).curve.denominatorAt time ≠ 0 :=
  (sourceSides.get side).defined time (parameter_defined side time)
/-- Every original prepared side remains in the same local signed-density component. -/
public theorem source_domain (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    domain ((sourcePreparations.get side).chartPoint time) := by
  rewrite [source_point]
  exact source_inside side time lower upper
/-- The actual chart remains admitted at those same source-side points. -/
public theorem unitMapAdmitted (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    slopeExpressions.Admitted ((sourcePreparations.get side).chartPoint time) :=
  slope_admitted _ (source_domain side time lower upper)
/-- The unit-side map data retain the original chart and the same prepared physical points. -/
@[expose] public def unitMapData (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
  RationalMap.Differential.ofPoint slopeExpressions ((sourcePreparations.get side).chartPoint time)
    (unitMapAdmitted side time lower upper)
/-- The same physical target metric genuinely admits each of those actual chart images. -/
public theorem unitTargetAdmitted (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    flatMetric.Admitted (unitMapData side time lower upper).image :=
  Metric.Field.constant_admitted _ Metric.Gram.euclidean_positive _
/-- The original pullback metric is genuinely admitted on those same source-side occurrences. -/
public theorem unitSourceAdmitted (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    sourceMetric.Admitted ((sourcePreparations.get side).chartPoint time) :=
  physicalPullback.source_admitted (unitMapData side time lower upper) (unitTargetAdmitted side time lower upper)
/-- The genuine target differential retains the original flat partial bank and exact chart image. -/
@[expose] public def unitTargetData (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
  Differential.ofPoint flatPartials (unitMapData side time lower upper).image
    (unitTargetAdmitted side time lower upper)
/-- The original target connection is computed from that exact target differential. -/
@[expose] public def unitTargetConnection (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
  Metric.Connection.ofDifferential (unitTargetData side time lower upper)
/-- The actual differentiated target connection retains the same flat expression and numeric banks. -/
@[expose] public def unitTargetDifferential (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
  Metric.Connection.Differential.ofConnection flatConnection (unitTargetData side time lower upper) rfl
    (unitTargetConnection side time lower upper)
/-- The original source differential retains its actual nominal pullback and previously stored partial bank. -/
@[expose] public def unitSourceData (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
  Differential.ofPoint partials ((sourcePreparations.get side).chartPoint time)
    (unitSourceAdmitted side time lower upper)
/-- The genuine source connection is constructed from that exact same source differential. -/
@[expose] public def unitSourceConnection (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
  Metric.Connection.ofDifferential (unitSourceData side time lower upper)
/-- The actual differentiated source connection retains the same original source expression bank. -/
@[expose] public def unitSourceDifferential (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
  Metric.Connection.Differential.ofConnection sourceConnection (unitSourceData side time lower upper) rfl
    (unitSourceConnection side time lower upper)
/-- The source-side parameter map retains the genuine original flat target factor. -/
@[expose] public def unitParameterMap (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
  flatFactor.parameterMap (unitTargetData side time lower upper)
/-- The actual target frame uses that same original parameter-map owner. -/
@[expose] public def unitFrame (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
  flatFactor.frame (unitTargetData side time lower upper)
/-- The retained chart's signed Jacobian has positive orientation throughout every original unit side. -/
public theorem unit_orientation (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 < (1 : Rational) * (unitMapData side time lower upper).factor := by
  rewrite [(unitMapData side time lower upper).factor_original, Purelib.Data.Rat.Fraction.one_mul]
  exact localFactor.density_positive _ (unitSourceAdmitted side time lower upper)
    (source_domain side time lower upper)
/-- The independent original flat coefficient bank vanishes on every actual admitted mapped side image. -/
public theorem unit_target_zero (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (direction : Fin 2) :
    (flatScaled.forms.get direction).eval (Point.environment (unitMapData side time lower upper).image) = 0 := by
  have first (direction : Fin 2) : (unitTargetData side time lower upper).first.get direction = ⟨0, 0, 0, 0⟩ :=
    ((unitTargetData side time lower upper).first_original direction).trans
      (Metric.Field.constant_derivative _ _ direction)
  rewrite [flatScaled.forms_eval (differential := unitTargetDifferential side time lower upper),
    (unitTargetDifferential side time lower upper).forms_eq,
    (unitTargetConnection side time lower upper).forms_zero_of_first first]
  ring1
/-- The actual mapped target contraction is the genuinely zero original flat source coefficient. -/
public theorem unit_target_coefficient (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (0 : Canonical) = ⟨1 * RationalForm.value flatScaled.forms (unitMapData side time lower upper).image
      (Point.Vector.transform (unitMapData side time lower upper).jacobian
        ((sourcePreparations.get side).chartTangent time)), 0⟩ := by
  dsimp only [RationalForm.value]
  rewrite [unit_target_zero side time lower upper 0, unit_target_zero side time lower upper 1]
  apply Canonical.ext
  · change (0 : Rational) = _
    ring1
  · rfl
/-- Retain each original parameter-map expression bank once before any tangent reading. -/
@[expose] public def sourceExpressions : DependentVector
    (fun side => RationalMap.Expressions (parameterMaps.get side)) :=
  .ofFn fun side => RationalMap.Expressions.ofMap (parameterMaps.get side)
/-- The original side velocity has its actual increasing or decreasing ordered physical orientation. -/
@[expose] public def sourceVelocities : VectorData (Point Rational) 4 :=
  .cons ⟨1, 0⟩ (.cons ⟨0, 1⟩ (.cons ⟨-1, 0⟩ (.cons ⟨0, -1⟩ .nil)))
/-- Genuine finite first-partial tables identify each source-side tangent coordinate. -/
private theorem source_tangent_identity (side : Fin 4) (coordinate : Fin 2) :
    (((sourceExpressions.get side).first.get 0).get coordinate).Identity
      (RationalFunction.constant (Point.environment (sourceVelocities.get side) coordinate)) := by
  have cases : ∀ coordinate : Fin 2, coordinate = 0 ∨ coordinate = 1 := by decide
  rcases side_cases side with rfl | rfl | rfl | rfl <;>
    rcases cases coordinate with rfl | rfl <;> decide
/-- The retained quotient differential reads the genuine oriented source-side velocity. -/
public theorem source_tangent (side : Fin 4) (time : Rational) :
    (sourcePreparations.get side).chartTangent time = sourceVelocities.get side := by
  have actual := (sourceSides.get side).tangent (sourcePreparations.get side).differential
    (sourceExpressions.get side) time (parameter_defined side time)
  apply Point.ext
  · change ((sourcePreparations.get side).differential.tangent time).re = _
    rewrite [actual]
    exact ((source_tangent_identity side 0).eval (Point.environment ⟨time, 0⟩)
      ((sourceExpressions.get side).first_defined _ (parameter_defined side time) 0 0)
      (RationalFunction.defined_constant _ _)).trans (RationalFunction.eval_constant _ _)
  · change ((sourcePreparations.get side).differential.tangent time).im = _
    rewrite [actual]
    exact ((source_tangent_identity side 1).eval (Point.environment ⟨time, 0⟩)
      ((sourceExpressions.get side).first_defined _ (parameter_defined side time) 0 1)
      (RationalFunction.defined_constant _ _)).trans (RationalFunction.eval_constant _ _)
/-- Genuine same-chart correction domains identify the original side coefficient without replacing a program. -/
public theorem unit_correction_coefficient (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (angularExpressions.get side).eval ⟨time, 0⟩ =
      ⟨1 * RationalForm.value physicalChange.forms ((sourcePreparations.get side).chartPoint time)
        ((sourcePreparations.get side).chartTangent time), 0⟩ := by
  have form (direction : Fin 2) :
      (physicalChange.forms.get direction).eval
          (Point.environment ((sourcePreparations.get side).chartPoint time)) =
        (slopeForms.get direction).eval
          (Point.environment ((sourcePreparations.get side).chartPoint time)) := by
    exact ((chart_identities 2 direction).eval _ (by
      change (slopeForms.get direction).Defined _
      exact moving_angular_defined _ direction)
      (physicalChange.forms_defined_of_map (unitMapData side time lower upper)
        (flatFactor.density_defined _ (unitTargetAdmitted side time lower upper))
        (unitParameterMap side time lower upper) rfl (unitFrame side time lower upper) direction)).symm
  rewrite [slope_side_value side time lower upper]
  dsimp only [RationalForm.value]
  rewrite [form 0, form 1, source_point, source_tangent]
  change correctionCoefficient 2 side time =
    ⟨1 * ((sourceVelocities.get side).x * (slopeForms.get 0).eval (fun coordinate =>
          if coordinate.val = 0 then ((sourcePoints time).get side).x else ((sourcePoints time).get side).y) +
      (sourceVelocities.get side).y * (slopeForms.get 1).eval (fun coordinate =>
          if coordinate.val = 0 then ((sourcePoints time).get side).x else ((sourcePoints time).get side).y)), 0⟩
  rcases side_cases side with rfl | rfl | rfl | rfl <;> apply Canonical.ext
  all_goals dsimp [correctionCoefficient, chartForms, slopeForms, sourceVelocities,
    VectorData.get, Box.bottomCoefficient,
    Box.rightCoefficient, Box.topCoefficient,
    Box.leftCoefficient, sourcePoints, box, Box.unit, Point.environment]
  all_goals try rewrite [ite_eq_right (by decide : ¬ ((3 : Fin 4).val = 1))]
  all_goals try rewrite [ite_eq_right (by decide : ¬ ((3 : Fin 4).val = 2))]
  all_goals try rewrite [show (0 : Rational) + time * (1 - 0) = time from by ring1]
  all_goals try rewrite [show (1 : Rational) + time * (0 - 1) = 1 - time from by ring1]
  all_goals ring1
/-- The same retained angular programs genuinely admit every original local frame correction side. -/
public theorem unit_correction_admitted (side : Fin 4) : (angularPrograms.get side).Admits
    (fun time => ⟨1 * RationalForm.value physicalChange.forms ((sourcePreparations.get side).chartPoint time)
      ((sourcePreparations.get side).chartTangent time), 0⟩) :=
  (angular_admitted side).congr (unit_correction_coefficient side)
/-- The original chart law derives the genuine source coefficient on each whole retained unit side. -/
public theorem unit_source_coefficient (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (angularExpressions.get side).eval ⟨time, 0⟩ =
      ⟨RationalForm.value sourceScaled.forms ((sourcePreparations.get side).chartPoint time)
        ((sourcePreparations.get side).chartTangent time), 0⟩ := by
  have actual := Scaled.FrameChange.forms_pullback_value_of_maps
    (mapData := unitMapData side time lower upper) (pullback := physicalPullback)
    (targetDifferential := unitTargetDifferential side time lower upper)
    (sourceDifferential := unitSourceDifferential side time lower upper)
    (parameterMap := unitParameterMap side time lower upper) (mapFactor := rfl)
    (frame := unitFrame side time lower upper)
    (targetScaled := flatScaled) (sourceScaled := sourceScaled) (change := physicalChange)
    (targetDefined := flatFactor.density_defined _ (unitTargetAdmitted side time lower upper))
    (sourceDefined := localFactor.density_defined _ (unitSourceAdmitted side time lower upper)
      (source_domain side time lower upper))
    (targetPositive := flatFactor.density_positive _ (unitTargetAdmitted side time lower upper))
    (sourcePositive := localFactor.density_positive _ (unitSourceAdmitted side time lower upper)
      (source_domain side time lower upper))
    1 (by decide) (unit_orientation side time lower upper) ((sourcePreparations.get side).chartTangent time)
  have targetZero := congrArg Canonical.re (unit_target_coefficient side time lower upper)
  change (0 : Rational) = 1 * RationalForm.value flatScaled.forms
    (unitMapData side time lower upper).image
    (Point.Vector.transform (unitMapData side time lower upper).jacobian
      ((sourcePreparations.get side).chartTangent time)) at targetZero
  rewrite [Purelib.Data.Rat.Fraction.one_mul] at targetZero
  rewrite [unit_correction_coefficient side time lower upper, actual]
  apply Canonical.ext
  · change 1 * RationalForm.value physicalChange.forms _ _ =
      1 * (RationalForm.value flatScaled.forms _ _ + RationalForm.value physicalChange.forms _ _)
    rewrite [← targetZero, Purelib.Data.Rat.Fraction.zero_add]
    rfl
  · rfl
/-- Actual local source admission follows from the same original program and genuine physical coefficient law. -/
public theorem unit_source_admitted (side : Fin 4) : (angularPrograms.get side).Admits
    (fun time => ⟨RationalForm.value sourceScaled.forms ((sourcePreparations.get side).chartPoint time)
      ((sourcePreparations.get side).chartTangent time), 0⟩) :=
  (angular_admitted side).congr (unit_source_coefficient side)
/-- The unit-domain local density/frame law adopts both original angular folds and the parent's exact zero bank.
Every source admission is constructed from the original source metric and
same chart correction, independently of the finite operational comparison.
The original ordered four programs, each retained head and all three
whole outputs are adopted without a source/output equality premise.
-/
@[expose] public def localSourceBank :=
  Scaled.FrameChange.Source.Bank.addition_of_maps
    (prepared := fun side => sourcePreparations.get side)
    (pullbacks := fun _ => physicalPullback)
    (localTargetScaled := fun _ => flatScaled) (localSourceScaled := fun _ => sourceScaled)
    (localChanges := fun _ => physicalChange) (orientation := fun _ => 1)
    (orientationSquare := fun _ => by decide)
    source_defined unitMapAdmitted unitMapData unitTargetAdmitted unitTargetData (fun _ _ _ _ => rfl)
    unitTargetConnection unitTargetDifferential unitSourceAdmitted unitSourceData (fun _ _ _ _ => rfl)
    unitSourceConnection unitSourceDifferential unitParameterMap (fun _ _ _ _ => rfl) unitFrame
    (fun side time lower upper => flatFactor.density_defined _ (unitTargetAdmitted side time lower upper))
    (fun side time lower upper => localFactor.density_defined _ (unitSourceAdmitted side time lower upper)
      (source_domain side time lower upper))
    (fun side time lower upper => flatFactor.density_positive _ (unitTargetAdmitted side time lower upper))
    (fun side time lower upper => localFactor.density_positive _ (unitSourceAdmitted side time lower upper)
      (source_domain side time lower upper))
    unit_orientation (fun _ _ => 0) unit_target_coefficient [0, 1, 2, 3]
    (fun side => angularPrograms.get side) (fun side => zeroPrograms.get side) (fun side => angularPrograms.get side)
    unit_source_admitted (fun side => by
      rcases side_cases side with rfl | rfl | rfl | rfl <;> exact constant_admitted 0) unit_correction_admitted
    (fun side => angularObservations.get side) (fun side => zeroHeads.get side)
    (fun side => angularObservations.get side)
    angular_observation_original (fun side => correction_head 0 side) angular_observation_original
    angularOutput zeroOutput angularOutput (by rfl) (by rfl) (by rfl)
/-- The local source bank adopts the parent's exact retained whole angular output cache. -/
public theorem local_source_output : localSourceBank.val.first = angularOutput := localSourceBank.property.1
/-- The local target bank adopts the parent's exact retained four-occurrence zero output cache. -/
public theorem local_target_output : localSourceBank.val.second = zeroOutput := localSourceBank.property.2.1
/-- The local correction bank adopts that same original angular output, preserving both signed vertical occurrences. -/
public theorem local_correction_output : localSourceBank.val.third = angularOutput := localSourceBank.property.2.2
/-- The genuine whole-box correction interpretation closes the same locally admitted source word.
The finite local source comparison first derives source equals flat target
plus the actual correction. The two original independent full-box
controllers then supply zero meanings for those retained target/correction
banks. No new zero controller replaces either original computation.
-/
public def local_source_closed : Equivalence.NamedEquivalent angularOutput.name
    (CoherentNamed.Coherence.exact 0).name := by
  have actual := localSourceBank.val.equivalent
  have first := congrArg CoherentNamed.name local_source_output
  have last := congrArg (fun values : CoherentNamed × CoherentNamed =>
    (CoherentNamed.add values.1 values.2).name)
    (congrArg₂ Prod.mk local_target_output local_correction_output)
  have observed : Equivalence.NamedEquivalent angularOutput.name
      (CoherentNamed.add zeroOutput angularOutput).name :=
    Eq.ndrec (motive := fun target => Equivalence.NamedEquivalent angularOutput.name target)
      (Eq.ndrec (motive := fun source => Equivalence.NamedEquivalent source
        (CoherentNamed.add localSourceBank.val.second localSourceBank.val.third).name) actual first) last
  exact observed.trans ((Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects zeroOutput
    (CoherentNamed.Coherence.exact 0) angularOutput (CoherentNamed.Coherence.exact 0)
    (correction_closed 0) (correction_closed 2)).trans
      (Arithmetic.Add.coherentAdd_zero_left (CoherentNamed.Coherence.exact 0)))

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
