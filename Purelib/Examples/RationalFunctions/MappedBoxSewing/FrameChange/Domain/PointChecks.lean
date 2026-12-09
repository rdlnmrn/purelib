module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Pullback
import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.Geometry.Plane.Metric.Euclidean
import Purelib.Geometry.Plane.Metric.Field.Constant
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Point-level local-factor, curvature, and frame-change checks on the radial chart -/

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor Differential)
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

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

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
