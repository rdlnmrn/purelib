module

import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Source
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Source.Bank
import Purelib.RationalFunctions.Curve.Substitution
import Purelib.Geometry.Plane.Metric.Connection.Conformal
import Purelib.Data.Gaussian.Basic
import Purelib.RationalFunctions.Curve.Differential
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Geometry.Plane.Metric.Connection.Scaled.Pullback
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Pullback
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Plane.Point.RationalMap.ThirdDerivatives
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Differential
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Curvature
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Data.Rat.Fraction.Field

/-!
# Original determinant-factor scaled forms along a non-affine rational chart

The original map is complex squaring, `u=x²-y²`, `v=2xy`. The varying
target conformal metric has coefficient `1+u²+v²`. Both actual supplied
determinant-factor certificates retain parameter one and their original
positive coefficient owners. The original scaled derivatives and curvature
banks transform by the same actual signed Jacobian factor four at `(1,0)`.
-/

namespace TestPurelib.Geometry.ScaledMetricPullback

open TestPurelib.Geometry
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Field Connection Curvature Gram)
open Purelib.Geometry.Plane.Metric.Connection.Scaled (FrameChange)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane

/-- The original polynomial coordinates of the non-affine complex-squaring map. -/
private def map : RationalMap :=
  ⟨RationalFunction.ofPolynomial (Sparse.sub (Sparse.pow (Sparse.atom 0) 2) (Sparse.pow (Sparse.atom 1) 2)),
    RationalFunction.ofPolynomial (Sparse.mul (Sparse.constant 2) (Sparse.mul (Sparse.atom 0) (Sparse.atom 1)))⟩

/-- The original source point with nonzero Jacobian determinant. -/
private def point : Point Rational := ⟨1, 0⟩

/-- The original coordinate expression and partial caches. -/
private def mapExpressions := RationalMap.Expressions.ofMap map

/-- The same original coordinate domains and actual determinant admit the source point. -/
private theorem map_admitted : mapExpressions.Admitted point := by decide

/-- The original numeric map cache retains the same source point, image, Jacobian and inverse. -/
private def mapData := RationalMap.Differential.ofPoint mapExpressions point map_admitted

/-- The original signed Jacobian factor is four at this source point. -/
private theorem factor_value : mapData.factor = 4 := by
  rewrite [mapData.factor_original]
  decide

/-- The actual signed coordinate factor has positive orientation. -/
private theorem orientation_positive : 0 < (1 : Rational) * mapData.factor := by
  rewrite [factor_value]
  decide

/-- The varying target conformal metric retains the same actual coefficient on both axes. -/
private def metric : Field :=
  let coefficient := RationalFunction.ofPolynomial
    (Sparse.add (Sparse.constant 1) (Sparse.add (Sparse.pow (Sparse.atom 0) 2) (Sparse.pow (Sparse.atom 1) 2)))
  ⟨coefficient, RationalFunction.constant 0, coefficient⟩

/-- Both actual original target coefficient domains and principal minors hold at the same map image. -/
private theorem target_admitted : metric.Admitted mapData.image := by
  rewrite [mapData.image_eq]
  decide

/-- The original target determinant has its actual canonical coefficient identity with parameter one. -/
private theorem target_identity : metric.determinant.Identity
    (RationalFunction.mul (RationalFunction.mul metric.xx metric.xx) (RationalFunction.constant 1)) := by rfl

/-- The supplied target factor keeps the same original positive coefficient and parameter one. -/
private theorem target_factor : Field.DeterminantFactor metric 1 metric.xx :=
  Field.DeterminantFactor.ofIdentity (by decide) (fun _ admitted => admitted.1.1)
    (fun _ admitted => admitted.2.1) target_identity

/-- The actual metric pullback retains both original coefficient and coordinate owners. -/
private def pullback := Field.Pullback.ofMap metric mapExpressions

/-- Original target admission constructs source admission using the same actual invertible map cache. -/
private theorem source_admitted : pullback.source.Admitted point := pullback.source_admitted mapData target_admitted

/-- The actual conformal source coefficient has this finite canonical polynomial table. -/
private def sourceCoefficient : RationalFunction 2 := RationalFunction.ofPolynomial (Sparse.ofTerms
  [⟨.cons 2 (.cons 0 .nil), 4⟩, ⟨.cons 0 (.cons 2 .nil), 4⟩,
    ⟨.cons 6 (.cons 0 .nil), 4⟩, ⟨.cons 4 (.cons 2 .nil), 12⟩,
    ⟨.cons 2 (.cons 4 .nil), 12⟩, ⟨.cons 0 (.cons 6 .nil), 4⟩])

/-- The original composed metric has this complete unit-denominator polynomial coefficient table. -/
private theorem composed_coefficients : pullback.composed =
    let coefficient : RationalFunction 2 := RationalFunction.ofPolynomial (Sparse.ofTerms
      [⟨.cons 0 (.cons 0 .nil), 1⟩, ⟨.cons 4 (.cons 0 .nil), 1⟩,
        ⟨.cons 2 (.cons 2 .nil), 2⟩, ⟨.cons 0 (.cons 4 .nil), 1⟩])
    ⟨coefficient, RationalFunction.constant 0, coefficient⟩ := by
  rfl

/-- Read all four original Jacobian polynomial entries used by the retained metric product. -/
private theorem jacobian_entries : mapExpressions.jacobian =
    ⟨RationalFunction.ofPolynomial (Sparse.ofTerms [⟨.cons 1 (.cons 0 .nil), 2⟩]),
      RationalFunction.ofPolynomial (Sparse.ofTerms [⟨.cons 0 (.cons 1 .nil), -2⟩]),
      RationalFunction.ofPolynomial (Sparse.ofTerms [⟨.cons 0 (.cons 1 .nil), 2⟩]),
      RationalFunction.ofPolynomial (Sparse.ofTerms [⟨.cons 1 (.cons 0 .nil), 2⟩])⟩ := by
  rfl

/-- The original source first coefficient reads its actual finite canonical table. -/
private theorem source_first_coefficient : pullback.source.xx = sourceCoefficient := by
  rewrite [pullback.source_eq, pullback.product_eq, jacobian_entries, composed_coefficients]
  rfl

/-- The original source mixed coefficient is the actual canonical zero expression. -/
private theorem source_mixed_coefficient : pullback.source.xy = RationalFunction.constant 0 := by
  rewrite [pullback.source_eq, pullback.product_eq, jacobian_entries, composed_coefficients]
  rfl

/-- The original source second coefficient reads the same actual conformal table. -/
private theorem source_second_coefficient : pullback.source.yy = sourceCoefficient := by
  rewrite [pullback.source_eq, pullback.product_eq, jacobian_entries, composed_coefficients]
  rfl

/-- The original source conformal coefficient supplies an actual canonical determinant factor identity. -/
private theorem source_identity : pullback.source.determinant.Identity
    (RationalFunction.mul (RationalFunction.mul pullback.source.xx pullback.source.xx)
      (RationalFunction.constant 1)) := by
  dsimp only [Field.determinant]
  rewrite [source_first_coefficient, source_mixed_coefficient, source_second_coefficient]
  rfl

/-- The supplied source factor retains its actual original positive coefficient and the same parameter one. -/
private theorem source_factor : Field.DeterminantFactor pullback.source 1 pullback.source.xx :=
  Field.DeterminantFactor.ofIdentity (by decide) (fun _ admitted => admitted.1.1)
    (fun _ admitted => admitted.2.1) source_identity

/-- The original map third refinement retains its same first and second coordinate banks. -/
private def third := RationalMap.ThirdDerivatives.ofExpressions mapExpressions

/-- The actual third-map numeric cache is indexed by the same original map differential. -/
private def thirdData := RationalMap.ThirdDerivatives.Values.ofPoint third mapData

/-- The original admitted target metric and its exact inverse and partial caches. -/
private def targetData := Field.Differential.ofPoint (Field.Expressions.ofMetric metric) mapData.image target_admitted

/-- The actual admitted source metric and its original exact partial caches. -/
private def sourceData := Field.Differential.ofPoint (Field.Expressions.ofMetric pullback.source) point source_admitted

/-- The actual original target connection consumes its same retained metric inverse. -/
private def targetConnection := Connection.ofDifferential targetData

/-- The actual original source connection consumes its same retained metric inverse. -/
private def sourceConnection := Connection.ofDifferential sourceData

/-- The original target rational connection expression bank. -/
private def targetExpressions := Connection.Expressions.ofPartials targetData.expressions

/-- The original source rational connection expression bank. -/
private def sourceExpressions := Connection.Expressions.ofPartials sourceData.expressions

/-- The genuine target derivative bank retains its original point, connection and rational expressions. -/
private def targetDifferential := Connection.Differential.ofConnection targetExpressions targetData rfl targetConnection

/-- The genuine source derivative bank retains its original point, connection and rational expressions. -/
private def sourceDifferential := Connection.Differential.ofConnection sourceExpressions sourceData rfl sourceConnection

/-- The actual target curvature consumes the same original differentiated connection. -/
private def targetCurvature := Curvature.ofDifferential targetDifferential

/-- The actual source curvature consumes the same original differentiated connection. -/
private def sourceCurvature := Curvature.ofDifferential sourceDifferential

/-- The retained target rational curvature bank consumes the same original connection expressions. -/
private def targetCurvatureExpressions := Curvature.Expressions.ofConnection targetExpressions

/-- The retained source rational curvature bank consumes the same original connection expressions. -/
private def sourceCurvatureExpressions := Curvature.Expressions.ofConnection sourceExpressions

/-- The original target Gram cache has coefficient two at its actual image. -/
private theorem target_form : targetData.form.matrix = ⟨2, 0, 0, 2⟩ := by
  rewrite [targetData.form_eq, mapData.image_eq]
  decide

/-- The same original target inverse cache reads the retained half-identity. -/
private theorem target_inverse : targetData.inverse = ⟨1 / 2, 0, 0, 1 / 2⟩ := by
  rewrite [targetData.inverse_eq]
  dsimp only [Gram.inverse]
  rewrite [targetData.form.determinant_eq, target_form]
  decide

/-- The original target first partial cache reads its coefficient variation. -/
private theorem target_first : targetData.first.get 0 = ⟨2, 0, 0, 2⟩ := by
  rewrite [targetData.first_original, mapData.image_eq]
  decide

/-- The original target second-coordinate first partial cache vanishes at the actual image. -/
private theorem target_second : targetData.first.get 1 = ⟨0, 0, 0, 0⟩ := by
  rewrite [targetData.first_original, mapData.image_eq]
  decide

/-- Both actual target raised coefficient matrices consume the same original first partials and inverse. -/
private theorem target_coefficients :
    targetConnection.coefficients.get 0 = ⟨1 / 2, 0, 0, -1 / 2⟩ ∧
      targetConnection.coefficients.get 1 = ⟨0, 1 / 2, 1 / 2, 0⟩ := by
  constructor
  · rewrite [targetConnection.coefficients_eq]
    change Matrix.add (Matrix.scalarScale targetData.inverse.a (targetConnection.lowered.get 0))
      (Matrix.scalarScale targetData.inverse.b (targetConnection.lowered.get 1)) = _
    rewrite [targetConnection.lowered_eq 0, targetConnection.lowered_eq 1]
    dsimp only [Connection.firstKind]
    rewrite [target_first, target_second, target_inverse]
    decide
  · rewrite [targetConnection.coefficients_eq]
    change Matrix.add (Matrix.scalarScale targetData.inverse.c (targetConnection.lowered.get 0))
      (Matrix.scalarScale targetData.inverse.d (targetConnection.lowered.get 1)) = _
    rewrite [targetConnection.lowered_eq 0, targetConnection.lowered_eq 1]
    dsimp only [Connection.firstKind]
    rewrite [target_first, target_second, target_inverse]
    decide

/-- Both actual target connection form caches read those same retained raised coefficients. -/
private theorem target_forms : targetDifferential.forms.get 0 = ⟨1 / 2, 0, 0, 1 / 2⟩ ∧
    targetDifferential.forms.get 1 = ⟨0, -1 / 2, 1 / 2, 0⟩ := by
  constructor <;> rewrite [targetDifferential.forms_eq, target_coefficients.1, target_coefficients.2] <;> decide

/-- The repeated target first-coordinate second cache retains coefficient variation two. -/
private theorem target_xx : (targetData.second.get 0).get 0 = ⟨2, 0, 0, 2⟩ := by
  rewrite [targetData.second_original, mapData.image_eq]
  decide

/-- The original target mixed second cache vanishes at the actual image. -/
private theorem target_xy : (targetData.second.get 0).get 1 = ⟨0, 0, 0, 0⟩ := by
  rewrite [targetData.second_original, mapData.image_eq]
  decide

/-- The reverse original target mixed second cache also vanishes. -/
private theorem target_yx : (targetData.second.get 1).get 0 = ⟨0, 0, 0, 0⟩ := by
  rewrite [targetData.second_original, mapData.image_eq]
  decide

/-- The repeated target second-coordinate second cache retains coefficient variation two. -/
private theorem target_yy : (targetData.second.get 1).get 1 = ⟨2, 0, 0, 2⟩ := by
  rewrite [targetData.second_original, mapData.image_eq]
  decide

/-- Both genuine target first-coordinate form derivatives vanish by original metric contraction uniqueness. -/
private theorem target_first_derivatives :
    targetDifferential.formDerivative 0 0 = ⟨0, 0, 0, 0⟩ ∧
      targetDifferential.formDerivative 0 1 = ⟨0, 0, 0, 0⟩ := by
  apply targetDifferential.formDerivatives_eq_of_compatible 0 _ _ rfl rfl
  · rewrite [target_xx, target_forms.1, target_form, target_first]
    decide
  · rewrite [target_xy, target_forms.2, target_form, target_first]
    decide

/-- Both genuine target second-coordinate form derivatives consume the same original metric and connection banks. -/
private theorem target_second_derivatives :
    targetDifferential.formDerivative 1 0 = ⟨0, 1 / 2, -1 / 2, 0⟩ ∧
      targetDifferential.formDerivative 1 1 = ⟨1 / 2, 0, 0, 1 / 2⟩ := by
  apply targetDifferential.formDerivatives_eq_of_compatible 1 _ _ rfl rfl
  · rewrite [target_yx, target_forms.1, target_form, target_second]
    decide
  · rewrite [target_yy, target_forms.2, target_form, target_second]
    decide

/-- The actual target curvature matrix consumes those same retained connection and derivative caches. -/
private theorem target_matrix : targetCurvature.matrix = ⟨0, -1 / 2, 1 / 2, 0⟩ := by
  rewrite [targetCurvature.matrix_eq]
  dsimp only [Curvature.matrixFormula]
  rewrite [target_first_derivatives.2, target_second_derivatives.1, target_forms.1, target_forms.2]
  decide

/-- The original varying target Gaussian curvature is nonzero at the actual map image. -/
private theorem target_gaussian : targetCurvature.gaussian = -1 / 4 := by
  rewrite [targetCurvature.gaussian_eq]
  dsimp only [Curvature.gaussianFormula]
  rewrite [target_matrix, targetData.form.determinant_eq, target_form]
  decide

/-- The original target density reads two at the same retained image. -/
private theorem target_density : metric.xx.eval (Point.environment mapData.image) = 2 := by
  rewrite [mapData.image_eq]
  decide

/-- The actual target scaled forms retain the supplied original density and parameter. -/
private def targetScaled := Connection.Scaled.ofCurvature targetCurvatureExpressions target_factor.factorization

/-- The actual source scaled forms retain their supplied original density and the same parameter. -/
private def sourceScaled := Connection.Scaled.ofCurvature sourceCurvatureExpressions source_factor.factorization

/-- The same original target curvature and density caches give the nonzero scaled curvature coefficient. -/
private theorem target_scaled_curvature :
    targetScaled.curvatureCoefficient.eval (Point.environment mapData.image) = -1 / 2 := by
  rewrite [targetScaled.curvature_eval targetCurvature, target_gaussian, target_density]
  decide

/-- The genuine original source scaled curvature coefficient is minus two through the actual non-affine chart. -/
example : sourceScaled.curvatureCoefficient.eval (Point.environment point) = -2 := by
  rewrite [Connection.Scaled.curvature_pullback (targetFactor := target_factor) (sourceFactor := source_factor)
    mapData pullback third thirdData
    targetDifferential sourceDifferential targetScaled sourceScaled targetCurvature sourceCurvature
    1 rfl orientation_positive, factor_value, target_scaled_curvature]
  decide

/-- The genuine source exterior coefficient is two from its actual retained scaled derivative bank. -/
example : sourceScaled.exteriorCoefficient.eval (Point.environment point) = 2 := by
  rewrite [Connection.Scaled.exterior_pullback (targetFactor := target_factor) (sourceFactor := source_factor)
    mapData pullback third thirdData
    targetDifferential sourceDifferential targetScaled sourceScaled targetCurvature sourceCurvature
    1 rfl orientation_positive,
    targetScaled.exterior_eval (target_factor.density_defined _ target_admitted) targetCurvature,
    factor_value, target_scaled_curvature]
  decide

/-- Both actual supplied density readings transform by the same original positive Jacobian factor. -/
example : pullback.source.xx.eval (Point.environment point) =
    1 * mapData.factor * metric.xx.eval (Point.environment mapData.image) :=
  Field.DeterminantFactor.density_pullback mapData pullback target_factor source_factor
    target_admitted source_admitted 1 rfl orientation_positive

/-- Both original scaled curvature banks have the actual Jacobian-factor transformation. -/
example : sourceScaled.curvatureCoefficient.eval (Point.environment point) =
    1 * mapData.factor * targetScaled.curvatureCoefficient.eval (Point.environment mapData.image) :=
  Connection.Scaled.curvature_pullback (targetFactor := target_factor) (sourceFactor := source_factor)
    mapData pullback third thirdData targetDifferential sourceDifferential
    targetScaled sourceScaled targetCurvature sourceCurvature 1 rfl orientation_positive

/-- Both actual scaled exterior banks consume their retained derivatives and the same coordinate factor. -/
example : sourceScaled.exteriorCoefficient.eval (Point.environment point) =
    1 * mapData.factor * targetScaled.exteriorCoefficient.eval (Point.environment mapData.image) :=
  Connection.Scaled.exterior_pullback (targetFactor := target_factor) (sourceFactor := source_factor)
    mapData pullback third thirdData targetDifferential sourceDifferential
    targetScaled sourceScaled targetCurvature sourceCurvature 1 rfl orientation_positive

/-- The supplied target factor constructs the original existing coordinate frame at the admitted image. -/
private def targetFrame := target_factor.frame targetData

/-- The original target coordinate frame retains its actual first-coefficient quadrance cache. -/
example : targetFrame.quadrance = targetData.form.matrix.a := target_factor.frame_quadrance targetData

/-- The original frame's retained parameter factor is exactly the same supplied target density. -/
example : (target_factor.parameterMap targetData).factor = metric.xx.eval (Point.environment mapData.image) := rfl

/-- The actual rational coordinate refinement retains the same scaled connection and original metric pullback. -/
private def frameChange := FrameChange.ofPullback targetScaled pullback

/-- The same original target density, point and connection caches give the genuine density variation trace. -/
example (direction : Fin 2) : (metric.xx.derivative direction).eval (Point.environment mapData.image) =
    metric.xx.eval (Point.environment mapData.image) *
      (Connection.formMatrix (targetConnection.coefficients.get 0)
        (targetConnection.coefficients.get 1) direction).trace :=
  Connection.Scaled.density_derivative target_factor.factorization targetData targetConnection
    (target_factor.density_defined _ target_admitted) direction

/-- Both original frame-coordinate readings use that same numeric frame and original Jacobian column. -/
example : frameChange.coordinates.eval point = Point.Vector.transform targetFrame.map.matrix
    (⟨mapData.jacobian.a, mapData.jacobian.c⟩ : Point Rational) :=
  frameChange.coordinates_eval mapData targetFrame

/-- The retained actual norm has the original frame quadrance and original Jacobian-column metric scale. -/
example : frameChange.norm.eval (Point.environment point) = targetFrame.quadrance *
    targetData.form.quadrance (⟨mapData.jacobian.a, mapData.jacobian.c⟩ : Point Rational) :=
  frameChange.norm_eval mapData targetFrame

/-- Original admission and the original nonzero Jacobian prove positivity of that same actual norm. -/
example : 0 < frameChange.norm.eval (Point.environment point) :=
  frameChange.norm_positive mapData targetFrame

/-- Every actual retained frame turning coefficient keeps its same original coordinate and norm domains. -/
example (direction : Fin 2) : (frameChange.forms.get direction).Defined (Point.environment point) :=
  frameChange.forms_defined mapData targetFrame direction

/-- The actual turning exterior cache keeps its own retained derivative domains at the same point. -/
example : frameChange.exterior.Defined (Point.environment point) :=
  frameChange.exterior_defined mapData targetFrame

/-- The original retained Jacobian is the actual doubled identity at the same original source point. -/
private theorem frame_jacobian : mapData.jacobian = ⟨2, 0, 0, 2⟩ := by
  rewrite [mapData.jacobian_eq]
  decide

/-- The original first Jacobian-partial cache reads the actual non-affine map variation. -/
private theorem frame_jacobian_first : mapData.derivatives.get 0 = ⟨2, 0, 0, 2⟩ := by
  rewrite [mapData.derivative_original]
  decide

/-- The original second Jacobian-partial cache retains the actual mixed map variation. -/
private theorem frame_jacobian_second : mapData.derivatives.get 1 = ⟨0, -2, 2, 0⟩ := by
  rewrite [mapData.derivative_original]
  decide

/-- The same retained original numeric frame map reads the original coefficient and density caches. -/
private theorem target_frame_matrix : targetFrame.map.matrix = ⟨2, 0, 0, 2⟩ := by
  have value := target_factor.frame_matrix targetData targetFrame
  change targetFrame.map.matrix =
    ⟨targetData.form.matrix.a, targetData.form.matrix.b, 0, metric.xx.eval (Point.environment mapData.image)⟩ at value
  rewrite [target_form, target_density] at value
  exact value

/-- Both actual frame-coordinate partial readings use the same original connection, frame and map derivative banks. -/
example (direction : Fin 2) :
    (⟨((frameChange.partials.first.get direction).get 0).eval (Point.environment point),
      ((frameChange.partials.first.get direction).get 1).eval (Point.environment point)⟩ : Point Rational) =
      FrameChange.coordinateDerivativeFormula mapData targetFrame targetConnection direction :=
  frameChange.coordinates_derivative_eval mapData targetFrame targetConnection direction

/-- The original actual first frame-coordinate partial reads twelve and zero through these retained caches. -/
private theorem frame_first_derivative : (⟨((frameChange.partials.first.get 0).get 0).eval (Point.environment point),
    ((frameChange.partials.first.get 0).get 1).eval (Point.environment point)⟩ : Point Rational) = ⟨12, 0⟩ := by
  rewrite [frameChange.coordinates_derivative_eval mapData targetFrame targetConnection]
  dsimp only [FrameChange.coordinateDerivativeFormula, FrameChange.frameVariation,
    Field.Differential.firstVariation, Connection.composedForm]
  rewrite [target_frame_matrix, target_first, target_second, target_coefficients.1, target_coefficients.2,
    frame_jacobian_first]
  dsimp only [RationalMap.Differential.coordinateDerivative]
  rewrite [frame_jacobian]
  decide

/-- The same actual second frame-coordinate partial reads zero and four through the original mixed map cache. -/
private theorem frame_second_derivative : (⟨((frameChange.partials.first.get 1).get 0).eval (Point.environment point),
    ((frameChange.partials.first.get 1).get 1).eval (Point.environment point)⟩ : Point Rational) = ⟨0, 4⟩ := by
  rewrite [frameChange.coordinates_derivative_eval mapData targetFrame targetConnection]
  dsimp only [FrameChange.coordinateDerivativeFormula, FrameChange.frameVariation,
    Field.Differential.firstVariation, Connection.composedForm]
  rewrite [target_frame_matrix, target_first, target_second, target_coefficients.1, target_coefficients.2,
    frame_jacobian_second]
  dsimp only [RationalMap.Differential.coordinateDerivative]
  rewrite [frame_jacobian]
  decide

/-- The original stored frame coordinates read four and zero through the same original frame and Jacobian. -/
private theorem frame_coordinates : frameChange.coordinates.eval point = ⟨4, 0⟩ := by
  rewrite [frameChange.coordinates_eval mapData targetFrame, target_frame_matrix, frame_jacobian]
  decide

/-- The same actual retained quadratic norm reads sixteen at the original source point. -/
private theorem frame_norm : frameChange.norm.eval (Point.environment point) = 16 := by
  rewrite [frameChange.norm_value (factor := target_factor) mapData (targetAdmitted := target_admitted),
    frame_coordinates]
  decide

/-- The actual first turning coefficient consumes the same stored coordinate, derivative and norm values. -/
private theorem frame_turn_first : (frameChange.forms.get 0).eval (Point.environment point) = 0 := by
  have first := congrArg Point.x frame_first_derivative
  have second := congrArg Point.y frame_first_derivative
  change ((frameChange.partials.first.get 0).get 0).eval (Point.environment point) = 12 at first
  change ((frameChange.partials.first.get 0).get 1).eval (Point.environment point) = 0 at second
  rewrite [frameChange.forms_eval mapData targetFrame, frame_coordinates, frame_norm, first, second]
  decide

/-- The actual second turning coefficient reads one, preserving the non-affine frame variation. -/
private theorem frame_turn_second : (frameChange.forms.get 1).eval (Point.environment point) = 1 := by
  have first := congrArg Point.x frame_second_derivative
  have second := congrArg Point.y frame_second_derivative
  change ((frameChange.partials.first.get 1).get 0).eval (Point.environment point) = 0 at first
  change ((frameChange.partials.first.get 1).get 1).eval (Point.environment point) = 4 at second
  rewrite [frameChange.forms_eval mapData targetFrame, frame_coordinates, frame_norm, first, second]
  decide

/-- The generic frame contraction uses the same actual varying coordinates and retained first-partial bank. -/
example (velocity : Point Rational) : frameChange.along point velocity =
    Turn.Differential.eta
      (⟨(frameChange.coordinates.eval point).x, (frameChange.coordinates.eval point).y⟩ : Pair Rational 1)
      ⟨(frameChange.coordinateTangent point velocity).x, (frameChange.coordinateTangent point velocity).y⟩ :=
  frameChange.along_eq_eta mapData targetFrame velocity

/-- The actual non-affine retained frame rate reads the supplied velocity's vertical coordinate. -/
example (velocity : Point Rational) : frameChange.along point velocity = velocity.y := by
  unfold FrameChange.along
  rewrite [frame_turn_first, frame_turn_second]
  rewrite [Purelib.Data.Rat.Fraction.Field.mul_zero_direct, Purelib.Data.Rat.Fraction.Field.mul_one_direct]
  exact Purelib.Data.Rat.Fraction.Field.zero_add _

/-- The same retained turning derivative and mixed-partial banks give actual zero exterior transgression. -/
example : frameChange.exterior.eval (Point.environment point) = 0 := frameChange.exterior_zero mapData targetFrame

/-- The original target scaled first coefficient vanishes at the same retained image. -/
private theorem target_scaled_first : (targetScaled.forms.get 0).eval (Point.environment mapData.image) = 0 := by
  rewrite [targetScaled.forms_eval (differential := targetDifferential), target_density, target_forms.1, target_form]
  decide

/-- The original target scaled second coefficient is one half at that same original image. -/
private theorem target_scaled_second : (targetScaled.forms.get 1).eval (Point.environment mapData.image) = 1 / 2 := by
  rewrite [targetScaled.forms_eval (differential := targetDifferential), target_density, target_forms.2, target_form]
  decide

/-- Both actual source coefficients equal the oriented original target pullback plus the retained frame turn. -/
example (direction : Fin 2) : (sourceScaled.forms.get direction).eval (Point.environment point) =
    1 * ((mapData.coordinateDerivative direction).x *
        (targetScaled.forms.get 0).eval (Point.environment mapData.image) +
      (mapData.coordinateDerivative direction).y *
        (targetScaled.forms.get 1).eval (Point.environment mapData.image) +
      (frameChange.forms.get direction).eval (Point.environment point)) :=
  FrameChange.forms_pullback (sourceFactor := source_factor)
    mapData pullback targetDifferential sourceDifferential targetFrame
    targetScaled sourceScaled frameChange 1 rfl orientation_positive direction

/-- The actual source first scaled coefficient is zero through the same original frame correction law. -/
example : (sourceScaled.forms.get 0).eval (Point.environment point) = 0 := by
  rewrite [FrameChange.forms_pullback (sourceFactor := source_factor)
    mapData pullback targetDifferential sourceDifferential targetFrame
    targetScaled sourceScaled frameChange 1 rfl orientation_positive,
    target_scaled_first, target_scaled_second, frame_turn_first]
  dsimp only [RationalMap.Differential.coordinateDerivative]
  rewrite [frame_jacobian]
  decide

/-- The actual source second scaled coefficient is two, including the genuine non-affine turning correction one. -/
example : (sourceScaled.forms.get 1).eval (Point.environment point) = 2 := by
  rewrite [FrameChange.forms_pullback (sourceFactor := source_factor)
    mapData pullback targetDifferential sourceDifferential targetFrame
    targetScaled sourceScaled frameChange 1 rfl orientation_positive,
    target_scaled_first, target_scaled_second, frame_turn_second]
  dsimp only [RationalMap.Differential.coordinateDerivative]
  rewrite [frame_jacobian]
  decide

namespace Reversed

/-- The original reversed non-affine map negates the actual second complex-squaring coordinate. -/
private def map : RationalMap := ⟨ScaledMetricPullback.map.x,
  RationalFunction.neg ScaledMetricPullback.map.y⟩

/-- The reversed original map retains its own actual coordinate and Jacobian expression bank. -/
private def expressions := RationalMap.Expressions.ofMap map

/-- The same original point has actual nonzero reversed Jacobian and original coordinate domains. -/
private theorem admitted : expressions.Admitted point := by decide

/-- The actual reversed map cache retains its own original image, Jacobian, inverse and partial banks. -/
private def data := RationalMap.Differential.ofPoint expressions point admitted

/-- Both original map inputs have the same actual target point in this exact client. -/
example : data.image = mapData.image := by decide

/-- The original reversed signed factor is minus four at the same source point. -/
private theorem factor_value : data.factor = -4 := by
  rewrite [data.factor_original]
  decide

/-- The reversed orientation makes that same original signed factor positive. -/
private theorem orientation_positive : 0 < (-1 : Rational) * data.factor := by
  rewrite [factor_value]
  decide

/-- The actual reversed metric pullback retains the original target metric and reversed map expression owners. -/
private def pullback := Field.Pullback.ofMap metric expressions

/-- The original composed metric has this complete unit-denominator polynomial coefficient table. -/
private theorem composed_coefficients : pullback.composed =
    let coefficient : RationalFunction 2 := RationalFunction.ofPolynomial (Sparse.ofTerms
      [⟨.cons 0 (.cons 0 .nil), 1⟩, ⟨.cons 4 (.cons 0 .nil), 1⟩,
        ⟨.cons 2 (.cons 2 .nil), 2⟩, ⟨.cons 0 (.cons 4 .nil), 1⟩])
    ⟨coefficient, RationalFunction.constant 0, coefficient⟩ := by
  rfl

/-- Read all four original Jacobian polynomial entries used by the retained metric product. -/
private theorem jacobian_entries : expressions.jacobian =
    ⟨RationalFunction.ofPolynomial (Sparse.ofTerms [⟨.cons 1 (.cons 0 .nil), 2⟩]),
      RationalFunction.ofPolynomial (Sparse.ofTerms [⟨.cons 0 (.cons 1 .nil), -2⟩]),
      RationalFunction.ofPolynomial (Sparse.ofTerms [⟨.cons 0 (.cons 1 .nil), -2⟩]),
      RationalFunction.ofPolynomial (Sparse.ofTerms [⟨.cons 1 (.cons 0 .nil), -2⟩])⟩ := by
  rfl

/-- The actual first reversed source coefficient has the same checked canonical conformal table. -/
private theorem first_coefficient : pullback.source.xx = sourceCoefficient := by
  rewrite [pullback.source_eq, pullback.product_eq, jacobian_entries, composed_coefficients]
  rfl

/-- The actual reversed mixed coefficient has its independently checked canonical zero table. -/
private theorem mixed_coefficient : pullback.source.xy = RationalFunction.constant 0 := by
  rewrite [pullback.source_eq, pullback.product_eq, jacobian_entries, composed_coefficients]
  rfl

/-- The actual reversed second source coefficient has the same checked conformal table. -/
private theorem second_coefficient : pullback.source.yy = sourceCoefficient := by
  rewrite [pullback.source_eq, pullback.product_eq, jacobian_entries, composed_coefficients]
  rfl

/-- The reversed original source determinant has its own actual canonical identity with parameter one. -/
private theorem identity : pullback.source.determinant.Identity
    (RationalFunction.mul (RationalFunction.mul pullback.source.xx pullback.source.xx)
      (RationalFunction.constant 1)) := by
  dsimp only [Field.determinant]
  rewrite [first_coefficient, mixed_coefficient, second_coefficient]
  rfl

/-- The original reversed source density retains its own domains, positivity and actual factor certificate. -/
private theorem factor : Field.DeterminantFactor pullback.source 1 pullback.source.xx :=
  Field.DeterminantFactor.ofIdentity (by decide) (fun _ admitted => admitted.1.1)
    (fun _ admitted => admitted.2.1) identity

/-- The reversed source metric is admitted through its same actual original map and target caches. -/
private theorem source_admitted : pullback.source.Admitted point := pullback.source_admitted data target_admitted

/-- The actual reversed source metric differential retains its original metric, point and partial bank. -/
private def sourceData := Field.Differential.ofPoint (Field.Expressions.ofMetric pullback.source) point source_admitted

/-- The genuine reversed source connection consumes the same original metric inverse and partial caches. -/
private def sourceConnection := Connection.ofDifferential sourceData

/-- The reversed original rational connection bank consumes that same retained source partial bank. -/
private def sourceExpressions := Connection.Expressions.ofPartials sourceData.expressions

/-- The reversed actual pointwise derivative bank retains that same original constructed connection. -/
private def sourceDifferential := Connection.Differential.ofConnection sourceExpressions sourceData rfl sourceConnection

/-- The reversed rational curvature bank retains the same original connection expressions. -/
private def sourceCurvatureExpressions := Curvature.Expressions.ofConnection sourceExpressions

/-- The actual reversed source scaled forms retain their original source factor and the same parameter one. -/
private def sourceScaled := Connection.Scaled.ofCurvature sourceCurvatureExpressions factor.factorization

/-- The reversed frame-coordinate bank reuses the same retained original target scaled connection and frame. -/
private def change := FrameChange.ofPullback targetScaled pullback

/-- The reversed actual source connection uses its sign and the same original target frame correction law. -/
example (direction : Fin 2) : (sourceScaled.forms.get direction).eval (Point.environment point) =
    (-1) * ((data.coordinateDerivative direction).x *
        (targetScaled.forms.get 0).eval (Point.environment data.image) +
      (data.coordinateDerivative direction).y *
        (targetScaled.forms.get 1).eval (Point.environment data.image) +
      (change.forms.get direction).eval (Point.environment point)) :=
  FrameChange.forms_pullback (sourceFactor := factor) data pullback targetDifferential sourceDifferential targetFrame
    targetScaled sourceScaled change (-1) (by decide) orientation_positive direction

/-- The same retained original target frame proves zero exterior transgression for the actual reversed bank. -/
example : change.exterior.eval (Point.environment point) = 0 := change.exterior_zero data targetFrame

end Reversed

namespace Radial

open Purelib
open Purelib.Data
open Purelib.Geometry
open Purelib.Polynomial
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Polynomial.Multivariate
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- Cache the original target metric partial bank once outside point-cache producers. -/
private def targetPartials := Field.Expressions.ofMetric metric

/-- Cache the original source metric partial bank once outside point-cache producers. -/
private def sourcePartials := Field.Expressions.ofMetric pullback.source

/-- Cache the target connection expressions once outside all original point producers. -/
private def targetExpressions := Connection.Expressions.ofPartials targetPartials

/-- Cache the source connection expressions once outside all original point producers. -/
private def sourceExpressions := Connection.Expressions.ofPartials sourcePartials

/-- Retain the target curvature expressions derived from that same connection bank. -/
private def targetCurvatureExpressions := Curvature.Expressions.ofConnection targetExpressions

/-- Retain the source curvature expressions derived from that same connection bank. -/
private def sourceCurvatureExpressions := Curvature.Expressions.ofConnection sourceExpressions

/-- Construct the target scaled bank once with the original varying metric and determinant factor. -/
private def targetScaled := Connection.Scaled.ofCurvature targetCurvatureExpressions target_factor.factorization

/-- Construct the source scaled bank once with the original pullback metric and determinant factor. -/
private def sourceScaled := Connection.Scaled.ofCurvature sourceCurvatureExpressions source_factor.factorization

/-- Retain the genuine frame-coordinate expression and partial banks for those same original chart inputs. -/
private def change := FrameChange.ofPullback targetScaled pullback

/-- The genuine non-affine original curve has position `(1+t²,0)` and denominator one. -/
private def curve : RationalCurve := ⟨⟨[1, 0, 1]⟩, ⟨[1]⟩⟩

/-- Retain the original curve's actual quotient derivative and cleared edge. -/
private def prepared := RationalCurve.Turning.Prepared.ofCurve curve 0 1

/-- The actual original denominator is one at every original curve parameter. -/
private theorem curve_denominator (time : Rational) : curve.denominatorAt time = 1 := by
  change (0 * Data.Gaussian.Cast.Path.ofCoordinate time + 1 : Canonical) = 1
  rewrite [Data.Gaussian.Basic.zero_mul, Data.Gaussian.Basic.zero_add]
  rfl

/-- The original prepared point reads its genuine non-affine radial coordinate. -/
private theorem point_readback (time : Rational) : prepared.chartPoint time = ⟨1 + time * time, 0⟩ := by
  change (⟨(curve.point time).re, (curve.point time).im⟩ : Point Rational) = _
  dsimp only [RationalCurve.point]
  rewrite [curve_denominator, show (1 : Canonical)⁻¹ = 1 from by decide, Data.Gaussian.Basic.mul_one]
  have numerator : curve.numeratorAt time = ⟨1 + time * time, 0⟩ := by
    change (((0 * Data.Gaussian.Cast.Path.ofCoordinate time + 1) * Data.Gaussian.Cast.Path.ofCoordinate time + 0) *
      Data.Gaussian.Cast.Path.ofCoordinate time + 1) = _
    apply Data.Gaussian.Basic.ext <;>
      simp only [Data.Gaussian.Cast.Path.ofCoordinate, Data.Gaussian.Basic.mul_re, Data.Gaussian.Basic.mul_im,
        Data.Gaussian.Basic.add_re, Data.Gaussian.Basic.add_im,
        Data.Gaussian.Basic.zero_re, Data.Gaussian.Basic.zero_im,
        Data.Gaussian.Basic.one_re, Data.Gaussian.Basic.one_im] <;> ring1
  rewrite [numerator]
  rfl

/-- The same supplied original quotient derivative reads `(2t,0)`. -/
private theorem tangent_readback (time : Rational) : prepared.chartTangent time = ⟨2 * time, 0⟩ := by
  change (⟨(prepared.differential.tangent time).re,
    (prepared.differential.tangent time).im⟩ : Point Rational) = _
  rewrite [prepared.differential.tangent_readback, curve_denominator]
  have numerator : (Dense.Gaussian.Derivative.derivative curve.numerator).eval
      (Data.Gaussian.Cast.Path.ofCoordinate time) = ⟨2 * time, 0⟩ := by
    change ((0 * Data.Gaussian.Cast.Path.ofCoordinate time + 2) * Data.Gaussian.Cast.Path.ofCoordinate time + 0) = _
    apply Data.Gaussian.Basic.ext <;>
      simp only [Data.Gaussian.Cast.Path.ofCoordinate, Data.Gaussian.Basic.mul_re, Data.Gaussian.Basic.mul_im,
        Data.Gaussian.Basic.add_re, Data.Gaussian.Basic.add_im,
        Data.Gaussian.Basic.zero_re, Data.Gaussian.Basic.zero_im,
        show (2 : Canonical).re = 2 from rfl, show (2 : Canonical).im = 0 from rfl] <;> ring1
  have denominator : (Dense.Gaussian.Derivative.derivative curve.denominator).eval
      (Data.Gaussian.Cast.Path.ofCoordinate time) = 0 := by rfl
  rewrite [numerator, denominator, Data.Gaussian.Basic.mul_one,
    Data.Gaussian.Basic.mul_zero, Data.Gaussian.Basic.sub_zero]
  rewrite [show (1 : Canonical) * 1 = 1 from by decide]
  have quotient : (⟨2 * time, 0⟩ : Canonical) / 1 = ⟨2 * time, 0⟩ := by
    change (⟨2 * time, 0⟩ : Canonical) * (1 : Canonical)⁻¹ = _
    rewrite [show (1 : Canonical)⁻¹ = 1 from by decide, Data.Gaussian.Basic.mul_one]
    rfl
  exact Point.ext (congrArg Canonical.re quotient) (congrArg Canonical.im quotient)

/-- The original radial first coordinate is strictly positive on the entire rational parameter line. -/
private theorem radial_positive (time : Rational) : 0 < 1 + time * time := by
  have square := Order.Arithmetic.sq_nonneg_direct time
  rewrite [show time ^ 2 = time * time by ring1] at square
  exact Order.Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1) square

/-- The retained actual squaring Jacobian determinant reads its positive radial factor. -/
private theorem determinant (time : Rational) :
    mapExpressions.determinant.eval (Point.environment (prepared.chartPoint time)) =
      4 * (1 + time * time) * (1 + time * time) := by
  rewrite [point_readback]
  change RationalFunction.eval (Point.environment (⟨1 + time * time, 0⟩ : Point Rational))
    (RationalFunction.ofPolynomial (Sparse.ofTerms
      [⟨.cons 2 (.cons 0 .nil), 4⟩, ⟨.cons 0 (.cons 2 .nil), 4⟩])) = _
  rewrite [RationalFunction.eval_ofPolynomial, Sparse.eval_ofTerms]
  change 4 * ((1 + time * time)^2 * ((0 : Rational)^0 * 1)) +
    (4 * ((1 + time * time)^0 * (0^2 * 1)) + 0) = _
  ring1

/-- Original map domains and the genuine positive Jacobian admit every point of the same curve. -/
private theorem map_admission (time : Rational) : mapExpressions.Admitted (prepared.chartPoint time) := by
  refine ⟨⟨RationalFunction.defined_ofPolynomial _ _, RationalFunction.defined_ofPolynomial _ _⟩, ?_⟩
  rewrite [determinant]
  exact (Order.Arithmetic.mul_pos_direct
    (Order.Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 4) (radial_positive time))
    (radial_positive time)).ne'

/-- Read the actual retained squaring point/Jacobian/inverse banks along the original prepared curve. -/
private def mapData (time : Rational) := RationalMap.Differential.ofPoint mapExpressions
  (prepared.chartPoint time) (map_admission time)

/-- The same original map cache reads the squared radial image. -/
private theorem image_readback (time : Rational) : (mapData time).image = ⟨(1 + time * time)^2, 0⟩ := by
  rewrite [(mapData time).image_eq, point_readback]
  apply Point.ext
  · change map.x.eval (Point.environment (⟨1 + time * time, 0⟩ : Point Rational)) = _
    dsimp only [map]
    rewrite [RationalFunction.eval_ofPolynomial, Sparse.eval_sub, Sparse.eval_pow, Sparse.eval_pow,
      Sparse.eval_atom, Sparse.eval_atom, Point.environment_zero, Point.environment_one]
    ring1
  · change map.y.eval (Point.environment (⟨1 + time * time, 0⟩ : Point Rational)) = _
    dsimp only [map]
    rewrite [RationalFunction.eval_ofPolynomial, Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_constant,
      Sparse.eval_atom, Sparse.eval_atom, Point.environment_zero, Point.environment_one]
    ring1

/-- The actual original target coefficient reads its polynomial everywhere. -/
private theorem coefficient_value (point : Point Rational) :
    metric.xx.eval (Point.environment point) = 1 + point.x ^ 2 + point.y ^ 2 := by
  dsimp only [metric]
  rewrite [RationalFunction.eval_ofPolynomial, Sparse.eval_add, Sparse.eval_add,
    Sparse.eval_constant, Sparse.eval_pow, Sparse.eval_pow, Sparse.eval_atom, Sparse.eval_atom,
    Point.environment_zero, Point.environment_one]
  ring1

/-- The original conformal coefficient is positive everywhere and retains its polynomial domain. -/
private theorem metric_admission (point : Point Rational) : metric.Admitted point := by
  apply Field.Conformal.admitted
  · exact RationalFunction.defined_ofPolynomial _ _
  · change 0 < metric.xx.eval (Point.environment point)
    rewrite [coefficient_value]
    have first := Order.Arithmetic.add_pos_of_pos_of_nonneg_direct
      (by decide : (0 : Rational) < 1) (Order.Arithmetic.sq_nonneg_direct point.x)
    exact Order.Arithmetic.add_pos_of_pos_of_nonneg_direct first
      (Order.Arithmetic.sq_nonneg_direct point.y)

/-- Original target admission constructs original source admission through the same genuine Jacobian. -/
private theorem source_admission (time : Rational) : pullback.source.Admitted (prepared.chartPoint time) :=
  pullback.source_admitted (mapData time) (metric_admission _)

/-- Actual original target metric caches retain their source curve and original image. -/
private def targetData (time : Rational) := Field.Differential.ofPoint
  targetPartials (mapData time).image (metric_admission _)

/-- Actual original source metric caches retain their nonconstant original pullback field. -/
private def sourceData (time : Rational) := Field.Differential.ofPoint
  sourcePartials (prepared.chartPoint time) (source_admission time)

/-- Construct the original target Levi–Civita connection from those same varying metric banks. -/
private def targetConnection (time : Rational) := Connection.ofDifferential (targetData time)

/-- Construct the original source Levi–Civita connection from those same varying metric banks. -/
private def sourceConnection (time : Rational) := Connection.ofDifferential (sourceData time)

/-- The original target point producer retains exactly the already cached original partial bank. -/
private theorem target_retained (time : Rational) : (targetData time).expressions = targetPartials := rfl

/-- The original source point producer retains exactly the already cached original partial bank. -/
private theorem source_retained (time : Rational) : (sourceData time).expressions = sourcePartials := rfl

/-- Differentiate the original target connection with its same original expression bank. -/
private def targetDerivative (time : Rational) :
    Connection.Differential (partials := targetPartials) targetExpressions
      (targetData time) (target_retained time) (targetConnection time) :=
  Connection.Differential.ofConnection (partials := targetPartials) targetExpressions
    (targetData time) (target_retained time) (targetConnection time)

/-- Differentiate the original source connection with its same original expression bank. -/
private def sourceDerivative (time : Rational) :
    Connection.Differential (partials := sourcePartials) sourceExpressions
      (sourceData time) (source_retained time) (sourceConnection time) :=
  Connection.Differential.ofConnection (partials := sourcePartials) sourceExpressions
    (sourceData time) (source_retained time) (sourceConnection time)

/-- Retain the original target density's actual coordinate frame at the actual source-curve image. -/
private def frame (time : Rational) := target_factor.frame (targetData time)

/-- The original chart has positive orientation along the whole original curve. -/
private theorem orientation (time : Rational) : 0 < (1 : Rational) * (mapData time).factor := by
  rewrite [(mapData time).factor_original, determinant, Fraction.Field.one_mul]
  exact Order.Arithmetic.mul_pos_direct
    (Order.Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 4) (radial_positive time))
    (radial_positive time)

/-- The original target coefficient has no transverse variation on the radial axis. -/
private theorem target_transverse_zero (x : Rational) :
    (metric.xx.derivative 1).eval (Point.environment (⟨x, 0⟩ : Point Rational)) = 0 := by
  change ((RationalFunction.ofPolynomial (Sparse.ofTerms
    [⟨.cons 0 (.cons 0 .nil), 1⟩, ⟨.cons 2 (.cons 0 .nil), 1⟩,
      ⟨.cons 0 (.cons 2 .nil), 1⟩])).derivative 1).eval _ = 0
  rewrite [RationalFunction.derivative_eval_ofPolynomial, Sparse.eval_partial_ofTerms]
  change (1 * 0 : Rational) * (x^0 * (0^0 * 1)) +
    ((1 * 0) * (x^2 * (0^0 * 1)) + ((1 * 2) * (x^0 * (0^1 * 1)) + 0)) = 0
  ring1

/-- The original source coefficient has no transverse variation on that same radial axis. -/
private theorem source_transverse_zero (x : Rational) :
    (sourceCoefficient.derivative 1).eval (Point.environment (⟨x, 0⟩ : Point Rational)) = 0 := by
  dsimp only [sourceCoefficient]
  rewrite [RationalFunction.derivative_eval_ofPolynomial, Sparse.eval_partial_ofTerms]
  change (4 * 0 : Rational) * (x^2 * (0^0 * 1)) + ((4 * 2) * (x^0 * (0^1 * 1)) +
    ((4 * 0) * (x^6 * (0^0 * 1)) + ((12 * 2) * (x^4 * (0^1 * 1)) +
      ((12 * 4) * (x^2 * (0^3 * 1)) + ((4 * 6) * (x^0 * (0^5 * 1)) + 0))))) = 0
  ring1

/-- The original target scaled first form vanishes by its genuine conformal connection formula. -/
private theorem target_first_zero (time : Rational) :
    (targetScaled.forms.get 0).eval (Point.environment (mapData time).image) = 0 := by
  rewrite [targetScaled.forms_eval (differential := targetDerivative time) 0,
    Connection.Conformal.forms (coefficient := metric.xx) (targetDerivative time) 0]
  change _ * (-Connection.Conformal.slope metric.xx (mapData time).image 1) = 0
  dsimp only [Connection.Conformal.slope]
  have zero : (metric.xx.derivative 1).eval (Point.environment (mapData time).image) = 0 :=
    (congrArg (fun point => (metric.xx.derivative 1).eval (Point.environment point))
      (image_readback time)).trans (target_transverse_zero _)
  simp only [zero, Fraction.Field.div_eq_mul_inv_direct, -eq_self, -iff_self]
  ring1

/-- The original source scaled first form vanishes using the actual pullback coefficient and derivative bank. -/
private theorem source_first_zero (time : Rational) :
    (sourceScaled.forms.get 0).eval (Point.environment (prepared.chartPoint time)) = 0 := by
  rewrite [sourceScaled.forms_eval (differential := sourceDerivative time) 0,
    Connection.Conformal.forms (coefficient := sourceCoefficient) (sourceDerivative time) 0]
  change _ * (-Connection.Conformal.slope sourceCoefficient (prepared.chartPoint time) 1) = 0
  dsimp only [Connection.Conformal.slope]
  have zero : (sourceCoefficient.derivative 1).eval (Point.environment (prepared.chartPoint time)) = 0 :=
    (congrArg (fun point => (sourceCoefficient.derivative 1).eval (Point.environment point))
      (point_readback time)).trans (source_transverse_zero _)
  simp only [zero, Fraction.Field.div_eq_mul_inv_direct, -eq_self, -iff_self]
  ring1

/-- The same original Jacobian sends radial tangents to radial target tangents. -/
private theorem jacobian_transverse_zero (time : Rational) : (mapData time).jacobian.c = 0 := by
  rewrite [(mapData time).jacobian_eq, point_readback]
  change ((RationalFunction.ofPolynomial (Sparse.ofTerms [⟨.cons 0 (.cons 1 .nil), 2⟩])).eval
    (Point.environment (⟨1 + time * time, 0⟩ : Point Rational))) = 0
  rewrite [RationalFunction.eval_ofPolynomial, Sparse.eval_ofTerms]
  change 2 * ((1 + time * time)^0 * ((0 : Rational)^1 * 1)) + 0 = 0
  ring1

/-- The physical original source contraction vanishes along the genuine varying radial curve. -/
private theorem source_value_zero (time : Rational) :
    Plane.RationalForm.value sourceScaled.forms
      (prepared.chartPoint time) (prepared.chartTangent time) = 0 := by
  dsimp only [Plane.RationalForm.value]
  rewrite [tangent_readback, source_first_zero]
  ring1

/-- The actual target pullback contracts its same genuine Jacobian and original source tangent. -/
private theorem target_value_zero (time : Rational) :
    Plane.RationalForm.value targetScaled.forms (mapData time).image
      (Point.Vector.transform (mapData time).jacobian (prepared.chartTangent time)) = 0 := by
  dsimp only [Plane.RationalForm.value, Point.Vector.transform]
  rewrite [tangent_readback, target_first_zero, jacobian_transverse_zero]
  ring1

/-- The genuine original chart law derives the zero correction from the two independently computed contractions. -/
private theorem correction_value_zero (time : Rational) :
    Plane.RationalForm.value change.forms
      (prepared.chartPoint time) (prepared.chartTangent time) = 0 := by
  have physical := FrameChange.forms_pullback_value (sourceFactor := source_factor)
    (mapData time) pullback (targetDerivative time)
    (sourceDerivative time) (frame time) targetScaled sourceScaled change 1 rfl (orientation time)
    (prepared.chartTangent time)
  rewrite [source_value_zero, target_value_zero] at physical
  calc
    _ = 1 * (0 + Plane.RationalForm.value change.forms
        (prepared.chartPoint time) (prepared.chartTangent time)) := by ring1
    _ = 0 := physical.symm

/-- Cache one exact zero polynomial for the three actual physical source programs. -/
private def polynomial := Ascending.Gaussian.Basic.constant (0 : Canonical)

/-- Construct the source program from its original exact polynomial singleton cells. -/
private def sourceProgram := RefinementProgram.exactPolynomial 0 1 polynomial

/-- Construct the target program from its original exact polynomial singleton cells. -/
private def targetProgram := RefinementProgram.exactPolynomial 0 1 polynomial

/-- Construct the correction program from its original exact polynomial singleton cells. -/
private def correctionProgram := RefinementProgram.exactPolynomial 0 1 polynomial

/-- Retain the actual signed target occurrence by original integrand scaling. -/
private def oppositeProgram := targetProgram.scale (-1)

/-- Whole-cell original exact polynomial residuals construct the zero physical admission. -/
private theorem zero_admission : sourceProgram.Admits (fun _ => (0 : Canonical)) := by
  apply (RefinementProgram.Admits.exactPolynomial 0 1 polynomial).congr
  intro time _ _
  dsimp only [polynomial]
  rewrite [Ascending.Gaussian.Evaluation.eval_constant, Data.Gaussian.Basic.mul_zero]
  rfl

/-- The genuine source contraction supplies its complete original-cell admission. -/
private theorem source_admission_physical : sourceProgram.Admits (fun time =>
    (⟨Plane.RationalForm.value sourceScaled.forms
      (prepared.chartPoint time) (prepared.chartTangent time), 0⟩ : Canonical)) :=
  zero_admission.congr (fun time _ _ => by rewrite [source_value_zero]; rfl)

/-- The genuine Jacobian target contraction supplies its complete original-cell admission. -/
private theorem target_admission_physical : targetProgram.Admits (fun time =>
    (⟨1 * Plane.RationalForm.value targetScaled.forms (mapData time).image
      (Point.Vector.transform (mapData time).jacobian (prepared.chartTangent time)), 0⟩ : Canonical)) :=
  zero_admission.congr (fun time _ _ => by rewrite [target_value_zero]; rfl)

/-- The correction derived from the actual chart law supplies its complete original-cell admission. -/
private theorem correction_admission_physical : correctionProgram.Admits (fun time =>
    (⟨1 * Plane.RationalForm.value change.forms
      (prepared.chartPoint time) (prepared.chartTangent time), 0⟩ : Canonical)) :=
  zero_admission.congr (fun time _ _ => by rewrite [correction_value_zero]; rfl)

/-- A genuine interior original cell reading pays the physical source coefficient, not only its endpoints. -/
example : ∃ cell, (sourceProgram.model 3).cells = [cell] ∧
    Data.Gaussian.Norm.Basic.normSq
      (cell.displacement * Ascending.Gaussian.Evaluation.eval cell.polynomial ⟨1 / 2, 0⟩ -
        (⟨Plane.RationalForm.value sourceScaled.forms
          (prepared.chartPoint (1 / 2)) (prepared.chartTangent (1 / 2)), 0⟩ : Canonical)) ≤
      cell.weightedAllowance := by
  obtain ⟨cell, original, paid⟩ := source_admission_physical 3
  exact ⟨cell, original, paid (1 / 2) (by decide) (by decide)⟩

/-- The original prepared non-affine curve and both varying chart banks derive the genuine signed source output law. -/
private def sewn : Equivalence.NamedEquivalent
    (CoherentNamed.add sourceProgram.output oppositeProgram.output).name correctionProgram.output.name :=
  FrameChange.Source.prepared_sewn_output_equivalent (sourceFactor := source_factor)
    prepared map_admission mapData pullback targetDerivative
    sourceDerivative frame targetScaled sourceScaled change 1 rfl orientation
    (fun time _ _ => by rewrite [curve_denominator]; decide)
    sourceProgram targetProgram correctionProgram oppositeProgram rfl
    source_admission_physical target_admission_physical correction_admission_physical

/-- Two ordered occurrences read the same retained source and signed target programs. -/
private def occurrence (side : Fin 2) : RefinementProgram :=
  if side.val = 0 then sourceProgram else oppositeProgram

/-- Original finite source-bank assembly consumes the derived physical local comparison with its actual multiplicity. -/
example : Equivalence.NamedEquivalent
    (RefinementProgram.outputSum [sourceProgram, oppositeProgram, sourceProgram, oppositeProgram]).name
    (CoherentNamed.add correctionProgram.output
      (CoherentNamed.add correctionProgram.output (CoherentNamed.Coherence.exact 0))).name :=
  RefinementProgram.outputSum_pairs occurrence (fun _ => correctionProgram.output) [(0, 1), (0, 1)] (by
    intro pair member
    have same : pair = (0, 1) := by
      cases member with
      | head => rfl
      | tail _ member =>
          cases member with
          | head => rfl
          | tail _ member => cases member
    cases same
    exact sewn)

/-- The original target point cache reads its actual nonconstant radial coefficient. -/
private theorem target_form_value (time : Rational) :
    (targetData time).form.matrix.a = 1 + ((1 + time * time)^2)^2 := by
  have cache := congrArg (fun form : Gram Rational => form.matrix.a) (targetData time).form_eq
  change (targetData time).form.matrix.a = metric.xx.eval (Point.environment (mapData time).image) at cache
  exact cache.trans ((coefficient_value _).trans
    ((congrArg (fun point : Point Rational => 1 + point.x^2 + point.y^2) (image_readback time)).trans
      (by ring1)))

/-- The original source density law reads the actual nonconstant source coefficient on that same curve. -/
private theorem source_form_value (time : Rational) :
    (sourceData time).form.matrix.a =
      4 * (1 + time * time) * (1 + time * time) * (1 + ((1 + time * time)^2)^2) := by
  have cache := congrArg (fun form : Gram Rational => form.matrix.a) (sourceData time).form_eq
  change (sourceData time).form.matrix.a = pullback.source.xx.eval
    (Point.environment (prepared.chartPoint time)) at cache
  have density := Field.DeterminantFactor.density_pullback (mapData time) pullback target_factor source_factor
    (metric_admission _) (source_admission time) 1 rfl (orientation time)
  have targetCache := congrArg (fun form : Gram Rational => form.matrix.a) (targetData time).form_eq
  change (targetData time).form.matrix.a = metric.xx.eval (Point.environment (mapData time).image) at targetCache
  rewrite [← targetCache, target_form_value, (mapData time).factor_original, determinant] at density
  exact cache.trans (density.trans (by ring1))

/-- The actual varying target metric reads two and seventeen along the same retained curve. -/
example : (targetData 0).form.matrix.a = 2 ∧ (targetData 1).form.matrix.a = 17 := by
  constructor
  all_goals rewrite [target_form_value]; decide

/-- The actual varying pullback metric reads eight and two hundred seventy-two on that curve. -/
example : (sourceData 0).form.matrix.a = 8 ∧ (sourceData 1).form.matrix.a = 272 := by
  constructor
  · have scalar : (4 : Rational) * (1 + 0 * 0) * (1 + 0 * 0) *
        (1 + ((1 + 0 * 0)^2)^2) = 8 := by decide
    exact Eq.trans (source_form_value 0) scalar
  · have scalar : (4 : Rational) * (1 + 1 * 1) * (1 + 1 * 1) *
        (1 + ((1 + 1 * 1)^2)^2) = 272 := by ring1
    exact Eq.trans (source_form_value 1) scalar

/-- The genuine original chart density law holds along the complete prepared curve with the same positive factor. -/
example (time : Rational) : pullback.source.xx.eval (Point.environment (prepared.chartPoint time)) =
    1 * (mapData time).factor * metric.xx.eval (Point.environment (mapData time).image) :=
  Field.DeterminantFactor.density_pullback (mapData time) pullback target_factor source_factor
    (metric_admission _) (source_admission time) 1 rfl (orientation time)

/-- The actual retained curve tangent changes along its original parameter interval. -/
example : prepared.chartTangent 0 = ⟨0, 0⟩ ∧ prepared.chartTangent 1 = ⟨2, 0⟩ := by
  constructor <;> rewrite [tangent_readback] <;> decide

namespace Shifted

/-- The original affine polynomial shifts the actual source curve parameter from `0..1` to `1..2`. -/
private def shift : Dense.Basic.DensePolynomial Canonical := ⟨[1, 1]⟩

/-- The same original parameter polynomial reads its actual shifted coordinate. -/
private theorem shift_eval (time : Rational) : shift.eval (Data.Gaussian.Cast.Path.ofCoordinate time) =
    Data.Gaussian.Cast.Path.ofCoordinate (time + 1) := by
  change (0 * Data.Gaussian.Cast.Path.ofCoordinate time + 1) *
    Data.Gaussian.Cast.Path.ofCoordinate time + 1 = _
  apply Data.Gaussian.Basic.ext <;>
    simp only [Data.Gaussian.Cast.Path.ofCoordinate, Data.Gaussian.Basic.mul_re, Data.Gaussian.Basic.mul_im,
      Data.Gaussian.Basic.add_re, Data.Gaussian.Basic.add_im, Data.Gaussian.Basic.zero_re,
      Data.Gaussian.Basic.zero_im, Data.Gaussian.Basic.one_re, Data.Gaussian.Basic.one_im] <;> ring1

/-- The original affine parameter polynomial has its genuine derivative one. -/
private theorem shift_derivative (time : Rational) :
    (Dense.Gaussian.Derivative.derivative shift).eval (Data.Gaussian.Cast.Path.ofCoordinate time) = 1 := by
  change (0 * Data.Gaussian.Cast.Path.ofCoordinate time + 1 : Canonical) = 1
  rewrite [Data.Gaussian.Basic.zero_mul, Data.Gaussian.Basic.zero_add]
  rfl

/-- Retain the actually precomposed original non-affine curve and both of its original substituted tables. -/
private def curve := Radial.curve.precompose shift

/-- Retain the shifted original curve's genuine quotient derivative and its own unit-interval edge. -/
private def prepared := RationalCurve.Turning.Prepared.ofCurve curve 0 1

/-- The shifted original curve retains the original denominator one throughout its actual unit interval. -/
private theorem curve_denominator (time : Rational) : curve.denominatorAt time = 1 :=
  (Radial.curve.denominatorAt_precompose shift time (time + 1) (shift_eval time)).trans
    (Radial.curve_denominator (time + 1))

/-- Actual curve precomposition reads the same original curve at the genuine shifted parameter. -/
private theorem point_original (time : Rational) :
    prepared.chartPoint time = Radial.prepared.chartPoint (time + 1) :=
  congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational))
    (Radial.curve.point_precompose shift time (time + 1) (shift_eval time))

/-- The shifted original curve has its actual radial coordinate throughout its unit parameter. -/
private theorem point_readback (time : Rational) :
    prepared.chartPoint time = ⟨1 + (time + 1) * (time + 1), 0⟩ :=
  (point_original time).trans (Radial.point_readback (time + 1))

/-- The original quotient-rule chain law supplies the actual shifted tangent with Jacobian one. -/
private theorem tangent_original (time : Rational) :
    prepared.chartTangent time = Radial.prepared.chartTangent (time + 1) := by
  have actual := Radial.prepared.differential.tangent_precompose shift prepared.differential
    time (time + 1) (shift_eval time) (by rewrite [Radial.curve_denominator]; decide)
  rewrite [shift_derivative, Data.Gaussian.Basic.mul_one] at actual
  exact congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational)) actual

/-- The same original shifted quotient tangent reads its actual nonconstant radial speed. -/
private theorem tangent_readback (time : Rational) : prepared.chartTangent time = ⟨2 * (time + 1), 0⟩ :=
  (tangent_original time).trans (Radial.tangent_readback (time + 1))

/-- Read the original conjugate-squaring chart without constructing a replacement map. -/
private abbrev map := Reversed.map

/-- Adopt the same original reversed coordinate and Jacobian expression bank. -/
private abbrev expressions := Reversed.expressions

/-- Retain the same original reversed pullback owner and all its original source coefficient tables. -/
private abbrev pullback := Reversed.pullback

/-- The original reversed Jacobian determinant has its genuine negative radial reading. -/
private theorem determinant (time : Rational) :
    expressions.determinant.eval (Point.environment (prepared.chartPoint time)) =
      -4 * (1 + (time + 1) * (time + 1)) * (1 + (time + 1) * (time + 1)) := by
  rewrite [point_readback]
  change RationalFunction.eval (Point.environment (⟨1 + (time + 1) * (time + 1), 0⟩ : Point Rational))
    (RationalFunction.ofPolynomial (Sparse.ofTerms
      [⟨.cons 2 (.cons 0 .nil), -4⟩, ⟨.cons 0 (.cons 2 .nil), -4⟩])) = _
  rewrite [RationalFunction.eval_ofPolynomial, Sparse.eval_ofTerms]
  change -4 * ((1 + (time + 1) * (time + 1))^2 * ((0 : Rational)^0 * 1)) +
    (-4 * ((1 + (time + 1) * (time + 1))^0 * (0^2 * 1)) + 0) = _
  ring1

/-- The actual minus-one orientation makes that original negative determinant strictly positive. -/
private theorem determinant_oriented (time : Rational) :
    0 < (-1 : Rational) * expressions.determinant.eval (Point.environment (prepared.chartPoint time)) := by
  rewrite [determinant]
  have positive := Order.Arithmetic.mul_pos_direct
    (Order.Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 4) (radial_positive (time + 1)))
    (radial_positive (time + 1))
  have value : (-1 : Rational) * (-4 * (1 + (time + 1) * (time + 1)) *
      (1 + (time + 1) * (time + 1))) =
      4 * (1 + (time + 1) * (time + 1)) * (1 + (time + 1) * (time + 1)) := by ring1
  rewrite [value]
  exact positive

/-- The original reversed chart denominators and actual nonzero Jacobian admit the entire shifted curve. -/
private theorem map_admission (time : Rational) : expressions.Admitted (prepared.chartPoint time) := by
  refine ⟨⟨RationalFunction.defined_ofPolynomial _ _, RationalFunction.defined_neg _ _
    (RationalFunction.defined_ofPolynomial _ _)⟩, ?_⟩
  intro zero
  have positive := determinant_oriented time
  rewrite [zero, Fraction.Field.mul_zero_direct] at positive
  exact (lt_irrefl (0 : Rational)) positive

/-- Retain the original reversed chart's actual point, Jacobian and inverse caches on the shifted curve. -/
private def mapData (time : Rational) := RationalMap.Differential.ofPoint expressions
  (prepared.chartPoint time) (map_admission time)

/-- The same original reversed cache reads the actual squared radial target point. -/
private theorem image_readback (time : Rational) :
    (mapData time).image = ⟨(1 + (time + 1) * (time + 1))^2, 0⟩ := by
  rewrite [(mapData time).image_eq, point_readback]
  apply Point.ext
  · change Reversed.map.x.eval (Point.environment (⟨1 + (time + 1) * (time + 1), 0⟩ : Point Rational)) = _
    dsimp only [Reversed.map, ScaledMetricPullback.map]
    rewrite [RationalFunction.eval_ofPolynomial, Sparse.eval_sub, Sparse.eval_pow, Sparse.eval_pow,
      Sparse.eval_atom, Sparse.eval_atom, Point.environment_zero, Point.environment_one]
    ring1
  · change Reversed.map.y.eval (Point.environment (⟨1 + (time + 1) * (time + 1), 0⟩ : Point Rational)) = _
    dsimp only [Reversed.map, ScaledMetricPullback.map]
    rewrite [RationalFunction.eval_neg, RationalFunction.eval_ofPolynomial, Sparse.eval_mul,
      Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_atom, Sparse.eval_atom,
      Point.environment_zero, Point.environment_one]
    ring1

/-- The actual positive oriented factor comes from the same original reversed numeric cache. -/
private theorem orientation (time : Rational) : 0 < (-1 : Rational) * (mapData time).factor := by
  rewrite [(mapData time).factor_original]
  exact determinant_oriented time

/-- The original reversed metric source is admitted using its actual shifted image and invertible Jacobian. -/
private theorem source_admission (time : Rational) : pullback.source.Admitted (prepared.chartPoint time) :=
  pullback.source_admitted (mapData time) (metric_admission _)

/-- Cache the original reversed source metric's own partial expressions outside point producers. -/
private def sourcePartials := Field.Expressions.ofMetric pullback.source

/-- Retain the source connection expression bank constructed from those same reversed source partials. -/
private def sourceExpressions := Connection.Expressions.ofPartials sourcePartials

/-- Retain the corresponding actual source curvature-expression bank. -/
private def sourceCurvature := Curvature.Expressions.ofConnection sourceExpressions

/-- Construct the shifted reversed source's scaled forms from its original factor certificate. -/
private def sourceScaled := Connection.Scaled.ofCurvature sourceCurvature Reversed.factor.factorization

/-- Cache the original reversed frame coordinates and genuine coordinate partials for this same target scaled bank. -/
private def change := FrameChange.ofPullback targetScaled pullback

/-- Construct original target numeric caches using the already retained common target partial bank. -/
private def targetData (time : Rational) := Field.Differential.ofPoint targetPartials
  (mapData time).image (metric_admission _)

/-- Construct original reversed source numeric caches from its own retained partial bank. -/
private def sourceData (time : Rational) := Field.Differential.ofPoint sourcePartials
  (prepared.chartPoint time) (source_admission time)

/-- Target point caches preserve their original supplied partial-bank identity. -/
private theorem target_retained (time : Rational) : (targetData time).expressions = targetPartials := rfl

/-- Reversed source point caches preserve their own supplied partial-bank identity. -/
private theorem source_retained (time : Rational) : (sourceData time).expressions = sourcePartials := rfl

/-- Retain the actual target Levi–Civita connection at the shifted reversed image. -/
private def targetConnection (time : Rational) := Connection.ofDifferential (targetData time)

/-- Retain the actual source Levi–Civita connection at the shifted reversed source point. -/
private def sourceConnection (time : Rational) := Connection.ofDifferential (sourceData time)

/-- Differentiate the target connection with its original supplied point/partial/expression banks. -/
private def targetDerivative (time : Rational) :
    Connection.Differential (partials := targetPartials) targetExpressions
      (targetData time) (target_retained time) (targetConnection time) :=
  Connection.Differential.ofConnection targetExpressions (targetData time)
    (target_retained time) (targetConnection time)

/-- Differentiate the reversed source connection with its own original supplied banks. -/
private def sourceDerivative (time : Rational) :
    Connection.Differential (partials := sourcePartials) sourceExpressions
      (sourceData time) (source_retained time) (sourceConnection time) :=
  Connection.Differential.ofConnection sourceExpressions (sourceData time)
    (source_retained time) (sourceConnection time)

/-- Read the original target determinant factor's same numeric frame at each shifted reversed image. -/
private def frame (time : Rational) := target_factor.frame (targetData time)

/-- The retained target scaled first coefficient vanishes by its actual conformal transverse derivative. -/
private theorem target_first_zero (time : Rational) :
    (targetScaled.forms.get 0).eval (Point.environment (mapData time).image) = 0 := by
  rewrite [targetScaled.forms_eval (differential := targetDerivative time) 0,
    Connection.Conformal.forms (coefficient := metric.xx) (targetDerivative time) 0]
  change _ * (-Connection.Conformal.slope metric.xx (mapData time).image 1) = 0
  dsimp only [Connection.Conformal.slope]
  have zero : (metric.xx.derivative 1).eval (Point.environment (mapData time).image) = 0 :=
    (congrArg (fun point => (metric.xx.derivative 1).eval (Point.environment point))
      (image_readback time)).trans (target_transverse_zero _)
  simp only [zero, Fraction.Field.div_eq_mul_inv_direct, -eq_self, -iff_self]
  ring1

/-- The retained reversed source first coefficient uses its actual source-metric transverse derivative. -/
private theorem source_first_zero (time : Rational) :
    (sourceScaled.forms.get 0).eval (Point.environment (prepared.chartPoint time)) = 0 := by
  rewrite [sourceScaled.forms_eval (differential := sourceDerivative time) 0,
    Connection.Conformal.forms (coefficient := sourceCoefficient) (sourceDerivative time) 0]
  change _ * (-Connection.Conformal.slope sourceCoefficient (prepared.chartPoint time) 1) = 0
  dsimp only [Connection.Conformal.slope]
  have zero : (sourceCoefficient.derivative 1).eval (Point.environment (prepared.chartPoint time)) = 0 :=
    (congrArg (fun point => (sourceCoefficient.derivative 1).eval (Point.environment point))
      (point_readback time)).trans (source_transverse_zero _)
  simp only [zero, Fraction.Field.div_eq_mul_inv_direct, -eq_self, -iff_self]
  ring1

/-- The actual reversed Jacobian still maps the genuine radial tangent into the target radial line. -/
private theorem jacobian_transverse_zero (time : Rational) : (mapData time).jacobian.c = 0 := by
  rewrite [(mapData time).jacobian_eq, point_readback]
  change ((RationalFunction.ofPolynomial (Sparse.ofTerms [⟨.cons 0 (.cons 1 .nil), -2⟩])).eval
    (Point.environment (⟨1 + (time + 1) * (time + 1), 0⟩ : Point Rational))) = 0
  rewrite [RationalFunction.eval_ofPolynomial, Sparse.eval_ofTerms]
  change -2 * ((1 + (time + 1) * (time + 1))^0 * ((0 : Rational)^1 * 1)) + 0 = 0
  ring1

/-- The actual reversed source contraction vanishes on the genuinely shifted curve. -/
private theorem source_value_zero (time : Rational) :
    Plane.RationalForm.value sourceScaled.forms (prepared.chartPoint time) (prepared.chartTangent time) = 0 := by
  dsimp only [Plane.RationalForm.value]
  rewrite [tangent_readback, source_first_zero]
  ring1

/-- The actual reversed target pullback contraction vanishes using its genuine Jacobian. -/
private theorem target_value_zero (time : Rational) :
    Plane.RationalForm.value targetScaled.forms (mapData time).image
      (Point.Vector.transform (mapData time).jacobian (prepared.chartTangent time)) = 0 := by
  dsimp only [Plane.RationalForm.value, Point.Vector.transform]
  rewrite [tangent_readback, target_first_zero, jacobian_transverse_zero]
  ring1

/-- The genuine reversed chart law derives the frame correction, including its actual orientation sign. -/
private theorem correction_value_zero (time : Rational) :
    Plane.RationalForm.value change.forms (prepared.chartPoint time) (prepared.chartTangent time) = 0 := by
  have actual := FrameChange.forms_pullback_value (sourceFactor := Reversed.factor)
    (mapData time) pullback (targetDerivative time)
    (sourceDerivative time) (frame time) targetScaled sourceScaled change (-1) (by decide) (orientation time)
    (prepared.chartTangent time)
  rewrite [source_value_zero, target_value_zero] at actual
  have cancel := congrArg (fun value : Rational => -value) actual
  calc
    _ = -((-1) * (0 + Plane.RationalForm.value change.forms
        (prepared.chartPoint time) (prepared.chartTangent time))) := by ring1
    _ = -0 := cancel.symm
    _ = 0 := by decide

/-- Construct whole-cell source admission from the same original exact singleton source program. -/
private theorem source_admission_physical : sourceProgram.Admits (fun time =>
    (⟨Plane.RationalForm.value sourceScaled.forms
      (prepared.chartPoint time) (prepared.chartTangent time), 0⟩ : Canonical)) :=
  zero_admission.congr (fun time _ _ => by rewrite [source_value_zero]; rfl)

/-- Construct whole-cell admission of the actual oriented target coefficient using the retained exact program. -/
private theorem target_admission_physical : targetProgram.Admits (fun time =>
    (⟨(-1) * Plane.RationalForm.value targetScaled.forms (mapData time).image
      (Point.Vector.transform (mapData time).jacobian (prepared.chartTangent time)), 0⟩ : Canonical)) :=
  zero_admission.congr (fun time _ _ => by rewrite [target_value_zero]; rfl)

/-- Construct whole-cell admission of the actual oriented correction derived from the original reversed chart law. -/
private theorem correction_admission_physical : correctionProgram.Admits (fun time =>
    (⟨(-1) * Plane.RationalForm.value change.forms
      (prepared.chartPoint time) (prepared.chartTangent time), 0⟩ : Canonical)) :=
  zero_admission.congr (fun time _ _ => by rewrite [correction_value_zero]; rfl)

/-- The actual shifted target metric retains its genuine varying coefficient at the same original image. -/
private theorem target_form_value (time : Rational) :
    (targetData time).form.matrix.a = 1 + ((1 + (time + 1) * (time + 1))^2)^2 := by
  have cache := congrArg (fun form : Gram Rational => form.matrix.a) (targetData time).form_eq
  change (targetData time).form.matrix.a = metric.xx.eval (Point.environment (mapData time).image) at cache
  exact cache.trans ((coefficient_value _).trans
    ((congrArg (fun point : Point Rational => 1 + point.x^2 + point.y^2) (image_readback time)).trans
      (by ring1)))

/-- The original shifted curve stays in its genuine original `1..2` parameter window on the entire unit cell. -/
private theorem original_window (time : Rational) (start : 0 ≤ time) (finish : time ≤ 1) :
    1 ≤ time + 1 ∧ time + 1 ≤ 2 := by
  constructor
  · have lower := Order.Arithmetic.add_le_add_direct start (le_refl (1 : Rational))
    exact (show (1 : Rational) = 0 + 1 from by decide) ▸ lower
  · have upper := Order.Arithmetic.add_le_add_direct finish (le_refl (1 : Rational))
    exact upper

/-- The reversed chart has nonconstant actual target coefficients along its distinct shifted curve. -/
example : (targetData 0).form.matrix.a = 17 ∧ (targetData 1).form.matrix.a = 626 := by
  constructor <;> rewrite [target_form_value] <;> ring1

/-- The reversed Jacobian genuinely varies while keeping its actual negative orientation on this shifted curve. -/
example : (mapData 0).factor = -16 ∧ (mapData 1).factor = -100 := by
  constructor
  all_goals rewrite [(mapData _).factor_original, determinant]; ring1

end Shifted

namespace Family

/-- The two genuine chart occurrences retain the same original varying target metric. -/
private def metrics (_ : Bool) := metric

/-- Each original chart is selected without rebuilding its coordinate owner. -/
private def maps : Bool → RationalMap
  | false => ScaledMetricPullback.map
  | true => Reversed.map

/-- Select the original positive or reversed coordinate/partial expression bank. -/
private def expressions : ∀ index, RationalMap.Expressions (maps index)
  | false => mapExpressions
  | true => Reversed.expressions

/-- Retain two distinct original curves: the original interval and its genuine shifted polynomial substitution. -/
private def curves : Bool → RationalCurve
  | false => Radial.curve
  | true => Shifted.curve

/-- Read each original prepared derivative and edge cache at its own actual curve index. -/
private def preparations : ∀ index, RationalCurve.Turning.Prepared (curves index) 0 1
  | false => Radial.prepared
  | true => Shifted.prepared

/-- The original admitted chart domains retain the exact prepared point at every parameter. -/
private theorem mapAdmissions (index : Bool) (time : Rational) :
    (expressions index).Admitted ((preparations index).chartPoint time) := by
  cases index
  · exact Radial.map_admission time
  · exact Shifted.map_admission time

/-- Select each supplied original map differential rather than reconstructing numeric caches. -/
private def mapDatas : ∀ index time,
    RationalMap.Differential (expressions index) ((preparations index).chartPoint time) (mapAdmissions index time)
  | false, time => Radial.mapData time
  | true, time => Shifted.mapData time

/-- Each chart retains its own original pullback and actual source metric coefficient owner. -/
private def pullbacks : ∀ index, Field.Pullback (metrics index) (expressions index)
  | false => ScaledMetricPullback.pullback
  | true => Reversed.pullback

/-- The shared target metric is genuinely admitted at each chart's actual original image. -/
private theorem targetAdmissions (index : Bool) (time : Rational) :
    (metrics index).Admitted (mapDatas index time).image := metric_admission _

/-- Each distinct original source metric is admitted at its own original prepared point. -/
private theorem sourceAdmissions (index : Bool) (time : Rational) :
    (pullbacks index).source.Admitted ((preparations index).chartPoint time) := by
  cases index
  · exact Radial.source_admission time
  · exact Shifted.source_admission time

/-- Target partials read the same retained original coefficient bank at both actual occurrences. -/
private def targetPartialBanks (index : Bool) : Field.Expressions (metrics index) := targetPartials

/-- Source partial banks preserve the two distinct original pullback owners. -/
private def sourcePartialBanks : ∀ index, Field.Expressions (pullbacks index).source
  | false => sourcePartials
  | true => Shifted.sourcePartials

/-- Both original target connection-expression banks use that same cached target metric derivative. -/
private def targetExpressionBanks (index : Bool) :
    Connection.Expressions (metrics index) (targetPartialBanks index) := targetExpressions

/-- The source connection-expression selectors retain their original own source partial indices. -/
private def sourceExpressionBanks : ∀ index,
    Connection.Expressions (pullbacks index).source (sourcePartialBanks index)
  | false => sourceExpressions
  | true => Shifted.sourceExpressions

/-- Select each actual target point cache from its original chart image. -/
private def targetDatas : ∀ index time,
    Field.Differential (metrics index) (mapDatas index time).image (targetAdmissions index time)
  | false, time => Radial.targetData time
  | true, time => Shifted.targetData time

/-- Select each actual source point cache from its original metric and prepared point. -/
private def sourceDatas : ∀ index time,
    Field.Differential (pullbacks index).source ((preparations index).chartPoint time) (sourceAdmissions index time)
  | false, time => Radial.sourceData time
  | true, time => Shifted.sourceData time

/-- Original target point caches retain their displayed partial banks. -/
private theorem targetRetained (index : Bool) (time : Rational) :
    (targetDatas index time).expressions = targetPartialBanks index := by cases index <;> rfl

/-- Original source point caches retain their distinct displayed partial banks. -/
private theorem sourceRetained (index : Bool) (time : Rational) :
    (sourceDatas index time).expressions = sourcePartialBanks index := by cases index <;> rfl

/-- Each target connection is read from the already supplied original point cache. -/
private def targetConnections : ∀ index time, Connection (targetDatas index time)
  | false, time => targetConnection time
  | true, time => Shifted.targetConnection time

/-- Each source connection is read from its own already supplied original point cache. -/
private def sourceConnections : ∀ index time, Connection (sourceDatas index time)
  | false, time => sourceConnection time
  | true, time => Shifted.sourceConnection time

/-- Select original target connection differentials with all original partial and point indices. -/
private def targetDerivatives : ∀ index time,
    Connection.Differential (targetExpressionBanks index) (targetDatas index time)
      (targetRetained index time) (targetConnections index time)
  | false, time => targetDerivative time
  | true, time => Shifted.targetDerivative time

/-- Select original source connection differentials with all original source banks intact. -/
private def sourceDerivatives : ∀ index time,
    Connection.Differential (sourceExpressionBanks index) (sourceDatas index time)
      (sourceRetained index time) (sourceConnections index time)
  | false, time => sourceDerivative time
  | true, time => Shifted.sourceDerivative time

/-- Target curvature-expression selection reads the same retained original target bank. -/
private def targetCurvatures (index : Bool) : Curvature.Expressions (targetExpressionBanks index) :=
  targetCurvatureExpressions

/-- Source curvature-expression selection reads its original chart-dependent source bank. -/
private def sourceCurvatures : ∀ index, Curvature.Expressions (sourceExpressionBanks index)
  | false => sourceCurvatureExpressions
  | true => Shifted.sourceCurvature

/-- Both determinant-factor parameters are the same original rational common-class parameter. -/
private def parameters (_ : Bool) : Rational := 1

/-- The two target factors retain the original common target density coefficient. -/
private def targetDensities (_ : Bool) := metric.xx

/-- Each source density belongs to that same selected original pullback metric. -/
private def sourceDensities (index : Bool) := (pullbacks index).source.xx

/-- Select the original target determinant-factor witness at both actual chart occurrences. -/
private theorem targetFactors (index : Bool) :
    Field.DeterminantFactor (metrics index) (parameters index) (targetDensities index) := target_factor

/-- Select the original source determinant factors with their distinct metric owners retained. -/
private theorem sourceFactors (index : Bool) :
    Field.DeterminantFactor (pullbacks index).source (parameters index) (sourceDensities index) := by
  cases index
  · exact source_factor
  · exact Reversed.factor

/-- The original target frames are selected with their original point and determinant-factor indices. -/
private def frames : ∀ index time,
    Gram.Frame (targetDatas index time).form ((targetFactors index).parameterMap (targetDatas index time))
      (⟨1, 0⟩ : Point Rational)
  | false, time => frame time
  | true, time => Shifted.frame time

/-- Select the original target scaled forms without rebuilding any curvature or coefficient bank. -/
private def targetScaleds (index : Bool) :
    Connection.Scaled (targetCurvatures index) (targetFactors index).factorization :=
  targetScaled

/-- Select each original source scaled form bank with its original curvature and factor certificates. -/
private def sourceScaleds : ∀ index, Connection.Scaled (sourceCurvatures index) (sourceFactors index).factorization
  | false => sourceScaled
  | true => Shifted.sourceScaled

/-- The frame-change family retains the actual distinct chart maps and cached coordinate derivatives. -/
private def changes : ∀ index, FrameChange (targetScaleds index) (pullbacks index)
  | false => change
  | true => Shifted.change

/-- The sign records actual chart orientation independently of source scaling or geometric reversal. -/
private def orientations : Bool → Rational
  | false => 1
  | true => -1

/-- Both actual chart signs square to one. -/
private theorem orientationSquares (index : Bool) : orientations index * orientations index = 1 := by
  cases index <;> decide

/-- Each actual retained Jacobian has the genuine selected orientation on its entire curve. -/
private theorem orientationPositives (index : Bool) (time : Rational) :
    0 < orientations index * (mapDatas index time).factor := by
  cases index
  · exact Radial.orientation time
  · exact Shifted.orientation time

/-- Both original prepared unit curves have their genuine denominator evidence at every source parameter. -/
private theorem curveDefined (index : Bool) (time : Rational) (_ : 0 ≤ time) (_ : time ≤ 1) :
    (curves index).denominatorAt time ≠ 0 := by
  cases index
  · change Radial.curve.denominatorAt time ≠ 0
    rewrite [Radial.curve_denominator]; decide
  · change Shifted.curve.denominatorAt time ≠ 0
    rewrite [Shifted.curve_denominator]; decide

/-- Both physical source meanings reuse the same originally stored exact singleton program. -/
private def sources (_ : Bool) := sourceProgram

/-- Both oriented target meanings reuse the original target singleton program. -/
private def targets (_ : Bool) := targetProgram

/-- Both derived correction meanings reuse the original correction singleton program. -/
private def corrections (_ : Bool) := correctionProgram

/-- The actual opposite-target program is the originally stored signed source, not a reversed path. -/
private def opposites (_ : Bool) := oppositeProgram

/-- Each source program has constructed whole-cell admission of its own actual physical form contraction. -/
private theorem sourceAdmissionsPhysical (index : Bool) : (sources index).Admits (fun time =>
    (⟨Plane.RationalForm.value (sourceScaleds index).forms
      ((preparations index).chartPoint time) ((preparations index).chartTangent time), 0⟩ : Canonical)) := by
  cases index
  · exact source_admission_physical
  · exact Shifted.source_admission_physical

/-- Each original target program genuinely admits the selected signed Jacobian pullback throughout its unit cell. -/
private theorem targetAdmissionsPhysical (index : Bool) : (targets index).Admits (fun time =>
    (⟨orientations index * Plane.RationalForm.value (targetScaleds index).forms (mapDatas index time).image
      (Point.Vector.transform (mapDatas index time).jacobian
        ((preparations index).chartTangent time)), 0⟩ : Canonical)) := by
  cases index
  · exact target_admission_physical
  · exact Shifted.target_admission_physical

/-- Each original correction program admits the actual signed frame derivative derived from its chart law. -/
private theorem correctionAdmissionsPhysical (index : Bool) : (corrections index).Admits (fun time =>
    (⟨orientations index * Plane.RationalForm.value (changes index).forms
      ((preparations index).chartPoint time) ((preparations index).chartTangent time), 0⟩ : Canonical)) := by
  cases index
  · exact correction_admission_physical
  · exact Shifted.correction_admission_physical

/-- Three ordered positions retain both distinct chart/curve occurrences and the original repeated first occurrence. -/
private def inventory : List Bool := [false, true, false]

/-- The original signed source word retains six actual program occurrences without constructing a new source. -/
private def sourceWord := RefinementProgram.Bank.word inventory sources opposites

/-- The correction bank reads the original correction program at each original ordered position. -/
private def correctionBank := inventory.map corrections

/-- The general indexed original-owner bridge derives this actual mixed-chart source word's operational sewing. -/
private def sewn : Equivalence.NamedEquivalent
    (RefinementProgram.outputSum sourceWord).name (RefinementProgram.outputSum correctionBank).name :=
  FrameChange.Source.Bank.output_sewn (sourceFactors := sourceFactors)
    preparations mapAdmissions mapDatas pullbacks targetDerivatives
    sourceDerivatives frames targetScaleds sourceScaleds changes orientations orientationSquares
    orientationPositives curveDefined inventory sources targets corrections opposites (fun _ => rfl)
    sourceAdmissionsPhysical targetAdmissionsPhysical correctionAdmissionsPhysical sourceWord correctionBank rfl rfl

/-- The actual ordered source bank preserves all six positions and the three correction occurrences. -/
example : sourceWord.length = 6 ∧ correctionBank.length = 3 := by
  constructor
  · exact RefinementProgram.Bank.word_length inventory sources opposites
  · rfl

/-- The shifted curve genuinely traverses the original parameter window `1..2` with its original quotient tangent. -/
example : (preparations true).chartPoint 0 = Radial.prepared.chartPoint 1 ∧
    (preparations true).chartPoint 1 = Radial.prepared.chartPoint 2 ∧
    (preparations true).chartTangent 0 = ⟨2, 0⟩ ∧ (preparations true).chartTangent 1 = ⟨4, 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Shifted.point_original 0
  · have atOne := Shifted.point_original 1
    exact atOne
  · exact (Shifted.tangent_readback 0).trans (by decide)
  · exact (Shifted.tangent_readback 1).trans (by decide)

/-- The two original maps really differ on a point away from the radial test curves. -/
example : (maps false).y.eval (Point.environment (⟨1, 1⟩ : Point Rational)) = 2 ∧
    (maps true).y.eval (Point.environment (⟨1, 1⟩ : Point Rational)) = -2 := by decide

/-- Each actual shifted reversed source density satisfies the genuine signed original Jacobian law. -/
example (time : Rational) : Reversed.pullback.source.xx.eval (Point.environment (Shifted.prepared.chartPoint time)) =
    (-1) * (Shifted.mapData time).factor * metric.xx.eval (Point.environment (Shifted.mapData time).image) :=
  Field.DeterminantFactor.density_pullback (Shifted.mapData time) Reversed.pullback target_factor Reversed.factor
    (metric_admission _) (Shifted.source_admission time) (-1) (by decide) (Shifted.orientation time)

end Family

end Radial

end TestPurelib.Geometry.ScaledMetricPullback
