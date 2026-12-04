module

public import Purelib.Geometry.Plane.RationalForm

import Purelib.Geometry.Plane.Metric.Connection.Pullback
import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Plane.Metric.Isometry
import Purelib.Data.Rat.Fraction.Field

public import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange
public import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Pullback
public import Purelib.Geometry.Plane.Point.RationalMap.InverseDerivatives
import Purelib.RationalFunctions.Multivariate.Identity
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Tactic.Ring

/-!
# Inverse columns of original metric frame changes

The same original map differential supplies its actual inverse Jacobian.
The original source and target density witnesses and Gram frame matrices
identify its inverse column. Inversion conjugates frame coordinates; this
is separate from the sign produced by reversing a physical traversal.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Data.Rat
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- Construct inverse-frame column expressions from the same source metric, density and retained inverse Jacobian.

These coordinates are indexed by the original source chart point. They are
the inverse-frame coordinates after pulling the opposite transition back to
that point, rather than a new coordinate chart or a replacement frame owner.
-/
@[expose] def inverseCoordinateFormula {metric : Field} {map : RationalMap}
    {expressions : RationalMap.Expressions map} (pullback : Field.Pullback metric expressions)
    (sourceDensity : RationalFunction 2) : RationalMap :=
  ⟨RationalFunction.add (RationalFunction.mul pullback.source.xx expressions.inverse.a)
      (RationalFunction.mul pullback.source.xy expressions.inverse.c),
    RationalFunction.mul sourceDensity expressions.inverse.c⟩

variable {metric : Field} {map : RationalMap} {expressions : RationalMap.Expressions map}
variable {point : Point Rational} {mapAdmitted : expressions.Admitted point}
variable (mapData : RationalMap.Differential expressions point mapAdmitted)
variable (pullback : Field.Pullback metric expressions)
variable {targetAdmitted : metric.Admitted mapData.image}
variable (targetData : Field.Differential metric mapData.image targetAdmitted)
variable {sourceAdmitted : pullback.source.Admitted point}
variable (sourceData : Field.Differential pullback.source point sourceAdmitted)
variable {targetPartials : Field.Expressions metric} {targetConnection : Expressions metric targetPartials}
variable {targetCurvature : Curvature.Expressions targetConnection}
variable {parameter : Rational} {targetDensity sourceDensity : RationalFunction 2}
variable {targetFactor : Field.DeterminantFactor metric parameter targetDensity}
variable (sourceFactor : Field.DeterminantFactor pullback.source parameter sourceDensity)
variable {targetScaled : Scaled targetCurvature targetFactor.factorization}
variable (change : FrameChange targetScaled pullback)
variable (targetFrame : Gram.Frame targetData.form (targetFactor.parameterMap targetData) (⟨1, 0⟩ : Point Rational))
variable (sourceFrame : Gram.Frame sourceData.form (sourceFactor.parameterMap sourceData) (⟨1, 0⟩ : Point Rational))

include targetAdmitted sourceAdmitted sourceFactor

/-- Actual inverse-column expressions retain the original source metric, density and inverse-Jacobian domains. -/
theorem inverse_coordinates_defined : (inverseCoordinateFormula pullback sourceDensity).Defined point := by
  have target : metric.Defined (map.eval point) := (mapData.image_eq ▸ targetAdmitted).1
  have source := pullback.source_defined point mapAdmitted.1 target
  have inverse := expressions.inverse_defined point mapAdmitted.1 mapAdmitted.2
  constructor
  · exact RationalFunction.defined_add _ _ _
      (RationalFunction.defined_mul _ _ _ source.1 inverse.1)
      (RationalFunction.defined_mul _ _ _ source.2.1 inverse.2.2.1)
  · exact RationalFunction.defined_mul _ _ _ (sourceFactor.density_defined point sourceAdmitted) inverse.2.2.1

include targetData targetFrame

/-- The original inverse Jacobian's first column has the conjugate coordinates in the original source metric frame.

The genuine metric pullback identifies the source Gram matrix, and the
positive density transformation supplies the same signed determinant.
No inverse coordinate map, replacement frame or angular equality is assumed.
-/
theorem inverse_coordinates (orientation : Rational) (orientationSquare : orientation * orientation = 1)
    (orientationPositive : 0 < orientation * mapData.factor) :
    Point.Vector.transform sourceFrame.map.matrix
        (⟨mapData.inverse.a, mapData.inverse.c⟩ : Point Rational) =
      ⟨(change.coordinates.eval point).x, -orientation * (change.coordinates.eval point).y⟩ := by
  have density := Field.DeterminantFactor.density_pullback mapData pullback targetFactor sourceFactor
    targetAdmitted sourceAdmitted orientation orientationSquare orientationPositive
  have cache := pullback.source_cache mapData targetData sourceData
  have cancel := Fraction.Field.inv_mul_cancel mapData.factor mapData.factor_ne_zero
  have determinant := mapData.factor_eq
  change mapData.factor = mapData.jacobian.a * mapData.jacobian.d -
    mapData.jacobian.b * mapData.jacobian.c at determinant
  rewrite [change.coordinates_eval mapData targetFrame,
    sourceFactor.frame_matrix sourceData sourceFrame, targetFactor.frame_matrix targetData targetFrame,
    mapData.inverse_eq]
  dsimp only [Field.DeterminantFactor.parameterMap]
  rewrite [cache]
  dsimp only [Point.Vector.transform,
    Gram.pullback, Gram.ofMatrix, Matrix.mul, Matrix.transpose, Matrix.scalarScale, Matrix.adjugate]
  rewrite [density, targetData.form.symmetric]
  apply Point.ext
  · change (_ * _ + _ * _) = _
    calc
      _ = (targetData.form.matrix.a * mapData.jacobian.a + targetData.form.matrix.b * mapData.jacobian.c) *
          (mapData.factor⁻¹ * (mapData.jacobian.a * mapData.jacobian.d -
            mapData.jacobian.b * mapData.jacobian.c)) := by ring1
      _ = _ := by
        rewrite [← determinant, cancel]
        ring1
  · change _ = -orientation * _
    calc
      _ = -orientation * (targetDensity.eval (Point.environment mapData.image) * mapData.jacobian.c) *
        (mapData.factor⁻¹ * mapData.factor) := by ring1
      _ = _ := by rewrite [cancel]; ring1

omit targetFrame targetData

/-- The retained inverse-column expressions read the same original inverse Jacobian in the supplied source frame. -/
theorem inverse_coordinates_eval : (inverseCoordinateFormula pullback sourceDensity).eval point =
    Point.Vector.transform sourceFrame.map.matrix
      (⟨mapData.inverse.a, mapData.inverse.c⟩ : Point Rational) := by
  have target : metric.Defined (map.eval point) := (mapData.image_eq ▸ targetAdmitted).1
  have source := pullback.source_defined point mapAdmitted.1 target
  have inverse := expressions.inverse_defined point mapAdmitted.1 mapAdmitted.2
  have first := congrArg Matrix.a mapData.inverse_eval
  have second := congrArg Matrix.c mapData.inverse_eval
  have xx := congrArg (fun form : Gram Rational => form.matrix.a) sourceData.form_eq
  have xy := congrArg (fun form : Gram Rational => form.matrix.b) sourceData.form_eq
  change sourceData.form.matrix.a = pullback.source.xx.eval (Point.environment point) at xx
  change sourceData.form.matrix.b = pullback.source.xy.eval (Point.environment point) at xy
  rewrite [sourceFactor.frame_matrix sourceData sourceFrame]
  dsimp only [inverseCoordinateFormula, RationalMap.eval, Point.Vector.transform,
    Field.DeterminantFactor.parameterMap]
  rewrite [RationalFunction.eval_add _ _ _
    (RationalFunction.defined_mul _ _ _ source.1 inverse.1)
    (RationalFunction.defined_mul _ _ _ source.2.1 inverse.2.2.1),
    RationalFunction.eval_mul, RationalFunction.eval_mul, RationalFunction.eval_mul]
  change (⟨pullback.source.xx.eval (Point.environment point) *
      (Matrix.RationalFunctions.eval (Point.environment point) expressions.inverse).a +
    pullback.source.xy.eval (Point.environment point) *
      (Matrix.RationalFunctions.eval (Point.environment point) expressions.inverse).c,
    sourceDensity.eval (Point.environment point) *
      (Matrix.RationalFunctions.eval (Point.environment point) expressions.inverse).c⟩ : Point Rational) = _
  rewrite [first, second, ← xx, ← xy]
  apply Point.ext <;> ring1

include targetData targetFrame

/-- The inverse transition column transports every actual physical vector between the two retained metric frames.

The original positive Jacobian, its stored inverse and both original Gram
frames supply the whole-vector identity. The target first metric coefficient
is the clearing factor. Physical traversal reversal, endpoint incidence,
source outputs and winding are not hypotheses of this pointwise law.
-/
theorem inverse_coordinates_product (oriented : 0 < mapData.factor) (vector : Point Rational) :
    (⟨((inverseCoordinateFormula pullback sourceDensity).eval point).x,
      ((inverseCoordinateFormula pullback sourceDensity).eval point).y⟩ : Pair Rational parameter) *
      ⟨(transform targetFrame.map.matrix vector).x, (transform targetFrame.map.matrix vector).y⟩ =
    Pair.scale targetData.form.matrix.a
      ⟨(transform sourceFrame.map.matrix (transform mapData.inverse vector)).x,
        (transform sourceFrame.map.matrix (transform mapData.inverse vector)).y⟩ := by
  let originalIsometry := pullback.isometryOfCaches mapData targetData sourceData oriented
  let inverseMap : Matrix.Invertible Rational := ⟨mapData.inverse, fun zero =>
    mapData.invertible.inverse.determinantNonzero
      ((congrArg Matrix.determinant mapData.inverse_original.symm).trans zero)⟩
  have inverseOriginal : inverseMap = mapData.invertible.inverse :=
    Matrix.Invertible.eq_of_matrix_eq mapData.inverse_original
  let inverseIsometry : Gram.Isometry targetData.form sourceData.form inverseMap :=
    originalIsometry.inverse inverseMap inverseOriginal
  have positive : 0 < (1 : Rational) * mapData.factor := by
    rewrite [Fraction.Field.one_mul]
    exact oriented
  have density := Field.DeterminantFactor.density_pullback mapData pullback targetFactor sourceFactor
    targetAdmitted sourceAdmitted 1 rfl positive
  have parameterTransport : (targetFactor.parameterMap targetData).factor =
      (sourceFactor.parameterMap sourceData).factor * inverseIsometry.factor := by
    change targetDensity.eval (Point.environment mapData.image) =
      sourceDensity.eval (Point.environment point) * originalIsometry.factor⁻¹
    rewrite [pullback.isometryOfCaches_factor mapData targetData sourceData oriented]
    have cancel := Fraction.Field.mul_inv_cancel mapData.factor mapData.factor_ne_zero
    rewrite [density]
    calc
      _ = targetDensity.eval (Point.environment mapData.image) * (mapData.factor * mapData.factor⁻¹) := by
        rewrite [cancel]
        exact (Fraction.Field.mul_one_direct _).symm
      _ = _ := by
        rewrite [Fraction.Field.one_mul, Fraction.Field.mul_comm mapData.factor
          (targetDensity.eval (Point.environment mapData.image))]
        exact (Fraction.Field.mul_assoc _ _ _).symm
  have actual := targetFrame.isometry_product sourceFrame inverseIsometry parameterTransport vector
  have first : transform inverseMap.matrix (⟨1, 0⟩ : Point Rational) =
      (⟨mapData.inverse.a, mapData.inverse.c⟩ : Point Rational) := by
    change transform mapData.inverse (⟨1, 0⟩ : Point Rational) = _
    apply Point.ext <;> dsimp only [transform] <;>
      rewrite [Fraction.Field.mul_one_direct, Fraction.Field.mul_zero_direct,
        Fraction.Field.add_comm _ 0, Fraction.Field.zero_add] <;> rfl
  have column := inverse_coordinates_eval (mapData := mapData) (pullback := pullback)
    (sourceFactor := sourceFactor) (sourceData := sourceData) (sourceFrame := sourceFrame)
    (targetAdmitted := targetAdmitted)
  have wholeColumn := column.trans (congrArg (transform sourceFrame.map.matrix) first.symm)
  exact Eq.ndrec (motive := fun initial : Point Rational =>
    (⟨initial.x, initial.y⟩ : Pair Rational parameter) *
        ⟨(transform targetFrame.map.matrix vector).x, (transform targetFrame.map.matrix vector).y⟩ =
      Pair.scale targetData.form.matrix.a
        ⟨(transform sourceFrame.map.matrix (transform mapData.inverse vector)).x,
          (transform sourceFrame.map.matrix (transform mapData.inverse vector)).y⟩)
    actual wholeColumn.symm

/-- Genuine finite coefficient identities differentiate inverse-frame coordinates and reverse the angular form.

The two certificates compare the actual inverse-column expression tables
with the original coordinate and conjugate-coordinate tables. The original
first-bank equations and rational quotient rules derive their partials;
no angular, winding, period or source-output equality is an input.
-/
theorem inverse_forms_eval (inverseFirst : RationalMap.FirstDerivatives)
    (inverseFirst_eq : RationalMap.FirstDerivatives.Equations
      (inverseCoordinateFormula pullback sourceDensity) inverseFirst)
    (orientation : Rational) (orientationSquare : orientation * orientation = 1)
    (firstIdentity : (inverseCoordinateFormula pullback sourceDensity).x.Identity change.coordinates.x)
    (secondIdentity : (inverseCoordinateFormula pullback sourceDensity).y.Identity
      (RationalFunction.neg (RationalFunction.mul (RationalFunction.constant orientation) change.coordinates.y)))
    (direction : Fin 2) :
    (formOfFirst (inverseCoordinateFormula pullback sourceDensity) inverseFirst
      (normFormula parameter (inverseCoordinateFormula pullback sourceDensity)) direction).eval
        (Point.environment point) = -orientation * (change.forms.get direction).eval (Point.environment point) := by
  have inverseDefined := inverse_coordinates_defined (mapData := mapData) (pullback := pullback)
    (sourceFactor := sourceFactor) (targetAdmitted := targetAdmitted) (sourceAdmitted := sourceAdmitted)
  have forwardDefined := change.coordinates_defined (factor := targetFactor) mapData targetAdmitted
  have conjugateDefined : (RationalFunction.neg (RationalFunction.mul
      (RationalFunction.constant orientation) change.coordinates.y)).Defined (Point.environment point) :=
    RationalFunction.defined_neg _ _
      (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _) forwardDefined.2)
  have first := firstIdentity.eval (Point.environment point) inverseDefined.1 forwardDefined.1
  have second := secondIdentity.eval (Point.environment point) inverseDefined.2 conjugateDefined
  rewrite [RationalFunction.eval_neg, RationalFunction.eval_mul, RationalFunction.eval_constant] at second
  have firstDerivative := firstIdentity.derivative_eval direction (Point.environment point)
    inverseDefined.1 forwardDefined.1
  have secondDerivative := secondIdentity.derivative_eval direction (Point.environment point)
    inverseDefined.2 conjugateDefined
  rewrite [RationalFunction.derivative_eval_neg, RationalFunction.derivative_eval_mul _ _ _ _
    (RationalFunction.defined_constant _ _) forwardDefined.2, RationalFunction.derivative_eval_constant,
    RationalFunction.eval_constant] at secondDerivative
  have normDefined : (normFormula parameter (inverseCoordinateFormula pullback sourceDensity)).Defined
      (Point.environment point) :=
    RationalFunction.defined_add _ _ _
      (RationalFunction.defined_mul _ _ _ inverseDefined.1 inverseDefined.1)
      (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _)
        (RationalFunction.defined_mul _ _ _ inverseDefined.2 inverseDefined.2))
  have normReading : (normFormula parameter (inverseCoordinateFormula pullback sourceDensity)).eval
      (Point.environment point) = change.norm.eval (Point.environment point) := by
    dsimp only [normFormula]
    rewrite [RationalFunction.eval_add _ _ _
      (RationalFunction.defined_mul _ _ _ inverseDefined.1 inverseDefined.1)
      (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _)
        (RationalFunction.defined_mul _ _ _ inverseDefined.2 inverseDefined.2)),
      RationalFunction.eval_mul, RationalFunction.eval_mul, RationalFunction.eval_constant, RationalFunction.eval_mul,
      first, second, change.norm_value (factor := targetFactor) mapData (targetAdmitted := targetAdmitted)]
    change _ = change.coordinates.x.eval _ * change.coordinates.x.eval _ +
      parameter * change.coordinates.y.eval _ * change.coordinates.y.eval _
    calc
      _ = change.coordinates.x.eval _ * change.coordinates.x.eval _ +
        parameter * (orientation * orientation) * change.coordinates.y.eval _ * change.coordinates.y.eval _ := by ring1
      _ = _ := by rewrite [orientationSquare]; ring1
  have inverseNormNonzero : (normFormula parameter (inverseCoordinateFormula pullback sourceDensity)).eval
      (Point.environment point) ≠ 0 := normReading ▸ (change.norm_positive mapData targetFrame).ne'
  dsimp only [formOfFirst]
  rewrite [RationalFunction.eval_div _ _ _ normDefined inverseNormNonzero,
    RationalFunction.eval_sub _ _ _
      (RationalFunction.defined_mul _ _ _ inverseDefined.1
        (RationalMap.FirstDerivatives.defined inverseFirst inverseFirst_eq _ inverseDefined direction 1))
      (RationalFunction.defined_mul _ _ _ inverseDefined.2
        (RationalMap.FirstDerivatives.defined inverseFirst inverseFirst_eq _ inverseDefined direction 0)),
    RationalFunction.eval_mul, RationalFunction.eval_mul, inverseFirst_eq direction 0,
    inverseFirst_eq direction 1, Point.environment_zero, Point.environment_one,
    firstDerivative, secondDerivative, first, second, normReading, change.forms_eval mapData targetFrame direction,
    change.partials.first_eq direction 0, change.partials.first_eq direction 1,
    Point.environment_zero, Point.environment_one]
  dsimp only [RationalMap.eval]
  rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  ring1

omit targetData targetFrame

/-- Differentiate the actual inverse-frame column using its original metric and inverse-Jacobian derivative caches.

The original quotient inverse derivative table is a supplied retained owner.
The product rule consumes that same table, the original source metric first
bank and its density derivative; no column-variation premise is assumed.
-/
theorem inverse_coordinates_derivative
    {inverse : RationalMap.InverseDerivatives expressions} (values : inverse.Values mapData) (direction : Fin 2) :
    (⟨((inverseCoordinateFormula pullback sourceDensity).x.derivative direction).eval (Point.environment point),
      ((inverseCoordinateFormula pullback sourceDensity).y.derivative direction).eval (Point.environment point)⟩ :
        Point Rational) =
      ⟨(sourceData.first.get direction).a * mapData.inverse.a +
          sourceData.form.matrix.a * (values.partials.get direction).a +
          (sourceData.first.get direction).b * mapData.inverse.c +
          sourceData.form.matrix.b * (values.partials.get direction).c,
        (sourceDensity.derivative direction).eval (Point.environment point) * mapData.inverse.c +
          sourceDensity.eval (Point.environment point) * (values.partials.get direction).c⟩ := by
  have target : metric.Defined (map.eval point) := (mapData.image_eq ▸ targetAdmitted).1
  have source := pullback.source_defined point mapAdmitted.1 target
  have inverseDefined := expressions.inverse_defined point mapAdmitted.1 mapAdmitted.2
  have first : expressions.inverse.a.eval (Point.environment point) = mapData.inverse.a :=
    congrArg Matrix.a mapData.inverse_eval
  have second : expressions.inverse.c.eval (Point.environment point) = mapData.inverse.c :=
    congrArg Matrix.c mapData.inverse_eval
  have firstDerivative : (expressions.inverse.a.derivative direction).eval (Point.environment point) =
      (values.partials.get direction).a := (congrArg Matrix.a (values.original direction)).symm
  have secondDerivative : (expressions.inverse.c.derivative direction).eval (Point.environment point) =
      (values.partials.get direction).c := (congrArg Matrix.c (values.original direction)).symm
  rewrite [sourceData.form_eq, sourceData.first_original direction]
  change (⟨_, _⟩ : Point Rational) =
    ⟨(pullback.source.xx.derivative direction).eval (Point.environment point) * mapData.inverse.a +
        pullback.source.xx.eval (Point.environment point) * (values.partials.get direction).a +
        (pullback.source.xy.derivative direction).eval (Point.environment point) * mapData.inverse.c +
        pullback.source.xy.eval (Point.environment point) * (values.partials.get direction).c,
      _⟩
  dsimp only [inverseCoordinateFormula]
  rewrite [RationalFunction.derivative_eval_add _ _ _ _
    (RationalFunction.defined_mul _ _ _ source.1 inverseDefined.1)
    (RationalFunction.defined_mul _ _ _ source.2.1 inverseDefined.2.2.1),
    RationalFunction.derivative_eval_mul _ _ _ _ source.1 inverseDefined.1,
    RationalFunction.derivative_eval_mul _ _ _ _ source.2.1 inverseDefined.2.2.1,
    RationalFunction.derivative_eval_mul _ _ _ _ (sourceFactor.density_defined point sourceAdmitted)
      inverseDefined.2.2.1, first, second, firstDerivative, secondDerivative]
  apply Point.ext
  · change (_ + _) + (_ + _) = ((_ + _) + _) + _
    ring1
  · rfl

section InverseVariation

omit targetAdmitted sourceAdmitted sourceFactor

/-- Genuine inverse-product variation cancels the same differentiated pulled Gram column. -/
private theorem inverseMetricVariation (form first jacobian variation inverse inverseFirst : Matrix Rational)
    (inverseOriginal : Matrix.mul jacobian inverse = Matrix.identity)
    (inverseVariation : Matrix.add (Matrix.mul jacobian inverseFirst)
      (Matrix.mul variation inverse) = ⟨0, 0, 0, 0⟩) :
    Matrix.add
      (Matrix.mul
        (Matrix.add (Matrix.mul variation.transpose (Matrix.mul form jacobian))
          (Matrix.mul jacobian.transpose (Matrix.add (Matrix.mul first jacobian) (Matrix.mul form variation))))
        inverse)
      (Matrix.mul (Matrix.mul jacobian.transpose (Matrix.mul form jacobian)) inverseFirst) =
      Matrix.add (Matrix.mul variation.transpose form) (Matrix.mul jacobian.transpose first) := by
  calc
    _ = Matrix.add
        (Matrix.mul (Matrix.add (Matrix.mul variation.transpose form) (Matrix.mul jacobian.transpose first))
          (Matrix.mul jacobian inverse))
        (Matrix.mul (Matrix.mul jacobian.transpose form)
          (Matrix.add (Matrix.mul jacobian inverseFirst) (Matrix.mul variation inverse))) := by
      apply Matrix.ext <;> dsimp only [Matrix.mul, Matrix.add, Matrix.transpose] <;> ring1
    _ = _ := by
      rewrite [inverseOriginal, inverseVariation, Matrix.mul_identity]
      apply Matrix.ext <;> dsimp only [Matrix.mul, Matrix.add] <;> ring1

/-- The genuine source density partial transports through the retained nonzero signed Jacobian and trace equation. -/
private theorem inverseDensityVariation (orientation determinant determinantFirst target targetFirst source sourceFirst
    targetTrace sourceTrace : Rational)
    (sourceOriginal : source = orientation * determinant * target)
    (sourceDerivative : sourceFirst = source * sourceTrace)
    (targetDerivative : targetFirst = target * targetTrace)
    (traceOriginal : determinant * sourceTrace = determinantFirst + determinant * targetTrace) :
    sourceFirst = orientation * (determinantFirst * target + determinant * targetFirst) := by
  calc
    _ = orientation * target * (determinant * sourceTrace) := by
      rewrite [sourceDerivative, sourceOriginal]
      ring1
    _ = _ := by rewrite [traceOriginal, targetDerivative]; ring1

/-- The retained inverse-column lower derivative has the opposite signed forward density derivative. -/
private theorem inverseLowerVariation (orientation determinant determinantFirst target targetFirst source sourceFirst
    lower lowerFirst inverseLower inverseLowerFirst : Rational)
    (determinantNonzero : determinant ≠ 0)
    (sourceOriginal : source = orientation * determinant * target)
    (sourceDerivative : sourceFirst = orientation * (determinantFirst * target + determinant * targetFirst))
    (inverseOriginal : inverseLower * determinant = -lower)
    (inverseDerivative : inverseLowerFirst * determinant + inverseLower * determinantFirst = -lowerFirst) :
    sourceFirst * inverseLower + source * inverseLowerFirst =
      -orientation * (targetFirst * lower + target * lowerFirst) := by
  apply Fraction.Field.mul_right_cancel_of_ne determinantNonzero
  calc
    _ = orientation * targetFirst * determinant * (inverseLower * determinant) +
        orientation * target * determinant *
          (inverseLowerFirst * determinant + inverseLower * determinantFirst) := by
      rewrite [sourceOriginal, sourceDerivative]
      ring1
    _ = _ := by rewrite [inverseOriginal, inverseDerivative]; ring1

/-- The actual reciprocal-adjugate partial satisfies its cleared lower-column product derivative. -/
private theorem inverseLowerProductDerivative (factor derivative lower lowerFirst : Rational) (nonzero : factor ≠ 0) :
    ((-derivative / (factor * factor)) * (-lower) + factor⁻¹ * (-lowerFirst)) * factor +
      (factor⁻¹ * (-lower)) * derivative = -lowerFirst := by
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  calc
    _ = ((-derivative / (factor * factor)) * (factor * factor)) * (-lower) +
        (factor⁻¹ * factor) * (-lowerFirst) * factor +
        (factor⁻¹ * factor) * (-lower) * derivative := by ring1
    _ = _ := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ (Fraction.Field.mul_ne_zero_direct nonzero nonzero),
        Fraction.Field.inv_mul_cancel _ nonzero]
      ring1

/-- The genuine inverse product transports the first differentiated symmetric pulled column with its original order. -/
private theorem inverseUpperVariation (form first jacobian variation inverse inverseFirst : Matrix Rational)
    (formSymmetric : form.c = form.b) (firstSymmetric : first.c = first.b)
    (inverseOriginal : Matrix.mul jacobian inverse = Matrix.identity)
    (inverseVariation : Matrix.add (Matrix.mul jacobian inverseFirst)
      (Matrix.mul variation inverse) = ⟨0, 0, 0, 0⟩) :
    let pulled := Matrix.mul jacobian.transpose (Matrix.mul form jacobian)
    let pulledFirst := Matrix.add (Matrix.mul variation.transpose (Matrix.mul form jacobian))
      (Matrix.mul jacobian.transpose (Matrix.add (Matrix.mul first jacobian) (Matrix.mul form variation)))
    pulledFirst.a * inverse.a + pulled.a * inverseFirst.a +
      pulledFirst.b * inverse.c + pulled.b * inverseFirst.c =
      first.a * jacobian.a + form.a * variation.a + (first.b * jacobian.c + form.b * variation.c) := by
  have actual := congrArg Matrix.a
    (inverseMetricVariation form first jacobian variation inverse inverseFirst inverseOriginal inverseVariation)
  calc
    _ = (Matrix.add
        (Matrix.mul
          (Matrix.add (Matrix.mul variation.transpose (Matrix.mul form jacobian))
            (Matrix.mul jacobian.transpose (Matrix.add (Matrix.mul first jacobian) (Matrix.mul form variation))))
          inverse)
        (Matrix.mul (Matrix.mul jacobian.transpose (Matrix.mul form jacobian)) inverseFirst)).a := by
      dsimp only [Matrix.mul, Matrix.add, Matrix.transpose]
      ring1
    _ = (Matrix.add (Matrix.mul variation.transpose form) (Matrix.mul jacobian.transpose first)).a := actual
    _ = _ := by
      dsimp only [Matrix.mul, Matrix.add, Matrix.transpose]
      rewrite [formSymmetric, firstSymmetric]
      ring1

section LocalInverse

include targetAdmitted sourceAdmitted

variable {localTargetFactor : Field.DeterminantFactor.Factorization metric parameter targetDensity}
variable {localSourceFactor : Field.DeterminantFactor.Factorization pullback.source parameter sourceDensity}
variable {localTargetScaled : Scaled targetCurvature localTargetFactor}
variable (localChange : FrameChange localTargetScaled pullback)
variable (targetDefined : targetDensity.Defined (Point.environment mapData.image))
variable (sourceDefined : sourceDensity.Defined (Point.environment point))
variable (targetPositive : 0 < targetDensity.eval (Point.environment mapData.image))
variable (sourcePositive : 0 < sourceDensity.eval (Point.environment point))
variable (targetParameter : Purelib.Algebra.Quadratic.Pair.ParameterMap Rational
  targetData.form.determinant parameter)
variable (targetParameterOriginal : targetParameter.factor = targetDensity.eval (Point.environment mapData.image))
variable (localTargetFrame : Gram.Frame targetData.form targetParameter (⟨1, 0⟩ : Point Rational))
variable {targetRetained : targetData.expressions = targetPartials}
variable {targetLeviCivita : Connection targetData}
variable (targetDifferential : Differential targetConnection targetData targetRetained targetLeviCivita)
variable {sourcePartials : Field.Expressions pullback.source}
variable {sourceExpressions : Expressions pullback.source sourcePartials}
variable {sourceRetained : sourceData.expressions = sourcePartials}
variable {sourceLeviCivita : Connection sourceData}
variable (sourceDifferential : Differential sourceExpressions sourceData sourceRetained sourceLeviCivita)

include targetData localSourceFactor targetDefined sourceDefined targetPositive sourcePositive targetDifferential
  sourceDifferential localTargetFrame targetParameterOriginal in
/-- Genuine source and target traces differentiate the same signed density pullback at the original point. -/
private theorem inverseDensityDerivativeOfMaps
    (orientation : Rational) (orientationSquare : orientation * orientation = 1)
    (orientationPositive : 0 < orientation * mapData.factor) (direction : Fin 2) :
    (sourceDensity.derivative direction).eval (Point.environment point) =
      orientation * ((expressions.determinant.derivative direction).eval (Point.environment point) *
        targetDensity.eval (Point.environment mapData.image) +
          mapData.factor * (localChange.density.derivative direction).eval (Point.environment point)) := by
  have original := Field.DeterminantFactor.density_pullback_of_positive mapData pullback localTargetFactor
    localSourceFactor targetAdmitted sourceAdmitted targetDefined sourceDefined targetPositive sourcePositive
    orientation orientationSquare orientationPositive
  have sourceFirst := Scaled.density_derivative localSourceFactor sourceData sourceLeviCivita sourceDefined direction
  rewrite [← sourceDifferential.forms_eq direction] at sourceFirst
  have targetFirst := localChange.density_derivative_eval_of_map mapData targetDefined targetParameter
    targetParameterOriginal localTargetFrame targetLeviCivita direction
  rewrite [localTargetFrame.first_axis_matrix, targetParameterOriginal] at targetFirst
  dsimp only [Connection.composedForm, Matrix.trace, Matrix.add, Matrix.scalarScale] at targetFirst
  have trace := Connection.trace_pullback mapData pullback targetDifferential sourceDifferential direction
  have targetTrace : (localChange.density.derivative direction).eval (Point.environment point) =
      targetDensity.eval (Point.environment mapData.image) *
        ((mapData.coordinateDerivative direction).x * (targetDifferential.forms.get 0).trace +
          (mapData.coordinateDerivative direction).y * (targetDifferential.forms.get 1).trace) := by
    rewrite [targetDifferential.forms_eq 0, targetDifferential.forms_eq 1]
    exact targetFirst.trans (by dsimp only [Matrix.trace]; ring1)
  exact inverseDensityVariation _ _ _ _ _ _ _ _ _ original sourceFirst targetTrace trace

include sourceDefined in
/-- Read the original inverse-coordinate first bank from its source density domain and retained derivatives. -/
private theorem inverseCoordinatesDerivativeOfDefined
    {inverse : RationalMap.InverseDerivatives expressions} (values : inverse.Values mapData) (direction : Fin 2) :
    (⟨((inverseCoordinateFormula pullback sourceDensity).x.derivative direction).eval (Point.environment point),
      ((inverseCoordinateFormula pullback sourceDensity).y.derivative direction).eval (Point.environment point)⟩ :
        Point Rational) =
      ⟨(sourceData.first.get direction).a * mapData.inverse.a +
          sourceData.form.matrix.a * (values.partials.get direction).a +
          (sourceData.first.get direction).b * mapData.inverse.c +
          sourceData.form.matrix.b * (values.partials.get direction).c,
        (sourceDensity.derivative direction).eval (Point.environment point) * mapData.inverse.c +
          sourceDensity.eval (Point.environment point) * (values.partials.get direction).c⟩ := by
  have target : metric.Defined (map.eval point) := (mapData.image_eq ▸ targetAdmitted).1
  have source := pullback.source_defined point mapAdmitted.1 target
  have inverseDefined := expressions.inverse_defined point mapAdmitted.1 mapAdmitted.2
  have first : expressions.inverse.a.eval (Point.environment point) = mapData.inverse.a :=
    congrArg Matrix.a mapData.inverse_eval
  have second : expressions.inverse.c.eval (Point.environment point) = mapData.inverse.c :=
    congrArg Matrix.c mapData.inverse_eval
  have firstDerivative : (expressions.inverse.a.derivative direction).eval (Point.environment point) =
      (values.partials.get direction).a := (congrArg Matrix.a (values.original direction)).symm
  have secondDerivative : (expressions.inverse.c.derivative direction).eval (Point.environment point) =
      (values.partials.get direction).c := (congrArg Matrix.c (values.original direction)).symm
  rewrite [sourceData.form_eq, sourceData.first_original direction]
  change (⟨_, _⟩ : Point Rational) =
    ⟨(pullback.source.xx.derivative direction).eval (Point.environment point) * mapData.inverse.a +
        pullback.source.xx.eval (Point.environment point) * (values.partials.get direction).a +
        (pullback.source.xy.derivative direction).eval (Point.environment point) * mapData.inverse.c +
        pullback.source.xy.eval (Point.environment point) * (values.partials.get direction).c,
      _⟩
  dsimp only [inverseCoordinateFormula]
  rewrite [RationalFunction.derivative_eval_add _ _ _ _
    (RationalFunction.defined_mul _ _ _ source.1 inverseDefined.1)
    (RationalFunction.defined_mul _ _ _ source.2.1 inverseDefined.2.2.1),
    RationalFunction.derivative_eval_mul _ _ _ _ source.1 inverseDefined.1,
    RationalFunction.derivative_eval_mul _ _ _ _ source.2.1 inverseDefined.2.2.1,
    RationalFunction.derivative_eval_mul _ _ _ _ sourceDefined inverseDefined.2.2.1,
    first, second, firstDerivative, secondDerivative]
  apply Point.ext
  · change (_ + _) + (_ + _) = ((_ + _) + _) + _
    ring1
  · rfl

include targetData targetDefined in
omit sourceAdmitted in
/-- Read the same forward coordinate partial from its retained metric, map and density first banks. -/
private theorem forwardCoordinatesFirst (direction : Fin 2) :
    (⟨((localChange.partials.first.get direction).get 0).eval (Point.environment point),
      ((localChange.partials.first.get direction).get 1).eval (Point.environment point)⟩ : Point Rational) =
      let first := targetData.firstVariation (mapData.coordinateDerivative direction)
      ⟨first.a * mapData.jacobian.a + targetData.form.matrix.a * (mapData.derivatives.get direction).a +
        (first.b * mapData.jacobian.c + targetData.form.matrix.b * (mapData.derivatives.get direction).c),
        (localChange.density.derivative direction).eval (Point.environment point) * mapData.jacobian.c +
          targetDensity.eval (Point.environment mapData.image) * (mapData.derivatives.get direction).c⟩ := by
  have actual := localChange.coordinates_first_eval_of_domains mapAdmitted.1
    (mapData.image_eq ▸ targetAdmitted.1) (localChange.density_defined_of_defined mapData targetDefined) direction
  have form : pullback.composed.coefficientMatrix point = targetData.form.matrix :=
    congrArg Gram.matrix (pullback.composed_cache mapData targetData)
  rewrite [form, pullback.composed_first mapData targetData direction, ← mapData.jacobian_eq,
    ← mapData.derivatives_eq direction, localChange.density_eval_of_defined mapData targetDefined] at actual
  exact actual

include targetData localSourceFactor targetDefined sourceDefined targetPositive sourcePositive targetDifferential
  sourceDifferential localTargetFrame targetParameterOriginal in
/-- The same original inverse coordinate first bank is the signed conjugate of the genuine forward first bank.

Actual pulled metric variation and the derivative of the inverse-Jacobian
product derive the first component. The source density partial follows
from the two retained connection traces; no coordinate identity is assumed.
-/
private theorem inverseCoordinatesFirstOfMaps
    {inverse : RationalMap.InverseDerivatives expressions} (values : inverse.Values mapData)
    (orientation : Rational) (orientationSquare : orientation * orientation = 1)
    (orientationPositive : 0 < orientation * mapData.factor) (direction : Fin 2) :
    (⟨((inverseCoordinateFormula pullback sourceDensity).x.derivative direction).eval (Point.environment point),
      ((inverseCoordinateFormula pullback sourceDensity).y.derivative direction).eval (Point.environment point)⟩ :
        Point Rational) =
      ⟨((localChange.partials.first.get direction).get 0).eval (Point.environment point),
        -orientation * ((localChange.partials.first.get direction).get 1).eval (Point.environment point)⟩ := by
  have actual := inverseCoordinatesDerivativeOfDefined (targetAdmitted := targetAdmitted)
    mapData pullback sourceData sourceDefined values direction
  have forward := forwardCoordinatesFirst mapData pullback targetData localChange targetDefined direction
  have firstSymmetric : (targetData.firstVariation (mapData.coordinateDerivative direction)).c =
      (targetData.firstVariation (mapData.coordinateDerivative direction)).b := by
    dsimp only [Field.Differential.firstVariation, Matrix.scalarScale, Matrix.add]
    rewrite [targetData.first_symmetric 0, targetData.first_symmetric 1]
    rfl
  have density := Field.DeterminantFactor.density_pullback_of_positive mapData pullback localTargetFactor
    localSourceFactor targetAdmitted sourceAdmitted targetDefined sourceDefined targetPositive sourcePositive
    orientation orientationSquare orientationPositive
  have densityFirst := inverseDensityDerivativeOfMaps (localSourceFactor := localSourceFactor)
    mapData pullback targetData sourceData localChange
    targetDefined sourceDefined targetPositive sourcePositive targetParameter targetParameterOriginal localTargetFrame
    targetDifferential sourceDifferential orientation orientationSquare orientationPositive direction
  have inverseLower : mapData.inverse.c * mapData.factor = -mapData.jacobian.c := by
    rewrite [mapData.inverse_eq]
    dsimp only [Matrix.scalarScale, Matrix.adjugate]
    exact (show mapData.factor⁻¹ * (-mapData.jacobian.c) * mapData.factor =
      (mapData.factor⁻¹ * mapData.factor) * (-mapData.jacobian.c) by ring1).trans
        (by rewrite [Fraction.Field.inv_mul_cancel _ mapData.factor_ne_zero]; ring1)
  have inverseLowerFirst : (values.partials.get direction).c * mapData.factor +
      mapData.inverse.c * (expressions.determinant.derivative direction).eval (Point.environment point) =
        -(mapData.derivatives.get direction).c := by
    rewrite [values.formula, mapData.inverse_eq]
    exact inverseLowerProductDerivative _ _ _ _ mapData.factor_ne_zero
  have lower := inverseLowerVariation orientation mapData.factor
    ((expressions.determinant.derivative direction).eval (Point.environment point))
    (targetDensity.eval (Point.environment mapData.image))
    ((localChange.density.derivative direction).eval (Point.environment point))
    (sourceDensity.eval (Point.environment point))
    ((sourceDensity.derivative direction).eval (Point.environment point))
    mapData.jacobian.c (mapData.derivatives.get direction).c mapData.inverse.c (values.partials.get direction).c
    mapData.factor_ne_zero density densityFirst inverseLower inverseLowerFirst
  apply actual.trans
  apply Point.ext
  · have original := congrArg Point.x forward
    change ((localChange.partials.first.get direction).get 0).eval (Point.environment point) = _ at original
    change _ = ((localChange.partials.first.get direction).get 0).eval _
    rewrite [original]
    rewrite [pullback.source_cache mapData targetData sourceData,
      pullback.source_first mapData targetData sourceData direction]
    change _ = (targetData.firstVariation (mapData.coordinateDerivative direction)).a * mapData.jacobian.a +
      targetData.form.matrix.a * (mapData.derivatives.get direction).a +
      ((targetData.firstVariation (mapData.coordinateDerivative direction)).b * mapData.jacobian.c +
        targetData.form.matrix.b * (mapData.derivatives.get direction).c)
    exact inverseUpperVariation targetData.form.matrix
      (targetData.firstVariation (mapData.coordinateDerivative direction)) mapData.jacobian
      (mapData.derivatives.get direction) mapData.inverse (values.partials.get direction)
      targetData.form.symmetric firstSymmetric mapData.mul_inverse (values.mul_inverse_derivative direction)

  · have original := congrArg Point.y forward
    change ((localChange.partials.first.get direction).get 1).eval (Point.environment point) = _ at original
    change _ = -orientation * ((localChange.partials.first.get direction).get 1).eval _
    rewrite [original]
    exact lower

include sourceDefined in
omit sourceAdmitted in
/-- The actual source density domain defines the retained inverse-coordinate expression. -/
private theorem inverseCoordinatesDefinedOfMaps : (inverseCoordinateFormula pullback sourceDensity).Defined point := by
  have target : metric.Defined (map.eval point) := (mapData.image_eq ▸ targetAdmitted).1
  have source := pullback.source_defined point mapAdmitted.1 target
  have inverse := expressions.inverse_defined point mapAdmitted.1 mapAdmitted.2
  exact ⟨RationalFunction.defined_add _ _ _
    (RationalFunction.defined_mul _ _ _ source.1 inverse.1)
    (RationalFunction.defined_mul _ _ _ source.2.1 inverse.2.2.1),
    RationalFunction.defined_mul _ _ _ sourceDefined inverse.2.2.1⟩

include targetData sourceData localSourceFactor targetDefined sourceDefined targetPositive sourcePositive in
/-- The genuine inverse product and signed density transport read the same conjugate coordinate point. -/
private theorem inverseCoordinatesValueOfMaps
    (orientation : Rational) (orientationSquare : orientation * orientation = 1)
    (orientationPositive : 0 < orientation * mapData.factor) :
    (inverseCoordinateFormula pullback sourceDensity).eval point =
      ⟨(localChange.coordinates.eval point).x, -orientation * (localChange.coordinates.eval point).y⟩ := by
  have target : metric.Defined (map.eval point) := (mapData.image_eq ▸ targetAdmitted).1
  have source := pullback.source_defined point mapAdmitted.1 target
  have inverseDefined := expressions.inverse_defined point mapAdmitted.1 mapAdmitted.2
  have first := congrArg Matrix.a mapData.inverse_eval
  have second := congrArg Matrix.c mapData.inverse_eval
  have forward := localChange.coordinates_eval_of_domains mapAdmitted.1 target
  rewrite [← mapData.jacobian_eq] at forward
  have composed : pullback.composed.coefficientMatrix point = targetData.form.matrix :=
    congrArg Gram.matrix (pullback.composed_cache mapData targetData)
  rewrite [composed, localChange.density_eval_of_defined mapData targetDefined] at forward
  have density := Field.DeterminantFactor.density_pullback_of_positive mapData pullback localTargetFactor
    localSourceFactor targetAdmitted sourceAdmitted targetDefined sourceDefined targetPositive sourcePositive
    orientation orientationSquare orientationPositive
  have cancel := Fraction.Field.inv_mul_cancel mapData.factor mapData.factor_ne_zero
  have determinant := mapData.factor_eq
  change mapData.factor = mapData.jacobian.a * mapData.jacobian.d -
    mapData.jacobian.b * mapData.jacobian.c at determinant
  rewrite [forward]
  dsimp only [inverseCoordinateFormula, RationalMap.eval]
  rewrite [RationalFunction.eval_add _ _ _
    (RationalFunction.defined_mul _ _ _ source.1 inverseDefined.1)
    (RationalFunction.defined_mul _ _ _ source.2.1 inverseDefined.2.2.1),
    RationalFunction.eval_mul, RationalFunction.eval_mul, RationalFunction.eval_mul]
  change (⟨pullback.source.xx.eval _ * (Matrix.RationalFunctions.eval _ expressions.inverse).a +
    pullback.source.xy.eval _ * (Matrix.RationalFunctions.eval _ expressions.inverse).c,
    sourceDensity.eval _ * (Matrix.RationalFunctions.eval _ expressions.inverse).c⟩ : Point Rational) = _
  have xx := congrArg (fun form : Gram Rational => form.matrix.a) sourceData.form_eq
  have xy := congrArg (fun form : Gram Rational => form.matrix.b) sourceData.form_eq
  change sourceData.form.matrix.a = pullback.source.xx.eval (Point.environment point) at xx
  change sourceData.form.matrix.b = pullback.source.xy.eval (Point.environment point) at xy
  rewrite [first, second, ← xx, ← xy, pullback.source_cache mapData targetData sourceData, mapData.inverse_eq]
  dsimp only [Gram.pullback, Gram.ofMatrix, Matrix.mul, Matrix.transpose, Matrix.scalarScale, Matrix.adjugate]
  rewrite [density, targetData.form.symmetric]
  apply Point.ext
  · calc
      _ = (targetData.form.matrix.a * mapData.jacobian.a + targetData.form.matrix.b * mapData.jacobian.c) *
          (mapData.factor⁻¹ * (mapData.jacobian.a * mapData.jacobian.d -
            mapData.jacobian.b * mapData.jacobian.c)) := by ring1
      _ = _ := by rewrite [← determinant, cancel]; ring1
  · calc
      _ = -orientation * (targetDensity.eval (Point.environment mapData.image) * mapData.jacobian.c) *
          (mapData.factor⁻¹ * mapData.factor) := by ring1
      _ = _ := by rewrite [cancel]; ring1

include targetData localSourceFactor targetDefined sourceDefined targetPositive sourcePositive targetDifferential
  sourceDifferential localTargetFrame targetParameterOriginal in
/-- Genuine metric and inverse-Jacobian first banks reverse the same signed frame-correction form.

Both local determinant factorizations, actual density domains and positive
values are retained. The original pullback, connection traces and formal
inverse-product derivative derive the signed conjugate coordinate and its
partial. No coordinate-identity certificate or correction equality is an input.
The quadratic parameter and its original frame units are unchanged.
-/
theorem inverse_forms_eval_of_maps
    {inverse : RationalMap.InverseDerivatives expressions} (values : inverse.Values mapData)
    (inverseFirst : RationalMap.FirstDerivatives)
    (inverseFirst_eq : RationalMap.FirstDerivatives.Equations
      (inverseCoordinateFormula pullback sourceDensity) inverseFirst)
    (orientation : Rational) (orientationSquare : orientation * orientation = 1)
    (orientationPositive : 0 < orientation * mapData.factor) (direction : Fin 2) :
    (formOfFirst (inverseCoordinateFormula pullback sourceDensity) inverseFirst
      (normFormula parameter (inverseCoordinateFormula pullback sourceDensity)) direction).eval
        (Point.environment point) = -orientation * (localChange.forms.get direction).eval
          (Point.environment point) := by
  have inverseDefined := inverseCoordinatesDefinedOfMaps (targetAdmitted := targetAdmitted)
    mapData pullback sourceDefined
  have forwardDefined := localChange.coordinates_defined_of_domains mapAdmitted.1
    (mapData.image_eq ▸ targetAdmitted.1) (localChange.density_defined_of_defined mapData targetDefined)
  have pointOriginal := inverseCoordinatesValueOfMaps (localSourceFactor := localSourceFactor)
    mapData pullback targetData sourceData localChange targetDefined sourceDefined targetPositive sourcePositive
    orientation orientationSquare orientationPositive
  have first := congrArg Point.x pointOriginal
  have second := congrArg Point.y pointOriginal
  have derivative := inverseCoordinatesFirstOfMaps (localSourceFactor := localSourceFactor)
    mapData pullback targetData sourceData localChange targetDefined sourceDefined targetPositive sourcePositive
    targetParameter targetParameterOriginal localTargetFrame targetDifferential sourceDifferential
    values orientation orientationSquare orientationPositive direction
  have firstDerivative := congrArg Point.x derivative
  have secondDerivative := congrArg Point.y derivative
  change ((inverseCoordinateFormula pullback sourceDensity).x.derivative direction).eval
    (Point.environment point) = ((localChange.partials.first.get direction).get 0).eval
      (Point.environment point) at firstDerivative
  change ((inverseCoordinateFormula pullback sourceDensity).y.derivative direction).eval
    (Point.environment point) = -orientation * ((localChange.partials.first.get direction).get 1).eval
      (Point.environment point) at secondDerivative
  have normDefined : (normFormula parameter (inverseCoordinateFormula pullback sourceDensity)).Defined
      (Point.environment point) :=
    RationalFunction.defined_add _ _ _
      (RationalFunction.defined_mul _ _ _ inverseDefined.1 inverseDefined.1)
      (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _)
        (RationalFunction.defined_mul _ _ _ inverseDefined.2 inverseDefined.2))
  have normReading : (normFormula parameter (inverseCoordinateFormula pullback sourceDensity)).eval
      (Point.environment point) = localChange.norm.eval (Point.environment point) := by
    dsimp only [normFormula]
    rewrite [RationalFunction.eval_add _ _ _
      (RationalFunction.defined_mul _ _ _ inverseDefined.1 inverseDefined.1)
      (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _)
        (RationalFunction.defined_mul _ _ _ inverseDefined.2 inverseDefined.2)),
      RationalFunction.eval_mul, RationalFunction.eval_mul, RationalFunction.eval_constant, RationalFunction.eval_mul]
    rewrite [localChange.norm_value_of_coordinates forwardDefined]
    change ((inverseCoordinateFormula pullback sourceDensity).eval point).x *
      ((inverseCoordinateFormula pullback sourceDensity).eval point).x +
      parameter * (((inverseCoordinateFormula pullback sourceDensity).eval point).y *
        ((inverseCoordinateFormula pullback sourceDensity).eval point).y) = _
    rewrite [first, second]
    calc
      _ = (localChange.coordinates.eval point).x * (localChange.coordinates.eval point).x +
          parameter * (orientation * orientation) *
            (localChange.coordinates.eval point).y * (localChange.coordinates.eval point).y := by ring1
      _ = _ := by rewrite [orientationSquare]; ring1
  have forwardNormNonzero := (localChange.norm_positive_of_map mapData targetDefined targetParameter
    targetParameterOriginal localTargetFrame).ne'
  have inverseNormNonzero : (normFormula parameter (inverseCoordinateFormula pullback sourceDensity)).eval
      (Point.environment point) ≠ 0 := normReading ▸ forwardNormNonzero
  dsimp only [formOfFirst]
  rewrite [RationalFunction.eval_div _ _ _ normDefined inverseNormNonzero,
    RationalFunction.eval_sub _ _ _
      (RationalFunction.defined_mul _ _ _ inverseDefined.1
        (RationalMap.FirstDerivatives.defined inverseFirst inverseFirst_eq _ inverseDefined direction 1))
      (RationalFunction.defined_mul _ _ _ inverseDefined.2
        (RationalMap.FirstDerivatives.defined inverseFirst inverseFirst_eq _ inverseDefined direction 0)),
    RationalFunction.eval_mul, RationalFunction.eval_mul, inverseFirst_eq direction 0,
    inverseFirst_eq direction 1, Point.environment_zero, Point.environment_one,
    firstDerivative, secondDerivative,
    localChange.forms_eval_of_coordinates forwardDefined forwardNormNonzero direction]
  change (((inverseCoordinateFormula pullback sourceDensity).eval point).x * _ -
    ((inverseCoordinateFormula pullback sourceDensity).eval point).y * _) / _ = _
  rewrite [first, second, normReading, Fraction.Field.div_eq_mul_inv_direct,
    Fraction.Field.div_eq_mul_inv_direct]
  ring1

include targetData localSourceFactor targetDefined sourceDefined targetPositive sourcePositive targetDifferential
  sourceDifferential localTargetFrame targetParameterOriginal in
/-- Contract the genuine signed inverse correction with the same retained physical velocity.

The inverse form uses its original coordinate first bank and quadratic norm.
The actual source and target derivatives derive each coefficient; the
supplied velocity is then contracted without changing either chart owner.
Physical traversal reversal remains a separate geometric operation.
-/
theorem inverse_forms_value_of_maps
    {inverse : RationalMap.InverseDerivatives expressions} (values : inverse.Values mapData)
    (inverseFirst : RationalMap.FirstDerivatives)
    (inverseFirst_eq : RationalMap.FirstDerivatives.Equations
      (inverseCoordinateFormula pullback sourceDensity) inverseFirst)
    (orientation : Rational) (orientationSquare : orientation * orientation = 1)
    (orientationPositive : 0 < orientation * mapData.factor) (velocity : Point Rational) :
    RationalForm.value
      (.cons (formOfFirst (inverseCoordinateFormula pullback sourceDensity) inverseFirst
        (normFormula parameter (inverseCoordinateFormula pullback sourceDensity)) 0)
        (.cons (formOfFirst (inverseCoordinateFormula pullback sourceDensity) inverseFirst
          (normFormula parameter (inverseCoordinateFormula pullback sourceDensity)) 1) .nil)) point velocity =
      -orientation * RationalForm.value localChange.forms point velocity := by
  have first := inverse_forms_eval_of_maps (localSourceFactor := localSourceFactor)
    mapData pullback targetData sourceData localChange targetDefined sourceDefined targetPositive sourcePositive
    targetParameter targetParameterOriginal localTargetFrame targetDifferential sourceDifferential
    values inverseFirst inverseFirst_eq orientation orientationSquare orientationPositive 0
  have second := inverse_forms_eval_of_maps (localSourceFactor := localSourceFactor)
    mapData pullback targetData sourceData localChange targetDefined sourceDefined targetPositive sourcePositive
    targetParameter targetParameterOriginal localTargetFrame targetDifferential sourceDifferential
    values inverseFirst inverseFirst_eq orientation orientationSquare orientationPositive 1
  dsimp only [RationalForm.value, Data.Vector.get]
  rewrite [first, second]
  ring1

end LocalInverse

end InverseVariation

end Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange
