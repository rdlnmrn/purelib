module
public import Purelib.Geometry.Plane.Metric.Connection.Frame
import Purelib.Algebra.Quadratic.Pair.Norm.Positive

public import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Inverse
public import Purelib.Geometry.Plane.Metric.Connection.Pullback
public import Purelib.Geometry.Plane.Metric.Connection.Constant
public import Purelib.Geometry.Plane.Point.RationalMap.InverseDerivatives
public import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Geometry.Plane.Point.RationalMap.Composition
public import Purelib.Geometry.Plane.Metric.Field.Conformal
import Purelib.Geometry.Plane.Metric.Connection.Conformal
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Metric.Pullback
import Purelib.Tactic.Ring
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.RationalFunctions.Multivariate.Composition

import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Data.Rat.Bounds.Square
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Geometry.Plane.Metric.Frame

/-!
# Exact connection transport through original rational chart Jacobians

The original source connection is intertwined with the retained target
connection by the same actual Jacobian and its genuine first variations.
Endpoint transport in a constant target frame uses the original endpoint
Jacobians and their stored inverses. No curvature integral determines these
matrices or their differential equation.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {metric : Field} {map : RationalMap} {expressions : RationalMap.Expressions map}
variable {point : Point Rational} {mapAdmitted : expressions.Admitted point}

/-- Both actual retained connections intertwine along every supplied coordinate velocity. -/
theorem pullback_along (pullback : Field.Pullback metric expressions)
    (mapData : RationalMap.Differential expressions point mapAdmitted)
    {targetAdmitted : metric.Admitted mapData.image}
    {targetData : Field.Differential metric mapData.image targetAdmitted}
    (target : Connection targetData)
    {sourceAdmitted : pullback.source.Admitted point}
    {sourceData : Field.Differential pullback.source point sourceAdmitted} (source : Connection sourceData)
    (velocity : Point Rational) :
    Matrix.mul mapData.jacobian (source.along velocity) =
      Matrix.add (Matrix.mul (target.along (transform mapData.jacobian velocity)) mapData.jacobian)
        (mapData.jacobianVariation velocity) := by
  have actual := pullback_forms pullback mapData target source
  dsimp only [along]
  rewrite [actual.1, actual.2]
  calc
    _ = Matrix.add
        (Matrix.scalarScale velocity.x (Matrix.mul mapData.jacobian (pullbackForm mapData target 0)))
        (Matrix.scalarScale velocity.y (Matrix.mul mapData.jacobian (pullbackForm mapData target 1))) := by
      apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.mul, Matrix.scalarScale] <;> ring1
    _ = _ := by
      rewrite [pullback_intertwines mapData target 0, pullback_intertwines mapData target 1]
      apply Matrix.ext <;>
        dsimp only [composedForm, RationalMap.Differential.coordinateDerivative,
          RationalMap.Differential.jacobianVariation, transform, Matrix.add, Matrix.mul, Matrix.scalarScale] <;>
        simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2).val = 0 by rfl),
          ite_eq_right (show ¬ (1 : Fin 2).val = 0 by decide)] <;> ring1

/-- The original covariant derivative transforms by the same actual retained chart Jacobian.

The field derivative is pushed by its genuine product rule, retaining the
actual coordinate velocity, field value and derivative. The original
connection transformation supplies the matrix intertwining law.
-/
theorem pullback_covariantDerivative (pullback : Field.Pullback metric expressions)
    (mapData : RationalMap.Differential expressions point mapAdmitted)
    {targetAdmitted : metric.Admitted mapData.image}
    {targetData : Field.Differential metric mapData.image targetAdmitted}
    (target : Connection targetData)
    {sourceAdmitted : pullback.source.Admitted point}
    {sourceData : Field.Differential pullback.source point sourceAdmitted} (source : Connection sourceData)
    (velocity value derivative : Point Rational) :
    transform mapData.jacobian (source.covariantDerivative velocity value derivative) =
      target.covariantDerivative (transform mapData.jacobian velocity) (transform mapData.jacobian value)
        (mapData.pushforwardDerivative velocity value derivative) := by
  have actual := pullback_along pullback mapData target source velocity
  calc
    _ = ⟨(transform mapData.jacobian derivative).x +
          (transform (Matrix.mul mapData.jacobian (source.along velocity)) value).x,
        (transform mapData.jacobian derivative).y +
          (transform (Matrix.mul mapData.jacobian (source.along velocity)) value).y⟩ := by
      apply Point.ext <;> dsimp only [covariantDerivative, transform, Matrix.mul] <;> ring1
    _ = _ := by
      rewrite [actual]
      apply Point.ext <;>
        dsimp only [covariantDerivative, RationalMap.Differential.pushforwardDerivative,
          transform, Matrix.add, Matrix.mul] <;> ring1

namespace Transport

/-- Construct a rational coordinate frame field from the same original inverse-Jacobian expressions. -/
@[expose] def frame (expressions : RationalMap.Expressions map) (constant : Point Rational) : RationalMap :=
  let first := RationalFunction.constant constant.x
  let second := RationalFunction.constant constant.y
  ⟨RationalFunction.add (RationalFunction.mul expressions.inverse.a first)
      (RationalFunction.mul expressions.inverse.b second),
    RationalFunction.add (RationalFunction.mul expressions.inverse.c first)
      (RationalFunction.mul expressions.inverse.d second)⟩

/-- The actual rational frame has the original map and nonzero-Jacobian domain. -/
theorem frame_defined (mapAdmitted : expressions.Admitted point) (constant : Point Rational) :
    (frame expressions constant).Defined point := by
  have original := expressions.inverse_defined point mapAdmitted.1 mapAdmitted.2
  exact ⟨RationalFunction.defined_add _ _ _
      (RationalFunction.defined_mul _ _ _ original.1 (RationalFunction.defined_constant _ _))
      (RationalFunction.defined_mul _ _ _ original.2.1 (RationalFunction.defined_constant _ _)),
    RationalFunction.defined_add _ _ _
      (RationalFunction.defined_mul _ _ _ original.2.2.1 (RationalFunction.defined_constant _ _))
      (RationalFunction.defined_mul _ _ _ original.2.2.2 (RationalFunction.defined_constant _ _))⟩

/-- The original scalar expression dot product reads its same two supplied rational constants. -/
private theorem dot_eval (first second : RationalFunction 2) (x y : Rational) (environment : Fin 2 → Rational)
    (firstDefined : first.Defined environment) (secondDefined : second.Defined environment) :
    (RationalFunction.add (RationalFunction.mul first (RationalFunction.constant x))
      (RationalFunction.mul second (RationalFunction.constant y))).eval environment =
        first.eval environment * x + second.eval environment * y := by
  rewrite [RationalFunction.eval_add _ _ _
    (RationalFunction.defined_mul _ _ _ firstDefined (RationalFunction.defined_constant _ _))
    (RationalFunction.defined_mul _ _ _ secondDefined (RationalFunction.defined_constant _ _)),
    RationalFunction.eval_mul, RationalFunction.eval_mul,
    RationalFunction.eval_constant, RationalFunction.eval_constant]
  rfl

/-- The genuine original dot-product partial reads the same two constant factors. -/
private theorem dot_partial (first second : RationalFunction 2) (x y : Rational) (environment : Fin 2 → Rational)
    (firstDefined : first.Defined environment) (secondDefined : second.Defined environment) (direction : Fin 2) :
    ((RationalFunction.add (RationalFunction.mul first (RationalFunction.constant x))
      (RationalFunction.mul second (RationalFunction.constant y))).derivative direction).eval environment =
        (first.derivative direction).eval environment * x + (second.derivative direction).eval environment * y := by
  rewrite [RationalFunction.derivative_eval_add _ _ _ _
    (RationalFunction.defined_mul _ _ _ firstDefined (RationalFunction.defined_constant _ _))
    (RationalFunction.defined_mul _ _ _ secondDefined (RationalFunction.defined_constant _ _)),
    RationalFunction.derivative_eval_mul _ _ _ _ firstDefined (RationalFunction.defined_constant _ _),
    RationalFunction.derivative_eval_mul _ _ _ _ secondDefined (RationalFunction.defined_constant _ _),
    RationalFunction.eval_constant, RationalFunction.eval_constant,
    RationalFunction.derivative_eval_constant, RationalFunction.derivative_eval_constant]
  ring1

/-- The actual rational frame reads the same retained original numeric inverse and constant vector. -/
theorem frame_eval (data : RationalMap.Differential expressions point mapAdmitted) (constant : Point Rational) :
    (frame expressions constant).eval point = transform data.inverse constant := by
  have original := expressions.inverse_defined point mapAdmitted.1 mapAdmitted.2
  rewrite [← data.inverse_eval]
  apply Point.ext
  · exact dot_eval _ _ _ _ _ original.1 original.2.1
  · exact dot_eval _ _ _ _ _ original.2.2.1 original.2.2.2

/-- Genuine original frame partials read the same retained inverse-derivative point bank. -/
theorem frame_partial {inverse : RationalMap.InverseDerivatives expressions}
    (data : RationalMap.Differential expressions point mapAdmitted)
    (values : inverse.Values data) (constant : Point Rational)
    (field : RationalMap.Expressions (frame expressions constant)) (direction : Fin 2) :
    (⟨((field.first.get direction).get 0).eval (Point.environment point),
      ((field.first.get direction).get 1).eval (Point.environment point)⟩ : Point Rational) =
        transform (values.partials.get direction) constant := by
  have original := expressions.inverse_defined point mapAdmitted.1 mapAdmitted.2
  rewrite [values.original, field.first_eq direction 0, field.first_eq direction 1,
    Point.environment_zero, Point.environment_one]
  apply Point.ext
  · exact dot_partial _ _ _ _ _ original.1 original.2.1 direction
  · exact dot_partial _ _ _ _ _ original.2.2.1 original.2.2.2 direction

/-- The actual inverse-frame derivative has zero pushed derivative in its same original target coordinates. -/
theorem frame_pushforwardDerivative {inverse : RationalMap.InverseDerivatives expressions}
    (data : RationalMap.Differential expressions point mapAdmitted)
    (values : inverse.Values data) (constant velocity : Point Rational) :
    data.pushforwardDerivative velocity (transform data.inverse constant)
      (transform (values.along velocity) constant) = ⟨0, 0⟩ := by
  calc
    _ = transform (Matrix.add (Matrix.mul data.jacobian (values.along velocity))
        (Matrix.mul (data.jacobianVariation velocity) data.inverse)) constant := by
      apply Point.ext <;>
        dsimp only [RationalMap.Differential.pushforwardDerivative, transform, Matrix.add, Matrix.mul] <;> ring1
    _ = ⟨0, 0⟩ := by
      rewrite [values.mul_inverse_along]
      apply Point.ext <;> dsimp only [transform] <;> ring1

/-- The genuine inverse-Jacobian frame is parallel for an actual pullback of a zero-form target connection.

The frame derivative reads its original retained inverse-partial cache.
The target's coordinate forms vanish independently; the original connection
pullback and actual Jacobian inverse then derive source parallelism.
-/
theorem frame_parallel (pullback : Field.Pullback metric expressions)
    (mapData : RationalMap.Differential expressions point mapAdmitted)
    {inverse : RationalMap.InverseDerivatives expressions} (values : inverse.Values mapData)
    {targetAdmitted : metric.Admitted mapData.image}
    {targetData : Field.Differential metric mapData.image targetAdmitted} (target : Connection targetData)
    (zero : ∀ direction, formMatrix (target.coefficients.get 0) (target.coefficients.get 1) direction = ⟨0, 0, 0, 0⟩)
    {sourceAdmitted : pullback.source.Admitted point}
    {sourceData : Field.Differential pullback.source point sourceAdmitted} (source : Connection sourceData)
    (constant velocity : Point Rational) :
    source.covariantDerivative velocity (transform mapData.inverse constant)
      (transform (values.along velocity) constant) = ⟨0, 0⟩ := by
  have actual := pullback_covariantDerivative pullback mapData target source velocity
    (transform mapData.inverse constant) (transform (values.along velocity) constant)
  rewrite [frame_pushforwardDerivative mapData values] at actual
  have targetZero : target.covariantDerivative (transform mapData.jacobian velocity)
      (transform mapData.jacobian (transform mapData.inverse constant)) ⟨0, 0⟩ = ⟨0, 0⟩ := by
    dsimp only [covariantDerivative, along]
    rewrite [zero 0, zero 1]
    apply Point.ext <;> dsimp only [Matrix.add, Matrix.scalarScale] <;> ring1
  have recovered := congrArg (transform mapData.inverse) (actual.trans targetZero)
  rewrite [← Point.Vector.transform_mul, mapData.inverse_mul,
    Point.Vector.transform_identity,
    Point.Vector.transform_zero] at recovered
  exact recovered

/-- An actual pullback of a constant conformal metric has the constructed rational inverse-Jacobian parallel frame. -/
theorem frame_parallel_constant (scalar : Rational)
    (pullback : Field.Pullback (Field.conformal (RationalFunction.constant scalar)) expressions)
    (mapData : RationalMap.Differential expressions point mapAdmitted)
    {inverse : RationalMap.InverseDerivatives expressions} (values : inverse.Values mapData)
    {targetAdmitted : (Field.conformal (RationalFunction.constant scalar)).Admitted mapData.image}
    {targetData : Field.Differential (Field.conformal (RationalFunction.constant scalar)) mapData.image targetAdmitted}
    (target : Connection targetData)
    {sourceAdmitted : pullback.source.Admitted point}
    {sourceData : Field.Differential pullback.source point sourceAdmitted} (source : Connection sourceData)
    (constant velocity : Point Rational) :
    source.covariantDerivative velocity (transform mapData.inverse constant)
      (transform (values.along velocity) constant) = ⟨0, 0⟩ :=
  frame_parallel pullback mapData values target (Conformal.constant_forms target) source constant velocity

/-- An actual pullback of any constant Gram metric has the retained inverse-Jacobian parallel frame.

The original constant target's genuine partial readbacks derive its zero
connection forms. The source frame derivative consumes the same original
inverse-partial values, with no restriction on the Gram cross coefficient.
-/
theorem frame_parallel_gram (form : Gram Rational)
    (pullback : Field.Pullback (Field.constant form) expressions)
    (mapData : RationalMap.Differential expressions point mapAdmitted)
    {inverse : RationalMap.InverseDerivatives expressions} (values : inverse.Values mapData)
    {targetAdmitted : (Field.constant form).Admitted mapData.image}
    {targetData : Field.Differential (Field.constant form) mapData.image targetAdmitted}
    (target : Connection targetData)
    {sourceAdmitted : pullback.source.Admitted point}
    {sourceData : Field.Differential pullback.source point sourceAdmitted} (source : Connection sourceData)
    (constant velocity : Point Rational) :
    source.covariantDerivative velocity (transform mapData.inverse constant)
      (transform (values.along velocity) constant) = ⟨0, 0⟩ :=
  frame_parallel pullback mapData values target (Constant.forms target) source constant velocity

/-- Actual endpoint Jacobians construct the coordinate transport in their common target frame. -/
@[expose] def matrix {first last : Point Rational}
    {firstAdmitted : expressions.Admitted first} {lastAdmitted : expressions.Admitted last}
    (source : RationalMap.Differential expressions first firstAdmitted)
    (target : RationalMap.Differential expressions last lastAdmitted) : Matrix Rational :=
  Matrix.mul target.inverse source.jacobian

/-- The same original endpoint cache gives the identity transport at its original point. -/
theorem self (data : RationalMap.Differential expressions point mapAdmitted) :
    matrix data data = Matrix.identity := data.inverse_mul

/-- Successive endpoint transports cancel the same retained middle Jacobian and inverse. -/
theorem compose {first middle last : Point Rational}
    {firstAdmitted : expressions.Admitted first} {middleAdmitted : expressions.Admitted middle}
    {lastAdmitted : expressions.Admitted last}
    (source : RationalMap.Differential expressions first firstAdmitted)
    (via : RationalMap.Differential expressions middle middleAdmitted)
    (target : RationalMap.Differential expressions last lastAdmitted) :
    Matrix.mul (matrix via target) (matrix source via) = matrix source target := by
  dsimp only [matrix]
  rewrite [Matrix.mul_assoc, ← Matrix.mul_assoc via.jacobian, via.mul_inverse, Matrix.identity_mul]
  rfl

/-- Reversing actual endpoint transport is its retained original inverse product. -/
theorem reverse {first last : Point Rational}
    {firstAdmitted : expressions.Admitted first} {lastAdmitted : expressions.Admitted last}
    (source : RationalMap.Differential expressions first firstAdmitted)
    (target : RationalMap.Differential expressions last lastAdmitted) :
    Matrix.mul (matrix target source) (matrix source target) = Matrix.identity :=
  (compose source target source).trans (self source)

/-- The same original target Jacobian recovers the retained initial-frame vector. -/
theorem pushforward {first last : Point Rational}
    {firstAdmitted : expressions.Admitted first} {lastAdmitted : expressions.Admitted last}
    (source : RationalMap.Differential expressions first firstAdmitted)
    (target : RationalMap.Differential expressions last lastAdmitted) (vector : Point Rational) :
    transform target.jacobian (transform (matrix source target) vector) = transform source.jacobian vector := by
  rewrite [← Point.Vector.transform_mul]
  dsimp only [matrix]
  rewrite [← Matrix.mul_assoc, target.mul_inverse, Matrix.identity_mul]
  rfl

/-- The actual endpoint transport preserves the same constant target Gram form pulled to both original charts. -/
theorem pairing (form : Gram Rational) {first last : Point Rational}
    {firstAdmitted : expressions.Admitted first} {lastAdmitted : expressions.Admitted last}
    (source : RationalMap.Differential expressions first firstAdmitted)
    (target : RationalMap.Differential expressions last lastAdmitted) (left right : Point Rational) :
    (form.pullback target.jacobian).pairing (transform (matrix source target) left)
      (transform (matrix source target) right) = (form.pullback source.jacobian).pairing left right := by
  rewrite [Gram.pullback_pairing, pushforward source target left, pushforward source target right,
    Gram.pullback_pairing]
  rfl

/-- Actual constant-metric pullbacks preserve their original source metric pairing under endpoint transport. -/
theorem pairing_constant (scalar : Rational)
    (pullback : Field.Pullback (Field.conformal (RationalFunction.constant scalar)) expressions)
    {first last : Point Rational}
    {firstAdmitted : expressions.Admitted first} {lastAdmitted : expressions.Admitted last}
    (source : RationalMap.Differential expressions first firstAdmitted)
    (target : RationalMap.Differential expressions last lastAdmitted) (left right : Point Rational) :
    (pullback.source.formAt last).pairing (transform (matrix source target) left)
      (transform (matrix source target) right) = (pullback.source.formAt first).pairing left right := by
  have firstDefined : (Field.conformal (RationalFunction.constant scalar)).Defined (map.eval first) :=
    ⟨RationalFunction.defined_constant _ _, RationalFunction.defined_constant _ _,
      RationalFunction.defined_constant _ _⟩
  have lastDefined : (Field.conformal (RationalFunction.constant scalar)).Defined (map.eval last) :=
    ⟨RationalFunction.defined_constant _ _, RationalFunction.defined_constant _ _,
      RationalFunction.defined_constant _ _⟩
  rewrite [pullback.source_form last lastAdmitted.1 lastDefined,
    pullback.source_form first firstAdmitted.1 firstDefined, ← source.jacobian_eq, ← target.jacobian_eq,
    Field.Conformal.formAt, Field.Conformal.formAt, RationalFunction.eval_constant, RationalFunction.eval_constant]
  exact pairing _ source target left right

/-- The endpoint transport preserves the actual source metric of an arbitrary constant Gram pullback.

Both original endpoint metric readings are identified with pullbacks of the
same retained Gram form. The supplied Jacobians and their original inverses
then derive the pairing equality for every pair of tangent vectors.
-/
theorem pairing_gram (form : Gram Rational) (pullback : Field.Pullback (Field.constant form) expressions)
    {first last : Point Rational}
    {firstAdmitted : expressions.Admitted first} {lastAdmitted : expressions.Admitted last}
    (source : RationalMap.Differential expressions first firstAdmitted)
    (target : RationalMap.Differential expressions last lastAdmitted) (left right : Point Rational) :
    (pullback.source.formAt last).pairing (transform (matrix source target) left)
      (transform (matrix source target) right) = (pullback.source.formAt first).pairing left right := by
  rewrite [pullback.source_form last lastAdmitted.1 (Field.constant_defined form _),
    pullback.source_form first firstAdmitted.1 (Field.constant_defined form _),
    Field.constant_formAt, Field.constant_formAt, ← source.jacobian_eq, ← target.jacobian_eq]
  exact pairing form source target left right

/-- Construct the rational transported field by retaining the actual initial Jacobian reading once. -/
@[expose] def field (source : RationalMap.Differential expressions point mapAdmitted)
    (vector : Point Rational) : RationalMap :=
  let constant := transform source.jacobian vector
  frame expressions constant

/-- The same retained rational field reads the actual original endpoint transport matrix. -/
theorem field_eval {first last : Point Rational}
    {firstAdmitted : expressions.Admitted first} {lastAdmitted : expressions.Admitted last}
    (source : RationalMap.Differential expressions first firstAdmitted)
    (target : RationalMap.Differential expressions last lastAdmitted) (vector : Point Rational) :
    (field source vector).eval last = transform (matrix source target) vector := by
  change (frame expressions (transform source.jacobian vector)).eval last = _
  rewrite [frame_eval target]
  exact (Point.Vector.transform_mul _ _ vector).symm

/-- The actual rational transport field attains its same supplied initial vector. -/
theorem field_initial (source : RationalMap.Differential expressions point mapAdmitted) (vector : Point Rational) :
    (field source vector).eval point = vector := by
  rewrite [field_eval source source, self source, Point.Vector.transform_identity]
  rfl

/-- Genuine original partials of the transported field read the same retained inverse-derivative bank. -/
theorem field_partial {first last : Point Rational}
    {firstAdmitted : expressions.Admitted first} {lastAdmitted : expressions.Admitted last}
    (source : RationalMap.Differential expressions first firstAdmitted)
    (target : RationalMap.Differential expressions last lastAdmitted)
    {inverse : RationalMap.InverseDerivatives expressions} (values : inverse.Values target)
    (vector : Point Rational) (partials : RationalMap.Expressions (field source vector)) (direction : Fin 2) :
    (⟨((partials.first.get direction).get 0).eval (Point.environment last),
      ((partials.first.get direction).get 1).eval (Point.environment last)⟩ : Point Rational) =
        transform (values.partials.get direction) (transform source.jacobian vector) :=
  frame_partial target values (transform source.jacobian vector) partials direction

/-- The actual transported rational field has the original connection's parallel equation in a constant conformal chart.

Its initial coefficients come from the supplied original source Jacobian.
The field's genuine partial readback and the retained inverse-partial cache
identify the derivative used in this same original Levi–Civita equation.
-/
theorem field_parallel_constant (scalar : Rational)
    (pullback : Field.Pullback (Field.conformal (RationalFunction.constant scalar)) expressions)
    {first last : Point Rational}
    {firstAdmitted : expressions.Admitted first} {lastAdmitted : expressions.Admitted last}
    (initial : RationalMap.Differential expressions first firstAdmitted)
    (current : RationalMap.Differential expressions last lastAdmitted)
    {inverse : RationalMap.InverseDerivatives expressions} (values : inverse.Values current)
    {targetAdmitted : (Field.conformal (RationalFunction.constant scalar)).Admitted current.image}
    {targetData : Field.Differential (Field.conformal (RationalFunction.constant scalar)) current.image targetAdmitted}
    (target : Connection targetData)
    {sourceAdmitted : pullback.source.Admitted last}
    {sourceData : Field.Differential pullback.source last sourceAdmitted} (source : Connection sourceData)
    (vector velocity : Point Rational) :
    source.covariantDerivative velocity ((field initial vector).eval last)
      (transform (values.along velocity) (transform initial.jacobian vector)) = ⟨0, 0⟩ := by
  change source.covariantDerivative velocity
    ((frame expressions (transform initial.jacobian vector)).eval last) _ = _
  rewrite [frame_eval current]
  exact frame_parallel_constant scalar pullback current values target source
    (transform initial.jacobian vector) velocity

/-- The retained transported rational field is parallel in every constant Gram pullback.

Its initial coefficients read the original starting Jacobian once. At the
same retained current point, the actual inverse-partial values provide the
derivative used in the original source Levi–Civita equation.
-/
theorem field_parallel_gram (form : Gram Rational)
    (pullback : Field.Pullback (Field.constant form) expressions)
    {first last : Point Rational}
    {firstAdmitted : expressions.Admitted first} {lastAdmitted : expressions.Admitted last}
    (initial : RationalMap.Differential expressions first firstAdmitted)
    (current : RationalMap.Differential expressions last lastAdmitted)
    {inverse : RationalMap.InverseDerivatives expressions} (values : inverse.Values current)
    {targetAdmitted : (Field.constant form).Admitted current.image}
    {targetData : Field.Differential (Field.constant form) current.image targetAdmitted}
    (target : Connection targetData)
    {sourceAdmitted : pullback.source.Admitted last}
    {sourceData : Field.Differential pullback.source last sourceAdmitted} (source : Connection sourceData)
    (vector velocity : Point Rational) :
    source.covariantDerivative velocity ((field initial vector).eval last)
      (transform (values.along velocity) (transform initial.jacobian vector)) = ⟨0, 0⟩ := by
  change source.covariantDerivative velocity
    ((frame expressions (transform initial.jacobian vector)).eval last) _ = _
  rewrite [frame_eval current]
  exact frame_parallel_gram form pullback current values target source
    (transform initial.jacobian vector) velocity

open Purelib.Geometry.Plane.Point.RationalMap.Composition (Realization)
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition (Source)
open Purelib.Data.Gaussian.Basic (Canonical)

/-- A supplied composed quotient curve reads the same original exact transported field.

The original retained composition and genuine denominator domains identify the
retained curve. No field, restriction, differential or point cache is
constructed by this readback.
-/
theorem field_curve_point {first : Point Rational} {firstAdmitted : expressions.Admitted first}
    (initial : RationalMap.Differential expressions first firstAdmitted) (vector : Point Rational)
    {trajectory composite : RationalMap} {clearing : Source (Point.environment trajectory)}
    (original : Realization (field initial vector) trajectory clearing composite)
    (curve : RationalMap.Horizontal composite 0) (time : Rational)
    (defined : trajectory.Defined ⟨time, 0⟩)
    (fieldDefined : (field initial vector).Defined (trajectory.eval ⟨time, 0⟩)) :
    (⟨(curve.curve.point time).re, (curve.curve.point time).im⟩ : Point Rational) =
      (field initial vector).eval (trajectory.eval ⟨time, 0⟩) := by
  have domain := original.defined ⟨time, 0⟩ defined fieldDefined
  have image := original.eval ⟨time, 0⟩ defined fieldDefined
  rewrite [curve.point time domain]
  exact image

/-- The actual formal quotient tangent is the original inverse-frame derivative along the same retained path.

The genuine horizontal chain rule and original field partial readbacks
identify the supplied composed differential. Its derivative is not an
assumed transport equation or a derivative of a pointwise equality.
-/
theorem field_curve_tangent {first : Point Rational} {firstAdmitted : expressions.Admitted first}
    (initial : RationalMap.Differential expressions first firstAdmitted) (vector : Point Rational)
    {trajectory composite : RationalMap} {clearing : Source (Point.environment trajectory)}
    (original : Realization (field initial vector) trajectory clearing composite)
    (path : RationalMap.Horizontal trajectory 0) (curve : RationalMap.Horizontal composite 0)
    (pathDifferential : path.curve.Differential) (curveDifferential : curve.curve.Differential)
    (fieldExpressions : RationalMap.Expressions (field initial vector))
    (pathPartials : RationalMap.FirstDerivatives)
    (pathPartialsOriginal : RationalMap.FirstDerivatives.Equations trajectory pathPartials)
    (curvePartials : RationalMap.FirstDerivatives)
    (curvePartialsOriginal : RationalMap.FirstDerivatives.Equations composite curvePartials)
    (time : Rational) (defined : trajectory.Defined ⟨time, 0⟩)
    {currentAdmitted : expressions.Admitted (trajectory.eval ⟨time, 0⟩)}
    (current : RationalMap.Differential expressions (trajectory.eval ⟨time, 0⟩) currentAdmitted)
    {inverse : RationalMap.InverseDerivatives expressions} (values : inverse.Values current) :
    (⟨(curveDifferential.tangent time).re, (curveDifferential.tangent time).im⟩ : Point Rational) =
      transform (values.along ⟨(pathDifferential.tangent time).re, (pathDifferential.tangent time).im⟩)
        (transform initial.jacobian vector) := by
  have fieldDefined : (field initial vector).Defined (trajectory.eval ⟨time, 0⟩) :=
    frame_defined currentAdmitted (transform initial.jacobian vector)
  have pathTangent := path.tangent_of_partials pathDifferential pathPartials pathPartialsOriginal time defined
  have curveTangent := curve.tangent_of_partials curveDifferential curvePartials curvePartialsOriginal time
    (original.defined ⟨time, 0⟩ defined fieldDefined)
  have first := original.first_compose_of_partials fieldExpressions.first fieldExpressions.first_eq
    pathPartials pathPartialsOriginal curvePartials curvePartialsOriginal ⟨time, 0⟩ defined fieldDefined 0 0
  have second := original.first_compose_of_partials fieldExpressions.first fieldExpressions.first_eq
    pathPartials pathPartialsOriginal curvePartials curvePartialsOriginal ⟨time, 0⟩ defined fieldDefined 0 1
  have pathX := congrArg Canonical.re pathTangent
  have pathY := congrArg Canonical.im pathTangent
  dsimp only at pathX pathY
  rewrite [← pathX, ← pathY] at first second
  have chain : (⟨(curveDifferential.tangent time).re, (curveDifferential.tangent time).im⟩ : Point Rational) =
      transform (Matrix.RationalFunctions.eval (Point.environment (trajectory.eval ⟨time, 0⟩))
        fieldExpressions.jacobian) ⟨(pathDifferential.tangent time).re, (pathDifferential.tangent time).im⟩ := by
    rewrite [curveTangent, fieldExpressions.jacobian_eq]
    exact Point.ext first second
  have firstPartial := field_partial initial current values vector fieldExpressions 0
  have secondPartial := field_partial initial current values vector fieldExpressions 1
  have firstX := congrArg Point.x firstPartial
  have firstY := congrArg Point.y firstPartial
  have secondX := congrArg Point.x secondPartial
  have secondY := congrArg Point.y secondPartial
  dsimp only at firstX firstY secondX secondY
  apply chain.trans
  rewrite [fieldExpressions.jacobian_eq]
  apply Point.ext
  · change
      ((fieldExpressions.first.get 0).get 0).eval _ * (pathDifferential.tangent time).re +
        ((fieldExpressions.first.get 1).get 0).eval _ * (pathDifferential.tangent time).im = _
    rewrite [firstX, secondX]
    dsimp only [RationalMap.InverseDerivatives.Values.along, transform, Matrix.add, Matrix.scalarScale]
    ring1
  · change
      ((fieldExpressions.first.get 0).get 1).eval _ * (pathDifferential.tangent time).re +
        ((fieldExpressions.first.get 1).get 1).eval _ * (pathDifferential.tangent time).im = _
    rewrite [firstY, secondY]
    dsimp only [RationalMap.InverseDerivatives.Values.along, transform, Matrix.add, Matrix.scalarScale]
    ring1

/-- The supplied genuine composed curve is parallel for the original flat pullback connection at every admitted time.

The original formal curve differential supplies its actual tangent through
the proved chain rule. The inverse-Jacobian frame then gives exact zero
covariant derivative, without an arbitrary smooth ODE existence assertion.
-/
theorem field_curve_parallel_constant (scalar : Rational)
    (pullback : Field.Pullback (Field.conformal (RationalFunction.constant scalar)) expressions)
    {first : Point Rational} {firstAdmitted : expressions.Admitted first}
    (initial : RationalMap.Differential expressions first firstAdmitted) (vector : Point Rational)
    {trajectory composite : RationalMap} {clearing : Source (Point.environment trajectory)}
    (original : Realization (field initial vector) trajectory clearing composite)
    (path : RationalMap.Horizontal trajectory 0) (curve : RationalMap.Horizontal composite 0)
    (pathDifferential : path.curve.Differential) (curveDifferential : curve.curve.Differential)
    (fieldExpressions : RationalMap.Expressions (field initial vector))
    (pathPartials : RationalMap.FirstDerivatives)
    (pathPartialsOriginal : RationalMap.FirstDerivatives.Equations trajectory pathPartials)
    (curvePartials : RationalMap.FirstDerivatives)
    (curvePartialsOriginal : RationalMap.FirstDerivatives.Equations composite curvePartials)
    (time : Rational) (defined : trajectory.Defined ⟨time, 0⟩)
    {currentAdmitted : expressions.Admitted (trajectory.eval ⟨time, 0⟩)}
    (current : RationalMap.Differential expressions (trajectory.eval ⟨time, 0⟩) currentAdmitted)
    {inverse : RationalMap.InverseDerivatives expressions} (values : inverse.Values current)
    {targetAdmitted : (Field.conformal (RationalFunction.constant scalar)).Admitted current.image}
    {targetData : Field.Differential (Field.conformal (RationalFunction.constant scalar)) current.image targetAdmitted}
    (target : Connection targetData)
    {sourceAdmitted : pullback.source.Admitted (trajectory.eval ⟨time, 0⟩)}
    {sourceData : Field.Differential pullback.source (trajectory.eval ⟨time, 0⟩) sourceAdmitted}
    (source : Connection sourceData) :
    source.covariantDerivative ⟨(pathDifferential.tangent time).re, (pathDifferential.tangent time).im⟩
      ⟨(curve.curve.point time).re, (curve.curve.point time).im⟩
      ⟨(curveDifferential.tangent time).re, (curveDifferential.tangent time).im⟩ = ⟨0, 0⟩ := by
  have fieldDefined : (field initial vector).Defined (trajectory.eval ⟨time, 0⟩) :=
    frame_defined currentAdmitted (transform initial.jacobian vector)
  rewrite [field_curve_point initial vector original curve time defined fieldDefined,
    field_curve_tangent initial vector original path curve pathDifferential curveDifferential fieldExpressions
      pathPartials pathPartialsOriginal curvePartials curvePartialsOriginal time defined current values]
  exact field_parallel_constant scalar pullback initial current values target source vector
    ⟨(pathDifferential.tangent time).re, (pathDifferential.tangent time).im⟩

/-- True path-start incidence gives the same original exact initial vector on the supplied quotient curve. -/
theorem field_curve_initial {first : Point Rational} {firstAdmitted : expressions.Admitted first}
    (initial : RationalMap.Differential expressions first firstAdmitted) (vector : Point Rational)
    {trajectory composite : RationalMap} {clearing : Source (Point.environment trajectory)}
    (original : Realization (field initial vector) trajectory clearing composite)
    (curve : RationalMap.Horizontal composite 0) (start : Rational) (defined : trajectory.Defined ⟨start, 0⟩)
    (startOriginal : trajectory.eval ⟨start, 0⟩ = first) :
    (⟨(curve.curve.point start).re, (curve.curve.point start).im⟩ : Point Rational) = vector := by
  have fieldDefined : (field initial vector).Defined (trajectory.eval ⟨start, 0⟩) := by
    rewrite [startOriginal]
    exact frame_defined firstAdmitted (transform initial.jacobian vector)
  have point := field_curve_point initial vector original curve start defined fieldDefined
  rewrite [startOriginal, field_initial] at point
  exact point

/-- The same genuine quotient transport curve preserves its original initial metric quadrance.

The supplied endpoint differential and true map composition retain the
original metric pullback identity and initial vector. No replacement
field, derivative, metric or observation is prepared.
-/
theorem field_curve_quadrance_constant (scalar : Rational)
    (pullback : Field.Pullback (Field.conformal (RationalFunction.constant scalar)) expressions)
    {first : Point Rational} {firstAdmitted : expressions.Admitted first}
    (initial : RationalMap.Differential expressions first firstAdmitted) (vector : Point Rational)
    {trajectory composite : RationalMap} {clearing : Source (Point.environment trajectory)}
    (original : Realization (field initial vector) trajectory clearing composite)
    (curve : RationalMap.Horizontal composite 0) (time : Rational) (defined : trajectory.Defined ⟨time, 0⟩)
    {currentAdmitted : expressions.Admitted (trajectory.eval ⟨time, 0⟩)}
    (current : RationalMap.Differential expressions (trajectory.eval ⟨time, 0⟩) currentAdmitted) :
    (pullback.source.formAt (trajectory.eval ⟨time, 0⟩)).quadrance
      ⟨(curve.curve.point time).re, (curve.curve.point time).im⟩ =
        (pullback.source.formAt first).quadrance vector := by
  have fieldDefined : (field initial vector).Defined (trajectory.eval ⟨time, 0⟩) :=
    frame_defined currentAdmitted (transform initial.jacobian vector)
  rewrite [field_curve_point initial vector original curve time defined fieldDefined,
    field_eval initial current]
  exact pairing_constant scalar pullback initial current vector vector

open Purelib.Algebra.Quadratic (Pair)
open Scaled (FrameChange)

section FieldFrame

variable {first currentPoint : Point Rational}
variable {initialAdmitted : expressions.Admitted first} {currentAdmitted : expressions.Admitted currentPoint}
variable (initial : RationalMap.Differential expressions first initialAdmitted)
variable (current : RationalMap.Differential expressions currentPoint currentAdmitted)
variable (pullback : Field.Pullback metric expressions)
variable {targetAdmitted : metric.Admitted current.image}
variable (targetData : Field.Differential metric current.image targetAdmitted)
variable {sourceAdmitted : pullback.source.Admitted currentPoint}
variable (sourceData : Field.Differential pullback.source currentPoint sourceAdmitted)
variable {parameter : Rational} {targetDensity sourceDensity : RationalFunction 2}
variable {targetFactor : Field.DeterminantFactor metric parameter targetDensity}
variable (sourceFactor : Field.DeterminantFactor pullback.source parameter sourceDensity)
variable (targetFrame : Gram.Frame targetData.form (targetFactor.parameterMap targetData)
  (⟨1, 0⟩ : Point Rational))
variable (sourceFrame : Gram.Frame sourceData.form (sourceFactor.parameterMap sourceData)
  (⟨1, 0⟩ : Point Rational))

/-- The original transported field has the inverse-column product in the same two retained metric frames.

The actual initial Jacobian supplies the fixed target vector. Both original
frame maps and the genuine inverse Jacobian remain operands; the retained
target first metric coefficient is the exact clearing factor. No angular
or winding relation is assumed.
-/
theorem field_frame_product (oriented : 0 < current.factor) (vector : Point Rational) :
    (⟨((FrameChange.inverseCoordinateFormula pullback sourceDensity).eval currentPoint).x,
      ((FrameChange.inverseCoordinateFormula pullback sourceDensity).eval currentPoint).y⟩ :
        Pair Rational parameter) *
      ⟨(transform targetFrame.map.matrix (transform initial.jacobian vector)).x,
        (transform targetFrame.map.matrix (transform initial.jacobian vector)).y⟩ =
    Pair.scale targetData.form.matrix.a
      ⟨(transform sourceFrame.map.matrix ((field initial vector).eval currentPoint)).x,
        (transform sourceFrame.map.matrix ((field initial vector).eval currentPoint)).y⟩ := by
  have actual := FrameChange.inverse_coordinates_product current pullback targetData sourceData sourceFactor
    targetFrame sourceFrame oriented (transform initial.jacobian vector)
  change _ = Pair.scale targetData.form.matrix.a
    ⟨(transform sourceFrame.map.matrix
      ((frame expressions (transform initial.jacobian vector)).eval currentPoint)).x,
      (transform sourceFrame.map.matrix
        ((frame expressions (transform initial.jacobian vector)).eval currentPoint)).y⟩
  rewrite [frame_eval current]
  exact actual

include current targetAdmitted in
/-- A genuine initial unit-axis seed identifies the transported field's original metric-frame coordinate view.

The seed equation concerns the original initial Jacobian and supplied
physical vector. The view is the existing inverse-coordinate expression
bank; neither a metric frame nor a field cache is reconstructed.
-/
theorem field_frame_coordinates (vector : Point Rational)
    (seed : transform initial.jacobian vector = (⟨1, 0⟩ : Point Rational)) :
    transform sourceFrame.map.matrix ((field initial vector).eval currentPoint) =
      (FrameChange.inverseCoordinateFormula pullback sourceDensity).eval currentPoint := by
  have first : transform current.inverse (⟨1, 0⟩ : Point Rational) =
      (⟨current.inverse.a, current.inverse.c⟩ : Point Rational) := by
    apply Point.ext <;> dsimp only [transform] <;> ring1
  have actual := FrameChange.inverse_coordinates_eval current pullback sourceData sourceFactor sourceFrame
    (targetAdmitted := targetAdmitted)
  change transform sourceFrame.map.matrix
    ((frame expressions (transform initial.jacobian vector)).eval currentPoint) = _
  rewrite [frame_eval current, seed, first]
  exact actual.symm

include targetAdmitted sourceFactor in
/-- Genuine metric and field partials differentiate that same original metric-frame coordinate view.

The original source metric first bank, supplied density partial and retained
inverse-Jacobian derivative bank supply the product rule. The actual field
partial bank retains its defining formal equations. No derivative of a
pointwise equality or assumed angular coefficient is used.
-/
theorem field_frame_first {inverse : RationalMap.InverseDerivatives expressions} (values : inverse.Values current)
    (vector : Point Rational) (fieldPartials : RationalMap.Expressions (field initial vector))
    (seed : transform initial.jacobian vector = (⟨1, 0⟩ : Point Rational)) (direction : Fin 2) :
    let value := (field initial vector).eval currentPoint
    let derivative : Point Rational :=
      ⟨((fieldPartials.first.get direction).get 0).eval (Point.environment currentPoint),
        ((fieldPartials.first.get direction).get 1).eval (Point.environment currentPoint)⟩
    (⟨(sourceData.first.get direction).a * value.x + (sourceData.first.get direction).b * value.y +
        sourceData.form.matrix.a * derivative.x + sourceData.form.matrix.b * derivative.y,
      (sourceDensity.derivative direction).eval (Point.environment currentPoint) * value.y +
        sourceDensity.eval (Point.environment currentPoint) * derivative.y⟩ : Point Rational) =
      ⟨((FrameChange.inverseCoordinateFormula pullback sourceDensity).x.derivative direction).eval
          (Point.environment currentPoint),
        ((FrameChange.inverseCoordinateFormula pullback sourceDensity).y.derivative direction).eval
          (Point.environment currentPoint)⟩ := by
  have derivative := field_partial initial current values vector fieldPartials direction
  rewrite [seed] at derivative
  have value : (field initial vector).eval currentPoint =
      (⟨current.inverse.a, current.inverse.c⟩ : Point Rational) := by
    change (frame expressions (transform initial.jacobian vector)).eval currentPoint = _
    rewrite [frame_eval current, seed]
    apply Point.ext <;> dsimp only [transform] <;> ring1
  have first : (⟨((fieldPartials.first.get direction).get 0).eval (Point.environment currentPoint),
      ((fieldPartials.first.get direction).get 1).eval (Point.environment currentPoint)⟩ : Point Rational) =
      ⟨(values.partials.get direction).a, (values.partials.get direction).c⟩ := by
    apply derivative.trans
    apply Point.ext <;> dsimp only [transform] <;> ring1
  have firstX := congrArg Point.x first
  have firstY := congrArg Point.y first
  dsimp only at firstX firstY
  dsimp only
  rewrite [value, firstX, firstY]
  have actual := FrameChange.inverse_coordinates_derivative current pullback sourceData sourceFactor values direction
    (targetAdmitted := targetAdmitted)
  rewrite [actual]
  apply Point.ext
  · dsimp only
    ring1
  · rfl

end FieldFrame

/-- The actual rational transport preserves every supplied nonzero initial vector at each admitted endpoint.

The same original endpoint Jacobians and their genuine stored inverses
supply cancellation. No metric frame, endpoint coincidence or angular
reading is required to exclude zero in the transported field.
-/
theorem field_nonzero {first last : Point Rational}
    {firstAdmitted : expressions.Admitted first} {lastAdmitted : expressions.Admitted last}
    (initial : RationalMap.Differential expressions first firstAdmitted)
    (current : RationalMap.Differential expressions last lastAdmitted)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (field initial vector).eval last ≠ ⟨0, 0⟩ := by
  have actual := Point.Vector.transform_nonzero initial.invertible vector nonzero
  intro zero
  have pushed := congrArg (transform current.jacobian) zero
  rewrite [field_eval initial current, pushforward initial current, Point.Vector.transform_zero] at pushed
  exact actual pushed

/-- Every supplied nonzero initial vector excludes zero along the same actual retained composed transport curve.

The original composition, curve and admitted current Jacobian remain
inputs. Genuine domain readbacks identify the actual field point; the
stored inverse-Jacobian cancellation supplies its zero exclusion.
-/
theorem field_curve_nonzero {first : Point Rational} {firstAdmitted : expressions.Admitted first}
    (initial : RationalMap.Differential expressions first firstAdmitted)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    {trajectory composite : RationalMap} {clearing : Source (Point.environment trajectory)}
    (original : Realization (field initial vector) trajectory clearing composite)
    (curve : RationalMap.Horizontal composite 0) (time : Rational) (defined : trajectory.Defined ⟨time, 0⟩)
    {currentAdmitted : expressions.Admitted (trajectory.eval ⟨time, 0⟩)}
    (current : RationalMap.Differential expressions (trajectory.eval ⟨time, 0⟩) currentAdmitted) :
    (⟨(curve.curve.point time).re, (curve.curve.point time).im⟩ : Point Rational) ≠ ⟨0, 0⟩ := by
  have point := field_curve_point initial vector original curve time defined
    (frame_defined currentAdmitted (transform initial.jacobian vector))
  exact point ▸ field_nonzero initial current vector nonzero

/-- Every supplied original composed transport curve is parallel for its same constant-Gram pullback.

The actual point and formal quotient derivative consume the supplied map
composition, horizontal views, first-partial and inverse-value caches.
The target Gram cross coefficient is unrestricted; its genuine zero
connection forms derive parallelism without a scalar-conformal assumption.
-/
theorem field_curve_parallel_gram (form : Gram Rational)
    (pullback : Field.Pullback (Field.constant form) expressions)
    {first : Point Rational} {firstAdmitted : expressions.Admitted first}
    (initial : RationalMap.Differential expressions first firstAdmitted) (vector : Point Rational)
    {trajectory composite : RationalMap} {clearing : Source (Point.environment trajectory)}
    (original : Realization (field initial vector) trajectory clearing composite)
    (path : RationalMap.Horizontal trajectory 0) (curve : RationalMap.Horizontal composite 0)
    (pathDifferential : path.curve.Differential) (curveDifferential : curve.curve.Differential)
    (fieldExpressions : RationalMap.Expressions (field initial vector))
    (pathPartials : RationalMap.FirstDerivatives)
    (pathPartialsOriginal : RationalMap.FirstDerivatives.Equations trajectory pathPartials)
    (curvePartials : RationalMap.FirstDerivatives)
    (curvePartialsOriginal : RationalMap.FirstDerivatives.Equations composite curvePartials)
    (time : Rational) (defined : trajectory.Defined ⟨time, 0⟩)
    {currentAdmitted : expressions.Admitted (trajectory.eval ⟨time, 0⟩)}
    (current : RationalMap.Differential expressions (trajectory.eval ⟨time, 0⟩) currentAdmitted)
    {inverse : RationalMap.InverseDerivatives expressions} (values : inverse.Values current)
    {targetAdmitted : (Field.constant form).Admitted current.image}
    {targetData : Field.Differential (Field.constant form) current.image targetAdmitted}
    (target : Connection targetData)
    {sourceAdmitted : pullback.source.Admitted (trajectory.eval ⟨time, 0⟩)}
    {sourceData : Field.Differential pullback.source (trajectory.eval ⟨time, 0⟩) sourceAdmitted}
    (source : Connection sourceData) :
    source.covariantDerivative ⟨(pathDifferential.tangent time).re, (pathDifferential.tangent time).im⟩
      ⟨(curve.curve.point time).re, (curve.curve.point time).im⟩
      ⟨(curveDifferential.tangent time).re, (curveDifferential.tangent time).im⟩ = ⟨0, 0⟩ := by
  have fieldDefined : (field initial vector).Defined (trajectory.eval ⟨time, 0⟩) :=
    frame_defined currentAdmitted (transform initial.jacobian vector)
  rewrite [field_curve_point initial vector original curve time defined fieldDefined,
    field_curve_tangent initial vector original path curve pathDifferential curveDifferential fieldExpressions
      pathPartials pathPartialsOriginal curvePartials curvePartialsOriginal time defined current values]
  exact field_parallel_gram form pullback initial current values target source vector
    ⟨(pathDifferential.tangent time).re, (pathDifferential.tangent time).im⟩

/-- Two actual supplied quotient transport curves preserve their original initial Gram pairing.

Both original field compositions and horizontal curve owners remain
separate inputs, including their independently retained clearing banks.
The actual Jacobian inverse cancellation and same constant target Gram
form give the full pairing law, including zero initial vectors.
-/
theorem field_curve_pairing_gram (form : Gram Rational)
    (pullback : Field.Pullback (Field.constant form) expressions)
    {first : Point Rational} {firstAdmitted : expressions.Admitted first}
    (initial : RationalMap.Differential expressions first firstAdmitted) (left right : Point Rational)
    {trajectory leftComposite rightComposite : RationalMap}
    {leftClearing rightClearing : Source (Point.environment trajectory)}
    (leftOriginal : Realization (field initial left) trajectory leftClearing leftComposite)
    (rightOriginal : Realization (field initial right) trajectory rightClearing rightComposite)
    (leftCurve : RationalMap.Horizontal leftComposite 0) (rightCurve : RationalMap.Horizontal rightComposite 0)
    (time : Rational) (defined : trajectory.Defined ⟨time, 0⟩)
    {currentAdmitted : expressions.Admitted (trajectory.eval ⟨time, 0⟩)}
    (current : RationalMap.Differential expressions (trajectory.eval ⟨time, 0⟩) currentAdmitted) :
    (pullback.source.formAt (trajectory.eval ⟨time, 0⟩)).pairing
      ⟨(leftCurve.curve.point time).re, (leftCurve.curve.point time).im⟩
      ⟨(rightCurve.curve.point time).re, (rightCurve.curve.point time).im⟩ =
        (pullback.source.formAt first).pairing left right := by
  rewrite [field_curve_point initial left leftOriginal leftCurve time defined
      (frame_defined currentAdmitted (transform initial.jacobian left)),
    field_curve_point initial right rightOriginal rightCurve time defined
      (frame_defined currentAdmitted (transform initial.jacobian right)),
    field_eval initial current, field_eval initial current]
  exact pairing_gram form pullback initial current left right

section FieldPullback

variable {target composed : RationalMap} {clearing : Source (Point.environment map)}

/-- Pull a retained composed vector field back through the same original inverse-Jacobian expressions.

The original composition witness indexes the supplied target and chart maps,
shared clearing bank and composed coordinate pair. Only the two required
inverse-matrix contractions are constructed; no composition or derivative
factory is replayed.
-/
@[expose] def pullbackField (expressions : RationalMap.Expressions map)
    (_actual : RationalMap.Composition.Realization target map clearing composed) : RationalMap :=
  ⟨RationalFunction.add (RationalFunction.mul expressions.inverse.a composed.x)
      (RationalFunction.mul expressions.inverse.b composed.y),
    RationalFunction.add (RationalFunction.mul expressions.inverse.c composed.x)
      (RationalFunction.mul expressions.inverse.d composed.y)⟩

/-- Constant composed coordinates give the complete original rational frame factory value. -/
theorem pullbackField_constant (expressions : RationalMap.Expressions map) (constant : Point Rational)
    {target : RationalMap} {clearing : Source (Point.environment map)}
    (actual : RationalMap.Composition.Realization target map clearing
      ⟨RationalFunction.constant constant.x, RationalFunction.constant constant.y⟩) :
    pullbackField expressions actual = frame expressions constant := rfl

/-- Both pulled field coordinates are defined on the genuine chart and target-field domains. -/
theorem pullbackField_defined (actual : RationalMap.Composition.Realization target map clearing composed)
    {point : Point Rational} {admitted : expressions.Admitted point}
    (data : RationalMap.Differential expressions point admitted) (targetDefined : target.Defined data.image) :
    (pullbackField expressions actual).Defined point := by
  have inverseDefined := expressions.inverse_defined point admitted.1 admitted.2
  have fieldDefined := actual.defined point admitted.1 (by rewrite [← data.image_eq]; exact targetDefined)
  exact ⟨RationalFunction.defined_add _ _ _
      (RationalFunction.defined_mul _ _ _ inverseDefined.1 fieldDefined.1)
      (RationalFunction.defined_mul _ _ _ inverseDefined.2.1 fieldDefined.2),
    RationalFunction.defined_add _ _ _
      (RationalFunction.defined_mul _ _ _ inverseDefined.2.2.1 fieldDefined.1)
      (RationalFunction.defined_mul _ _ _ inverseDefined.2.2.2 fieldDefined.2)⟩

/-- A vector field embeds in the first column without changing either original coordinate expression. -/
private abbrev column (field : RationalMap) : Matrix (RationalFunction 2) :=
  ⟨field.x, RationalFunction.constant 0, field.y, RationalFunction.constant 0⟩

/-- The two field-coordinate domains supply the same complete first-column matrix domain. -/
private theorem column_defined (field : RationalMap) (point : Point Rational) (defined : field.Defined point) :
    Matrix.RationalFunctions.Defined (column field) (Point.environment point) :=
  ⟨defined.1, RationalFunction.defined_constant _ _, defined.2, RationalFunction.defined_constant _ _⟩

/-- The pulled field reads the original inverse matrix acting on the same target-field value. -/
theorem pullbackField_eval (actual : RationalMap.Composition.Realization target map clearing composed)
    {point : Point Rational} {admitted : expressions.Admitted point}
    (data : RationalMap.Differential expressions point admitted) (targetDefined : target.Defined data.image) :
    (pullbackField expressions actual).eval point = transform data.inverse (target.eval data.image) := by
  have imageDefined : target.Defined (map.eval point) := by
    rewrite [← data.image_eq]
    exact targetDefined
  have fieldDefined := actual.defined point admitted.1 imageDefined
  have value := Matrix.RationalFunctions.eval_mul (Point.environment point) expressions.inverse (column composed)
    (expressions.inverse_defined point admitted.1 admitted.2) (column_defined composed point fieldDefined)
  have fieldValue := (actual.eval point admitted.1 imageDefined).trans (congrArg target.eval data.image_eq.symm)
  rewrite [← fieldValue, ← data.inverse_eval]
  exact Point.ext (congrArg Matrix.a value) (congrArg Matrix.c value)

/-- The actual first derivatives retain both inverse-frame variation and the genuine composed-field derivative. -/
theorem pullbackField_partial (actual : RationalMap.Composition.Realization target map clearing composed)
    {point : Point Rational} {admitted : expressions.Admitted point}
    (data : RationalMap.Differential expressions point admitted)
    {inverse : RationalMap.InverseDerivatives expressions} (values : inverse.Values data)
    (targetDefined : target.Defined data.image) (targetExpressions : RationalMap.Expressions target)
    (composedExpressions : RationalMap.Expressions composed)
    (fieldExpressions : RationalMap.Expressions (pullbackField expressions actual)) (direction : Fin 2) :
    (⟨((fieldExpressions.first.get direction).get 0).eval (Point.environment point),
      ((fieldExpressions.first.get direction).get 1).eval (Point.environment point)⟩ : Point Rational) =
      let framePart := transform (values.partials.get direction) (target.eval data.image)
      let fieldPart := transform data.inverse
        (transform (Matrix.RationalFunctions.eval (Point.environment data.image) targetExpressions.jacobian)
          (data.coordinateDerivative direction))
      ⟨framePart.x + fieldPart.x, framePart.y + fieldPart.y⟩ := by
  have imageDefined : target.Defined (map.eval point) := by
    rewrite [← data.image_eq]
    exact targetDefined
  have fieldDefined := actual.defined point admitted.1 imageDefined
  have product := Matrix.RationalFunctions.derivative_eval_mul direction (Point.environment point)
    expressions.inverse (column composed) (expressions.inverse_defined point admitted.1 admitted.2)
    (column_defined composed point fieldDefined)
  have value := (actual.eval point admitted.1 imageDefined).trans (congrArg target.eval data.image_eq.symm)
  have first := actual.first_compose targetExpressions expressions composedExpressions point admitted.1
    imageDefined direction 0
  have second := actual.first_compose targetExpressions expressions composedExpressions point admitted.1
    imageDefined direction 1
  rewrite [← values.original direction] at product
  have derivative : (⟨((composedExpressions.first.get direction).get 0).eval (Point.environment point),
      ((composedExpressions.first.get direction).get 1).eval (Point.environment point)⟩ : Point Rational) =
      transform (Matrix.RationalFunctions.eval (Point.environment data.image) targetExpressions.jacobian)
        (data.coordinateDerivative direction) := by
    rewrite [data.image_eq, targetExpressions.jacobian_eq, data.coordinateDerivative_eq direction]
    exact Point.ext first second
  rewrite [fieldExpressions.first_eq direction 0, fieldExpressions.first_eq direction 1,
    Point.environment_zero, Point.environment_one]
  have actualProduct := congrArg (fun matrix : Matrix Rational =>
    (⟨matrix.a, matrix.c⟩ : Point Rational)) product
  change (⟨((pullbackField expressions actual).x.derivative direction).eval (Point.environment point),
      ((pullbackField expressions actual).y.derivative direction).eval (Point.environment point)⟩ : Point Rational) =
    let framePart := transform (values.partials.get direction) (composed.eval point)
    let fieldPart := transform (Matrix.RationalFunctions.eval (Point.environment point) expressions.inverse)
      (⟨(composed.x.derivative direction).eval (Point.environment point),
        (composed.y.derivative direction).eval (Point.environment point)⟩ : Point Rational)
    (⟨framePart.x + fieldPart.x, framePart.y + fieldPart.y⟩ : Point Rational) at actualProduct
  have firstOriginal := composedExpressions.first_eq direction 0
  have secondOriginal := composedExpressions.first_eq direction 1
  change (composedExpressions.first.get direction).get 0 = composed.x.derivative direction at firstOriginal
  change (composedExpressions.first.get direction).get 1 = composed.y.derivative direction at secondOriginal
  rewrite [← firstOriginal, ← secondOriginal, data.inverse_eval] at actualProduct
  change _ = let framePart := transform (values.partials.get direction) (composed.eval point)
    let fieldPart := transform data.inverse
      (⟨((composedExpressions.first.get direction).get 0).eval (Point.environment point),
        ((composedExpressions.first.get direction).get 1).eval (Point.environment point)⟩ : Point Rational)
    (⟨framePart.x + fieldPart.x, framePart.y + fieldPart.y⟩ : Point Rational) at actualProduct
  exact actualProduct.trans (by rewrite [value, derivative]; rfl)

/-- The supplied field Jacobian gives the actual product-rule derivative along every original source velocity. -/
theorem pullbackField_derivative (actual : RationalMap.Composition.Realization target map clearing composed)
    {point : Point Rational} {admitted : expressions.Admitted point}
    (data : RationalMap.Differential expressions point admitted)
    {inverse : RationalMap.InverseDerivatives expressions} (values : inverse.Values data)
    (targetDefined : target.Defined data.image) (targetExpressions : RationalMap.Expressions target)
    (composedExpressions : RationalMap.Expressions composed)
    (fieldExpressions : RationalMap.Expressions (pullbackField expressions actual)) (velocity : Point Rational) :
    transform (Matrix.RationalFunctions.eval (Point.environment point) fieldExpressions.jacobian) velocity =
      let framePart := transform (values.along velocity) (target.eval data.image)
      let fieldPart := transform data.inverse
        (transform (Matrix.RationalFunctions.eval (Point.environment data.image) targetExpressions.jacobian)
          (transform data.jacobian velocity))
      ⟨framePart.x + fieldPart.x, framePart.y + fieldPart.y⟩ := by
  have first := pullbackField_partial actual data values targetDefined targetExpressions composedExpressions
    fieldExpressions 0
  have second := pullbackField_partial actual data values targetDefined targetExpressions composedExpressions
    fieldExpressions 1
  have combined := congrArg₂ (fun first second : Point Rational =>
    (⟨first.x * velocity.x + second.x * velocity.y,
      first.y * velocity.x + second.y * velocity.y⟩ : Point Rational)) first second
  have original : transform (Matrix.RationalFunctions.eval (Point.environment point) fieldExpressions.jacobian)
      velocity =
      (⟨((fieldExpressions.first.get 0).get 0).eval (Point.environment point) * velocity.x +
          ((fieldExpressions.first.get 1).get 0).eval (Point.environment point) * velocity.y,
        ((fieldExpressions.first.get 0).get 1).eval (Point.environment point) * velocity.x +
          ((fieldExpressions.first.get 1).get 1).eval (Point.environment point) * velocity.y⟩ : Point Rational) := by
    rewrite [fieldExpressions.jacobian_eq]
    rfl
  exact original.trans (combined.trans (by
    apply Point.ext <;>
      dsimp only [RationalMap.InverseDerivatives.Values.along, RationalMap.Differential.coordinateDerivative,
        transform, Matrix.add, Matrix.scalarScale]
    all_goals
      simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2).val = 0 by rfl),
        ite_eq_right (show ¬ (1 : Fin 2).val = 0 by decide)]
      ring1))

/-- The genuine pulled field jets push forward to the retained target-field derivative.

The original differentiated inverse identity cancels frame variation.
The remaining derivative is the actual target Jacobian applied to the
original mapped velocity; no derivative of a pointwise equality is inferred.
-/
theorem pullbackField_pushforwardDerivative
    (actual : RationalMap.Composition.Realization target map clearing composed)
    {point : Point Rational} {admitted : expressions.Admitted point}
    (data : RationalMap.Differential expressions point admitted)
    {inverse : RationalMap.InverseDerivatives expressions} (values : inverse.Values data)
    (targetDefined : target.Defined data.image) (targetExpressions : RationalMap.Expressions target)
    (composedExpressions : RationalMap.Expressions composed)
    (fieldExpressions : RationalMap.Expressions (pullbackField expressions actual)) (velocity : Point Rational) :
    data.pushforwardDerivative velocity ((pullbackField expressions actual).eval point)
      (transform (Matrix.RationalFunctions.eval (Point.environment point) fieldExpressions.jacobian) velocity) =
        transform (Matrix.RationalFunctions.eval (Point.environment data.image) targetExpressions.jacobian)
          (transform data.jacobian velocity) := by
  let field := target.eval data.image
  let derivative := transform (Matrix.RationalFunctions.eval (Point.environment data.image) targetExpressions.jacobian)
    (transform data.jacobian velocity)
  rewrite [pullbackField_eval actual data targetDefined,
    pullbackField_derivative actual data values targetDefined targetExpressions composedExpressions fieldExpressions]
  have split : data.pushforwardDerivative velocity (transform data.inverse field)
      (let framePart := transform (values.along velocity) field
       let fieldPart := transform data.inverse derivative
       ⟨framePart.x + fieldPart.x, framePart.y + fieldPart.y⟩) =
      let constantPart := data.pushforwardDerivative velocity (transform data.inverse field)
        (transform (values.along velocity) field)
      let fieldPart := transform (Matrix.mul data.jacobian data.inverse) derivative
      (⟨constantPart.x + fieldPart.x, constantPart.y + fieldPart.y⟩ : Point Rational) := by
    apply Point.ext <;> dsimp only [RationalMap.Differential.pushforwardDerivative, transform, Matrix.mul]
    all_goals ring1
  rewrite [frame_pushforwardDerivative data values field velocity, data.mul_inverse,
    Point.Vector.transform_identity] at split
  exact split.trans (by
    apply Point.ext
    · change 0 + derivative.x = derivative.x
      ring1
    · change 0 + derivative.y = derivative.y
      ring1)

/-- Actual rational field jets intertwine the original source and target covariant derivatives.

Both metric differentials and connections belong to the genuine admitted
chart pullback. The supplied composition and inverse-derivative banks derive
the field value and formal derivative used in this same connection law.
This transforms an arbitrary field; it does not construct a parallel solution.
-/
theorem pullbackField_covariantDerivative {metric : Field}
    (actual : RationalMap.Composition.Realization target map clearing composed)
    (pullback : Field.Pullback metric expressions)
    {point : Point Rational} {admitted : expressions.Admitted point}
    (data : RationalMap.Differential expressions point admitted)
    {inverse : RationalMap.InverseDerivatives expressions} (values : inverse.Values data)
    (targetDefined : target.Defined data.image) (targetExpressions : RationalMap.Expressions target)
    (composedExpressions : RationalMap.Expressions composed)
    (fieldExpressions : RationalMap.Expressions (pullbackField expressions actual))
    {targetAdmitted : metric.Admitted data.image}
    {targetData : Field.Differential metric data.image targetAdmitted} (targetConnection : Connection targetData)
    {sourceAdmitted : pullback.source.Admitted point}
    {sourceData : Field.Differential pullback.source point sourceAdmitted} (sourceConnection : Connection sourceData)
    (velocity : Point Rational) :
    transform data.jacobian (sourceConnection.covariantDerivative velocity
      ((pullbackField expressions actual).eval point)
      (transform (Matrix.RationalFunctions.eval (Point.environment point) fieldExpressions.jacobian) velocity)) =
        targetConnection.covariantDerivative (transform data.jacobian velocity) (target.eval data.image)
          (transform (Matrix.RationalFunctions.eval (Point.environment data.image) targetExpressions.jacobian)
            (transform data.jacobian velocity)) := by
  have original := pullback_covariantDerivative pullback data targetConnection sourceConnection velocity
    ((pullbackField expressions actual).eval point)
    (transform (Matrix.RationalFunctions.eval (Point.environment point) fieldExpressions.jacobian) velocity)
  have pushed : transform data.jacobian ((pullbackField expressions actual).eval point) = target.eval data.image := by
    rewrite [pullbackField_eval actual data targetDefined, ← Point.Vector.transform_mul, data.mul_inverse,
      Point.Vector.transform_identity]
    rfl
  rewrite [pushed, pullbackField_pushforwardDerivative actual data values targetDefined targetExpressions
    composedExpressions fieldExpressions velocity] at original
  exact original

end FieldPullback

end Transport

end Purelib.Geometry.Plane.Metric.Connection

namespace Purelib.Geometry.Plane.Metric.Connection.Transport

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- Multiply the retained scalar normalizer, quadratic rotation coordinates and original initial-frame vector.

This is an actual rational map in the original quadratic parameter. Its
four coordinate factors are constructed once; no curve, preparation,
Newton iteration or rotation factory is run by this operation.
-/
@[expose] def frameCoordinates {parameter : Rational} (normalizer : RationalFunction 2)
    (rotation : RationalMap) (initial : Pair Rational parameter) : RationalMap :=
  let real := RationalFunction.add
    (RationalFunction.mul rotation.x (RationalFunction.constant initial.re))
    (RationalFunction.mul rotation.y (RationalFunction.constant (-parameter * initial.im)))
  let imaginary := RationalFunction.add
    (RationalFunction.mul rotation.x (RationalFunction.constant initial.im))
    (RationalFunction.mul rotation.y (RationalFunction.constant initial.re))
  ⟨RationalFunction.mul normalizer real, RationalFunction.mul normalizer imaginary⟩

/-- Apply the genuine rational inverse triangular metric frame to supplied retained frame coordinates.

The lower coordinate is divided by the original density once and reused
by both output coordinates. The first metric coefficient remains its true
divisor; no rational square root or constant metric shape is substituted.
-/
@[expose] def frameField (metric : Field) (density : RationalFunction 2) (coordinates : RationalMap) : RationalMap :=
  let second := RationalFunction.div coordinates.y density
  let first := RationalFunction.div
    (RationalFunction.sub coordinates.x (RationalFunction.mul metric.xy second)) metric.xx
  ⟨first, second⟩

variable {parameter : Rational} {normalizer density : RationalFunction 2} {rotation coordinates : RationalMap}
  {initial : Pair Rational parameter} {metric : Field} {point : Point Rational}

/-- The original normalizer and rotation domains define their actual rational frame-coordinate product. -/
theorem frameCoordinates_defined
    (normalizerDefined : normalizer.Defined (Point.environment point)) (rotationDefined : rotation.Defined point) :
    (frameCoordinates normalizer rotation initial).Defined point := by
  constructor
  · apply RationalFunction.defined_mul _ _ _ normalizerDefined
    exact RationalFunction.defined_add _ _ _
      (RationalFunction.defined_mul _ _ _ rotationDefined.1 (RationalFunction.defined_constant _ _))
      (RationalFunction.defined_mul _ _ _ rotationDefined.2 (RationalFunction.defined_constant _ _))
  · apply RationalFunction.defined_mul _ _ _ normalizerDefined
    exact RationalFunction.defined_add _ _ _
      (RationalFunction.defined_mul _ _ _ rotationDefined.1 (RationalFunction.defined_constant _ _))
      (RationalFunction.defined_mul _ _ _ rotationDefined.2 (RationalFunction.defined_constant _ _))

/-- The actual coordinate product evaluates to the same retained scalar and quadratic factors. -/
theorem frameCoordinates_eval
    (_normalizerDefined : normalizer.Defined (Point.environment point)) (rotationDefined : rotation.Defined point) :
    (frameCoordinates normalizer rotation initial).eval point =
      let value := Pair.scale (normalizer.eval (Point.environment point))
        ((⟨(rotation.eval point).x, (rotation.eval point).y⟩ : Pair Rational parameter) * initial)
      (⟨value.re, value.im⟩ : Point Rational) := by
  have real := dot_eval rotation.x rotation.y initial.re (-parameter * initial.im)
    (Point.environment point) rotationDefined.1 rotationDefined.2
  have imaginary := dot_eval rotation.x rotation.y initial.im initial.re
    (Point.environment point) rotationDefined.1 rotationDefined.2
  apply Point.ext
  · dsimp only [frameCoordinates, RationalMap.eval]
    rewrite [RationalFunction.eval_mul, real]
    dsimp only [Pair.scale, Pair.mul_re, RationalMap.eval]
    ring1
  · dsimp only [frameCoordinates, RationalMap.eval]
    rewrite [RationalFunction.eval_mul, imaginary]
    rfl

/-- Actual metric, density and supplied coordinate domains define the inverse-frame field. -/
theorem frameField_defined (metricDefined : metric.Defined point)
    (_densityDefined : density.Defined (Point.environment point)) (coordinatesDefined : coordinates.Defined point)
    (firstNonzero : metric.xx.eval (Point.environment point) ≠ 0)
    (densityNonzero : density.eval (Point.environment point) ≠ 0) :
    (frameField metric density coordinates).Defined point := by
  have second : (RationalFunction.div coordinates.y density).Defined (Point.environment point) :=
    RationalFunction.defined_div _ _ _ coordinatesDefined.2 densityNonzero
  exact ⟨RationalFunction.defined_div _ _ _
    (RationalFunction.defined_sub _ _ _ coordinatesDefined.1
      (RationalFunction.defined_mul _ _ _ metricDefined.2.1 second)) firstNonzero, second⟩

/-- The inverse-frame field solves the original triangular coordinate equations on their genuine domains. -/
theorem frameField_coordinates (metricDefined : metric.Defined point)
    (densityDefined : density.Defined (Point.environment point)) (coordinatesDefined : coordinates.Defined point)
    (firstNonzero : metric.xx.eval (Point.environment point) ≠ 0)
    (densityNonzero : density.eval (Point.environment point) ≠ 0) :
    transform (⟨metric.xx.eval (Point.environment point), metric.xy.eval (Point.environment point), 0,
      density.eval (Point.environment point)⟩ : Matrix Rational)
        ((frameField metric density coordinates).eval point) = coordinates.eval point := by
  have second : (RationalFunction.div coordinates.y density).Defined (Point.environment point) :=
    RationalFunction.defined_div _ _ _ coordinatesDefined.2 densityNonzero
  have first : ((frameField metric density coordinates).eval point).x =
      (coordinates.x.eval (Point.environment point) - metric.xy.eval (Point.environment point) *
        (coordinates.y.eval (Point.environment point) / density.eval (Point.environment point))) /
          metric.xx.eval (Point.environment point) := by
    dsimp only [frameField, RationalMap.eval]
    rewrite [RationalFunction.eval_div _ _ _ metricDefined.1 firstNonzero,
      RationalFunction.eval_sub _ _ _ coordinatesDefined.1
        (RationalFunction.defined_mul _ _ _ metricDefined.2.1 second),
      RationalFunction.eval_mul,
      RationalFunction.eval_div _ _ _ densityDefined densityNonzero]
    rfl
  have last : ((frameField metric density coordinates).eval point).y =
      coordinates.y.eval (Point.environment point) / density.eval (Point.environment point) :=
    RationalFunction.eval_div _ _ _ densityDefined densityNonzero
  rewrite [show (frameField metric density coordinates).eval point =
    ⟨((frameField metric density coordinates).eval point).x,
      ((frameField metric density coordinates).eval point).y⟩ from rfl, first, last]
  apply Point.ext
  · dsimp only [transform, RationalMap.eval]
    have cancel := Fraction.Field.div_mul_cancel_of_ne
      (coordinates.x.eval (Point.environment point) - metric.xy.eval (Point.environment point) *
        (coordinates.y.eval (Point.environment point) / density.eval (Point.environment point)))
      (metric.xx.eval (Point.environment point)) firstNonzero
    calc
      _ = ((coordinates.x.eval (Point.environment point) - metric.xy.eval (Point.environment point) *
        (coordinates.y.eval (Point.environment point) / density.eval (Point.environment point))) /
          metric.xx.eval (Point.environment point)) * metric.xx.eval (Point.environment point) +
            metric.xy.eval (Point.environment point) *
              (coordinates.y.eval (Point.environment point) / density.eval (Point.environment point)) := by ring1
      _ = _ := by rewrite [cancel]; ring1
  · dsimp only [transform, RationalMap.eval]
    exact (show 0 * _ + density.eval (Point.environment point) *
        (coordinates.y.eval (Point.environment point) / density.eval (Point.environment point)) =
          (coordinates.y.eval (Point.environment point) / density.eval (Point.environment point)) *
            density.eval (Point.environment point) by ring1).trans
      (Fraction.Field.div_mul_cancel_of_ne _ _ densityNonzero)

/-- The original quotient derivative solves the differentiated scalar product equation. -/
private theorem quotient_jet (direction : Fin 2) (environment : Fin 2 → Rational)
    (numerator denominator : RationalFunction 2) (numeratorDefined : numerator.Defined environment)
    (denominatorDefined : denominator.Defined environment) (nonzero : denominator.eval environment ≠ 0) :
    denominator.eval environment *
      ((RationalFunction.div numerator denominator).derivative direction).eval environment +
      (denominator.derivative direction).eval environment *
        (RationalFunction.div numerator denominator).eval environment =
          (numerator.derivative direction).eval environment := by
  rewrite [RationalFunction.derivative_eval_div _ _ _ _ numeratorDefined denominatorDefined nonzero,
    RationalFunction.eval_div _ _ _ denominatorDefined nonzero]
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  have square := Fraction.Field.mul_ne_zero_direct nonzero nonzero
  calc
    _ = (((numerator.derivative direction).eval environment * denominator.eval environment -
          numerator.eval environment * (denominator.derivative direction).eval environment) /
            (denominator.eval environment * denominator.eval environment)) *
              (denominator.eval environment * denominator.eval environment) +
        (denominator.derivative direction).eval environment *
          ((numerator.eval environment / denominator.eval environment) * denominator.eval environment) := by ring1
    _ = _ := by rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ square,
      Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]; ring1

/-- The actual inverse-frame partial satisfies the full differentiated triangular equations.

Every derivative is the formal derivative of the displayed rational
factory. The two quotient product rules retain both metric and density
partials, including their action on the original field value.
-/
theorem frameField_partial (metricDefined : metric.Defined point)
    (densityDefined : density.Defined (Point.environment point)) (coordinatesDefined : coordinates.Defined point)
    (firstNonzero : metric.xx.eval (Point.environment point) ≠ 0)
    (densityNonzero : density.eval (Point.environment point) ≠ 0) (direction : Fin 2) :
    let value := (frameField metric density coordinates).eval point
    let first := transform
      (⟨(metric.xx.derivative direction).eval (Point.environment point),
        (metric.xy.derivative direction).eval (Point.environment point), 0,
        (density.derivative direction).eval (Point.environment point)⟩ : Matrix Rational) value
    let last := transform
      (⟨metric.xx.eval (Point.environment point), metric.xy.eval (Point.environment point), 0,
        density.eval (Point.environment point)⟩ : Matrix Rational)
      ⟨((frameField metric density coordinates).x.derivative direction).eval (Point.environment point),
        ((frameField metric density coordinates).y.derivative direction).eval (Point.environment point)⟩
    (⟨first.x + last.x, first.y + last.y⟩ : Point Rational) =
      ⟨(coordinates.x.derivative direction).eval (Point.environment point),
        (coordinates.y.derivative direction).eval (Point.environment point)⟩ := by
  let second := RationalFunction.div coordinates.y density
  let numerator := RationalFunction.sub coordinates.x (RationalFunction.mul metric.xy second)
  have secondDefined : second.Defined (Point.environment point) :=
    RationalFunction.defined_div _ _ _ coordinatesDefined.2 densityNonzero
  have numeratorDefined : numerator.Defined (Point.environment point) :=
    RationalFunction.defined_sub _ _ _ coordinatesDefined.1
      (RationalFunction.defined_mul _ _ _ metricDefined.2.1 secondDefined)
  have lower := quotient_jet direction (Point.environment point) coordinates.y density
    coordinatesDefined.2 densityDefined densityNonzero
  have upper := quotient_jet direction (Point.environment point) numerator metric.xx
    numeratorDefined metricDefined.1 firstNonzero
  have numeratorPartial : (numerator.derivative direction).eval (Point.environment point) =
      (coordinates.x.derivative direction).eval (Point.environment point) -
        ((metric.xy.derivative direction).eval (Point.environment point) * second.eval (Point.environment point) +
          metric.xy.eval (Point.environment point) * (second.derivative direction).eval (Point.environment point)) := by
    dsimp only [numerator]
    rewrite [RationalFunction.derivative_eval_sub _ _ _ _ coordinatesDefined.1
      (RationalFunction.defined_mul _ _ _ metricDefined.2.1 secondDefined),
      RationalFunction.derivative_eval_mul _ _ _ _ metricDefined.2.1 secondDefined]
    rfl
  rewrite [numeratorPartial] at upper
  dsimp only [frameField, RationalMap.eval, transform]
  apply Point.ext
  · change (metric.xx.derivative direction).eval (Point.environment point) *
        (RationalFunction.div numerator metric.xx).eval (Point.environment point) +
      (metric.xy.derivative direction).eval (Point.environment point) * second.eval (Point.environment point) +
      (metric.xx.eval (Point.environment point) *
        ((RationalFunction.div numerator metric.xx).derivative direction).eval (Point.environment point) +
      metric.xy.eval (Point.environment point) * (second.derivative direction).eval (Point.environment point)) = _
    calc
      _ = (metric.xx.eval (Point.environment point) *
          ((RationalFunction.div numerator metric.xx).derivative direction).eval (Point.environment point) +
        (metric.xx.derivative direction).eval (Point.environment point) *
          (RationalFunction.div numerator metric.xx).eval (Point.environment point)) +
        ((metric.xy.derivative direction).eval (Point.environment point) * second.eval (Point.environment point) +
          metric.xy.eval (Point.environment point) * (second.derivative direction).eval (Point.environment point)) := by
            ring1
      _ = _ := by rewrite [upper]; ring1
  · change 0 * _ + (density.derivative direction).eval (Point.environment point) * second.eval _ +
      (0 * _ + density.eval (Point.environment point) * (second.derivative direction).eval _) = _
    exact (show _ = density.eval (Point.environment point) * (second.derivative direction).eval _ +
      (density.derivative direction).eval (Point.environment point) * second.eval _ by ring1).trans lower

/-- The coordinate product's actual formal first jet keeps the scalar and angular derivatives separately. -/
theorem frameCoordinates_partial
    (normalizerDefined : normalizer.Defined (Point.environment point)) (rotationDefined : rotation.Defined point)
    (direction : Fin 2) :
    (⟨((frameCoordinates normalizer rotation initial).x.derivative direction).eval (Point.environment point),
      ((frameCoordinates normalizer rotation initial).y.derivative direction).eval (Point.environment point)⟩ :
        Point Rational) =
      let position : Pair Rational parameter := ⟨(rotation.eval point).x, (rotation.eval point).y⟩
      let rate : Pair Rational parameter :=
        ⟨(rotation.x.derivative direction).eval (Point.environment point),
          (rotation.y.derivative direction).eval (Point.environment point)⟩
      let value := Pair.scale ((normalizer.derivative direction).eval (Point.environment point)) (position * initial) +
        Pair.scale (normalizer.eval (Point.environment point)) (rate * initial)
      (⟨value.re, value.im⟩ : Point Rational) := by
  have realDefined : (RationalFunction.add
      (RationalFunction.mul rotation.x (RationalFunction.constant initial.re))
      (RationalFunction.mul rotation.y (RationalFunction.constant (-parameter * initial.im)))).Defined
        (Point.environment point) :=
    RationalFunction.defined_add _ _ _
      (RationalFunction.defined_mul _ _ _ rotationDefined.1 (RationalFunction.defined_constant _ _))
      (RationalFunction.defined_mul _ _ _ rotationDefined.2 (RationalFunction.defined_constant _ _))
  have imaginaryDefined : (RationalFunction.add
      (RationalFunction.mul rotation.x (RationalFunction.constant initial.im))
      (RationalFunction.mul rotation.y (RationalFunction.constant initial.re))).Defined (Point.environment point) :=
    RationalFunction.defined_add _ _ _
      (RationalFunction.defined_mul _ _ _ rotationDefined.1 (RationalFunction.defined_constant _ _))
      (RationalFunction.defined_mul _ _ _ rotationDefined.2 (RationalFunction.defined_constant _ _))
  apply Point.ext
  · dsimp only [frameCoordinates]
    rewrite [RationalFunction.derivative_eval_mul _ _ _ _ normalizerDefined realDefined,
      dot_eval _ _ _ _ _ rotationDefined.1 rotationDefined.2,
      dot_partial _ _ _ _ _ rotationDefined.1 rotationDefined.2]
    dsimp only [Pair.scale, Pair.add_re, Pair.mul_re, RationalMap.eval]
    ring1
  · dsimp only [frameCoordinates]
    rewrite [RationalFunction.derivative_eval_mul _ _ _ _ normalizerDefined imaginaryDefined,
      dot_eval _ _ _ _ _ rotationDefined.1 rotationDefined.2,
      dot_partial _ _ _ _ _ rotationDefined.1 rotationDefined.2]
    dsimp only [Pair.scale, Pair.add_im, Pair.mul_im, RationalMap.eval]

/-- The two supplied Jacobian caches give the full scalar-times-rotation directional derivative. -/
theorem frameCoordinates_derivative
    (normalizerDefined : normalizer.Defined (Point.environment point)) (rotationDefined : rotation.Defined point)
    (rotationExpressions : RationalMap.Expressions rotation)
    (coordinatesExpressions : RationalMap.Expressions (frameCoordinates normalizer rotation initial))
    (velocity : Point Rational) :
    transform (Matrix.RationalFunctions.eval (Point.environment point) coordinatesExpressions.jacobian) velocity =
      let position : Pair Rational parameter := ⟨(rotation.eval point).x, (rotation.eval point).y⟩
      let actual := transform (Matrix.RationalFunctions.eval (Point.environment point) rotationExpressions.jacobian)
        velocity
      let rate : Pair Rational parameter := ⟨actual.x, actual.y⟩
      let scalar := (normalizer.derivative 0).eval (Point.environment point) * velocity.x +
        (normalizer.derivative 1).eval (Point.environment point) * velocity.y
      let value := Pair.scale scalar (position * initial) +
        Pair.scale (normalizer.eval (Point.environment point)) (rate * initial)
      (⟨value.re, value.im⟩ : Point Rational) := by
  have p0 := frameCoordinates_partial (initial := initial) normalizerDefined rotationDefined 0
  have p1 := frameCoordinates_partial (initial := initial) normalizerDefined rotationDefined 1
  have x0 := congrArg Point.x p0
  have x1 := congrArg Point.x p1
  have y0 := congrArg Point.y p0
  have y1 := congrArg Point.y p1
  dsimp only at x0 x1 y0 y1 ⊢
  rewrite [coordinatesExpressions.jacobian_eq, rotationExpressions.jacobian_eq,
    coordinatesExpressions.first_eq 0 0, coordinatesExpressions.first_eq 0 1,
    coordinatesExpressions.first_eq 1 0, coordinatesExpressions.first_eq 1 1,
    rotationExpressions.first_eq 0 0, rotationExpressions.first_eq 0 1,
    rotationExpressions.first_eq 1 0, rotationExpressions.first_eq 1 1]
  dsimp only [Matrix.RationalFunctions.eval, Matrix.map, transform, Point.environment]
  apply Point.ext
  · simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2).val = 0 by rfl),
      ite_eq_right (show ¬ (1 : Fin 2).val = 0 by decide)]
    rewrite [x0, x1]
    dsimp only [Pair.scale, Pair.add_re, Pair.mul_re, RationalMap.eval] at *
    ring1
  · simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2).val = 0 by rfl),
      ite_eq_right (show ¬ (1 : Fin 2).val = 0 by decide)]
    rewrite [y0, y1]
    dsimp only [Pair.scale, Pair.add_im, Pair.mul_im, RationalMap.eval] at *
    ring1

section MetricFrame

variable {admitted : metric.Admitted point} (data : Field.Differential metric point admitted)
  (factor : Field.DeterminantFactor metric parameter density)
  (frame : Gram.Frame data.form (factor.parameterMap data) (⟨1, 0⟩ : Point Rational))

include factor frame

/-- The actual rational field reads the same original retained frame inverse on its admitted metric domain. -/
theorem frameField_position (coordinatesDefined : coordinates.Defined point) :
    transform frame.map.matrix ((frameField metric density coordinates).eval point) = coordinates.eval point := by
  have first := congrArg (fun form : Gram Rational => form.matrix.a) data.form_eq
  have mixed := congrArg (fun form : Gram Rational => form.matrix.b) data.form_eq
  change data.form.matrix.a = metric.xx.eval (Point.environment point) at first
  change data.form.matrix.b = metric.xy.eval (Point.environment point) at mixed
  rewrite [factor.frame_matrix data frame, first, mixed]
  exact frameField_coordinates admitted.1 (factor.density_defined point admitted) coordinatesDefined
    (first ▸ data.positive.1.ne') (factor.density_positive point admitted).ne'

/-- The constructed physical metric norm has its actual retained normalizer and rotation factors.

The same original initial-frame vector and common quadratic parameter
remain explicit. Unit norm of the rotation is not assumed: any genuine
rotation magnitude defect is retained by the displayed exact equality.
-/
theorem frameField_norm (normalizerDefined : normalizer.Defined (Point.environment point))
    (rotationDefined : rotation.Defined point) :
    data.form.matrix.a * data.form.quadrance
      ((frameField metric density (frameCoordinates normalizer rotation initial)).eval point) =
        (normalizer.eval (Point.environment point)) ^ 2 *
          (⟨(rotation.eval point).x, (rotation.eval point).y⟩ : Pair Rational parameter).norm * initial.norm := by
  let value := (frameField metric density (frameCoordinates normalizer rotation initial)).eval point
  have pairing := frame.pairing value value
  have quadrance : frame.quadrance = data.form.matrix.a := by
    rewrite [frame.quadrance_eq]
    dsimp only [Gram.quadrance, Gram.pairing]
    ring1
  have position := frameField_position data factor frame
    (frameCoordinates_defined (initial := initial) normalizerDefined rotationDefined)
  rewrite [frameCoordinates_eval normalizerDefined rotationDefined] at position
  rewrite [quadrance] at pairing
  have actual : (⟨(transform frame.map.matrix value).x,
      (transform frame.map.matrix value).y⟩ : Pair Rational parameter) =
      Pair.scale (normalizer.eval (Point.environment point))
        ((⟨(rotation.eval point).x, (rotation.eval point).y⟩ : Pair Rational parameter) * initial) := by
    rewrite [position]
    rfl
  change (⟨(transform frame.map.matrix value).x,
    (transform frame.map.matrix value).y⟩ : Pair Rational parameter).norm = _ at pairing
  rewrite [actual, Pair.norm_scale, Pair.norm_mul] at pairing
  exact pairing.symm.trans (by ring1)

/-- Genuine coordinate jets differentiate the inverse-frame field through the same retained metric frame.

The density first jet follows from the original determinant factor and
connection. Both Jacobians are the supplied expression caches of their
same rational maps; no derivative is inferred from a pointwise identity.
-/
theorem frameField_derivative (connection : Connection data)
    (coordinatesDefined : coordinates.Defined point)
    (coordinateExpressions : RationalMap.Expressions coordinates)
    (fieldExpressions : RationalMap.Expressions (frameField metric density coordinates)) (velocity : Point Rational) :
    let value := (frameField metric density coordinates).eval point
    let before := transform (Frame.variation connection frame velocity) value
    let after := transform frame.map.matrix
      (transform (Matrix.RationalFunctions.eval (Point.environment point) fieldExpressions.jacobian) velocity)
    (⟨before.x + after.x, before.y + after.y⟩ : Point Rational) =
      transform (Matrix.RationalFunctions.eval (Point.environment point) coordinateExpressions.jacobian) velocity := by
  have first := congrArg (fun form : Gram Rational => form.matrix.a) data.form_eq
  have mixed := congrArg (fun form : Gram Rational => form.matrix.b) data.form_eq
  change data.form.matrix.a = metric.xx.eval (Point.environment point) at first
  change data.form.matrix.b = metric.xy.eval (Point.environment point) at mixed
  have densityDefined := factor.density_defined point admitted
  have densityNonzero := (factor.density_positive point admitted).ne'
  have firstNonzero := first ▸ data.positive.1.ne'
  have p0 := frameField_partial admitted.1 densityDefined coordinatesDefined firstNonzero densityNonzero 0
  have p1 := frameField_partial admitted.1 densityDefined coordinatesDefined firstNonzero densityNonzero 1
  have d0 := Scaled.density_derivative factor.factorization data connection densityDefined 0
  have d1 := Scaled.density_derivative factor.factorization data connection densityDefined 1
  have densityMatrix := congrArg Matrix.d (factor.frame_matrix data frame)
  change frame.map.matrix.d = density.eval (Point.environment point) at densityMatrix
  dsimp only at p0 p1 ⊢
  have x0 := congrArg Point.x p0
  have x1 := congrArg Point.x p1
  have y0 := congrArg Point.y p0
  have y1 := congrArg Point.y p1
  dsimp only [transform] at x0 x1 y0 y1
  rewrite [fieldExpressions.jacobian_eq, coordinateExpressions.jacobian_eq,
    fieldExpressions.first_eq 0 0, fieldExpressions.first_eq 0 1,
    fieldExpressions.first_eq 1 0, fieldExpressions.first_eq 1 1,
    coordinateExpressions.first_eq 0 0, coordinateExpressions.first_eq 0 1,
    coordinateExpressions.first_eq 1 0, coordinateExpressions.first_eq 1 1,
    Point.environment_zero, Point.environment_one, factor.frame_matrix data frame, first, mixed]
  have factorValue : (factor.parameterMap data).factor = density.eval (Point.environment point) := rfl
  rewrite [factorValue]
  dsimp only [Frame.variation, Field.Differential.firstVariation]
  rewrite [data.first_original 0, data.first_original 1, densityMatrix]
  dsimp only [Field.derivative, Field.differentiate, Field.coefficientMatrix, transform,
    Matrix.RationalFunctions.eval, Matrix.map, Matrix.add, Matrix.scalarScale, Point.environment]
  apply Point.ext
  · dsimp only
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2).val = 0 by rfl)]
    change _ = (coordinates.x.derivative 0).eval (Point.environment point) * velocity.x +
      (coordinates.x.derivative 1).eval (Point.environment point) * velocity.y
    rewrite [← x0, ← x1]
    ring1
  · dsimp only
    rewrite [d0] at y0
    rewrite [d1] at y1
    simp only [-eq_self, -iff_self, ite_eq_right (show ¬ (1 : Fin 2).val = 0 by decide)]
    change _ = (coordinates.y.derivative 0).eval (Point.environment point) * velocity.x +
      (coordinates.y.derivative 1).eval (Point.environment point) * velocity.y
    rewrite [← y0, ← y1]
    dsimp only [Connection.along, Matrix.add, Matrix.scalarScale, Matrix.trace]
    ring1

/-- The rational physical field has both its genuine radial and angular covariant defects.

Metric and density first jets derive the inverse-frame product rule. The
scalar normalizer and rotation retain their independent expression and
derivative owners; neither a parallel equation nor either defect's
vanishing is assumed.
-/
theorem frameField_covariantDerivative (connection : Connection data)
    (normalizerDefined : normalizer.Defined (Point.environment point)) (rotationDefined : rotation.Defined point)
    (rotationExpressions : RationalMap.Expressions rotation)
    (coordinatesExpressions : RationalMap.Expressions (frameCoordinates normalizer rotation initial))
    (fieldExpressions : RationalMap.Expressions
      (frameField metric density (frameCoordinates normalizer rotation initial))) (velocity : Point Rational) :
    let scalar := normalizer.eval (Point.environment point)
    let scalarRate := (normalizer.derivative 0).eval (Point.environment point) * velocity.x +
      (normalizer.derivative 1).eval (Point.environment point) * velocity.y
    let position : Pair Rational parameter := ⟨(rotation.eval point).x, (rotation.eval point).y⟩
    let derivative := transform (Matrix.RationalFunctions.eval (Point.environment point) rotationExpressions.jacobian)
      velocity
    let rate : Pair Rational parameter := ⟨derivative.x, derivative.y⟩
    let radial := scalarRate - (data.firstVariation velocity).a / (2 * data.form.matrix.a) * scalar
    let angular := rate + (⟨0, frame.map.matrix.d / data.form.matrix.a * (connection.along velocity).c⟩ :
      Pair Rational parameter) * position
    let result := Pair.scale radial (position * initial) + Pair.scale scalar (angular * initial)
    transform frame.map.matrix (connection.covariantDerivative velocity
      ((frameField metric density (frameCoordinates normalizer rotation initial)).eval point)
      (transform (Matrix.RationalFunctions.eval (Point.environment point) fieldExpressions.jacobian) velocity)) =
      (⟨result.re, result.im⟩ : Point Rational) := by
  have defined := frameCoordinates_defined (initial := initial) normalizerDefined rotationDefined
  have actual := Frame.covariantDerivative connection (factor.parameterMap data) frame velocity
    ((frameField metric density (frameCoordinates normalizer rotation initial)).eval point)
    (transform (Matrix.RationalFunctions.eval (Point.environment point) fieldExpressions.jacobian) velocity)
  have jet := frameField_derivative data factor frame connection defined
    coordinatesExpressions fieldExpressions velocity
  have product := frameCoordinates_derivative normalizerDefined rotationDefined rotationExpressions
    coordinatesExpressions velocity
  rewrite [product] at jet
  have position := frameField_position data factor frame defined
  rewrite [frameCoordinates_eval normalizerDefined rotationDefined] at position
  dsimp only at jet actual position ⊢
  have first := congrArg Point.x jet
  have last := congrArg Point.y jet
  dsimp only at first last
  rewrite [first, last, position] at actual
  apply actual.trans
  apply Point.ext
  all_goals dsimp only [Pair.scale, Pair.add_re, Pair.add_im, Pair.mul_re, Pair.mul_im, transform]
  all_goals ring1

/-- Both actual defects bound the covariant metric residual of the same rational physical field.

The bound keeps the squared scalar derivative defect and the quadratic
angular defect separately. It also retains the actual rotation norm and
the original initial-frame norm, so no unit or parallel-field equation
is needed for this estimate.
-/
theorem frameField_covariant_norm_le (connection : Connection data)
    (normalizerDefined : normalizer.Defined (Point.environment point)) (rotationDefined : rotation.Defined point)
    (rotationExpressions : RationalMap.Expressions rotation)
    (coordinatesExpressions : RationalMap.Expressions (frameCoordinates normalizer rotation initial))
    (fieldExpressions : RationalMap.Expressions
      (frameField metric density (frameCoordinates normalizer rotation initial))) (velocity : Point Rational) :
    let scalar := normalizer.eval (Point.environment point)
    let scalarRate := (normalizer.derivative 0).eval (Point.environment point) * velocity.x +
      (normalizer.derivative 1).eval (Point.environment point) * velocity.y
    let position : Pair Rational parameter := ⟨(rotation.eval point).x, (rotation.eval point).y⟩
    let derivative := transform (Matrix.RationalFunctions.eval (Point.environment point) rotationExpressions.jacobian)
      velocity
    let rate : Pair Rational parameter := ⟨derivative.x, derivative.y⟩
    let radial := scalarRate - (data.firstVariation velocity).a / (2 * data.form.matrix.a) * scalar
    let angular := rate + (⟨0, frame.map.matrix.d / data.form.matrix.a * (connection.along velocity).c⟩ :
      Pair Rational parameter) * position
    data.form.matrix.a * data.form.quadrance (connection.covariantDerivative velocity
      ((frameField metric density (frameCoordinates normalizer rotation initial)).eval point)
      (transform (Matrix.RationalFunctions.eval (Point.environment point) fieldExpressions.jacobian) velocity)) ≤
        2 * (radial ^ 2 * position.norm + scalar ^ 2 * angular.norm) * initial.norm := by
  let scalar := normalizer.eval (Point.environment point)
  let scalarRate := (normalizer.derivative 0).eval (Point.environment point) * velocity.x +
    (normalizer.derivative 1).eval (Point.environment point) * velocity.y
  let position : Pair Rational parameter := ⟨(rotation.eval point).x, (rotation.eval point).y⟩
  let derivative := transform (Matrix.RationalFunctions.eval (Point.environment point) rotationExpressions.jacobian)
    velocity
  let rate : Pair Rational parameter := ⟨derivative.x, derivative.y⟩
  let radial := scalarRate - (data.firstVariation velocity).a / (2 * data.form.matrix.a) * scalar
  let angular := rate + (⟨0, frame.map.matrix.d / data.form.matrix.a * (connection.along velocity).c⟩ :
    Pair Rational parameter) * position
  let first := Pair.scale radial (position * initial)
  let last := Pair.scale scalar (angular * initial)
  let covariant := connection.covariantDerivative velocity
    ((frameField metric density (frameCoordinates normalizer rotation initial)).eval point)
    (transform (Matrix.RationalFunctions.eval (Point.environment point) fieldExpressions.jacobian) velocity)
  have actual := frameField_covariantDerivative data factor frame connection normalizerDefined rotationDefined
    rotationExpressions coordinatesExpressions fieldExpressions velocity
  have pairing := frame.pairing covariant covariant
  have quadrance : frame.quadrance = data.form.matrix.a := by
    rewrite [frame.quadrance_eq]
    dsimp only [Gram.quadrance, Gram.pairing]
    ring1
  rewrite [quadrance] at pairing
  have reading : (first + last).norm = data.form.matrix.a * data.form.quadrance covariant := by
    have same := congrArg (fun value : Point Rational =>
      (⟨value.x, value.y⟩ : Pair Rational parameter).norm) actual
    exact same.symm.trans pairing
  have square := Pair.norm_nonneg factor.parameter_positive.le (first - last)
  have difference : (first - last).norm = 2 * (first.norm + last.norm) - (first + last).norm := by
    dsimp only [Pair.norm]
    simp only [Pair.sub_re, Pair.sub_im, Pair.add_re, Pair.add_im]
    ring1
  rewrite [difference] at square
  have bound := Arithmetic.le_of_sub_nonneg_direct square
  rewrite [reading] at bound
  change data.form.matrix.a * data.form.quadrance covariant ≤ _
  apply bound.trans_eq
  dsimp only [first, last]
  rewrite [Pair.norm_scale, Pair.norm_scale, Pair.norm_mul, Pair.norm_mul]
  ring1

end MetricFrame

end Purelib.Geometry.Plane.Metric.Connection.Transport

namespace Purelib.Geometry.Plane.Metric.Connection.Transport

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

section MetricComparisons

variable {metric : Field} {point : Point Rational} {admitted : metric.Admitted point}
  {parameter : Rational} {density : RationalFunction 2}
  (data : Field.Differential metric point admitted)
  (factor : Field.DeterminantFactor metric parameter density)
  (frame : Gram.Frame data.form (factor.parameterMap data) (⟨1, 0⟩ : Point Rational))

include factor frame

/-- The same retained inverse frame transports the exact difference of two normalized angular readings.

Both readings have their original quadratic parameter and the same scalar
normalizer and initial vector. The physical metric factor is the actual
first coefficient of the supplied varying metric; no constant-shape
realization or comparison of connection coefficients is used.
-/
theorem frame_inverse_difference_norm (normalizer : Rational) (first last initial : Pair Rational parameter) :
    let before := Pair.scale normalizer (first * initial)
    let after := Pair.scale normalizer (last * initial)
    let beforePhysical := transform frame.map.inverse.matrix (⟨before.re, before.im⟩ : Point Rational)
    let afterPhysical := transform frame.map.inverse.matrix (⟨after.re, after.im⟩ : Point Rational)
    data.form.matrix.a * data.form.quadrance
      ⟨beforePhysical.x - afterPhysical.x, beforePhysical.y - afterPhysical.y⟩ =
        normalizer ^ 2 * (first - last).norm * initial.norm := by
  let before := Pair.scale normalizer (first * initial)
  let after := Pair.scale normalizer (last * initial)
  let beforePhysical := transform frame.map.inverse.matrix (⟨before.re, before.im⟩ : Point Rational)
  let afterPhysical := transform frame.map.inverse.matrix (⟨after.re, after.im⟩ : Point Rational)
  let difference : Point Rational := ⟨beforePhysical.x - afterPhysical.x, beforePhysical.y - afterPhysical.y⟩
  have inverse := frame.map.mul_inverse_matrix
  change Matrix.mul frame.map.matrix frame.map.inverse.matrix = Matrix.identity at inverse
  have beforeRead : transform frame.map.matrix beforePhysical = (⟨before.re, before.im⟩ : Point Rational) := by
    dsimp only [beforePhysical]
    rewrite [← Point.Vector.transform_mul, inverse, Point.Vector.transform_identity]
    rfl
  have afterRead : transform frame.map.matrix afterPhysical = (⟨after.re, after.im⟩ : Point Rational) := by
    dsimp only [afterPhysical]
    rewrite [← Point.Vector.transform_mul, inverse, Point.Vector.transform_identity]
    rfl
  have differenceRead :
      (⟨(transform frame.map.matrix difference).x, (transform frame.map.matrix difference).y⟩ :
        Pair Rational parameter) = Pair.scale normalizer ((first - last) * initial) := by
    have x0 := congrArg Point.x beforeRead
    have y0 := congrArg Point.y beforeRead
    have x1 := congrArg Point.x afterRead
    have y1 := congrArg Point.y afterRead
    apply Pair.ext
    · change (transform frame.map.matrix difference).x = _
      have split : (transform frame.map.matrix difference).x =
          (transform frame.map.matrix beforePhysical).x - (transform frame.map.matrix afterPhysical).x := by
        dsimp only [difference, transform]
        ring1
      rewrite [split, x0, x1]
      dsimp only [before, after, Pair.scale]
      simp only [Pair.mul_re, Pair.sub_re, Pair.sub_im]
      ring1
    · change (transform frame.map.matrix difference).y = _
      have split : (transform frame.map.matrix difference).y =
          (transform frame.map.matrix beforePhysical).y - (transform frame.map.matrix afterPhysical).y := by
        dsimp only [difference, transform]
        ring1
      rewrite [split, y0, y1]
      dsimp only [before, after, Pair.scale]
      simp only [Pair.mul_im, Pair.sub_re, Pair.sub_im]
      ring1
  have pairing := frame.pairing difference difference
  have quadrance : frame.quadrance = data.form.matrix.a := by
    rewrite [frame.quadrance_eq]
    dsimp only [Gram.quadrance, Gram.pairing]
    ring1
  rewrite [quadrance] at pairing
  change (⟨(transform frame.map.matrix difference).x, (transform frame.map.matrix difference).y⟩ :
    Pair Rational parameter).norm = data.form.matrix.a * data.form.quadrance difference at pairing
  rewrite [differenceRead, Pair.norm_scale, Pair.norm_mul] at pairing
  exact pairing.symm.trans (by ring1)

/-- A positive metric floor transports the actual angular payment and scalar normalization defect to physical fields.

The scalar defect is measured against the genuine first-coefficient ratio.
Its allowance and the angular allowance remain separate inputs, so an
existing Newton payment and an independently retained finite-word payment
can be consumed without identifying either original request.
-/
theorem frame_inverse_difference_le (normalizer : Rational) (first last initial : Pair Rational parameter)
    (initialCoefficient floor radialAllowance angularAllowance : Rational)
    (_initialPositive : 0 < initialCoefficient) (floorPositive : 0 < floor)
    (firstFloor : floor ≤ data.form.matrix.a) (radialNonnegative : 0 ≤ radialAllowance)
    (radialPaid : normalizer ^ 2 - data.form.matrix.a / initialCoefficient ≤ radialAllowance)
    (angularPaid : (first - last).norm ≤ angularAllowance) :
    let before := Pair.scale normalizer (first * initial)
    let after := Pair.scale normalizer (last * initial)
    let beforePhysical := transform frame.map.inverse.matrix (⟨before.re, before.im⟩ : Point Rational)
    let afterPhysical := transform frame.map.inverse.matrix (⟨after.re, after.im⟩ : Point Rational)
    data.form.quadrance ⟨beforePhysical.x - afterPhysical.x, beforePhysical.y - afterPhysical.y⟩ ≤
      (1 / initialCoefficient + radialAllowance / floor) * angularAllowance * initial.norm := by
  have firstPositive := floorPositive.trans_le firstFloor
  have allowanceNonnegative := Fraction.Order.Field.div_nonneg_direct radialNonnegative floorPositive.le
  have allowance := Arithmetic.mul_le_mul_of_nonneg_left_direct firstFloor allowanceNonnegative
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ floorPositive.ne'] at allowance
  have scalarBound : normalizer ^ 2 ≤
      (1 / initialCoefficient + radialAllowance / floor) * data.form.matrix.a := by
    have paid := Arithmetic.add_le_add_right_direct radialPaid (data.form.matrix.a / initialCoefficient)
    have estimate : normalizer ^ 2 ≤ data.form.matrix.a / initialCoefficient + radialAllowance :=
      (show normalizer ^ 2 = normalizer ^ 2 - data.form.matrix.a / initialCoefficient +
        data.form.matrix.a / initialCoefficient by ring1).trans_le (paid.trans_eq (by ring1))
    exact estimate.trans ((Arithmetic.add_le_add_direct
      (Basic.le_refl (data.form.matrix.a / initialCoefficient)) allowance).trans_eq (by
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1))
  have initialNonnegative := Pair.norm_nonneg factor.parameter_positive.le initial
  have angularNonnegative := (Pair.norm_nonneg factor.parameter_positive.le (first - last)).trans angularPaid
  have paid := Arithmetic.mul_le_mul_of_nonneg_right_direct
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct angularPaid
      (Arithmetic.sq_nonneg_direct normalizer)).trans
      (Arithmetic.mul_le_mul_of_nonneg_right_direct scalarBound angularNonnegative)) initialNonnegative
  have exactNorm := frame_inverse_difference_norm data factor frame normalizer first last initial
  dsimp only at exactNorm ⊢
  apply Arithmetic.le_of_mul_le_mul_right_direct (c := data.form.matrix.a) _ firstPositive
  exact (show _ = data.form.matrix.a * _ by ring1).trans_le
    (exactNorm.trans_le (paid.trans_eq (by ring1)))

/-- The actual rational inverse-frame field evaluates through the same retained numeric inverse matrix. -/
theorem frameField_inverse {coordinates : RationalMap} (coordinatesDefined : coordinates.Defined point) :
    (frameField metric density coordinates).eval point =
      transform frame.map.inverse.matrix (coordinates.eval point) := by
  have position := frameField_position data factor frame coordinatesDefined
  have inverse := frame.map.inverse_mul_matrix
  change Matrix.mul frame.map.inverse.matrix frame.map.matrix = Matrix.identity at inverse
  have actual := congrArg (transform frame.map.inverse.matrix) position
  rewrite [← Point.Vector.transform_mul, inverse, Point.Vector.transform_identity] at actual
  exact actual

/-- Two genuine rational frame fields retain their exact same-normalizer angular difference in physical metric units. -/
theorem frameField_difference_norm {normalizer : RationalFunction 2} {first last : RationalMap}
    (initial : Pair Rational parameter) (normalizerDefined : normalizer.Defined (Point.environment point))
    (firstDefined : first.Defined point) (lastDefined : last.Defined point) :
    let before := (frameField metric density (frameCoordinates normalizer first initial)).eval point
    let after := (frameField metric density (frameCoordinates normalizer last initial)).eval point
    data.form.matrix.a * data.form.quadrance ⟨before.x - after.x, before.y - after.y⟩ =
      (normalizer.eval (Point.environment point)) ^ 2 *
        ((⟨(first.eval point).x, (first.eval point).y⟩ : Pair Rational parameter) -
          ⟨(last.eval point).x, (last.eval point).y⟩).norm * initial.norm := by
  dsimp only
  rewrite [frameField_inverse data factor frame (frameCoordinates_defined (initial := initial)
    normalizerDefined firstDefined), frameField_inverse data factor frame
      (frameCoordinates_defined (initial := initial) normalizerDefined lastDefined),
    frameCoordinates_eval normalizerDefined firstDefined, frameCoordinates_eval normalizerDefined lastDefined]
  exact frame_inverse_difference_norm data factor frame (normalizer.eval (Point.environment point))
    ⟨(first.eval point).x, (first.eval point).y⟩ ⟨(last.eval point).x, (last.eval point).y⟩ initial

end MetricComparisons

section PhysicalFields

variable {metric : Field} {point : Point Rational} {admitted : metric.Admitted point}
  {parameter : Rational} {density normalizer : RationalFunction 2} {first last : RationalMap}

/-- Actual rational field maps transport separate angular and normalization payments through their same metric frame.

The supplied frame belongs to the original metric and determinant-density
factor at the same physical point. Each rotation map retains its own
original domain and owner; the two actual payments concern the scalar
normalizer and angular difference, rather than a desired physical bound.
-/
theorem frameField_difference_le (data : Field.Differential metric point admitted)
    (factor : Field.DeterminantFactor metric parameter density)
    (frame : Gram.Frame data.form (factor.parameterMap data) (⟨1, 0⟩ : Point Rational))
    (initial : Pair Rational parameter) (normalizerDefined : normalizer.Defined (Point.environment point))
    (firstDefined : first.Defined point) (lastDefined : last.Defined point)
    (initialCoefficient floor radialAllowance angularAllowance : Rational)
    (initialPositive : 0 < initialCoefficient) (floorPositive : 0 < floor)
    (firstFloor : floor ≤ data.form.matrix.a) (radialNonnegative : 0 ≤ radialAllowance)
    (radialPaid : (normalizer.eval (Point.environment point)) ^ 2 -
      data.form.matrix.a / initialCoefficient ≤ radialAllowance)
    (angularPaid : ((⟨(first.eval point).x, (first.eval point).y⟩ : Pair Rational parameter) -
      ⟨(last.eval point).x, (last.eval point).y⟩).norm ≤ angularAllowance) :
    let before := (frameField metric density (frameCoordinates normalizer first initial)).eval point
    let after := (frameField metric density (frameCoordinates normalizer last initial)).eval point
    data.form.quadrance ⟨before.x - after.x, before.y - after.y⟩ ≤
      (1 / initialCoefficient + radialAllowance / floor) * angularAllowance * initial.norm := by
  dsimp only
  rewrite [frameField_inverse data factor frame (frameCoordinates_defined (initial := initial)
    normalizerDefined firstDefined), frameField_inverse data factor frame
      (frameCoordinates_defined (initial := initial) normalizerDefined lastDefined),
    frameCoordinates_eval normalizerDefined firstDefined, frameCoordinates_eval normalizerDefined lastDefined]
  exact frame_inverse_difference_le data factor frame (normalizer.eval (Point.environment point))
    ⟨(first.eval point).x, (first.eval point).y⟩ ⟨(last.eval point).x, (last.eval point).y⟩ initial
    initialCoefficient floor radialAllowance angularAllowance initialPositive floorPositive firstFloor
    radialNonnegative radialPaid angularPaid

end PhysicalFields

section AlongCurves

/-- A scalar composition reads its original value at the retained map image. -/
private theorem composed_value (input : RationalFunction 2) (map : RationalMap) (point : Point Rational)
    (mapDefined : map.Defined point) (defined : input.Defined (Point.environment (map.eval point))) :
    (input.compose (Point.environment map)).eval (Point.environment point) =
      input.eval (Point.environment (map.eval point)) :=
  (RationalFunction.eval_compose _ _ _ (map.coordinate_defined point mapDefined)
    (RationalFunction.defined_congr input _ _ (map.coordinate_eval point) defined)).trans
      (RationalFunction.eval_congr input _ _ (fun index => (map.coordinate_eval point index).symm))

/-- A scalar composition's formal partial retains both actual coordinate derivatives. -/
private theorem composed_partial (input : RationalFunction 2) (map : RationalMap) (point : Point Rational)
    (mapDefined : map.Defined point) (defined : input.Defined (Point.environment (map.eval point)))
    (direction : Fin 2) :
    ((input.compose (Point.environment map)).derivative direction).eval (Point.environment point) =
      (map.x.derivative direction).eval (Point.environment point) *
        (input.derivative 0).eval (Point.environment (map.eval point)) +
      (map.y.derivative direction).eval (Point.environment point) *
        (input.derivative 1).eval (Point.environment (map.eval point)) := by
  rewrite [RationalFunction.derivative_eval_compose _ _ _ (map.coordinate_defined point mapDefined)
    (RationalFunction.defined_congr input _ _ (map.coordinate_eval point) defined) direction,
    Point.environment_zero, Point.environment_one]
  have first := RationalFunction.eval_congr (input.derivative 0) _ _
    (fun index => (map.coordinate_eval point index).symm)
  have last := RationalFunction.eval_congr (input.derivative 1) _ _
    (fun index => (map.coordinate_eval point index).symm)
  rewrite [first, last]
  ring1

variable {metric : Field} {density : RationalFunction 2} {map coordinates : RationalMap}
  {point : Point Rational} {parameter : Rational} {admitted : metric.Admitted (map.eval point)}

/-- Coefficient composition defines the inverse-frame field along any admitted rational map.

The original metric is evaluated at the map image. No Jacobian congruence
or nonsingularity of the parameter map is required.
-/
theorem frameField_along_defined (data : Field.Differential metric (map.eval point) admitted)
    (factor : Field.DeterminantFactor metric parameter density)
    (mapDefined : map.Defined point) (coordinatesDefined : coordinates.Defined point) :
    (frameField (metric.compose map) (density.compose (Point.environment map)) coordinates).Defined point := by
  have metricDefined := metric.compose_defined map point mapDefined admitted.1
  have densityDefined := factor.density_defined (map.eval point) admitted
  have composedDefined := RationalFunction.defined_compose _ _ _ (map.coordinate_defined point mapDefined)
    (RationalFunction.defined_congr density _ _ (map.coordinate_eval point) densityDefined)
  have matrix := congrArg Matrix.a (metric.compose_matrix map point mapDefined admitted.1)
  change (metric.compose map).xx.eval (Point.environment point) =
    metric.xx.eval (Point.environment (map.eval point)) at matrix
  have first := congrArg (fun form : Gram Rational => form.matrix.a) data.form_eq
  change data.form.matrix.a = metric.xx.eval (Point.environment (map.eval point)) at first
  have firstNonzero : (metric.compose map).xx.eval (Point.environment point) ≠ 0 :=
    matrix.trans first.symm ▸ data.positive.1.ne'
  have densityNonzero : (density.compose (Point.environment map)).eval (Point.environment point) ≠ 0 :=
    composed_value density map point mapDefined densityDefined ▸ (factor.density_positive _ admitted).ne'
  exact frameField_defined metricDefined composedDefined coordinatesDefined firstNonzero densityNonzero

/-- The inverse field along a map uses the same original frame at its actual image. -/
theorem frameField_along_position (data : Field.Differential metric (map.eval point) admitted)
    (factor : Field.DeterminantFactor metric parameter density)
    (frame : Gram.Frame data.form (factor.parameterMap data) (⟨1, 0⟩ : Point Rational))
    (mapDefined : map.Defined point) (coordinatesDefined : coordinates.Defined point) :
    transform frame.map.matrix
      ((frameField (metric.compose map) (density.compose (Point.environment map)) coordinates).eval point) =
        coordinates.eval point := by
  have metricDefined := metric.compose_defined map point mapDefined admitted.1
  have densityDefined := factor.density_defined (map.eval point) admitted
  have composedDefined := RationalFunction.defined_compose _ _ _ (map.coordinate_defined point mapDefined)
    (RationalFunction.defined_congr density _ _ (map.coordinate_eval point) densityDefined)
  have first := congrArg Matrix.a (metric.compose_matrix map point mapDefined admitted.1)
  have mixed := congrArg Matrix.b (metric.compose_matrix map point mapDefined admitted.1)
  change (metric.compose map).xx.eval (Point.environment point) =
    metric.xx.eval (Point.environment (map.eval point)) at first
  change (metric.compose map).xy.eval (Point.environment point) =
    metric.xy.eval (Point.environment (map.eval point)) at mixed
  have original := congrArg (fun form : Gram Rational => form.matrix.a) data.form_eq
  change data.form.matrix.a = metric.xx.eval (Point.environment (map.eval point)) at original
  have originalMixed := congrArg (fun form : Gram Rational => form.matrix.b) data.form_eq
  change data.form.matrix.b = metric.xy.eval (Point.environment (map.eval point)) at originalMixed
  have densityValue := composed_value density map point mapDefined densityDefined
  have actual := frameField_coordinates metricDefined composedDefined coordinatesDefined
    (first.trans original.symm ▸ data.positive.1.ne')
    (densityValue ▸ (factor.density_positive _ admitted).ne')
  rewrite [first, mixed, densityValue] at actual
  rewrite [factor.frame_matrix data frame, original, originalMixed]
  exact actual

/-- The field along a map reads the same original inverse frame without an inverse parameter map. -/
theorem frameField_along_inverse (data : Field.Differential metric (map.eval point) admitted)
    (factor : Field.DeterminantFactor metric parameter density)
    (frame : Gram.Frame data.form (factor.parameterMap data) (⟨1, 0⟩ : Point Rational))
    (mapDefined : map.Defined point) (coordinatesDefined : coordinates.Defined point) :
    (frameField (metric.compose map) (density.compose (Point.environment map)) coordinates).eval point =
      transform frame.map.inverse.matrix (coordinates.eval point) := by
  have position := frameField_along_position data factor frame mapDefined coordinatesDefined
  have inverse := frame.map.inverse_mul_matrix
  change Matrix.mul frame.map.inverse.matrix frame.map.matrix = Matrix.identity at inverse
  have actual := congrArg (transform frame.map.inverse.matrix) position
  rewrite [← Point.Vector.transform_mul, inverse, Point.Vector.transform_identity] at actual
  exact actual

/-- The actual composed field jet differentiates the frame at the map image.

The map Jacobian contracts the original metric and density first jets.
The field and coordinate Jacobians are their supplied expression caches;
a singular parameter-map Jacobian is permitted.
-/
theorem frameField_along_derivative (data : Field.Differential metric (map.eval point) admitted)
    (factor : Field.DeterminantFactor metric parameter density)
    (frame : Gram.Frame data.form (factor.parameterMap data) (⟨1, 0⟩ : Point Rational))
    (connection : Connection data) (mapDefined : map.Defined point)
    (mapExpressions : RationalMap.Expressions map) (coordinatesDefined : coordinates.Defined point)
    (coordinateExpressions : RationalMap.Expressions coordinates)
    (fieldExpressions : RationalMap.Expressions
      (frameField (metric.compose map) (density.compose (Point.environment map)) coordinates))
    (velocity : Point Rational) :
    let physicalVelocity :=
      transform (Matrix.RationalFunctions.eval (Point.environment point) mapExpressions.jacobian) velocity
    let value := (frameField (metric.compose map) (density.compose (Point.environment map)) coordinates).eval point
    let before := transform (Frame.variation connection frame physicalVelocity) value
    let after := transform frame.map.matrix
      (transform (Matrix.RationalFunctions.eval (Point.environment point) fieldExpressions.jacobian) velocity)
    (⟨before.x + after.x, before.y + after.y⟩ : Point Rational) =
      transform (Matrix.RationalFunctions.eval (Point.environment point) coordinateExpressions.jacobian) velocity := by
  have metricDefined := metric.compose_defined map point mapDefined admitted.1
  have densityDefined := factor.density_defined (map.eval point) admitted
  have composedDefined := RationalFunction.defined_compose _ _ _ (map.coordinate_defined point mapDefined)
    (RationalFunction.defined_congr density _ _ (map.coordinate_eval point) densityDefined)
  have first := congrArg Matrix.a (metric.compose_matrix map point mapDefined admitted.1)
  have mixed := congrArg Matrix.b (metric.compose_matrix map point mapDefined admitted.1)
  change (metric.compose map).xx.eval (Point.environment point) =
    metric.xx.eval (Point.environment (map.eval point)) at first
  change (metric.compose map).xy.eval (Point.environment point) =
    metric.xy.eval (Point.environment (map.eval point)) at mixed
  have original := congrArg (fun form : Gram Rational => form.matrix.a) data.form_eq
  change data.form.matrix.a = metric.xx.eval (Point.environment (map.eval point)) at original
  have originalMixed := congrArg (fun form : Gram Rational => form.matrix.b) data.form_eq
  change data.form.matrix.b = metric.xy.eval (Point.environment (map.eval point)) at originalMixed
  have densityValue := composed_value density map point mapDefined densityDefined
  have p0 := frameField_partial metricDefined composedDefined coordinatesDefined
    (first.trans original.symm ▸ data.positive.1.ne')
    (densityValue ▸ (factor.density_positive _ admitted).ne') 0
  have p1 := frameField_partial metricDefined composedDefined coordinatesDefined
    (first.trans original.symm ▸ data.positive.1.ne')
    (densityValue ▸ (factor.density_positive _ admitted).ne') 1
  have a0 := congrArg Matrix.a (metric.compose_derivative mapExpressions point mapDefined admitted.1 0)
  have a1 := congrArg Matrix.a (metric.compose_derivative mapExpressions point mapDefined admitted.1 1)
  have b0 := congrArg Matrix.b (metric.compose_derivative mapExpressions point mapDefined admitted.1 0)
  have b1 := congrArg Matrix.b (metric.compose_derivative mapExpressions point mapDefined admitted.1 1)
  have r0 := composed_partial density map point mapDefined densityDefined 0
  have r1 := composed_partial density map point mapDefined densityDefined 1
  have d0 := Scaled.density_derivative factor.factorization data connection densityDefined 0
  have d1 := Scaled.density_derivative factor.factorization data connection densityDefined 1
  have densityMatrix := congrArg Matrix.d (factor.frame_matrix data frame)
  change frame.map.matrix.d = density.eval (Point.environment (map.eval point)) at densityMatrix
  rewrite [mapExpressions.first_eq 0 0, mapExpressions.first_eq 0 1,
    Point.environment_zero, Point.environment_one] at a0 b0
  rewrite [mapExpressions.first_eq 1 0, mapExpressions.first_eq 1 1,
    Point.environment_zero, Point.environment_one] at a1 b1
  dsimp only [Field.derivative, Field.differentiate, Field.coefficientMatrix,
    Matrix.add, Matrix.scalarScale] at a0 a1 b0 b1
  dsimp only at p0 p1 ⊢
  have x0 := congrArg Point.x p0
  have x1 := congrArg Point.x p1
  have y0 := congrArg Point.y p0
  have y1 := congrArg Point.y p1
  dsimp only [transform] at x0 x1 y0 y1
  rewrite [first, mixed, a0, b0] at x0
  rewrite [first, mixed, a1, b1] at x1
  rewrite [densityValue, r0, d0, d1] at y0
  rewrite [densityValue, r1, d0, d1] at y1
  rewrite [fieldExpressions.jacobian_eq, coordinateExpressions.jacobian_eq, mapExpressions.jacobian_eq,
    fieldExpressions.first_eq 0 0, fieldExpressions.first_eq 0 1,
    fieldExpressions.first_eq 1 0, fieldExpressions.first_eq 1 1,
    coordinateExpressions.first_eq 0 0, coordinateExpressions.first_eq 0 1,
    coordinateExpressions.first_eq 1 0, coordinateExpressions.first_eq 1 1,
    mapExpressions.first_eq 0 0, mapExpressions.first_eq 0 1,
    mapExpressions.first_eq 1 0, mapExpressions.first_eq 1 1,
    Point.environment_zero, Point.environment_one, factor.frame_matrix data frame]
  have factorValue : (factor.parameterMap data).factor = density.eval (Point.environment (map.eval point)) := rfl
  rewrite [factorValue, original, originalMixed]
  dsimp only [Frame.variation, Field.Differential.firstVariation]
  rewrite [data.first_original 0, data.first_original 1, densityMatrix]
  dsimp only [Field.derivative, Field.differentiate, Field.coefficientMatrix, transform,
    Matrix.RationalFunctions.eval, Matrix.map, Matrix.add, Matrix.scalarScale, Point.environment]
  apply Point.ext
  · dsimp only
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2).val = 0 by rfl),
      ite_eq_right (show ¬ (1 : Fin 2).val = 0 by decide)]
    change _ = (coordinates.x.derivative 0).eval (Point.environment point) * velocity.x +
      (coordinates.x.derivative 1).eval (Point.environment point) * velocity.y
    rewrite [← x0, ← x1]
    ring1
  · dsimp only
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2).val = 0 by rfl),
      ite_eq_right (show ¬ (1 : Fin 2).val = 0 by decide)]
    change _ = (coordinates.y.derivative 0).eval (Point.environment point) * velocity.x +
      (coordinates.y.derivative 1).eval (Point.environment point) * velocity.y
    rewrite [← y0, ← y1]
    dsimp only [Connection.along, Matrix.add, Matrix.scalarScale, Matrix.trace]
    ring1

variable {normalizer : RationalFunction 2} {rotation : RationalMap} {initial : Pair Rational parameter}

/-- The field along a rational map has both its genuine radial and angular covariant defects.

Original image metric and density jets derive the inverse-frame rule. The
scalar normalizer and rotation retain their independent expression and
derivative owners; neither a parallel equation nor either defect's
vanishing is assumed.
-/
theorem frameField_along_covariantDerivative
    (data : Field.Differential metric (map.eval point) admitted)
    (factor : Field.DeterminantFactor metric parameter density)
    (frame : Gram.Frame data.form (factor.parameterMap data) (⟨1, 0⟩ : Point Rational))
    (connection : Connection data) (mapDefined : map.Defined point)
    (mapExpressions : RationalMap.Expressions map)
    (normalizerDefined : normalizer.Defined (Point.environment point)) (rotationDefined : rotation.Defined point)
    (rotationExpressions : RationalMap.Expressions rotation)
    (coordinatesExpressions : RationalMap.Expressions (frameCoordinates normalizer rotation initial))
    (fieldExpressions : RationalMap.Expressions
      (frameField (metric.compose map) (density.compose (Point.environment map))
        (frameCoordinates normalizer rotation initial))) (velocity : Point Rational) :
    let physicalVelocity :=
      transform (Matrix.RationalFunctions.eval (Point.environment point) mapExpressions.jacobian) velocity
    let scalar := normalizer.eval (Point.environment point)
    let scalarRate := (normalizer.derivative 0).eval (Point.environment point) * velocity.x +
      (normalizer.derivative 1).eval (Point.environment point) * velocity.y
    let position : Pair Rational parameter := ⟨(rotation.eval point).x, (rotation.eval point).y⟩
    let derivative := transform (Matrix.RationalFunctions.eval (Point.environment point) rotationExpressions.jacobian)
      velocity
    let rate : Pair Rational parameter := ⟨derivative.x, derivative.y⟩
    let radial := scalarRate - (data.firstVariation physicalVelocity).a / (2 * data.form.matrix.a) * scalar
    let angular := rate + (⟨0, frame.map.matrix.d / data.form.matrix.a * (connection.along physicalVelocity).c⟩ :
      Pair Rational parameter) * position
    let result := Pair.scale radial (position * initial) + Pair.scale scalar (angular * initial)
    transform frame.map.matrix (connection.covariantDerivative physicalVelocity
      ((frameField (metric.compose map) (density.compose (Point.environment map))
        (frameCoordinates normalizer rotation initial)).eval point)
      (transform (Matrix.RationalFunctions.eval (Point.environment point) fieldExpressions.jacobian) velocity)) =
      (⟨result.re, result.im⟩ : Point Rational) := by
  let physicalVelocity :=
    transform (Matrix.RationalFunctions.eval (Point.environment point) mapExpressions.jacobian) velocity
  have defined := frameCoordinates_defined (initial := initial) normalizerDefined rotationDefined
  have actual := Frame.covariantDerivative connection (factor.parameterMap data) frame physicalVelocity
    ((frameField (metric.compose map) (density.compose (Point.environment map))
        (frameCoordinates normalizer rotation initial)).eval point)
    (transform (Matrix.RationalFunctions.eval (Point.environment point) fieldExpressions.jacobian) velocity)
  have jet := frameField_along_derivative data factor frame connection mapDefined mapExpressions defined
    coordinatesExpressions fieldExpressions velocity
  have product := frameCoordinates_derivative normalizerDefined rotationDefined rotationExpressions
    coordinatesExpressions velocity
  rewrite [product] at jet
  have position := frameField_along_position data factor frame mapDefined defined
  rewrite [frameCoordinates_eval normalizerDefined rotationDefined] at position
  dsimp only [physicalVelocity] at jet actual position ⊢
  have first := congrArg Point.x jet
  have last := congrArg Point.y jet
  dsimp only at first last
  rewrite [first, last, position] at actual
  apply actual.trans
  apply Point.ext
  all_goals dsimp only [Pair.scale, Pair.add_re, Pair.add_im, Pair.mul_re, Pair.mul_im, transform]
  all_goals ring1

/-- Both defects bound the covariant metric residual along the actual rational map.

The bound keeps the squared scalar derivative defect and the quadratic
angular defect separately. It also retains the actual rotation norm and
the original initial-frame norm, so no unit or parallel-field equation
is needed for this estimate.
-/
theorem frameField_along_covariant_norm_le
    (data : Field.Differential metric (map.eval point) admitted)
    (factor : Field.DeterminantFactor metric parameter density)
    (frame : Gram.Frame data.form (factor.parameterMap data) (⟨1, 0⟩ : Point Rational))
    (connection : Connection data) (mapDefined : map.Defined point)
    (mapExpressions : RationalMap.Expressions map)
    (normalizerDefined : normalizer.Defined (Point.environment point)) (rotationDefined : rotation.Defined point)
    (rotationExpressions : RationalMap.Expressions rotation)
    (coordinatesExpressions : RationalMap.Expressions (frameCoordinates normalizer rotation initial))
    (fieldExpressions : RationalMap.Expressions
      (frameField (metric.compose map) (density.compose (Point.environment map))
        (frameCoordinates normalizer rotation initial))) (velocity : Point Rational) :
    let physicalVelocity :=
      transform (Matrix.RationalFunctions.eval (Point.environment point) mapExpressions.jacobian) velocity
    let scalar := normalizer.eval (Point.environment point)
    let scalarRate := (normalizer.derivative 0).eval (Point.environment point) * velocity.x +
      (normalizer.derivative 1).eval (Point.environment point) * velocity.y
    let position : Pair Rational parameter := ⟨(rotation.eval point).x, (rotation.eval point).y⟩
    let derivative := transform (Matrix.RationalFunctions.eval (Point.environment point) rotationExpressions.jacobian)
      velocity
    let rate : Pair Rational parameter := ⟨derivative.x, derivative.y⟩
    let radial := scalarRate - (data.firstVariation physicalVelocity).a / (2 * data.form.matrix.a) * scalar
    let angular := rate + (⟨0, frame.map.matrix.d / data.form.matrix.a * (connection.along physicalVelocity).c⟩ :
      Pair Rational parameter) * position
    data.form.matrix.a * data.form.quadrance (connection.covariantDerivative physicalVelocity
      ((frameField (metric.compose map) (density.compose (Point.environment map))
        (frameCoordinates normalizer rotation initial)).eval point)
      (transform (Matrix.RationalFunctions.eval (Point.environment point) fieldExpressions.jacobian) velocity)) ≤
        2 * (radial ^ 2 * position.norm + scalar ^ 2 * angular.norm) * initial.norm := by
  let physicalVelocity :=
    transform (Matrix.RationalFunctions.eval (Point.environment point) mapExpressions.jacobian) velocity
  let scalar := normalizer.eval (Point.environment point)
  let scalarRate := (normalizer.derivative 0).eval (Point.environment point) * velocity.x +
    (normalizer.derivative 1).eval (Point.environment point) * velocity.y
  let position : Pair Rational parameter := ⟨(rotation.eval point).x, (rotation.eval point).y⟩
  let derivative := transform (Matrix.RationalFunctions.eval (Point.environment point) rotationExpressions.jacobian)
    velocity
  let rate : Pair Rational parameter := ⟨derivative.x, derivative.y⟩
  let radial := scalarRate - (data.firstVariation physicalVelocity).a / (2 * data.form.matrix.a) * scalar
  let angular := rate + (⟨0, frame.map.matrix.d / data.form.matrix.a * (connection.along physicalVelocity).c⟩ :
    Pair Rational parameter) * position
  let first := Pair.scale radial (position * initial)
  let last := Pair.scale scalar (angular * initial)
  let covariant := connection.covariantDerivative physicalVelocity
    ((frameField (metric.compose map) (density.compose (Point.environment map))
        (frameCoordinates normalizer rotation initial)).eval point)
    (transform (Matrix.RationalFunctions.eval (Point.environment point) fieldExpressions.jacobian) velocity)
  have actual := frameField_along_covariantDerivative data factor frame connection mapDefined mapExpressions
    normalizerDefined rotationDefined rotationExpressions coordinatesExpressions fieldExpressions velocity
  have pairing := frame.pairing covariant covariant
  have quadrance : frame.quadrance = data.form.matrix.a := by
    rewrite [frame.quadrance_eq]
    dsimp only [Gram.quadrance, Gram.pairing]
    ring1
  rewrite [quadrance] at pairing
  have reading : (first + last).norm = data.form.matrix.a * data.form.quadrance covariant := by
    have same := congrArg (fun value : Point Rational =>
      (⟨value.x, value.y⟩ : Pair Rational parameter).norm) actual
    exact same.symm.trans pairing
  have square := Pair.norm_nonneg factor.parameter_positive.le (first - last)
  have difference : (first - last).norm = 2 * (first.norm + last.norm) - (first + last).norm := by
    dsimp only [Pair.norm]
    simp only [Pair.sub_re, Pair.sub_im, Pair.add_re, Pair.add_im]
    ring1
  rewrite [difference] at square
  have bound := Arithmetic.le_of_sub_nonneg_direct square
  rewrite [reading] at bound
  change data.form.matrix.a * data.form.quadrance covariant ≤ _
  apply bound.trans_eq
  dsimp only [first, last]
  rewrite [Pair.norm_scale, Pair.norm_scale, Pair.norm_mul, Pair.norm_mul]
  ring1

variable {first last : RationalMap}

/-- Separate angular and normalization payments control the actual fields along a rational map.

The supplied frame belongs to the original metric and determinant-density
factor at the actual map image, even when the map Jacobian is singular.
Each rotation map retains its own
original domain and owner; the two actual payments concern the scalar
normalizer and angular difference, rather than a desired physical bound.
-/
theorem frameField_along_difference_le (data : Field.Differential metric (map.eval point) admitted)
    (factor : Field.DeterminantFactor metric parameter density)
    (frame : Gram.Frame data.form (factor.parameterMap data) (⟨1, 0⟩ : Point Rational))
    (initial : Pair Rational parameter) (mapDefined : map.Defined point)
    (normalizerDefined : normalizer.Defined (Point.environment point))
    (firstDefined : first.Defined point) (lastDefined : last.Defined point)
    (initialCoefficient floor radialAllowance angularAllowance : Rational)
    (initialPositive : 0 < initialCoefficient) (floorPositive : 0 < floor)
    (firstFloor : floor ≤ data.form.matrix.a) (radialNonnegative : 0 ≤ radialAllowance)
    (radialPaid : (normalizer.eval (Point.environment point)) ^ 2 -
      data.form.matrix.a / initialCoefficient ≤ radialAllowance)
    (angularPaid : ((⟨(first.eval point).x, (first.eval point).y⟩ : Pair Rational parameter) -
      ⟨(last.eval point).x, (last.eval point).y⟩).norm ≤ angularAllowance) :
    let before := (frameField (metric.compose map) (density.compose (Point.environment map))
      (frameCoordinates normalizer first initial)).eval point
    let after := (frameField (metric.compose map) (density.compose (Point.environment map))
      (frameCoordinates normalizer last initial)).eval point
    data.form.quadrance ⟨before.x - after.x, before.y - after.y⟩ ≤
      (1 / initialCoefficient + radialAllowance / floor) * angularAllowance * initial.norm := by
  dsimp only
  rewrite [frameField_along_inverse data factor frame mapDefined (frameCoordinates_defined (initial := initial)
    normalizerDefined firstDefined), frameField_along_inverse data factor frame mapDefined
      (frameCoordinates_defined (initial := initial) normalizerDefined lastDefined),
    frameCoordinates_eval normalizerDefined firstDefined, frameCoordinates_eval normalizerDefined lastDefined]
  exact frame_inverse_difference_le data factor frame (normalizer.eval (Point.environment point))
    ⟨(first.eval point).x, (first.eval point).y⟩ ⟨(last.eval point).x, (last.eval point).y⟩ initial
    initialCoefficient floor radialAllowance angularAllowance initialPositive floorPositive firstFloor
    radialNonnegative radialPaid angularPaid

end AlongCurves

section Turning

open Purelib.Geometry.Rational.Plane

/-- The actual scalar-times-rotation coordinate field has the same turning form as its original rotation.

Both supplied Jacobian caches retain their genuine formal first jets. The
nonzero scalar's full derivative is an explicit radial term before it
cancels; the original nonzero initial frame vector cancels by quadratic
multiplication. No metric equation, source admission or period is assumed.
-/
theorem frameCoordinates_turning {parameter : Rational} (positive : 0 < parameter)
    {normalizer : RationalFunction 2} {rotation : RationalMap} {initial : Pair Rational parameter}
    {point : Point Rational} (normalizerDefined : normalizer.Defined (Point.environment point))
    (normalizerNonzero : normalizer.eval (Point.environment point) ≠ 0)
    (rotationDefined : rotation.Defined point)
    (rotationNonzero : (⟨(rotation.eval point).x, (rotation.eval point).y⟩ : Pair Rational parameter) ≠ 0)
    (initialNonzero : initial ≠ 0) (rotationExpressions : RationalMap.Expressions rotation)
    (coordinatesExpressions : RationalMap.Expressions (frameCoordinates normalizer rotation initial))
    (velocity : Point Rational) :
    let value := (frameCoordinates normalizer rotation initial).eval point
    let derivative := transform (Matrix.RationalFunctions.eval (Point.environment point)
      coordinatesExpressions.jacobian) velocity
    let position := rotation.eval point
    let tangent := transform (Matrix.RationalFunctions.eval (Point.environment point) rotationExpressions.jacobian)
      velocity
    Turn.Differential.eta (⟨value.x, value.y⟩ : Pair Rational parameter) ⟨derivative.x, derivative.y⟩ =
      Turn.Differential.eta (⟨position.x, position.y⟩ : Pair Rational parameter) ⟨tangent.x, tangent.y⟩ := by
  let position : Pair Rational parameter := ⟨(rotation.eval point).x, (rotation.eval point).y⟩
  let actual := transform (Matrix.RationalFunctions.eval (Point.environment point) rotationExpressions.jacobian)
    velocity
  let tangent : Pair Rational parameter := ⟨actual.x, actual.y⟩
  let factor := normalizer.eval (Point.environment point)
  let radial := (normalizer.derivative 0).eval (Point.environment point) * velocity.x +
    (normalizer.derivative 1).eval (Point.environment point) * velocity.y
  have value := frameCoordinates_eval (initial := initial) normalizerDefined rotationDefined
  have derivative := frameCoordinates_derivative (initial := initial) normalizerDefined rotationDefined
    rotationExpressions coordinatesExpressions velocity
  have commute (first second : Pair Rational parameter) : first * second = second * first := by
    apply Pair.ext <;> simp only [Pair.mul_re, Pair.mul_im] <;> ring1
  have productNonzero := Pair.mul_ne_zero_of_pos_parameter positive position initial rotationNonzero initialNonzero
  have reordered : Pair.scale radial (position * initial) + Pair.scale factor (tangent * initial) =
      Pair.scale factor (tangent * initial) + Pair.scale radial (position * initial) := by
    apply Pair.ext <;> simp only [Pair.add_re, Pair.add_im] <;> ring1
  have scaled := Turn.Differential.scale_radial positive (position * initial) (tangent * initial)
    productNonzero factor radial normalizerNonzero
  have multiplied := Turn.Differential.multiply positive initial position tangent initialNonzero rotationNonzero
  rewrite [commute initial position, commute initial tangent] at multiplied
  dsimp only at value derivative ⊢
  rewrite [value, derivative]
  change Turn.Differential.eta (Pair.scale factor (position * initial))
    (Pair.scale radial (position * initial) + Pair.scale factor (tangent * initial)) = _
  exact (congrArg (Turn.Differential.eta (Pair.scale factor (position * initial))) reordered).trans
    (scaled.trans multiplied)

end Turning

section NormalizerCoherence

variable {metric : Field} {point : Point Rational} {admitted : metric.Admitted point}
  {parameter : Rational} {density : RationalFunction 2}

/-- Two independent normalizers retain the exact physical metric difference of their original frame coordinates.

The same original inverse frame and initial vector act on both readings.
Its actual first metric coefficient converts their full coordinate
quadrance into the original physical metric quadrance.
-/
theorem frame_inverse_two_normalizers_norm
    (data : Field.Differential metric point admitted) (factor : Field.DeterminantFactor metric parameter density)
    (frame : Gram.Frame data.form (factor.parameterMap data) (⟨1, 0⟩ : Point Rational))
    (firstScalar lastScalar : Rational) (first last initial : Pair Rational parameter) :
    let before := Pair.scale firstScalar (first * initial)
    let after := Pair.scale lastScalar (last * initial)
    let beforePhysical := transform frame.map.inverse.matrix (⟨before.re, before.im⟩ : Point Rational)
    let afterPhysical := transform frame.map.inverse.matrix (⟨after.re, after.im⟩ : Point Rational)
    data.form.matrix.a * data.form.quadrance
      ⟨beforePhysical.x - afterPhysical.x, beforePhysical.y - afterPhysical.y⟩ =
        (Pair.scale firstScalar first - Pair.scale lastScalar last).norm * initial.norm := by
  have actual := frame_inverse_difference_norm data factor frame 1
    (Pair.scale firstScalar first) (Pair.scale lastScalar last) initial
  dsimp only at actual ⊢
  rewrite [Pair.scale_one, Pair.scale_one, Pair.scale_mul, Pair.scale_mul,
    show (1 : Rational) ^ 2 = 1 by decide, Fraction.Field.one_mul] at actual
  exact actual

/-- One hybrid coordinate value bounds both the genuine angular and normalizer differences.

The same retained inverse frame and original initial vector act on both
independent readings. The estimate keeps the second rotation's actual norm;
no unit, endpoint or parallel-transport equation is assumed.
-/
theorem frame_inverse_two_normalizers_le
    (data : Field.Differential metric point admitted) (factor : Field.DeterminantFactor metric parameter density)
    (frame : Gram.Frame data.form (factor.parameterMap data) (⟨1, 0⟩ : Point Rational))
    (firstScalar lastScalar : Rational) (first last initial : Pair Rational parameter) :
    let before := Pair.scale firstScalar (first * initial)
    let after := Pair.scale lastScalar (last * initial)
    let beforePhysical := transform frame.map.inverse.matrix (⟨before.re, before.im⟩ : Point Rational)
    let afterPhysical := transform frame.map.inverse.matrix (⟨after.re, after.im⟩ : Point Rational)
    data.form.matrix.a * data.form.quadrance
      ⟨beforePhysical.x - afterPhysical.x, beforePhysical.y - afterPhysical.y⟩ ≤
        2 * (firstScalar ^ 2 * (first - last).norm +
          (firstScalar - lastScalar) ^ 2 * last.norm) * initial.norm := by
  let angular := Pair.scale firstScalar (first - last)
  let radial := Pair.scale (firstScalar - lastScalar) last
  have split : Pair.scale firstScalar first - Pair.scale lastScalar last = angular + radial := by
    apply Pair.ext <;> simp only [-eq_self, -iff_self, Pair.sub_re, Pair.sub_im, Pair.add_re, Pair.add_im]
    all_goals dsimp only [-eq_self, -iff_self, angular, radial, Pair.scale]
    all_goals simp only [-eq_self, -iff_self, Pair.sub_re, Pair.sub_im]
    all_goals ring1
  have square := Pair.norm_nonneg factor.parameter_positive.le (angular - radial)
  have identity : (angular - radial).norm =
      2 * (angular.norm + radial.norm) - (angular + radial).norm := by
    dsimp only [-eq_self, -iff_self, Pair.norm]
    simp only [-eq_self, -iff_self, Pair.sub_re, Pair.sub_im, Pair.add_re, Pair.add_im]
    ring1
  rewrite [identity] at square
  have paid := Arithmetic.le_of_sub_nonneg_direct square
  have exactNorm := frame_inverse_two_normalizers_norm data factor frame firstScalar lastScalar first last initial
  dsimp only at exactNorm ⊢
  apply exactNorm.trans_le
  rewrite [split]
  exact (Arithmetic.mul_le_mul_of_nonneg_right_direct paid
    (Pair.norm_nonneg factor.parameter_positive.le initial)).trans_eq (by
      dsimp only [-eq_self, -iff_self, angular, radial]
      rewrite [Pair.norm_scale, Pair.norm_scale]
      ring1)

/-- Same-target scalar residuals and independent angular payments bound the actual inverse-frame fields.

The positive scalar floor bounds both independently retained normalizers
through their actual common target. Their separate square residuals,
angular payment and the genuine metric floor pay the full field distance.
-/
theorem frame_inverse_two_normalizers_paid_le
    (data : Field.Differential metric point admitted) (factor : Field.DeterminantFactor metric parameter density)
    (frame : Gram.Frame data.form (factor.parameterMap data) (⟨1, 0⟩ : Point Rational))
    (firstScalar lastScalar : Rational) (first last initial : Pair Rational parameter)
    (target scalarFloor metricFloor firstError lastError scalarBound angularBound lastNormBound : Rational)
    (firstPositive : 0 < firstScalar) (lastPositive : 0 < lastScalar)
    (scalarFloorPositive : 0 < scalarFloor) (targetFloor : scalarFloor ^ 2 ≤ target)
    (firstUpper : target ≤ firstScalar ^ 2) (lastUpper : target ≤ lastScalar ^ 2)
    (firstPaid : firstScalar ^ 2 - target ≤ firstError) (lastPaid : lastScalar ^ 2 - target ≤ lastError)
    (metricFloorPositive : 0 < metricFloor) (metricLower : metricFloor ≤ data.form.matrix.a)
    (scalarUpper : firstScalar ^ 2 ≤ scalarBound) (angularPaid : (first - last).norm ≤ angularBound)
    (lastNormPaid : last.norm ≤ lastNormBound) :
    let before := Pair.scale firstScalar (first * initial)
    let after := Pair.scale lastScalar (last * initial)
    let beforePhysical := transform frame.map.inverse.matrix (⟨before.re, before.im⟩ : Point Rational)
    let afterPhysical := transform frame.map.inverse.matrix (⟨after.re, after.im⟩ : Point Rational)
    data.form.quadrance ⟨beforePhysical.x - afterPhysical.x, beforePhysical.y - afterPhysical.y⟩ ≤
      2 * (scalarBound * angularBound + ((firstError + lastError) / scalarFloor) ^ 2 * lastNormBound) *
        initial.norm / metricFloor := by
  dsimp only
  let before := Pair.scale firstScalar
    (first * initial)
  let after := Pair.scale lastScalar
    ((last : Pair Rational parameter) * initial)
  let difference : Point Rational :=
    ⟨(transform frame.map.inverse.matrix (⟨before.re, before.im⟩ : Point Rational)).x -
      (transform frame.map.inverse.matrix (⟨after.re, after.im⟩ : Point Rational)).x,
      (transform frame.map.inverse.matrix (⟨before.re, before.im⟩ : Point Rational)).y -
      (transform frame.map.inverse.matrix (⟨after.re, after.im⟩ : Point Rational)).y⟩
  have scalarPaid := Bounds.Square.difference_sq_le_of_residuals _ _ target scalarFloor firstError lastError
    firstPositive lastPositive scalarFloorPositive targetFloor firstUpper lastUpper firstPaid lastPaid
  have angularNonnegative := (Pair.norm_nonneg factor.parameter_positive.le
    (first -
      last)).trans angularPaid
  have angularEstimate := (Arithmetic.mul_le_mul_of_nonneg_left_direct angularPaid
    (Arithmetic.sq_nonneg_direct _)).trans
      (Arithmetic.mul_le_mul_of_nonneg_right_direct scalarUpper angularNonnegative)
  have radialEstimate := (Arithmetic.mul_le_mul_of_nonneg_left_direct lastNormPaid
    (Arithmetic.sq_nonneg_direct _)).trans
      (Arithmetic.mul_le_mul_of_nonneg_right_direct scalarPaid
        ((Pair.norm_nonneg factor.parameter_positive.le _).trans lastNormPaid))
  have total := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct angularEstimate radialEstimate) (by decide : (0 : Rational) ≤ 2))
    (Pair.norm_nonneg factor.parameter_positive.le initial)
  have actual := frame_inverse_two_normalizers_le data factor frame
    firstScalar lastScalar
    first last initial
  have floorPaid := Arithmetic.mul_le_mul_of_nonneg_right_direct metricLower
    (data.form.quadrance_nonneg data.positive difference)
  apply (Fraction.Order.Field.le_div_iff_pos metricFloorPositive).mpr
  exact (show _ = metricFloor * data.form.quadrance difference by ring1).trans_le
    (floorPaid.trans (actual.trans total))

variable {map first last : RationalMap} {firstNormalizer lastNormalizer : RationalFunction 2}
  {alongAdmitted : metric.Admitted (map.eval point)}

/-- Independent same-target square payments and angular observations control both original fields along a curve.

Each normalizer, rotation and physical field retains its own rational owner.
The actual metric and scalar floors, genuine target-square residuals and
same-time angular payment derive the physical distance through a single
hybrid estimate. No endpoint or desired field equality is an input.
-/
theorem frameField_along_two_normalizers_le
    (data : Field.Differential metric (map.eval point) alongAdmitted)
    (factor : Field.DeterminantFactor metric parameter density)
    (frame : Gram.Frame data.form (factor.parameterMap data) (⟨1, 0⟩ : Point Rational))
    (initial : Pair Rational parameter) (mapDefined : map.Defined point)
    (firstDomain : firstNormalizer.Defined (Point.environment point))
    (lastDomain : lastNormalizer.Defined (Point.environment point))
    (firstDefined : first.Defined point) (lastDefined : last.Defined point)
    (target scalarFloor metricFloor firstError lastError scalarBound angularBound lastNormBound : Rational)
    (firstPositive : 0 < firstNormalizer.eval (Point.environment point))
    (lastPositive : 0 < lastNormalizer.eval (Point.environment point))
    (scalarFloorPositive : 0 < scalarFloor) (targetFloor : scalarFloor ^ 2 ≤ target)
    (firstUpper : target ≤ firstNormalizer.eval (Point.environment point) ^ 2)
    (lastUpper : target ≤ lastNormalizer.eval (Point.environment point) ^ 2)
    (firstPaid : firstNormalizer.eval (Point.environment point) ^ 2 - target ≤ firstError)
    (lastPaid : lastNormalizer.eval (Point.environment point) ^ 2 - target ≤ lastError)
    (metricFloorPositive : 0 < metricFloor) (metricLower : metricFloor ≤ data.form.matrix.a)
    (scalarUpper : firstNormalizer.eval (Point.environment point) ^ 2 ≤ scalarBound)
    (angularPaid : ((⟨(first.eval point).x, (first.eval point).y⟩ : Pair Rational parameter) -
      ⟨(last.eval point).x, (last.eval point).y⟩).norm ≤ angularBound)
    (lastNormPaid : (⟨(last.eval point).x, (last.eval point).y⟩ : Pair Rational parameter).norm ≤ lastNormBound) :
    let before := (frameField (metric.compose map) (density.compose (Point.environment map))
      (frameCoordinates firstNormalizer first initial)).eval point
    let after := (frameField (metric.compose map) (density.compose (Point.environment map))
      (frameCoordinates lastNormalizer last initial)).eval point
    data.form.quadrance ⟨before.x - after.x, before.y - after.y⟩ ≤
      2 * (scalarBound * angularBound + ((firstError + lastError) / scalarFloor) ^ 2 * lastNormBound) *
        initial.norm / metricFloor := by
  dsimp only
  rewrite [frameField_along_inverse data factor frame mapDefined
    (frameCoordinates_defined (initial := initial) firstDomain firstDefined),
    frameField_along_inverse data factor frame mapDefined
      (frameCoordinates_defined (initial := initial) lastDomain lastDefined),
    frameCoordinates_eval firstDomain firstDefined, frameCoordinates_eval lastDomain lastDefined]
  exact frame_inverse_two_normalizers_paid_le data factor frame
    (firstNormalizer.eval (Point.environment point)) (lastNormalizer.eval (Point.environment point))
    ⟨(first.eval point).x, (first.eval point).y⟩ ⟨(last.eval point).x, (last.eval point).y⟩ initial
    target scalarFloor metricFloor firstError lastError scalarBound angularBound lastNormBound
    firstPositive lastPositive scalarFloorPositive targetFloor firstUpper lastUpper firstPaid lastPaid
    metricFloorPositive metricLower scalarUpper angularPaid lastNormPaid

end NormalizerCoherence

section PhysicalTurning

open Purelib.Geometry.Rational.Plane

variable {metric : Field} {parameter : Rational} {density normalizer : RationalFunction 2}
  {map rotation : RationalMap} {point : Point Rational} {admitted : metric.Admitted (map.eval point)}
  {initial : Pair Rational parameter}

/-- Both genuine inverse-frame jets give the actual physical field its original rotation's turning form.

The frame varies at the original curve-map image along its true Jacobian
velocity. Its variation and the independently retained physical field jet
are summed before the nonzero normalizer and initial-vector factors cancel.
No parallel equation, endpoint identification or source admission is assumed.
-/
theorem frameField_along_turning (positive : 0 < parameter)
    (data : Field.Differential metric (map.eval point) admitted)
    (factor : Field.DeterminantFactor metric parameter density)
    (frame : Gram.Frame data.form (factor.parameterMap data) (⟨1, 0⟩ : Point Rational))
    (connection : Connection data) (mapDefined : map.Defined point)
    (mapExpressions : RationalMap.Expressions map)
    (normalizerDefined : normalizer.Defined (Point.environment point))
    (normalizerNonzero : normalizer.eval (Point.environment point) ≠ 0)
    (rotationDefined : rotation.Defined point)
    (rotationNonzero : (⟨(rotation.eval point).x, (rotation.eval point).y⟩ : Pair Rational parameter) ≠ 0)
    (initialNonzero : initial ≠ 0) (rotationExpressions : RationalMap.Expressions rotation)
    (coordinateExpressions : RationalMap.Expressions (frameCoordinates normalizer rotation initial))
    (fieldExpressions : RationalMap.Expressions
      (frameField (metric.compose map) (density.compose (Point.environment map))
        (frameCoordinates normalizer rotation initial))) (velocity : Point Rational) :
    let physicalVelocity :=
      transform (Matrix.RationalFunctions.eval (Point.environment point) mapExpressions.jacobian) velocity
    let value := (frameField (metric.compose map) (density.compose (Point.environment map))
      (frameCoordinates normalizer rotation initial)).eval point
    let position := transform frame.map.matrix value
    let variation := transform (Frame.variation connection frame physicalVelocity) value
    let derivative := transform frame.map.matrix
      (transform (Matrix.RationalFunctions.eval (Point.environment point) fieldExpressions.jacobian) velocity)
    let rotationPoint := rotation.eval point
    let rotationTangent :=
      transform (Matrix.RationalFunctions.eval (Point.environment point) rotationExpressions.jacobian) velocity
    Turn.Differential.eta (⟨position.x, position.y⟩ : Pair Rational parameter)
      ⟨variation.x + derivative.x, variation.y + derivative.y⟩ =
        Turn.Differential.eta (⟨rotationPoint.x, rotationPoint.y⟩ : Pair Rational parameter)
          ⟨rotationTangent.x, rotationTangent.y⟩ := by
  have coordinatesDefined := frameCoordinates_defined (initial := initial) normalizerDefined rotationDefined
  have position := frameField_along_position data factor frame mapDefined coordinatesDefined
  have derivative := frameField_along_derivative data factor frame connection mapDefined mapExpressions
    coordinatesDefined coordinateExpressions fieldExpressions velocity
  have cancelled := frameCoordinates_turning positive normalizerDefined normalizerNonzero rotationDefined
    rotationNonzero initialNonzero rotationExpressions coordinateExpressions velocity
  dsimp only at position derivative cancelled ⊢
  have first := congrArg Point.x position
  have last := congrArg Point.y position
  have firstDerivative := congrArg Point.x derivative
  have lastDerivative := congrArg Point.y derivative
  dsimp only at first last firstDerivative lastDerivative
  rewrite [first, last, firstDerivative, lastDerivative]
  exact cancelled

end PhysicalTurning

end Purelib.Geometry.Plane.Metric.Connection.Transport

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Algebra.Quadratic (Pair)

/-- The original frame-coordinate product preserves the three supplied literal denominator floors.

The two output denominators are the same retained scalar denominator
times the two original rotation denominators. The initial vector changes
only numerator coefficients; no field, rotation or quotient is replaced.
-/
theorem frameCoordinates_denominator_lower {parameter : Rational} (normalizer : RationalFunction 2)
    (rotation : RationalMap) (initial : Pair Rational parameter) (environment : Fin 2 → Rational)
    (normalizerLower : 1 ≤ normalizer.denominator.eval environment)
    (firstLower : 1 ≤ rotation.x.denominator.eval environment)
    (lastLower : 1 ≤ rotation.y.denominator.eval environment) :
    1 ≤ (frameCoordinates normalizer rotation initial).x.denominator.eval environment ∧
      1 ≤ (frameCoordinates normalizer rotation initial).y.denominator.eval environment := by
  have zeroOne : (0 : Rational) ≤ 1 := by decide
  have product : 1 ≤ rotation.x.denominator.eval environment * rotation.y.denominator.eval environment :=
    (show (1 : Rational) = 1 * 1 by decide).trans_le
      (Arithmetic.mul_le_mul_direct firstLower lastLower zeroOne (zeroOne.trans firstLower))
  have whole : 1 ≤ normalizer.denominator.eval environment *
      (rotation.x.denominator.eval environment * rotation.y.denominator.eval environment) :=
    (show (1 : Rational) = 1 * 1 by decide).trans_le
      (Arithmetic.mul_le_mul_direct normalizerLower product zeroOne (zeroOne.trans normalizerLower))
  constructor
  all_goals
    change (1 : Rational) ≤ (Sparse.mul normalizer.denominator
      (Sparse.mul (Sparse.mul rotation.x.denominator (Sparse.constant 1))
        (Sparse.mul rotation.y.denominator (Sparse.constant 1)))).eval environment
    rewrite [Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_constant,
      Fraction.Field.mul_one_direct, Fraction.Field.mul_one_direct]
    exact whole

/-- The true inverse-frame quotient retains denominator floors from its original divisor numerators.

The source coordinates and mixed metric denominator retain their supplied
floors. Division by the density and first metric coefficient uses those
same literal numerator tables, so the original field's displayed
denominators inherit a unit floor without a substituted square root.
-/
theorem frameField_denominator_lower (metric : Field) (density : RationalFunction 2) (coordinates : RationalMap)
    (environment : Fin 2 → Rational)
    (firstLower : 1 ≤ coordinates.x.denominator.eval environment)
    (lastLower : 1 ≤ coordinates.y.denominator.eval environment)
    (mixedLower : 1 ≤ metric.xy.denominator.eval environment)
    (firstNumerator : 1 ≤ metric.xx.numerator.eval environment)
    (densityNumerator : 1 ≤ density.numerator.eval environment) :
    1 ≤ (frameField metric density coordinates).x.denominator.eval environment ∧
      1 ≤ (frameField metric density coordinates).y.denominator.eval environment := by
  have zeroOne : (0 : Rational) ≤ 1 := by decide
  have second : 1 ≤ coordinates.y.denominator.eval environment * density.numerator.eval environment :=
    (show (1 : Rational) = 1 * 1 by decide).trans_le
      (Arithmetic.mul_le_mul_direct lastLower densityNumerator zeroOne (zeroOne.trans lastLower))
  have mixed : 1 ≤ metric.xy.denominator.eval environment *
      (coordinates.y.denominator.eval environment * density.numerator.eval environment) :=
    (show (1 : Rational) = 1 * 1 by decide).trans_le
      (Arithmetic.mul_le_mul_direct mixedLower second zeroOne (zeroOne.trans mixedLower))
  have inner : 1 ≤ coordinates.x.denominator.eval environment *
      (metric.xy.denominator.eval environment *
        (coordinates.y.denominator.eval environment * density.numerator.eval environment)) :=
    (show (1 : Rational) = 1 * 1 by decide).trans_le
      (Arithmetic.mul_le_mul_direct firstLower mixed zeroOne (zeroOne.trans firstLower))
  constructor
  · change (1 : Rational) ≤ (Sparse.mul
      (Sparse.mul coordinates.x.denominator (Sparse.mul metric.xy.denominator
        (Sparse.mul coordinates.y.denominator density.numerator))) metric.xx.numerator).eval environment
    rewrite [Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_mul]
    exact (show (1 : Rational) = 1 * 1 by decide).trans_le
      (Arithmetic.mul_le_mul_direct inner firstNumerator zeroOne (zeroOne.trans inner))
  · change (1 : Rational) ≤ (Sparse.mul coordinates.y.denominator density.numerator).eval environment
    rewrite [Sparse.eval_mul]
    exact second

end Purelib.Geometry.Plane.Metric.Connection.Transport

end

namespace Purelib.Geometry.Plane.Metric.Connection.Transport

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- Two original along-map inverse-frame fields are related by their actual scalar ratio and retained rotation phase.

Both metric samples, determinant-factor frames and rational-map factory
identities remain operands. The source phase and scalar are canceled only
under their genuine nonzero evidence. The target inverse is supplied and
consumed literally; no field, frame, normalizer, path or observation is
constructed, and no parallel-field equation is assumed.
-/
theorem frameField_along_action {parameter : Rational} {metric : Field}
    {density sourceNormalizer targetNormalizer : RationalFunction 2}
    {sourceMap targetMap sourceRotation targetRotation sourceField targetField : RationalMap}
    {sourcePoint targetPoint : Point Rational}
    {sourceAdmitted : metric.Admitted (sourceMap.eval sourcePoint)}
    {targetAdmitted : metric.Admitted (targetMap.eval targetPoint)}
    (sourceData : Field.Differential metric (sourceMap.eval sourcePoint) sourceAdmitted)
    (targetData : Field.Differential metric (targetMap.eval targetPoint) targetAdmitted)
    (factor : Field.DeterminantFactor metric parameter density)
    (sourceFrame : Gram.Frame sourceData.form (factor.parameterMap sourceData) (⟨1, 0⟩ : Point Rational))
    (targetFrame : Gram.Frame targetData.form (factor.parameterMap targetData) (⟨1, 0⟩ : Point Rational))
    (inverseTarget : Matrix Rational) (inverse_eq : inverseTarget = targetFrame.map.inverse.matrix)
    (initial : Pair Rational parameter)
    (sourceOriginal : sourceField = frameField (metric.compose sourceMap)
      (density.compose (Point.environment sourceMap)) (frameCoordinates sourceNormalizer sourceRotation initial))
    (targetOriginal : targetField = frameField (metric.compose targetMap)
      (density.compose (Point.environment targetMap)) (frameCoordinates targetNormalizer targetRotation initial))
    (sourceMapDefined : sourceMap.Defined sourcePoint) (targetMapDefined : targetMap.Defined targetPoint)
    (sourceNormalizerDefined : sourceNormalizer.Defined (Point.environment sourcePoint))
    (targetNormalizerDefined : targetNormalizer.Defined (Point.environment targetPoint))
    (sourceRotationDefined : sourceRotation.Defined sourcePoint)
    (targetRotationDefined : targetRotation.Defined targetPoint)
    (sourceScalarNonzero : sourceNormalizer.eval (Point.environment sourcePoint) ≠ 0)
    (sourceRotationNonzero :
      (⟨(sourceRotation.eval sourcePoint).x, (sourceRotation.eval sourcePoint).y⟩ : Pair Rational parameter).norm ≠ 0)
    (phase : Pair Rational parameter)
    (phaseOriginal : phase =
      (⟨(targetRotation.eval targetPoint).x, (targetRotation.eval targetPoint).y⟩ : Pair Rational parameter) *
        (⟨(sourceRotation.eval sourcePoint).x, (sourceRotation.eval sourcePoint).y⟩ :
          Pair Rational parameter).inverse) :
    Gram.Frame.action sourceFrame targetFrame inverseTarget inverse_eq
      (sourceNormalizer.eval (Point.environment sourcePoint))
      (targetNormalizer.eval (Point.environment targetPoint)) phase (sourceField.eval sourcePoint) =
        targetField.eval targetPoint := by
  cases sourceOriginal
  cases targetOriginal
  cases inverse_eq
  cases phaseOriginal
  let first : Pair Rational parameter :=
    ⟨(sourceRotation.eval sourcePoint).x, (sourceRotation.eval sourcePoint).y⟩
  let last : Pair Rational parameter :=
    ⟨(targetRotation.eval targetPoint).x, (targetRotation.eval targetPoint).y⟩
  let firstScalar := sourceNormalizer.eval (Point.environment sourcePoint)
  let lastScalar := targetNormalizer.eval (Point.environment targetPoint)
  have sourceCoordinates := frameCoordinates_eval (initial := initial)
    sourceNormalizerDefined sourceRotationDefined
  have targetCoordinates := frameCoordinates_eval (initial := initial)
    targetNormalizerDefined targetRotationDefined
  have sourceValue := (frameField_along_position sourceData factor sourceFrame sourceMapDefined
    (frameCoordinates_defined (initial := initial) sourceNormalizerDefined sourceRotationDefined)).trans
      sourceCoordinates
  have targetValue := (frameField_along_inverse targetData factor targetFrame targetMapDefined
    (frameCoordinates_defined (initial := initial) targetNormalizerDefined targetRotationDefined)).trans
      (congrArg (transform targetFrame.map.inverse.matrix) targetCoordinates)
  have product : Pair.scale (lastScalar / firstScalar)
      ((last * first.inverse) * Pair.scale firstScalar (first * initial)) =
      Pair.scale lastScalar (last * initial) := by
    rewrite [Pair.mul_scale, Pair.scale_scale,
      Fraction.Field.div_mul_cancel_of_ne lastScalar firstScalar sourceScalarNonzero]
    rewrite [mul_assoc last first.inverse (first * initial), ← mul_assoc first.inverse first initial,
      Pair.inverse_mul first sourceRotationNonzero, one_mul]
    rfl
  apply Eq.trans _ targetValue.symm
  rewrite [Gram.Frame.action_original, sourceValue]
  exact congrArg (fun value : Pair Rational parameter =>
    transform targetFrame.map.inverse.matrix (⟨value.re, value.im⟩ : Point Rational)) product

end Purelib.Geometry.Plane.Metric.Connection.Transport

namespace Purelib.Geometry.Plane.Metric.Connection.Transport

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition (Source)

/-- Two retained inverse-Jacobian fields preserve the original target metric pairing at the actual chart image.

The original source and target metric differentials, two independent
composition witnesses and the same cached chart Jacobian remain operands.
Both field values follow their genuine rational factories and domains;
no constant metric, parallel-field equation or endpoint identification is
assumed.
-/
theorem pullbackField_pairing {metric : Field} {map : RationalMap}
    {expressions : RationalMap.Expressions map} {left right leftComposed rightComposed : RationalMap}
    {leftClearing rightClearing : Source (Point.environment map)}
    (leftActual : RationalMap.Composition.Realization left map leftClearing leftComposed)
    (rightActual : RationalMap.Composition.Realization right map rightClearing rightComposed)
    (pullback : Field.Pullback metric expressions)
    {point : Point Rational} {admitted : expressions.Admitted point}
    (data : RationalMap.Differential expressions point admitted)
    {targetAdmitted : metric.Admitted data.image}
    (targetData : Field.Differential metric data.image targetAdmitted)
    {sourceAdmitted : pullback.source.Admitted point}
    (sourceData : Field.Differential pullback.source point sourceAdmitted)
    (leftDefined : left.Defined data.image) (rightDefined : right.Defined data.image) :
    sourceData.form.pairing ((pullbackField expressions leftActual).eval point)
      ((pullbackField expressions rightActual).eval point) =
        targetData.form.pairing (left.eval data.image) (right.eval data.image) := by
  have first : transform data.jacobian ((pullbackField expressions leftActual).eval point) =
      left.eval data.image := by
    rewrite [pullbackField_eval leftActual data leftDefined, ← Point.Vector.transform_mul,
      data.mul_inverse, Point.Vector.transform_identity]
    rfl
  have last : transform data.jacobian ((pullbackField expressions rightActual).eval point) =
      right.eval data.image := by
    rewrite [pullbackField_eval rightActual data rightDefined, ← Point.Vector.transform_mul,
      data.mul_inverse, Point.Vector.transform_identity]
    rfl
  rewrite [pullback.source_cache data targetData sourceData, Gram.pullback_pairing, first, last]
  rfl

/-- The true covariant residual of a retained pulled field has the same metric quadrance as its target residual.

Both original metric first jets, chart inverse-derivative values, target,
composed and physical field expression caches are retained. The actual
Jacobian covariance and original Gram pullback derive this identity, so a
paid target residual bounds this same source field without a prescribed
residual equation or metric-shape restriction.
-/
theorem pullbackField_covariant_quadrance {metric : Field} {map : RationalMap}
    {expressions : RationalMap.Expressions map} {target composed : RationalMap}
    {clearing : Source (Point.environment map)}
    (actual : RationalMap.Composition.Realization target map clearing composed)
    (pullback : Field.Pullback metric expressions)
    {point : Point Rational} {admitted : expressions.Admitted point}
    (data : RationalMap.Differential expressions point admitted)
    {inverse : RationalMap.InverseDerivatives expressions} (values : inverse.Values data)
    (targetDefined : target.Defined data.image) (targetExpressions : RationalMap.Expressions target)
    (composedExpressions : RationalMap.Expressions composed)
    (fieldExpressions : RationalMap.Expressions (pullbackField expressions actual))
    {targetAdmitted : metric.Admitted data.image}
    {targetData : Field.Differential metric data.image targetAdmitted} (targetConnection : Connection targetData)
    {sourceAdmitted : pullback.source.Admitted point}
    {sourceData : Field.Differential pullback.source point sourceAdmitted} (sourceConnection : Connection sourceData)
    (velocity : Point Rational) :
    sourceData.form.quadrance (sourceConnection.covariantDerivative velocity
      ((pullbackField expressions actual).eval point)
      (transform (Matrix.RationalFunctions.eval (Point.environment point) fieldExpressions.jacobian) velocity)) =
        targetData.form.quadrance (targetConnection.covariantDerivative (transform data.jacobian velocity)
          (target.eval data.image)
          (transform (Matrix.RationalFunctions.eval (Point.environment data.image) targetExpressions.jacobian)
            (transform data.jacobian velocity))) := by
  have covariant := pullbackField_covariantDerivative actual pullback data values targetDefined
    targetExpressions composedExpressions fieldExpressions targetConnection sourceConnection velocity
  rewrite [pullback.source_cache data targetData sourceData, Gram.pullback_quadrance, covariant]
  rfl

end Purelib.Geometry.Plane.Metric.Connection.Transport

namespace Purelib.Geometry.Plane.Metric.Connection.Transport

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform)

/-- The inverse-chart product rule recovers both original target value and derivative.

The supplied inverse partials and target first jet remain original operands.
The value may vary arbitrarily; cancellation uses the genuine derivative of
the retained inverse, rather than a constant-field or residual premise.
-/
theorem inverseJet_pushforward
    {map : RationalMap} {expressions : RationalMap.Expressions map}
    {point : Point Rational} {admitted : expressions.Admitted point}
    (data : RationalMap.Differential expressions point admitted)
    {inverse : RationalMap.InverseDerivatives expressions} (values : inverse.Values data)
    (velocity value derivative : Point Rational) :
    data.pushforwardDerivative velocity (transform data.inverse value)
      (⟨(transform (values.along velocity) value).x + (transform data.inverse derivative).x,
        (transform (values.along velocity) value).y + (transform data.inverse derivative).y⟩ : Point Rational) =
      derivative := by
  have constant := frame_pushforwardDerivative data values value velocity
  have canceled : transform data.jacobian (transform data.inverse derivative) = derivative := by
    rewrite [← Point.Vector.transform_mul, data.mul_inverse, Point.Vector.transform_identity]
    rfl
  calc
    _ = (⟨(data.pushforwardDerivative velocity (transform data.inverse value)
          (transform (values.along velocity) value)).x +
        (transform data.jacobian (transform data.inverse derivative)).x,
      (data.pushforwardDerivative velocity (transform data.inverse value)
          (transform (values.along velocity) value)).y +
        (transform data.jacobian (transform data.inverse derivative)).y⟩ : Point Rational) := by
      apply Point.ext <;> dsimp only [RationalMap.Differential.pushforwardDerivative, transform] <;> ring1
    _ = derivative := by
      rewrite [constant, canceled]
      apply Point.ext <;> ring1

/-- The genuine inverse-chart first jet preserves the actual covariant residual quadrance.

Both original metric differentials, connections and the retained chart
inverse-partial bank remain operands. Its additive product rule transfers
any target curve first jet, without constructing ambient field expressions
or prescribing a residual, parallel equation or metric shape.
-/
theorem inverseJet_covariant_quadrance
    {metric : Field} {map : RationalMap} {expressions : RationalMap.Expressions map}
    (pullback : Field.Pullback metric expressions)
    {point : Point Rational} {admitted : expressions.Admitted point}
    (data : RationalMap.Differential expressions point admitted)
    {inverse : RationalMap.InverseDerivatives expressions} (values : inverse.Values data)
    {targetAdmitted : metric.Admitted data.image}
    {targetData : Field.Differential metric data.image targetAdmitted} (target : Connection targetData)
    {sourceAdmitted : pullback.source.Admitted point}
    {sourceData : Field.Differential pullback.source point sourceAdmitted} (source : Connection sourceData)
    (velocity value derivative : Point Rational) :
    sourceData.form.quadrance (source.covariantDerivative velocity (transform data.inverse value)
      (⟨(transform (values.along velocity) value).x + (transform data.inverse derivative).x,
        (transform (values.along velocity) value).y + (transform data.inverse derivative).y⟩ : Point Rational)) =
      targetData.form.quadrance (target.covariantDerivative (transform data.jacobian velocity) value derivative) := by
  have covariant := pullback_covariantDerivative pullback data target source velocity
    (transform data.inverse value)
    (⟨(transform (values.along velocity) value).x + (transform data.inverse derivative).x,
      (transform (values.along velocity) value).y + (transform data.inverse derivative).y⟩ : Point Rational)
  rewrite [inverseJet_pushforward data values velocity value derivative,
    ← Point.Vector.transform_mul, data.mul_inverse, Point.Vector.transform_identity] at covariant
  rewrite [pullback.source_cache data targetData sourceData, Gram.pullback_quadrance, covariant]
  rfl

end Purelib.Geometry.Plane.Metric.Connection.Transport
