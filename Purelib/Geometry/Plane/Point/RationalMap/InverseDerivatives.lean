module

public import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Genuine derivatives of original inverse Jacobian caches

The refinement retains the original map expression bank and differentiates
its same inverse expressions. Point values retain the original admitted map
differential. The actual quotient rules give the differentiated inverse
identity needed by rational parallel frames.
-/

public section

namespace Purelib.Geometry.Plane.Point.RationalMap

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

set_option genInjectivity false in
/-- Actual inverse-Jacobian partial tables retain their same original map expression bank. -/
structure InverseDerivatives {map : RationalMap} (expressions : Expressions map) where
  /-- Both genuine coordinate partials of the original inverse expression matrix. -/
  partials : Data.Vector (Matrix (RationalFunction 2)) 2
  /-- Each entry differentiates the same retained original inverse cache. -/
  partials_eq : ∀ direction, partials.get direction =
    Matrix.map (RationalFunction.derivative direction) expressions.inverse

constructive_injectivity InverseDerivatives

namespace InverseDerivatives

variable {map : RationalMap} {expressions : Expressions map}

/-- Compute both actual partial tables once from the supplied original inverse expressions. -/
@[expose] def ofExpressions (expressions : Expressions map) : InverseDerivatives expressions :=
  let partials := vectorOfFn (fun direction => Matrix.map (RationalFunction.derivative direction) expressions.inverse)
  ⟨partials, fun direction => vectorOfFn_apply _ direction⟩

/-- Every inverse partial keeps the original map and nonzero-Jacobian domain. -/
theorem defined (inverse : InverseDerivatives expressions) (point : Point Rational)
    (admitted : expressions.Admitted point) (direction : Fin 2) :
    Matrix.RationalFunctions.Defined (inverse.partials.get direction) (Point.environment point) := by
  rewrite [inverse.partials_eq]
  have original := expressions.inverse_defined point admitted.1 admitted.2
  exact ⟨RationalFunction.defined_derivative _ _ _ original.1,
    RationalFunction.defined_derivative _ _ _ original.2.1,
    RationalFunction.defined_derivative _ _ _ original.2.2.1,
    RationalFunction.defined_derivative _ _ _ original.2.2.2⟩

set_option genInjectivity false in
/-- Retained numeric inverse partials use the same original admitted map differential as their index. -/
structure Values (inverse : InverseDerivatives expressions) {point : Point Rational}
    {admitted : expressions.Admitted point} (data : Differential expressions point admitted) where
  /-- Both actual point readings of the original inverse partial bank. -/
  partials : Data.Vector (Matrix Rational) 2
  /-- Each numeric partial reads its exact retained original expression at the original point. -/
  partials_eq : ∀ direction, partials.get direction =
    Matrix.RationalFunctions.eval (Point.environment point) (inverse.partials.get direction)

constructive_injectivity Values

namespace Values

variable {inverse : InverseDerivatives expressions} {point : Point Rational}
variable {admitted : expressions.Admitted point} {data : Differential expressions point admitted}

/-- Read both original inverse partial tables once at the supplied original admitted map cache. -/
@[expose] def ofPoint (inverse : InverseDerivatives expressions) (data : Differential expressions point admitted) :
    Values inverse data :=
  let partials := vectorOfFn (fun direction =>
    Matrix.RationalFunctions.eval (Point.environment point) (inverse.partials.get direction))
  ⟨partials, fun direction => vectorOfFn_apply _ direction⟩

/-- The actual numeric partial differentiates the same original inverse expression. -/
theorem original (values : Values inverse data) (direction : Fin 2) :
    values.partials.get direction = Matrix.RationalFunctions.eval (Point.environment point)
      (Matrix.map (RationalFunction.derivative direction) expressions.inverse) :=
  (values.partials_eq direction).trans
    (congrArg (Matrix.RationalFunctions.eval (Point.environment point)) (inverse.partials_eq direction))

/-- The genuine inverse partial has the reciprocal and adjugate variations of its same original Jacobian.

Both terms use the original numeric Jacobian and its retained first partial.
The scalar derivative is the actual original determinant expression partial.
-/
theorem formula (values : Values inverse data) (direction : Fin 2) :
    values.partials.get direction = Matrix.add
      (Matrix.scalarScale (-((expressions.determinant.derivative direction).eval (Point.environment point)) /
        (data.factor * data.factor)) data.jacobian.adjugate)
      (Matrix.scalarScale data.factor⁻¹ (data.derivatives.get direction).adjugate) := by
  rewrite [values.original, expressions.inverse_eq,
    Matrix.RationalFunctions.derivative_eval_scalarScale direction _ _ _
      (RationalFunction.defined_inv _ _ admitted.2)
      (Matrix.RationalFunctions.defined_adjugate _ _ (expressions.jacobian_defined point admitted.1)),
    RationalFunction.derivative_eval_inv _ _ _ (expressions.determinant_defined point admitted.1) admitted.2,
    RationalFunction.eval_inv _ _ (expressions.determinant_defined point admitted.1) admitted.2,
    Matrix.RationalFunctions.eval_adjugate, Matrix.RationalFunctions.derivative_eval_adjugate,
    ← data.jacobian_eq, ← data.derivative_original, ← data.factor_original]
  rfl

/-- The adjugate product variation is the actual determinant variation times the identity. -/
private theorem adjugate_variation (matrix variation : Matrix Rational) :
    Matrix.add (Matrix.mul matrix variation.adjugate) (Matrix.mul variation matrix.adjugate) =
      Matrix.scalarScale (variation.a * matrix.d + matrix.a * variation.d -
        variation.b * matrix.c - matrix.b * variation.c) Matrix.identity := by
  apply Matrix.ext <;>
    dsimp only [Matrix.add, Matrix.mul, Matrix.adjugate, Matrix.scalarScale, Matrix.identity] <;> ring1

/-- The actual normalized adjugate variation cancels its same original matrix variation. -/
private theorem normalized_variation (matrix variation : Matrix Rational) (nonzero : matrix.determinant ≠ 0) :
    let derivative := variation.a * matrix.d + matrix.a * variation.d -
      variation.b * matrix.c - matrix.b * variation.c
    Matrix.add
      (Matrix.mul matrix (Matrix.add
        (Matrix.scalarScale (-derivative / (matrix.determinant * matrix.determinant)) matrix.adjugate)
        (Matrix.scalarScale matrix.determinant⁻¹ variation.adjugate)))
      (Matrix.mul variation (Matrix.scalarScale matrix.determinant⁻¹ matrix.adjugate)) = ⟨0, 0, 0, 0⟩ := by
  dsimp only
  let derivative := variation.a * matrix.d + matrix.a * variation.d -
    variation.b * matrix.c - matrix.b * variation.c
  have cancel := Fraction.Field.mul_inv_cancel _ nonzero
  have scalar : (-derivative / (matrix.determinant * matrix.determinant)) * matrix.determinant +
      matrix.determinant⁻¹ * derivative = 0 := by
    rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
    calc
      _ = -(matrix.determinant * matrix.determinant⁻¹) * derivative * matrix.determinant⁻¹ +
        matrix.determinant⁻¹ * derivative := by ring1
      _ = 0 := by rewrite [cancel]; ring1
  calc
    _ = Matrix.add
        (Matrix.scalarScale (-derivative / (matrix.determinant * matrix.determinant))
          (Matrix.mul matrix matrix.adjugate))
        (Matrix.scalarScale matrix.determinant⁻¹
          (Matrix.add (Matrix.mul matrix variation.adjugate) (Matrix.mul variation matrix.adjugate))) := by
      apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.mul, Matrix.scalarScale] <;> ring1
    _ = Matrix.scalarScale
        ((-derivative / (matrix.determinant * matrix.determinant)) * matrix.determinant +
          matrix.determinant⁻¹ * derivative) Matrix.identity := by
      rewrite [Matrix.mul_adjugate, adjugate_variation]
      apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.scalarScale] <;> ring1
    _ = ⟨0, 0, 0, 0⟩ := by rewrite [scalar]; rfl

/-- Genuine inverse partials cancel the actual variation of the original Jacobian-inverse product. -/
theorem mul_inverse_derivative (values : Values inverse data) (direction : Fin 2) :
    Matrix.add (Matrix.mul data.jacobian (values.partials.get direction))
      (Matrix.mul (data.derivatives.get direction) data.inverse) = ⟨0, 0, 0, 0⟩ := by
  have determinant := Matrix.RationalFunctions.derivative_eval_determinant direction (Point.environment point)
    expressions.jacobian (expressions.jacobian_defined point admitted.1)
  rewrite [← expressions.determinant_eq, ← data.jacobian_eq, ← data.derivative_original] at determinant
  rewrite [values.formula, data.inverse_eq, determinant, data.factor_eq]
  exact normalized_variation data.jacobian (data.derivatives.get direction)
    (fun zero => data.factor_ne_zero (data.factor_eq.trans zero))

/-- Contract the same retained genuine inverse partials with the actual coordinate velocity. -/
@[expose] def along (values : Values inverse data) (velocity : Point Rational) : Matrix Rational :=
  Matrix.add (Matrix.scalarScale velocity.x (values.partials.get 0))
    (Matrix.scalarScale velocity.y (values.partials.get 1))

/-- The actual velocity contractions cancel the original Jacobian-inverse product variation. -/
theorem mul_inverse_along (values : Values inverse data) (velocity : Point Rational) :
    Matrix.add (Matrix.mul data.jacobian (values.along velocity))
      (Matrix.mul (data.jacobianVariation velocity) data.inverse) = ⟨0, 0, 0, 0⟩ := by
  calc
    _ = Matrix.add
        (Matrix.scalarScale velocity.x (Matrix.add (Matrix.mul data.jacobian (values.partials.get 0))
          (Matrix.mul (data.derivatives.get 0) data.inverse)))
        (Matrix.scalarScale velocity.y (Matrix.add (Matrix.mul data.jacobian (values.partials.get 1))
          (Matrix.mul (data.derivatives.get 1) data.inverse))) := by
      apply Matrix.ext <;>
        dsimp only [along, Differential.jacobianVariation, Matrix.add, Matrix.mul, Matrix.scalarScale] <;> ring1
    _ = ⟨0, 0, 0, 0⟩ := by
      rewrite [values.mul_inverse_derivative 0, values.mul_inverse_derivative 1]
      apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.scalarScale] <;> ring1

/-- The retained inverse product jet recovers the original field and its genuine first derivative.

The same admitted map cache supplies its actual Jacobian and inverse.
The supplied inverse partial values and genuine forward Jacobian variation
cancel both product-rule terms; no new inverse, derivative bank, field,
curve or observation is constructed.
-/
theorem pullback_pushforward {map : RationalMap} {expressions : Expressions map}
    {inverse : InverseDerivatives expressions} {point : Point Rational}
    {admitted : expressions.Admitted point} {data : Differential expressions point admitted}
    (values : Values inverse data) (velocity field derivative : Point Rational) :
    let target := Point.Vector.transform data.jacobian field
    let targetDerivative := data.pushforwardDerivative velocity field derivative
    let first := Point.Vector.transform (values.along velocity) target
    let last := Point.Vector.transform data.inverse targetDerivative
    (⟨first.x + last.x, first.y + last.y⟩ : Point Rational) = derivative := by
  have cancellation : Matrix.add (Matrix.mul (values.along velocity) data.jacobian)
      (Matrix.mul data.inverse (data.jacobianVariation velocity)) = (⟨0, 0, 0, 0⟩ : Matrix Rational) := by
    calc
      _ = Matrix.mul data.inverse (Matrix.mul
          (Matrix.add (Matrix.mul data.jacobian (values.along velocity))
            (Matrix.mul (data.jacobianVariation velocity) data.inverse)) data.jacobian) := by
        rewrite [Matrix.add_mul, Matrix.mul_add,
          ← Matrix.mul_assoc data.inverse (Matrix.mul data.jacobian (values.along velocity)) data.jacobian,
          ← Matrix.mul_assoc data.inverse data.jacobian (values.along velocity),
          data.inverse_mul, Matrix.identity_mul,
          Matrix.mul_assoc (data.jacobianVariation velocity) data.inverse data.jacobian,
          data.inverse_mul, Matrix.mul_identity]
        rfl
      _ = Matrix.mul data.inverse (Matrix.mul (⟨0, 0, 0, 0⟩ : Matrix Rational) data.jacobian) :=
        congrArg (fun matrix => Matrix.mul data.inverse (Matrix.mul matrix data.jacobian))
          (values.mul_inverse_along velocity)
      _ = ⟨0, 0, 0, 0⟩ := by
        apply Matrix.ext <;> dsimp only [Matrix.mul] <;> ring1
  dsimp only
  calc
    _ = (⟨(Point.Vector.transform
            (Matrix.add (Matrix.mul (values.along velocity) data.jacobian)
              (Matrix.mul data.inverse (data.jacobianVariation velocity))) field).x +
          (Point.Vector.transform (Matrix.mul data.inverse data.jacobian) derivative).x,
        (Point.Vector.transform
            (Matrix.add (Matrix.mul (values.along velocity) data.jacobian)
              (Matrix.mul data.inverse (data.jacobianVariation velocity))) field).y +
          (Point.Vector.transform (Matrix.mul data.inverse data.jacobian) derivative).y⟩ : Point Rational) := by
      apply Point.ext <;>
        dsimp only [Differential.pushforwardDerivative, Point.Vector.transform, Matrix.add, Matrix.mul] <;> ring1
    _ = derivative := by
      rewrite [cancellation, data.inverse_mul]
      apply Point.ext <;> dsimp only [Point.Vector.transform, Matrix.identity] <;> ring1

end Values

end InverseDerivatives

end Purelib.Geometry.Plane.Point.RationalMap
