module

public import Purelib.Geometry.Plane.Metric.Field
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Original conformal rational coefficient fields

A supplied original rational coefficient gives the same coefficient on both
axes and zero mixed coefficient. Metric and derivative readings retain that
coefficient's original domain and actual coordinate partials.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Field

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- Construct the original conformal field from its single supplied rational coefficient. -/
@[expose] def conformal (coefficient : RationalFunction 2) : Field :=
  ⟨coefficient, RationalFunction.constant 0, coefficient⟩

namespace Conformal

variable (coefficient : RationalFunction 2) (point : Point Rational)

/-- The original conformal metric has the same scalar reading on both diagonal entries. -/
theorem formAt : (conformal coefficient).formAt point =
    Gram.ofCoefficients (coefficient.eval (Point.environment point)) 0
      (coefficient.eval (Point.environment point)) := by
  dsimp only [Field.formAt, conformal]
  rewrite [RationalFunction.eval_constant]
  rfl

/-- The actual first partial of the original conformal field is its scalar partial on both axes. -/
theorem derivative (direction : Fin 2) : (conformal coefficient).derivative point direction =
    let value := (coefficient.derivative direction).eval (Point.environment point)
    ⟨value, 0, 0, value⟩ := by
  dsimp only [Field.derivative, Field.differentiate, Field.coefficientMatrix, conformal]
  rewrite [RationalFunction.derivative_eval_constant]
  rfl

/-- The actual second partial retains the same ordered original scalar partial on both axes. -/
theorem secondDerivative (outer inner : Fin 2) :
    (conformal coefficient).secondDerivative point outer inner =
      let value := ((coefficient.derivative inner).derivative outer).eval (Point.environment point)
      ⟨value, 0, 0, value⟩ := by
  dsimp only [Field.secondDerivative, Field.differentiate, Field.coefficientMatrix, conformal]
  rewrite [RationalFunction.derivative_eval_second_constant]
  rfl

/-- The original coefficient domain and positivity admit the conformal metric at that same point. -/
theorem admitted (defined : coefficient.Defined (Point.environment point))
    (positive : 0 < coefficient.eval (Point.environment point)) : (conformal coefficient).Admitted point := by
  constructor
  · exact ⟨defined, RationalFunction.defined_constant _ _, defined⟩
  · rewrite [formAt]
    constructor
    · exact positive
    · change 0 < coefficient.eval (Point.environment point) * coefficient.eval (Point.environment point) - 0 * 0
      have same : coefficient.eval (Point.environment point) * coefficient.eval (Point.environment point) - 0 * 0 =
          coefficient.eval (Point.environment point) * coefficient.eval (Point.environment point) := by ring1
      rewrite [same]
      exact Fraction.Order.Arithmetic.mul_pos_direct positive positive

/-- Admission proves positivity of the same original supplied scalar coefficient. -/
theorem coefficient_positive (admitted : (conformal coefficient).Admitted point) :
    0 < coefficient.eval (Point.environment point) := admitted.2.1

/-- The original conformal inverse has its same scalar reciprocal on both diagonal entries. -/
theorem inverse (admitted : (conformal coefficient).Admitted point) :
    ((conformal coefficient).formAt point).inverse =
      let reciprocal := (coefficient.eval (Point.environment point))⁻¹
      ⟨reciprocal, 0, 0, reciprocal⟩ := by
  have nonzero := (coefficient_positive coefficient point admitted).ne'
  have cancel := Fraction.Field.mul_inv_cancel _ nonzero
  have scalar : coefficient.eval (Point.environment point) /
      (coefficient.eval (Point.environment point) * coefficient.eval (Point.environment point)) =
        (coefficient.eval (Point.environment point))⁻¹ := by
    rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
    calc
      _ = (coefficient.eval (Point.environment point) * (coefficient.eval (Point.environment point))⁻¹) *
          (coefficient.eval (Point.environment point))⁻¹ := by ring1
      _ = _ := by rewrite [cancel]; ring1
  rewrite [formAt]
  apply Matrix.ext <;> dsimp only [Gram.inverse, Gram.ofCoefficients, Gram.ofMatrix, Matrix.determinant]
  · have same : coefficient.eval (Point.environment point) * coefficient.eval (Point.environment point) - 0 * 0 =
        coefficient.eval (Point.environment point) * coefficient.eval (Point.environment point) := by ring1
    rewrite [same]
    exact scalar
  · rewrite [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · rewrite [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · have same : coefficient.eval (Point.environment point) * coefficient.eval (Point.environment point) - 0 * 0 =
        coefficient.eval (Point.environment point) * coefficient.eval (Point.environment point) := by ring1
    rewrite [same]
    exact scalar

end Conformal

/-- Multiply the same original constant Gram coefficients by one supplied rational scalar field.

The original Gram form remains a constructor argument. Its cross coefficient
is retained, and every metric expression uses the same scalar owner; no
orthonormal coordinates or square-root representation is chosen.
-/
@[expose] def conformalGram (form : Gram Rational) (coefficient : RationalFunction 2) : Field :=
  ⟨RationalFunction.mul coefficient (RationalFunction.constant form.matrix.a),
    RationalFunction.mul coefficient (RationalFunction.constant form.matrix.b),
    RationalFunction.mul coefficient (RationalFunction.constant form.matrix.d)⟩

namespace ConformalGram

variable (form : Gram Rational) (coefficient : RationalFunction 2) (point : Point Rational)

/-- The actual scalar-Gram field reads its same original constant coefficients at the supplied point. -/
theorem formAt : (conformalGram form coefficient).formAt point =
    Gram.ofCoefficients (coefficient.eval (Point.environment point) * form.matrix.a)
      (coefficient.eval (Point.environment point) * form.matrix.b)
      (coefficient.eval (Point.environment point) * form.matrix.d) := by
  dsimp only [Field.formAt, conformalGram]
  rewrite [RationalFunction.eval_mul, RationalFunction.eval_mul, RationalFunction.eval_mul,
    RationalFunction.eval_constant, RationalFunction.eval_constant, RationalFunction.eval_constant]
  rfl

/-- The same scalar-Gram field has the original scalar's denominator domain. -/
theorem defined (original : coefficient.Defined (Point.environment point)) :
    (conformalGram form coefficient).Defined point :=
  ⟨RationalFunction.defined_mul _ _ _ original (RationalFunction.defined_constant _ _),
    RationalFunction.defined_mul _ _ _ original (RationalFunction.defined_constant _ _),
    RationalFunction.defined_mul _ _ _ original (RationalFunction.defined_constant _ _)⟩

/-- The actual first metric partial is its supplied scalar partial times the same original Gram matrix. -/
theorem derivative (original : coefficient.Defined (Point.environment point)) (direction : Fin 2) :
    (conformalGram form coefficient).derivative point direction =
      Matrix.scalarScale ((coefficient.derivative direction).eval (Point.environment point)) form.matrix := by
  apply Matrix.ext
  all_goals
    dsimp only [Field.derivative, Field.differentiate, Field.coefficientMatrix, conformalGram, Matrix.scalarScale]
    rewrite [RationalFunction.derivative_eval_mul _ _ _ _ original (RationalFunction.defined_constant _ _),
      RationalFunction.derivative_eval_constant, RationalFunction.eval_constant]
  · ring1
  · ring1
  · rewrite [form.symmetric]; ring1
  · ring1

/-- Ordered scalar partials determine the same original constant-Gram field's genuine second partials. -/
theorem secondDerivative (original : coefficient.Defined (Point.environment point)) (outer inner : Fin 2) :
    (conformalGram form coefficient).secondDerivative point outer inner =
      Matrix.scalarScale (((coefficient.derivative inner).derivative outer).eval (Point.environment point))
        form.matrix := by
  apply Matrix.ext
  all_goals
    dsimp only [Field.secondDerivative, Field.differentiate, Field.coefficientMatrix, conformalGram, Matrix.scalarScale]
    rewrite [RationalFunction.derivative_eval_second_mul _ _ _ _ _ original
      (RationalFunction.defined_constant _ _), RationalFunction.derivative_eval_constant,
      RationalFunction.derivative_eval_constant, RationalFunction.derivative_eval_second_constant,
      RationalFunction.eval_constant]
  · ring1
  · ring1
  · rewrite [form.symmetric]; ring1
  · ring1

/-- The actual metric determinant is the original Gram determinant times the square of the same scalar reading. -/
theorem determinant_formAt : ((conformalGram form coefficient).formAt point).determinant =
    coefficient.eval (Point.environment point) * coefficient.eval (Point.environment point) * form.determinant := by
  rewrite [formAt, Gram.determinant_coordinate, form.determinant_coordinate]
  dsimp only [Gram.ofCoefficients, Gram.ofMatrix]
  ring1

/-- A genuinely positive scalar and original positive Gram form admit their same actual scaled field. -/
theorem admitted (original : coefficient.Defined (Point.environment point))
    (positive : 0 < coefficient.eval (Point.environment point)) (gramPositive : form.Positive) :
    (conformalGram form coefficient).Admitted point := by
  refine ⟨defined form coefficient point original, ?_, ?_⟩
  · rewrite [formAt]
    exact Fraction.Order.Arithmetic.mul_pos_direct positive gramPositive.1
  · rewrite [determinant_formAt]
    exact Fraction.Order.Arithmetic.mul_pos_direct
      (Fraction.Order.Arithmetic.mul_pos_direct positive positive) gramPositive.2

end ConformalGram

end Purelib.Geometry.Plane.Metric.Field
