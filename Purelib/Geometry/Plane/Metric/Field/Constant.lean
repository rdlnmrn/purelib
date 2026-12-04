module

public import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.LinearAlgebra.Coordinates2.Matrix

/-!
# Constant rational fields of original Gram forms

The original symmetric Gram matrix supplies the three constant rational
coefficient owners. Exact readback preserves that same form and its
certified determinant, while actual quotient partials give zero variation.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Field

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- Construct a rational coefficient field from the same original constant Gram matrix. -/
@[expose] def constant (form : Gram Rational) : Field :=
  ⟨RationalFunction.constant form.matrix.a, RationalFunction.constant form.matrix.b,
    RationalFunction.constant form.matrix.d⟩

/-- Every original constant coefficient denominator is nonzero at every original point. -/
theorem constant_defined (form : Gram Rational) (point : Point Rational) : (constant form).Defined point :=
  ⟨RationalFunction.defined_constant _ _, RationalFunction.defined_constant _ _,
    RationalFunction.defined_constant _ _⟩

/-- The actual constant field reads the same original form including its retained determinant cache. -/
theorem constant_formAt (form : Gram Rational) (point : Point Rational) :
    (constant form).formAt point = form := by
  apply Gram.eq_of_matrix_eq
  apply Matrix.ext
  · exact RationalFunction.eval_constant _ _
  · exact RationalFunction.eval_constant _ _
  · exact (RationalFunction.eval_constant _ _).trans form.symmetric.symm
  · exact RationalFunction.eval_constant _ _

/-- Positivity of the same original Gram form admits its constant field everywhere. -/
theorem constant_admitted (form : Gram Rational) (positive : form.Positive) (point : Point Rational) :
    (constant form).Admitted point := by
  constructor
  · exact constant_defined form point
  · rewrite [constant_formAt]
    exact positive

/-- The original constant rational coefficients have zero actual first quotient partials. -/
theorem constant_derivative (form : Gram Rational) (point : Point Rational) (direction : Fin 2) :
    (constant form).derivative point direction = ⟨0, 0, 0, 0⟩ := by
  apply Matrix.ext <;> exact RationalFunction.derivative_eval_constant _ _ _

/-- The same original constant coefficients have zero actual ordered second quotient partials. -/
theorem constant_secondDerivative (form : Gram Rational) (point : Point Rational) (outer inner : Fin 2) :
    (constant form).secondDerivative point outer inner = ⟨0, 0, 0, 0⟩ := by
  apply Matrix.ext <;> exact RationalFunction.derivative_eval_second_constant _ _ _ _

end Purelib.Geometry.Plane.Metric.Field
