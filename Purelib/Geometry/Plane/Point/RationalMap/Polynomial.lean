module

public import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Plane.Point.Basic
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Multivariate.Rational.Partial

/-!
# Original unit-denominator map and derivative caches

A literal unit-denominator condition retains the same original rational map;
it does not replace its coefficient owner or normalize another expression.
The supplied original first/second banks then expose their exact original
polynomial numerators. Their genuine derivative and mixed-partial readbacks
preserve those same retained banks, including singular Jacobian points.
-/

public section

namespace Purelib.Geometry.Plane.Point.RationalMap

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- Both same original coordinate denominator tables are literally the unit polynomial. -/
@[expose] def UnitDenominators (map : RationalMap) : Prop :=
  map.x.denominator = Sparse.constant 1 ∧ map.y.denominator = Sparse.constant 1

namespace UnitDenominators

variable {map : RationalMap}

/-- Every same original bounded coordinate retains its actual literal unit denominator. -/
theorem coordinate_denominator (unit : UnitDenominators map) (component : Fin 2) :
    (Point.environment map component).denominator = Sparse.constant 1 := by
  have positions : ∀ component : Fin 2, component = 0 ∨ component = 1 := by decide
  rcases positions component with rfl | rfl
  · exact unit.1
  · exact unit.2

/-- The same original unit-denominator map has both actual coordinate domains on the whole original plane. -/
theorem defined (unit : UnitDenominators map) (point : Point Rational) : map.Defined point := by
  have first := RationalFunction.defined_ofPolynomial (Point.environment point) map.x.numerator
  have second := RationalFunction.defined_ofPolynomial (Point.environment point) map.y.numerator
  rewrite [RationalFunction.ofPolynomial_eq map.x unit.1] at first
  rewrite [RationalFunction.ofPolynomial_eq map.y unit.2] at second
  exact ⟨first, second⟩

/-- Every same retained first-partial expression has its actual literal unit denominator. -/
theorem first_denominator (unit : UnitDenominators map) (expressions : Expressions map)
    (direction component : Fin 2) :
    ((expressions.first.get direction).get component).denominator = Sparse.constant 1 := by
  rewrite [expressions.first_eq,
    ← RationalFunction.ofPolynomial_eq (Point.environment map component) (unit.coordinate_denominator component)]
  exact RationalFunction.derivative_denominator_ofPolynomial direction _

/-- Reading an original numerator coordinate reads the same actual original map image coordinate. -/
theorem coordinate_eval (unit : UnitDenominators map) (point : Point Rational) (component : Fin 2) :
    (Point.environment map component).numerator.eval (Point.environment point) =
      Point.environment (map.eval point) component := by
  have original := RationalFunction.eval_ofPolynomial (Point.environment point)
    (Point.environment map component).numerator
  rewrite [RationalFunction.ofPolynomial_eq _ (unit.coordinate_denominator component)] at original
  exact original.symm.trans (map.coordinate_eval point component).symm

/-- The original first-bank numerator reads that same actual quotient partial. -/
theorem first_eval (unit : UnitDenominators map) (expressions : Expressions map)
    (point : Point Rational) (direction component : Fin 2) :
    ((expressions.first.get direction).get component).numerator.eval (Point.environment point) =
      ((expressions.first.get direction).get component).eval (Point.environment point) := by
  have original := RationalFunction.eval_ofPolynomial (Point.environment point)
    ((expressions.first.get direction).get component).numerator
  rewrite [RationalFunction.ofPolynomial_eq _ (unit.first_denominator expressions direction component)] at original
  exact original.symm

/-- Genuine sparse differentiation of the original coordinate numerator reads its same retained first-bank numerator. -/
theorem coordinate_partial (unit : UnitDenominators map) (expressions : Expressions map)
    (point : Point Rational) (direction component : Fin 2) :
    (Sparse.derivative direction (Point.environment map component).numerator).eval (Point.environment point) =
      ((expressions.first.get direction).get component).numerator.eval (Point.environment point) := by
  have actual := RationalFunction.derivative_eval_ofPolynomial direction (Point.environment point)
    (Point.environment map component).numerator
  rewrite [RationalFunction.ofPolynomial_eq _ (unit.coordinate_denominator component)] at actual
  exact actual.symm.trans ((congrArg (RationalFunction.eval (Point.environment point))
    (expressions.first_eq direction component)).symm.trans (unit.first_eval expressions point direction component).symm)

/-- Genuine sparse differentiation of the original first-bank numerator reads the same retained ordered second bank. -/
theorem first_partial (unit : UnitDenominators map) (expressions : Expressions map)
    (point : Point Rational) (direction previous component : Fin 2) :
    (Sparse.derivative direction ((expressions.first.get previous).get component).numerator).eval
        (Point.environment point) =
      (((expressions.second.get direction).get previous).get component).eval (Point.environment point) := by
  have actual := RationalFunction.derivative_eval_ofPolynomial direction (Point.environment point)
    ((expressions.first.get previous).get component).numerator
  rewrite [RationalFunction.ofPolynomial_eq _ (unit.first_denominator expressions previous component)] at actual
  exact actual.symm.trans (congrArg (RationalFunction.eval (Point.environment point))
    (expressions.second_eq direction previous component)).symm

/-- The actual original first-bank numerator partials commute through their same retained second-bank certificates. -/
theorem mixed_partials (unit : UnitDenominators map) (expressions : Expressions map)
    (point : Point Rational) (component : Fin 2) :
    (Sparse.derivative 0 ((expressions.first.get 1).get component).numerator).eval (Point.environment point) =
      (Sparse.derivative 1 ((expressions.first.get 0).get component).numerator).eval (Point.environment point) :=
  (unit.first_partial expressions point 0 1 component).trans
    ((expressions.second_commute point 0 1 component).trans (unit.first_partial expressions point 1 0 component).symm)

end UnitDenominators

end Purelib.Geometry.Plane.Point.RationalMap
