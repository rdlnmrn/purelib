module

import Purelib.Geometry.Plane.Point.RationalMap.Curve.Composition

/-!
# Original composition coefficient tables

An ordinary client substitutes two nonconstant rational coordinates and reads
the literal quotient factors and their assembled derivatives.
-/

namespace TestPurelib.Geometry.RationalMapCompositionTables

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane.Point.RationalMap.Horizontal
open Purelib.Polynomial.Dense
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The original two-variable rational expression. -/
private def expression : RationalFunction 2 :=
  RationalFunction.div
    (RationalFunction.add (RationalFunction.coordinate 0) (RationalFunction.coordinate 1))
    (RationalFunction.add (RationalFunction.coordinate 0) (RationalFunction.constant 1))

/-- The original base coordinates each vary along the horizontal line. -/
private def coordinates (index : Fin 2) : RationalFunction 2 :=
  if index.val = 0 then
    RationalFunction.div (RationalFunction.coordinate 0) (RationalFunction.constant 2)
  else
    RationalFunction.div
      (RationalFunction.add (RationalFunction.coordinate 0) (RationalFunction.constant 1))
      (RationalFunction.constant 3)

/-- Cache each original base-coordinate numerator and denominator before substitution. -/
private def cache (index : Fin 2) : ExpressionTables 0 (coordinates index) :=
  ⟨⟨restricted 0 (coordinates index).numerator, rfl,
      Derivative.derivative (restricted 0 (coordinates index).numerator), rfl⟩,
    ⟨restricted 0 (coordinates index).denominator, rfl,
      Derivative.derivative (restricted 0 (coordinates index).denominator), rfl⟩⟩

/-- The literal composed tables use the same original expression and base caches. -/
private def result := ExpressionTables.compose expression coordinates cache

/-- The composed denominator uses both original substitution factors in order. -/
example : result.denominator.value =
    (ExpressionTables.terms coordinates cache expression.numerator.terms).denominator.value *
      (ExpressionTables.terms coordinates cache expression.denominator.terms).numerator.value := by
  rfl

/-- The resulting derivative is the genuine original composed numerator derivative. -/
example : result.numerator.derivative =
    Derivative.derivative (restricted 0 (expression.compose coordinates).numerator) :=
  result.numerator.derivative_eq

/-- Both base coordinates vary at the retained parameter. -/
example : (cache 0).numerator.derivative.eval (⟨1, 0⟩ : Canonical) = ⟨1, 0⟩ ∧
    (cache 1).numerator.derivative.eval (⟨1, 0⟩ : Canonical) = ⟨1, 0⟩ := by
  constructor <;> decide

/-- The retained coordinate denominators are the distinct literal factors two and three. -/
example : (cache 0).denominator.value.eval (⟨1, 0⟩ : Canonical) = ⟨2, 0⟩ ∧
    (cache 1).denominator.value.eval (⟨1, 0⟩ : Canonical) = ⟨3, 0⟩ := by
  constructor <;> decide

/-- The unreduced composed quotient has numerator fourteen and denominator eighteen at one. -/
example : result.numerator.value.eval (⟨1, 0⟩ : Canonical) = ⟨14, 0⟩ ∧
    result.denominator.value.eval (⟨1, 0⟩ : Canonical) = ⟨18, 0⟩ := by
  constructor <;> decide

/-- Its literal numerator and denominator derivatives read ten and six at one. -/
example : result.numerator.derivative.eval (⟨1, 0⟩ : Canonical) = ⟨10, 0⟩ ∧
    result.denominator.derivative.eval (⟨1, 0⟩ : Canonical) = ⟨6, 0⟩ := by
  constructor <;> decide

end TestPurelib.Geometry.RationalMapCompositionTables
