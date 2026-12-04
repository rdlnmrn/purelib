module

import Purelib.Geometry.Plane.Point.RationalMap.Curve.MatrixAction
import Purelib.Geometry.Plane.Metric.Connection.Transport.Step
import Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Coframe

/-!
# Original matrix-action coefficient tables

This ordinary client supplies operand caches before forming the original
matrix action and reads back the resulting derivative tables.
-/

namespace TestPurelib.Geometry.RationalMapMatrixActionTables

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.RationalMap
open Purelib.Geometry.Plane.Point.RationalMap.Horizontal
open Purelib.Geometry.Plane.Metric.Connection.Transport.Step
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The original first coordinate. -/
private def x : RationalFunction 2 := RationalFunction.coordinate 0

/-- A nonconstant rational expression with its literal unreduced addition. -/
private def xPlus (constant : Rational) : RationalFunction 2 :=
  RationalFunction.add x (RationalFunction.constant constant)

/-- The independently retained coordinate map. -/
private def coordinates : RationalMap := ⟨x, xPlus 1⟩

/-- A matrix with nonconstant entries and two different row structures. -/
private def matrix : Matrix (RationalFunction 2) :=
  ⟨xPlus 1, RationalFunction.constant 2, RationalFunction.constant 3, xPlus 2⟩

/-- Cache the actual restricted numerator and denominator derivatives of an input expression. -/
private def operand (expression : RationalFunction 2) : OriginalExpressionTables 0 expression :=
  ⟨⟨restricted 0 expression.numerator, rfl,
      Dense.Derivative.derivative (restricted 0 expression.numerator), rfl⟩,
    ⟨restricted 0 expression.denominator, rfl,
      Dense.Derivative.derivative (restricted 0 expression.denominator), rfl⟩⟩

/-- The same original action and horizontal restriction index the resulting cached differential. -/
private def horizontal := ofMap (matrixAction matrix coordinates) 0

/-- Form the action differential entirely from the supplied original input caches. -/
private def result := matrixActionDifferential matrix coordinates 0
  (operand matrix.a) (operand matrix.b) (operand matrix.c) (operand matrix.d)
  (operand coordinates.x) (operand coordinates.y) horizontal

/-- At parameter two the original first numerator has derivative seven. -/
example : result.firstNumerator.eval (⟨2, 0⟩ : Canonical) = ⟨7, 0⟩ := by decide

/-- At parameter two the original second numerator has derivative ten. -/
example : result.secondNumerator.eval (⟨2, 0⟩ : Canonical) = ⟨10, 0⟩ := by decide

/-- The first action retains both computed coordinate tables for another action. -/
private def rows := matrixActionTables matrix coordinates 0
  (operand matrix.a).tables (operand matrix.b).tables (operand matrix.c).tables (operand matrix.d).tables
  (operand coordinates.x).tables (operand coordinates.y).tables

/-- The same nonconstant matrix acts on the actual first action. -/
private def nestedRows := matrixActionTables matrix (matrixAction matrix coordinates) 0
  (operand matrix.a).tables (operand matrix.b).tables (operand matrix.c).tables (operand matrix.d).tables
  rows.1 rows.2

/-- The nested differential consumes those very output tables. -/
private def nestedResult := matrixActionDifferentialOfTables matrix (matrixAction matrix coordinates) 0
  nestedRows.1 nestedRows.2 (ofMap (matrixAction matrix (matrixAction matrix coordinates)) 0)

/-- The second action's first row uses the first action's actual numerator value. -/
example : nestedRows.1.numerator.value =
    (((operand matrix.a).tables.numerator.value * rows.1.numerator.value) *
        ((operand matrix.b).tables.denominator.value * rows.2.denominator.value)) +
      (((operand matrix.b).tables.numerator.value * rows.2.numerator.value) *
        ((operand matrix.a).tables.denominator.value * rows.1.denominator.value)) := (rfl)

/-- The second action's differential retains its computed first numerator derivative. -/
example : nestedResult.firstNumerator = nestedRows.1.numerator.derivative := (rfl)

/-- The first action's cached first numerator value at zero. -/
private theorem firstValue : rows.1.numerator.value.eval (⟨0, 0⟩ : Canonical) = ⟨2, 0⟩ := by decide

/-- The first action's cached second numerator value at zero. -/
private theorem secondValue : rows.2.numerator.value.eval (⟨0, 0⟩ : Canonical) = ⟨2, 0⟩ := by decide

/-- The first action's cached first denominator value at zero. -/
private theorem firstDenValue : rows.1.denominator.value.eval (⟨0, 0⟩ : Canonical) = ⟨1, 0⟩ := by decide

/-- The first action's cached second denominator value at zero. -/
private theorem secondDenValue : rows.2.denominator.value.eval (⟨0, 0⟩ : Canonical) = ⟨1, 0⟩ := by decide

/-- The first action's cached first numerator derivative at zero. -/
private theorem firstDerivative : rows.1.numerator.derivative.eval (⟨0, 0⟩ : Canonical) = ⟨3, 0⟩ := by decide

/-- The first action's cached second numerator derivative at zero. -/
private theorem secondDerivative : rows.2.numerator.derivative.eval (⟨0, 0⟩ : Canonical) = ⟨6, 0⟩ := by decide

/-- The first action's cached first denominator derivative at zero. -/
private theorem firstDenDerivative : rows.1.denominator.derivative.eval (⟨0, 0⟩ : Canonical) = ⟨0, 0⟩ := by decide

/-- The first action's cached second denominator derivative at zero. -/
private theorem secondDenDerivative : rows.2.denominator.derivative.eval (⟨0, 0⟩ : Canonical) = ⟨0, 0⟩ := by decide

/-- The a coefficient numerator value at zero. -/
private theorem aNum : (operand matrix.a).tables.numerator.value.eval (⟨0, 0⟩ : Canonical) = ⟨1, 0⟩ := by decide

/-- The a coefficient numerator derivative at zero. -/
private theorem aNumDerivative : (operand matrix.a).tables.numerator.derivative.eval (⟨0, 0⟩ : Canonical) = ⟨1, 0⟩ := by
  decide

/-- The a coefficient denominator value at zero. -/
private theorem aDen : (operand matrix.a).tables.denominator.value.eval (⟨0, 0⟩ : Canonical) = ⟨1, 0⟩ := by decide

/-- The a coefficient denominator derivative at zero. -/
private theorem aDenDerivative :
    (operand matrix.a).tables.denominator.derivative.eval (⟨0, 0⟩ : Canonical) = ⟨0, 0⟩ := by
  decide

/-- The b coefficient numerator value at zero. -/
private theorem bNum : (operand matrix.b).tables.numerator.value.eval (⟨0, 0⟩ : Canonical) = ⟨2, 0⟩ := by decide

/-- The b coefficient numerator derivative at zero. -/
private theorem bNumDerivative : (operand matrix.b).tables.numerator.derivative.eval (⟨0, 0⟩ : Canonical) = ⟨0, 0⟩ := by
  decide

/-- The b coefficient denominator value at zero. -/
private theorem bDen : (operand matrix.b).tables.denominator.value.eval (⟨0, 0⟩ : Canonical) = ⟨1, 0⟩ := by decide

/-- The b coefficient denominator derivative at zero. -/
private theorem bDenDerivative :
    (operand matrix.b).tables.denominator.derivative.eval (⟨0, 0⟩ : Canonical) = ⟨0, 0⟩ := by
  decide

/-- The c coefficient numerator value at zero. -/
private theorem cNum : (operand matrix.c).tables.numerator.value.eval (⟨0, 0⟩ : Canonical) = ⟨3, 0⟩ := by decide

/-- The c coefficient numerator derivative at zero. -/
private theorem cNumDerivative : (operand matrix.c).tables.numerator.derivative.eval (⟨0, 0⟩ : Canonical) = ⟨0, 0⟩ := by
  decide

/-- The c coefficient denominator value at zero. -/
private theorem cDen : (operand matrix.c).tables.denominator.value.eval (⟨0, 0⟩ : Canonical) = ⟨1, 0⟩ := by decide

/-- The c coefficient denominator derivative at zero. -/
private theorem cDenDerivative :
    (operand matrix.c).tables.denominator.derivative.eval (⟨0, 0⟩ : Canonical) = ⟨0, 0⟩ := by
  decide

/-- The d coefficient numerator value at zero. -/
private theorem dNum : (operand matrix.d).tables.numerator.value.eval (⟨0, 0⟩ : Canonical) = ⟨2, 0⟩ := by decide

/-- The d coefficient numerator derivative at zero. -/
private theorem dNumDerivative : (operand matrix.d).tables.numerator.derivative.eval (⟨0, 0⟩ : Canonical) = ⟨1, 0⟩ := by
  decide

/-- The d coefficient denominator value at zero. -/
private theorem dDen : (operand matrix.d).tables.denominator.value.eval (⟨0, 0⟩ : Canonical) = ⟨1, 0⟩ := by decide

/-- The d coefficient denominator derivative at zero. -/
private theorem dDenDerivative :
    (operand matrix.d).tables.denominator.derivative.eval (⟨0, 0⟩ : Canonical) = ⟨0, 0⟩ := by
  decide

/-- Both nonconstant actions contribute to the first nested value. -/
example : nestedRows.1.numerator.value.eval (⟨0, 0⟩ : Canonical) = ⟨6, 0⟩ := by
  change (ExpressionTables.row (operand matrix.a).tables (operand matrix.b).tables
    rows.1 rows.2).numerator.value.eval _ = _
  rw [ExpressionTables.row_numerator_value]
  simp only [DensePolynomial.eval_add, DensePolynomial.eval_mul]
  rw [firstValue, secondValue, firstDenValue, secondDenValue, aNum, bNum, aDen, bDen]
  decide

/-- The first nested derivative reads the product-rule computation. -/
example : nestedResult.firstNumerator.eval (⟨0, 0⟩ : Canonical) = ⟨17, 0⟩ := by
  change (ExpressionTables.row (operand matrix.a).tables (operand matrix.b).tables
    rows.1 rows.2).numerator.derivative.eval _ = _
  rw [ExpressionTables.row_numerator_derivative]
  simp only [DensePolynomial.eval_add, DensePolynomial.eval_mul]
  rw [firstValue, secondValue, firstDenValue, secondDenValue,
    firstDerivative, secondDerivative, firstDenDerivative, secondDenDerivative,
    aNum, bNum, aDen, bDen, aNumDerivative, bNumDerivative, aDenDerivative, bDenDerivative]
  decide

/-- The second nested derivative reads the other row's product-rule computation. -/
example : nestedResult.secondNumerator.eval (⟨0, 0⟩ : Canonical) = ⟨23, 0⟩ := by
  change (ExpressionTables.row (operand matrix.c).tables (operand matrix.d).tables
    rows.1 rows.2).numerator.derivative.eval _ = _
  rw [ExpressionTables.row_numerator_derivative]
  simp only [DensePolynomial.eval_add, DensePolynomial.eval_mul]
  rw [firstValue, secondValue, firstDenValue, secondDenValue,
    firstDerivative, secondDerivative, firstDenDerivative, secondDenDerivative,
    cNum, dNum, cDen, dDen, cNumDerivative, dNumDerivative, cDenDerivative, dDenDerivative]
  decide

/-- A varying metric whose first original coefficient is nonconstant. -/
private def metric : Purelib.Geometry.Plane.Metric.Field :=
  ⟨xPlus 1, RationalFunction.constant 0, RationalFunction.constant 1⟩

/-- The actual inverse coframe along the same retained coordinate map. -/
private def inverse := Coframe.inverseAlong metric (RationalFunction.constant 1) coordinates

/-- The horizontal restriction retains the actual inverse-coframe action. -/
private def inverseHorizontal := ofMap (matrixAction inverse coordinates) 0

/-- Apply the producer to the actual separately cached inverse entries and coordinates. -/
private def inverseResult := matrixActionDifferential inverse coordinates 0
  (operand inverse.a) (operand inverse.b) (operand inverse.c) (operand inverse.d)
  (operand coordinates.x) (operand coordinates.y) inverseHorizontal

/-- The actual inverse-coframe action's first numerator derivative reads one at the origin. -/
example : inverseResult.firstNumerator.eval (⟨0, 0⟩ : Canonical) = ⟨1, 0⟩ := by decide

/-- The literal inverse-coframe denominator retains both first-row factors. -/
example : inverseResult.firstDenominator.eval (⟨0, 0⟩ : Canonical) = ⟨2, 0⟩ := by decide

/-- The very same constructor accepts an inverse coframe along retained coordinates. -/
example (metric : Purelib.Geometry.Plane.Metric.Field) (density : RationalFunction 2)
    (base retained : RationalMap) (ordinate : Rational)
    (a : OriginalExpressionTables ordinate (Coframe.inverseAlong metric density base).a)
    (b : OriginalExpressionTables ordinate (Coframe.inverseAlong metric density base).b)
    (c : OriginalExpressionTables ordinate (Coframe.inverseAlong metric density base).c)
    (d : OriginalExpressionTables ordinate (Coframe.inverseAlong metric density base).d)
    (first : OriginalExpressionTables ordinate retained.x) (second : OriginalExpressionTables ordinate retained.y)
    (horizontal : Horizontal (matrixAction (Coframe.inverseAlong metric density base) retained) ordinate) :
    Differential horizontal :=
  matrixActionDifferential (Coframe.inverseAlong metric density base) retained ordinate
    a b c d first second horizontal

end TestPurelib.Geometry.RationalMapMatrixActionTables
