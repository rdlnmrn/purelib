module

public import Purelib.Geometry.Plane.Point.RationalMap.Curve.Differential
import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.Polynomial.Multivariate.Rational.Restriction
import Purelib.Polynomial.Ascending.Gaussian.RationalEmbedding.Derivative
import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.Tactic.Ring

/-!
# Horizontal matrix-action tables

Finite polynomial operations combine cached original operand tables, retaining
the unreduced numerator and denominator factors of each row of the action.
-/

public section

namespace Purelib.Geometry.Plane.Point.RationalMap.Horizontal

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- The original sparse polynomial restricted and converted to a Gaussian table. -/
@[expose] def restricted (ordinate : Rational) (polynomial : Sparse Rational 2) : DensePolynomial Canonical :=
  dense (Sparse.horizontal ordinate polynomial)

/-- The converted restriction reads the original sparse polynomial at the line point. -/
private theorem restricted_eval (polynomial : Sparse Rational 2) (ordinate time : Rational) :
    (restricted ordinate polynomial).eval ⟨time, 0⟩ =
      ⟨polynomial.eval (fun index => if index.val = 0 then time else ordinate), 0⟩ := by
  change (Ascending.Gaussian.Dense.Evaluation.toDense
    (Ascending.Gaussian.RationalEmbedding.Basic.ofRational (Sparse.horizontal ordinate polynomial))).eval _ = _
  rw [Ascending.Gaussian.RationalEmbedding.Evaluation.toDense_eval, Sparse.horizontal_eval]

/-- The converted derivative reads the original sparse partial at the line point. -/
private theorem restricted_derivative_eval (polynomial : Sparse Rational 2) (ordinate time : Rational) :
    (Derivative.derivative (restricted ordinate polynomial)).eval ⟨time, 0⟩ =
      ⟨(Sparse.derivative 0 polynomial).eval (fun index => if index.val = 0 then time else ordinate), 0⟩ := by
  change (Dense.Gaussian.GCD.derivative (Ascending.Gaussian.Dense.Evaluation.toDense
    (Ascending.Gaussian.RationalEmbedding.Basic.ofRational (Sparse.horizontal ordinate polynomial)))).eval _ = _
  rw [Ascending.Gaussian.RationalEmbedding.Derivative.toDense_derivative, Sparse.horizontal_derivative_eval]

set_option genInjectivity false in
/-- A restricted sparse polynomial together with its actual cached derivative.

The value table retains the same coefficients up to leading zero normalization;
the derivative is exactly the formal derivative of the original conversion.
-/
structure OperandTable (ordinate : Rational) (polynomial : Sparse Rational 2) where
  /-- A cached value table for the original restriction. -/
  value : DensePolynomial Canonical
  /-- The value represents precisely the original restricted polynomial. -/
  value_eq : value.normalize = (restricted ordinate polynomial).normalize
  /-- A cached derivative of that original restriction. -/
  derivative : DensePolynomial Canonical
  /-- The derivative is the exact original formal derivative table. -/
  derivative_eq : derivative = Derivative.derivative (restricted ordinate polynomial)

namespace OperandTable

variable {ordinate : Rational} {left right : Sparse Rational 2}

/-- Adopt supplied original value and derivative caches. -/
@[expose] def ofTables (polynomial : Sparse Rational 2) (ordinate : Rational)
    (value derivative : DensePolynomial Canonical)
    (value_eq : value.normalize = (restricted ordinate polynomial).normalize)
    (derivative_eq : derivative = Derivative.derivative (restricted ordinate polynomial)) :
    OperandTable ordinate polynomial := ⟨value, value_eq, derivative, derivative_eq⟩

/-- The cached value reads its original sparse polynomial. -/
private theorem value_eval (table : OperandTable ordinate left) (time : Rational) :
    table.value.eval ⟨time, 0⟩ =
      ⟨left.eval (fun index => if index.val = 0 then time else ordinate), 0⟩ := by
  have same := congrArg (fun p : DensePolynomial Canonical => p.eval ⟨time, 0⟩) table.value_eq
  rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, restricted_eval] at same
  exact same

/-- The cached derivative reads its original sparse partial. -/
private theorem derivative_eval (table : OperandTable ordinate left) (time : Rational) :
    table.derivative.eval ⟨time, 0⟩ =
      ⟨(Sparse.derivative 0 left).eval (fun index => if index.val = 0 then time else ordinate), 0⟩ := by
  rw [table.derivative_eq, restricted_derivative_eval]

/-- The sum of cached value tables represents the original sparse sum. -/
theorem add_value (a : OperandTable ordinate left) (b : OperandTable ordinate right) :
    (a.value + b.value).normalize = (restricted ordinate (Sparse.add left right)).normalize := by
  apply Gaussian.Extensionality.gaussian_normalized_eq_of_real_eval_eq
  · exact DensePolynomial.normalize_normalize _
  · exact DensePolynomial.normalize_normalize _
  · intro time
    rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, DensePolynomial.eval_add,
      a.value_eval, b.value_eval, restricted_eval, Sparse.eval_add]
    apply Gaussian.Basic.ext <;> simp only [Gaussian.Basic.add_re, Gaussian.Basic.add_im, -eq_self, -iff_self] <;> ring1

/-- The sum of cached derivatives is the actual restricted sum derivative. -/
theorem add_derivative (a : OperandTable ordinate left) (b : OperandTable ordinate right) :
    a.derivative + b.derivative = Derivative.derivative (restricted ordinate (Sparse.add left right)) := by
  apply Gaussian.Extensionality.gaussian_normalized_eq_of_real_eval_eq
  · exact DensePolynomial.normalize_add _ _
  · exact derivative_normalized _
  · intro time
    rw [DensePolynomial.eval_add, a.derivative_eval, b.derivative_eval,
      restricted_derivative_eval, Sparse.eval_partial_add]
    apply Gaussian.Basic.ext <;> simp only [Gaussian.Basic.add_re, Gaussian.Basic.add_im, -eq_self, -iff_self] <;> ring1

/-- Combine the same cached operands as their original sparse sum. -/
@[expose] def add (a : OperandTable ordinate left) (b : OperandTable ordinate right) :
    OperandTable ordinate (Sparse.add left right) :=
  ⟨a.value + b.value, add_value a b, a.derivative + b.derivative, add_derivative a b⟩

/-- The product of cached value tables represents the original sparse product. -/
theorem mul_value (a : OperandTable ordinate left) (b : OperandTable ordinate right) :
    (a.value * b.value).normalize = (restricted ordinate (Sparse.mul left right)).normalize := by
  apply Gaussian.Extensionality.gaussian_normalized_eq_of_real_eval_eq
  · exact DensePolynomial.normalize_normalize _
  · exact DensePolynomial.normalize_normalize _
  · intro time
    rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, DensePolynomial.eval_mul,
      a.value_eval, b.value_eval, restricted_eval, Sparse.eval_mul]
    apply Gaussian.Basic.ext <;> simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, -eq_self, -iff_self] <;> ring1

/-- The product rule gives the actual restricted product derivative. -/
theorem mul_derivative (a : OperandTable ordinate left) (b : OperandTable ordinate right) :
    a.derivative * b.value + a.value * b.derivative =
      Derivative.derivative (restricted ordinate (Sparse.mul left right)) := by
  apply Gaussian.Extensionality.gaussian_normalized_eq_of_real_eval_eq
  · exact DensePolynomial.normalize_add _ _
  · exact derivative_normalized _
  · intro time
    rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
      a.derivative_eval, b.value_eval, a.value_eval, b.derivative_eval,
      restricted_derivative_eval, Sparse.eval_partial_mul]
    apply Gaussian.Basic.ext <;> simp only [Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, -eq_self, -iff_self] <;> ring1

/-- Combine the same cached operands by the original sparse product and product rule. -/
@[expose] def mul (a : OperandTable ordinate left) (b : OperandTable ordinate right) :
    OperandTable ordinate (Sparse.mul left right) :=
  ⟨a.value * b.value, mul_value a b, a.derivative * b.value + a.value * b.derivative, mul_derivative a b⟩

end OperandTable

set_option genInjectivity false in
/-- The exact original restriction and its supplied formal derivative cache. -/
structure OriginalOperand (ordinate : Rational) (polynomial : Sparse Rational 2) where
  /-- The unmodified original converted restriction. -/
  value : DensePolynomial Canonical
  /-- The value is the exact original converted restriction. -/
  value_eq : value = restricted ordinate polynomial
  /-- The supplied formal derivative cache. -/
  derivative : DensePolynomial Canonical
  /-- The derivative is the exact derivative of the original restriction. -/
  derivative_eq : derivative = Derivative.derivative (restricted ordinate polynomial)

namespace OriginalOperand

/-- Adopt the original cached value and derivative without rebuilding either. -/
@[expose] def table {ordinate : Rational} {polynomial : Sparse Rational 2}
    (original : OriginalOperand ordinate polynomial) : OperandTable ordinate polynomial :=
  ⟨original.value, congrArg DensePolynomial.normalize original.value_eq,
    original.derivative, original.derivative_eq⟩

end OriginalOperand

set_option genInjectivity false in
/-- Both original coefficient caches of the same original rational expression. -/
structure OriginalExpressionTables (ordinate : Rational) (expression : RationalFunction 2) where
  /-- The same original numerator cache. -/
  numerator : OriginalOperand ordinate expression.numerator
  /-- The same original denominator cache. -/
  denominator : OriginalOperand ordinate expression.denominator

set_option genInjectivity false in
/-- Numerator and denominator caches of the same original rational expression. -/
structure ExpressionTables (ordinate : Rational) (expression : RationalFunction 2) where
  /-- The original numerator restriction and its derivative. -/
  numerator : OperandTable ordinate expression.numerator
  /-- The original denominator restriction and its derivative. -/
  denominator : OperandTable ordinate expression.denominator

/-- Adopt the retained horizontal coordinate tables and supplied differential as operands.

Both expression tables use the same four converted values and four derivative
fields. Their certificates identify those exact values with the original map
coordinate restrictions without constructing another differential.
-/
@[expose] def coordinateTables {base : RationalMap} {ordinate : Rational}
    (horizontal : Horizontal base ordinate) (differential : Differential horizontal) :
    ExpressionTables ordinate base.x × ExpressionTables ordinate base.y :=
  ⟨⟨⟨horizontal.firstNumerator,
      by rw [horizontal.firstNumerator_eq, horizontal.first_eq]; rfl,
      differential.firstNumerator,
      by rw [differential.firstNumerator_eq, horizontal.firstNumerator_eq, horizontal.first_eq]; rfl⟩,
    ⟨horizontal.firstDenominator,
      by rw [horizontal.firstDenominator_eq, horizontal.first_eq]; rfl,
      differential.firstDenominator,
      by rw [differential.firstDenominator_eq, horizontal.firstDenominator_eq, horizontal.first_eq]; rfl⟩⟩,
   ⟨⟨horizontal.secondNumerator,
      by rw [horizontal.secondNumerator_eq, horizontal.second_eq]; rfl,
      differential.secondNumerator,
      by rw [differential.secondNumerator_eq, horizontal.secondNumerator_eq, horizontal.second_eq]; rfl⟩,
    ⟨horizontal.secondDenominator,
      by rw [horizontal.secondDenominator_eq, horizontal.second_eq]; rfl,
      differential.secondDenominator,
      by rw [differential.secondDenominator_eq, horizontal.secondDenominator_eq, horizontal.second_eq]; rfl⟩⟩⟩

/-- The first coordinate numerator value is the supplied retained table. -/
theorem coordinateTables_firstNumerator_value {base : RationalMap} {ordinate : Rational}
    (horizontal : Horizontal base ordinate) (differential : Differential horizontal) :
    (coordinateTables horizontal differential).1.numerator.value = horizontal.firstNumerator := (rfl)

/-- The first coordinate numerator derivative is the supplied retained table. -/
theorem coordinateTables_firstNumerator_derivative {base : RationalMap} {ordinate : Rational}
    (horizontal : Horizontal base ordinate) (differential : Differential horizontal) :
    (coordinateTables horizontal differential).1.numerator.derivative = differential.firstNumerator := (rfl)

/-- The first coordinate numerator value is the original converted restriction. -/
theorem coordinateTables_firstNumerator_restriction {base : RationalMap} {ordinate : Rational}
    (horizontal : Horizontal base ordinate) (differential : Differential horizontal) :
    (coordinateTables horizontal differential).1.numerator.value =
      restricted ordinate base.x.numerator := by
  rw [coordinateTables_firstNumerator_value, horizontal.firstNumerator_eq, horizontal.first_eq]
  rfl

/-- The first coordinate denominator value is the supplied retained table. -/
theorem coordinateTables_firstDenominator_value {base : RationalMap} {ordinate : Rational}
    (horizontal : Horizontal base ordinate) (differential : Differential horizontal) :
    (coordinateTables horizontal differential).1.denominator.value = horizontal.firstDenominator := (rfl)

/-- The first coordinate denominator derivative is the supplied retained table. -/
theorem coordinateTables_firstDenominator_derivative {base : RationalMap} {ordinate : Rational}
    (horizontal : Horizontal base ordinate) (differential : Differential horizontal) :
    (coordinateTables horizontal differential).1.denominator.derivative = differential.firstDenominator := (rfl)

/-- The first coordinate denominator value is the original converted restriction. -/
theorem coordinateTables_firstDenominator_restriction {base : RationalMap} {ordinate : Rational}
    (horizontal : Horizontal base ordinate) (differential : Differential horizontal) :
    (coordinateTables horizontal differential).1.denominator.value =
      restricted ordinate base.x.denominator := by
  rw [coordinateTables_firstDenominator_value, horizontal.firstDenominator_eq, horizontal.first_eq]
  rfl

/-- The second coordinate numerator value is the supplied retained table. -/
theorem coordinateTables_secondNumerator_value {base : RationalMap} {ordinate : Rational}
    (horizontal : Horizontal base ordinate) (differential : Differential horizontal) :
    (coordinateTables horizontal differential).2.numerator.value = horizontal.secondNumerator := (rfl)

/-- The second coordinate numerator derivative is the supplied retained table. -/
theorem coordinateTables_secondNumerator_derivative {base : RationalMap} {ordinate : Rational}
    (horizontal : Horizontal base ordinate) (differential : Differential horizontal) :
    (coordinateTables horizontal differential).2.numerator.derivative = differential.secondNumerator := (rfl)

/-- The second coordinate numerator value is the original converted restriction. -/
theorem coordinateTables_secondNumerator_restriction {base : RationalMap} {ordinate : Rational}
    (horizontal : Horizontal base ordinate) (differential : Differential horizontal) :
    (coordinateTables horizontal differential).2.numerator.value =
      restricted ordinate base.y.numerator := by
  rw [coordinateTables_secondNumerator_value, horizontal.secondNumerator_eq, horizontal.second_eq]
  rfl

/-- The second coordinate denominator value is the supplied retained table. -/
theorem coordinateTables_secondDenominator_value {base : RationalMap} {ordinate : Rational}
    (horizontal : Horizontal base ordinate) (differential : Differential horizontal) :
    (coordinateTables horizontal differential).2.denominator.value = horizontal.secondDenominator := (rfl)

/-- The second coordinate denominator derivative is the supplied retained table. -/
theorem coordinateTables_secondDenominator_derivative {base : RationalMap} {ordinate : Rational}
    (horizontal : Horizontal base ordinate) (differential : Differential horizontal) :
    (coordinateTables horizontal differential).2.denominator.derivative = differential.secondDenominator := (rfl)

/-- The second coordinate denominator value is the original converted restriction. -/
theorem coordinateTables_secondDenominator_restriction {base : RationalMap} {ordinate : Rational}
    (horizontal : Horizontal base ordinate) (differential : Differential horizontal) :
    (coordinateTables horizontal differential).2.denominator.value =
      restricted ordinate base.y.denominator := by
  rw [coordinateTables_secondDenominator_value, horizontal.secondDenominator_eq, horizontal.second_eq]
  rfl

namespace ExpressionTables

variable {ordinate : Rational} {left right : RationalFunction 2}

/-- Multiply two original rational expressions using their cached factors. -/
@[expose] def mul (a : ExpressionTables ordinate left) (b : ExpressionTables ordinate right) :
    ExpressionTables ordinate (RationalFunction.mul left right) :=
  ⟨a.numerator.mul b.numerator, a.denominator.mul b.denominator⟩

/-- Add two original rational expressions using their unreduced cross products. -/
@[expose] def add (a : ExpressionTables ordinate left) (b : ExpressionTables ordinate right) :
    ExpressionTables ordinate (RationalFunction.add left right) :=
  ⟨(a.numerator.mul b.denominator).add (b.numerator.mul a.denominator),
    a.denominator.mul b.denominator⟩

/-- Form one literal matrix row from the supplied coefficient and coordinate caches. -/
@[expose] def row {a b x y : RationalFunction 2}
    (first : ExpressionTables ordinate a) (second : ExpressionTables ordinate b)
    (xTable : ExpressionTables ordinate x) (yTable : ExpressionTables ordinate y) :
    ExpressionTables ordinate (RationalFunction.add (RationalFunction.mul a x) (RationalFunction.mul b y)) :=
  (first.mul xTable).add (second.mul yTable)

/-- A row numerator uses the supplied numerator and denominator values in their literal order. -/
theorem row_numerator_value {a b x y : RationalFunction 2}
    (first : ExpressionTables ordinate a) (second : ExpressionTables ordinate b)
    (xTable : ExpressionTables ordinate x) (yTable : ExpressionTables ordinate y) :
    (row first second xTable yTable).numerator.value =
      (first.numerator.value * xTable.numerator.value) *
          (second.denominator.value * yTable.denominator.value) +
        (second.numerator.value * yTable.numerator.value) *
          (first.denominator.value * xTable.denominator.value) := (rfl)

/-- A row denominator retains both supplied product denominators. -/
theorem row_denominator_value {a b x y : RationalFunction 2}
    (first : ExpressionTables ordinate a) (second : ExpressionTables ordinate b)
    (xTable : ExpressionTables ordinate x) (yTable : ExpressionTables ordinate y) :
    (row first second xTable yTable).denominator.value =
      (first.denominator.value * xTable.denominator.value) *
        (second.denominator.value * yTable.denominator.value) := (rfl)

/-- A row numerator derivative is formed by product rules on the supplied caches. -/
theorem row_numerator_derivative {a b x y : RationalFunction 2}
    (first : ExpressionTables ordinate a) (second : ExpressionTables ordinate b)
    (xTable : ExpressionTables ordinate x) (yTable : ExpressionTables ordinate y) :
    (row first second xTable yTable).numerator.derivative =
      ((first.numerator.derivative * xTable.numerator.value +
          first.numerator.value * xTable.numerator.derivative) *
          (second.denominator.value * yTable.denominator.value) +
        (first.numerator.value * xTable.numerator.value) *
          (second.denominator.derivative * yTable.denominator.value +
            second.denominator.value * yTable.denominator.derivative)) +
      ((second.numerator.derivative * yTable.numerator.value +
          second.numerator.value * yTable.numerator.derivative) *
          (first.denominator.value * xTable.denominator.value) +
        (second.numerator.value * yTable.numerator.value) *
          (first.denominator.derivative * xTable.denominator.value +
            first.denominator.value * xTable.denominator.derivative)) := (rfl)

/-- A row denominator derivative uses the supplied denominator values and derivatives. -/
theorem row_denominator_derivative {a b x y : RationalFunction 2}
    (first : ExpressionTables ordinate a) (second : ExpressionTables ordinate b)
    (xTable : ExpressionTables ordinate x) (yTable : ExpressionTables ordinate y) :
    (row first second xTable yTable).denominator.derivative =
      (first.denominator.derivative * xTable.denominator.value +
          first.denominator.value * xTable.denominator.derivative) *
          (second.denominator.value * yTable.denominator.value) +
        (first.denominator.value * xTable.denominator.value) *
          (second.denominator.derivative * yTable.denominator.value +
            second.denominator.value * yTable.denominator.derivative) := (rfl)

end ExpressionTables

namespace OriginalExpressionTables

/-- Retain the original expression's exact caches as operands of the literal operations. -/
@[expose] def tables {ordinate : Rational} {expression : RationalFunction 2}
    (original : OriginalExpressionTables ordinate expression) : ExpressionTables ordinate expression :=
  ⟨original.numerator.table, original.denominator.table⟩

end OriginalExpressionTables

/-- Construct the two output caches from the supplied matrix and coordinate caches.

Each output retains its actual row expression as index and is available as an
input to another action. The rows use the original unreduced rational operations.
-/
@[expose] def matrixActionTables (matrix : Matrix (RationalFunction 2))
    (coordinates : RationalMap) (ordinate : Rational)
    (a : ExpressionTables ordinate matrix.a) (b : ExpressionTables ordinate matrix.b)
    (c : ExpressionTables ordinate matrix.c) (d : ExpressionTables ordinate matrix.d)
    (x : ExpressionTables ordinate coordinates.x) (y : ExpressionTables ordinate coordinates.y) :
    ExpressionTables ordinate (matrixAction matrix coordinates).x ×
      ExpressionTables ordinate (matrixAction matrix coordinates).y :=
  ⟨ExpressionTables.row a b x y, ExpressionTables.row c d x y⟩

/-- Adopt the same two output caches as the derivatives of the retained action.

The derivative fields are taken directly from the supplied row tables. Their
certificates connect those fields to the original horizontal restriction.
-/
@[expose] def matrixActionDifferentialOfTables (matrix : Matrix (RationalFunction 2))
    (coordinates : RationalMap) (ordinate : Rational)
    (first : ExpressionTables ordinate (matrixAction matrix coordinates).x)
    (second : ExpressionTables ordinate (matrixAction matrix coordinates).y)
    (horizontal : Horizontal (matrixAction matrix coordinates) ordinate) : Differential horizontal :=
  Differential.ofTables horizontal first.numerator.derivative first.denominator.derivative
    second.numerator.derivative second.denominator.derivative
    (by rw [first.numerator.derivative_eq, horizontal.firstNumerator_eq, horizontal.first_eq]; rfl)
    (by rw [first.denominator.derivative_eq, horizontal.firstDenominator_eq, horizontal.first_eq]; rfl)
    (by rw [second.numerator.derivative_eq, horizontal.secondNumerator_eq, horizontal.second_eq]; rfl)
    (by rw [second.denominator.derivative_eq, horizontal.secondDenominator_eq, horizontal.second_eq]; rfl)

/-- The differential retains the supplied first numerator derivative. -/
theorem matrixActionDifferentialOfTables_firstNumerator (matrix : Matrix (RationalFunction 2))
    (coordinates : RationalMap) (ordinate : Rational)
    (first : ExpressionTables ordinate (matrixAction matrix coordinates).x)
    (second : ExpressionTables ordinate (matrixAction matrix coordinates).y)
    (horizontal : Horizontal (matrixAction matrix coordinates) ordinate) :
    (matrixActionDifferentialOfTables matrix coordinates ordinate first second horizontal).firstNumerator =
      first.numerator.derivative := (rfl)

/-- The differential retains the supplied first denominator derivative. -/
theorem matrixActionDifferentialOfTables_firstDenominator (matrix : Matrix (RationalFunction 2))
    (coordinates : RationalMap) (ordinate : Rational)
    (first : ExpressionTables ordinate (matrixAction matrix coordinates).x)
    (second : ExpressionTables ordinate (matrixAction matrix coordinates).y)
    (horizontal : Horizontal (matrixAction matrix coordinates) ordinate) :
    (matrixActionDifferentialOfTables matrix coordinates ordinate first second horizontal).firstDenominator =
      first.denominator.derivative := (rfl)

/-- The differential retains the supplied second numerator derivative. -/
theorem matrixActionDifferentialOfTables_secondNumerator (matrix : Matrix (RationalFunction 2))
    (coordinates : RationalMap) (ordinate : Rational)
    (first : ExpressionTables ordinate (matrixAction matrix coordinates).x)
    (second : ExpressionTables ordinate (matrixAction matrix coordinates).y)
    (horizontal : Horizontal (matrixAction matrix coordinates) ordinate) :
    (matrixActionDifferentialOfTables matrix coordinates ordinate first second horizontal).secondNumerator =
      second.numerator.derivative := (rfl)

/-- The differential retains the supplied second denominator derivative. -/
theorem matrixActionDifferentialOfTables_secondDenominator (matrix : Matrix (RationalFunction 2))
    (coordinates : RationalMap) (ordinate : Rational)
    (first : ExpressionTables ordinate (matrixAction matrix coordinates).x)
    (second : ExpressionTables ordinate (matrixAction matrix coordinates).y)
    (horizontal : Horizontal (matrixAction matrix coordinates) ordinate) :
    (matrixActionDifferentialOfTables matrix coordinates ordinate first second horizontal).secondDenominator =
      second.denominator.derivative := (rfl)

/-- Adopt cached matrix coefficients and coordinate expressions to construct the actual action differential.

The same original matrix, coordinate map and ordinate index the inputs and
output. Every result table is formed by the original literal row operations;
no derivative of an assembled target table is computed by this constructor.
-/
@[expose] def matrixActionDifferential (matrix : Matrix (RationalFunction 2))
    (coordinates : RationalMap) (ordinate : Rational)
    (a : OriginalExpressionTables ordinate matrix.a) (b : OriginalExpressionTables ordinate matrix.b)
    (c : OriginalExpressionTables ordinate matrix.c) (d : OriginalExpressionTables ordinate matrix.d)
    (x : OriginalExpressionTables ordinate coordinates.x) (y : OriginalExpressionTables ordinate coordinates.y)
    (horizontal : Horizontal (matrixAction matrix coordinates) ordinate) : Differential horizontal :=
  let rows := matrixActionTables matrix coordinates ordinate a.tables b.tables c.tables d.tables x.tables y.tables
  matrixActionDifferentialOfTables matrix coordinates ordinate rows.1 rows.2 horizontal

end Purelib.Geometry.Plane.Point.RationalMap.Horizontal
