module

public import Purelib.LinearAlgebra.Coordinates2.Matrix
public import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Tactic.Ring
public import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Multivariate.Composition

/-!
# Original rational-function matrices and their exact scalar readings

Every entry retains its numerator and denominator owners. Matrix arithmetic
uses those original expression operations, and its pointwise reading laws
consume the actual nonzero denominator conditions of every retained entry.
-/

public section

namespace Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {arity : Nat}

/-- All four original expression denominators are nonzero at the retained coordinate environment. -/
@[expose] def Defined (matrix : Matrix (RationalFunction arity)) (environment : Fin arity → Rational) : Prop :=
  matrix.a.Defined environment ∧ matrix.b.Defined environment ∧ matrix.c.Defined environment ∧
    matrix.d.Defined environment

/-- Read the four original expression entries at the exact retained coordinate environment. -/
@[expose] def eval (environment : Fin arity → Rational) (matrix : Matrix (RationalFunction arity)) : Matrix Rational :=
  Matrix.map (RationalFunction.eval environment) matrix

/-- Transposing the same rational matrix preserves its original four denominator domains. -/
theorem defined_transpose (environment : Fin arity → Rational) (matrix : Matrix (RationalFunction arity))
    (defined : Defined matrix environment) : Defined matrix.transpose environment :=
  ⟨defined.1, defined.2.2.1, defined.2.1, defined.2.2.2⟩

/-- Reading the original transposed rational matrix transposes those same retained entry readings. -/
theorem eval_transpose (environment : Fin arity → Rational) (matrix : Matrix (RationalFunction arity)) :
    eval environment matrix.transpose = (eval environment matrix).transpose := rfl

/-- A retained matrix sum is defined on the two original matrix domains. -/
theorem defined_add (environment : Fin arity → Rational) (left right : Matrix (RationalFunction arity))
    (leftDefined : Defined left environment) (rightDefined : Defined right environment) :
    Defined (Matrix.add left right) environment :=
  ⟨RationalFunction.defined_add _ _ _ leftDefined.1 rightDefined.1,
    RationalFunction.defined_add _ _ _ leftDefined.2.1 rightDefined.2.1,
    RationalFunction.defined_add _ _ _ leftDefined.2.2.1 rightDefined.2.2.1,
    RationalFunction.defined_add _ _ _ leftDefined.2.2.2 rightDefined.2.2.2⟩

/-- A retained matrix difference is defined on the two original matrix domains. -/
theorem defined_sub (environment : Fin arity → Rational) (left right : Matrix (RationalFunction arity))
    (leftDefined : Defined left environment) (rightDefined : Defined right environment) :
    Defined (Matrix.sub left right) environment :=
  ⟨RationalFunction.defined_sub _ _ _ leftDefined.1 rightDefined.1,
    RationalFunction.defined_sub _ _ _ leftDefined.2.1 rightDefined.2.1,
    RationalFunction.defined_sub _ _ _ leftDefined.2.2.1 rightDefined.2.2.1,
    RationalFunction.defined_sub _ _ _ leftDefined.2.2.2 rightDefined.2.2.2⟩

/-- The actual rational dot product is defined on its four original scalar denominator domains. -/
private theorem defined_dot (environment : Fin arity → Rational) (a b c d : RationalFunction arity)
    (aDefined : a.Defined environment) (bDefined : b.Defined environment)
    (cDefined : c.Defined environment) (dDefined : d.Defined environment) :
    (RationalFunction.add (RationalFunction.mul a c) (RationalFunction.mul b d)).Defined environment :=
  RationalFunction.defined_add _ _ _
    (RationalFunction.defined_mul _ _ _ aDefined cDefined)
    (RationalFunction.defined_mul _ _ _ bDefined dDefined)

/-- A retained matrix product is defined on the two original matrix domains. -/
theorem defined_mul (environment : Fin arity → Rational) (left right : Matrix (RationalFunction arity))
    (leftDefined : Defined left environment) (rightDefined : Defined right environment) :
    Defined (Matrix.mul left right) environment :=
  ⟨defined_dot _ _ _ _ _ leftDefined.1 leftDefined.2.1 rightDefined.1 rightDefined.2.2.1,
    defined_dot _ _ _ _ _ leftDefined.1 leftDefined.2.1 rightDefined.2.1 rightDefined.2.2.2,
    defined_dot _ _ _ _ _ leftDefined.2.2.1 leftDefined.2.2.2 rightDefined.1 rightDefined.2.2.1,
    defined_dot _ _ _ _ _ leftDefined.2.2.1 leftDefined.2.2.2 rightDefined.2.1 rightDefined.2.2.2⟩

/-- Reading a retained matrix sum adds the two actual original matrix readings. -/
theorem eval_add (environment : Fin arity → Rational) (left right : Matrix (RationalFunction arity))
    (leftDefined : Defined left environment) (rightDefined : Defined right environment) :
    eval environment (Matrix.add left right) = Matrix.add (eval environment left) (eval environment right) :=
  Matrix.ext (RationalFunction.eval_add _ _ _ leftDefined.1 rightDefined.1)
    (RationalFunction.eval_add _ _ _ leftDefined.2.1 rightDefined.2.1)
    (RationalFunction.eval_add _ _ _ leftDefined.2.2.1 rightDefined.2.2.1)
    (RationalFunction.eval_add _ _ _ leftDefined.2.2.2 rightDefined.2.2.2)

/-- Reading a retained matrix difference subtracts the two actual original matrix readings. -/
theorem eval_sub (environment : Fin arity → Rational) (left right : Matrix (RationalFunction arity))
    (leftDefined : Defined left environment) (rightDefined : Defined right environment) :
    eval environment (Matrix.sub left right) = Matrix.sub (eval environment left) (eval environment right) :=
  Matrix.ext (RationalFunction.eval_sub _ _ _ leftDefined.1 rightDefined.1)
    (RationalFunction.eval_sub _ _ _ leftDefined.2.1 rightDefined.2.1)
    (RationalFunction.eval_sub _ _ _ leftDefined.2.2.1 rightDefined.2.2.1)
    (RationalFunction.eval_sub _ _ _ leftDefined.2.2.2 rightDefined.2.2.2)

/-- The actual rational dot product reads the sum of its original scalar product readings. -/
private theorem eval_dot (environment : Fin arity → Rational) (a b c d : RationalFunction arity)
    (aDefined : a.Defined environment) (bDefined : b.Defined environment)
    (cDefined : c.Defined environment) (dDefined : d.Defined environment) :
    (RationalFunction.add (RationalFunction.mul a c) (RationalFunction.mul b d)).eval environment =
      a.eval environment * c.eval environment + b.eval environment * d.eval environment := by
  rewrite [RationalFunction.eval_add _ _ _
    (RationalFunction.defined_mul _ _ _ aDefined cDefined)
    (RationalFunction.defined_mul _ _ _ bDefined dDefined), RationalFunction.eval_mul, RationalFunction.eval_mul]
  rfl

/-- Reading the retained complete matrix product multiplies the two original matrix readings. -/
theorem eval_mul (environment : Fin arity → Rational) (left right : Matrix (RationalFunction arity))
    (leftDefined : Defined left environment) (rightDefined : Defined right environment) :
    eval environment (Matrix.mul left right) = Matrix.mul (eval environment left) (eval environment right) :=
  Matrix.ext (eval_dot _ _ _ _ _ leftDefined.1 leftDefined.2.1 rightDefined.1 rightDefined.2.2.1)
    (eval_dot _ _ _ _ _ leftDefined.1 leftDefined.2.1 rightDefined.2.1 rightDefined.2.2.2)
    (eval_dot _ _ _ _ _ leftDefined.2.2.1 leftDefined.2.2.2 rightDefined.1 rightDefined.2.2.1)
    (eval_dot _ _ _ _ _ leftDefined.2.2.1 leftDefined.2.2.2 rightDefined.2.1 rightDefined.2.2.2)

/-- The actual rational dot product partial is the scalar product variation of its original four entries. -/
private theorem derivative_dot (direction : Fin 2) (environment : Fin 2 → Rational)
    (a b c d : RationalFunction 2) (aDefined : a.Defined environment) (bDefined : b.Defined environment)
    (cDefined : c.Defined environment) (dDefined : d.Defined environment) :
    ((RationalFunction.add (RationalFunction.mul a c) (RationalFunction.mul b d)).derivative direction).eval
        environment =
      ((a.derivative direction).eval environment * c.eval environment +
        (b.derivative direction).eval environment * d.eval environment) +
      (a.eval environment * (c.derivative direction).eval environment +
        b.eval environment * (d.derivative direction).eval environment) := by
  rewrite [RationalFunction.derivative_eval_add _ _ _ _
    (RationalFunction.defined_mul _ _ _ aDefined cDefined)
    (RationalFunction.defined_mul _ _ _ bDefined dDefined),
    RationalFunction.derivative_eval_mul _ _ _ _ aDefined cDefined,
    RationalFunction.derivative_eval_mul _ _ _ _ bDefined dDefined]
  ring1

/-- The actual entrywise rational partial of the retained matrix product obeys the matrix product rule. -/
theorem derivative_eval_mul (direction : Fin 2) (environment : Fin 2 → Rational)
    (left right : Matrix (RationalFunction 2)) (leftDefined : Defined left environment)
    (rightDefined : Defined right environment) :
    eval environment (Matrix.map (RationalFunction.derivative direction) (Matrix.mul left right)) =
      Matrix.add
        (Matrix.mul (eval environment (Matrix.map (RationalFunction.derivative direction) left))
          (eval environment right))
        (Matrix.mul (eval environment left)
          (eval environment (Matrix.map (RationalFunction.derivative direction) right))) := by
  apply Matrix.ext
  · exact derivative_dot _ _ _ _ _ _ leftDefined.1 leftDefined.2.1 rightDefined.1 rightDefined.2.2.1
  · exact derivative_dot _ _ _ _ _ _ leftDefined.1 leftDefined.2.1 rightDefined.2.1 rightDefined.2.2.2
  · exact derivative_dot _ _ _ _ _ _ leftDefined.2.2.1 leftDefined.2.2.2 rightDefined.1 rightDefined.2.2.1
  · exact derivative_dot _ _ _ _ _ _ leftDefined.2.2.1 leftDefined.2.2.2 rightDefined.2.1 rightDefined.2.2.2

/-- The actual entrywise partial of the original transpose reads the transpose of the same original partial cache. -/
theorem derivative_eval_transpose (direction : Fin 2) (environment : Fin 2 → Rational)
    (matrix : Matrix (RationalFunction 2)) :
    eval environment (Matrix.map (RationalFunction.derivative direction) matrix.transpose) =
      (eval environment (Matrix.map (RationalFunction.derivative direction) matrix)).transpose := rfl

/-- The actual rational dot product second partial groups the four original ordered product variations. -/
private theorem derivative_second_dot (outer inner : Fin 2) (environment : Fin 2 → Rational)
    (a b c d : RationalFunction 2) (aDefined : a.Defined environment) (bDefined : b.Defined environment)
    (cDefined : c.Defined environment) (dDefined : d.Defined environment) :
    (((RationalFunction.add (RationalFunction.mul a c) (RationalFunction.mul b d)).derivative inner).derivative
        outer).eval environment =
      (((a.derivative inner).derivative outer).eval environment * c.eval environment +
        ((b.derivative inner).derivative outer).eval environment * d.eval environment) +
      ((a.derivative inner).eval environment * (c.derivative outer).eval environment +
        (b.derivative inner).eval environment * (d.derivative outer).eval environment) +
      (((a.derivative outer).eval environment * (c.derivative inner).eval environment +
          (b.derivative outer).eval environment * (d.derivative inner).eval environment) +
        (a.eval environment * ((c.derivative inner).derivative outer).eval environment +
          b.eval environment * ((d.derivative inner).derivative outer).eval environment)) := by
  rewrite [RationalFunction.derivative_eval_second_add _ _ _ _ _
    (RationalFunction.defined_mul _ _ _ aDefined cDefined)
    (RationalFunction.defined_mul _ _ _ bDefined dDefined),
    RationalFunction.derivative_eval_second_mul _ _ _ _ _ aDefined cDefined,
    RationalFunction.derivative_eval_second_mul _ _ _ _ _ bDefined dDefined]
  ring1

/-- The actual ordered second partial of a retained rational matrix product has four original matrix Leibniz terms.

Both original matrices and their same entry domains remain arguments.
Each genuine scalar second product law retains its ordered first and second
variations before the finite dot products are regrouped.
-/
theorem derivative_eval_second_mul (outer inner : Fin 2) (environment : Fin 2 → Rational)
    (left right : Matrix (RationalFunction 2)) (leftDefined : Defined left environment)
    (rightDefined : Defined right environment) :
    eval environment (Matrix.map (RationalFunction.derivative outer)
        (Matrix.map (RationalFunction.derivative inner) (Matrix.mul left right))) =
      Matrix.add
        (Matrix.add
          (Matrix.mul (eval environment (Matrix.map (RationalFunction.derivative outer)
            (Matrix.map (RationalFunction.derivative inner) left))) (eval environment right))
          (Matrix.mul (eval environment (Matrix.map (RationalFunction.derivative inner) left))
            (eval environment (Matrix.map (RationalFunction.derivative outer) right))))
        (Matrix.add
          (Matrix.mul (eval environment (Matrix.map (RationalFunction.derivative outer) left))
            (eval environment (Matrix.map (RationalFunction.derivative inner) right)))
          (Matrix.mul (eval environment left) (eval environment (Matrix.map (RationalFunction.derivative outer)
            (Matrix.map (RationalFunction.derivative inner) right))))) := by
  apply Matrix.ext
  · exact derivative_second_dot _ _ _ _ _ _ _ leftDefined.1 leftDefined.2.1 rightDefined.1 rightDefined.2.2.1
  · exact derivative_second_dot _ _ _ _ _ _ _ leftDefined.1 leftDefined.2.1 rightDefined.2.1 rightDefined.2.2.2
  · exact derivative_second_dot _ _ _ _ _ _ _ leftDefined.2.2.1 leftDefined.2.2.2 rightDefined.1 rightDefined.2.2.1
  · exact derivative_second_dot _ _ _ _ _ _ _ leftDefined.2.2.1 leftDefined.2.2.2 rightDefined.2.1 rightDefined.2.2.2

/-- The actual ordered second partial of the original transpose reads the same original second cache transposed. -/
theorem derivative_eval_second_transpose (outer inner : Fin 2) (environment : Fin 2 → Rational)
    (matrix : Matrix (RationalFunction 2)) :
    eval environment (Matrix.map (RationalFunction.derivative outer)
        (Matrix.map (RationalFunction.derivative inner) matrix.transpose)) =
      (eval environment (Matrix.map (RationalFunction.derivative outer)
        (Matrix.map (RationalFunction.derivative inner) matrix))).transpose := rfl

/-- Scaling a retained rational matrix preserves the original factor and entry denominator domains. -/
theorem defined_scalarScale (environment : Fin arity → Rational) (factor : RationalFunction arity)
    (matrix : Matrix (RationalFunction arity)) (factorDefined : factor.Defined environment)
    (matrixDefined : Defined matrix environment) : Defined (Matrix.scalarScale factor matrix) environment :=
  ⟨RationalFunction.defined_mul _ _ _ factorDefined matrixDefined.1,
    RationalFunction.defined_mul _ _ _ factorDefined matrixDefined.2.1,
    RationalFunction.defined_mul _ _ _ factorDefined matrixDefined.2.2.1,
    RationalFunction.defined_mul _ _ _ factorDefined matrixDefined.2.2.2⟩

/-- Reading the same scaled rational matrix scales the original entry readings by its actual retained factor. -/
theorem eval_scalarScale (environment : Fin arity → Rational) (factor : RationalFunction arity)
    (matrix : Matrix (RationalFunction arity)) :
    eval environment (Matrix.scalarScale factor matrix) = Matrix.scalarScale (factor.eval environment)
      (eval environment matrix) :=
  Matrix.ext (RationalFunction.eval_mul _ _ _) (RationalFunction.eval_mul _ _ _)
    (RationalFunction.eval_mul _ _ _) (RationalFunction.eval_mul _ _ _)

/-- The rational adjugate retains exactly the original four entry denominator conditions. -/
theorem defined_adjugate (environment : Fin arity → Rational) (matrix : Matrix (RationalFunction arity))
    (defined : Defined matrix environment) : Defined matrix.adjugate environment :=
  ⟨defined.2.2.2, RationalFunction.defined_neg _ _ defined.2.1,
    RationalFunction.defined_neg _ _ defined.2.2.1, defined.1⟩

/-- Reading the retained rational adjugate gives the adjugate of those same original scalar entry readings. -/
theorem eval_adjugate (environment : Fin arity → Rational) (matrix : Matrix (RationalFunction arity)) :
    eval environment matrix.adjugate = (eval environment matrix).adjugate :=
  Matrix.ext rfl (RationalFunction.eval_neg _ _) (RationalFunction.eval_neg _ _) rfl

/-- The original rational determinant expression is defined on the same four retained entry domains. -/
theorem defined_determinant (environment : Fin arity → Rational) (matrix : Matrix (RationalFunction arity))
    (defined : Defined matrix environment) : matrix.determinant.Defined environment :=
  RationalFunction.defined_sub _ _ _
    (RationalFunction.defined_mul _ _ _ defined.1 defined.2.2.2)
    (RationalFunction.defined_mul _ _ _ defined.2.1 defined.2.2.1)

/-- The rational determinant reads the determinant of the same original scalar matrix at its admitted entry domain. -/
theorem eval_determinant (environment : Fin arity → Rational) (matrix : Matrix (RationalFunction arity))
    (defined : Defined matrix environment) : matrix.determinant.eval environment =
      (eval environment matrix).determinant := by
  change (RationalFunction.sub (RationalFunction.mul matrix.a matrix.d)
    (RationalFunction.mul matrix.b matrix.c)).eval environment = _
  rewrite [RationalFunction.eval_sub _ _ _
    (RationalFunction.defined_mul _ _ _ defined.1 defined.2.2.2)
    (RationalFunction.defined_mul _ _ _ defined.2.1 defined.2.2.1),
    RationalFunction.eval_mul, RationalFunction.eval_mul]
  rfl

/-- The genuine partial of a scaled rational matrix has its original scalar and entry variations. -/
theorem derivative_eval_scalarScale (direction : Fin 2) (environment : Fin 2 → Rational)
    (factor : RationalFunction 2) (matrix : Matrix (RationalFunction 2))
    (factorDefined : factor.Defined environment) (matrixDefined : Defined matrix environment) :
    eval environment (Matrix.map (RationalFunction.derivative direction) (Matrix.scalarScale factor matrix)) =
      Matrix.add (Matrix.scalarScale ((factor.derivative direction).eval environment) (eval environment matrix))
        (Matrix.scalarScale (factor.eval environment)
          (eval environment (Matrix.map (RationalFunction.derivative direction) matrix))) :=
  Matrix.ext (RationalFunction.derivative_eval_mul _ _ _ _ factorDefined matrixDefined.1)
    (RationalFunction.derivative_eval_mul _ _ _ _ factorDefined matrixDefined.2.1)
    (RationalFunction.derivative_eval_mul _ _ _ _ factorDefined matrixDefined.2.2.1)
    (RationalFunction.derivative_eval_mul _ _ _ _ factorDefined matrixDefined.2.2.2)

/-- Differentiating the actual rational adjugate takes the adjugate of its original entry variation. -/
theorem derivative_eval_adjugate (direction : Fin 2) (environment : Fin 2 → Rational)
    (matrix : Matrix (RationalFunction 2)) :
    eval environment (Matrix.map (RationalFunction.derivative direction) matrix.adjugate) =
      (eval environment (Matrix.map (RationalFunction.derivative direction) matrix)).adjugate :=
  Matrix.ext rfl (RationalFunction.derivative_eval_neg _ _ _) (RationalFunction.derivative_eval_neg _ _ _) rfl

/-- The genuine original determinant partial is the signed variation of its four actual matrix entries. -/
theorem derivative_eval_determinant (direction : Fin 2) (environment : Fin 2 → Rational)
    (matrix : Matrix (RationalFunction 2)) (defined : Defined matrix environment) :
    (matrix.determinant.derivative direction).eval environment =
      let value := eval environment matrix
      let variation := eval environment (Matrix.map (RationalFunction.derivative direction) matrix)
      variation.a * value.d + value.a * variation.d - variation.b * value.c - value.b * variation.c := by
  change ((RationalFunction.sub (RationalFunction.mul matrix.a matrix.d)
    (RationalFunction.mul matrix.b matrix.c)).derivative direction).eval environment = _
  rewrite [RationalFunction.derivative_eval_sub _ _ _ _
    (RationalFunction.defined_mul _ _ _ defined.1 defined.2.2.2)
    (RationalFunction.defined_mul _ _ _ defined.2.1 defined.2.2.1),
    RationalFunction.derivative_eval_mul _ _ _ _ defined.1 defined.2.2.2,
    RationalFunction.derivative_eval_mul _ _ _ _ defined.2.1 defined.2.2.1]
  dsimp only [eval, Matrix.map]
  ring1

section SquareClearing

open Purelib.Data (Vector)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition (Source)
open Purelib.Polynomial.Multivariate (Sparse)

/-- Read one original rational-matrix row without constructing replacement coordinate expressions. -/
@[expose] def row (matrix : Matrix (RationalFunction arity)) (last : Bool) : Fin 2 → RationalFunction arity :=
  Fin.cases (if last then matrix.c else matrix.a) (fun _ => if last then matrix.d else matrix.b)

/-- Retained row clearings construct one common denominator and polynomial matrix with its positive square scaling.

Each original row Source supplies its cached denominator and two cleared
coordinates. Multiplying by the other row's denominator square gives one
common factor for all four entries. The same original matrix and both
row caches remain parents; this constructs no frame, chart, path or scan.
-/
def squareCoefficients (matrix : Matrix (RationalFunction arity))
    (first : Source (row matrix false)) (last : Source (row matrix true)) :
    Sparse Rational arity × Matrix (Sparse Rational arity) :=
  let firstCoordinates := first.squareCoordinates
  let lastCoordinates := last.squareCoordinates
  let firstSquare := Sparse.mul first.denominator first.denominator
  let lastSquare := Sparse.mul last.denominator last.denominator
  (Sparse.mul first.denominator last.denominator,
    ⟨Sparse.mul (firstCoordinates.get 0) lastSquare, Sparse.mul (firstCoordinates.get 1) lastSquare,
      Sparse.mul (lastCoordinates.get 0) firstSquare, Sparse.mul (lastCoordinates.get 1) firstSquare⟩)

/-- The public complete factory equation preserves both supplied original row sources and all computed coefficients. -/
theorem squareCoefficients_eq (matrix : Matrix (RationalFunction arity))
    (first : Source (row matrix false)) (last : Source (row matrix true)) :
    squareCoefficients matrix first last =
      let firstCoordinates := first.squareCoordinates
      let lastCoordinates := last.squareCoordinates
      let firstSquare := Sparse.mul first.denominator first.denominator
      let lastSquare := Sparse.mul last.denominator last.denominator
      (Sparse.mul first.denominator last.denominator,
        ⟨Sparse.mul (firstCoordinates.get 0) lastSquare, Sparse.mul (firstCoordinates.get 1) lastSquare,
          Sparse.mul (lastCoordinates.get 0) firstSquare, Sparse.mul (lastCoordinates.get 1) firstSquare⟩) := by
  rfl

/-- Both supplied row caches have their original domains on the same matrix's actual four-entry domain. -/
theorem rows_defined (matrix : Matrix (RationalFunction arity))
    (first : Source (row matrix false)) (last : Source (row matrix true))
    (environment : Fin arity → Rational) (defined : Defined matrix environment) :
    first.Defined environment ∧ last.Defined environment :=
  ⟨⟨defined.1, defined.2.1⟩, ⟨defined.2.2.1, defined.2.2.2⟩⟩

/-- The actual common polynomial denominator is nonzero on the retained original matrix domain. -/
theorem squareCoefficients_denominator_ne_zero (matrix : Matrix (RationalFunction arity))
    (first : Source (row matrix false)) (last : Source (row matrix true))
    (environment : Fin arity → Rational) (defined : Defined matrix environment) :
    (squareCoefficients matrix first last).1.eval environment ≠ 0 := by
  have actual := rows_defined matrix first last environment defined
  change (Sparse.mul first.denominator last.denominator).eval environment ≠ 0
  rewrite [Sparse.eval_mul]
  exact Fraction.Field.mul_ne_zero_direct ((first.defined_iff environment).mp actual.1)
    ((last.defined_iff environment).mp actual.2)

/-- The same polynomial matrix reads exactly the common denominator square times the original rational matrix.

All four coefficient identities use the two retained row square-clearing
laws. The original nonzero entry domains are preserved; no interpolation,
Jacobian, integrability or winding assertion follows merely from this
matrix value identity.
-/
theorem squareCoefficients_value (matrix : Matrix (RationalFunction arity))
    (first : Source (row matrix false)) (last : Source (row matrix true))
    (environment : Fin arity → Rational) (defined : Defined matrix environment) :
    Matrix.map (fun table => table.eval environment) (squareCoefficients matrix first last).2 =
      Matrix.scalarScale ((squareCoefficients matrix first last).1.eval environment ^ 2) (eval environment matrix) := by
  have actual := rows_defined matrix first last environment defined
  apply Matrix.ext
  · change (Sparse.mul (first.squareCoordinates.get 0) (Sparse.mul last.denominator last.denominator)).eval
        environment = (Sparse.mul first.denominator last.denominator).eval environment ^ 2 * matrix.a.eval environment
    rewrite [Sparse.eval_mul, first.squareCoordinates_zero environment actual.1, Sparse.eval_mul, Sparse.eval_mul]
    change (first.denominator.eval environment ^ 2 * matrix.a.eval environment) *
      (last.denominator.eval environment * last.denominator.eval environment) = _
    ring1
  · change (Sparse.mul (first.squareCoordinates.get 1) (Sparse.mul last.denominator last.denominator)).eval
        environment = (Sparse.mul first.denominator last.denominator).eval environment ^ 2 * matrix.b.eval environment
    rewrite [Sparse.eval_mul, first.squareCoordinates_one environment actual.1, Sparse.eval_mul, Sparse.eval_mul]
    change (first.denominator.eval environment ^ 2 * matrix.b.eval environment) *
      (last.denominator.eval environment * last.denominator.eval environment) = _
    ring1
  · change (Sparse.mul (last.squareCoordinates.get 0) (Sparse.mul first.denominator first.denominator)).eval
        environment = (Sparse.mul first.denominator last.denominator).eval environment ^ 2 * matrix.c.eval environment
    rewrite [Sparse.eval_mul, last.squareCoordinates_zero environment actual.2, Sparse.eval_mul, Sparse.eval_mul]
    change (last.denominator.eval environment ^ 2 * matrix.c.eval environment) *
      (first.denominator.eval environment * first.denominator.eval environment) = _
    ring1
  · change (Sparse.mul (last.squareCoordinates.get 1) (Sparse.mul first.denominator first.denominator)).eval
        environment = (Sparse.mul first.denominator last.denominator).eval environment ^ 2 * matrix.d.eval environment
    rewrite [Sparse.eval_mul, last.squareCoordinates_one environment actual.2, Sparse.eval_mul, Sparse.eval_mul]
    change (last.denominator.eval environment ^ 2 * matrix.d.eval environment) *
      (first.denominator.eval environment * first.denominator.eval environment) = _
    ring1

/-- Bounds on the two original row denominator squares multiply to a true floor for their same common denominator.

The supplied row caches are unchanged. Their original denominator product
and exact scalar square identity derive the claimed floor; nonvanishing
alone is not used as a numerical lower-bound certificate.
-/
theorem squareCoefficients_denominator_lower (matrix : Matrix (RationalFunction arity))
    (first : Source (row matrix false)) (last : Source (row matrix true))
    (environment : Fin arity → Rational) (firstFloor lastFloor : Rational)
    (firstNonnegative : 0 ≤ firstFloor) (lastNonnegative : 0 ≤ lastFloor)
    (firstLower : firstFloor ≤ first.denominator.eval environment ^ 2)
    (lastLower : lastFloor ≤ last.denominator.eval environment ^ 2) :
    firstFloor * lastFloor ≤ (squareCoefficients matrix first last).1.eval environment ^ 2 := by
  have paid := Arithmetic.mul_le_mul_direct firstLower lastLower lastNonnegative
    (firstNonnegative.trans firstLower)
  change firstFloor * lastFloor ≤ (Sparse.mul
    first.denominator last.denominator).eval environment ^ 2
  rewrite [Sparse.eval_mul]
  exact paid.trans_eq (by ring1)

/-- Actual original triangular diagonal floors retain their denominator-square payment after polynomial clearing.

The true source-matrix domain and its zero lower-left entry are preserved.
The same original row sources determine every cleared entry and its sign;
no interpolation image floor, path turn or winding value is assumed.
-/
theorem squareCoefficients_diagonal_lower (matrix : Matrix (RationalFunction arity))
    (first : Source (row matrix false)) (last : Source (row matrix true))
    (environment : Fin arity → Rational) (defined : Defined matrix environment)
    (denominatorFloor firstFloor lastFloor : Rational)
    (denominatorNonnegative : 0 ≤ denominatorFloor)
    (firstNonnegative : 0 ≤ firstFloor) (lastNonnegative : 0 ≤ lastFloor)
    (denominatorLower : denominatorFloor ≤ (squareCoefficients matrix first last).1.eval environment ^ 2)
    (firstLower : firstFloor ≤ matrix.a.eval environment) (lastLower : lastFloor ≤ matrix.d.eval environment)
    (triangular : matrix.c.eval environment = 0) :
    let actual := Matrix.map (fun table => table.eval environment) (squareCoefficients matrix first last).2
    denominatorFloor * firstFloor ≤ actual.a ∧ denominatorFloor * lastFloor ≤ actual.d ∧
      actual.c = 0 ∧ actual.b * actual.c ≤ 0 := by
  have original := squareCoefficients_value matrix first last environment defined
  have firstPaid := Arithmetic.mul_le_mul_direct denominatorLower firstLower firstNonnegative
    (denominatorNonnegative.trans denominatorLower)
  have lastPaid := Arithmetic.mul_le_mul_direct denominatorLower lastLower lastNonnegative
    (denominatorNonnegative.trans denominatorLower)
  refine ⟨firstPaid.trans_eq (congrArg Matrix.a original).symm,
    lastPaid.trans_eq (congrArg Matrix.d original).symm, ?_, ?_⟩
  · exact (congrArg Matrix.c original).trans
      ((congrArg (fun value : Rational =>
        (squareCoefficients matrix first last).1.eval environment ^ 2 * value) triangular).trans (mul_zero _))
  · rewrite [original]
    change _ * (_ * matrix.c.eval environment) ≤ 0
    rewrite [triangular, mul_zero, mul_zero]
    exact Basic.le_refl _

/-- A retained polynomial pullback reads the same original square-cleared rational matrix.

The supplied source keeps both original coordinate caches and its unit
denominator. Pointwise coordinate readbacks identify the actual image
environment without function extensionality. Both row sources, the common
clearing and the composed matrix remain supplied caches; no additional
clearing or interpolation is constructed.
-/
theorem squareCoefficients_compose_value (matrix : Matrix (RationalFunction 2))
    (first : Source (row matrix false)) (last : Source (row matrix true))
    (retained : Sparse Rational 2 × Matrix (Sparse Rational 2))
    (retainedOriginal : retained = squareCoefficients matrix first last)
    {coordinates : Fin 2 → RationalFunction arity} (source : Source coordinates)
    (composed : Matrix (Sparse Rational arity))
    (composedOriginal : composed = Matrix.map
      (fun table => table.compose (Vector.cons source.first (.cons source.second .nil)).get) retained.2)
    (environment : Fin arity → Rational) (image : Fin 2 → Rational)
    (unitDenominator : source.denominator.eval environment = 1)
    (imageOriginal : ∀ axis, (coordinates axis).eval environment = image axis)
    (defined : Defined matrix image) :
    0 < retained.1.eval image ^ 2 ∧
      Matrix.map (fun table => table.eval environment) composed =
        Matrix.scalarScale (retained.1.eval image ^ 2) (eval image matrix) := by
  have denominatorNonzero : source.denominator.eval environment ≠ 0 := by
    intro zero
    exact (by decide : (1 : Rational) ≠ 0) (unitDenominator.symm.trans zero)
  have sourceDefined := (source.defined_iff environment).mpr denominatorNonzero
  have reading (axis : Fin 2) :
      ((Vector.cons source.first (.cons source.second .nil)).get axis).eval environment = image axis := by
    refine Fin.cases ?_ (fun index => Fin.cases ?_ (fun empty => Fin.elim0 empty) index) axis
    · change source.first.eval environment = image 0
      have original := source.first_eval environment sourceDefined
      rewrite [unitDenominator] at original
      exact original.trans ((Fraction.Field.mul_one_direct _).trans (imageOriginal 0))
    · change source.second.eval environment = image 1
      have original := source.second_eval environment sourceDefined
      rewrite [unitDenominator] at original
      exact original.trans ((Fraction.Field.mul_one_direct _).trans (imageOriginal 1))
  have scalar (table : Sparse Rational 2) :
      (table.compose (Vector.cons source.first (.cons source.second .nil)).get).eval environment =
        table.eval image :=
    (Sparse.eval_compose table _ environment).trans (table.eval_congr _ _ reading)
  have composedReading : Matrix.map (fun table => table.eval environment) composed =
      Matrix.map (fun table => table.eval image) retained.2 := by
    rewrite [composedOriginal]
    apply Matrix.ext
    · exact scalar _
    · exact scalar _
    · exact scalar _
    · exact scalar _
  cases retainedOriginal
  exact ⟨Arithmetic.exact_rational_sq_pos
      (squareCoefficients_denominator_ne_zero matrix first last image defined),
    composedReading.trans (squareCoefficients_value matrix first last image defined)⟩

end SquareClearing

end Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions

public section

namespace Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The same retained rational matrix composition has its full coordinate first jet at the actual supplied image.

Every original coordinate and matrix-entry domain remains explicit. The
pointwise image readback transports all four scalar chain rules without
equating coordinate functions or constructing another expression bank.
Collapsed coordinates and zero signed coordinate speeds are allowed.
-/
theorem derivative_eval_compose (matrix : Matrix (RationalFunction 2))
    (coordinates : Fin 2 → RationalFunction 2) (environment image : Fin 2 → Rational)
    (coordinatesDefined : ∀ index, (coordinates index).Defined environment)
    (reading : ∀ index, (coordinates index).eval environment = image index)
    (matrixDefined : Defined matrix image) (direction : Fin 2) :
    eval environment (Matrix.map (RationalFunction.derivative direction)
      (Matrix.map (fun coefficient => coefficient.compose coordinates) matrix)) =
      Matrix.add
        (Matrix.scalarScale (((coordinates 0).derivative direction).eval environment)
          (eval image (Matrix.map (RationalFunction.derivative 0) matrix)))
        (Matrix.scalarScale (((coordinates 1).derivative direction).eval environment)
          (eval image (Matrix.map (RationalFunction.derivative 1) matrix))) := by
  have component (coefficient : RationalFunction 2) (defined : coefficient.Defined image) :
      ((coefficient.compose coordinates).derivative direction).eval environment =
        ((coordinates 0).derivative direction).eval environment * (coefficient.derivative 0).eval image +
          ((coordinates 1).derivative direction).eval environment * (coefficient.derivative 1).eval image := by
    have actual := RationalFunction.derivative_eval_compose coefficient coordinates environment coordinatesDefined
      (RationalFunction.defined_congr coefficient image _ (fun index => (reading index).symm) defined) direction
    rewrite [RationalFunction.eval_congr (coefficient.derivative 0) _ image reading,
      RationalFunction.eval_congr (coefficient.derivative 1) _ image reading] at actual
    exact actual.trans (by ring1)
  exact Matrix.ext (component matrix.a matrixDefined.1) (component matrix.b matrixDefined.2.1)
    (component matrix.c matrixDefined.2.2.1) (component matrix.d matrixDefined.2.2.2)

end Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions

public section

namespace Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- Actual finite coordinate domains transport all four original matrix-entry domains through composition.

The retained coordinate readings identify the original image environment.
No differential, invertibility, nonzero coordinate or matrix field record
is required; every original quotient and its denominator remain unchanged.
-/
theorem defined_compose {arity targetArity : Nat} (matrix : Matrix (RationalFunction arity))
    (coordinates : Fin arity → RationalFunction targetArity)
    (environment : Fin targetArity → Rational) (image : Fin arity → Rational)
    (coordinatesDefined : ∀ index, (coordinates index).Defined environment)
    (reading : ∀ index, (coordinates index).eval environment = image index)
    (matrixDefined : Defined matrix image) :
    Defined (Matrix.map (fun coefficient => coefficient.compose coordinates) matrix) environment := by
  have component (coefficient : RationalFunction arity) (defined : coefficient.Defined image) :
      (coefficient.compose coordinates).Defined environment :=
    RationalFunction.defined_compose coefficient coordinates environment coordinatesDefined
      (RationalFunction.defined_congr coefficient image _ (fun index => (reading index).symm) defined)
  exact ⟨component matrix.a matrixDefined.1, component matrix.b matrixDefined.2.1,
    component matrix.c matrixDefined.2.2.1, component matrix.d matrixDefined.2.2.2⟩

/-- The same composed matrix reads its four original entries at the actual retained image environment.

Each scalar composition consumes its genuine coordinate and outer-entry
domains. The pointwise reading retains zero and collapsed coordinates and
does not equate coordinate functions or construct another expression bank.
-/
theorem eval_compose {arity targetArity : Nat} (matrix : Matrix (RationalFunction arity))
    (coordinates : Fin arity → RationalFunction targetArity)
    (environment : Fin targetArity → Rational) (image : Fin arity → Rational)
    (coordinatesDefined : ∀ index, (coordinates index).Defined environment)
    (reading : ∀ index, (coordinates index).eval environment = image index)
    (matrixDefined : Defined matrix image) :
    eval environment (Matrix.map (fun coefficient => coefficient.compose coordinates) matrix) =
      eval image matrix := by
  have component (coefficient : RationalFunction arity) (defined : coefficient.Defined image) :
      (coefficient.compose coordinates).eval environment = coefficient.eval image :=
    (RationalFunction.eval_compose coefficient coordinates environment coordinatesDefined
      (RationalFunction.defined_congr coefficient image _ (fun index => (reading index).symm) defined)).trans
        (RationalFunction.eval_congr coefficient _ image reading)
  exact Matrix.ext (component matrix.a matrixDefined.1) (component matrix.b matrixDefined.2.1)
    (component matrix.c matrixDefined.2.2.1) (component matrix.d matrixDefined.2.2.2)

end Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions

end
