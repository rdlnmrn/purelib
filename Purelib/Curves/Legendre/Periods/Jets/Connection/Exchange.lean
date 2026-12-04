module

public import Purelib.Curves.Legendre.Periods.Jets.Connection.Variation
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-! # The actual Euler steps along two orders of an affine cell -/

public section

namespace Purelib.Curves.Legendre.Periods.Jets.Connection

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_add sumFin_congr sumFin_mul_left sumFin_sub)
open Purelib.Calculus.Linear
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Scale (scale)
open Purelib.LinearAlgebra
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply)
open Purelib.LinearAlgebra.Matrix.Multiplication (matrixVector matrixVector_apply)

local notation "advance[" point ", " direction ", " values "]" =>
  Euler.step (alongMatrix point direction) 1 values

/-- The original Euler step at unit time adds the actual directional matrix action. -/
private theorem advance_apply (parameter direction : Canonical) (values : Vec Canonical 2) (row : Fin 2) :
    advance[parameter, direction, values] row =
      values row + direction * matrixVector (matrix parameter) values row := by
  rw [Euler.step_apply, alongMatrix_vector]
  apply congrArg (fun value : Canonical => values row + value)
  apply Basic.ext
  · rewrite [Scale.scale_re]
    ring1
  · rewrite [Scale.scale_im]
    ring1

/-- Acting on an actual Euler step keeps the original input action and its actual first increment. -/
private theorem matrixVector_advance (coefficients : Matrix Canonical 2) (parameter direction : Canonical)
    (values : Vec Canonical 2) (row : Fin 2) :
    matrixVector coefficients advance[parameter, direction, values] row =
      matrixVector coefficients values row +
        direction * matrixVector coefficients (matrixVector (matrix parameter) values) row := by
  rw [matrixVector_apply coefficients advance[parameter, direction, values]]
  calc
    _ = sumFin (fun column => coefficients row column * values column +
        direction * (coefficients row column * matrixVector (matrix parameter) values column)) := by
      apply sumFin_congr
      intro column
      rw [advance_apply]
      ring1
    _ = _ := by
      rw [sumFin_add, sumFin_mul_left, matrixVector_apply coefficients values,
        matrixVector_apply coefficients (matrixVector (matrix parameter) values)]

/-- The difference matrix acts by the exact difference of the two original matrix actions. -/
private theorem matrixVector_difference (first last : Matrix Canonical 2) (values : Vec Canonical 2) (row : Fin 2) :
    matrixVector (matrixOfFn (fun r c => first r c - last r c)) values row =
      matrixVector first values row - matrixVector last values row := by
  rw [matrixVector_apply]
  calc
    _ = sumFin (fun column => first row column * values column - last row column * values column) := by
      apply sumFin_congr
      intro column
      rw [matrixOfFn_apply]
      ring1
    _ = _ := by rw [sumFin_sub, matrixVector_apply first values, matrixVector_apply last values]

/-- The mixed corner matrix acts by the exact direction-weighted difference of the original actions. -/
private theorem matrixVector_mixed (base firstCorner lastCorner : Matrix Canonical 2)
    (first last : Canonical) (values : Vec Canonical 2) (row : Fin 2) :
    matrixVector (matrixOfFn (fun r c =>
      last * (firstCorner r c - base r c) - first * (lastCorner r c - base r c))) values row =
      last * (matrixVector firstCorner values row - matrixVector base values row) -
        first * (matrixVector lastCorner values row - matrixVector base values row) := by
  rw [matrixVector_apply]
  calc
    _ = sumFin (fun column => last * (firstCorner row column * values column - base row column * values column) -
        first * (lastCorner row column * values column - base row column * values column)) := by
      apply sumFin_congr
      intro column
      rw [matrixOfFn_apply]
      ring1
    _ = _ := by
      rw [sumFin_sub, sumFin_mul_left, sumFin_mul_left, sumFin_sub, sumFin_sub,
        matrixVector_apply firstCorner values, matrixVector_apply lastCorner values,
        matrixVector_apply base values]

/-- The actual two Euler traversals differ by the mixed coefficient action and one corner difference action.

Both orders start from the same supplied vector. They sample their own
original intermediate corner after the original first directed step.
The mixed coefficient has no linear part in the two increments, while
the second action retains the difference of the two original corner
matrices. No independence of the actual Euler values is assumed.
-/
theorem euler_exchange_eq (parameter first last : Canonical) (values : Vec Canonical 2) (row : Fin 2) :
    advance[parameter + first, last, advance[parameter, first, values]] row -
        advance[parameter + last, first, advance[parameter, last, values]] row =
      matrixVector (matrixOfFn (fun r c =>
        last * (matrix (parameter + first) r c - matrix parameter r c) -
          first * (matrix (parameter + last) r c - matrix parameter r c))) values row +
      first * last * matrixVector (matrixOfFn (fun r c => matrix (parameter + first) r c -
        matrix (parameter + last) r c)) (matrixVector (matrix parameter) values) row := by
  rw [advance_apply (parameter + first), advance_apply (parameter + last),
    matrixVector_advance, matrixVector_advance, advance_apply parameter, advance_apply parameter,
    matrixVector_mixed, matrixVector_difference]
  ring1

end Purelib.Curves.Legendre.Periods.Jets.Connection

end
