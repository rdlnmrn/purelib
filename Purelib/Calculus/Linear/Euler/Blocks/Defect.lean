module

public import Purelib.Calculus.Linear.Euler
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Gaussian.Norm
import Purelib.LinearAlgebra.Matrix.Multiplication.Vector
import Purelib.Tactic.Ring

/-! # Local Euler comparison for any finite block of equal-width steps -/

public section

namespace Purelib.Calculus.Linear.Euler

open Purelib.Algebra.FiniteSum
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Scale (scale)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Vector (map zipWith)
open Purelib.Data.Vector.Basic (vectorOfFn map_apply vectorOfFn_apply zipWith_apply)
open Purelib.LinearAlgebra
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply)
open Purelib.LinearAlgebra.Matrix.Multiplication (matrixVector matrixVector_apply matrixVector_sub)

/-- The sum over the original step indices is bounded by the square of their count times their uniform charge. -/
private theorem vector_sum_bound {size count : Nat} (terms : Fin count → Vec Canonical size)
    (bound : Rational) (bounded : ∀ index, Norm.vector (terms index) ≤ bound) :
    Norm.vector (vectorOfFn (fun row => sumFin (fun index => terms index row))) ≤ (count : Rational) ^ 2 * bound := by
  have countNonnegative := Cast.Order.natCast_le_direct (m := 0) (n := count) (Nat.zero_le count)
  calc
    _ = sumFin (fun row => normSq (sumFin (fun index => terms index row))) := Norm.vector_ofFn _
    _ ≤ sumFin (fun row => (count : Rational) * sumFin (fun index => normSq (terms index row))) :=
      sumFin_le (fun row => Data.Gaussian.Norm.Sum.Indexed.normSq_sumFin_le_sum (fun index => terms index row))
    _ = (count : Rational) * sumFin (fun index => Norm.vector (terms index)) :=
      (sumFin_mul_left _ _).trans (congrArg (fun value : Rational => (count : Rational) * value)
        (sumFin_swap (fun row index => normSq (terms index row))))
    _ ≤ (count : Rational) * sumFin (fun _ : Fin count => bound) :=
      mul_le_mul_of_nonneg_left_direct (sumFin_le bounded) countNonnegative
    _ = _ := by rw [Fin.Rational.sum_constant]; ring1

/-- The Euler prefix displacement is the sum of its actual successive matrix actions. -/
private theorem trace_difference_sum {size : Nat} (coefficients : Nat → Matrix Canonical size)
    (width : Rational) (initial : Vec Canonical size) (count : Nat) (row : Fin size) :
    let values := trace coefficients (fun _ => width) initial
    values count row - initial row =
      sumFin (fun index : Fin count => scale width (matrixVector (coefficients index) (values index) row)) := by
  let values := trace coefficients (fun _ => width) initial
  have telescoped := (sumFin_successive_differences (fun index : Fin (count + 1) => values index row)).symm
  exact telescoped.trans (sumFin_congr (fun index => by
    change values (index.val + 1) row - values index row = _
    rw [show values (index.val + 1) = step (coefficients index) width (values index) from rfl, step_apply]
    ring1))

/-- A scaled constant vector action sums to the same action at the complete block width. -/
private theorem scale_constant_sum (count : Nat) (width : Rational) (value : Canonical) :
    sumFin (fun _ : Fin count => scale width value) = scale ((count : Rational) * width) value := by
  have zero : scale 0 value = 0 := by
    apply Basic.ext
    · change (0 : Rational) * value.re = 0
      ring1
    · change (0 : Rational) * value.im = 0
      ring1
  have addition (left right : Rational) : scale (left + right) value = scale left value + scale right value := by
    apply Basic.ext
    · simp only [Scale.scale_re, Basic.add_re]
      ring1
    · simp only [Scale.scale_im, Basic.add_im]
      ring1
  exact (map_sumFin (fun factor => scale factor value) zero addition
    (fun _ : Fin count => width)).symm.trans
      (congrArg (fun factor => scale factor value) (Fin.Rational.sum_constant count width))

/-- The original trace displacement is bounded by its attained width squared times the action charge. -/
private theorem trace_displacement_le {size : Nat} (coefficients : Nat → Matrix Canonical size)
    (width : Rational) (initial : Vec Canonical size) (count : Nat) (ceiling bound : Rational)
    (bounded : ∀ index, index < count → Norm.matrix (coefficients index) ≤ ceiling)
    (prefixBound : ∀ index, index ≤ count → Norm.vector (trace coefficients (fun _ => width) initial index) ≤ bound) :
    Norm.vector (zipWith (fun first last => first - last)
      (trace coefficients (fun _ => width) initial count) initial) ≤
      ((count : Rational) * width) ^ 2 * ((size : Rational) * ceiling * bound) := by
  let values := trace coefficients (fun _ => width) initial
  have dimensionNonnegative := Cast.Order.natCast_le_direct (m := 0) (n := size) (Nat.zero_le size)
  let terms := fun index : Fin count => map (scale width) (matrixVector (coefficients index) (values index))
  have termBound (index : Fin count) :
      Norm.vector (terms index) ≤ width ^ 2 * ((size : Rational) * ceiling * bound) := by
    have actionBound := (Norm.matrixVector_le (coefficients index) (values index)).trans
      (mul_le_mul_direct
        (mul_le_mul_of_nonneg_left_direct (bounded index index.isLt) dimensionNonnegative)
        (prefixBound index (Nat.le_of_lt index.isLt)) (Norm.vector_nonnegative _)
        (mul_nonneg_direct dimensionNonnegative ((Norm.matrix_nonnegative _).trans (bounded index index.isLt))))
    exact (Norm.vector_scale width _).trans_le
      (mul_le_mul_of_nonneg_left_direct actionBound (sq_nonneg_direct width))
  have displacement := Norm.vector_congr (zipWith (· - ·) (values count) initial)
    (vectorOfFn fun row => sumFin (fun index => terms index row)) (fun row => by
      rw [zipWith_apply, vectorOfFn_apply, trace_difference_sum]
      apply sumFin_congr
      intro index
      exact (map_apply _ _ row).symm)
  exact displacement.trans_le ((vector_sum_bound terms _ termBound).trans_eq (by ring1))

/-- A varying matrix action splits into coefficient variation at the original input and movement of the actual input. -/
private theorem action_difference_coordinate {size : Nat} (actual base : Matrix Canonical size)
    (current initial : Vec Canonical size) (row : Fin size) :
    matrixVector actual current row - matrixVector base initial row =
      matrixVector (matrixOfFn (fun row column => actual row column - base row column)) initial row +
        matrixVector actual (zipWith (fun first last => first - last) current initial) row := by
  have movement := (congrArg (fun vector : Vec Canonical size => vector row)
    (matrixVector_sub actual current initial)).trans (zipWith_apply _ _ _ row)
  have variation :
      matrixVector (matrixOfFn (fun row column => actual row column - base row column)) initial row =
        matrixVector actual initial row - matrixVector base initial row := by
    rw [matrixVector_apply]
    calc
      _ = sumFin (fun column => actual row column * initial column - base row column * initial column) :=
        sumFin_congr (fun column => by rw [matrixOfFn_apply]; ring1)
      _ = _ := (sumFin_sub _ _).trans (congrArg₂ (· - ·)
        (matrixVector_apply actual initial row).symm (matrixVector_apply base initial row).symm)
  rw [movement, variation]
  ring1

/-- The defect against one full step is fourth order in the width of the actual block.

All equal-width steps keep their own matrices and inputs. A uniform
coefficient bound, variation from the original coarse sample, and a bound
on the attained vector prefixes give a constant independent of the number
of fine steps. The empty block has zero width and zero defect.
-/
theorem blockStep_defect_le {size : Nat} (base : Matrix Canonical size)
    (coefficients : Nat → Matrix Canonical size) (initial : Vec Canonical size)
    (count : Nat) (width ceiling variation bound : Rational)
    (ceilingNonnegative : 0 ≤ ceiling)
    (bounded : ∀ index, index < count → Norm.matrix (coefficients index) ≤ ceiling)
    (varied : ∀ index, index < count →
      Norm.matrix (matrixOfFn (fun row column => coefficients index row column - base row column)) ≤
        variation * ((count : Rational) * width) ^ 2)
    (prefixBound : ∀ index, index ≤ count → Norm.vector (trace coefficients (fun _ => width) initial index) ≤ bound) :
    let totalWidth := (count : Rational) * width
    Norm.vector (defect base totalWidth initial (trace coefficients (fun _ => width) initial count)) ≤
      2 * ((size : Rational) * variation + ((size : Rational) * ceiling) ^ 2) * bound * totalWidth ^ 4 := by
  let totalWidth := (count : Rational) * width
  let values := trace coefficients (fun _ => width) initial
  let direction := fun index : Nat =>
    zipWith (fun first last => first - last) (matrixVector (coefficients index) (values index))
      (matrixVector base initial)
  let terms := fun index : Fin count => map (scale width) (direction index)
  have dimensionNonnegative := Cast.Order.natCast_le_direct (m := 0) (n := size) (Nat.zero_le size)
  have boundNonnegative := (Norm.vector_nonnegative initial).trans (prefixBound 0 (Nat.zero_le _))
  have moveBound (index : Fin count) :
      Norm.vector (zipWith (fun first last => first - last) (values index) initial) ≤
        totalWidth ^ 2 * ((size : Rational) * ceiling * bound) := by
    have partialBound := trace_displacement_le coefficients width initial index ceiling bound
      (fun tick before => bounded tick (Nat.lt_trans before index.isLt))
      (fun tick before => prefixBound tick (Nat.le_trans before (Nat.le_of_lt index.isLt)))
    have indexNonnegative := Cast.Order.natCast_le_direct (m := 0) (n := index.val) (Nat.zero_le index)
    have indexBound := Cast.Order.natCast_le_direct (Nat.le_of_lt index.isLt)
    have widthCharge := sq_nonneg_direct width
    have cart := mul_le_mul_of_nonneg_right_direct (pow_le_pow_direct indexNonnegative indexBound 2) widthCharge
    refine partialBound.trans (mul_le_mul_of_nonneg_right_direct ?_
      (mul_nonneg_direct (mul_nonneg_direct dimensionNonnegative ceilingNonnegative) boundNonnegative))
    exact (show ((index.val : Rational) * width) ^ 2 = (index.val : Rational) ^ 2 * width ^ 2 by ring1).trans_le
      (cart.trans_eq (by dsimp only [totalWidth]; ring1))
  have termBound (index : Fin count) :
      Norm.vector (terms index) ≤
        width ^ 2 * (2 * ((size : Rational) * variation + ((size : Rational) * ceiling) ^ 2) *
          bound * totalWidth ^ 2) := by
    let difference := matrixOfFn (fun row column => coefficients index.val row column - base row column)
    let movement := zipWith (fun first last => first - last) (values index) initial
    let changed := matrixVector difference initial
    let moved := matrixVector (coefficients index) movement
    have directionEq := Norm.vector_congr (direction index) (zipWith (· + ·) changed moved) (fun row =>
      (zipWith_apply _ _ _ row).trans ((action_difference_coordinate (coefficients index) base
        (values index) initial row).trans (zipWith_apply _ _ _ row).symm))
    have changeBound : Norm.vector changed ≤ (size : Rational) * (variation * totalWidth ^ 2) * bound :=
      (Norm.matrixVector_le difference initial).trans (mul_le_mul_direct
        (mul_le_mul_of_nonneg_left_direct (varied index index.isLt) dimensionNonnegative)
        (prefixBound 0 (Nat.zero_le _)) (Norm.vector_nonnegative _)
        (mul_nonneg_direct dimensionNonnegative ((Norm.matrix_nonnegative _).trans (varied index index.isLt))))
    have movedBound : Norm.vector moved ≤ (size : Rational) * ceiling *
        (totalWidth ^ 2 * ((size : Rational) * ceiling * bound)) :=
      (Norm.matrixVector_le (coefficients index) movement).trans (mul_le_mul_direct
        (mul_le_mul_of_nonneg_left_direct (bounded index index.isLt) dimensionNonnegative)
        (moveBound index) (Norm.vector_nonnegative _)
        (mul_nonneg_direct dimensionNonnegative ceilingNonnegative))
    have added := Norm.vector_add_le_parameter 1 (by decide +kernel) changed moved
    rw [show (1 : Rational) + 1 = 2 by decide +kernel, show (2 : Rational) / 1 = 2 by decide +kernel] at added
    have result := (Norm.vector_scale width (direction index)).trans_le
      (mul_le_mul_of_nonneg_left_direct (directionEq.trans_le (added.trans
        (add_le_add_direct (mul_le_mul_of_nonneg_left_direct changeBound (by decide +kernel))
          (mul_le_mul_of_nonneg_left_direct movedBound (by decide +kernel))))) (sq_nonneg_direct width))
    exact result.trans_eq (by ring1)
  have actual := Norm.vector_congr (defect base totalWidth initial (values count))
    (vectorOfFn (fun row => sumFin (fun index => terms index row))) (fun row => by
      unfold defect
      rw [zipWith_apply, step_apply, vectorOfFn_apply]
      calc
        _ = (values count row - initial row) - scale totalWidth (matrixVector base initial row) := by ring1
        _ = sumFin (fun index : Fin count => scale width (matrixVector (coefficients index) (values index) row)) -
            sumFin (fun _ : Fin count => scale width (matrixVector base initial row)) :=
          congrArg₂ (· - ·) (trace_difference_sum coefficients width initial count row)
            (scale_constant_sum count width _).symm
        _ = _ := (sumFin_sub _ _).symm.trans (sumFin_congr (fun index => by
          change _ = map (scale width) (direction index) row
          rw [map_apply]
          change _ = scale width (zipWith (· - ·) _ _ row)
          rw [zipWith_apply, Scale.scale_sub])))
  exact actual.trans_le ((vector_sum_bound terms _ termBound).trans_eq (by dsimp only [totalWidth]; ring1))

end Purelib.Calculus.Linear.Euler

end
