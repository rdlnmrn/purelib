module
import Purelib.LinearAlgebra.Matrix.Multiplication.Vector
import Purelib.LinearAlgebra.Matrix.Multiplication

public import Purelib.Calculus.Linear.Euler
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-! # Local error for reversal of a finite Euler step

The forward endpoint is the actual Euler step. A backward step uses its
own coefficient matrix at that endpoint. The sum of the signed forward
and backward matrices pays coefficient variation, and the backward
action on the original forward displacement pays the remaining error.
-/

public section

namespace Purelib.Calculus.Linear.Euler

open Purelib
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Scale (scale)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Vector (map zipWith)
open Purelib.Data.Vector.Basic (map_apply vector_ext zipWith_apply)
open Purelib.LinearAlgebra
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.Matrix.Multiplication (matrixVector matrixVector_add matrixVector_sub)

/-- Bound one actual backward Euler defect after the original forward step.

The signed matrix sum measures how much the forward and backward
coefficients fail to cancel. A squared-norm bound of order width squared
for that sum gives a defect of order width to the fourth power. The
remaining term is paid by the separate bounds for the two matrices.
-/
theorem reverseStep_defect_le {size : Nat} (forward backward : Matrix Canonical size)
    (width forwardCeiling backwardCeiling variation : Rational) (values : Vec Canonical size)
    (forwardBound : Norm.matrix forward ≤ forwardCeiling)
    (backwardBound : Norm.matrix backward ≤ backwardCeiling)
    (variationBound : Norm.matrix (Matrix.add forward backward) ≤ variation * width ^ 2) :
    Norm.vector (defect backward width (step forward width values) values) ≤
      (2 * ((size : Rational) * variation + (size : Rational) ^ 2 * backwardCeiling * forwardCeiling) *
        Norm.vector values) * width ^ 4 := by
  let next := step forward width values
  let forwardAction := matrixVector forward values
  let movement := zipWith (fun first last => first - last) next values
  let pairAction := matrixVector (Matrix.add forward backward) values
  let movementAction := matrixVector backward movement
  let total := zipWith (fun first last => first + last) pairAction movementAction
  have movement_eq : movement = map (scale width) forwardAction := by
    apply vector_ext
    intro row
    dsimp only [movement, next, forwardAction]
    rewrite [zipWith_apply, step_apply, map_apply]
    ring1
  have reverse_eq : defect backward width next values = map (scale (-width)) total := by
    apply vector_ext
    intro row
    have moved : movementAction row = matrixVector backward next row - matrixVector backward values row :=
      (congrArg (fun output : Vec Canonical size => output row) (matrixVector_sub backward next values)).trans
        (zipWith_apply _ _ _ row)
    unfold defect
    rewrite [zipWith_apply, step_apply backward, map_apply]
    dsimp only [total, pairAction]
    rewrite [zipWith_apply, matrixVector_add, moved]
    rewrite [show next row = values row + scale width (matrixVector forward values row) from step_apply _ _ _ _]
    apply Basic.ext
    · simp only [Basic.sub_re, Basic.add_re, Scale.scale_re]
      ring1
    · simp only [Basic.sub_im, Basic.add_im, Scale.scale_im]
      ring1
  have dimensionNonnegative : 0 ≤ (size : Rational) :=
    Data.Rat.Fraction.Cast.Order.natCast_le_direct (m := 0) (n := size) (Nat.zero_le size)
  have backwardNonnegative : 0 ≤ backwardCeiling := (Norm.matrix_nonnegative _).trans backwardBound
  have action_bound (matrix : Matrix Canonical size) (ceiling : Rational) (vector : Vec Canonical size)
      (bounded : Norm.matrix matrix ≤ ceiling) :
      Norm.vector (matrixVector matrix vector) ≤ (size : Rational) * ceiling * Norm.vector vector :=
    (Norm.matrixVector_le matrix vector).trans
      (mul_le_mul_of_nonneg_right_direct (mul_le_mul_of_nonneg_left_direct bounded dimensionNonnegative)
        (Norm.vector_nonnegative vector))
  have forwardActionBound : Norm.vector forwardAction ≤ (size : Rational) * forwardCeiling * Norm.vector values :=
    action_bound forward forwardCeiling values forwardBound
  have movementBound : Norm.vector movement ≤ width ^ 2 * ((size : Rational) * forwardCeiling * Norm.vector values) :=
    ((congrArg Norm.vector movement_eq).trans (Norm.vector_scale width forwardAction)).trans_le
      (mul_le_mul_of_nonneg_left_direct forwardActionBound (sq_nonneg_direct width))
  have pairActionBound : Norm.vector pairAction ≤ (size : Rational) * variation * Norm.vector values * width ^ 2 :=
    (action_bound (Matrix.add forward backward) (variation * width ^ 2) values variationBound).trans_eq (by ring1)
  have movementActionBound : Norm.vector movementAction ≤
      ((size : Rational) ^ 2 * backwardCeiling * forwardCeiling) * Norm.vector values * width ^ 2 :=
    (action_bound backward backwardCeiling movement backwardBound).trans
      ((mul_le_mul_of_nonneg_left_direct movementBound
        (mul_nonneg_direct dimensionNonnegative backwardNonnegative)).trans_eq (by ring1))
  have totalBound : Norm.vector total ≤ 2 * Norm.vector pairAction + 2 * Norm.vector movementAction := by
    have bound := Norm.vector_add_le_parameter 1 (by decide +kernel) pairAction movementAction
    rewrite [show (1 : Rational) + 1 = 2 by decide +kernel, show (2 : Rational) / 1 = 2 by decide +kernel] at bound
    exact bound
  calc
    _ = (-width) ^ 2 * Norm.vector total :=
      (congrArg Norm.vector reverse_eq).trans (Norm.vector_scale (-width) total)
    _ ≤ (-width) ^ 2 * (2 * Norm.vector pairAction + 2 * Norm.vector movementAction) :=
      mul_le_mul_of_nonneg_left_direct totalBound (sq_nonneg_direct _)
    _ ≤ (-width) ^ 2 *
        (2 * ((size : Rational) * variation * Norm.vector values * width ^ 2) +
          2 * (((size : Rational) ^ 2 * backwardCeiling * forwardCeiling) * Norm.vector values * width ^ 2)) :=
      mul_le_mul_of_nonneg_left_direct
        (add_le_add_direct (mul_le_mul_of_nonneg_left_direct pairActionBound (by decide +kernel))
          (mul_le_mul_of_nonneg_left_direct movementActionBound (by decide +kernel)))
        (sq_nonneg_direct _)
    _ = _ := by ring1

end Purelib.Calculus.Linear.Euler

end
