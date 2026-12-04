module

public import Purelib.Calculus.Linear.Euler
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Calculus.Linear.Euler.Reverse
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Matrix.Arithmetic
import Purelib.Tactic.Ring

/-! # Local error for two half-width Euler steps

Two half-width steps use the first coefficient and the midpoint
coefficient. The defect against the full-width step is exactly the reverse
step defect after negating the first matrix and the signed width.
-/

public section

namespace Purelib.Calculus.Linear.Euler

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin_congr sumFin_neg)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (zipWith)
open Purelib.Data.Vector.Basic (vector_ext zipWith_apply)
open Purelib.LinearAlgebra
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply matrix_ext)
open Purelib.LinearAlgebra.Matrix.Multiplication (matrixVector matrixVector_apply)

/-- Compare two half-width steps with the original full-width step.

Both half steps use their actual coefficients. The midpoint difference
is paid at order width squared in the matrix quadrance. The remaining
term is paid by composing the midpoint action with the first displacement.
-/
theorem doubleStep_defect_le {size : Nat} (first midpoint : Matrix Canonical size)
    (width firstCeiling midpointCeiling variation : Rational) (values : Vec Canonical size)
    (firstBound : Norm.matrix first ≤ firstCeiling)
    (midpointBound : Norm.matrix midpoint ≤ midpointCeiling)
    (variationBound : Norm.matrix (matrixOfFn (fun row column => midpoint row column - first row column)) ≤
      variation * width ^ 2) :
    Norm.vector (defect first (width + width) values (step midpoint width (step first width values))) ≤
      (2 * ((size : Rational) * variation + (size : Rational) ^ 2 * midpointCeiling * firstCeiling) *
        Norm.vector values) * width ^ 4 := by
  let opposite := Matrix.Arithmetic.neg first
  let next := step first width values
  have sameNorm : Norm.matrix opposite = Norm.matrix first := by
    unfold Norm.matrix Norm.vector
    exact sumFin_congr (fun row => sumFin_congr (fun column =>
      (congrArg Norm.Basic.normSq (Matrix.Arithmetic.neg_apply first row column)).trans
        (Norm.Basic.normSq_neg _)))
  have sameAction (row : Fin size) : matrixVector opposite values row = -matrixVector first values row := by
    rewrite [matrixVector_apply, matrixVector_apply first, ← sumFin_neg]
    apply sumFin_congr
    intro column
    rewrite [Matrix.Arithmetic.neg_apply]
    ring1
  have sameStep : step opposite (-width) values = next := by
    apply vector_ext
    intro row
    change step opposite (-width) values row = step first width values row
    rewrite [step_apply, step_apply, sameAction]
    apply Basic.ext
    · simp only [Basic.add_re, Basic.neg_re, Scale.scale_re]
      ring1
    · simp only [Basic.add_im, Basic.neg_im, Scale.scale_im]
      ring1
  have signedSum : Matrix.add opposite midpoint =
      matrixOfFn (fun row column => midpoint row column - first row column) := by
    apply matrix_ext
    intro row column
    rewrite [Matrix.add_apply, Matrix.Arithmetic.neg_apply, matrixOfFn_apply]
    ring1
  have sameDefect :
      defect midpoint (-width) (step opposite (-width) values) values =
        defect first (width + width) values (step midpoint width next) := by
    rewrite [sameStep]
    apply vector_ext
    intro row
    unfold defect
    rewrite [zipWith_apply, zipWith_apply, step_apply midpoint (-width), step_apply midpoint width,
      step_apply first (width + width)]
    rewrite [show next row = values row + Scale.scale width (matrixVector first values row)
      from step_apply first width values row]
    apply Basic.ext
    · simp only [Basic.add_re, Basic.sub_re, Scale.scale_re]
      ring1
    · simp only [Basic.add_im, Basic.sub_im, Scale.scale_im]
      ring1
  have variationAtSignedWidth : Norm.matrix (Matrix.add opposite midpoint) ≤ variation * (-width) ^ 2 := by
    rewrite [signedSum, show (-width) ^ 2 = width ^ 2 by ring1]
    exact variationBound
  have bound := reverseStep_defect_le opposite midpoint (-width) firstCeiling midpointCeiling variation values
    (sameNorm.trans_le firstBound) midpointBound variationAtSignedWidth
  rewrite [sameDefect, show (-width) ^ 4 = width ^ 4 by ring1] at bound
  exact bound

end Purelib.Calculus.Linear.Euler

end
