module

public import Purelib.LinearAlgebra.Coordinates2.Matrix
public import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

open Purelib.Data.Gaussian

/-!
# Rational planar matrices of Gaussian multiplication

Multiplication by one retained Gaussian scalar acts on its real and
imaginary coordinates through a two-by-two rational matrix. Its signed
determinant is the scalar's quadrance. The same factor scales oriented
parallelogram area and is positive for every nonzero scalar.
-/

public section

namespace Purelib.LinearAlgebra.Gaussian

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.LinearAlgebra

/-- The rational planar matrix acting on coordinates by the original Gaussian multiplication. -/
@[expose] def multiplicationMatrix (factor : Data.Gaussian.Basic.Canonical) : Coordinates2.Matrix Fraction.Rational :=
  ⟨factor.re, -factor.im, factor.im, factor.re⟩

/-- Applying the two retained matrix rows gives the original product's exact real and imaginary coordinates. -/
theorem multiplicationMatrix_apply (factor value : Data.Gaussian.Basic.Canonical) :
    (multiplicationMatrix factor).a * value.re + (multiplicationMatrix factor).b * value.im = (factor * value).re ∧
      (multiplicationMatrix factor).c * value.re + (multiplicationMatrix factor).d * value.im =
        (factor * value).im := by
  constructor
  · change factor.re * value.re + -factor.im * value.im = (factor * value).re
    rw [Data.Gaussian.Basic.mul_re]
    ring1
  · change factor.im * value.re + factor.re * value.im = (factor * value).im
    rw [Data.Gaussian.Basic.mul_im]
    ring1

/-- The retained multiplication matrix's signed determinant is exactly the original scalar's quadrance. -/
theorem multiplicationMatrix_determinant (factor : Data.Gaussian.Basic.Canonical) :
    Coordinates2.Matrix.determinant (multiplicationMatrix factor) = Norm.Basic.normSq factor := by
  unfold Coordinates2.Matrix.determinant multiplicationMatrix Norm.Basic.normSq
  ring1

/-- Every nonzero original Gaussian scalar gives a strictly positive planar multiplication determinant. -/
theorem multiplicationMatrix_determinant_positive (factor : Data.Gaussian.Basic.Canonical) (nonzero : factor ≠ 0) :
    0 < Coordinates2.Matrix.determinant (multiplicationMatrix factor) :=
  (multiplicationMatrix_determinant factor).symm ▸ Norm.Basic.normSq_pos nonzero

/-- Original Gaussian multiplication scales the signed area of two coordinate vectors by its exact quadrance.

The two input vectors and their order are retained. Their coordinate
determinant is the oriented parallelogram area, and the multiplier is
the signed determinant of that same scalar multiplication matrix.
-/
theorem orientedPairing_mul (factor first second : Data.Gaussian.Basic.Canonical) :
    (factor * first).re * (factor * second).im - (factor * second).re * (factor * first).im =
      Norm.Basic.normSq factor * (first.re * second.im - second.re * first.im) := by
  rw [Data.Gaussian.Basic.mul_re, Data.Gaussian.Basic.mul_im,
    Data.Gaussian.Basic.mul_re, Data.Gaussian.Basic.mul_im]
  unfold Norm.Basic.normSq
  ring1

/-- A nonzero original Gaussian multiplier preserves positive signed area of the two retained ordered directions. -/
theorem orientedPairing_mul_positive (factor first second : Data.Gaussian.Basic.Canonical) (nonzero : factor ≠ 0)
    (positive : 0 < first.re * second.im - second.re * first.im) :
    0 < (factor * first).re * (factor * second).im - (factor * second).re * (factor * first).im :=
  (orientedPairing_mul factor first second).symm ▸
    Fraction.Order.Arithmetic.mul_pos_direct (Norm.Basic.normSq_pos nonzero) positive

end Purelib.LinearAlgebra.Gaussian
