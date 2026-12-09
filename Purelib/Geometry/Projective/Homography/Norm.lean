module
import Purelib.Geometry.Projective.Chordal.Matrix
import Purelib.Geometry.Projective.Line.Matrix
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Algebra
import Purelib.Data.Rat.Fraction.Field
public import Purelib.Geometry.Projective.Homography.Basic
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Tactic.Ring

open Purelib.Data.Gaussian.Norm

open Purelib

open Purelib.Data.Rat

open Purelib.Geometry.Projective

open Purelib.LinearAlgebra.Coordinates2.Matrix

section
public section

/-!
# Finite rational geometry of CCL comparisons

Every radial or coordinate comparison made after a finite decoder homography
pulls back to a four-coefficient Hermitian form

`a * (x² + y²) + b * x + c * y + d`.

The coefficients and the evaluated point are constructive rationals.  These
identities are the algebraic input for the finite x--y curve classifier used
by the persistent next-bit controller.
-/

namespace Purelib.Geometry.Projective.Homography

/-- Exact squared-norm quotient for the affine decoder chart. -/
theorem normSq_homographic (matrix : GaussianMatrix)
  (value : Data.Gaussian.Basic.Canonical)
    (denominatorNonzero : Basic.denominator matrix value ≠ 0) :
    Basic.normSq (Basic.homographic matrix value) =
      Basic.normSq (Basic.numerator matrix value) *
        (Basic.normSq (Basic.denominator matrix value))⁻¹ := by
  rw [Basic.homographic, Basic.normSq_mul, Data.Gaussian.Field.inv_eq,
    Data.Gaussian.Field.normSq_inv _ denominatorNonzero]

/-- Clear the squared-norm denominator of a homography.

At a point with nonzero affine denominator, its squared norm times the squared norm of the homographic value equals the
numerator squared norm. -/
theorem normSq_mul_homographic
    (matrix : GaussianMatrix) (value : Data.Gaussian.Basic.Canonical)
    (denominatorNonzero : Basic.denominator matrix value ≠ 0) :
    Basic.normSq (Basic.denominator matrix value) *
        Basic.normSq (Basic.homographic matrix value) =
      Basic.normSq (Basic.numerator matrix value) := by
  rw [normSq_homographic matrix value denominatorNonzero]
  have normNonzero : Basic.normSq (Basic.denominator matrix value) ≠ 0 :=
    fun zero => denominatorNonzero (Basic.normSq_eq_zero.mp zero)
  let inverseNorm := (Basic.normSq (Basic.denominator matrix value))⁻¹
  have cancel :
      Basic.normSq (Basic.denominator matrix value) * inverseNorm = 1 :=
    Fraction.Field.mul_inv_cancel _ normNonzero
  change Basic.normSq (Basic.denominator matrix value) *
      (Basic.normSq (Basic.numerator matrix value) * inverseNorm) =
    Basic.normSq (Basic.numerator matrix value)
  calc
    Basic.normSq (Basic.denominator matrix value) *
        (Basic.normSq (Basic.numerator matrix value) * inverseNorm) =
        Basic.normSq (Basic.numerator matrix value) *
          (Basic.normSq (Basic.denominator matrix value) * inverseNorm) :=
      Fraction.BoundaryClearing.norm_clear_algebra _ _ _
    _ = Basic.normSq (Basic.numerator matrix value) := by
      rw [cancel]
      ring1

open Purelib.Data.Gaussian
open Purelib.Geometry.Projective.Line
open Purelib.Data.Rat.Fraction.Order

/-- The difference between two affine homographic readings factors through the same matrix determinant.

Only the two displayed denominators must be nonzero. A singular matrix also satisfies the identity. -/
theorem homographic_sub (matrix : GaussianMatrix) (x y : Data.Gaussian.Basic.Canonical)
    (hx : Basic.denominator matrix x ≠ 0) (hy : Basic.denominator matrix y ≠ 0) :
    Basic.homographic matrix x - Basic.homographic matrix y =
      Matrix2.determinant matrix * (x - y) / (Basic.denominator matrix x * Basic.denominator matrix y) := by
  change Basic.numerator matrix x / Basic.denominator matrix x -
    Basic.numerator matrix y / Basic.denominator matrix y = _
  rw [Data.Gaussian.Field.div_sub_div _ _ _ _ hx hy]
  apply congrArg (· / (Basic.denominator matrix x * Basic.denominator matrix y))
  have cross := Chordal.Matrix.Mat2.cross_act matrix (Proj.affine x) (Proj.affine y)
  unfold Line.Hermitian.Proj.cross Line.Matrix.act Proj.affine at cross
  simpa only [Basic.numerator, Basic.denominator, Data.Gaussian.Basic.mul_one] using cross

/-- Squared-distance sensitivity of an affine matrix on one uniform denominator floor. -/
@[expose] def affineSensitivity (matrix : GaussianMatrix) (floor : Fraction.Rational) : Fraction.Rational :=
  Norm.Basic.normSq (Matrix2.determinant matrix) / (floor * floor)

/-- Radius coefficient for a ball centered at one possible image of the source ball. -/
@[expose] def affineBallCoefficient (matrix : GaussianMatrix) (floor : Fraction.Rational) : Fraction.Rational :=
  4 * affineSensitivity matrix floor + 1

/-- Two finite denominator floors bound affine homographic displacement by the determinant quadrance.

The endpoints may have different floors, and the bound uses their product. -/
theorem normSq_homographic_sub_le (matrix : GaussianMatrix) (x y : Data.Gaussian.Basic.Canonical)
    {a b : Fraction.Rational} (ha : 0 < a) (hb : 0 < b)
    (hx : a ≤ Norm.Basic.normSq (Basic.denominator matrix x))
    (hy : b ≤ Norm.Basic.normSq (Basic.denominator matrix y)) :
    Norm.Basic.normSq (Basic.homographic matrix x - Basic.homographic matrix y) ≤
      (Norm.Basic.normSq (Matrix2.determinant matrix) / (a * b)) * Norm.Basic.normSq (x - y) := by
  have nx : Basic.denominator matrix x ≠ 0 := by
    intro zero
    rw [zero, Norm.Basic.normSq_zero] at hx
    exact ha.not_ge hx
  have ny : Basic.denominator matrix y ≠ 0 := by
    intro zero
    rw [zero, Norm.Basic.normSq_zero] at hy
    exact hb.not_ge hy
  rw [homographic_sub matrix x y nx ny, Data.Gaussian.Field.normSq_div _ _
    (Data.Gaussian.Field.mul_ne_zero_direct nx ny),
    Norm.Basic.normSq_mul, Norm.Basic.normSq_mul]
  let d := Norm.Basic.normSq (Matrix2.determinant matrix)
  let t := Norm.Basic.normSq (x - y)
  calc
    _ ≤ (d * t) / (a * b) :=
      Fraction.Order.Field.div_le_div_of_nonneg_left_direct
        (Arithmetic.mul_nonneg_direct (Norm.Basic.normSq_nonneg _) (Norm.Basic.normSq_nonneg _))
        (Arithmetic.mul_pos_direct ha hb) (Arithmetic.mul_le_mul_direct hx hy hb.le (Norm.Basic.normSq_nonneg _))
    _ = _ := by change (d * t) * (a * b)⁻¹ = (d * (a * b)⁻¹) * t; ring1
/-- Unit inversion scales squared displacement by the reciprocal product of the two endpoint quadrance floors. -/
theorem normSq_inv_sub_inv_le {x y : Data.Gaussian.Basic.Canonical} {a b : Fraction.Rational}
    (ha : 0 < a) (hb : 0 < b) (hx : a ≤ Norm.Basic.normSq x) (hy : b ≤ Norm.Basic.normSq y) :
    Norm.Basic.normSq (x⁻¹ - y⁻¹) ≤ Norm.Basic.normSq (x - y) * (a⁻¹ * b⁻¹) := by
  let matrix : GaussianMatrix := Line.Matrix.invert 1
  have den (z : Data.Gaussian.Basic.Canonical) : Basic.denominator matrix z = z := by
    change 1 * z + 0 = z
    rw [Data.Gaussian.Basic.one_mul, Data.Gaussian.Basic.add_zero]
  have image (z : Data.Gaussian.Basic.Canonical) : Basic.homographic matrix z = z⁻¹ := by
    rw [Basic.homographic, den]
    change (0 * z + 1) * z⁻¹ = z⁻¹
    rw [Data.Gaussian.Basic.zero_mul, Data.Gaussian.Basic.zero_add, Data.Gaussian.Basic.one_mul]
  have bound := normSq_homographic_sub_le matrix x y ha hb ((den x).symm ▸ hx) ((den y).symm ▸ hy)
  rw [image, image, show Norm.Basic.normSq (Matrix2.determinant matrix) = 1 by decide,
    Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul, Fraction.Field.inv_mul_direct,
    Fraction.Field.mul_comm (a⁻¹ * b⁻¹)] at bound
  exact bound

end Purelib.Geometry.Projective.Homography

end
