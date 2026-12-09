module
import Purelib.Geometry.Projective.Homography.Inverse
import Purelib.Algebra.Field.ExplicitField
public import Purelib.Geometry.Projective.Homography.Norm
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Division
import Purelib.Data.Gaussian.Field
public import Purelib.Data.Gaussian.Scale

import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

open Purelib

open Purelib.Data.Gaussian

section
public section

/-! Exact Gaussian Cayley matrices, their affine inverses and coordinate differences. -/

namespace Purelib.Geometry.Projective.Homography.Cayley.Basic

open Purelib.LinearAlgebra.Coordinates2.Matrix (GaussianMatrix)

/-- The single homogeneous matrix taking a scaled input to its reduced logarithm coordinate. -/
@[expose] def reducedMatrix (factor : Data.Gaussian.Basic.Canonical) : GaussianMatrix :=
  ⟨factor, -1, factor, 1⟩

/-- Its affine value is the scaled Cayley quotient at the same source point. -/
theorem reducedMatrix_homographic (factor input : Data.Gaussian.Basic.Canonical) :
    Homography.Basic.homographic (reducedMatrix factor) input = (factor * input - 1) / (factor * input + 1) := by
  change (factor * input + -1) * _ = (factor * input - 1) * _
  rw [sub_eq_add_neg]
  rfl

/-- The determinant of the scaled Cayley matrix is twice its original factor. -/
theorem reducedMatrix_determinant (factor : Data.Gaussian.Basic.Canonical) :
    LinearAlgebra.Coordinates2.Matrix.Matrix2.determinant (reducedMatrix factor) = Scale.scale 2 factor := by
  change factor * 1 - -1 * factor = _
  apply Data.Gaussian.Basic.ext <;>
    simp only [Scale.scale_re, Scale.scale_im, Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im,
      Basic.neg_re, Basic.neg_im, Basic.one_re, Basic.one_im] <;> ring1

/-- A nonzero scale makes the Cayley matrix nonsingular, including at its affine pole. -/
theorem reducedMatrix_nonsingular {factor : Data.Gaussian.Basic.Canonical} (h : factor ≠ 0) :
    LinearAlgebra.Coordinates2.Matrix.Matrix2.determinant (reducedMatrix factor) ≠ 0 := by
  rw [reducedMatrix_determinant, ← Scale.scalar_mul_eq_scale]
  exact Data.Gaussian.Field.mul_ne_zero_direct (by decide) h

/-- Undo a scaled Cayley reading at any affine source with nonzero denominator.

The displayed inverse chart is precisely the adjugate action. Its denominator is nonzero by invertibility,
including outside the local logarithm disk. -/
theorem reducedMatrix_reconstruct {factor : Data.Gaussian.Basic.Canonical} (value : Data.Gaussian.Basic.Canonical)
    (nonzero : factor ≠ 0) (domain : factor * value + 1 ≠ 0) :
    let z := Homography.Basic.homographic (reducedMatrix factor) value
    ((1 + z) / (1 - z)) * (1 / factor) = value := by
  let m := reducedMatrix factor
  let z := Homography.Basic.homographic m value
  let adj := LinearAlgebra.Coordinates2.Matrix.BoundaryAdjugate.adjugate m
  have valid := reducedMatrix_nonsingular nonzero
  have denom := Homography.adjugate_denominator_homographic_ne m value valid domain
  have formula : Homography.Basic.denominator adj z = (1 - z) * factor := by
    change -factor * z + factor = _
    ring1
  change Homography.Basic.denominator adj z ≠ 0 at denom
  rw [formula] at denom
  have apart : 1 - z ≠ 0 := fun h => denom (by rw [h, Data.Gaussian.Basic.zero_mul])
  apply Eq.trans _ (Homography.homographic_adjugate_forward_inverse m value valid domain)
  apply Data.Gaussian.Field.mul_right_cancel_of_ne denom
  change ((1 + z) / (1 - z) * (1 / factor)) * ((1 - z) * factor) =
    (Homography.Basic.numerator adj z / Homography.Basic.denominator adj z) * ((1 - z) * factor)
  rw [formula, Algebra.Field.ExplicitField.div_mul_cancel _ denom]
  calc
    _ = (((1 + z) / (1 - z)) * (1 - z)) * ((1 / factor) * factor) := by ring1
    _ = (1 + z) * 1 := by rw [Algebra.Field.ExplicitField.div_mul_cancel _ apart,
      Algebra.Field.ExplicitField.div_mul_cancel _ nonzero]
    _ = Homography.Basic.numerator adj z := by
      change (1 + z) * 1 = 1 * z + -(-1)
      ring1

/-- Factor the difference of two scaled Cayley coordinates.

With both affine denominators nonzero, the difference is twice the scaled input difference divided by their denominator
product. -/
theorem scaledReduced_sub_scaledReduced (factor x y :
  Data.Gaussian.Basic.Canonical)
    (xDenominatorNonzero : factor * x + 1 ≠ 0)
    (yDenominatorNonzero : factor * y + 1 ≠ 0) :
    (factor * x - 1) / (factor * x + 1) -
        (factor * y - 1) / (factor * y + 1) =
      Scale.scale 2 (factor * (x - y)) /
        ((factor * x + 1) * (factor * y + 1)) := by
  rw [← reducedMatrix_homographic, ← reducedMatrix_homographic,
    Homography.homographic_sub (reducedMatrix factor) x y xDenominatorNonzero yDenominatorNonzero,
    reducedMatrix_determinant]
  apply congrArg (· / ((factor * x + 1) * (factor * y + 1)))
  apply Data.Gaussian.Basic.ext <;>
    simp only [Scale.scale_re, Scale.scale_im, Basic.mul_re, Basic.mul_im, Basic.sub_re, Basic.sub_im] <;> ring1

/-- Exact difference between an asynchronously sampled scaled quotient and a diagonal reduced-coordinate sample. -/
theorem asynchronousScaledReduced_sub_scaledReduced
    (factor x y z : Data.Gaussian.Basic.Canonical)
    (yDenominatorNonzero : factor * y + 1 ≠ 0)
    (zDenominatorNonzero : factor * z + 1 ≠ 0) :
    (factor * x - 1) / (factor * y + 1) -
        (factor * z - 1) / (factor * z + 1) =
      (factor * factor * z * (x - y) +
          factor * ((x - z) + (y - z))) /
        ((factor * y + 1) * (factor * z + 1)) := by
  have productNonzero :=
    Data.Gaussian.Field.mul_ne_zero_direct
      yDenominatorNonzero zDenominatorNonzero
  apply Data.Gaussian.Field.mul_right_cancel_of_ne
    productNonzero
  calc
    ((factor * x - 1) / (factor * y + 1) -
          (factor * z - 1) / (factor * z + 1)) *
          ((factor * y + 1) * (factor * z + 1)) =
        (((factor * x - 1) / (factor * y + 1)) *
            (factor * y + 1)) * (factor * z + 1) -
          (((factor * z - 1) / (factor * z + 1)) *
            (factor * z + 1)) * (factor * y + 1) := by
      apply Data.Gaussian.Basic.ext <;>
        simp only [Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im] <;> ring1
    _ = (factor * x - 1) * (factor * z + 1) -
          (factor * z - 1) * (factor * y + 1) := by
      rw [Division.gaussian_div_mul_cancel _ _ yDenominatorNonzero,
        Division.gaussian_div_mul_cancel _ _ zDenominatorNonzero]
    _ = factor * factor * z * (x - y) +
          factor * ((x - z) + (y - z)) := by
      apply Data.Gaussian.Basic.ext <;>
        simp only [Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im,
          Basic.one_re, Basic.one_im] <;> ring1
    _ = ((factor * factor * z * (x - y) +
          factor * ((x - z) + (y - z))) /
            ((factor * y + 1) * (factor * z + 1))) *
              ((factor * y + 1) * (factor * z + 1)) :=
      (Division.gaussian_div_mul_cancel _ _ productNonzero).symm
end Purelib.Geometry.Projective.Homography.Cayley.Basic

end
