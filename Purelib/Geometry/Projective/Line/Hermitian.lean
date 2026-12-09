module
import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Geometry.Projective.Line.Basic
public import Purelib.Geometry.Projective.Line.Gaussian

import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Fraction.Order.Arithmetic

open Purelib
open Purelib.Data

open Purelib.Data.Rat

open Purelib.Geometry.Projective.Line.Basic

open Purelib.Geometry.Projective.Line.Gaussian

public section

/-!
# Choice-free projective quadrance over constructive Gaussian fractions

This is the finite projective geometry used by the constructive CCL layer.  It
is deliberately separate from `Purelib.CCL.Geometry.Chordal`, whose coordinates are Mathlib's
`Rat`.  Every coordinate here is an explicit quotient of an integer numerator
and a positive integer denominator.
-/

namespace Purelib.Geometry.Projective.Line.Hermitian

namespace Proj

/-- Squared Euclidean weight of a homogeneous coordinate pair.

The exact squared norms of the retained numerator and denominator are added in their original rational carrier. -/
@[expose] def weight (x : GaussianLine) : Fraction.Rational :=
  Gaussian.Norm.Basic.normSq x.p + Gaussian.Norm.Basic.normSq x.q

/-- The Hermitian scalar product used in the rational quadrance estimates.

The two retained coordinate products use conjugation of the first pair and the original Gaussian addition and
multiplication operations. -/
@[expose] def hermitian (x y : GaussianLine) : Gaussian.Basic.Canonical :=
  Gaussian.Basic.conj x.p * y.p + Gaussian.Basic.conj x.q * y.q

/-- The alternating product in the numerator of `chordalSq`.

The original ordered homogeneous pairs determine the signed cross product without normalization or a choice of
representative. -/
@[expose] def cross (x y : GaussianLine) : Gaussian.Basic.Canonical :=
  x.p * y.q - y.p * x.q

open Purelib.Data.Gaussian.Norm.Basic (normSq)

/-- Squared displacement of the two coordinates bounds the alternating product before either pair is divided.

The coefficients use only the second pair. Either denominator may vanish, and the supplied upper bounds can
be the exact squared norms or finite enclosures. -/
theorem normSq_cross_le (x y : GaussianLine) {dp dq p q : Fraction.Rational}
    (numeratorMovement : normSq (x.p - y.p) ≤ dp) (denominatorMovement : normSq (y.q - x.q) ≤ dq)
    (numeratorBound : normSq y.p ≤ p) (denominatorBound : normSq y.q ≤ q) :
    normSq (cross x y) ≤ 2 * (dp * q + p * dq) := by
  have split : cross x y = (x.p - y.p) * y.q + y.p * (y.q - x.q) := by
    unfold cross
    ring1
  rw [split]
  apply (Gaussian.Norm.Bounds.normSq_add_le_two _ _).trans
  rw [Gaussian.Norm.Basic.normSq_mul, Gaussian.Norm.Basic.normSq_mul]
  apply Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct _ (by decide)
  exact add_le_add
    (Fraction.Order.Arithmetic.mul_le_mul_direct numeratorMovement denominatorBound
      (Gaussian.Norm.Basic.normSq_nonneg _) ((Gaussian.Norm.Basic.normSq_nonneg _).trans numeratorMovement))
    (Fraction.Order.Arithmetic.mul_le_mul_direct numeratorBound denominatorMovement
      (Gaussian.Norm.Basic.normSq_nonneg _) ((Gaussian.Norm.Basic.normSq_nonneg _).trans numeratorBound))

/-- The sum of the coordinate squared norms is nonnegative.

Each retained coordinate has nonnegative squared norm, so their exact original sum has the same bound. -/
theorem weight_nonneg (x : GaussianLine) : 0 ≤ (weight x) :=
  add_nonneg (Gaussian.Norm.Basic.normSq_nonneg x.p) (Gaussian.Norm.Basic.normSq_nonneg x.q)

/-- A valid homogeneous pair has strictly positive weight.

One retained homogeneous coordinate has strictly positive squared norm. The other coordinate contributes a nonnegative
squared norm, so the same original sum is strictly positive in either validity case. -/
theorem weight_pos {x : GaussianLine} (valid :
  (Proj.HasNonzeroCoordinate x)) :
    0 < (weight x) := by
  rcases valid with hp | hq
  · exact Fraction.Order.Arithmetic.add_pos_of_pos_of_nonneg_direct (Gaussian.Norm.Basic.normSq_pos hp)
      (Gaussian.Norm.Basic.normSq_nonneg x.q)
  · exact Fraction.Order.Arithmetic.add_pos_of_nonneg_of_pos_direct (Gaussian.Norm.Basic.normSq_nonneg x.p)
      (Gaussian.Norm.Basic.normSq_pos hq)

/-- The two-dimensional complex Lagrange identity.

The identity expands the retained Hermitian and alternating products in the original Gaussian coordinates, with the
exact product of homogeneous weights on the right. -/
theorem normSq_hermitian_add_normSq_cross (x y : GaussianLine) :
    Gaussian.Norm.Basic.normSq ((hermitian x) y) + Gaussian.Norm.Basic.normSq ((cross x) y)
      =
      (weight x) * (weight y) := by
  simp only [hermitian, cross, weight, Gaussian.Norm.Basic.normSq, Gaussian.Basic.conj,
    Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.mul_re,
      Gaussian.Basic.mul_im]
  ring1

/-- The Hermitian product squared norm is bounded by the product of the two weights.

The Lagrange identity leaves the nonnegative squared norm of the alternating product as the remainder. Both original
homogeneous pairs remain fixed. -/
theorem normSq_hermitian_le_weight_mul (x y : GaussianLine) :
    Gaussian.Norm.Basic.normSq ((hermitian x) y) ≤ (weight x) * (weight y) := by
  rw [← normSq_hermitian_add_normSq_cross x y]
  exact le_add_of_nonneg_right (Gaussian.Norm.Basic.normSq_nonneg ((cross x) y))

/-- Determinant expansion through a third homogeneous coordinate pair.

The original cross and Hermitian products retain the order of all three inputs. Scalar coordinate expansion verifies the
exact Gaussian identity. -/
theorem cross_mul_weight (x y z : GaussianLine) :
    (cross x) z * ⟨(weight y), 0⟩ =
      (cross x) y * (hermitian y) z + (cross y) z * (hermitian y) x := by
  apply Gaussian.Basic.ext <;>
    simp only [cross, weight, hermitian, Gaussian.Norm.Basic.normSq,
      Gaussian.Basic.conj,
      Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.mul_re,
        Gaussian.Basic.mul_im] <;>
    ring1

end Proj

/-- Scaling a homogeneous pair multiplies its weight by the scalar squared norm.

Both retained homogeneous coordinates are multiplied by the same original Gaussian scalar. Multiplicativity of each
squared norm gives the common scalar factor. -/
theorem Proj.weight_scale (scalar : Gaussian.Basic.Canonical) (x : GaussianLine) :
    (Proj.weight (Proj.scale scalar x)) = Gaussian.Norm.Basic.normSq scalar *
      (Proj.weight x) := by
  simp only [Proj.scale, Proj.weight, Gaussian.Norm.Basic.normSq_mul]
  ring1
end Purelib.Geometry.Projective.Line.Hermitian
