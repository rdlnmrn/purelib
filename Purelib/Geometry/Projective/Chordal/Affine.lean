module
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
public import Purelib.Geometry.Projective.Chordal.Basic
import Purelib.Geometry.Projective.Line.Basic

import Mathlib.Algebra.Ring.Defs
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

open Purelib.Data.Gaussian.Norm
open Purelib.Data.Rat.Fraction.Order

open Purelib

open Purelib.Data.Rat

open Purelib.Geometry.Projective

open Purelib.Geometry.Projective.Line

section
@[expose] public section

/-!
# Choice-free projective quadrance over constructive Gaussian fractions

This is the finite projective geometry used by the constructive CCL layer.  It
is deliberately separate from `Purelib.CCL.Geometry.Chordal`, whose coordinates are Mathlib's
`Rat`.  Every coordinate here is an explicit quotient of an integer numerator
and a positive integer denominator.
-/

namespace Purelib.Geometry.Projective.Chordal.Affine

/-- Affine specialization of squared chordal quadrance. -/
theorem chordalSq_affine (z w : Data.Gaussian.Basic.Canonical) :
    Basic.chordalSq (Proj.affine z) (Proj.affine w) =
      Basic.normSq (z - w) / ((1 + Basic.normSq z) * (1 +
        Basic.normSq w)) := by
  have numerator : z * 1 - w * 1 = z - w := by
    rw [Data.Gaussian.Basic.mul_one,
      Data.Gaussian.Basic.mul_one]
  simp only [Basic.chordalSq, Proj.affine, numerator, Basic.normSq_one]
  congr 1
  exact congrArg₂ (· * ·) (Fraction.Field.add_comm (Basic.normSq z) 1)
    (Fraction.Field.add_comm (Basic.normSq w) 1)

/-- Affine squared-chordal quadrance is bounded by the ordinary displayed Gaussian squared distance. -/
theorem chordalSq_affine_le_normSq (z w :
  Data.Gaussian.Basic.Canonical) :
    Basic.chordalSq (Proj.affine z) (Proj.affine w) ≤ Basic.normSq (z - w) := by
  have leftOne : (1 : Fraction.Rational) ≤ 1 + Basic.normSq z :=
    le_add_of_nonneg_right (Basic.normSq_nonneg z)
  have rightOne : (1 : Fraction.Rational) ≤ 1 + Basic.normSq w :=
    le_add_of_nonneg_right (Basic.normSq_nonneg w)
  have denominatorOne : (1 : Fraction.Rational) ≤
      (1 + Basic.normSq z) * (1 + Basic.normSq w) := by
    calc
      1 = 1 * 1 := by ring1
      _ ≤ (1 + Basic.normSq z) * (1 + Basic.normSq w) :=
        Arithmetic.mul_le_mul_direct leftOne rightOne
          (by decide)
          (add_nonneg (by decide) (Basic.normSq_nonneg z))
  rw [chordalSq_affine]
  have quotientBound :=
    Field.div_le_div_of_nonneg_left_direct
      (Basic.normSq_nonneg (z - w)) (show (0 : Fraction.Rational) < 1 by decide)
      denominatorOne
  have divideOne : Basic.normSq (z - w) / 1 = Basic.normSq (z -
    w) := by
    calc
      Basic.normSq (z - w) / 1 =
          (Basic.normSq (z - w) / 1) * 1 :=
        (Fraction.Field.mul_one_direct _).symm
      _ = Basic.normSq (z - w) :=
        Fraction.Field.div_mul_cancel_of_ne
          (Basic.normSq (z - w)) 1 (show (1 : Fraction.Rational) ≠ 0 by decide)
  exact quotientBound.trans_eq divideOne

/-- Squared chordal quadrance from an affine point to `ω`. -/
theorem chordalSq_omega (z : Data.Gaussian.Basic.Canonical) :
    Basic.chordalSq (Proj.affine z) Proj.omega =
      1 / (1 + Basic.normSq z) := by
  simp only [Basic.chordalSq, Proj.affine, Proj.omega, Data.Gaussian.Basic.mul_zero,
    Data.Gaussian.Basic.mul_one, Data.Gaussian.Basic.zero_sub, Basic.normSq_neg,
      Basic.normSq_one, Basic.normSq_zero]
  congr 1
  have one : (1 : Fraction.Rational) + 0 = 1 :=
    (Fraction.Field.add_comm 1 0).trans (Fraction.Field.zero_add 1)
  rewrite [one, Fraction.Field.mul_one_direct]
  exact Fraction.Field.add_comm _ _

/-- The distance to the affine origin uses the same normalized squared norm as the infinity chart. -/
theorem chordalSq_zero (z : Data.Gaussian.Basic.Canonical) :
    Basic.chordalSq (Proj.affine z) (Proj.affine 0) = Basic.normSq z / (1 + Basic.normSq z) := by
  rw [chordalSq_affine, Data.Gaussian.Basic.sub_zero, Basic.normSq_zero, add_zero, mul_one]

/-- The closed exterior disk is the chordal neighborhood of infinity with the reciprocal weight. -/
theorem chordalSq_omega_le_iff {z : Data.Gaussian.Basic.Canonical} {radiusSq : Fraction.Rational}
    (nonnegative : 0 ≤ radiusSq) :
    Basic.chordalSq (Proj.affine z) Proj.omega ≤ 1 / (1 + radiusSq) ↔ radiusSq ≤ Basic.normSq z := by
  have rpos := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Fraction.Rational) < 1) nonnegative
  have zpos := Arithmetic.add_pos_of_pos_of_nonneg_direct
    (by decide : (0 : Fraction.Rational) < 1) (Basic.normSq_nonneg z)
  rw [chordalSq_omega]
  constructor
  · intro h
    have cross := (Field.le_div_iff_pos rpos).mp h
    have rearrange : 1 / (1 + Basic.normSq z) * (1 + radiusSq) = (1 + radiusSq) / (1 + Basic.normSq z) := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1
    rw [rearrange] at cross
    have widths := (Field.div_le_iff_pos zpos).mp cross
    rw [one_mul] at widths
    exact Arithmetic.le_of_add_le_add_right_direct (by simpa only [add_comm (1 : Fraction.Rational)] using widths)
  · intro h
    exact Field.div_le_div_of_nonneg_left_direct (by decide) rpos
      (Arithmetic.add_le_add_direct (le_refl 1) h)


end Purelib.Geometry.Projective.Chordal.Affine

end

section
@[expose] public section

/-!
# Constructive conversion between CCL cylinders and rational boxes

The canonical CCL object remains a finite bit word with a finite projective
realization.  This module belongs to the optional quantitative sidecar.  It
converts a completed-block chordal estimate into an affine rational box and
gives a total, square-root-free rational box transport for a displayed
homography whose denominator has a positive rational margin.

The generic transport box is intentionally coarse: it first computes a
rational squared-norm bound and then encloses that ball in a symmetric box.
This is enough for the existence and productivity arguments.  Coordinatewise
interval arithmetic may replace it without changing the interface.
-/

namespace Purelib.Geometry.Projective.Chordal.Affine

/-! ## Completed-block chordal bounds give affine boxes -/

/-- On a fixed bounded affine chart, a chordal bound converts to an ordinary squared-distance bound with the explicit
factor `(1 + K)^2`. -/
theorem normSq_sub_le_of_chordalSq_le
    {left right : Data.Gaussian.Basic.Canonical} {K Q : Fraction.Rational}
    (KNonnegative : 0 ≤ K) (QNonnegative : 0 ≤ Q)
    (leftNorm : Basic.normSq left ≤ K) (rightNorm : Basic.normSq
      right ≤ K)
    (chordalBound : Basic.chordalSq (Proj.affine left)
      (Proj.affine right) ≤ Q) :
    Basic.normSq (left - right) ≤ (1 + K) ^ 2 * Q := by
  let denominator := (1 + Basic.normSq left) * (1 + Basic.normSq
    right)
  have leftWeightPositive : (0 : Fraction.Rational) < 1 + Basic.normSq left :=
    add_pos_of_pos_of_nonneg (by decide) (Basic.normSq_nonneg left)
  have rightWeightPositive : (0 : Fraction.Rational) < 1 + Basic.normSq right :=
    add_pos_of_pos_of_nonneg (by decide) (Basic.normSq_nonneg right)
  have denominatorPositive : 0 < denominator :=
    Arithmetic.mul_pos_direct leftWeightPositive
      rightWeightPositive
  have exactDistance : Basic.normSq (left - right) =
      Basic.chordalSq (Proj.affine left) (Proj.affine right) * denominator := by
    rw [chordalSq_affine]
    exact (Fraction.Field.div_mul_cancel_of_ne
      (Basic.normSq (left - right)) denominator denominatorPositive.ne').symm
  have denominatorBound : denominator ≤ (1 + K) * (1 + K) := by
    exact Arithmetic.mul_le_mul_direct
      (add_le_add_right leftNorm 1) (add_le_add_right rightNorm 1)
      (add_nonneg (by decide) (Basic.normSq_nonneg right))
      (add_nonneg (by decide) KNonnegative)
  calc
    Basic.normSq (left - right) =
        Basic.chordalSq (Proj.affine left)
          (Proj.affine right) * denominator := exactDistance
    _ ≤ Q * denominator :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct
        chordalBound denominatorPositive.le
    _ ≤ Q * ((1 + K) * (1 + K)) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct
        denominatorBound QNonnegative
    _ = (1 + K) ^ 2 * Q := by ring1

/-- On a bounded affine chart, each coordinate probe has squared sensitivity at most the squared chart weight. -/
theorem coordinate_sub_sq_le_chordalSq {z w : Data.Gaussian.Basic.Canonical} {K : Fraction.Rational}
    (left : Basic.normSq z ≤ K) (right : Basic.normSq w ≤ K) :
    (z.re - w.re) ^ 2 ≤ (1 + K) ^ 2 * Basic.chordalSq (Proj.affine z) (Proj.affine w) ∧
    (z.im - w.im) ^ 2 ≤ (1 + K) ^ 2 * Basic.chordalSq (Proj.affine z) (Proj.affine w) := by
  have bound := normSq_sub_le_of_chordalSq_le ((Basic.normSq_nonneg z).trans left)
    (Basic.chordalSq_nonneg (Proj.affine z) (Proj.affine w)) left right (le_refl _)
  rw [Data.Gaussian.Norm.Basic.normSq_eq_canonical] at bound
  exact ⟨(Data.Gaussian.Norm.Coordinates.re_sub_sq_le_normSq z w).trans bound,
    (Data.Gaussian.Norm.Coordinates.im_sub_sq_le_normSq z w).trans bound⟩

end Purelib.Geometry.Projective.Chordal.Affine

end

section
@[expose] public section

/-!
# Affine chordal quadrance over constructive Gaussian fractions

The first paper only needs the affine chart of projective chordal distance.
Keeping that formula here avoids importing the continued-logarithm project's
homogeneous-coordinate and matrix layers into RFAP.
-/

namespace Purelib.Geometry.Projective.Chordal.Affine

/-- Exact squared chordal quadrance between two displayed affine Gaussian rationals. The squared form needs no square
root or completed real number. -/
def affineChordalSq (z w : Data.Gaussian.Basic.Canonical) :
  Fraction.Rational :=
  Basic.normSq (z - w) / ((1 + Basic.normSq z) * (1 +
    Basic.normSq w))

/-- The affine squared chordal expression is nonnegative. -/
theorem affineChordalSq_nonneg (z w : Data.Gaussian.Basic.Canonical) :
    0 <= affineChordalSq z w := by
  exact Field.div_nonneg_direct (Basic.normSq_nonneg _)
    (Arithmetic.mul_nonneg_direct
      (add_nonneg (by decide) (Basic.normSq_nonneg z))
      (add_nonneg (by decide) (Basic.normSq_nonneg w)))

/-- Affine squared chordal quadrance is at most ordinary displayed Gaussian squared distance. -/
theorem affineChordalSq_le_normSq (z w :
  Data.Gaussian.Basic.Canonical) :
    affineChordalSq z w <= Basic.normSq (z - w) := by
  have leftOne : (1 : Fraction.Rational) <= 1 + Basic.normSq z :=
    le_add_of_nonneg_right (Basic.normSq_nonneg z)
  have rightOne : (1 : Fraction.Rational) <= 1 + Basic.normSq w :=
    le_add_of_nonneg_right (Basic.normSq_nonneg w)
  have denominatorOne : (1 : Fraction.Rational) <=
      (1 + Basic.normSq z) * (1 + Basic.normSq w) := by
    calc
      1 = 1 * 1 := by ring1
      _ <= (1 + Basic.normSq z) * (1 + Basic.normSq w) :=
        Arithmetic.mul_le_mul_direct leftOne rightOne
          (by decide) (add_nonneg (by decide) (Basic.normSq_nonneg z))
  have quotientBound :=
    Field.div_le_div_of_nonneg_left_direct
      (Basic.normSq_nonneg (z - w)) (show (0 : Fraction.Rational) < 1 by decide)
      denominatorOne
  have divideOne : Basic.normSq (z - w) / 1 = Basic.normSq (z -
    w) := by
    calc
      Basic.normSq (z - w) / 1 = (Basic.normSq (z - w) / 1) * 1
        :=
        (Fraction.Field.mul_one_direct _).symm
      _ = Basic.normSq (z - w) :=
        Fraction.Field.div_mul_cancel_of_ne
          (Basic.normSq (z - w)) 1 (show (1 : Fraction.Rational) ≠ 0 by decide)
  exact quotientBound.trans_eq divideOne
end Purelib.Geometry.Projective.Chordal.Affine

end

end
