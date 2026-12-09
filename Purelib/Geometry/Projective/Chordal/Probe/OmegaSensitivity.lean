module
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Distance.Power
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Projective.Chordal.Basic
public import Purelib.Geometry.Projective.Chordal.Probe.Omega
public import Purelib.Geometry.Projective.Chordal.Probe.Sensitivity
import Purelib.Geometry.Projective.Line.Hermitian

import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Data.Rat.Fraction
import Purelib.Tactic.Ring

open Purelib.Data.Gaussian.Norm

open Purelib

open Purelib.Data.Rat

open Purelib.Data.Rat.Distance

open Purelib.Geometry.Projective

open Purelib.Geometry.Projective.Chordal

open Purelib.Geometry.Projective.Line.Hermitian

section
public section

/-!
# A nonconstant root-free CCL probe

Squared chordal distance to the distinguished projective point `omega` is an
exact rational observable on every valid homogeneous point.  Its output
separation is not naturally linear in squared chordal distance, but its
*squared* output separation is.  This supplies a concrete nonconstant probe
for the root-free L2 prefix-stability interface.
-/

namespace Purelib.Geometry.Projective.Chordal.Probe

open Fraction.Order

/-- Optimal sensitivity `1`: squared output separation of the `omega`-distance probe is at most the
squared chordal separation of its valid inputs. -/
theorem chordalOmegaProbe_squaredSensitive_one :
    SquaredProbeSensitive chordalOmegaProbe 1 := by
  intro left right leftValid rightValid
  let leftWeight := Proj.weight left
  let rightWeight := Proj.weight right
  let denominator := leftWeight * rightWeight
  let first := left.q * right.p
  let second := right.q * left.p
  have leftWeightPositive : 0 < leftWeight := Proj.weight_pos leftValid
  have rightWeightPositive : 0 < rightWeight := Proj.weight_pos rightValid
  have denominatorPositive : 0 < denominator :=
    Arithmetic.mul_pos_direct leftWeightPositive rightWeightPositive
  have probeDifference : chordalOmegaProbe left - chordalOmegaProbe right =
      (Basic.normSq first - Basic.normSq second) / denominator := by
    rw [chordalSq_omega_eq_weight, chordalSq_omega_eq_weight]
    change Basic.normSq left.q / leftWeight - Basic.normSq right.q / rightWeight =
      (Basic.normSq first - Basic.normSq second) / (leftWeight * rightWeight)
    calc
      Basic.normSq left.q / leftWeight - Basic.normSq right.q / rightWeight =
          (Basic.normSq left.q * rightWeight - Basic.normSq right.q * leftWeight) /
            (leftWeight * rightWeight) :=
        Fraction.Field.div_sub_div_direct (Basic.normSq left.q) leftWeight (Basic.normSq right.q) rightWeight
          leftWeightPositive.ne' rightWeightPositive.ne'
      _ = (Basic.normSq first - Basic.normSq second) / (leftWeight * rightWeight) := by
        apply congrArg (fun numerator => numerator / (leftWeight * rightWeight))
        dsimp only [first, second, leftWeight, rightWeight, Proj.weight]
        rw [Basic.normSq_mul, Basic.normSq_mul]
        ring1
  have crossIdentity : first - second = -(Proj.cross left right) := by
    apply Data.Gaussian.Basic.ext <;>
      dsimp only [first, second, Proj.cross] <;>
      simp only [Data.Gaussian.Basic.sub_re, Data.Gaussian.Basic.sub_im, Data.Gaussian.Basic.mul_re,
        Data.Gaussian.Basic.mul_im, Data.Gaussian.Basic.neg_re, Data.Gaussian.Basic.neg_im] <;>
      ring1
  have numeratorBound :
      (Basic.normSq first - Basic.normSq second) ^ 2 ≤
        Basic.normSq (Proj.cross left right) * denominator := by
    let p := Basic.normSq first
    let q := Basic.normSq second
    let r := Basic.normSq left.p * Basic.normSq right.p + Basic.normSq left.q * Basic.normSq right.q
    let d := first.re * second.re + first.im * second.im
    let s := Basic.normSq (first - second)
    have hr : 0 ≤ r :=
      add_nonneg (Arithmetic.mul_nonneg_direct (Basic.normSq_nonneg _) (Basic.normSq_nonneg _))
        (Arithmetic.mul_nonneg_direct (Basic.normSq_nonneg _) (Basic.normSq_nonneg _))
    have hDen : denominator = p + q + r := by
      dsimp only [denominator, leftWeight, rightWeight, Proj.weight, p, q, r, first, second]
      rw [Basic.normSq_mul, Basic.normSq_mul]; ring1
    have hPQ : (Basic.normSq left.p * Basic.normSq right.p) * (Basic.normSq left.q * Basic.normSq right.q) = p * q := by
      dsimp only [p, q, first, second]; rw [Basic.normSq_mul, Basic.normSq_mul]; ring1
    have hDet : p * q - d ^ 2 = (first.re * second.im - first.im * second.re) ^ 2 := by
      dsimp only [p, q, d]; rw [Basic.normSq, Basic.normSq]; ring1
    have hR2 : r ^ 2 - (2 * d) ^ 2 =
        (Basic.normSq left.p * Basic.normSq right.p - Basic.normSq left.q * Basic.normSq right.q) ^ 2 +
        4 * (p * q - d ^ 2) := by
      rw [← hPQ]; dsimp only [r]; ring1
    have h2d : 2 * d ≤ r :=
      Arithmetic.le_of_sq_le_sq_direct hr (Arithmetic.le_of_sub_nonneg_direct (by
        rw [hR2, hDet]
        exact add_nonneg (Arithmetic.sq_nonneg_direct _)
          (Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct _))))
    have hS : s = p + q - 2 * d := by
      dsimp only [s, p, q, d]
      rw [Basic.normSq, Basic.normSq, Basic.normSq, Data.Gaussian.Basic.sub_re, Data.Gaussian.Basic.sub_im]
      ring1
    have hGap : 0 ≤ s * denominator - (p - q) ^ 2 := by
      have hId : s * denominator - (p - q) ^ 2 =
          4 * (p * q - d ^ 2) + s * (r - 2 * d) := by
        rw [hDen, hS]; ring1
      rw [hId, hDet]
      exact add_nonneg
        (Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct _))
        (Arithmetic.mul_nonneg_direct (Basic.normSq_nonneg _) (Arithmetic.sub_nonneg_direct h2d))
    have hBound := Arithmetic.le_of_sub_nonneg_direct hGap
    change (p - q) ^ 2 ≤ Basic.normSq (Proj.cross left right) * denominator
    have hsEq : s = Basic.normSq (Proj.cross left right) := by
      dsimp only [s]; rw [crossIdentity, Basic.normSq_neg]
    rwa [hsEq] at hBound
  have quotientSquare :
      ((Basic.normSq first - Basic.normSq second) / denominator) ^ 2 =
        (Basic.normSq first - Basic.normSq second) ^ 2 / denominator ^ 2 := by
    rw [pow_two, pow_two, pow_two, Fraction.Field.div_mul_div_direct]
  rw [NaturalLp.rationalSeparation_sq, probeDifference, quotientSquare, Basic.chordalSq_eq_cross, one_mul]
  have denominatorSquarePositive : 0 < denominator ^ 2 :=
    Arithmetic.pow_pos_direct denominatorPositive 2
  apply (Fraction.Order.Field.div_le_iff_pos denominatorSquarePositive).2
  calc
    (Basic.normSq first - Basic.normSq second) ^ 2 ≤ Basic.normSq (Proj.cross left right) * denominator :=
      numeratorBound
    _ = (Basic.normSq (Proj.cross left right) / denominator) * denominator ^ 2 := by
      calc
        Basic.normSq (Proj.cross left right) * denominator =
            (Basic.normSq (Proj.cross left right) / denominator * denominator) * denominator := by
          rw [Fraction.Field.div_mul_cancel_of_ne _ _ denominatorPositive.ne']
        _ = (Basic.normSq (Proj.cross left right) / denominator) * denominator ^ 2 := by ring1

/-- Squared output separation of the nonconstant `omega`-distance probe is at most twice the squared chordal separation
of its valid inputs. -/
theorem chordalOmegaProbe_squaredSensitive :
    SquaredProbeSensitive chordalOmegaProbe 2 := by
  intro left right leftValid rightValid
  exact (chordalOmegaProbe_squaredSensitive_one left right leftValid rightValid).trans
    (Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide : (1 : Fraction.Rational) ≤ 2)
      (Chordal.Basic.chordalSq_nonneg left right))

end Purelib.Geometry.Projective.Chordal.Probe

end
