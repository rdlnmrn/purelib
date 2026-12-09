module

public import Purelib.Integration.Energy.AffineTriangle
public import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Power
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Signed orientation of an inverse-power chord with its actual Taylor remainder -/

namespace Purelib.Integration.Energy.AffineTriangle

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Rat.Fraction (Rational)
open Rat.Fraction.Order

/-- Inverse powers reverse the orientation of their linearized chord at the original first reading.

The signed cross energy uses a positive scalar multiple of the reverse
parameter order when the degree is positive and the first reading is
nonzero. The only remaining contribution is the cross energy with the
actual, unsubstituted Taylor remainder.
-/
public theorem inversePower_crossEnergy_eq (degree : Nat) (first last : Canonical)
    (nonzero : first ≠ 0) :
    let base := (first ^ degree)⁻¹
    let target := (last ^ degree)⁻¹
    let tangent := -(degree : Canonical) * (first ^ (degree + 1))⁻¹
    let remainder := target - base - tangent * (last - first)
    crossEnergy base target = (degree : Rational) * normSq base / normSq first * crossEnergy last first +
      crossEnergy base remainder := by
  intro base target tangent remainder
  have step : (first ^ (degree + 1))⁻¹ = base * first⁻¹ :=
    (Gaussian.Power.inv_pow first nonzero (degree + 1)).trans
      ((pow_succ first⁻¹ degree).trans
        (congrArg (fun value => value * first⁻¹) (Gaussian.Power.inv_pow first nonzero degree).symm))
  have square : Gaussian.Basic.conj base * base = (⟨normSq base, 0⟩ : Canonical) := by
    apply Gaussian.Basic.ext <;>
      simp only [Gaussian.Basic.conj, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Norm.Basic.normSq] <;>
      ring1
  have coefficient : Gaussian.Basic.conj base * tangent =
      (⟨-(degree : Rational) * normSq base, 0⟩ : Canonical) * first⁻¹ := by
    change Gaussian.Basic.conj base * (-(degree : Canonical) * (first ^ (degree + 1))⁻¹) = _
    rw [step]
    calc
      _ = (-(degree : Canonical) * (Gaussian.Basic.conj base * base)) * first⁻¹ := by ring1
      _ = _ := by
        rw [square]
        apply congrArg (fun weight => weight * first⁻¹)
        apply Gaussian.Basic.ext <;>
          simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Cast.natCast_re,
            Gaussian.Cast.natCast_im, Gaussian.Basic.neg_re, Gaussian.Basic.neg_im] <;> ring1
  have tangentRead : crossEnergy base (tangent * (last - first)) =
      (degree : Rational) * normSq base / normSq first * crossEnergy last first := by
    unfold crossEnergy
    rw [← mul_assoc, coefficient, Gaussian.Field.inv_eq first]
    simp only [Gaussian.Field.inv, Gaussian.Basic.conj, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Rat.Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have expanded : target = base + tangent * (last - first) + remainder := by
    dsimp only [remainder]
    ring1
  calc
    crossEnergy base target = crossEnergy base (base + tangent * (last - first) + remainder) :=
      congrArg (crossEnergy base) expanded
    _ = crossEnergy base (tangent * (last - first)) + crossEnergy base remainder := by
      unfold crossEnergy Gaussian.Basic.conj
      simp only [Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.mul_im,
        Rat.Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = _ := by rw [tangentRead]

/-- A paid inverse-power chord certifies positive orientation of the same two readings in reverse order. -/
public theorem crossEnergy_pos_of_inversePower_payment (degree : Nat) (first last : Canonical)
    (nonzero : first ≠ 0) {margin : Rational} (positive : 0 < margin) :
    let base := (first ^ degree)⁻¹
    let target := (last ^ degree)⁻¹
    let tangent := -(degree : Canonical) * (first ^ (degree + 1))⁻¹
    let remainder := target - base - tangent * (last - first)
    margin ≤ crossEnergy base target →
    normSq base * normSq remainder / 4 < margin ^ 2 →
    0 < crossEnergy last first := by
  intro base target tangent remainder baseMargin paid
  let gain := (degree : Rational) * normSq base / normSq first
  have gainNonnegative : 0 ≤ gain := Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le degree))
      (Gaussian.Norm.Basic.normSq_nonneg _)) (Gaussian.Norm.Basic.normSq_nonneg _)
  have residual : crossEnergy base remainder < margin :=
    Rat.Bounds.Square.lt_of_sq_lt_sq_of_nonneg positive.le ((crossEnergy_sq_le base remainder).trans_lt paid)
  have lower := Arithmetic.sub_pos_direct (residual.trans_le baseMargin)
  have exactRead : crossEnergy base target - crossEnergy base remainder = gain * crossEnergy last first := by
    have rewrite := congrArg (fun area => area - crossEnergy base remainder)
      (inversePower_crossEnergy_eq degree first last nonzero)
    exact rewrite.trans (by ring1)
  exact Arithmetic.pos_of_mul_pos_right_direct (lower.trans_eq exactRead) gainNonnegative

end Purelib.Integration.Energy.AffineTriangle
