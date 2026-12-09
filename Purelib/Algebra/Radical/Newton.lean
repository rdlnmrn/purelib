module

import Purelib.Algebra.NatCast
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Power
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Winding.Box.Residual
import Purelib.RootIsolation.State.WindingOne.Raw
import Purelib.Tactic.Ring
public import Purelib.Algebra.Radical.BallValue
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Nat.Positive
public import Purelib.Data.Rat.Fraction
public import Purelib.Geometry.Rational.Box.Basic
public import Purelib.Geometry.Rational.Box.Separation
public import Purelib.Polynomial.Dense.Gaussian.Basic
public import Purelib.Polynomial.Power.Gaussian
public import Purelib.RootIsolation.Track.Basic

/-!
# Constructive Newton contraction, reciprocal, and track embedding

Provides constructive reciprocals on lower-bounded `BallValue`s, embedding of
shrinking `WindingOneTrack` isolations into `BallValue`, quadratic Newton
contraction for `z^d = v`, and uniqueness / ratio-preservation across small steps.
-/

public section

namespace Purelib.Algebra.Radical.Newton

open Purelib.Data
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg normSq_zero normSq_one normSq_mul normSq_neg normSq_pos)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_add_le_two)
open Purelib.Data.Gaussian.Norm.Power (normSq_pow)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Field (div_eq_mul_inv_direct mul_inv_cancel div_mul_cancel_of_ne)
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct natCast_le_iff_direct)
open Purelib.Data.Rat.Fraction.Order.Basic renaming
  le_max_left → rat_le_max_left,
  le_max_right → rat_le_max_right,
  min_le_left → rat_min_le_left,
  min_le_right → rat_min_le_right,
  lt_min → rat_lt_min,
  max_eq_left → rat_max_eq_left,
  min_eq_right → rat_min_eq_right,
  lt_iff_zero_lt_sub → rat_lt_iff_zero_lt_sub
open Purelib.Data.Rat.Fraction.Order.Arithmetic
  (add_le_add_direct mul_nonneg_direct mul_pos_direct mul_le_mul_of_nonneg_left_direct
   mul_le_mul_of_nonneg_right_direct mul_le_mul_direct pow_nonneg_direct pow_le_pow_direct
   sq_nonneg_direct le_of_sub_nonneg_direct le_of_mul_le_mul_right_direct sub_nonneg_direct
   sub_le_sub_direct mul_lt_mul_of_pos_right_direct)
open Purelib.Data.Rat.Fraction.Order.Field (div_le_iff_pos le_div_iff_pos inv_pos_direct)
open Purelib.Algebra.Radical
open Purelib.Algebra.Radical.BallValue
  (ApproxEq IsZero NormSqLe NormSqGe ofGaussian zero one add neg sub mul pow ringEval
   approxEq_of_limit approxEq_refl approxEq_symm approxEq_trans isZero_of_not_not
   div_pos_direct le_of_mul_le_mul_left_direct div_mul_right_cancel mul_div_left_cancel
   half_add_half quarter_add_quarter normSq_add_le_weighted normSq_add3_le normSq_sub_comm
   normSq_add_approx_sub normSq_mul_approx_sub pow_approx_close normSqLe_of_pow_le normSqGe_of_pow_ge
   not_isZero_of_normSqGe false_of_normSqLe_and_normSqGe root_of_unity_sep
   natCast_normSq mul_sub sub_mul)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Power.Gaussian (rootPolynomial rootPolynomial_eval)
open Purelib.RootIsolation.Track.Basic (WindingOneTrack)
open Purelib.RootIsolation.State.WindingOne.Basic (WindingOneState)

private theorem rat_inv_mul {a b : Rational} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  have hab : a * b ≠ 0 := fun h0 => by
    have h1 := congrArg (fun u => a⁻¹ * u) h0
    have hL : a⁻¹ * (a * b) = b := by
      calc a⁻¹ * (a * b) = (a * a⁻¹) * b := by ring1
      _ = 1 * b := by rw [mul_inv_cancel a ha]
      _ = b := by ring1
    have hR : a⁻¹ * (0 : Rational) = 0 := by ring1
    exact hb (hL.symm.trans (h1.trans hR))
  have hProd : (a * b) * (a⁻¹ * b⁻¹) = 1 := by
    calc (a * b) * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) := by ring1
    _ = 1 * 1 := by rw [mul_inv_cancel a ha, mul_inv_cancel b hb]
    _ = 1 := by ring1
  have hL := mul_inv_cancel (a * b) hab
  have hC := congrArg (fun u => (a * b)⁻¹ * u) (hL.trans hProd.symm)
  have hLL : (a * b)⁻¹ * ((a * b) * (a * b)⁻¹) = (a * b)⁻¹ := by
    calc _ = ((a * b) * (a * b)⁻¹) * (a * b)⁻¹ := by ring1
    _ = 1 * (a * b)⁻¹ := by rw [hL]
    _ = (a * b)⁻¹ := by ring1
  have hRR : (a * b)⁻¹ * ((a * b) * (a⁻¹ * b⁻¹)) = a⁻¹ * b⁻¹ := by
    calc _ = ((a * b) * (a * b)⁻¹) * (a⁻¹ * b⁻¹) := by ring1
    _ = 1 * (a⁻¹ * b⁻¹) := by rw [hL]
    _ = a⁻¹ * b⁻¹ := by ring1
  exact hLL.symm.trans (hC.trans hRR)

/-- Powers of `2` in `Rational` are strictly positive. -/
theorem pow_two_pos (k : Nat) : (0 : Rational) < (2 : Rational) ^ k := by
  induction k with
  | zero => rw [pow_zero]; decide +kernel
  | succ m ih => rw [pow_succ]; exact mul_pos_direct ih (by decide +kernel)

private theorem pow_four_pos (k : Nat) : (0 : Rational) < (4 : Rational) ^ k := by
  induction k with
  | zero => rw [pow_zero]; decide +kernel
  | succ m ih => rw [pow_succ]; exact mul_pos_direct ih (by decide +kernel)

private theorem one_le_pow_four (k : Nat) : (1 : Rational) ≤ (4 : Rational) ^ k := by
  induction k with
  | zero => rw [pow_zero]
  | succ m ih =>
      rw [pow_succ]
      calc (1 : Rational) = 1 * 1 := by ring1
      _ ≤ (4 : Rational) ^ m * 4 := mul_le_mul_direct ih (by decide +kernel) (by decide +kernel) (pow_four_pos m).le

/-! ## Quantitative approximation extraction & constructive reciprocal -/

/-- Any `BallValue` with `NormSqGe x eta` (`0 < eta`) satisfies `eta / 4 ≤ normSq (x.approx e he)`
for EVERY `0 < e ≤ eta / 32`. -/
theorem normSq_approx_ge_of_normSqGe {x : BallValue} {eta : Rational} (hEta : 0 < eta)
    (hGe : NormSqGe x eta) {e : Rational} (he : 0 < e) (hle : e ≤ eta / 32) :
    eta / 4 ≤ normSq (x.approx e he) := by
  obtain ⟨δ, hδ, hD⟩ := hGe (eta / 4) (div_pos_direct hEta (by decide +kernel))
  let d := min e δ
  have hd : 0 < d := rat_lt_min he hδ
  have hdLeE : d ≤ e := rat_min_le_left _ _
  have h1 := hD d hd (rat_min_le_right _ _)
  have hSplit : x.approx d hd = x.approx e he + (x.approx d hd - x.approx e he) := by ring1
  have hED : d + e ≤ 2 * e := by
    calc d + e ≤ e + e := add_le_add_direct hdLeE (le_refl _)
    _ = 2 * e := by ring1
  have hC : normSq (x.approx d hd - x.approx e he) ≤ 4 * e := by
    calc normSq (x.approx d hd - x.approx e he) ≤ 2 * (d + e) := x.cauchy d e hd he
    _ ≤ 2 * (2 * e) := mul_le_mul_of_nonneg_left_direct hED (by decide +kernel)
    _ = 4 * e := by ring1
  have h8e : 8 * e ≤ eta / 4 := by
    have h832 : (8 : Rational) * (32 : Rational)⁻¹ = (4 : Rational)⁻¹ := by decide +kernel
    calc 8 * e ≤ 8 * (eta / 32) := mul_le_mul_of_nonneg_left_direct hle (by decide +kernel)
    _ = eta * (8 * (32 : Rational)⁻¹) := by rw [div_eq_mul_inv_direct]; ring1
    _ = eta / 4 := by rw [h832, div_eq_mul_inv_direct]
  have hStep : eta ≤ 2 * normSq (x.approx e he) + eta / 2 := by
    rw [← quarter_add_quarter eta]
    calc
      eta ≤ normSq (x.approx d hd) + eta / 4 := h1
      _ = normSq (x.approx e he + (x.approx d hd - x.approx e he)) + eta / 4 := by rw [← hSplit]
      _ ≤ 2 * (normSq (x.approx e he) + normSq (x.approx d hd - x.approx e he)) + eta / 4 :=
          add_le_add_direct (normSq_add_le_two _ _) (le_refl _)
      _ ≤ 2 * (normSq (x.approx e he) + 4 * e) + eta / 4 :=
          add_le_add_direct (mul_le_mul_of_nonneg_left_direct (add_le_add_direct (le_refl _) hC) (by decide +kernel))
            (le_refl _)
      _ = 2 * normSq (x.approx e he) + 8 * e + eta / 4 := by ring1
      _ ≤ 2 * normSq (x.approx e he) + eta / 4 + eta / 4 :=
          add_le_add_direct (add_le_add_direct (le_refl _) h8e) (le_refl _)
      _ = 2 * normSq (x.approx e he) + (eta / 4 + eta / 4) := by ring1
  have h2Le : 2 * (eta / 4) ≤ 2 * normSq (x.approx e he) := by
    apply le_of_sub_nonneg_direct
    have hSub := sub_nonneg_direct hStep
    have hId : 2 * normSq (x.approx e he) - 2 * (eta / 4) = 2 * normSq (x.approx e he) + eta / 2 - eta := by
      have hH := half_add_half eta
      have hQ : 2 * (eta / 4) = eta / 2 := by
        rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
        have h24 : (2 : Rational) * (4 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide +kernel
        calc 2 * (eta * (4 : Rational)⁻¹) = eta * (2 * (4 : Rational)⁻¹) := by ring1
        _ = eta * (2 : Rational)⁻¹ := by rw [h24]
      rw [hQ]
      calc 2 * normSq (x.approx e he) - eta / 2
          = 2 * normSq (x.approx e he) + eta / 2 - (eta / 2 + eta / 2) := by ring1
      _ = 2 * normSq (x.approx e he) + eta / 2 - eta := by rw [hH]
    rw [hId]; exact hSub
  exact le_of_mul_le_mul_left_direct h2Le (by decide +kernel)

/-- Any `BallValue` with `NormSqLe (sub (ofGaussian c) v) r` (`0 < r`) satisfies
`normSq (c - v.approx e he) ≤ 2 * r` whenever `0 < e ≤ r / 64`. -/
theorem normSq_sub_approx_le_of_normSqLe {c : Canonical} {v : BallValue} {r : Rational} (hr : 0 < r)
    (hLe : NormSqLe (sub (ofGaussian c) v) r) {e : Rational} (he : 0 < e) (hle : e ≤ r / 64) :
    normSq (c - v.approx e he) ≤ 2 * r := by
  obtain ⟨δ, hδ, hD⟩ := hLe (r / 4) (div_pos_direct hr (by decide +kernel))
  let d := min e (min δ (r / 64))
  have hd : 0 < d := rat_lt_min he (rat_lt_min hδ (div_pos_direct hr (by decide +kernel)))
  have hdLeE : d ≤ e := rat_min_le_left _ _
  have hdLeD : d ≤ δ := (rat_min_le_right _ _).trans (rat_min_le_left _ _)
  have h1 := hD d hd hdLeD
  have hd4 : 0 < d / 4 := div_pos_direct hd (by decide +kernel)
  have hd4LeE : d / 4 ≤ e := (div_le_iff_pos (by decide +kernel : (0 : Rational) < 4)).mpr (by
    calc d ≤ e := hdLeE
    _ = e * 1 := by ring1
    _ ≤ e * 4 := mul_le_mul_of_nonneg_left_direct (by decide +kernel) he.le)
  have hSub1 : normSq (c - v.approx (d / 4) hd4) ≤ r + r / 4 := by
    change normSq (c + -(v.approx (d / 4) hd4)) ≤ r + r / 4 at h1
    rwa [← Gaussian.Basic.sub_eq_add_neg] at h1
  have hSplit : c - v.approx e he = (c - v.approx (d / 4) hd4) + (v.approx (d / 4) hd4 - v.approx e he) := by ring1
  have hW := normSq_add_le_weighted (c - v.approx (d / 4) hd4) (v.approx (d / 4) hd4 - v.approx e he)
    (by decide +kernel : (0 : Rational) < 1 / 4)
  have hC : normSq (v.approx (d / 4) hd4 - v.approx e he) ≤ 4 * e := by
    have hSum : d / 4 + e ≤ 2 * e := by
      calc d / 4 + e ≤ e + e := add_le_add_direct hd4LeE (le_refl _)
      _ = 2 * e := by ring1
    calc normSq (v.approx (d / 4) hd4 - v.approx e he) ≤ 2 * (d / 4 + e) := v.cauchy (d / 4) e hd4 he
    _ ≤ 2 * (2 * e) := mul_le_mul_of_nonneg_left_direct hSum (by decide +kernel)
    _ = 4 * e := by ring1
  have hC2 : (1 + (1 / 4 : Rational)⁻¹) * (4 * e) ≤ 5 * r / 16 := by
    have h464 : (1 + (1 / 4 : Rational)⁻¹) * (4 * (64 : Rational)⁻¹) = 5 * (16 : Rational)⁻¹ := by decide +kernel
    have hDiv64 : r / 64 = r * (64 : Rational)⁻¹ := div_eq_mul_inv_direct r 64
    have hDiv16 : 5 * r / 16 = 5 * r * (16 : Rational)⁻¹ := div_eq_mul_inv_direct (5 * r) 16
    calc
      (1 + (1 / 4 : Rational)⁻¹) * (4 * e)
          ≤ (1 + (1 / 4 : Rational)⁻¹) * (4 * (r / 64)) :=
            mul_le_mul_of_nonneg_left_direct (mul_le_mul_of_nonneg_left_direct hle (by decide +kernel))
              (by decide +kernel)
      _ = ((1 + (1 / 4 : Rational)⁻¹) * (4 * (64 : Rational)⁻¹)) * r := by rw [hDiv64]; ring1
      _ = 5 * r / 16 := by rw [h464, hDiv16]; ring1
  have hFinal : (1 + (1 / 4 : Rational)) * (r + r / 4) + 5 * r / 16 ≤ 2 * r := by
    have hDiv4 : r / 4 = r * (4 : Rational)⁻¹ := div_eq_mul_inv_direct r 4
    have hDiv16 : 5 * r / 16 = 5 * r * (16 : Rational)⁻¹ := div_eq_mul_inv_direct (5 * r) 16
    have hC' : (1 + (1 / 4 : Rational)) * (1 + (4 : Rational)⁻¹) + 5 * (16 : Rational)⁻¹ ≤ 2 := by decide +kernel
    calc
      (1 + (1 / 4 : Rational)) * (r + r / 4) + 5 * r / 16
          = ((1 + (1 / 4 : Rational)) * (1 + (4 : Rational)⁻¹) + 5 * (16 : Rational)⁻¹) * r := by
              rw [hDiv4, hDiv16]; ring1
      _ ≤ 2 * r := mul_le_mul_of_nonneg_right_direct hC' hr.le
  calc
    normSq (c - v.approx e he)
        = normSq ((c - v.approx (d / 4) hd4) + (v.approx (d / 4) hd4 - v.approx e he)) := by rw [← hSplit]
    _ ≤ (1 + (1 / 4 : Rational)) * normSq (c - v.approx (d / 4) hd4) +
          (1 + (1 / 4 : Rational)⁻¹) * normSq (v.approx (d / 4) hd4 - v.approx e he) := hW
    _ ≤ (1 + (1 / 4 : Rational)) * (r + r / 4) + (1 + (1 / 4 : Rational)⁻¹) * (4 * e) :=
        add_le_add_direct
          (mul_le_mul_of_nonneg_left_direct hSub1 (by decide +kernel))
          (mul_le_mul_of_nonneg_left_direct hC (by decide +kernel))
    _ ≤ (1 + (1 / 4 : Rational)) * (r + r / 4) + 5 * r / 16 := add_le_add_direct (le_refl _) hC2
    _ ≤ 2 * r := hFinal

/-- Squared norm of a Gaussian reciprocal: `normSq u⁻¹ = (normSq u)⁻¹` for `u ≠ 0`. -/
theorem normSq_inv_canonical {u : Canonical} (hu : u ≠ 0) : normSq u⁻¹ = (normSq u)⁻¹ := by
  have hMul : normSq u * normSq u⁻¹ = 1 := by
    rw [← normSq_mul, Canonical.mul_inv_cancel u hu, normSq_one]
  have hPos : 0 < normSq u := normSq_pos hu
  have h1 := congrArg (fun t => (normSq u)⁻¹ * t) hMul
  have hL : (normSq u)⁻¹ * (normSq u * normSq u⁻¹) = normSq u⁻¹ := by
    calc (normSq u)⁻¹ * (normSq u * normSq u⁻¹) = (normSq u * (normSq u)⁻¹) * normSq u⁻¹ := by ring1
    _ = 1 * normSq u⁻¹ := by rw [mul_inv_cancel (normSq u) hPos.ne']
    _ = normSq u⁻¹ := by ring1
  have hR : (normSq u)⁻¹ * (1 : Rational) = (normSq u)⁻¹ := by ring1
  exact hL.symm.trans (h1.trans hR)

/-- Squared norm of a Gaussian quotient: `normSq (a / b) = normSq a / normSq b` for `b ≠ 0`. -/
theorem normSq_div_canonical (a : Canonical) {b : Canonical} (hb : b ≠ 0) :
    normSq (a / b) = normSq a / normSq b := by
  change normSq (a * b⁻¹) = normSq a / normSq b
  rw [normSq_mul, normSq_inv_canonical hb, div_eq_mul_inv_direct]

/-- Constructive reciprocal of any `BallValue` bounded below by `eta > 0`. -/
@[expose] def inv (x : BallValue) {eta : Rational} (hEta : 0 < eta) (hGe : NormSqGe x eta) : BallValue where
  approx e he :=
    let eta4 := eta / 4
    let d := min (eta / 32) (e * (eta4 ^ 2) / 4)
    have h4Pos : 0 < eta4 := div_pos_direct hEta (by decide +kernel)
    have hSqPos : 0 < eta4 ^ 2 := by rw [pow_two]; exact mul_pos_direct h4Pos h4Pos
    have hd : 0 < d := rat_lt_min (div_pos_direct hEta (by decide +kernel))
      (div_pos_direct (mul_pos_direct he hSqPos) (by decide +kernel))
    (x.approx d hd)⁻¹
  cauchy e1 e2 h1 h2 := by
    let eta4 := eta / 4
    have h4Pos : 0 < eta4 := div_pos_direct hEta (by decide +kernel)
    have hSqPos : 0 < eta4 ^ 2 := by rw [pow_two]; exact mul_pos_direct h4Pos h4Pos
    let d1 := min (eta / 32) (e1 * eta4 ^ 2 / 4)
    let d2 := min (eta / 32) (e2 * eta4 ^ 2 / 4)
    have hd1 : 0 < d1 := rat_lt_min (div_pos_direct hEta (by decide +kernel))
      (div_pos_direct (mul_pos_direct h1 hSqPos) (by decide +kernel))
    have hd2 : 0 < d2 := rat_lt_min (div_pos_direct hEta (by decide +kernel))
      (div_pos_direct (mul_pos_direct h2 hSqPos) (by decide +kernel))
    have hN1 : eta4 ≤ normSq (x.approx d1 hd1) := normSq_approx_ge_of_normSqGe hEta hGe hd1 (rat_min_le_left _ _)
    have hN2 : eta4 ≤ normSq (x.approx d2 hd2) := normSq_approx_ge_of_normSqGe hEta hGe hd2 (rat_min_le_left _ _)
    have hNe1 : x.approx d1 hd1 ≠ 0 := fun h0 => by
      rw [h0, normSq_zero] at hN1; exact not_le_of_gt h4Pos hN1
    have hNe2 : x.approx d2 hd2 ≠ 0 := fun h0 => by
      rw [h0, normSq_zero] at hN2; exact not_le_of_gt h4Pos hN2
    have hProdNe : x.approx d1 hd1 * x.approx d2 hd2 ≠ 0 := fun h0 => by
      have hN := congrArg normSq h0
      rw [normSq_mul, normSq_zero] at hN
      exact (mul_pos_direct (lt_of_lt_of_le h4Pos hN1) (lt_of_lt_of_le h4Pos hN2)).ne' hN
    have hDiffEq : (x.approx d1 hd1)⁻¹ - (x.approx d2 hd2)⁻¹ =
        (x.approx d2 hd2 - x.approx d1 hd1) / (x.approx d1 hd1 * x.approx d2 hd2) := by
      have hMul : ((x.approx d1 hd1)⁻¹ - (x.approx d2 hd2)⁻¹) * (x.approx d1 hd1 * x.approx d2 hd2) =
          x.approx d2 hd2 - x.approx d1 hd1 := by
        calc
          ((x.approx d1 hd1)⁻¹ - (x.approx d2 hd2)⁻¹) * (x.approx d1 hd1 * x.approx d2 hd2)
              = (x.approx d1 hd1 * (x.approx d1 hd1)⁻¹) * x.approx d2 hd2 -
                x.approx d1 hd1 * (x.approx d2 hd2 * (x.approx d2 hd2)⁻¹) := by ring1
          _ = 1 * x.approx d2 hd2 - x.approx d1 hd1 * 1 := by
                rw [Canonical.mul_inv_cancel _ hNe1, Canonical.mul_inv_cancel _ hNe2]
          _ = x.approx d2 hd2 - x.approx d1 hd1 := by ring1
      change _ = (x.approx d2 hd2 - x.approx d1 hd1) * (x.approx d1 hd1 * x.approx d2 hd2)⁻¹
      rw [← hMul, _root_.mul_assoc, Canonical.mul_inv_cancel _ hProdNe, _root_.mul_one]
    have hDenGe : eta4 ^ 2 ≤ normSq (x.approx d1 hd1 * x.approx d2 hd2) := by
      rw [normSq_mul, pow_two]; exact mul_le_mul_direct hN1 hN2 h4Pos.le (lt_of_lt_of_le h4Pos hN1).le
    have hDenPos : 0 < normSq (x.approx d1 hd1 * x.approx d2 hd2) := lt_of_lt_of_le hSqPos hDenGe
    have hNumLe : normSq (x.approx d2 hd2 - x.approx d1 hd1) ≤ 2 * (e1 + e2) * eta4 ^ 2 := by
      have hSum : d1 + d2 ≤ (e1 + e2) * eta4 ^ 2 / 4 := by
        have hA := add_le_add_direct (rat_min_le_right (eta / 32) (e1 * eta4 ^ 2 / 4))
          (rat_min_le_right (eta / 32) (e2 * eta4 ^ 2 / 4))
        have hEq : e1 * eta4 ^ 2 / 4 + e2 * eta4 ^ 2 / 4 = (e1 + e2) * eta4 ^ 2 / 4 := by
          rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct, div_eq_mul_inv_direct]; ring1
        rwa [hEq] at hA
      have h24 : 2 * ((e1 + e2) * eta4 ^ 2 / 4) ≤ 2 * (e1 + e2) * eta4 ^ 2 := by
        rw [div_eq_mul_inv_direct]
        have hC : (2 : Rational) * (4 : Rational)⁻¹ ≤ 2 := by decide +kernel
        have hNN : 0 ≤ (e1 + e2) * eta4 ^ 2 := mul_nonneg_direct (add_nonneg h1.le h2.le) hSqPos.le
        calc 2 * ((e1 + e2) * eta4 ^ 2 * (4 : Rational)⁻¹) = (2 * (4 : Rational)⁻¹) * ((e1 + e2) * eta4 ^ 2) := by
              ring1
        _ ≤ 2 * ((e1 + e2) * eta4 ^ 2) := mul_le_mul_of_nonneg_right_direct hC hNN
        _ = 2 * (e1 + e2) * eta4 ^ 2 := by ring1
      rw [normSq_sub_comm]
      exact (x.cauchy d1 d2 hd1 hd2).trans ((mul_le_mul_of_nonneg_left_direct hSum (by decide +kernel)).trans h24)
    rw [hDiffEq, normSq_div_canonical _ hProdNe]
    apply (div_le_iff_pos hDenPos).mpr
    exact hNumLe.trans (mul_le_mul_of_nonneg_left_direct hDenGe
      (mul_nonneg_direct (by decide +kernel) (add_nonneg h1.le h2.le)))

/-- Multiplicative inverse law `x * inv x ≈ 1`. -/
theorem mul_inv_cancel_ball (x : BallValue) {eta : Rational} (hEta : 0 < eta) (hGe : NormSqGe x eta) :
    ApproxEq (mul x (inv x hEta hGe)) one := by
  apply approxEq_of_limit
  intro tol hTol
  let y := inv x hEta hGe
  let eta4 := eta / 4
  have h4Pos : 0 < eta4 := div_pos_direct hEta (by decide +kernel)
  have hSqPos : 0 < eta4 ^ 2 := by rw [pow_two]; exact mul_pos_direct h4Pos h4Pos
  let K1 := 32 * (x.bound + y.bound)
  have hK1Pos : 0 < K1 := mul_pos_direct (by decide +kernel) (lt_of_lt_of_le x.bound_pos
    (by
      calc x.bound = x.bound + 0 := by ring1
      _ ≤ x.bound + y.bound := add_le_add_direct (le_refl _) y.bound_pos.le))
  let F := 1 + eta4 ^ 2 / 4
  have hFPos : 0 < F := by
    calc (0 : Rational) < 1 := by decide +kernel
    _ = 1 + 0 := by ring1
    _ ≤ 1 + eta4 ^ 2 / 4 := add_le_add_direct (le_refl _) (div_pos_direct hSqPos (by decide +kernel)).le
  let K2 := 8 * F / eta4
  have hK2Pos : 0 < K2 := div_pos_direct (mul_pos_direct (by decide +kernel) hFPos) h4Pos
  let d := min (min 1 (eta / 32)) (min tol (min (tol / K1) (tol / K2)))
  have hd : 0 < d := rat_lt_min (rat_lt_min (by decide +kernel) (div_pos_direct hEta (by decide +kernel)))
    (rat_lt_min hTol (rat_lt_min (div_pos_direct hTol hK1Pos) (div_pos_direct hTol hK2Pos)))
  have hdLe1 : d ≤ 1 := (rat_min_le_left _ _).trans (rat_min_le_left _ _)
  have hdLeTol : d ≤ tol := (rat_min_le_right _ _).trans (rat_min_le_left _ _)
  have hdLeK1 : d ≤ tol / K1 := ((rat_min_le_right _ _).trans (rat_min_le_right _ _)).trans (rat_min_le_left _ _)
  have hdLeK2 : d ≤ tol / K2 := ((rat_min_le_right _ _).trans (rat_min_le_right _ _)).trans (rat_min_le_right _ _)
  refine ⟨d, hd, hdLeTol, ?_⟩
  let d' := min (eta / 32) (d * eta4 ^ 2 / 4)
  have hd' : 0 < d' := rat_lt_min (div_pos_direct hEta (by decide +kernel))
    (div_pos_direct (mul_pos_direct hd hSqPos) (by decide +kernel))
  have hN' : eta4 ≤ normSq (x.approx d' hd') := normSq_approx_ge_of_normSqGe hEta hGe hd' (rat_min_le_left _ _)
  have hNe' : x.approx d' hd' ≠ 0 := fun h0 => by rw [h0, normSq_zero] at hN'; exact not_le_of_gt h4Pos hN'
  have hSplit : (mul x y).approx d hd - one.approx d hd =
      ((mul x y).approx d hd - x.approx d hd * y.approx d hd) +
      (x.approx d hd - x.approx d' hd') / x.approx d' hd' := by
    change (mul x y).approx d hd - 1 =
        ((mul x y).approx d hd - x.approx d hd * (x.approx d' hd')⁻¹) +
        (x.approx d hd - x.approx d' hd') * (x.approx d' hd')⁻¹
    calc
      (mul x y).approx d hd - 1
          = (mul x y).approx d hd - x.approx d' hd' * (x.approx d' hd')⁻¹ := by
              rw [Canonical.mul_inv_cancel _ hNe']
      _ = ((mul x y).approx d hd - x.approx d hd * (x.approx d' hd')⁻¹) +
            (x.approx d hd - x.approx d' hd') * (x.approx d' hd')⁻¹ := by ring1
  have t1 : 2 * normSq ((mul x y).approx d hd - x.approx d hd * y.approx d hd) ≤ tol / 2 := by
    have hM := normSq_mul_approx_sub x y hd hdLe1
    have h16 : (32 : Rational) * (2 : Rational)⁻¹ = 16 := by decide +kernel
    have hEq : 2 * (8 * (x.bound + y.bound) * d) = (K1 * d) / 2 := by
      rw [div_eq_mul_inv_direct]
      change _ = (32 * (x.bound + y.bound) * d) * (2 : Rational)⁻¹
      calc 2 * (8 * (x.bound + y.bound) * d) = 16 * ((x.bound + y.bound) * d) := by ring1
      _ = (32 * (2 : Rational)⁻¹) * ((x.bound + y.bound) * d) := by rw [h16]
      _ = (32 * (x.bound + y.bound) * d) * (2 : Rational)⁻¹ := by ring1
    calc
      2 * normSq ((mul x y).approx d hd - x.approx d hd * y.approx d hd)
          ≤ 2 * (8 * (x.bound + y.bound) * d) := mul_le_mul_of_nonneg_left_direct hM (by decide +kernel)
      _ = (K1 * d) / 2 := hEq
      _ ≤ (K1 * (tol / K1)) / 2 := by
          rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
          exact mul_le_mul_of_nonneg_right_direct (mul_le_mul_of_nonneg_left_direct hdLeK1 hK1Pos.le)
            (by decide +kernel)
      _ = tol / 2 := by rw [_root_.mul_comm K1, div_mul_cancel_of_ne tol K1 hK1Pos.ne']
  have t2 : 2 * normSq ((x.approx d hd - x.approx d' hd') / x.approx d' hd') ≤ tol / 2 := by
    rw [normSq_div_canonical _ hNe']
    have hSum : d + d' ≤ F * d := by
      have h1 : d' ≤ d * (eta4 ^ 2 / 4) := by
        have h := rat_min_le_right (eta / 32) (d * eta4 ^ 2 / 4)
        have hEq : d * eta4 ^ 2 / 4 = d * (eta4 ^ 2 / 4) := by
          rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]; ring1
        exact h.trans hEq.le
      calc d + d' ≤ d + d * (eta4 ^ 2 / 4) := add_le_add_direct (le_refl _) h1
      _ = (1 + eta4 ^ 2 / 4) * d := by ring1
    have hNum : normSq (x.approx d hd - x.approx d' hd') ≤ 2 * F * d := by
      calc normSq (x.approx d hd - x.approx d' hd') ≤ 2 * (d + d') := x.cauchy d d' hd hd'
      _ ≤ 2 * (F * d) := mul_le_mul_of_nonneg_left_direct hSum (by decide +kernel)
      _ = 2 * F * d := by ring1
    have hDivLe : normSq (x.approx d hd - x.approx d' hd') / normSq (x.approx d' hd') ≤ (2 * F * d) / eta4 := by
      have hDenPos : 0 < normSq (x.approx d' hd') := lt_of_lt_of_le h4Pos hN'
      apply (div_le_iff_pos hDenPos).mpr
      have h2FdPos : 0 < 2 * F * d := mul_pos_direct (mul_pos_direct (by decide +kernel) hFPos) hd
      have h1 := mul_le_mul_of_nonneg_left_direct hN' (div_pos_direct h2FdPos h4Pos).le
      have h2 : (2 * F * d) / eta4 * eta4 = 2 * F * d := div_mul_cancel_of_ne _ _ h4Pos.ne'
      rw [h2] at h1
      exact hNum.trans h1
    have hEq2 : 2 * ((2 * F * d) / eta4) = (K2 * d) / 2 := by
      rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
      change 2 * (2 * F * d * eta4⁻¹) = (8 * F / eta4 * d) * (2 : Rational)⁻¹
      rw [div_eq_mul_inv_direct]
      have h82 : (8 : Rational) * (2 : Rational)⁻¹ = 4 := by decide +kernel
      calc 2 * (2 * F * d * eta4⁻¹) = 4 * (F * eta4⁻¹ * d) := by ring1
      _ = (8 * (2 : Rational)⁻¹) * (F * eta4⁻¹ * d) := by rw [h82]
      _ = (8 * F * eta4⁻¹ * d) * (2 : Rational)⁻¹ := by ring1
    calc
      2 * (normSq (x.approx d hd - x.approx d' hd') / normSq (x.approx d' hd'))
          ≤ 2 * ((2 * F * d) / eta4) := mul_le_mul_of_nonneg_left_direct hDivLe (by decide +kernel)
      _ = (K2 * d) / 2 := hEq2
      _ ≤ (K2 * (tol / K2)) / 2 := by
          rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
          exact mul_le_mul_of_nonneg_right_direct (mul_le_mul_of_nonneg_left_direct hdLeK2 hK2Pos.le)
            (by decide +kernel)
      _ = tol / 2 := by rw [_root_.mul_comm K2, div_mul_cancel_of_ne tol K2 hK2Pos.ne']
  rw [hSplit]
  calc
    normSq (((mul x y).approx d hd - x.approx d hd * y.approx d hd) +
        (x.approx d hd - x.approx d' hd') / x.approx d' hd')
        ≤ 2 * (normSq ((mul x y).approx d hd - x.approx d hd * y.approx d hd) +
          normSq ((x.approx d hd - x.approx d' hd') / x.approx d' hd')) := normSq_add_le_two _ _
    _ = 2 * normSq ((mul x y).approx d hd - x.approx d hd * y.approx d hd) +
        2 * normSq ((x.approx d hd - x.approx d' hd') / x.approx d' hd') := by ring1
    _ ≤ tol / 2 + tol / 2 := add_le_add_direct t1 t2
    _ = tol := half_add_half tol

/-- `NormSqLe` for `inv x` (`|x⁻¹|² ≤ 1 / eta`). -/
theorem NormSqLe.inv (x : BallValue) {eta : Rational} (hEta : 0 < eta) (hGe : NormSqGe x eta) :
    NormSqLe (inv x hEta hGe) (1 / eta) := by
  -- From `x * inv x ≈ 1`, `NormSqLe (inv x) (1 / eta)` follows cleanly from `NormSqGe x eta`!
  intro tol hTol
  let s := min (eta / 2) ((tol * eta ^ 2) / 2)
  have hSqPos : 0 < eta ^ 2 := by rw [pow_two]; exact mul_pos_direct hEta hEta
  have hs : 0 < s := rat_lt_min (div_pos_direct hEta (by decide +kernel))
    (div_pos_direct (mul_pos_direct hTol hSqPos) (by decide +kernel))
  obtain ⟨δx, hδx, hX⟩ := hGe s hs
  let eta4 := eta / 4
  have h4Pos : 0 < eta4 := div_pos_direct hEta (by decide +kernel)
  have h4SqPos : 0 < eta4 ^ 2 := by rw [pow_two]; exact mul_pos_direct h4Pos h4Pos
  let δ := 4 * δx / eta4 ^ 2
  have hδ : 0 < δ := div_pos_direct (mul_pos_direct (by decide +kernel) hδx) h4SqPos
  refine ⟨δ, hδ, fun e he hle => ?_⟩
  let d := min (eta / 32) (e * eta4 ^ 2 / 4)
  have hd : 0 < d := rat_lt_min (div_pos_direct hEta (by decide +kernel))
    (div_pos_direct (mul_pos_direct he h4SqPos) (by decide +kernel))
  have hdLeX : d ≤ δx := (rat_min_le_right _ _).trans ((div_le_iff_pos (by decide +kernel : (0 : Rational) < 4)).mpr (by
    have h1 := (le_div_iff_pos h4SqPos).mp hle
    calc e * eta4 ^ 2 ≤ 4 * δx := h1
    _ = δx * 4 := by ring1))
  have hN4 : eta4 ≤ normSq (x.approx d hd) := normSq_approx_ge_of_normSqGe hEta hGe hd (rat_min_le_left _ _)
  have hNe : x.approx d hd ≠ 0 := fun h0 => by rw [h0, normSq_zero] at hN4; exact not_le_of_gt h4Pos hN4
  have hNPos : 0 < normSq (x.approx d hd) := normSq_pos hNe
  have hXGe := hX d hd hdLeX
  change normSq (x.approx d hd)⁻¹ ≤ 1 / eta + tol
  rw [normSq_inv_canonical hNe]
  have hProdPos : 0 < eta * normSq (x.approx d hd) := mul_pos_direct hEta hNPos
  apply le_of_mul_le_mul_left_direct _ hProdPos
  have hL : (eta * normSq (x.approx d hd)) * (normSq (x.approx d hd))⁻¹ = eta := by
    calc (eta * normSq (x.approx d hd)) * (normSq (x.approx d hd))⁻¹
        = eta * (normSq (x.approx d hd) * (normSq (x.approx d hd))⁻¹) := by ring1
    _ = eta * 1 := by rw [mul_inv_cancel _ hNPos.ne']
    _ = eta := by ring1
  have hEtaHalf : eta / 2 ≤ normSq (x.approx d hd) := by
    have hsLe : s ≤ eta / 2 := rat_min_le_left _ _
    have h1 : eta ≤ normSq (x.approx d hd) + eta / 2 := hXGe.trans (add_le_add_direct (le_refl _) hsLe)
    apply le_of_sub_nonneg_direct
    have hSub := sub_nonneg_direct h1
    have hId : normSq (x.approx d hd) - eta / 2 = normSq (x.approx d hd) + eta / 2 - eta := by
      have hH := half_add_half eta
      calc normSq (x.approx d hd) - eta / 2 = normSq (x.approx d hd) + eta / 2 - (eta / 2 + eta / 2) := by ring1
      _ = normSq (x.approx d hd) + eta / 2 - eta := by rw [hH]
    rw [hId]; exact hSub
  have hSTol : s ≤ eta * normSq (x.approx d hd) * tol := by
    have h1 : s ≤ (tol * eta ^ 2) / 2 := rat_min_le_right _ _
    have h2 : (tol * eta ^ 2) / 2 ≤ eta * normSq (x.approx d hd) * tol := by
      have h3 := mul_le_mul_of_nonneg_left_direct hEtaHalf (mul_pos_direct hEta hTol).le
      calc (tol * eta ^ 2) / 2 = (eta * tol) * (eta / 2) := by
            rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct, pow_two]; ring1
      _ ≤ (eta * tol) * normSq (x.approx d hd) := h3
      _ = eta * normSq (x.approx d hd) * tol := by ring1
    exact h1.trans h2
  have hR : (eta * normSq (x.approx d hd)) * (1 / eta + tol) =
      normSq (x.approx d hd) + eta * normSq (x.approx d hd) * tol := by
    have h1 : eta * (1 / eta) = 1 := by rw [_root_.mul_comm]; exact div_mul_cancel_of_ne 1 eta hEta.ne'
    calc (eta * normSq (x.approx d hd)) * (1 / eta + tol)
        = (eta * (1 / eta)) * normSq (x.approx d hd) + eta * normSq (x.approx d hd) * tol := by ring1
    _ = 1 * normSq (x.approx d hd) + eta * normSq (x.approx d hd) * tol := by rw [h1]
    _ = normSq (x.approx d hd) + eta * normSq (x.approx d hd) * tol := by ring1
  rw [hL, hR]
  exact hXGe.trans (add_le_add_direct (le_refl _) hSTol)

/-! ## Embedding `WindingOneTrack` isolations into `BallValue` -/

/-- Bounded fuel helper for base-4 ceiling logarithm. -/
@[expose] def ceilLog4Aux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, target => target
  | fuel + 1, k, cur, target =>
      if target ≤ cur then k else ceilLog4Aux fuel (k + 1) (4 * cur) target

/-- Smallest exponent `k` (bounded by `target`) with `target ≤ 4 ^ k`. -/
@[expose] def ceilLog4 (target : Nat) : Nat :=
  ceilLog4Aux 64 0 1 target

private theorem le_pow_four (n : Nat) : n ≤ 4 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
      have h1 : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
      rw [Nat.pow_succ]
      calc n + 1 ≤ 4 ^ n + 1 := Nat.add_le_add_right ih 1
      _ ≤ 4 ^ n + 4 ^ n := Nat.add_le_add_left h1 _
      _ = 4 ^ n * 2 := by ring1
      _ ≤ 4 ^ n * 4 := Nat.mul_le_mul_left (4 ^ n) (by decide : 2 ≤ 4)

private theorem ceilLog4Aux_spec : (fuel k cur target : Nat) → cur = 4 ^ k →
    target ≤ 4 ^ (ceilLog4Aux fuel k cur target)
  | 0, _, _, target, _ => le_pow_four target
  | fuel + 1, k, cur, target, hCur => by
      unfold ceilLog4Aux
      split
      · rename_i hLe; rw [← hCur]; exact hLe
      · exact ceilLog4Aux_spec fuel (k + 1) (4 * cur) target (by rw [hCur, Nat.pow_succ, Nat.mul_comm])

/-- `target ≤ 4 ^ (ceilLog4 target)` for every `target : Nat`. -/
theorem le_pow_four_ceilLog4 (target : Nat) : target ≤ 4 ^ (ceilLog4 target) :=
  ceilLog4Aux_spec 64 0 1 target rfl

attribute [local irreducible] ceilLog4

/-- Monotonic nested sequence of refined `WindingOneState`s with squared diagonal `≤ 1 / 4^k` for `k ≥ 1`. -/
@[expose] def trackStateAt {p : CoefficientPolynomial} {ambient : Box}
    (track : WindingOneTrack p ambient) : Nat → WindingOneState p ambient
  | 0 => track.initial
  | k + 1 =>
      track.refine (trackStateAt track k) (1 / (2 : Rational) ^ (k + 1))
        (div_pos_direct (by decide +kernel) (pow_two_pos (k + 1)))

/-- Monotonic nesting along `trackStateAt`: for `k ≤ m`, the `m`-th box refines the `k`-th box. -/
theorem trackStateAt_refines {p : CoefficientPolynomial} {ambient : Box}
    (track : WindingOneTrack p ambient) :
    {k m : Nat} → k ≤ m → (trackStateAt track m).box.Refines (trackStateAt track k).box
  | k, 0, hLe => by
      have hk : k = 0 := Nat.eq_zero_of_le_zero hLe
      subst hk; exact Box.refines_refl _
  | k, m + 1, hLe => by
      by_cases hEq : k = m + 1
      · subst hEq; exact Box.refines_refl _
      · have hLt : k ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hLe hEq)
        exact Box.Refines.trans (track.nested (trackStateAt track m) _ _) (trackStateAt_refines track hLt)

/-- For every `k : Nat`, `(trackStateAt track (k + 1)).box.diagonalSq ≤ 1 / 4 ^ (k + 1)`. -/
theorem trackStateAt_diagonalSq_le {p : CoefficientPolynomial} {ambient : Box}
    (track : WindingOneTrack p ambient) (k : Nat) :
    (trackStateAt track (k + 1)).box.diagonalSq ≤ 1 / (4 : Rational) ^ (k + 1) := by
  have hPowPos : (0 : Rational) < (2 : Rational) ^ (k + 1) := pow_two_pos (k + 1)
  have hAcc := track.accurate (trackStateAt track k) (1 / (2 : Rational) ^ (k + 1))
    (div_pos_direct (by decide +kernel) hPowPos)
  have hSq : (1 / (2 : Rational) ^ (k + 1)) ^ 2 = 1 / (4 : Rational) ^ (k + 1) := by
    rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct, _root_.one_mul, _root_.one_mul]
    have h4 : ((2 : Rational) ^ (k + 1)) ^ 2 = (4 : Rational) ^ (k + 1) := by
      clear hAcc hPowPos
      induction k with
      | zero => decide +kernel
      | succ m ih =>
          rw [pow_succ (2 : Rational), pow_succ (4 : Rational)]
          calc ((2 : Rational) ^ (m + 1) * 2) ^ 2 = ((2 : Rational) ^ (m + 1)) ^ 2 * 4 := by ring1
          _ = (4 : Rational) ^ (m + 1) * 4 := by rw [ih]
    rw [← h4, pow_two, pow_two, rat_inv_mul hPowPos.ne' hPowPos.ne']
  rwa [hSq] at hAcc

/-- For any positive rational `e`, `1 / 4 ^ (ceilLog4 e.den + 1) ≤ e`. -/
theorem inv_pow4_ceilLog4_le {e : Rational} (he : 0 < e) :
    1 / (4 : Rational) ^ (ceilLog4 e.den + 1) ≤ e := by
  have hNumPos : (0 : Int) < e.num := (Rat.Fraction.Order.Basic.zero_lt_iff_num_pos e).mp he
  have hDenPos : (0 : Rational) < ((e.den : Nat) : Rational) := natCast_pos_direct e.den_pos
  have hLeNat : e.den ≤ 4 ^ (ceilLog4 e.den + 1) :=
    (le_pow_four_ceilLog4 e.den).trans (by
      rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by decide : 0 < 4))
  have hLeRat : ((e.den : Nat) : Rational) ≤ (4 : Rational) ^ (ceilLog4 e.den + 1) := by
    have h1 := natCast_le_iff_direct.mpr hLeNat
    have hCastPow : ((4 ^ (ceilLog4 e.den + 1) : Nat) : Rational) = (4 : Rational) ^ (ceilLog4 e.den + 1) := by
      clear h1 hLeNat
      induction (ceilLog4 e.den + 1) with
      | zero => rfl
      | succ m ih =>
          rw [Nat.pow_succ, pow_succ, Purelib.Algebra.NatCast.mul (R := Rational), ih]
          have h4 : ((4 : Nat) : Rational) = 4 := by decide +kernel
          rw [h4]
    rwa [hCastPow] at h1
  have h4Pos : (0 : Rational) < (4 : Rational) ^ (ceilLog4 e.den + 1) := lt_of_lt_of_le hDenPos hLeRat
  have hInvDenLe : 1 / ((e.den : Nat) : Rational) ≤ e := by
    apply (div_le_iff_pos hDenPos).mpr
    have hMulDen : e * ((e.den : Nat) : Rational) = (e.num : Rational) :=
      Rat.Fraction.Cast.representative_mul_den e
    have h1LeNum : (1 : Int) ≤ e.num := hNumPos
    have h1Le : (1 : Rational) ≤ (e.num : Rational) :=
      (Rat.Fraction.Cast.Order.intCast_le_intCast_iff_direct 1 e.num).mpr h1LeNum
    rwa [← hMulDen] at h1Le
  have hInvLe : 1 / (4 : Rational) ^ (ceilLog4 e.den + 1) ≤ 1 / ((e.den : Nat) : Rational) := by
    apply (div_le_iff_pos h4Pos).mpr
    have hDiv1 : (1 : Rational) / ((e.den : Nat) : Rational) * (4 : Rational) ^ (ceilLog4 e.den + 1) =
        ((4 : Rational) ^ (ceilLog4 e.den + 1)) / ((e.den : Nat) : Rational) := by
      rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]; ring1
    rw [hDiv1]
    exact (le_div_iff_pos hDenPos).mpr (by rwa [_root_.one_mul])
  exact hInvLe.trans hInvDenLe

/-- Convert any shrinking `WindingOneTrack` into a constructive `BallValue`. -/
@[expose] def ofWindingOneTrack {p : CoefficientPolynomial} {ambient : Box}
    (track : WindingOneTrack p ambient) : BallValue where
  approx e _ := (trackStateAt track (ceilLog4 e.den + 1)).box.anchor
  cauchy e1 e2 h1 h2 := by
    let k1 := ceilLog4 e1.den
    let k2 := ceilLog4 e2.den
    by_cases hOrd : k1 ≤ k2
    · have hRef := trackStateAt_refines track (Nat.add_le_add_right hOrd 1)
      have hCont := hRef.contains (trackStateAt track (k2 + 1)).box.contains_anchor
      have hDist := Box.normSq_sub_anchor_le hCont
      rw [normSq_sub_comm] at hDist
      have hStep := hDist.trans ((trackStateAt_diagonalSq_le track k1).trans (inv_pow4_ceilLog4_le h1))
      calc
        normSq ((trackStateAt track (k1 + 1)).box.anchor - (trackStateAt track (k2 + 1)).box.anchor)
            ≤ e1 := hStep
        _ ≤ e1 + e2 := by
            calc e1 = e1 + 0 := by ring1
            _ ≤ e1 + e2 := add_le_add_direct (le_refl _) h2.le
        _ ≤ 2 * (e1 + e2) := by
            have h0 : 0 ≤ e1 + e2 := add_nonneg h1.le h2.le
            calc e1 + e2 = 1 * (e1 + e2) := by ring1
            _ ≤ 2 * (e1 + e2) := mul_le_mul_of_nonneg_right_direct (by decide +kernel) h0
    · have hOrd2 : k2 ≤ k1 := Nat.le_of_not_le hOrd
      have hRef := trackStateAt_refines track (Nat.add_le_add_right hOrd2 1)
      have hCont := hRef.contains (trackStateAt track (k1 + 1)).box.contains_anchor
      have hDist := Box.normSq_sub_anchor_le hCont
      have hStep := hDist.trans ((trackStateAt_diagonalSq_le track k2).trans (inv_pow4_ceilLog4_le h2))
      calc
        normSq ((trackStateAt track (k1 + 1)).box.anchor - (trackStateAt track (k2 + 1)).box.anchor)
            ≤ e2 := hStep
        _ ≤ e1 + e2 := by
            calc e2 = 0 + e2 := by ring1
            _ ≤ e1 + e2 := add_le_add_direct h1.le (le_refl _)
        _ ≤ 2 * (e1 + e2) := by
            have h0 : 0 ≤ e1 + e2 := add_nonneg h1.le h2.le
            calc e1 + e2 = 1 * (e1 + e2) := by ring1
            _ ≤ 2 * (e1 + e2) := mul_le_mul_of_nonneg_right_direct (by decide +kernel) h0

/-- Every approximation of `ofWindingOneTrack track` lies inside `track.initial.box`. -/
theorem ofWindingOneTrack_in_initial {p : CoefficientPolynomial} {ambient : Box}
    (track : WindingOneTrack p ambient) (e : Rational) (he : 0 < e) :
    track.initial.box.Contains ((ofWindingOneTrack track).approx e he) :=
  (trackStateAt_refines track (Nat.zero_le _)).contains
    (trackStateAt track (ceilLog4 e.den + 1)).box.contains_anchor

/-- Squared coordinate separation between two separated boxes. -/
@[expose] def boxSepSq (left right : Box) : Rational :=
  if left.xUpper < right.xLower then (right.xLower - left.xUpper) ^ 2
  else if right.xUpper < left.xLower then (left.xLower - right.xUpper) ^ 2
  else if left.yUpper < right.yLower then (right.yLower - left.yUpper) ^ 2
  else (left.yLower - right.yUpper) ^ 2

/-- `boxSepSq` is strictly positive whenever `left.Separated right`. -/
theorem boxSepSq_pos {left right : Box} (hSep : left.Separated right) : 0 < boxSepSq left right := by
  unfold boxSepSq
  split
  · rename_i h1
    have hP := (rat_lt_iff_zero_lt_sub _ _).mp h1; rw [pow_two]; exact mul_pos_direct hP hP
  · rename_i h1
    split
    · rename_i h2
      have hP := (rat_lt_iff_zero_lt_sub _ _).mp h2; rw [pow_two]; exact mul_pos_direct hP hP
    · rename_i h2
      split
      · rename_i h3
        have hP := (rat_lt_iff_zero_lt_sub _ _).mp h3; rw [pow_two]; exact mul_pos_direct hP hP
      · rename_i h3
        have h4 : right.yUpper < left.yLower := by
          rcases hSep with s | s | s | s
          · exact False.elim (h1 s)
          · exact False.elim (h2 s)
          · exact False.elim (h3 s)
          · exact s
        have hP := (rat_lt_iff_zero_lt_sub _ _).mp h4; rw [pow_two]; exact mul_pos_direct hP hP

/-- Any two points in separated boxes have squared distance at least `boxSepSq`. -/
theorem boxSepSq_le_normSq_sub {left right : Box} (hSep : left.Separated right)
    {z1 z2 : Canonical} (hz1 : left.Contains z1) (hz2 : right.Contains z2) :
    boxSepSq left right ≤ normSq (z1 - z2) := by
  have hDiffSq : ∀ (a b : Rational), 0 ≤ a → a ≤ b → a ^ 2 ≤ b ^ 2 := fun a b ha hab => by
    rw [pow_two, pow_two]; exact mul_le_mul_direct hab hab ha (ha.trans hab)
  unfold boxSepSq
  split
  · rename_i h1
    have hSq := hDiffSq _ _ ((rat_lt_iff_zero_lt_sub _ _).mp h1).le (sub_le_sub_direct hz2.1 hz1.2.1)
    have hNorm : (z2.re - z1.re) ^ 2 ≤ normSq (z1 - z2) := by
      change (z2.re - z1.re) ^ 2 ≤ (z1.re - z2.re) ^ 2 + (z1.im - z2.im) ^ 2
      have hEq : (z2.re - z1.re) ^ 2 = (z1.re - z2.re) ^ 2 := by ring1
      rw [hEq]
      calc (z1.re - z2.re) ^ 2 = (z1.re - z2.re) ^ 2 + 0 := by ring1
      _ ≤ (z1.re - z2.re) ^ 2 + (z1.im - z2.im) ^ 2 := add_le_add_direct (le_refl _) (sq_nonneg_direct _)
    exact hSq.trans hNorm
  · rename_i h1
    split
    · rename_i h2
      have hSq := hDiffSq _ _ ((rat_lt_iff_zero_lt_sub _ _).mp h2).le (sub_le_sub_direct hz1.1 hz2.2.1)
      have hNorm : (z1.re - z2.re) ^ 2 ≤ normSq (z1 - z2) := by
        change (z1.re - z2.re) ^ 2 ≤ (z1.re - z2.re) ^ 2 + (z1.im - z2.im) ^ 2
        calc (z1.re - z2.re) ^ 2 = (z1.re - z2.re) ^ 2 + 0 := by ring1
        _ ≤ (z1.re - z2.re) ^ 2 + (z1.im - z2.im) ^ 2 := add_le_add_direct (le_refl _) (sq_nonneg_direct _)
      exact hSq.trans hNorm
    · rename_i h2
      split
      · rename_i h3
        have hSq := hDiffSq _ _ ((rat_lt_iff_zero_lt_sub _ _).mp h3).le (sub_le_sub_direct hz2.2.2.1 hz1.2.2.2)
        have hNorm : (z2.im - z1.im) ^ 2 ≤ normSq (z1 - z2) := by
          change (z2.im - z1.im) ^ 2 ≤ (z1.re - z2.re) ^ 2 + (z1.im - z2.im) ^ 2
          have hEq : (z2.im - z1.im) ^ 2 = (z1.im - z2.im) ^ 2 := by ring1
          rw [hEq]
          calc (z1.im - z2.im) ^ 2 = 0 + (z1.im - z2.im) ^ 2 := by ring1
          _ ≤ (z1.re - z2.re) ^ 2 + (z1.im - z2.im) ^ 2 := add_le_add_direct (sq_nonneg_direct _) (le_refl _)
        exact hSq.trans hNorm
      · rename_i h3
        have h4 : right.yUpper < left.yLower := by
          rcases hSep with s | s | s | s
          · exact False.elim (h1 s)
          · exact False.elim (h2 s)
          · exact False.elim (h3 s)
          · exact s
        have hSq := hDiffSq _ _ ((rat_lt_iff_zero_lt_sub _ _).mp h4).le (sub_le_sub_direct hz1.2.2.1 hz2.2.2.2)
        have hNorm : (z1.im - z2.im) ^ 2 ≤ normSq (z1 - z2) := by
          change (z1.im - z2.im) ^ 2 ≤ (z1.re - z2.re) ^ 2 + (z1.im - z2.im) ^ 2
          calc (z1.im - z2.im) ^ 2 = 0 + (z1.im - z2.im) ^ 2 := by ring1
          _ ≤ (z1.re - z2.re) ^ 2 + (z1.im - z2.im) ^ 2 := add_le_add_direct (sq_nonneg_direct _) (le_refl _)
        exact hSq.trans hNorm

/-- Tracks with separated initial boxes yield `BallValue`s separated by `boxSepSq`. -/
theorem ofWindingOneTrack_separated {p : CoefficientPolynomial} {ambient : Box}
    {left right : WindingOneTrack p ambient} (hSep : left.initial.box.Separated right.initial.box) :
    NormSqGe (sub (ofWindingOneTrack left) (ofWindingOneTrack right))
      (boxSepSq left.initial.box right.initial.box) := by
  intro tol hTol
  refine ⟨1, by decide +kernel, fun e he _ => ?_⟩
  have he4 : 0 < e / 4 := div_pos_direct he (by decide +kernel)
  have hDist := boxSepSq_le_normSq_sub hSep
    (ofWindingOneTrack_in_initial left (e / 4) he4) (ofWindingOneTrack_in_initial right (e / 4) he4)
  change boxSepSq left.initial.box right.initial.box ≤
      normSq ((ofWindingOneTrack left).approx (e / 4) he4 + -((ofWindingOneTrack right).approx (e / 4) he4)) + tol
  rw [← Gaussian.Basic.sub_eq_add_neg]
  calc boxSepSq left.initial.box right.initial.box ≤ normSq _ := hDist
  _ = normSq _ + 0 := by ring1
  _ ≤ normSq _ + tol := add_le_add_direct (le_refl _) hTol.le

/-- Evaluate a dense `CoefficientPolynomial` inside `BallValue` by Horner's rule. -/
@[expose] def evalDenseCoeffs (z : BallValue) : List Canonical → BallValue
  | [] => zero
  | c :: cs => cs.foldl (fun acc coeff => add (mul acc z) (ofGaussian coeff)) (ofGaussian c)

/-- Evaluate a dense `CoefficientPolynomial` at a `BallValue`. -/
@[expose] def evalDensePoly (p : CoefficientPolynomial) (z : BallValue) : BallValue :=
  evalDenseCoeffs z p.coeffs

/-- `evalDensePoly p z` evaluated at `e` tracks `p.eval (z.approx e)` arbitrarily closely. -/
theorem evalDensePoly_approx_close (p : CoefficientPolynomial) (z : BallValue) :
    ∀ (tol : Rational), 0 < tol →
      ∃ (δ : Rational), 0 < δ ∧ ∀ (e : Rational) (he : 0 < e), e ≤ δ →
        normSq ((evalDensePoly p z).approx e he - p.eval (z.approx e he)) ≤ tol := by
  have hFold : ∀ (cs : List Canonical) (acc : BallValue) (accC : Canonical → Canonical),
      (∀ (tol : Rational), 0 < tol →
        ∃ (δ : Rational), 0 < δ ∧ ∀ (e : Rational) (he : 0 < e), e ≤ δ →
          normSq (acc.approx e he - accC (z.approx e he)) ≤ tol) →
      ∀ (tol : Rational), 0 < tol →
        ∃ (δ : Rational), 0 < δ ∧ ∀ (e : Rational) (he : 0 < e), e ≤ δ →
          normSq ((cs.foldl (fun a c => add (mul a z) (ofGaussian c)) acc).approx e he -
            cs.foldl (fun a c => a * z.approx e he + c) (accC (z.approx e he))) ≤ tol := by
    intro cs
    induction cs with
    | nil => intro acc accC hAcc tol hTol; exact hAcc tol hTol
    | cons c rest ih =>
        intro acc accC hAcc tol hTol
        apply ih (add (mul acc z) (ofGaussian c)) (fun u => accC u * u + c)
        · intro t ht
          let Bz := z.bound
          have ht9 : 0 < t / (9 * Bz) := div_pos_direct ht (mul_pos_direct (by decide +kernel) z.bound_pos)
          obtain ⟨δa, hδa, hA⟩ := hAcc (t / (9 * Bz)) ht9
          let C1 : Rational := 144
          let C2 : Rational := 72 * (acc.bound + z.bound)
          have hC2Pos : 0 < C2 := mul_pos_direct (by decide +kernel)
            (by calc (0 : Rational) < acc.bound := acc.bound_pos
                _ = acc.bound + 0 := by ring1
                _ ≤ acc.bound + z.bound := add_le_add_direct (le_refl _) z.bound_pos.le)
          let δ := min (min 1 δa) (min (t / C1) (t / C2))
          have hδ : 0 < δ := rat_lt_min (rat_lt_min (by decide +kernel) hδa)
            (rat_lt_min (div_pos_direct ht (by decide +kernel)) (div_pos_direct ht hC2Pos))
          refine ⟨δ, hδ, fun e he hle => ?_⟩
          have hle1 : e ≤ 1 := (hle.trans (rat_min_le_left _ _)).trans (rat_min_le_left _ _)
          have hleA : e ≤ δa := (hle.trans (rat_min_le_left _ _)).trans (rat_min_le_right _ _)
          have hle1' : e ≤ t / C1 := (hle.trans (rat_min_le_right _ _)).trans (rat_min_le_left _ _)
          have hle2' : e ≤ t / C2 := (hle.trans (rat_min_le_right _ _)).trans (rat_min_le_right _ _)
          have hSplit : (add (mul acc z) (ofGaussian c)).approx e he - (accC (z.approx e he) * z.approx e he + c) =
              ((add (mul acc z) (ofGaussian c)).approx e he - ((mul acc z).approx e he + c)) +
              ((mul acc z).approx e he - acc.approx e he * z.approx e he) +
              (acc.approx e he - accC (z.approx e he)) * z.approx e he := by ring1
          have t1 : 3 * normSq ((add (mul acc z) (ofGaussian c)).approx e he -
              ((mul acc z).approx e he + c)) ≤ t / 3 := by
            have h48 : (144 : Rational) * (3 : Rational)⁻¹ = 48 := by decide +kernel
            have hEq : 3 * (16 * e) = (C1 * e) / 3 := by
              rw [div_eq_mul_inv_direct]; change _ = (144 * e) * (3 : Rational)⁻¹
              calc 3 * (16 * e) = 48 * e := by ring1
              _ = (144 * (3 : Rational)⁻¹) * e := by rw [h48]
              _ = (144 * e) * (3 : Rational)⁻¹ := by ring1
            calc
              3 * normSq ((add (mul acc z) (ofGaussian c)).approx e he - ((mul acc z).approx e he + c))
                  ≤ 3 * (16 * e) :=
                    mul_le_mul_of_nonneg_left_direct (normSq_add_approx_sub (mul acc z) (ofGaussian c) he)
                      (by decide +kernel)
              _ = (C1 * e) / 3 := hEq
              _ ≤ (C1 * (t / C1)) / 3 := by
                  rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
                  exact mul_le_mul_of_nonneg_right_direct (mul_le_mul_of_nonneg_left_direct hle1' (by decide +kernel))
                    (by decide +kernel)
              _ = t / 3 := by rw [_root_.mul_comm C1, div_mul_cancel_of_ne t C1 (by decide +kernel)]
          have t2 : 3 * normSq ((mul acc z).approx e he - acc.approx e he * z.approx e he) ≤ t / 3 := by
            have h24 : (72 : Rational) * (3 : Rational)⁻¹ = 24 := by decide +kernel
            have hEq : 3 * (8 * (acc.bound + z.bound) * e) = (C2 * e) / 3 := by
              rw [div_eq_mul_inv_direct]
              change _ = (72 * (acc.bound + z.bound) * e) * (3 : Rational)⁻¹
              calc 3 * (8 * (acc.bound + z.bound) * e) = 24 * ((acc.bound + z.bound) * e) := by ring1
              _ = (72 * (3 : Rational)⁻¹) * ((acc.bound + z.bound) * e) := by rw [h24]
              _ = (72 * (acc.bound + z.bound) * e) * (3 : Rational)⁻¹ := by ring1
            calc
              3 * normSq ((mul acc z).approx e he - acc.approx e he * z.approx e he)
                  ≤ 3 * (8 * (acc.bound + z.bound) * e) :=
                    mul_le_mul_of_nonneg_left_direct (normSq_mul_approx_sub acc z he hle1) (by decide +kernel)
              _ = (C2 * e) / 3 := hEq
              _ ≤ (C2 * (t / C2)) / 3 := by
                  rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
                  exact mul_le_mul_of_nonneg_right_direct (mul_le_mul_of_nonneg_left_direct hle2' hC2Pos.le)
                    (by decide +kernel)
              _ = t / 3 := by rw [_root_.mul_comm C2, div_mul_cancel_of_ne t C2 hC2Pos.ne']
          have t3 : 3 * normSq ((acc.approx e he - accC (z.approx e he)) * z.approx e he) ≤ t / 3 := by
            rw [normSq_mul]
            have hP := mul_le_mul_direct (hA e he hleA) (z.normSq_approx_le_bound he hle1) (normSq_nonneg _) ht9.le
            have hEq : 3 * ((t / (9 * Bz)) * Bz) = t / 3 := by
              rw [div_mul_right_cancel (by decide +kernel) z.bound_pos.ne',
                div_eq_mul_inv_direct, div_eq_mul_inv_direct]
              have h39 : (3 : Rational) * (9 : Rational)⁻¹ = (3 : Rational)⁻¹ := by decide +kernel
              calc 3 * (t * (9 : Rational)⁻¹) = t * (3 * (9 : Rational)⁻¹) := by ring1
              _ = t * (3 : Rational)⁻¹ := by rw [h39]
            calc
              3 * (normSq (acc.approx e he - accC (z.approx e he)) * normSq (z.approx e he))
                  ≤ 3 * ((t / (9 * Bz)) * Bz) := mul_le_mul_of_nonneg_left_direct hP (by decide +kernel)
              _ = t / 3 := hEq
          have hThirds : t / 3 + t / 3 + t / 3 = t := by
            rw [div_eq_mul_inv_direct]
            have h3 : (3 : Rational)⁻¹ + (3 : Rational)⁻¹ + (3 : Rational)⁻¹ = 1 := by decide +kernel
            calc t * (3 : Rational)⁻¹ + t * (3 : Rational)⁻¹ + t * (3 : Rational)⁻¹
                = t * ((3 : Rational)⁻¹ + (3 : Rational)⁻¹ + (3 : Rational)⁻¹) := by ring1
            _ = t * 1 := by rw [h3]
            _ = t := by ring1
          rw [hSplit]
          calc
            normSq (((add (mul acc z) (ofGaussian c)).approx e he - ((mul acc z).approx e he + c)) +
                ((mul acc z).approx e he - acc.approx e he * z.approx e he) +
                (acc.approx e he - accC (z.approx e he)) * z.approx e he)
                ≤ 3 * (normSq ((add (mul acc z) (ofGaussian c)).approx e he - ((mul acc z).approx e he + c)) +
                  normSq ((mul acc z).approx e he - acc.approx e he * z.approx e he) +
                  normSq ((acc.approx e he - accC (z.approx e he)) * z.approx e he)) := normSq_add3_le _ _ _
            _ = 3 * normSq ((add (mul acc z) (ofGaussian c)).approx e he - ((mul acc z).approx e he + c)) +
                3 * normSq ((mul acc z).approx e he - acc.approx e he * z.approx e he) +
                3 * normSq ((acc.approx e he - accC (z.approx e he)) * z.approx e he) := by ring1
            _ ≤ t / 3 + t / 3 + t / 3 := add_le_add_direct (add_le_add_direct t1 t2) t3
            _ = t := hThirds
        · exact hTol
  intro tol hTol
  cases hC : p.coeffs with
  | nil =>
      refine ⟨1, by decide +kernel, fun e he _ => ?_⟩
      have hLHS : evalDensePoly p z = zero := by unfold evalDensePoly evalDenseCoeffs; rw [hC]
      have hRHS : p.eval (z.approx e he) = 0 := by
        change Purelib.Polynomial.Dense.Basic.DensePolynomial.evalCoeffs (z.approx e he) p.coeffs = 0
        rw [hC]; rfl
      rw [hLHS, hRHS]
      change normSq (0 - 0) ≤ tol
      rw [Gaussian.Basic.sub_self, normSq_zero]; exact hTol.le
  | cons c rest =>
      have hEval : ∀ u : Canonical, p.eval u = rest.foldl (fun a coeff => a * u + coeff) c := by
        intro u
        change Purelib.Polynomial.Dense.Basic.DensePolynomial.evalCoeffs u p.coeffs = _
        rw [hC]
        change (c :: rest).foldl (fun a coeff => a * u + coeff) 0 = _
        rw [List.foldl_cons, Gaussian.Basic.zero_mul, Gaussian.Basic.zero_add]
      have hBase : ∀ (t : Rational), 0 < t →
          ∃ (δ : Rational), 0 < δ ∧ ∀ (e : Rational) (he : 0 < e), e ≤ δ →
            normSq ((ofGaussian c).approx e he - c) ≤ t := fun t ht =>
        ⟨1, by decide +kernel, fun _ _ _ => by
          change normSq (c - c) ≤ t
          rw [Gaussian.Basic.sub_self, normSq_zero]; exact ht.le⟩
      obtain ⟨δ, hδ, hRes⟩ := hFold rest (ofGaussian c) (fun _ => c) hBase tol hTol
      refine ⟨δ, hδ, fun e he hle => ?_⟩
      have hLHS : evalDensePoly p z = rest.foldl (fun a coeff => add (mul a z) (ofGaussian coeff)) (ofGaussian c) := by
        unfold evalDensePoly evalDenseCoeffs; rw [hC]
      rw [hLHS, hEval (z.approx e he)]
      exact hRes e he hle

/-- Every shrinking `WindingOneTrack` for a positive-degree polynomial yields a `BallValue` root. -/
theorem ofWindingOneTrack_eval_zero {p : CoefficientPolynomial} {ambient : Box}
    (hDeg : 0 < p.natDegree) (track : WindingOneTrack p ambient) :
    IsZero (evalDensePoly p (ofWindingOneTrack track)) := by
  apply approxEq_of_limit
  intro tol hTol
  have hTol4 : 0 < tol / 4 := div_pos_direct hTol (by decide +kernel)
  obtain ⟨δ1, hδ1, hClose⟩ := evalDensePoly_approx_close p (ofWindingOneTrack track) (tol / 4) hTol4
  let L := Purelib.Polynomial.Dense.Gaussian.Bounds.Box.denseLipschitzBound p ambient
  have hLPos : 0 < L := Purelib.Polynomial.Dense.Gaussian.Bounds.Box.denseLipschitzBound_pos p ambient
  let d := min (min δ1 tol) (tol / (4 * L))
  have hd : 0 < d := rat_lt_min (rat_lt_min hδ1 hTol) (div_pos_direct hTol (mul_pos_direct (by decide +kernel) hLPos))
  refine ⟨d, hd, (rat_min_le_left _ _).trans (rat_min_le_right _ _), ?_⟩
  have h0 : (evalDensePoly p (ofWindingOneTrack track)).approx d hd - zero.approx d hd =
      ((evalDensePoly p (ofWindingOneTrack track)).approx d hd - p.eval ((ofWindingOneTrack track).approx d hd)) +
      p.eval ((ofWindingOneTrack track).approx d hd) := by
    change _ - 0 = _; ring1
  let s := trackStateAt track (ceilLog4 d.den + 1)
  have hResid : normSq (p.eval s.box.anchor) ≤ L * s.box.diagonalSq :=
    Purelib.Polynomial.Winding.Box.Residual.anchor_residual_le_of_quadrupledBoxWinding_ne_zero p hDeg
      s.refinesAmbient s.proper s.raw.rawWinding_ne
  have hDiag : s.box.diagonalSq ≤ d :=
    (trackStateAt_diagonalSq_le track (ceilLog4 d.den)).trans (inv_pow4_ceilLog4_le hd)
  have hResTol : normSq (p.eval ((ofWindingOneTrack track).approx d hd)) ≤ tol / 4 := by
    have hLd : L * d ≤ tol / 4 := by
      calc L * d ≤ L * (tol / (4 * L)) := mul_le_mul_of_nonneg_left_direct (rat_min_le_right _ _) hLPos.le
      _ = tol / 4 := mul_div_left_cancel (by decide +kernel) hLPos.ne'
    change normSq (p.eval s.box.anchor) ≤ tol / 4
    exact (hResid.trans (mul_le_mul_of_nonneg_left_direct hDiag hLPos.le)).trans hLd
  have h24 : 2 * (tol / 4 + tol / 4) = tol := by
    rw [quarter_add_quarter, _root_.mul_comm 2, div_mul_cancel_of_ne tol 2 (by decide +kernel)]
  rw [h0]
  calc
    normSq (((evalDensePoly p (ofWindingOneTrack track)).approx d hd -
        p.eval ((ofWindingOneTrack track).approx d hd)) +
        p.eval ((ofWindingOneTrack track).approx d hd))
        ≤ 2 * (normSq ((evalDensePoly p (ofWindingOneTrack track)).approx d hd -
            p.eval ((ofWindingOneTrack track).approx d hd)) +
            normSq (p.eval ((ofWindingOneTrack track).approx d hd))) := normSq_add_le_two _ _
    _ ≤ 2 * (tol / 4 + tol / 4) :=
        mul_le_mul_of_nonneg_left_direct
          (add_le_add_direct (hClose d hd ((rat_min_le_left _ _).trans (rat_min_le_left _ _))) hResTol)
          (by decide +kernel)
    _ = tol := h24

/-- `evalDensePoly (rootPolynomial c degree) z ≈ z ^ degree.value - c`. -/
theorem evalDensePoly_rootPolynomial (c : Canonical) (degree : Data.Nat.Positive.RootDegree) (z : BallValue) :
    ApproxEq (evalDensePoly (rootPolynomial c degree) z)
      (sub (pow z degree.value) (ofGaussian c)) := by
  apply approxEq_of_limit
  intro tol hTol
  have hTol12 : 0 < tol / 12 := div_pos_direct hTol (by decide +kernel)
  obtain ⟨δ1, hδ1, h1⟩ := evalDensePoly_approx_close (rootPolynomial c degree) z (tol / 12) hTol12
  obtain ⟨δ2, hδ2, h2⟩ := pow_approx_close z degree.value (tol / 12) hTol12
  let d := min (min δ1 δ2) (min tol (tol / 192))
  have hd : 0 < d := rat_lt_min (rat_lt_min hδ1 hδ2) (rat_lt_min hTol (div_pos_direct hTol (by decide +kernel)))
  refine ⟨d, hd, (rat_min_le_right _ _).trans (rat_min_le_left _ _), ?_⟩
  have hEval := rootPolynomial_eval c (z.approx d hd) degree
  have hSplit : (evalDensePoly (rootPolynomial c degree) z).approx d hd -
      (sub (pow z degree.value) (ofGaussian c)).approx d hd =
      ((evalDensePoly (rootPolynomial c degree) z).approx d hd -
        (rootPolynomial c degree).eval (z.approx d hd)) +
      ((z.approx d hd) ^ degree.value - (pow z degree.value).approx d hd) +
      (((pow z degree.value).approx d hd + (-c)) - (sub (pow z degree.value) (ofGaussian c)).approx d hd) := by
    rw [hEval]; ring1
  have t1 := h1 d hd ((rat_min_le_left _ _).trans (rat_min_le_left _ _))
  have t2 : normSq ((z.approx d hd) ^ degree.value - (pow z degree.value).approx d hd) ≤ tol / 12 := by
    rw [normSq_sub_comm]; exact h2 d hd ((rat_min_le_left _ _).trans (rat_min_le_right _ _))
  have t3 : normSq (((pow z degree.value).approx d hd + (-c)) -
      (sub (pow z degree.value) (ofGaussian c)).approx d hd) ≤ tol / 12 := by
    rw [normSq_sub_comm]
    have hA := normSq_add_approx_sub (pow z degree.value) (neg (ofGaussian c)) hd
    have hD : d ≤ tol / 192 := (rat_min_le_right _ _).trans (rat_min_le_right _ _)
    have h16 : (16 : Rational) * (192 : Rational)⁻¹ = (12 : Rational)⁻¹ := by decide +kernel
    exact hA.trans (by
      calc 16 * d ≤ 16 * (tol / 192) := mul_le_mul_of_nonneg_left_direct hD (by decide +kernel)
      _ = tol * (16 * (192 : Rational)⁻¹) := by rw [div_eq_mul_inv_direct]; ring1
      _ = tol / 12 := by rw [h16, div_eq_mul_inv_direct])
  have hBound : 3 * (tol / 12 + tol / 12 + tol / 12) ≤ tol := by
    rw [div_eq_mul_inv_direct]
    have hC : (3 : Rational) * ((12 : Rational)⁻¹ + (12 : Rational)⁻¹ + (12 : Rational)⁻¹) ≤ 1 := by decide +kernel
    calc
      3 * (tol * (12 : Rational)⁻¹ + tol * (12 : Rational)⁻¹ + tol * (12 : Rational)⁻¹)
          = (3 * ((12 : Rational)⁻¹ + (12 : Rational)⁻¹ + (12 : Rational)⁻¹)) * tol := by ring1
      _ ≤ 1 * tol := mul_le_mul_of_nonneg_right_direct hC hTol.le
      _ = tol := by ring1
  rw [hSplit]
  exact (normSq_add3_le _ _ _).trans
    ((mul_le_mul_of_nonneg_left_direct (add_le_add_direct (add_le_add_direct t1 t2) t3)
      (by decide +kernel)).trans hBound)

/-! ## Quadratic Newton contraction for `z ^ d = v` -/

/-- Quadratic Taylor remainder `quadRem d z Δ` satisfying
`(z - Δ) ^ d = z ^ d - d * z ^ (d - 1) * Δ + Δ ^ 2 * quadRem d z Δ`. -/
@[expose] def quadRem : Nat → Canonical → Canonical → Canonical
  | 0, _, _ => 0
  | 1, _, _ => 0
  | k + 2, z, Δ => ((k + 1 : Nat) : Canonical) * z ^ k + (z - Δ) * quadRem (k + 1) z Δ

/-- Exact binomial-linearization identity for `(z - Δ) ^ d`. -/
theorem quadRem_identity (d : Nat) (z Δ : Canonical) :
    (z - Δ) ^ d = z ^ d - ((d : Nat) : Canonical) * z ^ (d - 1) * Δ + Δ ^ 2 * quadRem d z Δ := by
  induction d with
  | zero =>
      change (1 : Canonical) = 1 - ((0 : Nat) : Canonical) * 1 * Δ + Δ ^ 2 * 0
      rw [Nat.cast_zero]; ring1
  | succ d ih =>
      cases d with
      | zero =>
          change (z - Δ) ^ 1 = z ^ 1 - ((1 : Nat) : Canonical) * z ^ 0 * Δ + Δ ^ 2 * 0
          rw [Nat.cast_one]; ring1
      | succ k =>
          have hCast : ((k + 2 : Nat) : Canonical) = ((k + 1 : Nat) : Canonical) + 1 := by
            have h := Purelib.Algebra.NatCast.add (R := Canonical) (k + 1) 1
            rwa [Nat.cast_one] at h
          change (z - Δ) ^ (k + 1) =
            z ^ (k + 1) - ((k + 1 : Nat) : Canonical) * z ^ k * Δ + Δ ^ 2 * quadRem (k + 1) z Δ at ih
          change (z - Δ) ^ (k + 2) =
            z ^ (k + 2) - ((k + 2 : Nat) : Canonical) * z ^ (k + 1) * Δ +
              Δ ^ 2 * (((k + 1 : Nat) : Canonical) * z ^ k + (z - Δ) * quadRem (k + 1) z Δ)
          have hStep : (z - Δ) ^ (k + 2) = (z - Δ) * (z - Δ) ^ (k + 1) := by
            rw [pow_succ, _root_.mul_comm]
          have hPow : z ^ (k + 1) = z * z ^ k := by rw [pow_succ, _root_.mul_comm]
          have hPow2 : z ^ (k + 2) = z * z ^ (k + 1) := by rw [pow_succ, _root_.mul_comm]
          rw [hStep, ih, hCast, hPow2, hPow]; ring1

/-- Explicit squared-norm bound on `quadRem d z Δ` whenever `normSq z ≤ R` and `normSq (z - Δ) ≤ R`. -/
@[expose] def quadBound : Nat → Rational → Rational
  | 0, _ => 0
  | 1, _ => 0
  | k + 2, R => 2 * (((k + 1 : Nat) : Rational) ^ 2 * R ^ k + R * quadBound (k + 1) R)

/-- `quadBound d R` is nonnegative whenever `0 ≤ R`. -/
theorem quadBound_nonneg (d : Nat) {R : Rational} (hR : 0 ≤ R) : 0 ≤ quadBound d R := by
  induction d with
  | zero => exact le_refl _
  | succ d ih =>
      cases d with
      | zero => exact le_refl _
      | succ k =>
          change 0 ≤ 2 * (((k + 1 : Nat) : Rational) ^ 2 * R ^ k + R * quadBound (k + 1) R)
          exact mul_nonneg_direct (by decide +kernel)
            (add_nonneg (mul_nonneg_direct (sq_nonneg_direct _) (pow_nonneg_direct hR k))
              (mul_nonneg_direct hR ih))

/-- `quadBound d R` is strictly positive whenever `2 ≤ d` and `0 < R`. -/
theorem quadBound_pos {d : Nat} (hd : 2 ≤ d) {R : Rational} (hR : 0 < R) : 0 < quadBound d R := by
  cases d with
  | zero => exact False.elim (Nat.not_succ_le_zero 1 hd)
  | succ d =>
      cases d with
      | zero => exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ hd))
      | succ k =>
          change 0 < 2 * (((k + 1 : Nat) : Rational) ^ 2 * R ^ k + R * quadBound (k + 1) R)
          have hTermPos : 0 < ((k + 1 : Nat) : Rational) ^ 2 * R ^ k := by
            have hK : 0 < ((k + 1 : Nat) : Rational) := natCast_pos_direct (Nat.succ_pos k)
            have hPowPos : 0 < R ^ k := by
              clear hK hd
              induction k with
              | zero => rw [pow_zero]; decide +kernel
              | succ m ih => rw [pow_succ]; exact mul_pos_direct ih hR
            exact mul_pos_direct (by rw [pow_two]; exact mul_pos_direct hK hK) hPowPos
          have hSecondNN : 0 ≤ R * quadBound (k + 1) R :=
            mul_nonneg_direct hR.le (quadBound_nonneg (k + 1) hR.le)
          exact mul_pos_direct (by decide +kernel)
            (lt_of_lt_of_le hTermPos
              (by calc ((k + 1 : Nat) : Rational) ^ 2 * R ^ k
                    = ((k + 1 : Nat) : Rational) ^ 2 * R ^ k + 0 := by ring1
                  _ ≤ _ := add_le_add_direct (le_refl _) hSecondNN))

/-- Squared-norm bound on `quadRem d z Δ` in terms of `quadBound d R`. -/
theorem normSq_quadRem_le (d : Nat) {z Δ : Canonical} {R : Rational} (hR : 0 ≤ R)
    (hz : normSq z ≤ R) (hzΔ : normSq (z - Δ) ≤ R) :
    normSq (quadRem d z Δ) ≤ quadBound d R := by
  induction d with
  | zero => change normSq 0 ≤ 0; rw [normSq_zero]
  | succ d ih =>
      cases d with
      | zero => change normSq 0 ≤ 0; rw [normSq_zero]
      | succ k =>
          change normSq (((k + 1 : Nat) : Canonical) * z ^ k + (z - Δ) * quadRem (k + 1) z Δ) ≤
            2 * (((k + 1 : Nat) : Rational) ^ 2 * R ^ k + R * quadBound (k + 1) R)
          have h1 : normSq (((k + 1 : Nat) : Canonical) * z ^ k) ≤ ((k + 1 : Nat) : Rational) ^ 2 * R ^ k := by
            rw [normSq_mul, natCast_normSq, normSq_pow]
            exact mul_le_mul_of_nonneg_left_direct (pow_le_pow_direct (normSq_nonneg z) hz k) (sq_nonneg_direct _)
          have h2 : normSq ((z - Δ) * quadRem (k + 1) z Δ) ≤ R * quadBound (k + 1) R := by
            rw [normSq_mul]
            exact mul_le_mul_direct hzΔ ih (normSq_nonneg _) hR
          exact (normSq_add_le_two _ _).trans
            (mul_le_mul_of_nonneg_left_direct (add_le_add_direct h1 h2) (by decide +kernel))

/-- Lower squared-norm radius `rMin eta` for approximate `d`-th roots of values with `|w|² ≥ eta / 4`. -/
@[expose] def rMin (eta : Rational) : Rational :=
  min 1 (eta / 16)

/-- Upper squared-norm radius `rMax eta B` for approximate `d`-th roots of values with `|w|² ≤ 2 * B`. -/
@[expose] def rMax (eta B : Rational) : Rational :=
  max 1 (4 * B + eta)

/-- Lower squared-norm bound on the derivative `d * z ^ (d - 1)`. -/
@[expose] def dMin (d : Nat) (eta : Rational) : Rational :=
  ((d : Nat) : Rational) ^ 2 * (rMin eta) ^ (d - 1)

/-- Contraction residual radius for quadratic Newton iteration of `z ^ d = w`. -/
@[expose] def newtonRadius (d : Nat) (eta B : Rational) : Rational :=
  let D := dMin d eta
  let Q := quadBound d (4 * rMax eta B)
  min (eta / 16) (min (D * rMax eta B) (D ^ 2 / (64 * Q)))

/-- `0 < rMin eta` whenever `0 < eta`. -/
theorem rMin_pos {eta : Rational} (hEta : 0 < eta) : 0 < rMin eta :=
  rat_lt_min (by decide +kernel) (div_pos_direct hEta (by decide +kernel))

/-- `1 ≤ rMax eta B`. -/
theorem one_le_rMax (eta B : Rational) : 1 ≤ rMax eta B :=
  rat_le_max_left _ _

/-- `0 < dMin d eta` whenever `1 ≤ d` and `0 < eta`. -/
theorem dMin_pos {d : Nat} (hd : 1 ≤ d) {eta : Rational} (hEta : 0 < eta) : 0 < dMin d eta := by
  have hdPos : 0 < ((d : Nat) : Rational) := natCast_pos_direct (Nat.lt_of_lt_of_le (by decide : 0 < 1) hd)
  have hRP : 0 < rMin eta := rMin_pos hEta
  have hPowPos : ∀ k : Nat, 0 < (rMin eta) ^ k := fun k => by
    induction k with
    | zero => rw [pow_zero]; decide +kernel
    | succ m ih => rw [pow_succ]; exact mul_pos_direct ih hRP
  exact mul_pos_direct (by rw [pow_two]; exact mul_pos_direct hdPos hdPos) (hPowPos (d - 1))

/-- `0 < newtonRadius d eta B` whenever `2 ≤ d` and `0 < eta`. -/
theorem newtonRadius_pos {d : Nat} (hd : 2 ≤ d) {eta B : Rational} (hEta : 0 < eta) :
    0 < newtonRadius d eta B := by
  have hd1 : 1 ≤ d := Nat.le_trans (by decide : 1 ≤ 2) hd
  have hD : 0 < dMin d eta := dMin_pos hd1 hEta
  have hRM : 0 < rMax eta B := lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1) (one_le_rMax eta B)
  have hQ : 0 < quadBound d (4 * rMax eta B) :=
    quadBound_pos hd (mul_pos_direct (by decide +kernel) hRM)
  exact rat_lt_min (div_pos_direct hEta (by decide +kernel))
    (rat_lt_min (mul_pos_direct hD hRM)
      (div_pos_direct (by rw [pow_two]; exact mul_pos_direct hD hD) (mul_pos_direct (by decide +kernel) hQ)))

/-- Any `z : Canonical` whose `d`-th power is within `eta / 16` of `w` (`eta / 4 ≤ normSq w ≤ 2 * B`)
lies in the annulus `rMin eta ≤ normSq z ≤ rMax eta B`. -/
theorem root_annulus_bounds {d : Nat} (hd : 1 ≤ d) {eta B : Rational} (hEta : 0 < eta)
    {w z : Canonical} (hwGe : eta / 4 ≤ normSq w) (hwLe : normSq w ≤ 2 * B)
    (hRes : normSq (z ^ d - w) ≤ eta / 16) :
    rMin eta ≤ normSq z ∧ normSq z ≤ rMax eta B := by
  have hPowGe : eta / 16 ≤ (normSq z) ^ d := by
    have hSplit : w = z ^ d + (-(z ^ d - w)) := by ring1
    have hStep : eta / 4 ≤ 2 * (normSq z) ^ d + eta / 8 := by
      have h216 : 2 * (eta / 16) = eta / 8 := by
        rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
        have hC : (2 : Rational) * (16 : Rational)⁻¹ = (8 : Rational)⁻¹ := by decide +kernel
        calc 2 * (eta * (16 : Rational)⁻¹) = eta * (2 * (16 : Rational)⁻¹) := by ring1
        _ = eta * (8 : Rational)⁻¹ := by rw [hC]
      calc
        eta / 4 ≤ normSq w := hwGe
        _ = normSq (z ^ d + (-(z ^ d - w))) := by rw [← hSplit]
        _ ≤ 2 * (normSq (z ^ d) + normSq (-(z ^ d - w))) := normSq_add_le_two _ _
        _ = 2 * ((normSq z) ^ d + normSq (z ^ d - w)) := by rw [normSq_pow, normSq_neg]
        _ ≤ 2 * ((normSq z) ^ d + eta / 16) :=
            mul_le_mul_of_nonneg_left_direct (add_le_add_direct (le_refl _) hRes) (by decide +kernel)
        _ = 2 * (normSq z) ^ d + 2 * (eta / 16) := by ring1
        _ = 2 * (normSq z) ^ d + eta / 8 := by rw [h216]
    have h2Le : 2 * (eta / 16) ≤ 2 * (normSq z) ^ d := by
      apply le_of_sub_nonneg_direct
      have hSub := sub_nonneg_direct hStep
      have hEq : 2 * (normSq z) ^ d - 2 * (eta / 16) = 2 * (normSq z) ^ d + eta / 8 - eta / 4 := by
        rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct, div_eq_mul_inv_direct]
        have hC : (4 : Rational)⁻¹ - (8 : Rational)⁻¹ = 2 * (16 : Rational)⁻¹ := by decide +kernel
        calc
          2 * (normSq z) ^ d - 2 * (eta * (16 : Rational)⁻¹)
              = 2 * (normSq z) ^ d - eta * (2 * (16 : Rational)⁻¹) := by ring1
          _ = 2 * (normSq z) ^ d - eta * ((4 : Rational)⁻¹ - (8 : Rational)⁻¹) := by rw [← hC]
          _ = 2 * (normSq z) ^ d + eta * (8 : Rational)⁻¹ - eta * (4 : Rational)⁻¹ := by ring1
      rw [hEq]; exact hSub
    exact le_of_mul_le_mul_left_direct h2Le (by decide +kernel)
  have hPowLe : (normSq z) ^ d ≤ 4 * B + eta := by
    have hSplit : z ^ d = w + (z ^ d - w) := by ring1
    have h216 : 2 * (eta / 16) ≤ eta := by
      rw [div_eq_mul_inv_direct]
      have hC : (2 : Rational) * (16 : Rational)⁻¹ ≤ 1 := by decide +kernel
      calc 2 * (eta * (16 : Rational)⁻¹) = (2 * (16 : Rational)⁻¹) * eta := by ring1
      _ ≤ 1 * eta := mul_le_mul_of_nonneg_right_direct hC hEta.le
      _ = eta := by ring1
    calc
      (normSq z) ^ d = normSq (z ^ d) := (normSq_pow z d).symm
      _ = normSq (w + (z ^ d - w)) := by rw [← hSplit]
      _ ≤ 2 * (normSq w + normSq (z ^ d - w)) := normSq_add_le_two _ _
      _ ≤ 2 * (2 * B + eta / 16) :=
          mul_le_mul_of_nonneg_left_direct (add_le_add_direct hwLe hRes) (by decide +kernel)
      _ = 4 * B + 2 * (eta / 16) := by ring1
      _ ≤ 4 * B + eta := add_le_add_direct (le_refl _) h216
  constructor
  · by_cases hLe1 : normSq z ≤ 1
    · have hPowLeSelf : (normSq z) ^ d ≤ normSq z := by
        cases d with
        | zero => cases hd
        | succ k =>
            rw [pow_succ]
            have hKLe1 : (normSq z) ^ k ≤ 1 := by
              have h := pow_le_pow_direct (normSq_nonneg z) hLe1 k
              rwa [one_pow] at h
            calc (normSq z) ^ k * normSq z ≤ 1 * normSq z :=
                  mul_le_mul_of_nonneg_right_direct hKLe1 (normSq_nonneg z)
            _ = normSq z := by ring1
      exact (rat_min_le_right 1 (eta / 16)).trans (hPowGe.trans hPowLeSelf)
    · exact (rat_min_le_left 1 (eta / 16)).trans (lt_of_not_ge hLe1).le
  · by_cases hGe1 : 1 ≤ normSq z
    · have hSelfLePow : normSq z ≤ (normSq z) ^ d := by
        cases d with
        | zero => cases hd
        | succ k =>
            rw [pow_succ]
            have h1LeK : 1 ≤ (normSq z) ^ k := by
              have h := pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 1) hGe1 k
              rwa [one_pow] at h
            calc normSq z = 1 * normSq z := by ring1
            _ ≤ (normSq z) ^ k * normSq z := mul_le_mul_of_nonneg_right_direct h1LeK (normSq_nonneg z)
      exact hSelfLePow.trans (hPowLe.trans (rat_le_max_right 1 (4 * B + eta)))
    · exact (lt_of_not_ge hGe1).le.trans (rat_le_max_left 1 (4 * B + eta))

/-- One exact Gaussian-rational Newton step for `z ^ d - w = 0`. -/
@[expose] def newtonStep (d : Nat) (w z : Canonical) : Canonical :=
  z - (z ^ d - w) / (((d : Nat) : Canonical) * z ^ (d - 1))

/-- Iterated Newton steps for `z ^ d - w = 0`. -/
@[expose] def newtonIter (d : Nat) (w : Canonical) : Nat → Canonical → Canonical
  | 0, z => z
  | k + 1, z => newtonIter d w k (newtonStep d w z)

/-- One Newton step shrinks the squared residual by at least a factor of `4` and moves by at most `r / dMin`. -/
theorem newtonStep_contraction {d : Nat} (hd : 2 ≤ d) {eta B r : Rational} (hEta : 0 < eta)
    (hr : 0 < r) (hrLe : r ≤ newtonRadius d eta B)
    {w z : Canonical} (hwGe : eta / 4 ≤ normSq w) (hwLe : normSq w ≤ 2 * B)
    (hRes : normSq (z ^ d - w) ≤ r) :
    normSq ((newtonStep d w z) ^ d - w) ≤ r / 4 ∧
      normSq (newtonStep d w z - z) ≤ r / dMin d eta := by
  have hd1 : 1 ≤ d := Nat.le_trans (by decide : 1 ≤ 2) hd
  have hDPos : 0 < dMin d eta := dMin_pos hd1 hEta
  have hRMPos : 0 < rMax eta B := lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1) (one_le_rMax eta B)
  have hR4Pos : 0 < 4 * rMax eta B := mul_pos_direct (by decide +kernel) hRMPos
  have hQPos : 0 < quadBound d (4 * rMax eta B) := quadBound_pos hd hR4Pos
  have hrEta : r ≤ eta / 16 := hrLe.trans (rat_min_le_left _ _)
  have hrDR : r ≤ dMin d eta * rMax eta B := (hrLe.trans (rat_min_le_right _ _)).trans (rat_min_le_left _ _)
  have hrDQ : r ≤ (dMin d eta) ^ 2 / (64 * quadBound d (4 * rMax eta B)) :=
    (hrLe.trans (rat_min_le_right _ _)).trans (rat_min_le_right _ _)
  obtain ⟨hzMin, hzMax⟩ := root_annulus_bounds hd1 hEta hwGe hwLe (hRes.trans hrEta)
  let deriv : Canonical := ((d : Nat) : Canonical) * z ^ (d - 1)
  have hDerivGe : dMin d eta ≤ normSq deriv := by
    change ((d : Nat) : Rational) ^ 2 * (rMin eta) ^ (d - 1) ≤ normSq (((d : Nat) : Canonical) * z ^ (d - 1))
    rw [normSq_mul, natCast_normSq, normSq_pow]
    exact mul_le_mul_of_nonneg_left_direct (pow_le_pow_direct (rMin_pos hEta).le hzMin (d - 1)) (sq_nonneg_direct _)
  have hDerivPos : 0 < normSq deriv := lt_of_lt_of_le hDPos hDerivGe
  have hDerivNe : deriv ≠ 0 := fun h0 => by rw [h0, normSq_zero] at hDerivPos; exact lt_irrefl 0 hDerivPos
  let Δ : Canonical := (z ^ d - w) / deriv
  have hΔLe : normSq Δ ≤ r / dMin d eta := by
    rw [normSq_div_canonical _ hDerivNe]
    apply (div_le_iff_pos hDerivPos).mpr
    have h1 := mul_le_mul_of_nonneg_left_direct hDerivGe (div_pos_direct hr hDPos).le
    rw [div_mul_cancel_of_ne r (dMin d eta) hDPos.ne'] at h1
    exact hRes.trans h1
  have hΔRMax : normSq Δ ≤ rMax eta B :=
    hΔLe.trans ((div_le_iff_pos hDPos).mpr (by rw [_root_.mul_comm]; exact hrDR))
  have hzSafe : normSq z ≤ 4 * rMax eta B :=
    hzMax.trans (by
      calc rMax eta B = 1 * rMax eta B := by ring1
      _ ≤ 4 * rMax eta B := mul_le_mul_of_nonneg_right_direct (by decide +kernel) hRMPos.le)
  have hzΔSafe : normSq (z - Δ) ≤ 4 * rMax eta B := by
    have hEq : z - Δ = z + (-Δ) := by ring1
    rw [hEq]
    calc
      normSq (z + (-Δ)) ≤ 2 * (normSq z + normSq (-Δ)) := normSq_add_le_two _ _
      _ = 2 * (normSq z + normSq Δ) := by rw [normSq_neg]
      _ ≤ 2 * (rMax eta B + rMax eta B) :=
          mul_le_mul_of_nonneg_left_direct (add_le_add_direct hzMax hΔRMax) (by decide +kernel)
      _ = 4 * rMax eta B := by ring1
  have hStepId : (newtonStep d w z) ^ d - w = Δ ^ 2 * quadRem d z Δ := by
    change (z - Δ) ^ d - w = Δ ^ 2 * quadRem d z Δ
    rw [quadRem_identity d z Δ]
    have hCancel : ((d : Nat) : Canonical) * z ^ (d - 1) * Δ = z ^ d - w := by
      change deriv * ((z ^ d - w) * deriv⁻¹) = z ^ d - w
      calc deriv * ((z ^ d - w) * deriv⁻¹) = (deriv * deriv⁻¹) * (z ^ d - w) := by ring1
      _ = 1 * (z ^ d - w) := by rw [Canonical.mul_inv_cancel deriv hDerivNe]
      _ = z ^ d - w := by ring1
    rw [hCancel]; ring1
  constructor
  · rw [hStepId, normSq_mul, normSq_pow]
    have hQR := normSq_quadRem_le d hR4Pos.le hzSafe hzΔSafe
    have hΔ2 := pow_le_pow_direct (normSq_nonneg Δ) hΔLe 2
    have hProd := mul_le_mul_direct hΔ2 hQR (normSq_nonneg _) (pow_nonneg_direct (div_pos_direct hr hDPos).le 2)
    have hShrink : (r / dMin d eta) ^ 2 * quadBound d (4 * rMax eta B) ≤ r / 4 := by
      have hFactor : (r / dMin d eta) ^ 2 * quadBound d (4 * rMax eta B) =
          r * (r * quadBound d (4 * rMax eta B) / (dMin d eta) ^ 2) := by
        rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct, pow_two, pow_two,
          rat_inv_mul hDPos.ne' hDPos.ne']
        ring1
      rw [hFactor]
      have hDSqPos : 0 < (dMin d eta) ^ 2 := by rw [pow_two]; exact mul_pos_direct hDPos hDPos
      have hRatio : r * quadBound d (4 * rMax eta B) / (dMin d eta) ^ 2 ≤ (4 : Rational)⁻¹ := by
        apply (div_le_iff_pos hDSqPos).mpr
        have h1 := (le_div_iff_pos (mul_pos_direct (by decide +kernel : (0 : Rational) < 64) hQPos)).mp hrDQ
        have h2 : r * quadBound d (4 * rMax eta B) * 64 ≤ (dMin d eta) ^ 2 := by
          calc r * quadBound d (4 * rMax eta B) * 64 = r * (64 * quadBound d (4 * rMax eta B)) := by ring1
          _ ≤ (dMin d eta) ^ 2 := h1
        have h3 := mul_le_mul_of_nonneg_right_direct h2 (by decide +kernel : (0 : Rational) ≤ (64 : Rational)⁻¹)
        have hL : (r * quadBound d (4 * rMax eta B) * 64) * (64 : Rational)⁻¹ =
            r * quadBound d (4 * rMax eta B) := by
          have h64 : (64 : Rational) * (64 : Rational)⁻¹ = 1 := by decide +kernel
          calc _ = r * quadBound d (4 * rMax eta B) * (64 * (64 : Rational)⁻¹) := by ring1
          _ = r * quadBound d (4 * rMax eta B) * 1 := by rw [h64]
          _ = r * quadBound d (4 * rMax eta B) := by ring1
        rw [hL] at h3
        have h164 : (64 : Rational)⁻¹ ≤ (4 : Rational)⁻¹ := by decide +kernel
        exact h3.trans (by
          rw [_root_.mul_comm ((4 : Rational)⁻¹)]
          exact mul_le_mul_of_nonneg_left_direct h164 hDSqPos.le)
      calc
        r * (r * quadBound d (4 * rMax eta B) / (dMin d eta) ^ 2)
            ≤ r * (4 : Rational)⁻¹ := mul_le_mul_of_nonneg_left_direct hRatio hr.le
        _ = r / 4 := (div_eq_mul_inv_direct r 4).symm
    exact hProd.trans hShrink
  · have hEq : newtonStep d w z - z = -Δ := by change (z - Δ) - z = -Δ; ring1
    rw [hEq, normSq_neg]; exact hΔLe

/-- Iterated Newton residual decay and total displacement bound:
after `k` steps starting with residual `≤ r ≤ newtonRadius d eta B`, the final residual is `≤ r / 4 ^ k`
and the total displacement from `z` is `≤ 4 * (r / dMin d eta)`. -/
theorem newtonIter_bounds {d : Nat} (hd : 2 ≤ d) {eta B : Rational} (hEta : 0 < eta)
    {w : Canonical} (hwGe : eta / 4 ≤ normSq w) (hwLe : normSq w ≤ 2 * B) :
    ∀ (k : Nat) (z : Canonical) {r : Rational}, 0 < r → r ≤ newtonRadius d eta B →
      normSq (z ^ d - w) ≤ r →
      normSq ((newtonIter d w k z) ^ d - w) ≤ r / (4 : Rational) ^ k ∧
        normSq (newtonIter d w k z - z) ≤ 4 * (r / dMin d eta)
  | 0, z, r, hr, _, hRes => by
      have hDPos : 0 < dMin d eta := dMin_pos (Nat.le_trans (by decide : 1 ≤ 2) hd) hEta
      constructor
      · change normSq (z ^ d - w) ≤ r / (4 : Rational) ^ 0
        rw [pow_zero, div_eq_mul_inv_direct]
        have h1 : (1 : Rational)⁻¹ = 1 := by decide +kernel
        rw [h1, _root_.mul_one]; exact hRes
      · change normSq (z - z) ≤ 4 * (r / dMin d eta)
        rw [Gaussian.Basic.sub_self, normSq_zero]
        exact mul_nonneg_direct (by decide +kernel) (div_pos_direct hr hDPos).le
  | k + 1, z, r, hr, hrLe, hRes => by
      have hDPos : 0 < dMin d eta := dMin_pos (Nat.le_trans (by decide : 1 ≤ 2) hd) hEta
      obtain ⟨hStepRes, hStepMove⟩ := newtonStep_contraction hd hEta hr hrLe hwGe hwLe hRes
      have hr4Pos : 0 < r / 4 := div_pos_direct hr (by decide +kernel)
      have hr4LeR : r / 4 ≤ r := by
        rw [div_eq_mul_inv_direct]
        calc r * (4 : Rational)⁻¹ ≤ r * 1 := mul_le_mul_of_nonneg_left_direct (by decide +kernel) hr.le
        _ = r := by ring1
      have hr4Le : r / 4 ≤ newtonRadius d eta B := hr4LeR.trans hrLe
      obtain ⟨hTailRes, hTailMove⟩ := newtonIter_bounds hd hEta hwGe hwLe k (newtonStep d w z) hr4Pos hr4Le hStepRes
      constructor
      · have hPow4 : (r / 4) / (4 : Rational) ^ k = r / (4 : Rational) ^ (k + 1) := by
          rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct, div_eq_mul_inv_direct, pow_succ,
            rat_inv_mul (pow_four_pos k).ne' (by decide +kernel)]
          ring1
        rwa [hPow4] at hTailRes
      · have hSplit : newtonIter d w (k + 1) z - z =
            (newtonStep d w z - z) + (newtonIter d w k (newtonStep d w z) - newtonStep d w z) := by
          change newtonIter d w k (newtonStep d w z) - z = _; ring1
        have hTailSimpl : 4 * ((r / 4) / dMin d eta) = r / dMin d eta := by
          rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct, div_eq_mul_inv_direct]
          have h44 : (4 : Rational) * (4 : Rational)⁻¹ = 1 := by decide +kernel
          calc 4 * (r * (4 : Rational)⁻¹ * (dMin d eta)⁻¹)
              = (4 * (4 : Rational)⁻¹) * (r * (dMin d eta)⁻¹) := by ring1
          _ = 1 * (r * (dMin d eta)⁻¹) := by rw [h44]
          _ = r * (dMin d eta)⁻¹ := by ring1
        rw [hTailSimpl] at hTailMove
        rw [hSplit]
        calc
          normSq ((newtonStep d w z - z) + (newtonIter d w k (newtonStep d w z) - newtonStep d w z))
              ≤ 2 * (normSq (newtonStep d w z - z) +
                normSq (newtonIter d w k (newtonStep d w z) - newtonStep d w z)) := normSq_add_le_two _ _
          _ ≤ 2 * (r / dMin d eta + r / dMin d eta) :=
              mul_le_mul_of_nonneg_left_direct (add_le_add_direct hStepMove hTailMove) (by decide +kernel)
          _ = 4 * (r / dMin d eta) := by ring1

/-- Local Lipschitz stability of `d`-th roots: if `z1, z2` both lie in the annulus `[rMin eta, rMax eta B]`
and `normSq (z1 - z2) ≤ dMin d eta / (4 * quadBound d (4 * rMax eta B))`, then
`normSq (z1 - z2) ≤ (4 / dMin d eta) * normSq (z1 ^ d - z2 ^ d)`. -/
theorem normSq_sub_le_of_pow_sub {d : Nat} (hd : 2 ≤ d) {eta B : Rational} (hEta : 0 < eta)
    {z1 z2 : Canonical} (hz1Min : rMin eta ≤ normSq z1) (hz1Max : normSq z1 ≤ rMax eta B)
    (hz2Max : normSq z2 ≤ rMax eta B)
    (hClose : normSq (z1 - z2) ≤ dMin d eta / (4 * quadBound d (4 * rMax eta B))) :
    normSq (z1 - z2) ≤ (4 / dMin d eta) * normSq (z1 ^ d - z2 ^ d) := by
  have hd1 : 1 ≤ d := Nat.le_trans (by decide : 1 ≤ 2) hd
  have hDPos : 0 < dMin d eta := dMin_pos hd1 hEta
  have hRMPos : 0 < rMax eta B := lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1) (one_le_rMax eta B)
  have hR4Pos : 0 < 4 * rMax eta B := mul_pos_direct (by decide +kernel) hRMPos
  have hQPos : 0 < quadBound d (4 * rMax eta B) := quadBound_pos hd hR4Pos
  let Δ := z1 - z2
  have hz2Eq : z1 - Δ = z2 := by change z1 - (z1 - z2) = z2; ring1
  have hFactor : (((d : Nat) : Canonical) * z1 ^ (d - 1) - Δ * quadRem d z1 Δ) * Δ = z1 ^ d - z2 ^ d := by
    have hId := quadRem_identity d z1 Δ
    rw [hz2Eq] at hId
    rw [hId]; ring1
  have hz1Safe : normSq z1 ≤ 4 * rMax eta B :=
    hz1Max.trans (by
      calc rMax eta B = 1 * rMax eta B := by ring1
      _ ≤ 4 * rMax eta B := mul_le_mul_of_nonneg_right_direct (by decide +kernel) hRMPos.le)
  have hz2Safe : normSq (z1 - Δ) ≤ 4 * rMax eta B := by
    rw [hz2Eq]
    exact hz2Max.trans (by
      calc rMax eta B = 1 * rMax eta B := by ring1
      _ ≤ 4 * rMax eta B := mul_le_mul_of_nonneg_right_direct (by decide +kernel) hRMPos.le)
  have hQR := normSq_quadRem_le d hR4Pos.le hz1Safe hz2Safe
  have hRemLe : normSq (Δ * quadRem d z1 Δ) ≤ dMin d eta / 4 := by
    rw [normSq_mul]
    have hP := mul_le_mul_direct hClose hQR (normSq_nonneg _)
      (div_pos_direct hDPos (mul_pos_direct (by decide +kernel) hQPos)).le
    have hEq : (dMin d eta / (4 * quadBound d (4 * rMax eta B))) * quadBound d (4 * rMax eta B) = dMin d eta / 4 :=
      div_mul_right_cancel (by decide +kernel) hQPos.ne'
    rwa [hEq] at hP
  have hDerivGe : dMin d eta ≤ normSq (((d : Nat) : Canonical) * z1 ^ (d - 1)) := by
    change ((d : Nat) : Rational) ^ 2 * (rMin eta) ^ (d - 1) ≤ normSq (((d : Nat) : Canonical) * z1 ^ (d - 1))
    rw [normSq_mul, natCast_normSq, normSq_pow]
    exact mul_le_mul_of_nonneg_left_direct (pow_le_pow_direct (rMin_pos hEta).le hz1Min (d - 1)) (sq_nonneg_direct _)
  let M : Canonical := ((d : Nat) : Canonical) * z1 ^ (d - 1) - Δ * quadRem d z1 Δ
  have hMGe : dMin d eta / 4 ≤ normSq M := by
    have hSplit : ((d : Nat) : Canonical) * z1 ^ (d - 1) = M + Δ * quadRem d z1 Δ := by
      change _ = (((d : Nat) : Canonical) * z1 ^ (d - 1) - Δ * quadRem d z1 Δ) + _; ring1
    have hStep : dMin d eta ≤ 2 * normSq M + dMin d eta / 2 := by
      have h24 : 2 * (dMin d eta / 4) = dMin d eta / 2 := by
        rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
        have hC : (2 : Rational) * (4 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide +kernel
        calc 2 * (dMin d eta * (4 : Rational)⁻¹) = dMin d eta * (2 * (4 : Rational)⁻¹) := by ring1
        _ = dMin d eta * (2 : Rational)⁻¹ := by rw [hC]
      calc
        dMin d eta ≤ normSq (((d : Nat) : Canonical) * z1 ^ (d - 1)) := hDerivGe
        _ = normSq (M + Δ * quadRem d z1 Δ) := by rw [← hSplit]
        _ ≤ 2 * (normSq M + normSq (Δ * quadRem d z1 Δ)) := normSq_add_le_two _ _
        _ ≤ 2 * (normSq M + dMin d eta / 4) :=
            mul_le_mul_of_nonneg_left_direct (add_le_add_direct (le_refl _) hRemLe) (by decide +kernel)
        _ = 2 * normSq M + 2 * (dMin d eta / 4) := by ring1
        _ = 2 * normSq M + dMin d eta / 2 := by rw [h24]
    have h2Le : 2 * (dMin d eta / 4) ≤ 2 * normSq M := by
      apply le_of_sub_nonneg_direct
      have hSub := sub_nonneg_direct hStep
      have hEq : 2 * normSq M - 2 * (dMin d eta / 4) = 2 * normSq M + dMin d eta / 2 - dMin d eta := by
        have hH := half_add_half (dMin d eta)
        have h24 : 2 * (dMin d eta / 4) = dMin d eta / 2 := by
          rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
          have hC : (2 : Rational) * (4 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide +kernel
          calc 2 * (dMin d eta * (4 : Rational)⁻¹) = dMin d eta * (2 * (4 : Rational)⁻¹) := by ring1
          _ = dMin d eta * (2 : Rational)⁻¹ := by rw [hC]
        rw [h24]
        calc 2 * normSq M - dMin d eta / 2 = 2 * normSq M + dMin d eta / 2 - (dMin d eta / 2 + dMin d eta / 2) := by
              ring1
        _ = 2 * normSq M + dMin d eta / 2 - dMin d eta := by rw [hH]
      rw [hEq]; exact hSub
    exact le_of_mul_le_mul_left_direct h2Le (by decide +kernel)
  have hProd : (dMin d eta / 4) * normSq Δ ≤ normSq (z1 ^ d - z2 ^ d) := by
    rw [← hFactor, normSq_mul]
    exact mul_le_mul_of_nonneg_right_direct hMGe (normSq_nonneg Δ)
  have h4DPos : 0 < 4 / dMin d eta := div_pos_direct (by decide +kernel) hDPos
  have hScaled := mul_le_mul_of_nonneg_left_direct hProd h4DPos.le
  have hCancel : (4 / dMin d eta) * ((dMin d eta / 4) * normSq Δ) = normSq Δ := by
    rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
    have h44 : (4 : Rational) * (4 : Rational)⁻¹ = 1 := by decide +kernel
    calc
      (4 * (dMin d eta)⁻¹) * ((dMin d eta * (4 : Rational)⁻¹) * normSq Δ)
          = (4 * (4 : Rational)⁻¹) * (dMin d eta * (dMin d eta)⁻¹) * normSq Δ := by ring1
      _ = 1 * 1 * normSq Δ := by rw [h44, mul_inv_cancel _ hDPos.ne']
      _ = normSq Δ := by ring1
  rwa [hCancel] at hScaled

private theorem rat_le_num_toNat {q : Rational} (hq : 0 < q) : q ≤ ((q.num.toNat : Nat) : Rational) := by
  have hNumPos : (0 : Int) < q.num := (Rat.Fraction.Order.Basic.zero_lt_iff_num_pos q).mp hq
  have hDenGe1 : (1 : Rational) ≤ ((q.den : Nat) : Rational) :=
    natCast_le_iff_direct.mpr q.den_pos
  have hMul : q * ((q.den : Nat) : Rational) = (q.num : Rational) :=
    Rat.Fraction.Cast.representative_mul_den q
  have hCastEq : ((q.num.toNat : Nat) : Rational) = (q.num : Rational) := by
    cases hN : q.num with
    | ofNat m =>
        change ((m : Nat) : Rational) = ((Int.ofNat m : Int) : Rational)
        rw [Rat.Fraction.Cast.natCast_eq_fromInt m, Rat.Fraction.Cast.intCast_eq_fromInt (Int.ofNat m)]
        rfl
    | negSucc m =>
        rw [hN] at hNumPos
        exact False.elim (by cases hNumPos)
  rw [hCastEq, ← hMul]
  calc q = q * 1 := by ring1
  _ ≤ q * ((q.den : Nat) : Rational) := mul_le_mul_of_nonneg_left_direct hDenGe1 hq.le

private theorem div_pow4_ceilLog4_le {num target : Rational} (hNum : 0 < num) (hTarget : 0 < target) :
    num / (4 : Rational) ^ (ceilLog4 (num / target).num.toNat) ≤ target := by
  let q := num / target
  have hqPos : 0 < q := div_pos_direct hNum hTarget
  let k := ceilLog4 q.num.toNat
  have hLeNat : q.num.toNat ≤ 4 ^ k := le_pow_four_ceilLog4 q.num.toNat
  have hCastPow : ((4 ^ k : Nat) : Rational) = (4 : Rational) ^ k := by
    clear hLeNat
    induction k with
    | zero => rfl
    | succ m ih =>
        rw [Nat.pow_succ, pow_succ, Purelib.Algebra.NatCast.mul (R := Rational), ih]
        have h4 : ((4 : Nat) : Rational) = 4 := by decide +kernel
        rw [h4]
  have hqLe : q ≤ (4 : Rational) ^ k :=
    (rat_le_num_toNat hqPos).trans (by rw [← hCastPow]; exact natCast_le_iff_direct.mpr hLeNat)
  have h4kPos : (0 : Rational) < (4 : Rational) ^ k := lt_of_lt_of_le hqPos hqLe
  apply (div_le_iff_pos h4kPos).mpr
  have hMul := (div_le_iff_pos hTarget).mp hqLe
  rwa [_root_.mul_comm] at hMul

/-- Precision schedule for sampling `v` inside `newtonRoot`. -/
@[expose] def newtonDelta (d : Nat) (eta B e : Rational) : Rational :=
  min (min (eta / 32) (B / 64)) (min (newtonRadius d eta B / 128) (dMin d eta * e / 48))

/-- Iteration count schedule for quadratic Newton refinement inside `newtonRoot`. -/
@[expose] def newtonSteps (d : Nat) (eta B e : Rational) : Nat :=
  ceilLog4 (newtonRadius d eta B / (dMin d eta * e / 24)).num.toNat

/-- Positivity of the precision schedule `newtonDelta`. -/
theorem newtonDelta_pos {d : Nat} (hd : 2 ≤ d) {eta B e : Rational}
    (hEta : 0 < eta) (hB : 1 ≤ B) (he : 0 < e) : 0 < newtonDelta d eta B e :=
  rat_lt_min
    (rat_lt_min (div_pos_direct hEta (by decide +kernel))
      (div_pos_direct (lt_of_lt_of_le (by decide +kernel) hB) (by decide +kernel)))
    (rat_lt_min (div_pos_direct (newtonRadius_pos hd hEta) (by decide +kernel))
      (div_pos_direct (mul_pos_direct (dMin_pos (Nat.le_trans (by decide : 1 ≤ 2) hd) hEta) he)
        (by decide +kernel)))

private theorem zero_sub_normSqLe {v : BallValue} {B : Rational} (hLe : NormSqLe v B) :
    NormSqLe (sub (ofGaussian 0) v) B := by
  intro tol hTol
  obtain ⟨δ, hδ, hV⟩ := hLe tol hTol
  refine ⟨δ, hδ, fun e he hle => ?_⟩
  have he4 : 0 < e / 4 := div_pos_direct he (by decide +kernel)
  have he4Le : e / 4 ≤ δ := (div_le_iff_pos (by decide +kernel : (0 : Rational) < 4)).mpr (by
    calc e ≤ δ := hle
    _ = δ * 1 := by ring1
    _ ≤ δ * 4 := mul_le_mul_of_nonneg_left_direct (by decide +kernel) hδ.le)
  change normSq (0 + -(v.approx (e / 4) he4)) ≤ B + tol
  rw [Gaussian.Basic.zero_add, normSq_neg]
  exact hV (e / 4) he4 he4Le

private theorem newtonRoot_step_bounds {d : Nat} (hd : 2 ≤ d) (v : BallValue) {eta B r : Rational}
    (hEta : 0 < eta) (hB : 1 ≤ B) (hGe : NormSqGe v eta) (hLe : NormSqLe v B)
    (hr : 0 < r) (hrLe : r ≤ newtonRadius d eta B)
    (z0 : Canonical) (hInit : NormSqLe (sub (ofGaussian (z0 ^ d)) v) (r / 2))
    {e : Rational} (he : 0 < e) (hDeltaLeR : newtonDelta d eta B e ≤ r / 128) :
    let hδ := newtonDelta_pos hd hEta hB he
    let w := v.approx (newtonDelta d eta B e) hδ
    let z := newtonIter d w (newtonSteps d eta B e) z0
    normSq (z ^ d - w) ≤ dMin d eta * e / 24 ∧
      normSq (z - z0) ≤ 4 * (r / dMin d eta) ∧
      rMin eta ≤ normSq z ∧ normSq z ≤ rMax eta B := by
  have hd1 : 1 ≤ d := Nat.le_trans (by decide : 1 ≤ 2) hd
  have hR0Pos : 0 < newtonRadius d eta B := newtonRadius_pos hd hEta
  have hDPos : 0 < dMin d eta := dMin_pos hd1 hEta
  have hBPos : 0 < B := lt_of_lt_of_le (by decide +kernel) hB
  let hδ := newtonDelta_pos hd hEta hB he
  let w := v.approx (newtonDelta d eta B e) hδ
  let k := newtonSteps d eta B e
  let z := newtonIter d w k z0
  have hwGe : eta / 4 ≤ normSq w :=
    normSq_approx_ge_of_normSqGe hEta hGe hδ ((rat_min_le_left _ _).trans (rat_min_le_left _ _))
  have hwLe : normSq w ≤ 2 * B := by
    have h := normSq_sub_approx_le_of_normSqLe hBPos (zero_sub_normSqLe hLe) hδ
      ((rat_min_le_left _ _).trans (rat_min_le_right _ _))
    have h0 : (0 : Canonical) - w = -w := by ring1
    rwa [h0, normSq_neg] at h
  have hInitW : normSq (z0 ^ d - w) ≤ r := by
    have hr2 : 0 < r / 2 := div_pos_direct hr (by decide +kernel)
    have hδ64 : newtonDelta d eta B e ≤ (r / 2) / 64 := by
      have hEq : (r / 2) / 64 = r / 128 := by
        rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct, div_eq_mul_inv_direct]
        have hC : (2 : Rational)⁻¹ * (64 : Rational)⁻¹ = (128 : Rational)⁻¹ := by decide +kernel
        calc r * (2 : Rational)⁻¹ * (64 : Rational)⁻¹ = r * ((2 : Rational)⁻¹ * (64 : Rational)⁻¹) := by ring1
        _ = r * (128 : Rational)⁻¹ := by rw [hC]
      rw [hEq]; exact hDeltaLeR
    have h := normSq_sub_approx_le_of_normSqLe hr2 hInit hδ hδ64
    have h2 : 2 * (r / 2) = r := by rw [_root_.mul_comm, div_mul_cancel_of_ne r 2 (by decide +kernel)]
    rwa [h2] at h
  obtain ⟨hResPow, hMove⟩ := newtonIter_bounds hd hEta hwGe hwLe k z0 hr hrLe hInitW
  have hResLeR0 : r / (4 : Rational) ^ k ≤ newtonRadius d eta B / (4 : Rational) ^ k := by
    rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
    exact mul_le_mul_of_nonneg_right_direct hrLe (inv_pos_direct (pow_four_pos k)).le
  have hResE : normSq (z ^ d - w) ≤ dMin d eta * e / 24 :=
    (hResPow.trans hResLeR0).trans
      (div_pow4_ceilLog4_le hR0Pos (div_pos_direct (mul_pos_direct hDPos he) (by decide +kernel)))
  have hResEta : normSq (z ^ d - w) ≤ eta / 16 := by
    have hDivLe : r / (4 : Rational) ^ k ≤ r :=
      (div_le_iff_pos (pow_four_pos k)).mpr (by
        calc r = r * 1 := by ring1
        _ ≤ r * (4 : Rational) ^ k := mul_le_mul_of_nonneg_left_direct (one_le_pow_four k) hr.le)
    exact (hResPow.trans hDivLe).trans (hrLe.trans (rat_min_le_left _ _))
  obtain ⟨hzMin, hzMax⟩ := root_annulus_bounds hd1 hEta hwGe hwLe hResEta
  exact ⟨hResE, hMove, hzMin, hzMax⟩

private theorem newtonRoot_cauchy (d : Nat) (hd : 2 ≤ d) (v : BallValue) {eta B : Rational}
    (hEta : 0 < eta) (hB : 1 ≤ B) (hGe : NormSqGe v eta) (hLe : NormSqLe v B)
    (z0 : Canonical) (hInit : NormSqLe (sub (ofGaussian (z0 ^ d)) v) (newtonRadius d eta B / 2))
    (e1 e2 : Rational) (h1 : 0 < e1) (h2 : 0 < e2) :
    normSq
      (newtonIter d (v.approx (newtonDelta d eta B e1) (newtonDelta_pos hd hEta hB h1))
          (newtonSteps d eta B e1) z0 -
        newtonIter d (v.approx (newtonDelta d eta B e2) (newtonDelta_pos hd hEta hB h2))
          (newtonSteps d eta B e2) z0) ≤
      2 * (e1 + e2) := by
  have hd1 : 1 ≤ d := Nat.le_trans (by decide : 1 ≤ 2) hd
  have hR0Pos : 0 < newtonRadius d eta B := newtonRadius_pos hd hEta
  have hDPos : 0 < dMin d eta := dMin_pos hd1 hEta
  have hRMPos : 0 < rMax eta B := lt_of_lt_of_le (by decide +kernel) (one_le_rMax eta B)
  have hQPos : 0 < quadBound d (4 * rMax eta B) := quadBound_pos hd (mul_pos_direct (by decide +kernel) hRMPos)
  have hδ1LeR : newtonDelta d eta B e1 ≤ newtonRadius d eta B / 128 :=
    (rat_min_le_right _ _).trans (rat_min_le_left _ _)
  have hδ2LeR : newtonDelta d eta B e2 ≤ newtonRadius d eta B / 128 :=
    (rat_min_le_right _ _).trans (rat_min_le_left _ _)
  obtain ⟨hRes1, hMove1, hz1Min, hz1Max⟩ :=
    newtonRoot_step_bounds hd v hEta hB hGe hLe hR0Pos (le_refl _) z0 hInit h1 hδ1LeR
  obtain ⟨hRes2, hMove2, _, hz2Max⟩ :=
    newtonRoot_step_bounds hd v hEta hB hGe hLe hR0Pos (le_refl _) z0 hInit h2 hδ2LeR
  let δ1 := newtonDelta d eta B e1
  let δ2 := newtonDelta d eta B e2
  let hδ1 := newtonDelta_pos hd hEta hB h1
  let hδ2 := newtonDelta_pos hd hEta hB h2
  let z1 := newtonIter d (v.approx δ1 hδ1) (newtonSteps d eta B e1) z0
  let z2 := newtonIter d (v.approx δ2 hδ2) (newtonSteps d eta B e2) z0
  have hClose : normSq (z1 - z2) ≤ dMin d eta / (4 * quadBound d (4 * rMax eta B)) := by
    have hSplit : z1 - z2 = (z1 - z0) + (-(z2 - z0)) := by ring1
    have hR0DQ : newtonRadius d eta B ≤ (dMin d eta) ^ 2 / (64 * quadBound d (4 * rMax eta B)) :=
      (rat_min_le_right _ _).trans (rat_min_le_right _ _)
    have h16 : 16 * (newtonRadius d eta B / dMin d eta) ≤ dMin d eta / (4 * quadBound d (4 * rMax eta B)) := by
      have h1' : newtonRadius d eta B / dMin d eta ≤ dMin d eta / (64 * quadBound d (4 * rMax eta B)) := by
        apply (div_le_iff_pos hDPos).mpr
        have hEq : (dMin d eta / (64 * quadBound d (4 * rMax eta B))) * dMin d eta =
            (dMin d eta) ^ 2 / (64 * quadBound d (4 * rMax eta B)) := by
          rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct, pow_two]; ring1
        rw [hEq]; exact hR0DQ
      have h2' : 16 * (dMin d eta / (64 * quadBound d (4 * rMax eta B))) =
          dMin d eta / (4 * quadBound d (4 * rMax eta B)) := by
        rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct,
          rat_inv_mul (by decide +kernel : (64 : Rational) ≠ 0) hQPos.ne',
          rat_inv_mul (by decide +kernel : (4 : Rational) ≠ 0) hQPos.ne']
        have hC : (16 : Rational) * (64 : Rational)⁻¹ = (4 : Rational)⁻¹ := by decide +kernel
        calc 16 * (dMin d eta * ((64 : Rational)⁻¹ * (quadBound d (4 * rMax eta B))⁻¹))
            = dMin d eta * ((16 * (64 : Rational)⁻¹) * (quadBound d (4 * rMax eta B))⁻¹) := by ring1
        _ = dMin d eta * ((4 : Rational)⁻¹ * (quadBound d (4 * rMax eta B))⁻¹) := by rw [hC]
      exact (mul_le_mul_of_nonneg_left_direct h1' (by decide +kernel)).trans h2'.le
    rw [hSplit]
    calc
      normSq ((z1 - z0) + (-(z2 - z0)))
          ≤ 2 * (normSq (z1 - z0) + normSq (-(z2 - z0))) := normSq_add_le_two _ _
      _ = 2 * (normSq (z1 - z0) + normSq (z2 - z0)) := by rw [normSq_neg]
      _ ≤ 2 * (4 * (newtonRadius d eta B / dMin d eta) + 4 * (newtonRadius d eta B / dMin d eta)) :=
          mul_le_mul_of_nonneg_left_direct (add_le_add_direct hMove1 hMove2) (by decide +kernel)
      _ = 16 * (newtonRadius d eta B / dMin d eta) := by ring1
      _ ≤ dMin d eta / (4 * quadBound d (4 * rMax eta B)) := h16
  have hLip := normSq_sub_le_of_pow_sub hd hEta hz1Min hz1Max hz2Max hClose
  have hPowDiff : normSq (z1 ^ d - z2 ^ d) ≤ dMin d eta * (e1 + e2) / 2 := by
    have hSplit : z1 ^ d - z2 ^ d =
        (z1 ^ d - v.approx δ1 hδ1) + (v.approx δ1 hδ1 - v.approx δ2 hδ2) + (-(z2 ^ d - v.approx δ2 hδ2)) := by
      ring1
    have hW : normSq (v.approx δ1 hδ1 - v.approx δ2 hδ2) ≤ dMin d eta * (e1 + e2) / 24 := by
      have hδ1Le : δ1 ≤ dMin d eta * e1 / 48 := (rat_min_le_right _ _).trans (rat_min_le_right _ _)
      have hδ2Le : δ2 ≤ dMin d eta * e2 / 48 := (rat_min_le_right _ _).trans (rat_min_le_right _ _)
      have h248 : 2 * (dMin d eta * e1 / 48 + dMin d eta * e2 / 48) = dMin d eta * (e1 + e2) / 24 := by
        rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct, div_eq_mul_inv_direct]
        have hC : (2 : Rational) * (48 : Rational)⁻¹ = (24 : Rational)⁻¹ := by decide +kernel
        calc 2 * (dMin d eta * e1 * (48 : Rational)⁻¹ + dMin d eta * e2 * (48 : Rational)⁻¹)
            = dMin d eta * (e1 + e2) * (2 * (48 : Rational)⁻¹) := by ring1
        _ = dMin d eta * (e1 + e2) * (24 : Rational)⁻¹ := by rw [hC]
      exact (v.cauchy δ1 δ2 hδ1 hδ2).trans
        ((mul_le_mul_of_nonneg_left_direct (add_le_add_direct hδ1Le hδ2Le) (by decide +kernel)).trans h248.le)
    have hSum : 3 * (dMin d eta * e1 / 24 + dMin d eta * (e1 + e2) / 24 + dMin d eta * e2 / 24) ≤
        dMin d eta * (e1 + e2) / 2 := by
      rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct, div_eq_mul_inv_direct, div_eq_mul_inv_direct]
      have hC : (3 : Rational) * ((24 : Rational)⁻¹ + (24 : Rational)⁻¹) ≤ (2 : Rational)⁻¹ := by decide +kernel
      calc
        3 * (dMin d eta * e1 * (24 : Rational)⁻¹ + dMin d eta * (e1 + e2) * (24 : Rational)⁻¹ +
            dMin d eta * e2 * (24 : Rational)⁻¹)
            = (3 * ((24 : Rational)⁻¹ + (24 : Rational)⁻¹)) * (dMin d eta * (e1 + e2)) := by ring1
        _ ≤ (2 : Rational)⁻¹ * (dMin d eta * (e1 + e2)) :=
            mul_le_mul_of_nonneg_right_direct hC (mul_nonneg_direct hDPos.le (add_nonneg h1.le h2.le))
        _ = dMin d eta * (e1 + e2) * (2 : Rational)⁻¹ := by ring1
    rw [hSplit]
    exact (normSq_add3_le _ _ _).trans
      ((mul_le_mul_of_nonneg_left_direct
        (add_le_add_direct (add_le_add_direct hRes1 hW) (by rw [normSq_neg]; exact hRes2))
        (by decide +kernel)).trans hSum)
  have hFinal : (4 / dMin d eta) * (dMin d eta * (e1 + e2) / 2) = 2 * (e1 + e2) := by
    rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
    have h42 : (4 : Rational) * (2 : Rational)⁻¹ = 2 := by decide +kernel
    calc
      (4 * (dMin d eta)⁻¹) * (dMin d eta * (e1 + e2) * (2 : Rational)⁻¹)
          = (4 * (2 : Rational)⁻¹) * (dMin d eta * (dMin d eta)⁻¹) * (e1 + e2) := by ring1
      _ = 2 * 1 * (e1 + e2) := by rw [h42, mul_inv_cancel _ hDPos.ne']
      _ = 2 * (e1 + e2) := by ring1
  exact hLip.trans ((mul_le_mul_of_nonneg_left_direct hPowDiff
    (div_pos_direct (by decide +kernel) hDPos).le).trans hFinal.le)

/-- Constructive `d`-th root `BallValue` obtained by quadratic Newton refinement from `z0 : Canonical`
satisfying `NormSqLe (sub (ofGaussian (z0 ^ d)) v) (newtonRadius d eta B / 2)`. -/
def newtonRoot (d : Nat) (hd : 2 ≤ d) (v : BallValue) {eta B : Rational}
    (hEta : 0 < eta) (hB : 1 ≤ B) (hGe : NormSqGe v eta) (hLe : NormSqLe v B)
    (z0 : Canonical) (hInit : NormSqLe (sub (ofGaussian (z0 ^ d)) v) (newtonRadius d eta B / 2)) :
    BallValue where
  approx e he :=
    newtonIter d (v.approx (newtonDelta d eta B e) (newtonDelta_pos hd hEta hB he)) (newtonSteps d eta B e) z0
  cauchy e1 e2 h1 h2 := newtonRoot_cauchy d hd v hEta hB hGe hLe z0 hInit e1 e2 h1 h2

private theorem newtonRoot_approx_eq (d : Nat) (hd : 2 ≤ d) (v : BallValue) {eta B : Rational}
    (hEta : 0 < eta) (hB : 1 ≤ B) (hGe : NormSqGe v eta) (hLe : NormSqLe v B)
    (z0 : Canonical) (hInit : NormSqLe (sub (ofGaussian (z0 ^ d)) v) (newtonRadius d eta B / 2))
    (e : Rational) (he : 0 < e) :
    (newtonRoot d hd v hEta hB hGe hLe z0 hInit).approx e he =
      newtonIter d (v.approx (newtonDelta d eta B e) (newtonDelta_pos hd hEta hB he))
        (newtonSteps d eta B e) z0 := by
  unfold newtonRoot
  rfl

/-- `newtonRoot` satisfies `(newtonRoot ...) ^ d ≈ v`. -/
theorem newtonRoot_pow_eq (d : Nat) (hd : 2 ≤ d) (v : BallValue) {eta B : Rational}
    (hEta : 0 < eta) (hB : 1 ≤ B) (hGe : NormSqGe v eta) (hLe : NormSqLe v B)
    (z0 : Canonical) (hInit : NormSqLe (sub (ofGaussian (z0 ^ d)) v) (newtonRadius d eta B / 2)) :
    ApproxEq (pow (newtonRoot d hd v hEta hB hGe hLe z0 hInit) d) v := by
  let z := newtonRoot d hd v hEta hB hGe hLe z0 hInit
  have hd1 : 1 ≤ d := Nat.le_trans (by decide : 1 ≤ 2) hd
  have hR0Pos : 0 < newtonRadius d eta B := newtonRadius_pos hd hEta
  have hDPos : 0 < dMin d eta := dMin_pos hd1 hEta
  apply approxEq_of_limit
  intro tol hTol
  have hTol9 : 0 < tol / 9 := div_pos_direct hTol (by decide +kernel)
  obtain ⟨δp, hδp, hPow⟩ := pow_approx_close z d (tol / 9) hTol9
  have hPos2 : 0 < 2 + dMin d eta / 24 := by
    calc (0 : Rational) < 2 := by decide +kernel
    _ = 2 + 0 := by ring1
    _ ≤ 2 + dMin d eta / 24 := add_le_add_direct (le_refl _) (div_pos_direct hDPos (by decide +kernel)).le
  let e := min (min δp tol) (min (tol / (2 * dMin d eta)) (tol / (9 * (2 + dMin d eta / 24))))
  have he : 0 < e := rat_lt_min (rat_lt_min hδp hTol)
    (rat_lt_min (div_pos_direct hTol (mul_pos_direct (by decide +kernel) hDPos))
      (div_pos_direct hTol (mul_pos_direct (by decide +kernel) hPos2)))
  refine ⟨e, he, (rat_min_le_left _ _).trans (rat_min_le_right _ _), ?_⟩
  have hδLeR : newtonDelta d eta B e ≤ newtonRadius d eta B / 128 :=
    (rat_min_le_right _ _).trans (rat_min_le_left _ _)
  obtain ⟨hResE, _, _, _⟩ := newtonRoot_step_bounds hd v hEta hB hGe hLe hR0Pos (le_refl _) z0 hInit he hδLeR
  let δ := newtonDelta d eta B e
  let hδ := newtonDelta_pos hd hEta hB he
  have hResE' : normSq ((z.approx e he) ^ d - v.approx δ hδ) ≤ dMin d eta * e / 24 := by
    rw [show z.approx e he = _ from newtonRoot_approx_eq d hd v hEta hB hGe hLe z0 hInit e he]
    exact hResE
  have hResTol : normSq ((z.approx e he) ^ d - v.approx δ hδ) ≤ tol / 9 := by
    have heLe : e ≤ tol / (2 * dMin d eta) := (rat_min_le_right _ _).trans (rat_min_le_left _ _)
    have h1 : dMin d eta * e ≤ tol / 2 := by
      have h := mul_le_mul_of_nonneg_left_direct heLe hDPos.le
      rwa [mul_div_left_cancel (by decide +kernel) hDPos.ne'] at h
    have h2 : dMin d eta * e / 24 ≤ (tol / 2) / 24 :=
      (div_le_iff_pos (by decide +kernel : (0 : Rational) < 24)).mpr
        (by rw [div_mul_cancel_of_ne _ 24 (by decide +kernel)]; exact h1)
    have h3 : (tol / 2) / 24 ≤ tol / 9 := by
      rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct, div_eq_mul_inv_direct]
      have hC : (2 : Rational)⁻¹ * (24 : Rational)⁻¹ ≤ (9 : Rational)⁻¹ := by decide +kernel
      calc tol * (2 : Rational)⁻¹ * (24 : Rational)⁻¹ = ((2 : Rational)⁻¹ * (24 : Rational)⁻¹) * tol := by ring1
      _ ≤ (9 : Rational)⁻¹ * tol := mul_le_mul_of_nonneg_right_direct hC hTol.le
      _ = tol * (9 : Rational)⁻¹ := by ring1
    exact hResE'.trans (h2.trans h3)
  have hVClose : normSq (v.approx δ hδ - v.approx e he) ≤ tol / 9 := by
    have hδLe : δ ≤ dMin d eta * e / 48 := (rat_min_le_right _ _).trans (rat_min_le_right _ _)
    have h2Sum : 2 * (δ + e) ≤ (2 + dMin d eta / 24) * e := by
      have h248 : 2 * (dMin d eta * e / 48) = (dMin d eta / 24) * e := by
        rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
        have hC : (2 : Rational) * (48 : Rational)⁻¹ = (24 : Rational)⁻¹ := by decide +kernel
        calc 2 * (dMin d eta * e * (48 : Rational)⁻¹) = dMin d eta * (2 * (48 : Rational)⁻¹) * e := by ring1
        _ = dMin d eta * (24 : Rational)⁻¹ * e := by rw [hC]
      calc 2 * (δ + e) ≤ 2 * (dMin d eta * e / 48 + e) :=
            mul_le_mul_of_nonneg_left_direct (add_le_add_direct hδLe (le_refl _)) (by decide +kernel)
      _ = 2 * (dMin d eta * e / 48) + 2 * e := by ring1
      _ = (dMin d eta / 24) * e + 2 * e := by rw [h248]
      _ = (2 + dMin d eta / 24) * e := by ring1
    have heLe : e ≤ tol / (9 * (2 + dMin d eta / 24)) := (rat_min_le_right _ _).trans (rat_min_le_right _ _)
    have hScale : (2 + dMin d eta / 24) * e ≤ tol / 9 := by
      have h := mul_le_mul_of_nonneg_left_direct heLe hPos2.le
      rwa [mul_div_left_cancel (by decide +kernel) hPos2.ne'] at h
    exact (v.cauchy δ e hδ he).trans (h2Sum.trans hScale)
  have hSplit : (pow z d).approx e he - v.approx e he =
      ((pow z d).approx e he - (z.approx e he) ^ d) +
      ((z.approx e he) ^ d - v.approx δ hδ) +
      (v.approx δ hδ - v.approx e he) := by ring1
  have hBound : 3 * (tol / 9 + tol / 9 + tol / 9) = tol := by
    rw [div_eq_mul_inv_direct]
    have hC : (3 : Rational) * ((9 : Rational)⁻¹ + (9 : Rational)⁻¹ + (9 : Rational)⁻¹) = 1 := by decide +kernel
    calc
      3 * (tol * (9 : Rational)⁻¹ + tol * (9 : Rational)⁻¹ + tol * (9 : Rational)⁻¹)
          = (3 * ((9 : Rational)⁻¹ + (9 : Rational)⁻¹ + (9 : Rational)⁻¹)) * tol := by ring1
      _ = 1 * tol := by rw [hC]
      _ = tol := by ring1
  rw [hSplit]
  exact (normSq_add3_le _ _ _).trans
    ((mul_le_mul_of_nonneg_left_direct
      (add_le_add_direct (add_le_add_direct (hPow e he ((rat_min_le_left _ _).trans (rat_min_le_left _ _)))
        hResTol) hVClose)
      (by decide +kernel)).trans hBound.le)

/-- `newtonRoot` stays within squared distance `4 * (newtonRadius d eta B / dMin d eta)` of `z0`. -/
theorem newtonRoot_close (d : Nat) (hd : 2 ≤ d) (v : BallValue) {eta B : Rational}
    (hEta : 0 < eta) (hB : 1 ≤ B) (hGe : NormSqGe v eta) (hLe : NormSqLe v B)
    (z0 : Canonical) (hInit : NormSqLe (sub (ofGaussian (z0 ^ d)) v) (newtonRadius d eta B / 2)) :
    NormSqLe (sub (newtonRoot d hd v hEta hB hGe hLe z0 hInit) (ofGaussian z0))
      (4 * (newtonRadius d eta B / dMin d eta)) := by
  have hR0Pos : 0 < newtonRadius d eta B := newtonRadius_pos hd hEta
  intro tol hTol
  refine ⟨1, by decide +kernel, fun e he _ => ?_⟩
  have he4 : 0 < e / 4 := div_pos_direct he (by decide +kernel)
  have hδLeR : newtonDelta d eta B (e / 4) ≤ newtonRadius d eta B / 128 :=
    (rat_min_le_right _ _).trans (rat_min_le_left _ _)
  obtain ⟨_, hMove, _, _⟩ := newtonRoot_step_bounds hd v hEta hB hGe hLe hR0Pos (le_refl _) z0 hInit he4 hδLeR
  change normSq ((newtonRoot d hd v hEta hB hGe hLe z0 hInit).approx (e / 4) he4 + (-z0)) ≤
      4 * (newtonRadius d eta B / dMin d eta) + tol
  rw [← Gaussian.Basic.sub_eq_add_neg]
  exact hMove.trans (by
    calc 4 * (newtonRadius d eta B / dMin d eta) = 4 * (newtonRadius d eta B / dMin d eta) + 0 := by ring1
    _ ≤ 4 * (newtonRadius d eta B / dMin d eta) + tol := add_le_add_direct (le_refl _) hTol.le)

/-- Tighter displacement bound when the initial residual is bounded by a smaller `r ≤ newtonRadius d eta B`. -/
theorem newtonRoot_close_of_res (d : Nat) (hd : 2 ≤ d) (v : BallValue) {eta B r : Rational}
    (hEta : 0 < eta) (hB : 1 ≤ B) (hGe : NormSqGe v eta) (hLe : NormSqLe v B)
    (hr : 0 < r) (hrLe : r ≤ newtonRadius d eta B)
    (z0 : Canonical) (hInit : NormSqLe (sub (ofGaussian (z0 ^ d)) v) (r / 2)) :
    NormSqLe (sub (newtonRoot d hd v hEta hB hGe hLe z0
        (BallValue.NormSqLe.mono hInit (by
          rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
          exact mul_le_mul_of_nonneg_right_direct hrLe (by decide +kernel)))) (ofGaussian z0))
      (4 * (r / dMin d eta)) := by
  have hd1 : 1 ≤ d := Nat.le_trans (by decide : 1 ≤ 2) hd
  have hDPos : 0 < dMin d eta := dMin_pos hd1 hEta
  intro tol hTol
  let eBound := r / dMin d eta
  have heBoundPos : 0 < eBound := div_pos_direct hr hDPos
  refine ⟨eBound, heBoundPos, fun e he hle => ?_⟩
  have he4 : 0 < e / 4 := div_pos_direct he (by decide +kernel)
  have hδLeR : newtonDelta d eta B (e / 4) ≤ r / 128 := by
    have h1 : newtonDelta d eta B (e / 4) ≤ dMin d eta * (e / 4) / 48 :=
      (rat_min_le_right _ _).trans (rat_min_le_right _ _)
    have hDE : dMin d eta * e ≤ r := by
      have h := mul_le_mul_of_nonneg_left_direct hle hDPos.le
      change dMin d eta * e ≤ dMin d eta * (r / dMin d eta) at h
      rwa [_root_.mul_comm (dMin d eta) (r / dMin d eta), div_mul_cancel_of_ne r (dMin d eta) hDPos.ne'] at h
    have h2 : dMin d eta * (e / 4) / 48 ≤ r / 128 := by
      rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct, div_eq_mul_inv_direct]
      have hC : (4 : Rational)⁻¹ * (48 : Rational)⁻¹ ≤ (128 : Rational)⁻¹ := by decide +kernel
      calc
        dMin d eta * (e * (4 : Rational)⁻¹) * (48 : Rational)⁻¹
            = (dMin d eta * e) * ((4 : Rational)⁻¹ * (48 : Rational)⁻¹) := by ring1
        _ ≤ r * ((4 : Rational)⁻¹ * (48 : Rational)⁻¹) :=
            mul_le_mul_of_nonneg_right_direct hDE (by decide +kernel)
        _ ≤ r * (128 : Rational)⁻¹ := mul_le_mul_of_nonneg_left_direct hC hr.le
    exact h1.trans h2
  obtain ⟨_, hMove, _, _⟩ := newtonRoot_step_bounds hd v hEta hB hGe hLe hr hrLe z0 hInit he4 hδLeR
  change normSq ((newtonRoot d hd v hEta hB hGe hLe z0 _).approx (e / 4) he4 + (-z0)) ≤
      4 * (r / dMin d eta) + tol
  rw [← Gaussian.Basic.sub_eq_add_neg]
  exact hMove.trans (by
    calc 4 * (r / dMin d eta) = 4 * (r / dMin d eta) + 0 := by ring1
    _ ≤ 4 * (r / dMin d eta) + tol := add_le_add_direct (le_refl _) hTol.le)

/-! ## Uniqueness and ratio preservation for `d`-th roots -/

private theorem pow_mul_ball (x y : BallValue) (d : Nat) :
    ApproxEq (pow (mul x y) d) (mul (pow x d) (pow y d)) := by
  induction d with
  | zero => exact approxEq_symm (BallValue.one_mul one)
  | succ k ih =>
      have h1 := BallValue.mul_congr ih (approxEq_refl (mul x y))
      have h2 : ApproxEq (mul (mul (pow x k) (pow y k)) (mul x y))
          (mul (mul (pow x k) x) (mul (pow y k) y)) := by
        have s1 := BallValue.mul_assoc (pow x k) (pow y k) (mul x y)
        have s2 : ApproxEq (mul (pow y k) (mul x y)) (mul x (mul (pow y k) y)) :=
          approxEq_trans (approxEq_symm (BallValue.mul_assoc (pow y k) x y))
            (approxEq_trans (BallValue.mul_congr (BallValue.mul_comm (pow y k) x) (approxEq_refl y))
              (BallValue.mul_assoc x (pow y k) y))
        exact approxEq_trans s1
          (approxEq_trans (BallValue.mul_congr (approxEq_refl (pow x k)) s2)
            (approxEq_symm (BallValue.mul_assoc (pow x k) x (mul (pow y k) y))))
      exact approxEq_trans h1 h2

private theorem pow_one_ball (d : Nat) : ApproxEq (pow one d) one := by
  induction d with
  | zero => exact approxEq_refl one
  | succ k ih => exact approxEq_trans (BallValue.mul_congr ih (approxEq_refl one)) (BallValue.one_mul one)

private theorem right_distrib_ball (x y z : BallValue) :
    ApproxEq (mul (add x y) z) (add (mul x z) (mul y z)) :=
  approxEq_trans (BallValue.mul_comm (add x y) z)
    (approxEq_trans (ringEval.arithmetic.left_distrib z x y)
      (BallValue.add_congr (BallValue.mul_comm z x) (BallValue.mul_comm z y)))

/-- Maximum squared displacement `ratioMoveBound d eta B` under which two `d`-th root branches
transported between nearby nonzero values automatically preserve their exact ratio. -/
@[expose] def ratioMoveBound (d : Nat) (eta B : Rational) : Rational :=
  (min 1 eta) ^ 2 / (2 * max 1 B * ((d - 1 : Nat) : Rational) ^ 2)

/-- `0 < ratioMoveBound d eta B` whenever `2 ≤ d` and `0 < eta`. -/
theorem ratioMoveBound_pos {d : Nat} (hd : 2 ≤ d) {eta B : Rational} (hEta : 0 < eta) :
    0 < ratioMoveBound d eta B := by
  have hm : 0 < min 1 eta := rat_lt_min (by decide +kernel) hEta
  have hM : 0 < max 1 B := lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1) (rat_le_max_left 1 B)
  have hd1 : 0 < ((d - 1 : Nat) : Rational) := natCast_pos_direct (Nat.sub_pos_of_lt hd)
  exact div_pos_direct (by rw [pow_two]; exact mul_pos_direct hm hm)
    (mul_pos_direct (mul_pos_direct (by decide +kernel) hM) (by rw [pow_two]; exact mul_pos_direct hd1 hd1))

/-- Uniqueness of `d`-th roots in a ball: if `x ^ d ≈ v`, `y ^ d ≈ v`, `NormSqGe v eta` (`0 < eta`),
and `NormSqLe (sub x y) (min 1 eta / ((d - 1) ^ 2))`, then `ApproxEq x y`. -/
theorem unique_dth_root_in_ball {d : Nat} (hd : 2 ≤ d) {v x y : BallValue} {eta : Rational}
    (hEta : 0 < eta) (hGe : NormSqGe v eta)
    (hx : ApproxEq (pow x d) v) (hy : ApproxEq (pow y d) v)
    (hClose : NormSqLe (sub x y) (min 1 eta / (((d - 1 : Nat) : Rational) ^ 2))) :
    ApproxEq x y := by
  have hd1 : 1 ≤ d := Nat.le_trans (by decide : 1 ≤ 2) hd
  have hmPos : 0 < min 1 eta := rat_lt_min (by decide +kernel) hEta
  have hd1Pos : 0 < ((d - 1 : Nat) : Rational) := natCast_pos_direct (Nat.sub_pos_of_lt hd)
  have hd1SqPos : 0 < ((d - 1 : Nat) : Rational) ^ 2 := by rw [pow_two]; exact mul_pos_direct hd1Pos hd1Pos
  have hyGe : NormSqGe y (min 1 eta) :=
    normSqGe_of_pow_ge hd1 hEta (BallValue.NormSqGe.congr (approxEq_symm hy) hGe)
  let yi := inv y hmPos hyGe
  have hyInv : ApproxEq (mul y yi) one := mul_inv_cancel_ball y hmPos hyGe
  let w := mul x yi
  have hwPow : ApproxEq (pow w d) one := by
    have h1 := pow_mul_ball x yi d
    have h2 : ApproxEq (mul (pow x d) (pow yi d)) (mul (pow y d) (pow yi d)) :=
      BallValue.mul_congr (approxEq_trans hx (approxEq_symm hy)) (approxEq_refl _)
    have h3 : ApproxEq (mul (pow y d) (pow yi d)) (pow (mul y yi) d) := approxEq_symm (pow_mul_ball y yi d)
    have h4 : ApproxEq (pow (mul y yi) d) (pow one d) := ringEval.pow_congr hyInv d
    exact approxEq_trans h1 (approxEq_trans h2 (approxEq_trans h3 (approxEq_trans h4 (pow_one_ball d))))
  have hwSub : ApproxEq (sub w one) (mul (sub x y) yi) :=
    approxEq_trans (BallValue.sub_congr (approxEq_refl w) (approxEq_symm hyInv))
      (approxEq_symm (sub_mul x y yi))
  have hwLe : NormSqLe (sub w one) (1 / (((d - 1 : Nat) : Rational) ^ 2)) := by
    have hM := BallValue.NormSqLe.mul (div_pos_direct hmPos hd1SqPos).le (div_pos_direct (by decide +kernel) hmPos).le
      hClose (NormSqLe.inv y hmPos hyGe)
    have hEq : (min 1 eta / (((d - 1 : Nat) : Rational) ^ 2)) * (1 / min 1 eta) =
        1 / (((d - 1 : Nat) : Rational) ^ 2) := by
      rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct, div_eq_mul_inv_direct]
      calc (min 1 eta * (((d - 1 : Nat) : Rational) ^ 2)⁻¹) * (1 * (min 1 eta)⁻¹)
          = (min 1 eta * (min 1 eta)⁻¹) * (1 * (((d - 1 : Nat) : Rational) ^ 2)⁻¹) := by ring1
      _ = 1 * (1 * (((d - 1 : Nat) : Rational) ^ 2)⁻¹) := by rw [mul_inv_cancel _ hmPos.ne']
      _ = 1 * (((d - 1 : Nat) : Rational) ^ 2)⁻¹ := by ring1
    rw [hEq] at hM
    exact BallValue.NormSqLe.congr (approxEq_symm hwSub) hM
  have hwOne : ApproxEq w one := by
    apply ringEval.eqv_of_sub_zero
    apply isZero_of_not_not
    intro hNeZ
    have hNe : ¬ ApproxEq w one := fun hEq =>
      hNeZ (approxEq_trans (BallValue.sub_congr hEq (approxEq_refl one)) (BallValue.sub_self one))
    have hGeW := root_of_unity_sep hd hwPow hNe
    have hLt : 1 / (((d - 1 : Nat) : Rational) ^ 2) < 4 / (((d - 1 : Nat) : Rational) ^ 2) := by
      rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
      exact mul_lt_mul_of_pos_right_direct (by decide +kernel : (1 : Rational) < 4) (inv_pos_direct hd1SqPos)
    exact false_of_normSqLe_and_normSqGe hLt hwLe hGeW
  have hXY : ApproxEq (mul w y) (mul one y) := BallValue.mul_congr hwOne (approxEq_refl y)
  have hWY : ApproxEq (mul w y) x :=
    approxEq_trans (BallValue.mul_assoc x yi y)
      (approxEq_trans (BallValue.mul_congr (approxEq_refl x)
        (approxEq_trans (BallValue.mul_comm yi y) hyInv)) (ringEval.mul_one x))
  exact approxEq_trans (approxEq_symm hWY) (approxEq_trans hXY (BallValue.one_mul y))

/-- Ratio preservation under small `d`-th root continuation: if `(x1, y1)` are `d`-th roots of `v1`,
`(x2, y2)` are `d`-th roots of `v2`, both `v1, v2` lie in `[eta, B]`, and both branches move by at most
`ratioMoveBound d eta B`, then `x2 * y1 ≈ x1 * y2`. -/
theorem transport_preserves_ratio {d : Nat} (hd : 2 ≤ d) {v1 v2 x1 y1 x2 y2 : BallValue} {eta B : Rational}
    (hEta : 0 < eta) (hB : 1 ≤ B)
    (hv1Ge : NormSqGe v1 eta) (hv1Le : NormSqLe v1 B)
    (hv2Ge : NormSqGe v2 eta) (_hv2Le : NormSqLe v2 B)
    (hx1 : ApproxEq (pow x1 d) v1) (hy1 : ApproxEq (pow y1 d) v1)
    (hx2 : ApproxEq (pow x2 d) v2) (hy2 : ApproxEq (pow y2 d) v2)
    (hMoveX : NormSqLe (sub x2 x1) (ratioMoveBound d eta B))
    (hMoveY : NormSqLe (sub y2 y1) (ratioMoveBound d eta B)) :
    ApproxEq (mul x2 y1) (mul x1 y2) := by
  have hd1 : 1 ≤ d := Nat.le_trans (by decide : 1 ≤ 2) hd
  have hmPos : 0 < min 1 eta := rat_lt_min (by decide +kernel) hEta
  have hMPos : 0 < max 1 B := lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1) (rat_le_max_left 1 B)
  have hBNN : (0 : Rational) ≤ B := (by decide +kernel : (0 : Rational) ≤ 1).trans hB
  have hd1Pos : 0 < ((d - 1 : Nat) : Rational) := natCast_pos_direct (Nat.sub_pos_of_lt hd)
  have hd1SqPos : 0 < ((d - 1 : Nat) : Rational) ^ 2 := by rw [pow_two]; exact mul_pos_direct hd1Pos hd1Pos
  have hx1Ge : NormSqGe x1 (min 1 eta) :=
    normSqGe_of_pow_ge hd1 hEta (BallValue.NormSqGe.congr (approxEq_symm hx1) hv1Ge)
  have hy2Ge : NormSqGe y2 (min 1 eta) :=
    normSqGe_of_pow_ge hd1 hEta (BallValue.NormSqGe.congr (approxEq_symm hy2) hv2Ge)
  have hx1Le : NormSqLe x1 (max 1 B) :=
    normSqLe_of_pow_le hd1 hBNN (BallValue.NormSqLe.congr (approxEq_symm hx1) hv1Le)
  have hy1Le : NormSqLe y1 (max 1 B) :=
    normSqLe_of_pow_le hd1 hBNN (BallValue.NormSqLe.congr (approxEq_symm hy1) hv1Le)
  let x1i := inv x1 hmPos hx1Ge
  let y2i := inv y2 hmPos hy2Ge
  have hx1Inv : ApproxEq (mul x1 x1i) one := mul_inv_cancel_ball x1 hmPos hx1Ge
  have hy2Inv : ApproxEq (mul y2 y2i) one := mul_inv_cancel_ball y2 hmPos hy2Ge
  let invProd := mul x1i y2i
  have hProdInv : ApproxEq (mul (mul x1 y2) invProd) one := by
    have s1 := BallValue.mul_assoc x1 y2 (mul x1i y2i)
    have s2 : ApproxEq (mul y2 (mul x1i y2i)) (mul x1i (mul y2 y2i)) :=
      approxEq_trans (approxEq_symm (BallValue.mul_assoc y2 x1i y2i))
        (approxEq_trans (BallValue.mul_congr (BallValue.mul_comm y2 x1i) (approxEq_refl y2i))
          (BallValue.mul_assoc x1i y2 y2i))
    have s3 : ApproxEq (mul x1 (mul x1i (mul y2 y2i))) (mul (mul x1 x1i) (mul y2 y2i)) :=
      approxEq_symm (BallValue.mul_assoc x1 x1i (mul y2 y2i))
    exact approxEq_trans s1 (approxEq_trans (BallValue.mul_congr (approxEq_refl x1) s2)
      (approxEq_trans s3 (approxEq_trans (BallValue.mul_congr hx1Inv hy2Inv) (BallValue.one_mul one))))
  let w := mul (mul x2 y1) invProd
  have hwPow : ApproxEq (pow w d) one := by
    have hNum : ApproxEq (pow (mul x2 y1) d) (pow (mul x1 y2) d) :=
      approxEq_trans (pow_mul_ball x2 y1 d)
        (approxEq_trans (BallValue.mul_congr hx2 hy1)
          (approxEq_trans (BallValue.mul_comm v2 v1)
            (approxEq_trans (BallValue.mul_congr (approxEq_symm hx1) (approxEq_symm hy2))
              (approxEq_symm (pow_mul_ball x1 y2 d)))))
    have h1 := pow_mul_ball (mul x2 y1) invProd d
    have h2 := BallValue.mul_congr hNum (approxEq_refl (pow invProd d))
    have h3 := approxEq_symm (pow_mul_ball (mul x1 y2) invProd d)
    have h4 := ringEval.pow_congr hProdInv d
    exact approxEq_trans h1 (approxEq_trans h2 (approxEq_trans h3 (approxEq_trans h4 (pow_one_ball d))))
  have hwSub : ApproxEq (sub w one) (mul (sub (mul x2 y1) (mul x1 y2)) invProd) :=
    approxEq_trans (BallValue.sub_congr (approxEq_refl w) (approxEq_symm hProdInv))
      (approxEq_symm (sub_mul (mul x2 y1) (mul x1 y2) invProd))
  have hDiffId : ApproxEq (sub (mul x2 y1) (mul x1 y2))
      (add (mul (sub x2 x1) y1) (mul x1 (sub y1 y2))) := by
    have hCancel : ApproxEq (add (sub (mul x2 y1) (mul x1 y1)) (sub (mul x1 y1) (mul x1 y2)))
        (sub (mul x2 y1) (mul x1 y2)) := by
      have s1 := BallValue.add_assoc (mul x2 y1) (neg (mul x1 y1)) (add (mul x1 y1) (neg (mul x1 y2)))
      have s2 : ApproxEq (add (neg (mul x1 y1)) (add (mul x1 y1) (neg (mul x1 y2)))) (neg (mul x1 y2)) :=
        approxEq_trans (approxEq_symm (BallValue.add_assoc (neg (mul x1 y1)) (mul x1 y1) (neg (mul x1 y2))))
          (approxEq_trans
            (BallValue.add_congr (approxEq_trans (BallValue.add_comm _ _) (BallValue.sub_self _)) (approxEq_refl _))
            (BallValue.zero_add _))
      exact approxEq_trans s1 (BallValue.add_congr (approxEq_refl _) s2)
    exact approxEq_symm (approxEq_trans (BallValue.add_congr (sub_mul x2 x1 y1) (mul_sub x1 y1 y2)) hCancel)
  let U := ratioMoveBound d eta B
  have hUPos : 0 < U := ratioMoveBound_pos hd hEta
  have hMoveYRev : NormSqLe (sub y1 y2) U :=
    BallValue.NormSqLe.congr (BallValue.neg_sub y2 y1) (BallValue.NormSqLe.neg hMoveY)
  have hDiffLe : NormSqLe (sub (mul x2 y1) (mul x1 y2)) (4 * max 1 B * U) := by
    have hT1 := BallValue.NormSqLe.mul hUPos.le hMPos.le hMoveX hy1Le
    have hT2 := BallValue.NormSqLe.mul hMPos.le hUPos.le hx1Le hMoveYRev
    have hSum := BallValue.NormSqLe.add hT1 hT2
    have hEq : 2 * (U * max 1 B + max 1 B * U) = 4 * max 1 B * U := by ring1
    rw [hEq] at hSum
    exact BallValue.NormSqLe.congr (approxEq_symm hDiffId) hSum
  have hInvLe : NormSqLe invProd (1 / (min 1 eta) ^ 2) := by
    have h1 := BallValue.NormSqLe.mul (div_pos_direct (by decide +kernel) hmPos).le
      (div_pos_direct (by decide +kernel) hmPos).le
      (NormSqLe.inv x1 hmPos hx1Ge) (NormSqLe.inv y2 hmPos hy2Ge)
    have hEq : (1 / min 1 eta) * (1 / min 1 eta) = 1 / (min 1 eta) ^ 2 := by
      rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct, pow_two, rat_inv_mul hmPos.ne' hmPos.ne']
      ring1
    rwa [hEq] at h1
  have hwLe : NormSqLe (sub w one) (2 / (((d - 1 : Nat) : Rational) ^ 2)) := by
    have hM := BallValue.NormSqLe.mul
      (mul_nonneg_direct (mul_nonneg_direct (by decide +kernel) hMPos.le) hUPos.le)
      (div_pos_direct (by decide +kernel) (by rw [pow_two]; exact mul_pos_direct hmPos hmPos)).le
      hDiffLe hInvLe
    have hEq : (4 * max 1 B * U) * (1 / (min 1 eta) ^ 2) = 2 / (((d - 1 : Nat) : Rational) ^ 2) := by
      change (4 * max 1 B * ((min 1 eta) ^ 2 / (2 * max 1 B * ((d - 1 : Nat) : Rational) ^ 2))) *
          (1 / (min 1 eta) ^ 2) = 2 / (((d - 1 : Nat) : Rational) ^ 2)
      have hmSqPos : 0 < (min 1 eta) ^ 2 := by rw [pow_two]; exact mul_pos_direct hmPos hmPos
      have h2MPos : 0 < 2 * max 1 B := mul_pos_direct (by decide +kernel) hMPos
      have h42M : 4 * max 1 B * (2 * max 1 B)⁻¹ = 2 := by
        calc 4 * max 1 B * (2 * max 1 B)⁻¹ = 2 * ((2 * max 1 B) * (2 * max 1 B)⁻¹) := by ring1
        _ = 2 * 1 := by rw [mul_inv_cancel _ h2MPos.ne']
        _ = 2 := by ring1
      rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct, div_eq_mul_inv_direct,
        rat_inv_mul h2MPos.ne' hd1SqPos.ne']
      calc
        4 * max 1 B * ((min 1 eta) ^ 2 * ((2 * max 1 B)⁻¹ * (((d - 1 : Nat) : Rational) ^ 2)⁻¹)) *
            (1 * ((min 1 eta) ^ 2)⁻¹)
            = (4 * max 1 B * (2 * max 1 B)⁻¹) * ((min 1 eta) ^ 2 * ((min 1 eta) ^ 2)⁻¹) *
              (((d - 1 : Nat) : Rational) ^ 2)⁻¹ := by ring1
        _ = 2 * 1 * (((d - 1 : Nat) : Rational) ^ 2)⁻¹ := by rw [h42M, mul_inv_cancel _ hmSqPos.ne']
        _ = 2 * (((d - 1 : Nat) : Rational) ^ 2)⁻¹ := by ring1
    rw [hEq] at hM
    exact BallValue.NormSqLe.congr (approxEq_symm hwSub) hM
  have hwOne : ApproxEq w one := by
    apply ringEval.eqv_of_sub_zero
    apply isZero_of_not_not
    intro hNeZ
    have hNe : ¬ ApproxEq w one := fun hEq =>
      hNeZ (approxEq_trans (BallValue.sub_congr hEq (approxEq_refl one)) (BallValue.sub_self one))
    have hGeW := root_of_unity_sep hd hwPow hNe
    have hLt : 2 / (((d - 1 : Nat) : Rational) ^ 2) < 4 / (((d - 1 : Nat) : Rational) ^ 2) := by
      rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
      exact mul_lt_mul_of_pos_right_direct (by decide +kernel : (2 : Rational) < 4) (inv_pos_direct hd1SqPos)
    exact false_of_normSqLe_and_normSqGe hLt hwLe hGeW
  have h1 := BallValue.mul_congr hwOne (approxEq_refl (mul x1 y2))
  have hL : ApproxEq (mul w (mul x1 y2)) (mul x2 y1) :=
    approxEq_trans (BallValue.mul_assoc (mul x2 y1) invProd (mul x1 y2))
      (approxEq_trans (BallValue.mul_congr (approxEq_refl (mul x2 y1))
        (approxEq_trans (BallValue.mul_comm invProd (mul x1 y2)) hProdInv)) (ringEval.mul_one _))
  exact approxEq_trans (approxEq_symm hL) (approxEq_trans h1 (BallValue.one_mul _))

end Purelib.Algebra.Radical.Newton
