module

public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Bounds.Abs
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Geometry.Rational.Plane.Turn.Differential.Gaussian
import Purelib.Geometry.Surfaces.GaussBonnet
public import Purelib.Topology.Chern.Analytic.LogarithmBridge
public import Purelib.Topology.Chern.DiscreteChern
public import Purelib.Topology.Chern.TorusGrid
import Purelib.Approximation.Rational.Request.Square
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Continuous Berry-connection holonomy comparison and Gauss–Bonnet bridge

Connects the discrete rational plaquette holonomy (`LogarithmBridge`) to:
1. the exact rational Berry connection 1-form `berryConnection v dv = Im ⟨v, dv⟩ / ⟨v, v⟩`
   and `Purelib.Geometry.Rational.Plane.Turn.Differential.Gaussian.quotient_imaginary`;
2. quantitative `O(1/M)` convergence of the subdivided discrete parallel-transport phase
   `∑_k Im log ⟨v(t_k), v(t_{k+1})⟩` to the continuous Berry-connection line integral
   `∑_k (1/M) berryConnection (v(t_k)) (v₁ - v₀)` on any nonvanishing linear rational frame
   segment;
3. direct period-normalized Chern identification through `Purelib.Geometry.Surfaces.GaussBonnet`
   (`Period.Budget.paidPeriodEuler`), matching the closed-torus Stokes cancellation of
   plaquette curvature against boundary connection integrals.
-/

namespace Purelib.Topology.Chern.Analytic.BerryHolonomy

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ sumFin_congr sumFin_add sumFin_mul_left)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Approximation.Rational.Request.Square (pairTarget pairTarget_pos)
open Purelib.Data.Gaussian.Basic (Canonical conj)
open Purelib.Data.Gaussian.Scale (scale)
open Purelib.Data.Rat
open Purelib.Data.Rat.Bounds.Abs
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane.Metric.Turning.Period.Budget (paidPeriodEuler)
open Purelib.Geometry.Rational.Plane.Turn.Differential (eta)
open Purelib.Geometry.Rational.Plane.Turn.Differential.Gaussian (quotient_imaginary)
open Purelib.Topology.Chern.Analytic.LogarithmBridge
open Purelib.Topology.Chern.DiscreteChern
open Purelib.Topology.Chern.TorusGrid

/-! ## Section 1: Berry connection 1-form and turning-differential identity -/

public section

/-- Exact Hermitian inner product `⟨v, w⟩ = ∑_i conj(v_i) * w_i` on `ℚ(i)^n`. -/
@[expose] def innerProd {n : Nat} (v w : Fin n → Canonical) : Canonical :=
  sumFin (fun i => conj (v i) * w i)

/-- Continuous Berry connection 1-form `A(v, dv) = Im ⟨v, dv⟩ / Re ⟨v, v⟩`. -/
@[expose] def berryConnection {n : Nat} (v dv : Fin n → Canonical) : Rational :=
  (innerProd v dv).im / (innerProd v v).re

/-- Linear interpolation `v(t) = (1 - t) v₀ + t v₁` between two rational frame vectors. -/
@[expose] def segmentFrame {n : Nat} (v₀ v₁ : Fin n → Canonical) (t : Rational) : Fin n → Canonical :=
  fun i => scale (1 - t) (v₀ i) + scale t (v₁ i)

/-- Discrete parallel-transport phase along `M` uniform steps of the linear frame segment
`v₀ → v₁`, evaluated at chart depth `n` on each link. -/
@[expose] def discreteEdgePhase {d : Nat} (v₀ v₁ : Fin d → Canonical) (M n : Nat) : Rational :=
  if M = 0 then 0
  else
    finSumRat (fun k : Fin M =>
      let t0 : Rational := (k.val : Rational) / (M : Rational)
      let t1 : Rational := ((k.val + 1 : Nat) : Rational) / (M : Rational)
      principalImLog (innerProd (segmentFrame v₀ v₁ t0) (segmentFrame v₀ v₁ t1)) n)

/-- Continuous Berry-connection Riemann line integral along `M` uniform steps of `v₀ → v₁`. -/
@[expose] def continuousEdgeIntegral {d : Nat} (v₀ v₁ : Fin d → Canonical) (M : Nat) : Rational :=
  if M = 0 then 0
  else
    finSumRat (fun k : Fin M =>
      let t0 : Rational := (k.val : Rational) / (M : Rational)
      (1 / (M : Rational)) *
        berryConnection (segmentFrame v₀ v₁ t0) (fun i => v₁ i - v₀ i))

/-- For a 1-component frame `v = (z)` with tangent `dv = (dz)`, the Berry connection 1-form
equals the parameter-one rational turning form `eta ⟨z.re, z.im⟩ ⟨dz.re, dz.im⟩` from
`Purelib.Geometry.Rational.Plane.Turn.Differential.Gaussian`. -/
theorem berryConnection_rank1_eq_eta (z dz : Canonical) :
    berryConnection (fun _ : Fin 1 => z) (fun _ : Fin 1 => dz) =
      eta (⟨z.re, z.im⟩ : Pair Rational 1) ⟨dz.re, dz.im⟩ := by
  rw [← quotient_imaginary]
  unfold berryConnection innerProd
  rw [sumFin_succ, sumFin_succ]
  have hz0 : ∀ f : Fin 0 → Canonical, sumFin f = 0 := fun _ => rfl
  rw [hz0, hz0]
  change (conj z * dz + 0).im / (conj z * z + 0).re =
    dz.re * (-z.im / z.normSq) + dz.im * (z.re / z.normSq)
  have hnum : (conj z * dz + 0).im = z.re * dz.im - z.im * dz.re := by
    change (z.re * dz.im + (-z.im) * dz.re) + 0 = _
    ring1
  have hden : (conj z * z + 0).re = z.normSq := by
    change (z.re * z.re - (-z.im) * z.im) + 0 = z.re * z.re + z.im * z.im
    ring1
  rw [hnum, hden, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
    Fraction.Field.div_eq_mul_inv_direct]
  ring1

end

/-! ## Section 2: Positive-scaling invariance and small-step `Im log(1 + w)` bound -/

/-- Positive radial scaling preserves the finite principal argument at every depth. -/
public theorem principalImLog_posScale {r : Rational} (hr : 0 < r) (z : Canonical) (n : Nat) :
    principalImLog (scale r z) n = principalImLog z n := by
  rw [← Purelib.Data.Gaussian.Scale.scalar_mul_eq_scale]
  exact PrincipalLogarithm.argument_scale z hr n

/-- Throughout the eastern sector with real part at least one half, the principal argument at any
finite depth linearizes the imaginary displacement with a cubic remainder of coefficient eleven quarters. -/
public theorem smallStep_imLog_close_im (w : Canonical)
    (east : 1 / 2 ≤ 1 + w.re) (transverse : Fraction.abs w.im ≤ 1 + w.re) (n : Nat) :
    Fraction.abs (principalImLog (1 + w) n - w.im) ≤
      2 * Fraction.abs w.im * Fraction.abs w.re + (11 / 4) * Fraction.abs w.im ^ 3 := by
  have re : (1 + w).re = 1 + w.re := rfl
  have im : (1 + w).im = w.im := by change 0 + w.im = w.im; ring1
  have hor : (1 + w).im ^ 2 ≤ (1 + w).re ^ 2 := by
    rw [im, re, ← abs_sq_direct w.im]
    exact Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) transverse 2
  have estimate := PrincipalLogarithm.argument_east_error (z := 1 + w) east hor n
  rw [im, re, show 1 - (1 + w.re) = -w.re by ring1, abs_neg_direct] at estimate
  exact estimate

/-! ## Section 3: Discrete-to-continuous Berry-holonomy comparison along refined segments -/

private theorem innerProd_self_im_zero {d : Nat} (v : Fin d → Canonical) :
    (innerProd v v).im = 0 := by
  unfold innerProd
  induction d with
  | zero => rfl
  | succ k ih =>
      rw [sumFin_succ]
      have htail := ih (fun j => v j.succ)
      change (conj (v 0) * v 0).im + (sumFin (fun j : Fin k => conj (v j.succ) * v j.succ)).im = 0
      have h0 : (conj (v 0) * v 0).im = 0 := by
        change (v 0).re * (v 0).im + (-(v 0).im) * (v 0).re = 0
        ring1
      rw [h0, htail]; ring1

private theorem innerProd_add_right {d : Nat} (u v w : Fin d → Canonical) :
    innerProd u (fun i => v i + w i) = innerProd u v + innerProd u w := by
  unfold innerProd
  exact (sumFin_congr (fun i => mul_add (conj (u i)) (v i) (w i))).trans (sumFin_add _ _)

private theorem innerProd_scale_right {d : Nat} (u v : Fin d → Canonical) (r : Rational) :
    innerProd u (fun i => scale r (v i)) = scale r (innerProd u v) := by
  unfold innerProd
  rw [← Purelib.Data.Gaussian.Scale.scalar_mul_eq_scale]
  apply Eq.trans _ (sumFin_mul_left _ _)
  apply sumFin_congr
  intro i
  exact (Purelib.Data.Gaussian.Scale.mul_scale (conj (u i)) (v i) r).trans
    (Purelib.Data.Gaussian.Scale.scalar_mul_eq_scale _ _).symm

private theorem innerProd_congr_right {d : Nat} (u v w : Fin d → Canonical)
    (h : ∀ i : Fin d, v i = w i) : innerProd u v = innerProd u w := by
  unfold innerProd
  exact sumFin_congr fun i => by rw [h i]

private theorem segmentFrame_step_apply {d : Nat} (v₀ v₁ : Fin d → Canonical) (t h : Rational)
    (i : Fin d) :
    segmentFrame v₀ v₁ (t + h) i = segmentFrame v₀ v₁ t i + scale h (v₁ i - v₀ i) := by
  apply Canonical.ext
  · change (1 - (t + h)) * (v₀ i).re + (t + h) * (v₁ i).re =
      ((1 - t) * (v₀ i).re + t * (v₁ i).re) + h * ((v₁ i).re - (v₀ i).re)
    ring1
  · change (1 - (t + h)) * (v₀ i).im + (t + h) * (v₁ i).im =
      ((1 - t) * (v₀ i).im + t * (v₁ i).im) + h * ((v₁ i).im - (v₀ i).im)
    ring1

private theorem finSumRat_sub_abs_le : ∀ {m : Nat} (f g : Fin m → Rational) (b : Rational),
    (∀ k : Fin m, Fraction.abs (f k - g k) ≤ b) →
    Fraction.abs (finSumRat f - finSumRat g) ≤ (m : Rational) * b
  | 0, _, _, b, _ => by
      change Fraction.abs ((0 : Rational) - 0) ≤ ((0 : Nat) : Rational) * b
      have h0 : (0 : Rational) - 0 = 0 := by ring1
      have hz : ((0 : Nat) : Rational) = 0 := by decide +kernel
      rw [h0, hz, abs_of_nonnegative (Basic.le_refl 0)]
      have hR : (0 : Rational) * b = 0 := by ring1
      rw [hR]
  | k + 1, f, g, b, hb => by
      change Fraction.abs ((f 0 + finSumRat (fun j => f j.succ)) - (g 0 + finSumRat (fun j => g j.succ))) ≤
        ((k + 1 : Nat) : Rational) * b
      have hrew : (f 0 + finSumRat (fun j => f j.succ)) - (g 0 + finSumRat (fun j => g j.succ)) =
          (f 0 - g 0) + (finSumRat (fun j => f j.succ) - finSumRat (fun j => g j.succ)) := by ring1
      rw [hrew]
      have ih := finSumRat_sub_abs_le (fun j => f j.succ) (fun j => g j.succ) b (fun j => hb j.succ)
      have hsum := (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct (hb 0) ih)
      rw [Fraction.Cast.natCast_add_direct]
      have h1 : ((1 : Nat) : Rational) = 1 := by decide +kernel
      rw [h1]
      have hR : b + (k : Rational) * b = ((k : Rational) + 1) * b := by ring1
      rw [hR] at hsum; exact hsum

/-- The uniform mesh on a linear frame segment compares discrete and continuous Berry phases at every chart depth.

With overlap-to-floor ratio `q = B / floor`, the accumulated error is at most
`2 * q ^ 2 / M + (11 / 4) * q ^ 3 / M ^ 2`. Both phase sums are zero on the empty mesh. -/
public theorem discreteEdgePhase_close_continuous {d : Nat} (v₀ v₁ : Fin d → Canonical)
    (M n : Nat)
    (floor B : Rational) (hfloor : 0 < floor)
    (hMesh : 2 * B ≤ (M : Rational) * floor)
    (hNorm : ∀ k : Fin M,
      let v := segmentFrame v₀ v₁ ((k.val : Rational) / (M : Rational))
      floor ≤ (innerProd v v).re)
    (hOverlap : ∀ k : Fin M,
      let v := segmentFrame v₀ v₁ ((k.val : Rational) / (M : Rational))
      let dv := fun i => v₁ i - v₀ i
      Fraction.abs (innerProd v dv).re ≤ B ∧ Fraction.abs (innerProd v dv).im ≤ B) :
    Fraction.abs (discreteEdgePhase v₀ v₁ M n - continuousEdgeIntegral v₀ v₁ M) ≤
      2 * (B / floor) ^ 2 / (M : Rational) + (11 / 4) * (B / floor) ^ 3 / (M : Rational) ^ 2 := by
  by_cases hMne : M = 0
  · subst M
    change Fraction.abs (0 - 0) ≤ _ / 0 + _ / (0 : Rational) ^ 2
    rw [show (0 : Rational) ^ 2 = 0 by decide, Fraction.Field.div_zero_direct, Fraction.Field.div_zero_direct]
    decide
  have hM := Nat.pos_of_ne_zero hMne
  have hB := (Arithmetic.abs_nonneg_direct _).trans (hOverlap ⟨0, hM⟩).1
  unfold discreteEdgePhase continuousEdgeIntegral
  rw [ite_eq_right hMne, ite_eq_right hMne]
  have hMpos : (0 : Rational) < (M : Rational) := Fraction.Cast.Order.natCast_pos_direct hM
  have hM_inv_nn : 0 ≤ 1 / (M : Rational) := Field.div_nonneg_direct (by decide +kernel) hMpos.le
  let qB : Rational := B / floor
  have hqB_nn : 0 ≤ qB := Field.div_nonneg_direct hB hfloor.le
  have halfStep : qB / (M : Rational) ≤ 1 / 2 := by
    apply (Field.div_le_iff_pos hMpos).mpr
    apply (Field.div_le_iff_pos hfloor).mpr
    have half := (Field.le_div_iff_pos (by decide : (0 : Rational) < 2)).mpr
      ((Fraction.Field.mul_comm B 2).trans_le hMesh)
    exact half.trans_eq (by rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]; ring1)
  let stepBound : Rational :=
    2 * (qB / (M : Rational)) ^ 2 + (11 / 4) * (qB / (M : Rational)) ^ 3
  have hstep : ∀ k : Fin M,
      let t0 : Rational := (k.val : Rational) / (M : Rational)
      let t1 : Rational := ((k.val + 1 : Nat) : Rational) / (M : Rational)
      Fraction.abs (principalImLog (innerProd (segmentFrame v₀ v₁ t0) (segmentFrame v₀ v₁ t1)) n -
        (1 / (M : Rational)) * berryConnection (segmentFrame v₀ v₁ t0) (fun i => v₁ i - v₀ i)) ≤
        stepBound := by
    intro k
    dsimp only
    let t0 : Rational := (k.val : Rational) / (M : Rational)
    let h : Rational := 1 / (M : Rational)
    let v := segmentFrame v₀ v₁ t0
    let dv := fun i => v₁ i - v₀ i
    have ht1_eq : ((k.val + 1 : Nat) : Rational) / (M : Rational) = t0 + h := by
      dsimp only [t0, h]
      rw [Fraction.Cast.natCast_add_direct]
      have h1 : ((1 : Nat) : Rational) = 1 := by decide +kernel
      rw [h1, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
        Fraction.Field.div_eq_mul_inv_direct]
      ring1
    rw [ht1_eq]
    have hstep_ip :
        innerProd v (segmentFrame v₀ v₁ (t0 + h)) =
          innerProd v (fun i => v i + scale h (dv i)) :=
      innerProd_congr_right v _ _ (fun i => segmentFrame_step_apply v₀ v₁ t0 h i)
    rw [hstep_ip, innerProd_add_right, innerProd_scale_right]
    have hG_ge : floor ≤ (innerProd v v).re := hNorm k
    have hG_pos : 0 < (innerProd v v).re := hfloor.trans_le hG_ge
    let G := (innerProd v v).re
    let w : Canonical := scale (h / G) (innerProd v dv)
    have undo : G * (h / G) = h :=
      (Fraction.Field.mul_comm _ _).trans (Fraction.Field.div_mul_cancel_of_ne h G hG_pos.ne')
    have hinner_eq : innerProd v v + scale h (innerProd v dv) = scale G (1 + w) := by
      apply Canonical.ext
      · change G + h * (innerProd v dv).re = G * (1 + (h / G) * (innerProd v dv).re)
        rw [mul_add, mul_one, ← mul_assoc, undo]
      · change (innerProd v v).im + h * (innerProd v dv).im = G * (0 + (h / G) * (innerProd v dv).im)
        rw [innerProd_self_im_zero, zero_add, zero_add, ← mul_assoc, undo]
    rw [hinner_eq, principalImLog_posScale hG_pos (1 + w) n]
    have hw_im_eq : w.im = h * berryConnection v dv := by
      change (h / G) * (innerProd v dv).im = h * ((innerProd v dv).im / G)
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]; ring1
    rw [← hw_im_eq]
    have hov := hOverlap k
    have hhG_le := Field.div_le_div_of_nonneg_left_direct hM_inv_nn hfloor hG_ge
    have hhG_nn : 0 ≤ h / G := Field.div_nonneg_direct hM_inv_nn hG_pos.le
    have hbound_coord (a : Rational) (ha : Fraction.abs a ≤ B) :
        Fraction.abs ((h / G) * a) ≤ qB / (M : Rational) := by
      rw [abs_mul_direct, abs_of_nonnegative hhG_nn]
      calc
        _ ≤ (h / floor) * B := Arithmetic.mul_le_mul_direct hhG_le ha (Arithmetic.abs_nonneg_direct _)
          (Field.div_nonneg_direct hM_inv_nn hfloor.le)
        _ = _ := by
          dsimp only [h, qB]
          simp only [Fraction.Field.div_eq_mul_inv_direct]
          ring1
    have hre_b := hbound_coord (innerProd v dv).re hov.1
    have him_b := hbound_coord (innerProd v dv).im hov.2
    have east : 1 / 2 ≤ 1 + w.re := by
      have negRe : -w.re ≤ 1 / 2 := (Basic.le_max_right w.re (-w.re)).trans (hre_b.trans halfStep)
      have lower := Arithmetic.neg_le_neg_direct negRe
      rw [neg_neg] at lower
      exact (by decide : (1 / 2 : Rational) = 1 + -(1 / 2)).trans_le
        (Arithmetic.add_le_add_direct (le_refl 1) lower)
    have hsmall := smallStep_imLog_close_im w east (him_b.trans (halfStep.trans east)) n
    have hprod_le : 2 * Fraction.abs w.im * Fraction.abs w.re ≤ 2 * (qB / (M : Rational)) ^ 2 := by
      have h1 : Fraction.abs w.im * Fraction.abs w.re ≤ (qB / (M : Rational)) * (qB / (M : Rational)) :=
        Arithmetic.mul_le_mul_direct him_b hre_b (Arithmetic.abs_nonneg_direct w.re)
          (Field.div_nonneg_direct hqB_nn hMpos.le)
      have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct h1 (by decide +kernel : (0 : Rational) ≤ 2)
      have hL : 2 * (Fraction.abs w.im * Fraction.abs w.re) = 2 * Fraction.abs w.im * Fraction.abs w.re := by ring1
      have hR : 2 * (qB / (M : Rational) * (qB / (M : Rational))) = 2 * (qB / (M : Rational)) ^ 2 := by ring1
      rw [hL, hR] at h2; exact h2
    have hcube := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct w.im) him_b 3)
      (by decide : (0 : Rational) ≤ 11 / 4)
    exact hsmall.trans (Arithmetic.add_le_add_direct hprod_le hcube)
  have total := finSumRat_sub_abs_le _ _ stepBound hstep
  apply total.trans_eq
  let m : Rational := M
  change m * (2 * (qB / m) ^ 2 + (11 / 4) * (qB / m) ^ 3) =
    2 * qB ^ 2 / m + (11 / 4) * qB ^ 3 / m ^ 2
  rw [Fraction.Field.div_eq_mul_inv_direct qB, Fraction.Field.div_eq_mul_inv_direct _ m,
    Fraction.Field.div_eq_mul_inv_direct _ (m ^ 2), Fraction.Field.inv_pow_direct]
  calc
    _ = (m * m⁻¹) * (2 * qB ^ 2 * m⁻¹ + (11 / 4) * qB ^ 3 * m⁻¹ ^ 2) := by ring1
    _ = _ := by rw [Fraction.Field.mul_inv_cancel m hMpos.ne', one_mul]

/-! ## Section 4: Direct Gauss–Bonnet period-budget identification on the closed torus -/

/-- **Gauss–Bonnet period-budget bridge:**
for any torus link configuration `cfg : LinkConfig g` and any positive squared tolerance
`target > 0`, there is an explicit `N₀ > 0` such that for every `n ≥ N₀`, the
Gauss–Bonnet period budget (`Purelib.Geometry.Plane.Metric.Turning.Period.Budget.paidPeriodEuler`,
re-exported by `Purelib.Geometry.Surfaces.GaussBonnet`) certifies
`((∑_□ Im log_n(h_□)) / (2 π_n) - discreteChern cfg) ^ 2 < target`. -/
public theorem chern_paidPeriodEuler {g : Grid} (cfg : LinkConfig g)
    (target : Rational) (htarget : 0 < target) :
    ∃ N₀ : Nat, 0 < N₀ ∧ ∀ n : Nat, N₀ ≤ n →
      (gridSumRat g (fun i j => principalImLog (cfg.holonomy i j) n) / (2 * piApprox n) -
        ((discreteChern cfg : Int) : Rational)) ^ 2 < target := by
  let pt := pairTarget 4 1 target
  have hpt_pos : 0 < pt := pairTarget_pos (by decide +kernel) (by decide +kernel) htarget
  -- Choose `eps = pt / 8 > 0` so `|fhsSum - C| < pt / 8`, hence `|curvature - 2π C| < 8 * (pt / 8) = pt`
  -- since `2 * piApprox n ≤ 8`!
  let eps : Rational := pt / 8
  have heps : 0 < eps := Field.div_pos_direct hpt_pos (by decide +kernel)
  obtain ⟨N₀, hN₀, hfhs⟩ := discreteChern_eq_fhsSum cfg eps heps
  refine ⟨N₀, hN₀, fun n hn => ?_⟩
  have hpi_b := piApprox_bounds n
  have h2pi_ge4 : (4 : Rational) ≤ 2 * piApprox n :=
    (by decide : (4 : Rational) ≤ 2 * 3).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct hpi_b.1 (by decide))
  have h2pi_le8 : 2 * piApprox n ≤ 8 :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct hpi_b.2 (by decide : (0 : Rational) ≤ 2)).trans
      (by decide +kernel : (2 : Rational) * (53 / 16) ≤ 8)
  have h2pi_pos : (0 : Rational) < 2 * piApprox n :=
    (by decide : (0 : Rational) < 4).trans_le h2pi_ge4
  let curv := gridSumRat g (fun i j => principalImLog (cfg.holonomy i j) n)
  let period := 2 * piApprox n
  let count : Rational := ((discreteChern cfg : Int) : Rational)
  have hgreen : Fraction.abs (curv + (-count * period)) ≤ pt := by
    have hscale : curv + (-count * period) = period * (fhsSum cfg n - count) := by
      dsimp only [curv, period, count, fhsSum]
      rw [Fraction.Field.div_eq_mul_inv_direct]
      have hc := Fraction.Field.mul_inv_cancel (2 * piApprox n) h2pi_pos.ne'
      calc
        gridSumRat g (fun i j => principalImLog (cfg.holonomy i j) n) +
            -((discreteChern cfg : Int) : Rational) * (2 * piApprox n)
            = ((2 * piApprox n) * (2 * piApprox n)⁻¹) *
                gridSumRat g (fun i j => principalImLog (cfg.holonomy i j) n) -
              (2 * piApprox n) * ((discreteChern cfg : Int) : Rational) := by rw [hc]; ring1
        _ = 2 * piApprox n *
              (1 * (2 * piApprox n)⁻¹ *
                gridSumRat g (fun i j => principalImLog (cfg.holonomy i j) n) -
               ((discreteChern cfg : Int) : Rational)) := by ring1
    rw [hscale, abs_mul_direct, abs_of_nonnegative h2pi_pos.le]
    have h1 := Arithmetic.mul_le_mul_direct h2pi_le8 (hfhs n hn).le
      (Arithmetic.abs_nonneg_direct _) (by decide +kernel : (0 : Rational) ≤ 8)
    have hR : (8 : Rational) * eps = pt := by
      dsimp only [eps]
      rw [Fraction.Field.div_eq_mul_inv_direct]
      have hc : (8 : Rational) * (8 : Rational)⁻¹ = 1 := by decide +kernel
      calc
        8 * (pt * (8 : Rational)⁻¹) = (8 * (8 : Rational)⁻¹) * pt := by ring1
        _ = 1 * pt := by rw [hc]
        _ = pt := by ring1
    rw [hR] at h1; exact h1
  have hwinding : Fraction.abs (count * period + 0 - count * period) ≤ pt := by
    have h0 : count * period + 0 - count * period = 0 := by ring1
    rw [h0, abs_of_nonnegative (Basic.le_refl 0)]
    exact hpt_pos.le
  have hpaid := paidPeriodEuler curv 0 0 (count * period) (-count * period) period count 4 target
    (by decide +kernel) h2pi_ge4 htarget (by ring1) hgreen hwinding
  have hsimpl : curv + 0 + 0 = curv := by ring1
  rw [hsimpl] at hpaid
  exact hpaid

end Purelib.Topology.Chern.Analytic.BerryHolonomy
