module

public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Rat.Bounds.Abs
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Differential.Gaussian
public import Purelib.Geometry.Surfaces.GaussBonnet
public import Purelib.Topology.Chern.Analytic.LogarithmBridge
public import Purelib.Topology.Chern.DiscreteChern
public import Purelib.Topology.Chern.TorusGrid
import Purelib.Approximation.Rational.Request.Square
import Purelib.Data.Gaussian.Scale
import Purelib.Data.List.Map
import Purelib.Data.List.Range.Basic
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega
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

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ sumFin_congr)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Approximation.Rational.Request.Square (pairTarget pairTarget_pos)
open Purelib.Data.Gaussian.Basic (Canonical conj)
open Purelib.Data.Gaussian.Scale (scale)
open Purelib.Data.List.Map (map_congr_left map_map mem_map)
open Purelib.Data.List.Range.Basic (mem_range range_succ_eq_map)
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
`v₀ → v₁`, evaluated at `n` Darboux cells per link. -/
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

private theorem rat_sub_nonneg {a b : Rational} (h : a ≤ b) : 0 ≤ b - a :=
  Arithmetic.sub_nonneg_direct h

private theorem rat_sub_pos {a b : Rational} (h : a < b) : 0 < b - a := by
  have h1 := Arithmetic.add_lt_add_right_direct h (-a)
  have hL : a + (-a) = 0 := by ring1
  have hR : b + (-a) = b - a := by ring1
  rw [hL, hR] at h1; exact h1

private theorem rat_add_le_add_left {a b : Rational} (h : a ≤ b) (c : Rational) :
    c + a ≤ c + b := by
  have h1 := Arithmetic.add_le_add_right_direct h c
  have hL : a + c = c + a := by ring1
  have hR : b + c = c + b := by ring1
  rw [hL, hR] at h1; exact h1

private theorem rat_abs_le_iff {x b : Rational} :
    Fraction.abs x ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  constructor
  · intro h
    change max x (-x) ≤ b at h
    have hx : x ≤ b := (Basic.le_max_left x (-x)).trans h
    have hnx : -x ≤ b := (Basic.le_max_right x (-x)).trans h
    have hnb : -b ≤ x := by
      have h1 := Arithmetic.neg_le_neg_direct hnx
      have h2 : -(-x) = x := by ring1
      rw [h2] at h1; exact h1
    exact ⟨hnb, hx⟩
  · rintro ⟨h1, h2⟩
    change max x (-x) ≤ b
    have hnx : -x ≤ b := by
      have h3 := Arithmetic.neg_le_neg_direct h1
      have h4 : -(-b) = b := by ring1
      rw [h4] at h3; exact h3
    exact Basic.max_le h2 hnx

private theorem rat_mul_div_cancel_left {r a b : Rational} (hr : r ≠ 0) :
    (r * a) / (r * b) = a / b := by
  by_cases hb : b = 0
  · subst hb
    have hrb : r * (0 : Rational) = 0 := by ring1
    rw [hrb, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    have hi0 : (0 : Rational)⁻¹ = 0 := by decide +kernel
    rw [hi0]; ring1
  · have hrb : r * b ≠ 0 := by
      intro h0
      have h1 := congrArg (r⁻¹ * ·) h0
      have hL : r⁻¹ * (r * b) = (r * r⁻¹) * b := by ring1
      have hR : r⁻¹ * (0 : Rational) = 0 := by ring1
      rw [hL, hR, Fraction.Field.mul_inv_cancel r hr] at h1
      have h1b : (1 : Rational) * b = b := by ring1
      rw [h1b] at h1
      exact hb h1
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.inv_mul_direct]
    have hc := Fraction.Field.mul_inv_cancel r hr
    calc
      r * a * (r⁻¹ * b⁻¹) = (r * r⁻¹) * (a * b⁻¹) := by ring1
      _ = 1 * (a * b⁻¹) := by rw [hc]
      _ = a * b⁻¹ := by ring1

/-- Exact positive-real scaling invariance of `principalImLog` (literal equality for every `n`). -/
public theorem principalImLog_posScale {r : Rational} (hr : 0 < r) (z : Canonical) (n : Nat) :
    principalImLog (scale r z) n = principalImLog z n := by
  have hre_eq : (scale r z).re = r * z.re := rfl
  have him_eq : (scale r z).im = r * z.im := rfl
  have hneg_re : -(r * z.re) = r * (-z.re) := by ring1
  have hneg_im : -(r * z.im) = r * (-z.im) := by ring1
  have hmul_pos_iff : ∀ a : Rational, 0 < r * a ↔ 0 < a := fun a => by
    constructor
    · intro h
      have h1 := Arithmetic.mul_lt_mul_of_pos_left_direct (Field.inv_pos_direct hr) h
      have hL : r⁻¹ * (0 : Rational) = 0 := by ring1
      have hR : r⁻¹ * (r * a) = (r * r⁻¹) * a := by ring1
      rw [hL, hR, Fraction.Field.mul_inv_cancel r hr.ne'] at h1
      have h1a : (1 : Rational) * a = a := by ring1
      rw [h1a] at h1; exact h1
    · intro h; exact Arithmetic.mul_pos_direct hr h
  have hmul_neg_iff : ∀ a : Rational, r * a < 0 ↔ a < 0 := fun a => by
    constructor
    · intro h
      have h1 := Arithmetic.mul_lt_mul_of_pos_left_direct (Field.inv_pos_direct hr) h
      have hL : r⁻¹ * (r * a) = (r * r⁻¹) * a := by ring1
      have hR : r⁻¹ * (0 : Rational) = 0 := by ring1
      rw [hL, hR, Fraction.Field.mul_inv_cancel r hr.ne'] at h1
      have h1a : (1 : Rational) * a = a := by ring1
      rw [h1a] at h1; exact h1
    · intro h; exact Arithmetic.mul_neg_of_pos_of_neg_direct hr h
  have hmul_eq0_iff : ∀ a : Rational, r * a = 0 ↔ a = 0 := fun a => by
    constructor
    · intro h
      have h1 := congrArg (r⁻¹ * ·) h
      have hL : r⁻¹ * (r * a) = (r * r⁻¹) * a := by ring1
      have hR : r⁻¹ * (0 : Rational) = 0 := by ring1
      rw [hL, hR, Fraction.Field.mul_inv_cancel r hr.ne'] at h1
      have h1a : (1 : Rational) * a = a := by ring1
      rw [h1a] at h1; exact h1
    · intro h; rw [h]; ring1
  have hmul_le_iff : ∀ a b : Rational, r * a ≤ r * b ↔ a ≤ b := fun a b => by
    constructor
    · intro h
      have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct h (Field.inv_pos_direct hr).le
      have hL : r⁻¹ * (r * a) = (r * r⁻¹) * a := by ring1
      have hR : r⁻¹ * (r * b) = (r * r⁻¹) * b := by ring1
      rw [hL, hR, Fraction.Field.mul_inv_cancel r hr.ne'] at h1
      have h1a : (1 : Rational) * a = a := by ring1
      have h1b : (1 : Rational) * b = b := by ring1
      rw [h1a, h1b] at h1; exact h1
    · intro h; exact Arithmetic.mul_le_mul_of_nonneg_left_direct h hr.le
  unfold principalImLog
  rw [hre_eq, him_eq]
  by_cases him0 : z.im = 0
  · rw [ite_eq_left ((hmul_eq0_iff z.im).mpr him0), ite_eq_left him0]
    by_cases hreP : 0 < z.re
    · rw [ite_eq_left ((hmul_pos_iff z.re).mpr hreP), ite_eq_left hreP]
    · rw [ite_eq_right (fun h => hreP ((hmul_pos_iff z.re).mp h)), ite_eq_right hreP]
      by_cases hreN : z.re < 0
      · rw [ite_eq_left ((hmul_neg_iff z.re).mpr hreN), ite_eq_left hreN]
      · rw [ite_eq_right (fun h => hreN ((hmul_neg_iff z.re).mp h)), ite_eq_right hreN]
  · rw [ite_eq_right (fun h => him0 ((hmul_eq0_iff z.im).mp h)), ite_eq_right him0]
    by_cases himP : 0 < z.im
    · rw [ite_eq_left ((hmul_pos_iff z.im).mpr himP), ite_eq_left himP]
      by_cases hreP : 0 < z.re
      · rw [ite_eq_left ((hmul_pos_iff z.re).mpr hreP), ite_eq_left hreP]
        by_cases hle : z.im ≤ z.re
        · rw [ite_eq_left ((hmul_le_iff z.im z.re).mpr hle), ite_eq_left hle,
            rat_mul_div_cancel_left hr.ne']
        · rw [ite_eq_right (fun h => hle ((hmul_le_iff z.im z.re).mp h)), ite_eq_right hle,
            rat_mul_div_cancel_left hr.ne']
      · rw [ite_eq_right (fun h => hreP ((hmul_pos_iff z.re).mp h)), ite_eq_right hreP]
        by_cases hre0 : z.re = 0
        · rw [ite_eq_left ((hmul_eq0_iff z.re).mpr hre0), ite_eq_left hre0]
        · rw [ite_eq_right (fun h => hre0 ((hmul_eq0_iff z.re).mp h)), ite_eq_right hre0]
          rw [hneg_re]
          by_cases hle : z.im ≤ -z.re
          · rw [ite_eq_left ((hmul_le_iff z.im (-z.re)).mpr hle), ite_eq_left hle,
              rat_mul_div_cancel_left hr.ne']
          · rw [ite_eq_right (fun h => hle ((hmul_le_iff z.im (-z.re)).mp h)), ite_eq_right hle,
              rat_mul_div_cancel_left hr.ne']
    · rw [ite_eq_right (fun h => himP ((hmul_pos_iff z.im).mp h)), ite_eq_right himP]
      apply congrArg Neg.neg
      by_cases hreP : 0 < z.re
      · rw [ite_eq_left ((hmul_pos_iff z.re).mpr hreP), ite_eq_left hreP, hneg_im]
        by_cases hle : -z.im ≤ z.re
        · rw [ite_eq_left ((hmul_le_iff (-z.im) z.re).mpr hle), ite_eq_left hle,
            rat_mul_div_cancel_left hr.ne']
        · rw [ite_eq_right (fun h => hle ((hmul_le_iff (-z.im) z.re).mp h)), ite_eq_right hle,
            rat_mul_div_cancel_left hr.ne']
      · rw [ite_eq_right (fun h => hreP ((hmul_pos_iff z.re).mp h)), ite_eq_right hreP]
        by_cases hre0 : z.re = 0
        · rw [ite_eq_left ((hmul_eq0_iff z.re).mpr hre0), ite_eq_left hre0]
        · rw [ite_eq_right (fun h => hre0 ((hmul_eq0_iff z.re).mp h)), ite_eq_right hre0,
            hneg_im, hneg_re]
          by_cases hle : -z.im ≤ -z.re
          · rw [ite_eq_left ((hmul_le_iff (-z.im) (-z.re)).mpr hle), ite_eq_left hle,
              rat_mul_div_cancel_left hr.ne']
          · rw [ite_eq_right (fun h => hle ((hmul_le_iff (-z.im) (-z.re)).mp h)), ite_eq_right hle,
              rat_mul_div_cancel_left hr.ne']

/-- Cellwise linear bracket for `darbouxLower` and `darbouxUpper` on any strictly increasing
nonnegative list bounded above by `t`. -/
private theorem darboux_cellwise_bounds (t : Rational) :
    ∀ (a : Rational) (rest : List Rational),
      StrictNonneg (a :: rest) → (∀ x ∈ a :: rest, x ≤ t) →
      ∃ last : Rational, last ∈ a :: rest ∧ (∀ x ∈ a :: rest, x ≤ last) ∧
        (last - a) * atanIntegrand t ≤ darbouxLower (a :: rest) ∧
        darbouxUpper (a :: rest) ≤ last - a
  | a, [], _, _ =>
      ⟨a, List.mem_cons_self,
        (fun x hx => by
          cases hx with
          | head => exact Basic.le_refl a
          | tail _ h => cases h),
        (by
          change (a - a) * atanIntegrand t ≤ 0
          have h0 : (a - a) * atanIntegrand t = 0 := by ring1
          rw [h0]),
        (by
          change (0 : Rational) ≤ a - a
          have h0 : a - a = 0 := by ring1
          rw [h0])⟩
  | a, b :: tl, h, hle => by
      obtain ⟨last, hlast_mem, hlast_max, ih_lo, ih_hi⟩ :=
        darboux_cellwise_bounds t b tl h.2.2 (fun x hx => hle x (List.mem_cons_of_mem a hx))
      have hb_le_t : b ≤ t := hle b (List.mem_cons_of_mem a List.mem_cons_self)
      have hba_nn : 0 ≤ b - a := rat_sub_nonneg h.2.1.le
      refine ⟨last, List.mem_cons_of_mem a hlast_mem, fun x hx => ?_, ?_, ?_⟩
      · cases hx with
        | head => exact h.2.1.le.trans (hlast_max b List.mem_cons_self)
        | tail _ hx' => exact hlast_max x hx'
      · change (last - a) * atanIntegrand t ≤ (b - a) * atanIntegrand b + darbouxLower (b :: tl)
        have hf : atanIntegrand t ≤ atanIntegrand b := atanIntegrand_antitone (h.1.trans h.2.1.le) hb_le_t
        have hcell := Arithmetic.mul_le_mul_of_nonneg_left_direct hf hba_nn
        have hsum := Arithmetic.add_le_add_direct hcell ih_lo
        have hL : (b - a) * atanIntegrand t + (last - b) * atanIntegrand t =
            (last - a) * atanIntegrand t := by ring1
        rw [hL] at hsum; exact hsum
      · change (b - a) * atanIntegrand a + darbouxUpper (b :: tl) ≤ last - a
        have hcell := Arithmetic.mul_le_mul_of_nonneg_left_direct (atanIntegrand_le_one a) hba_nn
        have hR1 : (b - a) * 1 = b - a := by ring1
        rw [hR1] at hcell
        have hsum := Arithmetic.add_le_add_direct hcell ih_hi
        have hR : (b - a) + (last - b) = last - a := by ring1
        rw [hR] at hsum; exact hsum

private theorem uniformNodes_zero_t_strict (t : Rational) (n : Nat) (hn : 0 < n) (ht : 0 < t) :
    ∀ k m : Nat, StrictNonneg
      ((List.range (m + 1)).map
        (fun j : Nat => (0 : Rational) + (((k + j : Nat) : Rational) / (n : Rational)) * (t - 0)))
  | k, 0 => by
      change 0 ≤ (0 : Rational) + (((k + 0 : Nat) : Rational) / (n : Rational)) * (t - 0)
      have h1 : 0 ≤ (((k + 0 : Nat) : Rational) / (n : Rational)) * (t - 0) :=
        Arithmetic.mul_nonneg_direct
          (Field.div_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _))
            (Fraction.Cast.Order.natCast_pos_direct hn).le)
          (rat_sub_nonneg ht.le)
      have hL : (0 : Rational) + (((k + 0 : Nat) : Rational) / (n : Rational)) * (t - 0) =
          (((k + 0 : Nat) : Rational) / (n : Rational)) * (t - 0) := by ring1
      rw [hL]; exact h1
  | k, m + 1 => by
      rw [range_succ_eq_map, List.map_cons, map_map]
      have hrew : (List.range (m + 1)).map ((fun j : Nat =>
            (0 : Rational) + (((k + j : Nat) : Rational) / (n : Rational)) * (t - 0)) ∘ Nat.succ) =
          (List.range (m + 1)).map (fun j : Nat =>
            (0 : Rational) + ((((k + 1) + j : Nat) : Rational) / (n : Rational)) * (t - 0)) := by
        apply map_congr_left
        intro j _
        change (0 : Rational) + (((k + (j + 1) : Nat) : Rational) / (n : Rational)) * (t - 0) = _
        have hidx : k + (j + 1) = (k + 1) + j := by omega0
        rw [hidx]
      have hih := uniformNodes_zero_t_strict t n hn ht (k + 1) m
      rw [range_succ_eq_map, List.map_cons, map_map] at hih
      rw [hrew, range_succ_eq_map, List.map_cons, map_map]
      refine ⟨?_, ?_, hih⟩
      · have h1 : 0 ≤ (((k + 0 : Nat) : Rational) / (n : Rational)) * (t - 0) :=
          Arithmetic.mul_nonneg_direct
            (Field.div_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _))
              (Fraction.Cast.Order.natCast_pos_direct hn).le)
            (rat_sub_nonneg ht.le)
        have hL : (0 : Rational) + (((k + 0 : Nat) : Rational) / (n : Rational)) * (t - 0) =
            (((k + 0 : Nat) : Rational) / (n : Rational)) * (t - 0) := by ring1
        rw [hL]; exact h1
      · have hklt : ((k + 0 : Nat) : Rational) < (((k + 1) + 0 : Nat) : Rational) :=
          Fraction.Cast.Order.natCast_lt_direct (by omega0)
        have hdiv : ((k + 0 : Nat) : Rational) / (n : Rational) <
            (((k + 1) + 0 : Nat) : Rational) / (n : Rational) := by
          rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
          exact Arithmetic.mul_lt_mul_of_pos_right_direct hklt
            (Field.inv_pos_direct (Fraction.Cast.Order.natCast_pos_direct hn))
        have hmul := Arithmetic.mul_lt_mul_of_pos_right_direct hdiv (rat_sub_pos ht)
        have hL : (0 : Rational) + (((k + 0 : Nat) : Rational) / (n : Rational)) * (t - 0) =
            (((k + 0 : Nat) : Rational) / (n : Rational)) * (t - 0) := by ring1
        have hR : (0 : Rational) + ((((k + 1) + 0 : Nat) : Rational) / (n : Rational)) * (t - 0) =
            ((((k + 1) + 0 : Nat) : Rational) / (n : Rational)) * (t - 0) := by ring1
        rw [hL, hR]; exact hmul

/-- Linear bracket for `atanMid 0 t n`: for all `0 ≤ t` and `n ≥ 1`,
`t / (1 + t ^ 2) ≤ atanMid 0 t n ≤ t`. -/
public theorem atanMid_linear_bracket {t : Rational} (ht : 0 ≤ t) (n : Nat) (hn : 0 < n) :
    t / (1 + t ^ 2) ≤ atanMid 0 t n ∧ atanMid 0 t n ≤ t := by
  by_cases ht0 : t = 0
  · subst ht0
    rw [(atan_self 0 n).2.2]
    have h0 : (0 : Rational) / (1 + (0 : Rational) ^ 2) = 0 := Fraction.Field.zero_div_direct _
    rw [h0]; exact ⟨Basic.le_refl 0, Basic.le_refl 0⟩
  · have ht_pos : 0 < t := ⟨ht, fun h => ht0 (Basic.le_antisymm t 0 h ht)⟩
    have hsn : StrictNonneg (uniformNodes 0 t n) := by
      have h := uniformNodes_zero_t_strict t n hn ht_pos 0 n
      have heq : (List.range (n + 1)).map
            (fun j : Nat => (0 : Rational) + (((0 + j : Nat) : Rational) / (n : Rational)) * (t - 0)) =
          uniformNodes 0 t n := by
        unfold uniformNodes
        apply map_congr_left
        intro j _; rw [Nat.zero_add]
      rw [heq] at h; exact h
    have hhead : ∃ rest : List Rational, uniformNodes 0 t n = 0 :: rest := by
      unfold uniformNodes
      rw [range_succ_eq_map, List.map_cons]
      have h0 : (0 : Rational) + (((0 : Nat) : Rational) / (n : Rational)) * (t - 0) = 0 := by
        have hz : ((0 : Nat) : Rational) = 0 := by decide +kernel
        rw [hz, Fraction.Field.zero_div_direct]; ring1
      rw [h0]; exact ⟨_, rfl⟩
    obtain ⟨rest, hrest⟩ := hhead
    have hle_t : ∀ x ∈ uniformNodes 0 t n, x ≤ t := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := mem_map.mp hx
      have hkle : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
      have hnPos : (0 : Rational) < (n : Rational) := Fraction.Cast.Order.natCast_pos_direct hn
      have hk1 : (k : Rational) / (n : Rational) ≤ 1 := by
        rw [Fraction.Field.div_eq_mul_inv_direct]
        have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct
          (Fraction.Cast.Order.natCast_le_direct hkle) (Field.inv_pos_direct hnPos).le
        rw [Fraction.Field.mul_inv_cancel _ hnPos.ne'] at h1; exact h1
      have hm := Arithmetic.mul_le_mul_of_nonneg_right_direct hk1 (rat_sub_nonneg ht)
      have hL : (0 : Rational) + ((k : Rational) / (n : Rational)) * (t - 0) =
          ((k : Rational) / (n : Rational)) * (t - 0) := by ring1
      have hR : (1 : Rational) * (t - 0) = t := by ring1
      rw [hL]; rw [hR] at hm; exact hm
    have ht_mem : t ∈ uniformNodes 0 t n := by
      apply mem_map.mpr
      refine ⟨n, mem_range.mpr (Nat.lt_succ_self n), ?_⟩
      have hdiv : (n : Rational) / (n : Rational) = 1 := by
        rw [Fraction.Field.div_eq_mul_inv_direct]
        exact Fraction.Field.mul_inv_cancel _ (Fraction.Cast.Order.natCast_pos_direct hn).ne'
      rw [hdiv]; ring1
    obtain ⟨last, hlast_mem, hlast_max, hlo, hhi⟩ :=
      darboux_cellwise_bounds t 0 rest (hrest ▸ hsn) (fun x hx => hle_t x (hrest.symm ▸ hx))
    have hlast_eq : last = t :=
      Basic.le_antisymm last t (hle_t last (hrest.symm ▸ hlast_mem)) (hlast_max t (hrest ▸ ht_mem))
    rw [hlast_eq] at hlo hhi
    have hne : n ≠ 0 := Nat.ne_of_gt hn
    have hbr := atanMid_in_bracket 0 t n (Basic.le_refl 0) ht
    have hlo' : t / (1 + t ^ 2) ≤ atanLower 0 t n := by
      unfold atanLower; rw [ite_eq_right hne, hrest]
      have hL : (t - 0) * atanIntegrand t = t / (1 + t ^ 2) := by
        unfold atanIntegrand
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]; ring1
      rw [← hL]; exact hlo
    have hhi' : atanUpper 0 t n ≤ t := by
      unfold atanUpper; rw [ite_eq_right hne, hrest]
      have hR : t - 0 = t := by ring1
      rw [← hR]; exact hhi
    exact ⟨hlo'.trans hbr.1, hbr.2.trans hhi'⟩

/-- Cubic error bound for `atanMid`: for `0 ≤ t` and `n ≥ 1`, `|atanMid 0 t n - t| ≤ t ^ 3`. -/
public theorem atanMid_sub_self_le_cube {t : Rational} (ht : 0 ≤ t) (n : Nat) (hn : 0 < n) :
    Fraction.abs (atanMid 0 t n - t) ≤ t ^ 3 := by
  have hbr := atanMid_linear_bracket ht n hn
  have hnonpos : atanMid 0 t n - t ≤ 0 := by
    have h := Arithmetic.add_le_add_right_direct hbr.2 (-t)
    have hR : t + (-t) = 0 := by ring1
    have hL : atanMid 0 t n + (-t) = atanMid 0 t n - t := by ring1
    rw [hL, hR] at h; exact h
  rw [abs_of_nonpositive hnonpos]
  have hneg : -(atanMid 0 t n - t) = t - atanMid 0 t n := by ring1
  rw [hneg]
  have h1 : t - atanMid 0 t n ≤ t - t / (1 + t ^ 2) :=
    rat_add_le_add_left (Arithmetic.neg_le_neg_direct hbr.1) t
  have hden_ge1 : (1 : Rational) ≤ 1 + t ^ 2 := by
    have h := Arithmetic.add_le_add_right_direct (Arithmetic.sq_nonneg_direct t) 1
    have hL : (0 : Rational) + 1 = 1 := by ring1
    have hR : t ^ 2 + 1 = 1 + t ^ 2 := by ring1
    rw [hL, hR] at h; exact h
  have hden_pos : (0 : Rational) < 1 + t ^ 2 := (by decide +kernel : (0 : Rational) < 1).trans_le hden_ge1
  have hdiff_eq : t - t / (1 + t ^ 2) = t ^ 3 / (1 + t ^ 2) := by
    apply Fraction.Field.mul_right_cancel_of_ne hden_pos.ne'
    have hsub_mul : (t - t / (1 + t ^ 2)) * (1 + t ^ 2) =
        t * (1 + t ^ 2) - (t / (1 + t ^ 2)) * (1 + t ^ 2) := by ring1
    rw [hsub_mul, Fraction.Field.div_mul_cancel_of_ne _ _ hden_pos.ne',
      Fraction.Field.div_mul_cancel_of_ne _ _ hden_pos.ne']
    ring1
  rw [hdiff_eq] at h1
  have ht3_nn : 0 ≤ t ^ 3 := Arithmetic.pow_nonneg_direct ht 3
  exact h1.trans (Field.divide_le_self ht3_nn hden_ge1)

/-- Small-step linearization of `principalImLog (1 + w) n`: whenever `|w.re| ≤ 1/2` and
`|w.im| ≤ 1/2`, for every `n ≥ 1`,
`|Im log_n(1 + w) - w.im| ≤ 2 * |w.im| * |w.re| + 8 * |w.im| ^ 3`. -/
public theorem smallStep_imLog_close_im (w : Canonical)
    (hre : Fraction.abs w.re ≤ 1 / 2) (him : Fraction.abs w.im ≤ 1 / 2)
    (n : Nat) (hn : 0 < n) :
    Fraction.abs (principalImLog (1 + w) n - w.im) ≤
      2 * Fraction.abs w.im * Fraction.abs w.re + 8 * Fraction.abs w.im ^ 3 := by
  have hre_bounds := rat_abs_le_iff.mp hre
  have him_bounds := rat_abs_le_iff.mp him
  have h1re_ge_half : (1 / 2 : Rational) ≤ 1 + w.re := by
    have h := rat_add_le_add_left hre_bounds.1 1
    have hL : (1 : Rational) + -(1 / 2) = 1 / 2 := by decide +kernel
    rw [hL] at h; exact h
  have h1re_pos : (0 : Rational) < 1 + w.re := (by decide +kernel : (0 : Rational) < 1 / 2).trans_le h1re_ge_half
  have hinv_le2 : 1 / (1 + w.re) ≤ 2 := by
    have h := Field.div_le_div_of_nonneg_left_direct (by decide +kernel : (0 : Rational) ≤ 1)
      (by decide +kernel : (0 : Rational) < 1 / 2) h1re_ge_half
    have hR : (1 : Rational) / (1 / 2) = 2 := by decide +kernel
    rw [hR] at h; exact h
  have h1w_re : (1 + w).re = 1 + w.re := rfl
  have h1w_im : (1 + w).im = w.im := by change (0 : Rational) + w.im = w.im; ring1
  -- Key helper for nonnegative `y` with `y ≤ 1 + w.re`:
  have hpos_core : ∀ {y : Rational}, 0 ≤ y → y ≤ 1 / 2 →
      Fraction.abs (atanMid 0 (y / (1 + w.re)) n - y) ≤
        2 * y * Fraction.abs w.re + 8 * y ^ 3 := by
    intro y hy hy_half
    have ht_nn : 0 ≤ y / (1 + w.re) := Field.div_nonneg_direct hy h1re_pos.le
    have hcube := atanMid_sub_self_le_cube ht_nn n hn
    have htri : Fraction.abs (atanMid 0 (y / (1 + w.re)) n - y) ≤
        Fraction.abs (atanMid 0 (y / (1 + w.re)) n - y / (1 + w.re)) +
        Fraction.abs (y / (1 + w.re) - y) := by
      have heq : atanMid 0 (y / (1 + w.re)) n - y =
          (atanMid 0 (y / (1 + w.re)) n - y / (1 + w.re)) + (y / (1 + w.re) - y) := by ring1
      rw [heq]; exact abs_add_le_direct _ _
    have hlin : Fraction.abs (y / (1 + w.re) - y) ≤ 2 * y * Fraction.abs w.re := by
      have hdiff : y / (1 + w.re) - y = -(y * w.re) * (1 / (1 + w.re)) := by
        apply Fraction.Field.mul_right_cancel_of_ne h1re_pos.ne'
        have hL : (y / (1 + w.re) - y) * (1 + w.re) = (y / (1 + w.re)) * (1 + w.re) - y * (1 + w.re) := by ring1
        have hR : -(y * w.re) * (1 / (1 + w.re)) * (1 + w.re) =
            -(y * w.re) * ((1 / (1 + w.re)) * (1 + w.re)) := by ring1
        rw [hL, hR, Fraction.Field.div_mul_cancel_of_ne _ _ h1re_pos.ne',
          Fraction.Field.div_mul_cancel_of_ne _ _ h1re_pos.ne']
        ring1
      rw [hdiff, abs_mul_direct, abs_neg_direct, abs_mul_direct, abs_of_nonnegative hy,
        abs_of_nonnegative (Field.div_nonneg_direct (by decide +kernel) h1re_pos.le)]
      have hm := Arithmetic.mul_le_mul_of_nonneg_left_direct hinv_le2
        (Arithmetic.mul_nonneg_direct hy (Arithmetic.abs_nonneg_direct w.re))
      have hR : y * Fraction.abs w.re * 2 = 2 * y * Fraction.abs w.re := by ring1
      rw [hR] at hm; exact hm
    have hcub : (y / (1 + w.re)) ^ 3 ≤ 8 * y ^ 3 := by
      have hle : y / (1 + w.re) ≤ 2 * y := by
        rw [Fraction.Field.div_eq_mul_inv_direct]
        have h1 : (1 + w.re)⁻¹ ≤ 2 := by
          have h := hinv_le2
          rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul] at h; exact h
        have hm := Arithmetic.mul_le_mul_of_nonneg_left_direct h1 hy
        have hR : y * 2 = 2 * y := by ring1
        rw [hR] at hm; exact hm
      have hp := Arithmetic.pow_le_pow_direct ht_nn hle 3
      have hR : (2 * y) ^ 3 = 8 * y ^ 3 := by ring1
      rw [hR] at hp; exact hp
    have hsum := Arithmetic.add_le_add_direct (hcube.trans hcub) hlin
    have hR : 8 * y ^ 3 + 2 * y * Fraction.abs w.re = 2 * y * Fraction.abs w.re + 8 * y ^ 3 := by ring1
    rw [hR] at hsum
    exact htri.trans hsum
  rcases lt_trichotomy w.im 0 with himN | him0 | himP
  · -- `w.im < 0`
    have hneg_pos : 0 < -w.im := by
      have h := Arithmetic.neg_lt_neg_direct himN
      have h0 : -(0 : Rational) = 0 := by ring1
      rw [h0] at h; exact h
    have hneg_le : -w.im ≤ 1 + w.re :=
      (abs_of_nonpositive himN.le ▸ him).trans h1re_ge_half
    have himlog : principalImLog (1 + w) n = -atanMid 0 ((-w.im) / (1 + w.re)) n := by
      unfold principalImLog
      rw [h1w_re, h1w_im, ite_eq_right himN.ne, ite_eq_right (fun h : 0 < w.im => himN.2 h.le),
        ite_eq_left h1re_pos, ite_eq_left hneg_le]
    rw [himlog, abs_of_nonpositive himN.le]
    have hrew : -atanMid 0 (-w.im / (1 + w.re)) n - w.im = -(atanMid 0 (-w.im / (1 + w.re)) n - (-w.im)) := by ring1
    rw [hrew, abs_neg_direct]
    exact hpos_core hneg_pos.le (abs_of_nonpositive himN.le ▸ him)
  · -- `w.im = 0`
    have himlog : principalImLog (1 + w) n = 0 := by
      unfold principalImLog; rw [h1w_re, h1w_im, ite_eq_left him0, ite_eq_left h1re_pos]
    rw [himlog, him0, abs_of_nonnegative (Basic.le_refl 0)]
    have h0 : (0 : Rational) - 0 = 0 := by ring1
    have hR : 2 * 0 * Fraction.abs w.re + 8 * (0 : Rational) ^ 3 = 0 := by ring1
    rw [h0, hR, abs_of_nonnegative (Basic.le_refl 0)]
  · -- `0 < w.im`
    have hle : w.im ≤ 1 + w.re := (abs_of_nonnegative himP.le ▸ him).trans h1re_ge_half
    have himlog : principalImLog (1 + w) n = atanMid 0 (w.im / (1 + w.re)) n := by
      unfold principalImLog
      rw [h1w_re, h1w_im, ite_eq_right himP.ne', ite_eq_left himP, ite_eq_left h1re_pos, ite_eq_left hle]
    rw [himlog, abs_of_nonnegative himP.le]
    exact hpos_core himP.le (abs_of_nonnegative himP.le ▸ him)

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
  induction d with
  | zero => change (0 : Canonical) = 0 + 0; ring0
  | succ k ih =>
      rw [sumFin_succ, sumFin_succ, sumFin_succ]
      rw [ih (fun j => u j.succ) (fun j => v j.succ) (fun j => w j.succ)]
      ring0

private theorem innerProd_scale_right {d : Nat} (u v : Fin d → Canonical) (r : Rational) :
    innerProd u (fun i => scale r (v i)) = scale r (innerProd u v) := by
  unfold innerProd
  induction d with
  | zero =>
      apply Canonical.ext <;> (change (0 : Rational) = r * 0; ring1)
  | succ k ih =>
      rw [sumFin_succ, sumFin_succ]
      rw [ih (fun j => u j.succ) (fun j => v j.succ)]
      apply Canonical.ext
      · change ((u 0).re * (r * (v 0).re) - (-(u 0).im) * (r * (v 0).im)) + r * _ =
          r * (((u 0).re * (v 0).re - (-(u 0).im) * (v 0).im) + _)
        ring1
      · change ((u 0).re * (r * (v 0).im) + (-(u 0).im) * (r * (v 0).re)) + r * _ =
          r * (((u 0).re * (v 0).im + (-(u 0).im) * (v 0).re) + _)
        ring1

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

/-- **Discrete-to-continuous Berry-holonomy comparison:**
on any linear rational frame segment `v₀ → v₁` with positive norm floor `floor > 0` and
overlap bound `B ≥ 0` on the `M`-step uniform mesh (`M ≥ 1` with `2 * B ≤ M * floor`),
the discrete parallel-transport phase `discreteEdgePhase v₀ v₁ M n` agrees with the
continuous Berry-connection line integral `continuousEdgeIntegral v₀ v₁ M` within
`(2 * (B / floor) ^ 2 + 8 * (B / floor) ^ 3) / M`, uniformly for all Darboux resolutions `n ≥ 1`. -/
public theorem discreteEdgePhase_close_continuous {d : Nat} (v₀ v₁ : Fin d → Canonical)
    (M n : Nat) (hM : 0 < M) (hn : 0 < n)
    (floor B : Rational) (hfloor : 0 < floor) (hB : 0 ≤ B)
    (hMesh : 2 * B ≤ (M : Rational) * floor)
    (hNorm : ∀ k : Fin M,
      let v := segmentFrame v₀ v₁ ((k.val : Rational) / (M : Rational))
      floor ≤ (innerProd v v).re)
    (hOverlap : ∀ k : Fin M,
      let v := segmentFrame v₀ v₁ ((k.val : Rational) / (M : Rational))
      let dv := fun i => v₁ i - v₀ i
      Fraction.abs (innerProd v dv).re ≤ B ∧ Fraction.abs (innerProd v dv).im ≤ B) :
    Fraction.abs (discreteEdgePhase v₀ v₁ M n - continuousEdgeIntegral v₀ v₁ M) ≤
      (2 * (B / floor) ^ 2 + 8 * (B / floor) ^ 3) / (M : Rational) := by
  have hMne : M ≠ 0 := Nat.ne_of_gt hM
  unfold discreteEdgePhase continuousEdgeIntegral
  rw [ite_eq_right hMne, ite_eq_right hMne]
  have hMpos : (0 : Rational) < (M : Rational) := Fraction.Cast.Order.natCast_pos_direct hM
  have hM_inv_nn : 0 ≤ 1 / (M : Rational) := Field.div_nonneg_direct (by decide +kernel) hMpos.le
  let qB : Rational := B / floor
  have hqB_nn : 0 ≤ qB := Field.div_nonneg_direct hB hfloor.le
  let stepBound : Rational :=
    (2 * qB ^ 2 + 8 * qB ^ 3) / ((M : Rational) ^ 2)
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
    have hinner_eq : innerProd v v + scale h (innerProd v dv) = scale G (1 + w) := by
      apply Canonical.ext
      · change G + h * (innerProd v dv).re = G * (1 + (h / G) * (innerProd v dv).re)
        rw [Fraction.Field.div_eq_mul_inv_direct]
        have hc := Fraction.Field.mul_inv_cancel G hG_pos.ne'
        calc
          G + h * (innerProd v dv).re = G + (G * G⁻¹) * (h * (innerProd v dv).re) := by rw [hc]; ring1
          _ = G * (1 + h * G⁻¹ * (innerProd v dv).re) := by ring1
      · change (innerProd v v).im + h * (innerProd v dv).im = G * (0 + (h / G) * (innerProd v dv).im)
        rw [innerProd_self_im_zero v, Fraction.Field.div_eq_mul_inv_direct]
        have hc := Fraction.Field.mul_inv_cancel G hG_pos.ne'
        calc
          0 + h * (innerProd v dv).im = (G * G⁻¹) * (h * (innerProd v dv).im) := by rw [hc]; ring1
          _ = G * (0 + h * G⁻¹ * (innerProd v dv).im) := by ring1
    rw [hinner_eq, principalImLog_posScale hG_pos (1 + w) n]
    have hw_im_eq : w.im = h * berryConnection v dv := by
      change (h / G) * (innerProd v dv).im = h * ((innerProd v dv).im / G)
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]; ring1
    rw [← hw_im_eq]
    have hov := hOverlap k
    have hhG_le : h / G ≤ 1 / ((M : Rational) * floor) := by
      dsimp only [h]
      have h1 : (1 / (M : Rational)) / G = 1 / ((M : Rational) * G) := by
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
          Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
        ring1
      rw [h1]
      exact Field.div_le_div_of_nonneg_left_direct (by decide +kernel)
        (Arithmetic.mul_pos_direct hMpos hfloor)
        (Arithmetic.mul_le_mul_of_nonneg_left_direct hG_ge hMpos.le)
    have hhG_nn : 0 ≤ h / G := Field.div_nonneg_direct hM_inv_nn hG_pos.le
    have hbound_coord : ∀ a : Rational, Fraction.abs a ≤ B →
        Fraction.abs ((h / G) * a) ≤ qB / (M : Rational) ∧ Fraction.abs ((h / G) * a) ≤ 1 / 2 := by
      intro a ha
      rw [abs_mul_direct, abs_of_nonnegative hhG_nn]
      have h1 : (h / G) * Fraction.abs a ≤ (1 / ((M : Rational) * floor)) * B :=
        Arithmetic.mul_le_mul_direct hhG_le ha (Arithmetic.abs_nonneg_direct a)
          (Field.div_nonneg_direct (by decide +kernel) (Arithmetic.mul_pos_direct hMpos hfloor).le)
      have hqM : (1 / ((M : Rational) * floor)) * B = qB / (M : Rational) := by
        dsimp only [qB]
        rw [Fraction.Field.div_eq_mul_inv_direct 1, Fraction.Field.div_eq_mul_inv_direct B,
          Fraction.Field.div_eq_mul_inv_direct _ (M : Rational), Fraction.Field.inv_mul_direct]
        ring1
      rw [hqM] at h1
      have hhalf : qB / (M : Rational) ≤ 1 / 2 := by
        dsimp only [qB]
        have hMfl_pos : 0 < (M : Rational) * floor := Arithmetic.mul_pos_direct hMpos hfloor
        have hmul := Arithmetic.mul_le_mul_of_nonneg_right_direct hMesh
          (Field.inv_pos_direct (Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 2) hMfl_pos)).le
        have hL : 2 * B * (2 * ((M : Rational) * floor))⁻¹ = B / floor / (M : Rational) := by
          rw [Fraction.Field.div_eq_mul_inv_direct B, Fraction.Field.div_eq_mul_inv_direct _ (M : Rational),
            Fraction.Field.inv_mul_direct, Fraction.Field.inv_mul_direct]
          have h2c : (2 : Rational) * (2 : Rational)⁻¹ = 1 := by decide +kernel
          calc
            2 * B * ((2 : Rational)⁻¹ * ((M : Rational)⁻¹ * floor⁻¹))
                = (2 * (2 : Rational)⁻¹) * (B * floor⁻¹ * (M : Rational)⁻¹) := by ring1
            _ = 1 * (B * floor⁻¹ * (M : Rational)⁻¹) := by rw [h2c]
            _ = B * floor⁻¹ * (M : Rational)⁻¹ := by ring1
        have hR : (M : Rational) * floor * (2 * ((M : Rational) * floor))⁻¹ = 1 / 2 := by
          rw [Fraction.Field.inv_mul_direct]
          have hc := Fraction.Field.mul_inv_cancel ((M : Rational) * floor) hMfl_pos.ne'
          have hhalf_eq : (2 : Rational)⁻¹ = 1 / 2 := by decide +kernel
          calc
            (M : Rational) * floor * ((2 : Rational)⁻¹ * ((M : Rational) * floor)⁻¹)
                = ((M : Rational) * floor * ((M : Rational) * floor)⁻¹) * (2 : Rational)⁻¹ := by ring1
            _ = 1 * (2 : Rational)⁻¹ := by rw [hc]
            _ = 1 / 2 := by rw [hhalf_eq]; ring1
        rw [hL, hR] at hmul; exact hmul
      exact ⟨h1, h1.trans hhalf⟩
    have hre_b := hbound_coord (innerProd v dv).re hov.1
    have him_b := hbound_coord (innerProd v dv).im hov.2
    have hsmall := smallStep_imLog_close_im w hre_b.2 him_b.2 n hn
    have hprod_le : 2 * Fraction.abs w.im * Fraction.abs w.re ≤ 2 * (qB / (M : Rational)) ^ 2 := by
      have h1 : Fraction.abs w.im * Fraction.abs w.re ≤ (qB / (M : Rational)) * (qB / (M : Rational)) :=
        Arithmetic.mul_le_mul_direct him_b.1 hre_b.1 (Arithmetic.abs_nonneg_direct w.re)
          (Field.div_nonneg_direct hqB_nn hMpos.le)
      have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct h1 (by decide +kernel : (0 : Rational) ≤ 2)
      have hL : 2 * (Fraction.abs w.im * Fraction.abs w.re) = 2 * Fraction.abs w.im * Fraction.abs w.re := by ring1
      have hR : 2 * (qB / (M : Rational) * (qB / (M : Rational))) = 2 * (qB / (M : Rational)) ^ 2 := by ring1
      rw [hL, hR] at h2; exact h2
    have hcube_le : 8 * Fraction.abs w.im ^ 3 ≤ 8 * (qB / (M : Rational)) ^ 3 :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct w.im) him_b.1 3)
        (by decide +kernel : (0 : Rational) ≤ 8)
    have hMge1 : (1 : Rational) ≤ (M : Rational) := by
      have h1 := Fraction.Cast.Order.natCast_le_direct hM
      have h1eq : ((1 : Nat) : Rational) = 1 := by decide +kernel
      rw [h1eq] at h1; exact h1
    have hM3_ge_M2 : (M : Rational) ^ 2 ≤ (M : Rational) ^ 3 := by
      have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hMge1 (Arithmetic.pow_nonneg_direct hMpos.le 2)
      have hL : (M : Rational) ^ 2 * 1 = (M : Rational) ^ 2 := by ring1
      have hR : (M : Rational) ^ 2 * (M : Rational) = (M : Rational) ^ 3 := by ring1
      rw [hL, hR] at h1; exact h1
    have hcube_M2 : 8 * (qB / (M : Rational)) ^ 3 ≤ 8 * qB ^ 3 / (M : Rational) ^ 2 := by
      have heq : 8 * (qB / (M : Rational)) ^ 3 = (8 * qB ^ 3) / (M : Rational) ^ 3 := by
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.mul_pow_direct,
          ← Fraction.Field.inv_pow_direct, Fraction.Field.div_eq_mul_inv_direct]
        ring1
      rw [heq]
      exact Field.div_le_div_of_nonneg_left_direct
        (Arithmetic.mul_nonneg_direct (by decide +kernel) (Arithmetic.pow_nonneg_direct hqB_nn 3))
        (Arithmetic.pow_pos_direct hMpos 2) hM3_ge_M2
    have hsq_eq : 2 * (qB / (M : Rational)) ^ 2 = (2 * qB ^ 2) / (M : Rational) ^ 2 := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.mul_pow_direct,
        ← Fraction.Field.inv_pow_direct, Fraction.Field.div_eq_mul_inv_direct]
      ring1
    have hcomb := Arithmetic.add_le_add_direct (hprod_le.trans_eq hsq_eq) (hcube_le.trans hcube_M2)
    have hR : (2 * qB ^ 2) / (M : Rational) ^ 2 + (8 * qB ^ 3) / (M : Rational) ^ 2 = stepBound := by
      dsimp only [stepBound]
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
        Fraction.Field.div_eq_mul_inv_direct]
      ring1
    rw [hR] at hcomb
    exact hsmall.trans hcomb
  have htot := finSumRat_sub_abs_le _ _ stepBound hstep
  have hcancel : (M : Rational) * stepBound = (2 * qB ^ 2 + 8 * qB ^ 3) / (M : Rational) := by
    dsimp only [stepBound]
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    have hsq : ((M : Rational) ^ 2)⁻¹ = (M : Rational)⁻¹ * (M : Rational)⁻¹ := by
      have h := Fraction.Field.inv_mul_direct (M : Rational) (M : Rational)
      have hL : (M : Rational) * (M : Rational) = (M : Rational) ^ 2 := by ring1
      rw [hL] at h; exact h
    rw [hsq]
    have hc := Fraction.Field.mul_inv_cancel (M : Rational) hMpos.ne'
    calc
      (M : Rational) * ((2 * qB ^ 2 + 8 * qB ^ 3) * ((M : Rational)⁻¹ * (M : Rational)⁻¹))
          = ((M : Rational) * (M : Rational)⁻¹) * ((2 * qB ^ 2 + 8 * qB ^ 3) * (M : Rational)⁻¹) := by ring1
      _ = 1 * ((2 * qB ^ 2 + 8 * qB ^ 3) * (M : Rational)⁻¹) := by rw [hc]
      _ = (2 * qB ^ 2 + 8 * qB ^ 3) * (M : Rational)⁻¹ := by ring1
  rw [hcancel] at htot
  exact htot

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
  have hnPos : 0 < n := Nat.lt_of_lt_of_le hN₀ hn
  have hpi_b := piApprox_bounds n hnPos
  have h2pi_ge4 : (4 : Rational) ≤ 2 * piApprox n := by
    have h := Arithmetic.mul_le_mul_of_nonneg_left_direct hpi_b.1 (by decide +kernel : (0 : Rational) ≤ 2)
    have hL : (2 : Rational) * 2 = 4 := by decide +kernel
    rw [hL] at h; exact h
  have h2pi_le8 : 2 * piApprox n ≤ 8 := by
    have h := Arithmetic.mul_le_mul_of_nonneg_left_direct hpi_b.2 (by decide +kernel : (0 : Rational) ≤ 2)
    have hR : (2 : Rational) * 4 = 8 := by decide +kernel
    rw [hR] at h; exact h
  have h2pi_pos : (0 : Rational) < 2 * piApprox n :=
    (by decide +kernel : (0 : Rational) < 4).trans_le h2pi_ge4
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
