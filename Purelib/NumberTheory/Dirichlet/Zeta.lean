module

public import Purelib.Calculus.Analytic.ComplexVal
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.NumberTheory.Dirichlet.Character
public import Purelib.NumberTheory.Dirichlet.ComplexLog
public import Purelib.NumberTheory.Dirichlet.RatSeries
import Purelib.Algebra.FiniteSum.Prefix
import Purelib.Algebra.Group.Negation
import Purelib.Algebra.NatCast
import Purelib.Calculus.Analytic.Majorant
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.SharpTriangle
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Riemann zeta, Dirichlet `L`-functions, and Abel continuation on `Re(s) > 0`

Core Tier 2 analytic lift of the exact rational Dirichlet foundation onto `ComplexVal`
(zero `CCL`, zero `Approximation.*`, zero integrals, zero quotients, zero axioms):

- **Exact `q = 2^d`-adic condensation on the full half-plane `Re(s) > 1`**: closed-form Cauchy
  cutoffs (`dirichletCutoff`) and explicit tail bounds (`dirichlet_tail_normLe_of_pow`) for
  `dirichletL` and `riemannZeta`, with exact agreement against Tier 1 `RatSeries` at every natural
  integer `s = k`.
- **Complex Abel summation on `Re(s) > 0`**: constructs `dirichletLNonPrincipal` for every
  non-principal character and `dirichletEta` across the full half-plane `Re(s) > 0` (including
  `L(1, χ)` and the entire critical strip `0 < Re(s) < 1`), proves the exact doubling identity
  `η(s) ≈ (1 - 2 · 2^{-s}) · ζ(s)` on `Re(s) > 1`, and defines the analytic continuation
  `riemannZetaCont`.
-/

namespace Purelib.NumberTheory.Dirichlet

open Purelib.Algebra
open Purelib.Algebra.FiniteSum
open Purelib.Calculus.Analytic
open Purelib.Calculus.Analytic.ComplexVal
open Purelib.Calculus.Analytic.Majorant
open Purelib.Data.Gaussian.Basic (Canonical ext)
open Purelib.Data.Gaussian.Norm.Basic
  (normSq normSq_eq_canonical normSq_nonneg normSq_zero normSq_one normSq_neg normSq_mul)
open Purelib.Data.Gaussian.Norm.SharpTriangle (normSq_prefixSum_le_sq)
open Purelib.Data.Nat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct natCast_le_direct)
open Purelib.Data.Rat.Fraction.Field (div_mul_cancel_of_ne mul_right_cancel_of_ne mul_pow_direct two_halves)
open Purelib.Data.Rat.Fraction.Order

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

/-! ### Elementary rational, Gaussian, and `ComplexVal` helpers -/

private theorem rat_add_nonneg {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := Arithmetic.add_le_add_direct ha hb
  rwa [_root_.add_zero] at h

private theorem add_le_add_left_rat {a b : Rational} (h : a ≤ b) (c : Rational) : c + a ≤ c + b :=
  Arithmetic.add_le_add_direct (Basic.le_refl c) h

private theorem natCast_rat_pos {n : Nat} (hn : 1 ≤ n) : (0 : Rational) < ((n : Nat) : Rational) :=
  natCast_pos_direct (by omega0)

private theorem natCast_rat_nonneg (n : Nat) : (0 : Rational) ≤ ((n : Nat) : Rational) := by
  have h := natCast_le_direct (Nat.zero_le n)
  rwa [Nat.cast_zero] at h

private theorem normSq_real (q : Rational) : normSq (⟨q, 0⟩ : Canonical) = q ^ 2 := by
  rw [normSq_eq_canonical]
  change q * q + 0 * 0 = q ^ 2
  ring1

private theorem real_mul_real (a b : Rational) :
    (⟨a, 0⟩ : Canonical) * (⟨b, 0⟩ : Canonical) = ⟨a * b, 0⟩ := by
  apply ext
  · change a * b - 0 * 0 = a * b; ring1
  · change a * 0 + 0 * b = 0; ring1

private theorem real_add_real (a b : Rational) :
    (⟨a, 0⟩ : Canonical) + (⟨b, 0⟩ : Canonical) = ⟨a + b, 0⟩ := by
  apply ext
  · rfl
  · change (0 : Rational) + 0 = 0; ring1

private theorem natCast_pow_rat (a : Nat) :
    ∀ k : Nat, ((a ^ k : Nat) : Rational) = ((a : Nat) : Rational) ^ k
  | 0 => rfl
  | k + 1 => by rw [Nat.pow_succ, pow_succ, NatCast.mul, natCast_pow_rat a k]

private theorem nat_lt_pow_of_two_le {q : Nat} (hq : 2 ≤ q) : ∀ k : Nat, k < q ^ k
  | 0 => by rw [Nat.pow_zero]; exact Nat.zero_lt_one
  | k + 1 => by
      have ih := nat_lt_pow_of_two_le hq k
      have hStep : q ^ (k + 1) = q ^ k * q := rfl
      have hMul : q ^ k * 2 ≤ q ^ k * q := Nat.mul_le_mul_left (q ^ k) hq
      omega0

private theorem two_pow_ge_two {d : Nat} (hd : 1 ≤ d) : 2 ≤ 2 ^ d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  induction k with
  | zero => decide +kernel
  | succ t ih =>
      have hStep : 2 ^ (1 + (t + 1)) = 2 ^ (1 + t) * 2 := rfl
      rw [hStep]
      exact Nat.le_trans (ih (Nat.le_add_right 1 t)) (Nat.le_mul_of_pos_right _ (by decide : 0 < 2))

private theorem ratCeilNat_ge_one (x : Rational) : 1 ≤ ratCeilNat x := by
  unfold ratCeilNat; exact Nat.succ_pos _

/-- Closed-form exponential decay helper: `A / 2^K ≤ eps` whenever `ratCeilNat (A / eps) ≤ K`. -/
public theorem div_two_pow_le_eps {A eps : Rational} (hEps : 0 < eps)
    {K : Nat} (hK : ratCeilNat (A / eps) ≤ K) :
    A / ((2 ^ K : Nat) : Rational) ≤ eps := by
  have h2KPos : (0 : Rational) < ((2 ^ K : Nat) : Rational) := natCast_rat_pos (Nat.pow_pos (by omega0))
  apply (Field.div_le_iff_pos h2KPos).mpr
  have h1 : A / eps ≤ ((ratCeilNat (A / eps) : Nat) : Rational) := le_ratCeilNat (A / eps)
  have h2 : ((ratCeilNat (A / eps) : Nat) : Rational) ≤ ((K : Nat) : Rational) := natCast_le_direct hK
  have h3 : ((K : Nat) : Rational) ≤ ((2 ^ K : Nat) : Rational) :=
    natCast_le_direct (Nat.le_of_lt (nat_lt_pow_of_two_le (Nat.le_refl 2) K))
  have hChain : A / eps ≤ ((2 ^ K : Nat) : Rational) :=
    Basic.le_trans _ _ _ (Basic.le_trans _ _ _ h1 h2) h3
  have hMul := Arithmetic.mul_le_mul_of_nonneg_left_direct hChain hEps.le
  have hL : eps * (A / eps) = A := by
    rw [_root_.mul_comm]; exact div_mul_cancel_of_ne A eps hEps.ne'
  rwa [hL] at hMul

private theorem half_pos {e : Rational} (he : 0 < e) : 0 < e / 2 :=
  Field.div_pos_direct he (by decide +kernel)

private theorem ite_eq_left {p : Prop} [Decidable p] {α : Sort u} {a b : α} (h : p) :
    (if p then a else b) = a := by
  cases ‹Decidable p› with
  | isTrue _ => rfl
  | isFalse hn => exact (hn h).elim

private theorem ite_eq_right {p : Prop} [Decidable p] {α : Sort u} {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  cases ‹Decidable p› with
  | isTrue hp => exact (h hp).elim
  | isFalse _ => rfl

private theorem prefixSum_range_normLe (f : Nat → ComplexVal) (r : Nat → Rational) (M : Nat) :
    ∀ K : Nat, (∀ j, j < K → NormLe (f (M + j)) (r j)) →
      NormLe (ComplexVal.sub (ComplexVal.prefixSum f (M + K)) (ComplexVal.prefixSum f M))
        (Prefix.coordinateSum r K) := by
  intro K h
  exact normLe_of_eqv (eqv_symm (prefixSum_sub_append f M K))
    (normLe_prefixSum (fun j => f (M + j)) r K h)

private theorem prefixSum_eq_sum_canonical (f : Nat → Canonical) :
    ∀ n : Nat, Prefix.prefixSum n f = Prefix.sum f n
  | 0 => rfl
  | n + 1 => by
      rw [Prefix.prefixSum_succ_last, Prefix.sum_succ, prefixSum_eq_sum_canonical f n]

private theorem coordinateSum_const_le (c : Rational) (hc : 0 ≤ c) :
    ∀ n : Nat, Prefix.coordinateSum (fun _ => c) n = ((n : Nat) : Rational) * c
  | 0 => by rw [Prefix.coordinateSum_zero, Nat.cast_zero, MulZeroClass.zero_mul]
  | n + 1 => by
      rw [Prefix.coordinateSum_succ, coordinateSum_const_le c hc n, NatCast.add, Nat.cast_one]
      ring1

private theorem coordinateSum_le_of_le (f g : Nat → Rational) :
    ∀ n : Nat, (∀ j, j < n → f j ≤ g j) →
      Prefix.coordinateSum f n ≤ Prefix.coordinateSum g n
  | 0, _ => Basic.le_refl 0
  | n + 1, h => by
      rw [Prefix.coordinateSum_succ, Prefix.coordinateSum_succ]
      exact Arithmetic.add_le_add_direct
        (coordinateSum_le_of_le f g n (fun j hj => h j (by omega0)))
        (h n (by omega0))

private theorem coordinateSum_inv_two_pow_le (K : Nat) :
    ∀ L : Nat,
      Prefix.coordinateSum (fun r => 1 / ((2 ^ (K + r) : Nat) : Rational)) L ≤
        2 / ((2 ^ K : Nat) : Rational) := by
  intro L
  have h2Cast : ((2 : Nat) : Rational) = (2 : Rational) := by decide +kernel
  have hRewrite : Prefix.coordinateSum (fun r => 1 / ((2 ^ (K + r) : Nat) : Rational)) L =
      Prefix.coordinateSum (fun r => (1 / 2 : Rational) ^ (K + r)) L := by
    apply Prefix.coordinateSum_congr
    intro r
    rw [natCast_pow_rat 2 (K + r), h2Cast]
    have h2 : (2 : Rational) ≠ 0 := by decide +kernel
    have hPow : ((1 / 2 : Rational) ^ (K + r)) * ((2 : Rational) ^ (K + r)) = 1 := by
      rw [← mul_pow_direct, div_mul_cancel_of_ne 1 2 h2, one_pow]
    have hDenPos : 0 < (2 : Rational) ^ (K + r) := Arithmetic.pow_pos_direct (by decide +kernel) (K + r)
    apply mul_right_cancel_of_ne hDenPos.ne'
    rw [div_mul_cancel_of_ne 1 _ hDenPos.ne', hPow]
  rw [hRewrite]
  have hGeo := geom_tail_sum_le (by decide +kernel : (0 : Rational) ≤ 1 / 2)
    (by decide +kernel : (1 / 2 : Rational) < 1) K L
  have hRHS : (1 / 2 : Rational) ^ K / (1 - 1 / 2 : Rational) = 2 / ((2 ^ K : Nat) : Rational) := by
    have hHalf : (1 - 1 / 2 : Rational) = 1 / 2 := by decide +kernel
    have h2KPos : (0 : Rational) < (2 : Rational) ^ K := Arithmetic.pow_pos_direct (by decide +kernel) K
    rw [hHalf, natCast_pow_rat 2 K, h2Cast]
    apply mul_right_cancel_of_ne (by decide +kernel : (1 / 2 : Rational) ≠ 0)
    rw [div_mul_cancel_of_ne _ _ (by decide +kernel)]
    apply mul_right_cancel_of_ne h2KPos.ne'
    have h1 : (1 / 2 : Rational) ^ K * ((2 : Rational) ^ K) = 1 := by
      rw [← mul_pow_direct, div_mul_cancel_of_ne 1 2 (by decide +kernel), one_pow]
    rw [h1]
    calc
      (1 : Rational) = 2 * (1 / 2 : Rational) := by decide +kernel
      _ = (2 / ((2 : Rational) ^ K) * ((2 : Rational) ^ K)) * (1 / 2 : Rational) := by
            rw [div_mul_cancel_of_ne 2 _ h2KPos.ne']
      _ = 2 / ((2 : Rational) ^ K) * (1 / 2 : Rational) * ((2 : Rational) ^ K) := by ring1
  rwa [hRHS] at hGeo

/-- Reverse lower bound from a product lower bound and right-factor upper bound:
`NormGe (a * b) r` and `NormLe b M` (`M > 0`) imply `NormGe a (r / M)`. -/
public theorem normGe_of_mul_normGe_normLe {a b : ComplexVal} {r M : Rational}
    (hr : 0 ≤ r) (hM : 0 < M) (hProd : NormGe (ComplexVal.mul a b) r) (hB : NormLe b M) :
    NormGe a (r / M) := by
  have hQNN : 0 ≤ r / M := Field.div_nonneg_direct hr hM.le
  refine ⟨hQNN, fun e he heLe => ?_⟩
  have hSubNN : 0 ≤ r / M - e := Arithmetic.sub_nonneg_direct heLe
  cases Basic.le_total ((r / M - e) ^ 2) (normSq (a.approx e he)) with
  | inl hle => exact hle
  | inr hgt =>
      by_cases hEq : normSq (a.approx e he) = (r / M - e) ^ 2
      · rw [hEq]
      · have hLt : normSq (a.approx e he) < (r / M - e) ^ 2 :=
          ⟨hgt, fun h => hEq (Basic.le_antisymm _ _ hgt h)⟩
        have hSubPos : 0 < r / M - e := by
          by_cases h0 : r / M - e = 0
          · rw [h0] at hLt
            have h0sq : (0 : Rational) ^ 2 = 0 := by ring1
            rw [h0sq] at hLt
            exact False.elim (hLt.2 (normSq_nonneg _))
          · exact ⟨hSubNN, fun h => h0 (Basic.le_antisymm _ _ h hSubNN)⟩
        let gap := (r / M - e) ^ 2 - normSq (a.approx e he)
        have hGapPos : 0 < gap := Arithmetic.sub_pos_direct hLt
        let δ := min (r / M - e) (gap / (2 * (r / M - e)))
        have hδPos : 0 < δ := Basic.lt_min hSubPos
          (Field.div_pos_direct hGapPos (Arithmetic.mul_pos_direct (by decide +kernel) hSubPos))
        have hδLe1 : δ ≤ r / M - e := Basic.min_le_left _ _
        have hδLe2 : δ ≤ gap / (2 * (r / M - e)) := Basic.min_le_right _ _
        have hSqBound : normSq (a.approx e he) ≤ (r / M - e - δ) ^ 2 := by
          have hMul : 2 * (r / M - e) * δ ≤ gap := by
            have hM1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hδLe2
              (Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 2) hSubPos).le
            have hL : 2 * (r / M - e) * (gap / (2 * (r / M - e))) = gap := by
              rw [_root_.mul_comm]
              exact div_mul_cancel_of_ne gap _ (Arithmetic.mul_pos_direct (by decide +kernel) hSubPos).ne'
            rwa [hL] at hM1
          have hD : (r / M - e - δ) ^ 2 - normSq (a.approx e he) =
              (gap - 2 * (r / M - e) * δ) + δ ^ 2 := by unfold gap; ring1
          exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸
            rat_add_nonneg (Arithmetic.sub_nonneg_direct hMul) (Arithmetic.sq_nonneg_direct δ))
        have hAApprox : NormLe (ofGaussian (a.approx e he)) (r / M - e - δ) :=
          (normLe_ofGaussian_iff _ (Arithmetic.sub_nonneg_direct hδLe1)).mpr hSqBound
        have hALe : NormLe a (r / M - δ) := by
          have hSum := normLe_of_eqv (add_sub_cancel_eqv (ofGaussian (a.approx e he)) a)
            (normLe_add hAApprox (normLe_sub_symm (normLe_approx_sub a e he)))
          have hE : r / M - e - δ + e = r / M - δ := by ring1
          rwa [hE] at hSum
        have hProdLe := normLe_mul hALe hB
        have hContra := le_of_normGe_normLe hProd hProdLe
        have hProdEq : (r / M - δ) * M = r - δ * M := by
          rw [_root_.sub_mul, div_mul_cancel_of_ne r M hM.ne']
        rw [hProdEq] at hContra
        have hPos : 0 < δ * M := Arithmetic.mul_pos_direct hδPos hM
        have hSub := Arithmetic.sub_le_sub_right_direct hContra (r - δ * M)
        have hL : r - (r - δ * M) = δ * M := by ring1
        have hR : r - δ * M - (r - δ * M) = 0 := by ring1
        rw [hL, hR] at hSub
        exact False.elim (hPos.2 hSub)

/-- Reverse triangle inequality for `ComplexVal.sub`:
`NormLe a r1`, `NormGe b r2`, and `r1 ≤ r2` imply `NormGe (sub a b) (r2 - r1)`. -/
public theorem normGe_sub_of_normLe_normGe {a b : ComplexVal} {r1 r2 : Rational}
    (h1 : NormLe a r1) (h2 : NormGe b r2) (hLe : r1 ≤ r2) :
    NormGe (ComplexVal.sub a b) (r2 - r1) := by
  refine ⟨Arithmetic.sub_nonneg_direct hLe, fun e he heLe => ?_⟩
  have hSubNN : 0 ≤ r2 - r1 - e := Arithmetic.sub_nonneg_direct heLe
  cases Basic.le_total ((r2 - r1 - e) ^ 2) (normSq ((ComplexVal.sub a b).approx e he)) with
  | inl hle => exact hle
  | inr hgt =>
      by_cases hEq : normSq ((ComplexVal.sub a b).approx e he) = (r2 - r1 - e) ^ 2
      · rw [hEq]
      · have hLt : normSq ((ComplexVal.sub a b).approx e he) < (r2 - r1 - e) ^ 2 :=
          ⟨hgt, fun h => hEq (Basic.le_antisymm _ _ hgt h)⟩
        have hSubPos : 0 < r2 - r1 - e := by
          by_cases h0 : r2 - r1 - e = 0
          · rw [h0] at hLt
            have h0sq : (0 : Rational) ^ 2 = 0 := by ring1
            rw [h0sq] at hLt
            exact False.elim (hLt.2 (normSq_nonneg _))
          · exact ⟨hSubNN, fun h => h0 (Basic.le_antisymm _ _ h hSubNN)⟩
        let gap := (r2 - r1 - e) ^ 2 - normSq ((ComplexVal.sub a b).approx e he)
        have hGapPos : 0 < gap := Arithmetic.sub_pos_direct hLt
        let δ := min (r2 - r1 - e) (gap / (2 * (r2 - r1 - e)))
        have hδPos : 0 < δ := Basic.lt_min hSubPos
          (Field.div_pos_direct hGapPos (Arithmetic.mul_pos_direct (by decide +kernel) hSubPos))
        have hδLe1 : δ ≤ r2 - r1 - e := Basic.min_le_left _ _
        have hδLe2 : δ ≤ gap / (2 * (r2 - r1 - e)) := Basic.min_le_right _ _
        have hSqBound : normSq ((ComplexVal.sub a b).approx e he) ≤ (r2 - r1 - e - δ) ^ 2 := by
          have hMul : 2 * (r2 - r1 - e) * δ ≤ gap := by
            have hM1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hδLe2
              (Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 2) hSubPos).le
            have hL : 2 * (r2 - r1 - e) * (gap / (2 * (r2 - r1 - e))) = gap := by
              rw [_root_.mul_comm]
              exact div_mul_cancel_of_ne gap _ (Arithmetic.mul_pos_direct (by decide +kernel) hSubPos).ne'
            rwa [hL] at hM1
          have hD : (r2 - r1 - e - δ) ^ 2 - normSq ((ComplexVal.sub a b).approx e he) =
              (gap - 2 * (r2 - r1 - e) * δ) + δ ^ 2 := by unfold gap; ring1
          exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸
            rat_add_nonneg (Arithmetic.sub_nonneg_direct hMul) (Arithmetic.sq_nonneg_direct δ))
        have hDiffLe : NormLe (ComplexVal.sub a b) (r2 - r1 - δ) := by
          have hA : NormLe (ofGaussian ((ComplexVal.sub a b).approx e he)) (r2 - r1 - e - δ) :=
            (normLe_ofGaussian_iff _ (Arithmetic.sub_nonneg_direct hδLe1)).mpr hSqBound
          have hS := normLe_of_eqv
            (add_sub_cancel_eqv (ofGaussian ((ComplexVal.sub a b).approx e he)) (ComplexVal.sub a b))
            (normLe_add hA (normLe_sub_symm (normLe_approx_sub (ComplexVal.sub a b) e he)))
          have hE : r2 - r1 - e - δ + e = r2 - r1 - δ := by ring1
          rwa [hE] at hS
        have hBLe : NormLe b (r2 - δ) := by
          have hBEq : Eqv (ComplexVal.sub a (ComplexVal.sub a b)) b := by
            apply eqv_trans (sub_eqv_add_neg _ _)
            apply eqv_trans (add_congr (eqv_refl a) (eqv_trans (neg_sub a b) (sub_eqv_add_neg b a)))
            apply eqv_trans (add_congr (eqv_refl a) (add_comm b (ComplexVal.neg a)))
            apply eqv_trans (eqv_symm (add_assoc a (ComplexVal.neg a) b))
            exact eqv_trans (add_congr (add_neg_eqv_zero a) (eqv_refl b)) (zero_add b)
          have hS := normLe_of_eqv hBEq (normLe_sub h1 hDiffLe)
          have hE : r1 + (r2 - r1 - δ) = r2 - δ := by ring1
          rwa [hE] at hS
        have hContra := le_of_normGe_normLe h2 hBLe
        have hS := Arithmetic.sub_le_sub_right_direct hContra (r2 - δ)
        have hL : r2 - (r2 - δ) = δ := by ring1
        have hR : r2 - δ - (r2 - δ) = 0 := by ring1
        rw [hL, hR] at hS
        exact False.elim (hδPos.2 hS)

/-! ### Exact `q = 2^d`-adic condensation on the full half-plane `Re(s) > 1` -/

/-- Exact condensation exponent `d ≥ 1` such that `1 + 1 / d ≤ σ` whenever `1 < σ`. -/
public def condExp (σ : Rational) : Nat :=
  ratCeilNat (1 / (σ - 1))

/-- Exact condensation base `q = 2^d ≥ 2` for `q`-adic block summation on `Re(s) > 1`. -/
public def condBase (σ : Rational) : Nat :=
  2 ^ condExp σ

/-- `1 ≤ condExp σ` for all `σ`. -/
public theorem condExp_ge_one (σ : Rational) : 1 ≤ condExp σ :=
  ratCeilNat_ge_one (1 / (σ - 1))

/-- `2 ≤ condBase σ` for all `σ`. -/
public theorem condBase_ge_two (σ : Rational) : 2 ≤ condBase σ :=
  two_pow_ge_two (condExp_ge_one σ)

private theorem one_add_inv_condExp_le {σ : Rational} (hσ : 1 < σ) :
    1 + 1 / ((condExp σ : Nat) : Rational) ≤ σ := by
  have hSubPos : 0 < σ - 1 := Arithmetic.sub_pos_direct hσ
  have hdPos : (0 : Rational) < ((condExp σ : Nat) : Rational) := natCast_rat_pos (condExp_ge_one σ)
  have hCeil : 1 / (σ - 1) ≤ ((condExp σ : Nat) : Rational) := le_ratCeilNat (1 / (σ - 1))
  have hInv : 1 / ((condExp σ : Nat) : Rational) ≤ σ - 1 := by
    apply (Field.div_le_iff_pos hdPos).mpr
    have hM := Arithmetic.mul_le_mul_of_nonneg_left_direct hCeil hSubPos.le
    have hL : (σ - 1) * (1 / (σ - 1)) = 1 := by
      rw [_root_.mul_comm]; exact div_mul_cancel_of_ne 1 (σ - 1) hSubPos.ne'
    rwa [hL] at hM
  have hA := add_le_add_left_rat hInv 1
  have hR : 1 + (σ - 1) = σ := by ring1
  rwa [hR] at hA

private theorem natPow_pow_block_normLe (d k n : Nat) (hd : 1 ≤ d)
    {s : Canonical} (hs0 : 0 ≤ s.re) (hRe : 1 + 1 / ((d : Nat) : Rational) ≤ s.re)
    (hn : (2 ^ d) ^ k ≤ n) :
    NormLe (natPow n (Nat.le_trans (Nat.pow_pos (Nat.pow_pos (by omega0))) hn) (ofGaussian s))
      (1 / (((((2 ^ d) ^ k : Nat) : Rational)) * ((2 ^ k : Nat) : Rational))) := by
  have hPowEq : (2 ^ d) ^ k = (2 ^ k) ^ d := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
  have hBasePos : 1 ≤ (2 ^ k) ^ d := Nat.pow_pos (Nat.pow_pos (by omega0))
  have hBaseAt : NormLe (natPow ((2 ^ k) ^ d) hBasePos (ofGaussian ⟨1 + 1 / ((d : Nat) : Rational), 0⟩))
      (1 / ((((2 ^ k) ^ d : Nat) : Rational) * ((2 ^ k : Nat) : Rational))) := by
    apply normLe_of_eqv (eqv_symm (natPow_pow_one_add_inv (2 ^ k) (Nat.pow_pos (by omega0)) d hd))
    have hDenPos : (0 : Rational) < ((((2 ^ k) ^ d : Nat) : Rational) * ((2 ^ k : Nat) : Rational)) :=
      Arithmetic.mul_pos_direct (natCast_rat_pos hBasePos) (natCast_rat_pos (Nat.pow_pos (by omega0)))
    exact (normLe_ofGaussian_iff _ (Field.div_nonneg_direct (by decide +kernel) hDenPos.le)).mpr
      (by rw [normSq_real])
  have hBaseAtS : NormLe (natPow ((2 ^ k) ^ d) hBasePos (ofGaussian s))
      (1 / ((((2 ^ k) ^ d : Nat) : Rational) * ((2 ^ k : Nat) : Rational))) :=
    natPow_normLe_of_re_le ((2 ^ k) ^ d) hBasePos hRe hBaseAt
  have hn' : (2 ^ k) ^ d ≤ n := hPowEq ▸ hn
  have hStep := natPow_normLe_of_base_le hBasePos hn' hs0 hBaseAtS
  have hEqB : 1 / ((((2 ^ k) ^ d : Nat) : Rational) * ((2 ^ k : Nat) : Rational)) =
      1 / ((((2 ^ d) ^ k : Nat) : Rational) * ((2 ^ k : Nat) : Rational)) := by rw [← hPowEq]
  rw [hEqB] at hStep
  exact hStep

/-- Exact `q`-adic block decay of `n^{-s}` on ALL `Re(s) > 1`:
for `q = condBase s.re` and every `n ≥ q^k`, `|n^{-s}| ≤ 1 / (q^k · 2^k)`. -/
public theorem natPow_condBlock_normLe {s : Canonical} (hRe : 1 < s.re) (k : Nat)
    {n : Nat} (hn : (condBase s.re) ^ k ≤ n) :
    NormLe (natPow n (Nat.le_trans (Nat.pow_pos (by have := condBase_ge_two s.re; omega0)) hn) (ofGaussian s))
      (1 / ((((condBase s.re) ^ k : Nat) : Rational) * ((2 ^ k : Nat) : Rational))) :=
  natPow_pow_block_normLe (condExp s.re) k n (condExp_ge_one s.re)
    (Basic.le_trans 0 1 s.re (by decide +kernel) hRe.le) (one_add_inv_condExp_le hRe) hn

private theorem dirichlet_block_sum_normLe (a : Nat → ComplexVal) {C : Rational} (hC : 0 ≤ C)
    (ha : ∀ n, 1 ≤ n → NormLe (a n) C) {s : Canonical} (hRe : 1 < s.re) (k : Nat)
    {M N : Nat} (hM : (condBase s.re) ^ k ≤ M) (hMN : M ≤ N) (hN : N ≤ (condBase s.re) ^ (k + 1)) :
    NormLe
      (ComplexVal.sub
        (ComplexVal.prefixSum
          (fun j => ComplexVal.mul (a (j + 1)) (natPow (j + 1) (Nat.succ_pos j) (ofGaussian s))) N)
        (ComplexVal.prefixSum
          (fun j => ComplexVal.mul (a (j + 1)) (natPow (j + 1) (Nat.succ_pos j) (ofGaussian s))) M))
      (C * ((condBase s.re : Nat) : Rational) * (1 / ((2 ^ k : Nat) : Rational))) := by
  obtain ⟨len, hLen⟩ := Nat.exists_eq_add_of_le hMN
  rw [hLen]
  have hq2 : 2 ≤ condBase s.re := condBase_ge_two s.re
  have hqkPos : (0 : Rational) < (((condBase s.re) ^ k : Nat) : Rational) :=
    natCast_rat_pos (Nat.pow_pos (by omega0))
  have h2kPos : (0 : Rational) < ((2 ^ k : Nat) : Rational) := natCast_rat_pos (Nat.pow_pos (by omega0))
  have hTerm := prefixSum_range_normLe
    (fun j => ComplexVal.mul (a (j + 1)) (natPow (j + 1) (Nat.succ_pos j) (ofGaussian s)))
    (fun _ => C * (1 / ((((condBase s.re) ^ k : Nat) : Rational) * ((2 ^ k : Nat) : Rational)))) M len
    (fun j _ =>
      normLe_mul (ha (M + j + 1) (Nat.succ_pos _))
        (natPow_condBlock_normLe hRe k (Nat.le_trans hM (by omega0))))
  refine normLe_mono hTerm ?_
  have hConstNN : 0 ≤ C * (1 / ((((condBase s.re) ^ k : Nat) : Rational) * ((2 ^ k : Nat) : Rational))) :=
    Arithmetic.mul_nonneg_direct hC
      (Field.div_nonneg_direct (by decide +kernel) (Arithmetic.mul_pos_direct hqkPos h2kPos).le)
  rw [coordinateSum_const_le _ hConstNN len]
  have hLenLe : len ≤ (condBase s.re) ^ k * (condBase s.re) := by
    have hPowSucc : (condBase s.re) ^ (k + 1) = (condBase s.re) ^ k * (condBase s.re) := rfl
    omega0
  have hLenRat : ((len : Nat) : Rational) ≤
      (((condBase s.re) ^ k : Nat) : Rational) * ((condBase s.re : Nat) : Rational) := by
    rw [← NatCast.mul]; exact natCast_le_direct hLenLe
  have hMul := Arithmetic.mul_le_mul_of_nonneg_right_direct hLenRat hConstNN
  have hEq : (((condBase s.re) ^ k : Nat) : Rational) * ((condBase s.re : Nat) : Rational) *
      (C * (1 / ((((condBase s.re) ^ k : Nat) : Rational) * ((2 ^ k : Nat) : Rational)))) =
      C * ((condBase s.re : Nat) : Rational) * (1 / ((2 ^ k : Nat) : Rational)) := by
    have hDenPos : (0 : Rational) < (((condBase s.re) ^ k : Nat) : Rational) * ((2 ^ k : Nat) : Rational) :=
      Arithmetic.mul_pos_direct hqkPos h2kPos
    apply mul_right_cancel_of_ne hDenPos.ne'
    calc
      (((condBase s.re) ^ k : Nat) : Rational) * ((condBase s.re : Nat) : Rational) *
          (C * (1 / ((((condBase s.re) ^ k : Nat) : Rational) * ((2 ^ k : Nat) : Rational)))) *
          ((((condBase s.re) ^ k : Nat) : Rational) * ((2 ^ k : Nat) : Rational)) =
        (((condBase s.re) ^ k : Nat) : Rational) * ((condBase s.re : Nat) : Rational) * C *
          (1 / ((((condBase s.re) ^ k : Nat) : Rational) * ((2 ^ k : Nat) : Rational)) *
            ((((condBase s.re) ^ k : Nat) : Rational) * ((2 ^ k : Nat) : Rational))) := by ring1
      _ = (((condBase s.re) ^ k : Nat) : Rational) * ((condBase s.re : Nat) : Rational) * C * 1 := by
            rw [div_mul_cancel_of_ne 1 _ hDenPos.ne']
      _ = C * ((condBase s.re : Nat) : Rational) * (((condBase s.re) ^ k : Nat) : Rational) *
            (1 / ((2 ^ k : Nat) : Rational) * ((2 ^ k : Nat) : Rational)) := by
            rw [div_mul_cancel_of_ne 1 _ h2kPos.ne']; ring1
      _ = C * ((condBase s.re : Nat) : Rational) * (1 / ((2 ^ k : Nat) : Rational)) *
            ((((condBase s.re) ^ k : Nat) : Rational) * ((2 ^ k : Nat) : Rational)) := by ring1
  rwa [hEq] at hMul

/-- **Universal `q = 2^d`-adic Dirichlet tail bound on ALL `Re(s) > 1`**:
for any coefficient sequence `a` bounded by `C ≥ 0`, any `s` with `1 < s.re`, and any `K, M, N`
with `(condBase s.re)^K ≤ M ≤ N`, the tail sum from `M` to `N` has modulus at most
`2 * C * condBase s.re / 2^K`. -/
public theorem dirichlet_tail_normLe_of_pow (a : Nat → ComplexVal) {C : Rational} (hC : 0 ≤ C)
    (ha : ∀ n, 1 ≤ n → NormLe (a n) C) {s : Canonical} (hRe : 1 < s.re) (K : Nat)
    {M N : Nat} (hM : (condBase s.re) ^ K ≤ M) (hMN : M ≤ N) :
    NormLe
      (ComplexVal.sub
        (ComplexVal.prefixSum
          (fun j => ComplexVal.mul (a (j + 1)) (natPow (j + 1) (Nat.succ_pos j) (ofGaussian s))) N)
        (ComplexVal.prefixSum
          (fun j => ComplexVal.mul (a (j + 1)) (natPow (j + 1) (Nat.succ_pos j) (ofGaussian s))) M))
      (2 * C * ((condBase s.re : Nat) : Rational) / ((2 ^ K : Nat) : Rational)) := by
  let f := fun j => ComplexVal.mul (a (j + 1)) (natPow (j + 1) (Nat.succ_pos j) (ofGaussian s))
  have hq2 : 2 ≤ condBase s.re := condBase_ge_two s.re
  have hGo : ∀ L : Nat, ∀ A B : Nat, (condBase s.re) ^ K ≤ A → A ≤ B → B ≤ (condBase s.re) ^ (K + L) →
      NormLe (ComplexVal.sub (ComplexVal.prefixSum f B) (ComplexVal.prefixSum f A))
        (C * ((condBase s.re : Nat) : Rational) *
          Prefix.coordinateSum (fun r => 1 / ((2 ^ (K + r) : Nat) : Rational)) L) := by
    intro L
    induction L with
    | zero =>
        intro A B hA hAB hB
        rw [Nat.add_zero] at hB
        have hEq : A = B := by omega0
        subst hEq
        rw [Prefix.coordinateSum_zero, MulZeroClass.mul_zero]
        exact normLe_of_eqv (eqv_symm (sub_self_eqv_zero _)) normLe_zero
    | succ r ih =>
        intro A B hA hAB hB
        by_cases hBle : B ≤ (condBase s.re) ^ (K + r)
        · have hPrev := ih A B hA hAB hBle
          refine normLe_mono hPrev ?_
          rw [Prefix.coordinateSum_succ, _root_.mul_add]
          have hTermNN : 0 ≤ C * ((condBase s.re : Nat) : Rational) *
              (1 / ((2 ^ (K + r) : Nat) : Rational)) :=
            Arithmetic.mul_nonneg_direct
              (Arithmetic.mul_nonneg_direct hC (natCast_rat_nonneg (condBase s.re)))
              (Field.div_nonneg_direct (by decide +kernel) (natCast_rat_pos (Nat.pow_pos (by omega0))).le)
          have hA1 := add_le_add_left_rat hTermNN
            (C * ((condBase s.re : Nat) : Rational) *
              Prefix.coordinateSum (fun j => 1 / ((2 ^ (K + j) : Nat) : Rational)) r)
          rwa [_root_.add_zero] at hA1
        · by_cases hAge : (condBase s.re) ^ (K + r) ≤ A
          · have hBlk := dirichlet_block_sum_normLe a hC ha hRe (K + r) hAge hAB hB
            refine normLe_mono hBlk ?_
            rw [Prefix.coordinateSum_succ, _root_.mul_add]
            have hSumNN : 0 ≤ Prefix.coordinateSum (fun j => 1 / ((2 ^ (K + j) : Nat) : Rational)) r := by
              have hZ : Prefix.coordinateSum (fun _ => (0 : Rational)) r = 0 := by
                rw [coordinateSum_const_le 0 (Basic.le_refl 0), MulZeroClass.mul_zero]
              rw [← hZ]
              exact coordinateSum_le_of_le _ _ r (fun j _ =>
                Field.div_nonneg_direct (by decide +kernel) (natCast_rat_pos (Nat.pow_pos (by omega0))).le)
            have hPrevNN : 0 ≤ C * ((condBase s.re : Nat) : Rational) *
                Prefix.coordinateSum (fun j => 1 / ((2 ^ (K + j) : Nat) : Rational)) r :=
              Arithmetic.mul_nonneg_direct
                (Arithmetic.mul_nonneg_direct hC (natCast_rat_nonneg (condBase s.re))) hSumNN
            have hA1 := Arithmetic.add_le_add_right_direct hPrevNN
              (C * ((condBase s.re : Nat) : Rational) * (1 / ((2 ^ (K + r) : Nat) : Rational)))
            rwa [_root_.zero_add] at hA1
          · have hAlt : A ≤ (condBase s.re) ^ (K + r) := by omega0
            have hBge : (condBase s.re) ^ (K + r) ≤ B := by omega0
            have h1 := ih A ((condBase s.re) ^ (K + r)) hA hAlt (Nat.le_refl _)
            have h2 := dirichlet_block_sum_normLe a hC ha hRe (K + r) (Nat.le_refl _) hBge hB
            have hTri := normLe_sub_trans h2 h1
            rw [Prefix.coordinateSum_succ, _root_.mul_add]
            have hComm : C * ((condBase s.re : Nat) : Rational) * (1 / ((2 ^ (K + r) : Nat) : Rational)) +
                C * ((condBase s.re : Nat) : Rational) *
                  Prefix.coordinateSum (fun j => 1 / ((2 ^ (K + j) : Nat) : Rational)) r =
                C * ((condBase s.re : Nat) : Rational) *
                  Prefix.coordinateSum (fun j => 1 / ((2 ^ (K + j) : Nat) : Rational)) r +
                C * ((condBase s.re : Nat) : Rational) * (1 / ((2 ^ (K + r) : Nat) : Rational)) := by ring1
            rwa [hComm] at hTri
  have hNLe : N ≤ (condBase s.re) ^ (K + N) := by
    have hLt := nat_lt_pow_of_two_le hq2 (K + N)
    omega0
  have hMain := hGo N M N hM hMN hNLe
  refine normLe_mono hMain ?_
  have hM1 := Arithmetic.mul_le_mul_of_nonneg_left_direct (coordinateSum_inv_two_pow_le K N)
    (Arithmetic.mul_nonneg_direct hC (natCast_rat_nonneg (condBase s.re)))
  have hEq : C * ((condBase s.re : Nat) : Rational) * (2 / ((2 ^ K : Nat) : Rational)) =
      2 * C * ((condBase s.re : Nat) : Rational) / ((2 ^ K : Nat) : Rational) := by
    change C * ((condBase s.re : Nat) : Rational) * (2 * _) =
      (2 * C * ((condBase s.re : Nat) : Rational)) * _; ring1
  rwa [hEq] at hM1

/-- Explicit closed-form Cauchy cutoff for Dirichlet series on `Re(s) > 1`. -/
public def dirichletCutoff (C : Rational) (σ : Rational) (eps : Rational) : Nat :=
  (condBase σ) ^ (ratCeilNat (2 * C * ((condBase σ : Nat) : Rational) / eps))

/-- Cauchy modulus for any bounded-coefficient Dirichlet series on `Re(s) > 1`. -/
public theorem dirichlet_cauchy_re_gt_one (a : Nat → ComplexVal) {C : Rational} (hC : 0 ≤ C)
    (ha : ∀ n, 1 ≤ n → NormLe (a n) C) {s : Canonical} (hRe : 1 < s.re)
    (eps : Rational) (hEps : 0 < eps) (m n : Nat)
    (hm : dirichletCutoff C s.re eps ≤ m) (hn : dirichletCutoff C s.re eps ≤ n) :
    NormLe
      (ComplexVal.sub
        (ComplexVal.prefixSum
          (fun j => ComplexVal.mul (a (j + 1)) (natPow (j + 1) (Nat.succ_pos j) (ofGaussian s))) m)
        (ComplexVal.prefixSum
          (fun j => ComplexVal.mul (a (j + 1)) (natPow (j + 1) (Nat.succ_pos j) (ofGaussian s))) n))
      eps := by
  let K := ratCeilNat (2 * C * ((condBase s.re : Nat) : Rational) / eps)
  have hEpsLe : 2 * C * ((condBase s.re : Nat) : Rational) / ((2 ^ K : Nat) : Rational) ≤ eps :=
    div_two_pow_le_eps hEps (Nat.le_refl K)
  rcases Nat.le_total m n with hmn | hnm
  · exact normLe_mono (normLe_sub_symm (dirichlet_tail_normLe_of_pow a hC ha hRe K hm hmn)) hEpsLe
  · exact normLe_mono (dirichlet_tail_normLe_of_pow a hC ha hRe K hn hnm) hEpsLe

/-! ### Partial sums, Tier 1 agreement, `dirichletL`, and `riemannZeta` on `Re(s) > 1` -/

/-- Complex partial sum `∑_{n=1}^N χ(n) · n^{-s}` of a Dirichlet `L`-series. -/
public def dirichletLPartialVal {q : Nat} (χ : DirichletChar q Canonical) (N : Nat) (s : Canonical) :
    ComplexVal :=
  ComplexVal.prefixSum
    (fun j => ComplexVal.mul (ofGaussian (χ.val (j + 1))) (natPow (j + 1) (Nat.succ_pos j) (ofGaussian s))) N

/-- Complex partial sum `∑_{n=1}^N n^{-s}` of the Riemann zeta function. -/
public def zetaPartialVal (N : Nat) (s : Canonical) : ComplexVal :=
  ComplexVal.prefixSum (fun j => natPow (j + 1) (Nat.succ_pos j) (ofGaussian s)) N

/-- Definitional equation for `dirichletLPartialVal` as a `ComplexVal.prefixSum`. -/
public theorem dirichletLPartialVal_eq {q : Nat} (χ : DirichletChar q Canonical) (N : Nat) (s : Canonical) :
    dirichletLPartialVal χ N s =
      ComplexVal.prefixSum
        (fun j => ComplexVal.mul (ofGaussian (χ.val (j + 1))) (natPow (j + 1) (Nat.succ_pos j) (ofGaussian s))) N := by
  rfl

/-- Definitional equation for `zetaPartialVal` as a `ComplexVal.prefixSum`. -/
public theorem zetaPartialVal_eq (N : Nat) (s : Canonical) :
    zetaPartialVal N s =
      ComplexVal.prefixSum (fun j => natPow (j + 1) (Nat.succ_pos j) (ofGaussian s)) N := by
  rfl

/-- Complex partial sum `∑_{n=1}^N (-1)^{n-1} · n^{-s}` of the Dirichlet eta function. -/
public def etaPartialVal (N : Nat) (s : Canonical) : ComplexVal :=
  ComplexVal.prefixSum
    (fun j => ComplexVal.mul (ofGaussian ⟨(-1 : Rational) ^ j, 0⟩)
      (natPow (j + 1) (Nat.succ_pos j) (ofGaussian s))) N

/-- **Exact Tier 1 ↔ Tier 2 agreement for `dirichletLPartialVal`** at every natural integer `s = k`. -/
public theorem dirichletLPartialVal_at_nat {q : Nat} (χ : DirichletChar q Canonical) (N k : Nat) :
    Eqv (dirichletLPartialVal χ N ⟨((k : Nat) : Rational), 0⟩) (ofGaussian (dirichletLPartialG χ N k)) := by
  induction N with
  | zero => exact eqv_refl ComplexVal.zero
  | succ n ih =>
      unfold dirichletLPartialVal dirichletLPartialG at ih ⊢
      rw [ComplexVal.prefixSum_succ, Prefix.prefixSum_succ_last]
      apply eqv_trans (add_congr ih (mul_congr (eqv_refl _) (natPow_ofNat (n + 1) (Nat.succ_pos n) k)))
      exact eqv_trans (add_congr (eqv_refl _) (eqv_symm (ofGaussian_mul _ _)))
        (eqv_symm (ofGaussian_add _ _))

/-- **Exact Tier 1 ↔ Tier 2 agreement for `zetaPartialVal`** at every natural integer `s = k`. -/
public theorem zetaPartialVal_at_nat (N k : Nat) :
    Eqv (zetaPartialVal N ⟨((k : Nat) : Rational), 0⟩) (ofGaussian ⟨zetaPartial N k, 0⟩) := by
  induction N with
  | zero => exact eqv_refl ComplexVal.zero
  | succ n ih =>
      unfold zetaPartialVal zetaPartial at ih ⊢
      rw [ComplexVal.prefixSum_succ, Prefix.prefixSum_succ_last, ← real_add_real]
      exact eqv_trans (add_congr ih (natPow_ofNat (n + 1) (Nat.succ_pos n) k))
        (eqv_symm (ofGaussian_add _ _))

/-- **Exact Tier 1 ↔ Tier 2 agreement for `etaPartialVal`** at every natural integer `s = k`. -/
public theorem etaPartialVal_at_nat (N k : Nat) :
    Eqv (etaPartialVal N ⟨((k : Nat) : Rational), 0⟩) (ofGaussian ⟨etaPartial N k, 0⟩) := by
  induction N with
  | zero => exact eqv_refl ComplexVal.zero
  | succ n ih =>
      unfold etaPartialVal etaPartial at ih ⊢
      rw [ComplexVal.prefixSum_succ, Prefix.prefixSum_succ_last, ← real_add_real]
      apply eqv_trans (add_congr ih (mul_congr (eqv_refl _) (natPow_ofNat (n + 1) (Nat.succ_pos n) k)))
      apply eqv_trans (add_congr (eqv_refl _) (eqv_symm (ofGaussian_mul _ _)))
      rw [real_mul_real]
      have hMul : (-1 : Rational) ^ n * (1 / ((n + 1 : Nat) : Rational) ^ k) =
          (-1 : Rational) ^ n / ((n + 1 : Nat) : Rational) ^ k := by
        change (-1 : Rational) ^ n * (1 * _) = (-1 : Rational) ^ n * _; ring1
      rw [hMul]
      exact eqv_symm (ofGaussian_add _ _)

private theorem char_normSq_le_one_sq {q : Nat} (χ : DirichletChar q Canonical) (n : Nat) :
    normSq (χ.val n) ≤ (1 : Rational) ^ 2 := by
  have h1 : (1 : Rational) ^ 2 = 1 := by ring1
  rw [h1]; exact χ.canonical_normSq_le_one n

/-- **Dirichlet `L`-function** `L(s, χ) = ∑_{n=1}^∞ χ(n) · n^{-s}` on the full half-plane
`Re(s) > 1`, constructed directly on `ComplexVal` with zero `CCL` imports (using the automatic
unit-disk bound `normSq (χ.val n) ≤ 1` for every `DirichletChar`). -/
public def dirichletL {q : Nat} (χ : DirichletChar q Canonical) (s : Canonical) (hRe : 1 < s.re) :
    ComplexVal :=
  ComplexVal.ofCauchySeq
    (fun N => dirichletLPartialVal χ N s)
    (fun eps _ => dirichletCutoff 1 s.re eps)
    (fun eps hEps m n hm hn =>
      dirichlet_cauchy_re_gt_one (fun k => ofGaussian (χ.val k)) (by decide +kernel)
        (fun k _ => (normLe_ofGaussian_iff (χ.val k) (by decide +kernel)).mpr (char_normSq_le_one_sq χ k))
        hRe eps hEps m n hm hn)

/-- Explicit `q = 2^d`-adic tail bound for `dirichletL` from any `N ≥ (condBase s.re)^K`. -/
public theorem dirichletL_tail_bound {q : Nat} (χ : DirichletChar q Canonical)
    (s : Canonical) (hRe : 1 < s.re) (K N : Nat) (hN : (condBase s.re) ^ K ≤ N) :
    NormLe (ComplexVal.sub (dirichletL χ s hRe) (dirichletLPartialVal χ N s))
      (2 * ((condBase s.re : Nat) : Rational) / ((2 ^ K : Nat) : Rational)) := by
  have hBndNN : 0 ≤ 2 * ((condBase s.re : Nat) : Rational) / ((2 ^ K : Nat) : Rational) :=
    Field.div_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide +kernel) (natCast_rat_nonneg (condBase s.re)))
      (natCast_rat_pos (Nat.pow_pos (by omega0))).le
  refine ofCauchySeq_tail_bound hBndNN (fun n hn => ?_)
  have hT := dirichlet_tail_normLe_of_pow (fun k => ofGaussian (χ.val k)) (by decide +kernel)
    (fun k _ => (normLe_ofGaussian_iff (χ.val k) (by decide +kernel)).mpr (char_normSq_le_one_sq χ k))
    hRe K hN hn
  have hSimp : 2 * (1 : Rational) * ((condBase s.re : Nat) : Rational) / ((2 ^ K : Nat) : Rational) =
      2 * ((condBase s.re : Nat) : Rational) / ((2 ^ K : Nat) : Rational) := by
    rw [_root_.mul_one]
  rwa [hSimp] at hT

/-- **Riemann zeta function** `ζ(s) = ∑_{n=1}^∞ n^{-s}` on the full half-plane `Re(s) > 1`,
constructed directly on `ComplexVal` with zero `CCL` imports. -/
public def riemannZeta (s : Canonical) (hRe : 1 < s.re) : ComplexVal :=
  ComplexVal.ofCauchySeq
    (fun N => zetaPartialVal N s)
    (fun eps _ => dirichletCutoff 1 s.re eps)
    (fun eps hEps m n hm hn => by
      have hC := dirichlet_cauchy_re_gt_one (fun _ => ComplexVal.one) (by decide +kernel)
        (fun _ _ => normLe_one) hRe eps hEps m n hm hn
      have hEq : ∀ k, Eqv
          (ComplexVal.prefixSum
            (fun j => ComplexVal.mul ComplexVal.one (natPow (j + 1) (Nat.succ_pos j) (ofGaussian s))) k)
          (zetaPartialVal k s) := fun k => prefixSum_congr (fun j => one_mul _) k
      exact normLe_of_eqv (sub_congr (hEq m) (hEq n)) hC)

/-- Explicit `q = 2^d`-adic tail bound for `riemannZeta` from any `N ≥ (condBase s.re)^K`. -/
public theorem riemannZeta_tail_bound (s : Canonical) (hRe : 1 < s.re) (K N : Nat)
    (hN : (condBase s.re) ^ K ≤ N) :
    NormLe (ComplexVal.sub (riemannZeta s hRe) (zetaPartialVal N s))
      (2 * ((condBase s.re : Nat) : Rational) / ((2 ^ K : Nat) : Rational)) := by
  have hBndNN : 0 ≤ 2 * ((condBase s.re : Nat) : Rational) / ((2 ^ K : Nat) : Rational) :=
    Field.div_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide +kernel) (natCast_rat_nonneg (condBase s.re)))
      (natCast_rat_pos (Nat.pow_pos (by omega0))).le
  refine ofCauchySeq_tail_bound hBndNN (fun n hn => ?_)
  have hT := dirichlet_tail_normLe_of_pow (fun _ => ComplexVal.one) (by decide +kernel)
    (fun _ _ => normLe_one) hRe K hN hn
  have hEq : ∀ k, Eqv
      (ComplexVal.prefixSum
        (fun j => ComplexVal.mul ComplexVal.one (natPow (j + 1) (Nat.succ_pos j) (ofGaussian s))) k)
      (zetaPartialVal k s) := fun k => prefixSum_congr (fun j => one_mul _) k
  have hSimp : 2 * (1 : Rational) * ((condBase s.re : Nat) : Rational) / ((2 ^ K : Nat) : Rational) =
      2 * ((condBase s.re : Nat) : Rational) / ((2 ^ K : Nat) : Rational) := by
    rw [_root_.mul_one]
  rw [hSimp] at hT
  exact normLe_of_eqv (sub_congr (hEq n) (hEq N)) hT

/-- `riemannZeta s hRe` agrees with `dirichletL` of the trivial character modulo `1`. -/
public theorem riemannZeta_eqv_dirichletL_trivial (s : Canonical) (hRe : 1 < s.re) :
    Eqv (riemannZeta s hRe)
      (dirichletL (DirichletChar.trivial (R := Canonical)) s hRe) := by
  apply ofCauchySeq_congr
  intro N
  unfold zetaPartialVal dirichletLPartialVal
  exact eqv_symm (prefixSum_congr (fun j => by rw [DirichletChar.trivial_val]; exact one_mul _) N)

/-! ### Complex Abel summation & full half-plane `Re(s) > 0` continuation -/

private theorem abel_rearr (S0 SK SK1 T aTerm dTerm : ComplexVal)
    (hStep : Eqv (ComplexVal.add aTerm SK) (ComplexVal.add SK1 dTerm)) :
    Eqv (ComplexVal.add (ComplexVal.add (ComplexVal.sub SK S0) T) aTerm)
      (ComplexVal.add (ComplexVal.sub SK1 S0) (ComplexVal.add T dTerm)) := by
  have hL : Eqv (ComplexVal.add (ComplexVal.add (ComplexVal.sub SK S0) T) aTerm)
      (ComplexVal.add (ComplexVal.add aTerm SK) (ComplexVal.add (ComplexVal.neg S0) T)) := by
    apply eqv_trans (add_congr (add_congr (sub_eqv_add_neg SK S0) (eqv_refl T)) (eqv_refl aTerm))
    apply eqv_trans (add_comm _ _)
    apply eqv_trans (add_congr (eqv_refl aTerm) (add_assoc SK (ComplexVal.neg S0) T))
    exact eqv_symm (add_assoc aTerm SK (ComplexVal.add (ComplexVal.neg S0) T))
  have hR : Eqv (ComplexVal.add (ComplexVal.sub SK1 S0) (ComplexVal.add T dTerm))
      (ComplexVal.add (ComplexVal.add SK1 dTerm) (ComplexVal.add (ComplexVal.neg S0) T)) := by
    apply eqv_trans (add_congr (sub_eqv_add_neg SK1 S0) (add_comm T dTerm))
    apply eqv_trans (add_assoc SK1 (ComplexVal.neg S0) (ComplexVal.add dTerm T))
    apply eqv_trans (add_congr (eqv_refl SK1) (eqv_symm (add_assoc (ComplexVal.neg S0) dTerm T)))
    apply eqv_trans (add_congr (eqv_refl SK1) (add_congr (add_comm (ComplexVal.neg S0) dTerm) (eqv_refl T)))
    apply eqv_trans (add_congr (eqv_refl SK1) (add_assoc dTerm (ComplexVal.neg S0) T))
    exact eqv_symm (add_assoc SK1 dTerm (ComplexVal.add (ComplexVal.neg S0) T))
  exact eqv_trans hL (eqv_trans (add_congr hStep (eqv_refl _)) (eqv_symm hR))

/-- **Complex Abel summation by parts** on `ComplexVal`:
for any sequences `a, b : Nat → ComplexVal` and `M, K : Nat` with `S k := prefixSum a k`,
`∑_{j=0}^{K-1} a(M + j) · b(M + j) ≈ S(M + K) · b(M + K) - S(M) · b(M) +
  ∑_{j=0}^{K-1} S(M + j + 1) · (b(M + j) - b(M + j + 1))`. -/
public theorem abel_summation_val (a b : Nat → ComplexVal) (M : Nat) :
    ∀ K : Nat,
      Eqv
        (ComplexVal.prefixSum (fun j => ComplexVal.mul (a (M + j)) (b (M + j))) K)
        (ComplexVal.add
          (ComplexVal.sub
            (ComplexVal.mul (ComplexVal.prefixSum a (M + K)) (b (M + K)))
            (ComplexVal.mul (ComplexVal.prefixSum a M) (b M)))
          (ComplexVal.prefixSum
            (fun j => ComplexVal.mul (ComplexVal.prefixSum a (M + j + 1))
              (ComplexVal.sub (b (M + j)) (b (M + j + 1)))) K))
  | 0 => by
      rw [ComplexVal.prefixSum_zero, ComplexVal.prefixSum_zero, Nat.add_zero]
      exact eqv_symm (eqv_trans (add_zero _) (sub_self_eqv_zero _))
  | K + 1 => by
      rw [ComplexVal.prefixSum_succ, ComplexVal.prefixSum_succ]
      have ih := abel_summation_val a b M K
      have hStep : Eqv
          (ComplexVal.add (ComplexVal.mul (a (M + K)) (b (M + K)))
            (ComplexVal.mul (ComplexVal.prefixSum a (M + K)) (b (M + K))))
          (ComplexVal.add
            (ComplexVal.mul (ComplexVal.prefixSum a (M + (K + 1))) (b (M + (K + 1))))
            (ComplexVal.mul (ComplexVal.prefixSum a (M + K + 1))
              (ComplexVal.sub (b (M + K)) (b (M + K + 1))))) := by
        have hIdx : M + (K + 1) = M + K + 1 := (Nat.add_assoc M K 1).symm
        have hLHS : Eqv (ComplexVal.add (ComplexVal.mul (a (M + K)) (b (M + K)))
              (ComplexVal.mul (ComplexVal.prefixSum a (M + K)) (b (M + K))))
            (ComplexVal.mul (ComplexVal.prefixSum a (M + K + 1)) (b (M + K))) := by
          rw [ComplexVal.prefixSum_succ]
          exact eqv_trans (add_comm _ _) (eqv_symm (right_distrib _ _ _))
        have hRHS : Eqv
            (ComplexVal.add
              (ComplexVal.mul (ComplexVal.prefixSum a (M + (K + 1))) (b (M + (K + 1))))
              (ComplexVal.mul (ComplexVal.prefixSum a (M + K + 1))
                (ComplexVal.sub (b (M + K)) (b (M + K + 1)))))
            (ComplexVal.mul (ComplexVal.prefixSum a (M + K + 1)) (b (M + K))) := by
          rw [hIdx]
          exact eqv_trans (eqv_symm (left_distrib _ _ _))
            (mul_congr (eqv_refl _) (add_sub_cancel_eqv (b (M + K + 1)) (b (M + K))))
        exact eqv_trans hLHS (eqv_symm hRHS)
      exact eqv_trans (add_congr ih (eqv_refl _)) (abel_rearr _ _ _ _ _ _ hStep)

private theorem natPow_re_pos_decay_aux (d m n : Nat) (hd : 1 ≤ d)
    {s : Canonical} (hs0 : 0 ≤ s.re) (hInv : 1 / ((d : Nat) : Rational) ≤ s.re)
    (hm : 1 ≤ m) (hmn : m ^ d ≤ n) :
    NormLe (natPow n (Nat.le_trans (Nat.pow_pos hm) hmn) (ofGaussian s)) (1 / ((m : Nat) : Rational)) := by
  have hAtBase : NormLe (natPow (m ^ d) (Nat.pow_pos hm) (ofGaussian ⟨1 / ((d : Nat) : Rational), 0⟩))
      (1 / ((m : Nat) : Rational)) := by
    have hEq := eqv_trans (natPow_pow_base m hm _ d) (natPow_inv_nat_pow_eq_inv m hm d hd)
    exact normLe_of_eqv (eqv_symm hEq)
      ((normLe_ofGaussian_iff _ (Field.div_nonneg_direct (by decide +kernel) (natCast_rat_pos hm).le)).mpr
        (by rw [normSq_real]))
  have hAtS := natPow_normLe_of_re_le (m ^ d) (Nat.pow_pos hm) hInv hAtBase
  exact natPow_normLe_of_base_le (Nat.pow_pos hm) hmn hs0 hAtS

/-- Decay of `n^{-s}` on ALL `Re(s) > 0`: for `d = condExp (s.re + 1)` and any `n ≥ m^d` (`m ≥ 1`),
`|n^{-s}| ≤ 1 / m`. -/
public theorem natPow_re_pos_decay {s : Canonical} (hRe : 0 < s.re) {m n : Nat}
    (hm : 1 ≤ m) (hmn : m ^ condExp (s.re + 1) ≤ n) :
    NormLe (natPow n (Nat.le_trans (Nat.pow_pos hm) hmn) (ofGaussian s)) (1 / ((m : Nat) : Rational)) := by
  have h1s : 1 < s.re + 1 := by
    have hD : (s.re + 1) - 1 = s.re := by ring1
    exact Arithmetic.lt_of_sub_pos_direct (hD.symm ▸ hRe)
  have hInv : 1 / ((condExp (s.re + 1) : Nat) : Rational) ≤ s.re := by
    have h1 := one_add_inv_condExp_le h1s
    have hS := Arithmetic.sub_le_sub_right_direct h1 1
    have hL : 1 + 1 / ((condExp (s.re + 1) : Nat) : Rational) - 1 =
        1 / ((condExp (s.re + 1) : Nat) : Rational) := by ring1
    have hR : s.re + 1 - 1 = s.re := by ring1
    rwa [hL, hR] at hS
  exact natPow_re_pos_decay_aux (condExp (s.re + 1)) m n (condExp_ge_one (s.re + 1)) hRe.le hInv hm hmn

/-- Explicit closed-form Abel-summation Cauchy cutoff on `Re(s) > 0` for any sequence with
prefix sums bounded by `B ≥ 0`. -/
public def abelCutoff (B : Rational) (s : Canonical) (eps : Rational) : Nat :=
  let d := condExp (s.re + 1)
  let N0 := ratCeilNat (4 * (1 + normSq s))
  let m1 := ratCeilNat (4 * B / eps)
  let Cstep := 4 * (1 + normSq s) * B
  Nat.max N0 (Nat.max (m1 ^ d) (dirichletCutoff Cstep (s.re + 1) (eps / 2)))

private theorem abel_step_tail_normLe (g : Nat → ComplexVal) (Cstep : Rational) (hCstepNN : 0 ≤ Cstep)
    (q1 N0 K1 : Nat) (hq2 : 2 ≤ q1)
    (hTerm : ∀ b j : Nat, q1 ^ b ≤ j → N0 ≤ j →
      NormLe (g j) (Cstep * (1 / (((q1 ^ b : Nat) : Rational) * ((2 ^ b : Nat) : Rational)))))
    {M K : Nat} (hK1 : q1 ^ K1 ≤ M) (hN0 : N0 ≤ M) :
    NormLe (ComplexVal.sub (ComplexVal.prefixSum g (M + K)) (ComplexVal.prefixSum g M))
      (2 * Cstep * ((q1 : Nat) : Rational) / ((2 ^ K1 : Nat) : Rational)) := by
  have hBlk : ∀ b A C1 : Nat, q1 ^ b ≤ A → N0 ≤ A → A ≤ C1 → C1 ≤ q1 ^ (b + 1) →
      NormLe (ComplexVal.sub (ComplexVal.prefixSum g C1) (ComplexVal.prefixSum g A))
        (Cstep * ((q1 : Nat) : Rational) * (1 / ((2 ^ b : Nat) : Rational))) := by
    intro b A C1 hAb hAN0 hAC hC1
    obtain ⟨len, hLen⟩ := Nat.exists_eq_add_of_le hAC
    rw [hLen]
    have hqbPos : (0 : Rational) < ((q1 ^ b : Nat) : Rational) := natCast_rat_pos (Nat.pow_pos (by omega0))
    have h2bPos : (0 : Rational) < ((2 ^ b : Nat) : Rational) := natCast_rat_pos (Nat.pow_pos (by omega0))
    have hT := prefixSum_range_normLe g
      (fun _ => Cstep * (1 / (((q1 ^ b : Nat) : Rational) * ((2 ^ b : Nat) : Rational)))) A len
      (fun j _ => hTerm b (A + j) (Nat.le_trans hAb (by omega0)) (Nat.le_trans hAN0 (by omega0)))
    refine normLe_mono hT ?_
    have hConstNN : 0 ≤ Cstep * (1 / (((q1 ^ b : Nat) : Rational) * ((2 ^ b : Nat) : Rational))) :=
      Arithmetic.mul_nonneg_direct hCstepNN
        (Field.div_nonneg_direct (by decide +kernel) (Arithmetic.mul_pos_direct hqbPos h2bPos).le)
    rw [coordinateSum_const_le _ hConstNN len]
    have hLenLe : len ≤ q1 ^ b * q1 := by
      have hP : q1 ^ (b + 1) = q1 ^ b * q1 := rfl
      omega0
    have hLenRat : ((len : Nat) : Rational) ≤ ((q1 ^ b : Nat) : Rational) * ((q1 : Nat) : Rational) := by
      rw [← NatCast.mul]; exact natCast_le_direct hLenLe
    have hMul := Arithmetic.mul_le_mul_of_nonneg_right_direct hLenRat hConstNN
    have hEq : ((q1 ^ b : Nat) : Rational) * ((q1 : Nat) : Rational) *
        (Cstep * (1 / (((q1 ^ b : Nat) : Rational) * ((2 ^ b : Nat) : Rational)))) =
        Cstep * ((q1 : Nat) : Rational) * (1 / ((2 ^ b : Nat) : Rational)) := by
      have hDenPos : (0 : Rational) < ((q1 ^ b : Nat) : Rational) * ((2 ^ b : Nat) : Rational) :=
        Arithmetic.mul_pos_direct hqbPos h2bPos
      apply mul_right_cancel_of_ne hDenPos.ne'
      calc
        ((q1 ^ b : Nat) : Rational) * ((q1 : Nat) : Rational) *
            (Cstep * (1 / (((q1 ^ b : Nat) : Rational) * ((2 ^ b : Nat) : Rational)))) *
            (((q1 ^ b : Nat) : Rational) * ((2 ^ b : Nat) : Rational)) =
          ((q1 ^ b : Nat) : Rational) * ((q1 : Nat) : Rational) * Cstep *
            (1 / (((q1 ^ b : Nat) : Rational) * ((2 ^ b : Nat) : Rational)) *
              (((q1 ^ b : Nat) : Rational) * ((2 ^ b : Nat) : Rational))) := by ring1
        _ = ((q1 ^ b : Nat) : Rational) * ((q1 : Nat) : Rational) * Cstep * 1 := by
              rw [div_mul_cancel_of_ne 1 _ hDenPos.ne']
        _ = Cstep * ((q1 : Nat) : Rational) * ((q1 ^ b : Nat) : Rational) *
              (1 / ((2 ^ b : Nat) : Rational) * ((2 ^ b : Nat) : Rational)) := by
              rw [div_mul_cancel_of_ne 1 _ h2bPos.ne']; ring1
        _ = Cstep * ((q1 : Nat) : Rational) * (1 / ((2 ^ b : Nat) : Rational)) *
              (((q1 ^ b : Nat) : Rational) * ((2 ^ b : Nat) : Rational)) := by ring1
    rwa [hEq] at hMul
  have hGo : ∀ L A C1 : Nat, q1 ^ K1 ≤ A → N0 ≤ A → A ≤ C1 → C1 ≤ q1 ^ (K1 + L) →
      NormLe (ComplexVal.sub (ComplexVal.prefixSum g C1) (ComplexVal.prefixSum g A))
        (Cstep * ((q1 : Nat) : Rational) *
          Prefix.coordinateSum (fun r => 1 / ((2 ^ (K1 + r) : Nat) : Rational)) L) := by
    intro L; induction L with
    | zero =>
        intro A C1 hA _ hAC hC1
        rw [Nat.add_zero] at hC1
        have hEq : A = C1 := by omega0
        subst hEq
        rw [Prefix.coordinateSum_zero, MulZeroClass.mul_zero]
        exact normLe_of_eqv (eqv_symm (sub_self_eqv_zero _)) normLe_zero
    | succ r ih =>
        intro A C1 hA hAN0 hAC hC1
        by_cases hC1le : C1 ≤ q1 ^ (K1 + r)
        · refine normLe_mono (ih A C1 hA hAN0 hAC hC1le) ?_
          rw [Prefix.coordinateSum_succ, _root_.mul_add]
          have hTNN : 0 ≤ Cstep * ((q1 : Nat) : Rational) * (1 / ((2 ^ (K1 + r) : Nat) : Rational)) :=
            Arithmetic.mul_nonneg_direct
              (Arithmetic.mul_nonneg_direct hCstepNN (natCast_rat_nonneg q1))
              (Field.div_nonneg_direct (by decide +kernel) (natCast_rat_pos (Nat.pow_pos (by omega0))).le)
          have hA1 := add_le_add_left_rat hTNN
            (Cstep * ((q1 : Nat) : Rational) *
              Prefix.coordinateSum (fun j => 1 / ((2 ^ (K1 + j) : Nat) : Rational)) r)
          rwa [_root_.add_zero] at hA1
        · by_cases hAge : q1 ^ (K1 + r) ≤ A
          · refine normLe_mono (hBlk (K1 + r) A C1 hAge hAN0 hAC hC1) ?_
            rw [Prefix.coordinateSum_succ, _root_.mul_add]
            have hSumNN : 0 ≤ Prefix.coordinateSum (fun j => 1 / ((2 ^ (K1 + j) : Nat) : Rational)) r := by
              have hZ : Prefix.coordinateSum (fun _ => (0 : Rational)) r = 0 := by
                rw [coordinateSum_const_le 0 (Basic.le_refl 0), MulZeroClass.mul_zero]
              rw [← hZ]
              exact coordinateSum_le_of_le _ _ r (fun j _ =>
                Field.div_nonneg_direct (by decide +kernel) (natCast_rat_pos (Nat.pow_pos (by omega0))).le)
            have hPNN : 0 ≤ Cstep * ((q1 : Nat) : Rational) *
                Prefix.coordinateSum (fun j => 1 / ((2 ^ (K1 + j) : Nat) : Rational)) r :=
              Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct hCstepNN (natCast_rat_nonneg q1)) hSumNN
            have hA1 := Arithmetic.add_le_add_right_direct hPNN
              (Cstep * ((q1 : Nat) : Rational) * (1 / ((2 ^ (K1 + r) : Nat) : Rational)))
            rwa [_root_.zero_add] at hA1
          · have hAlt : A ≤ q1 ^ (K1 + r) := by omega0
            have hCge : q1 ^ (K1 + r) ≤ C1 := by omega0
            have h1 := ih A (q1 ^ (K1 + r)) hA hAN0 hAlt (Nat.le_refl _)
            have h2 := hBlk (K1 + r) (q1 ^ (K1 + r)) C1 (Nat.le_refl _)
              (Nat.le_trans hAN0 hAlt) hCge hC1
            have hTri := normLe_sub_trans h2 h1
            rw [Prefix.coordinateSum_succ, _root_.mul_add]
            have hComm : Cstep * ((q1 : Nat) : Rational) * (1 / ((2 ^ (K1 + r) : Nat) : Rational)) +
                Cstep * ((q1 : Nat) : Rational) *
                  Prefix.coordinateSum (fun j => 1 / ((2 ^ (K1 + j) : Nat) : Rational)) r =
                Cstep * ((q1 : Nat) : Rational) *
                  Prefix.coordinateSum (fun j => 1 / ((2 ^ (K1 + j) : Nat) : Rational)) r +
                Cstep * ((q1 : Nat) : Rational) * (1 / ((2 ^ (K1 + r) : Nat) : Rational)) := by ring1
            rwa [hComm] at hTri
  have hLePow : M + K ≤ q1 ^ (K1 + (M + K)) := by
    have hLt := nat_lt_pow_of_two_le hq2 (K1 + (M + K))
    omega0
  have hSubG := hGo (M + K) M (M + K) hK1 hN0 (Nat.le_add_right M K) hLePow
  refine normLe_mono hSubG ?_
  have hM1 := Arithmetic.mul_le_mul_of_nonneg_left_direct (coordinateSum_inv_two_pow_le K1 (M + K))
    (Arithmetic.mul_nonneg_direct hCstepNN (natCast_rat_nonneg q1))
  have hEq : Cstep * ((q1 : Nat) : Rational) * (2 / ((2 ^ K1 : Nat) : Rational)) =
      2 * Cstep * ((q1 : Nat) : Rational) / ((2 ^ K1 : Nat) : Rational) := by
    change Cstep * ((q1 : Nat) : Rational) * (2 * _) = (2 * Cstep * ((q1 : Nat) : Rational)) * _; ring1
  rwa [hEq] at hM1

private theorem abel_cauchy_re_pos (a : Nat → Canonical) {B : Rational} (hB : 0 ≤ B)
    (hPref : ∀ N : Nat, normSq (Prefix.prefixSum N (fun j => a (j + 1))) ≤ B ^ 2)
    {s : Canonical} (hRe : 0 < s.re) (eps : Rational) (hEps : 0 < eps)
    (m n : Nat) (hm : abelCutoff B s eps ≤ m) (hn : abelCutoff B s eps ≤ n) :
    NormLe
      (ComplexVal.sub
        (ComplexVal.prefixSum
          (fun j => ComplexVal.mul (ofGaussian (a (j + 1))) (natPow (j + 1) (Nat.succ_pos j) (ofGaussian s))) m)
        (ComplexVal.prefixSum
          (fun j => ComplexVal.mul (ofGaussian (a (j + 1))) (natPow (j + 1) (Nat.succ_pos j) (ofGaussian s))) n))
      eps := by
  have hHalf : 0 < eps / 2 := half_pos hEps
  have hQuarter : 0 < eps / 4 := Field.div_pos_direct hEps (by decide +kernel)
  have h1s : 1 < s.re + 1 := by
    have hD : (s.re + 1) - 1 = s.re := by ring1
    exact Arithmetic.lt_of_sub_pos_direct (hD.symm ▸ hRe)
  have hTail : ∀ M K : Nat, abelCutoff B s eps ≤ M →
      NormLe
        (ComplexVal.sub
          (ComplexVal.prefixSum
            (fun j => ComplexVal.mul (ofGaussian (a (j + 1)))
              (natPow (j + 1) (Nat.succ_pos j) (ofGaussian s))) (M + K))
          (ComplexVal.prefixSum
            (fun j => ComplexVal.mul (ofGaussian (a (j + 1)))
              (natPow (j + 1) (Nat.succ_pos j) (ofGaussian s))) M))
        eps := by
    intro M K hM
    let N0 := ratCeilNat (4 * (1 + normSq s))
    let m1 := ratCeilNat (4 * B / eps)
    let Cstep := 4 * (1 + normSq s) * B
    have hMN0 : N0 ≤ M := Nat.le_trans (Order.le_max_left _ _) hM
    have hMm1 : m1 ^ condExp (s.re + 1) ≤ M :=
      Nat.le_trans (Nat.le_trans (Order.le_max_left _ _) (Order.le_max_right _ _)) hM
    have hMcut : dirichletCutoff Cstep (s.re + 1) (eps / 2) ≤ M :=
      Nat.le_trans (Nat.le_trans (Order.le_max_right _ _) (Order.le_max_right _ _)) hM
    have hPrefNorm : ∀ r : Nat, NormLe (ComplexVal.prefixSum (fun j => ofGaussian (a (j + 1))) r) B := by
      intro r
      have hEq : Eqv (ComplexVal.prefixSum (fun j => ofGaussian (a (j + 1))) r)
          (ofGaussian (Prefix.prefixSum r (fun j => a (j + 1)))) := by
        induction r with
        | zero => exact eqv_refl ComplexVal.zero
        | succ t ih =>
            rw [ComplexVal.prefixSum_succ, Prefix.prefixSum_succ_last]
            exact eqv_trans (add_congr ih (eqv_refl _)) (eqv_symm (ofGaussian_add _ _))
      exact normLe_of_eqv (eqv_symm hEq) ((normLe_ofGaussian_iff _ hB).mpr (hPref r))
    have hBm1 : B * (1 / ((m1 : Nat) : Rational)) ≤ eps / 4 := by
      have hm1Pos : (0 : Rational) < ((m1 : Nat) : Rational) := natCast_rat_pos (ratCeilNat_ge_one _)
      have hCeil : 4 * B / eps ≤ ((m1 : Nat) : Rational) := le_ratCeilNat _
      have h1 : B / ((m1 : Nat) : Rational) ≤ eps / 4 := by
        apply (Field.div_le_iff_pos hm1Pos).mpr
        have hM1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hCeil hQuarter.le
        have hL : eps / 4 * (4 * B / eps) = B := by
          apply mul_right_cancel_of_ne (by decide +kernel : (4 : Rational) ≠ 0)
          apply mul_right_cancel_of_ne hEps.ne'
          calc
            eps / 4 * (4 * B / eps) * 4 * eps = (eps / 4 * 4) * (4 * B / eps * eps) := by ring1
            _ = eps * (4 * B) := by
                  rw [div_mul_cancel_of_ne eps 4 (by decide +kernel), div_mul_cancel_of_ne (4 * B) eps hEps.ne']
            _ = B * 4 * eps := by ring1
        rwa [hL] at hM1
      have hEq : B * (1 / ((m1 : Nat) : Rational)) = B / ((m1 : Nat) : Rational) := by
        change B * (1 * _) = B * _; ring1
      rwa [hEq]
    have hEnd1 : NormLe
        (ComplexVal.mul (ComplexVal.prefixSum (fun j => ofGaussian (a (j + 1))) (M + K))
          (natPow (M + K + 1) (Nat.succ_pos _) (ofGaussian s))) (eps / 4) :=
      normLe_mono
        (normLe_mul (hPrefNorm (M + K))
          (natPow_re_pos_decay hRe (ratCeilNat_ge_one _) (Nat.le_trans hMm1 (by omega0))))
        hBm1
    have hEnd0 : NormLe
        (ComplexVal.mul (ComplexVal.prefixSum (fun j => ofGaussian (a (j + 1))) M)
          (natPow (M + 1) (Nat.succ_pos _) (ofGaussian s))) (eps / 4) :=
      normLe_mono
        (normLe_mul (hPrefNorm M)
          (natPow_re_pos_decay hRe (ratCeilNat_ge_one _) (Nat.le_trans hMm1 (by omega0))))
        hBm1
    have hCstepNN : 0 ≤ Cstep :=
      Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct (by decide +kernel)
          (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) (normSq_nonneg s)).le) hB
    let s1 : Canonical := ⟨s.re + 1, s.im⟩
    let q1 := condBase s1.re
    let K1 := ratCeilNat (2 * Cstep * ((q1 : Nat) : Rational) / (eps / 2))
    let g := fun j => ComplexVal.mul (ComplexVal.prefixSum (fun i => ofGaussian (a (i + 1))) (j + 1))
      (ComplexVal.sub (natPow (j + 1) (Nat.succ_pos _) (ofGaussian s))
        (natPow (j + 2) (Nat.succ_pos _) (ofGaussian s)))
    have hSumStep : NormLe
        (ComplexVal.prefixSum (fun j => g (M + j)) K) (eps / 2) := by
      have hSubG := abel_step_tail_normLe g Cstep hCstepNN q1 N0 K1 (condBase_ge_two s1.re)
        (fun b j hqj hjN0 => by
          have h4Le : 4 * (1 + normSq s) ≤ ((j + 1 : Nat) : Rational) :=
            Basic.le_trans _ _ _ (le_ratCeilNat (4 * (1 + normSq s)))
              (natCast_le_direct (Nat.le_trans hjN0 (Nat.le_succ j)))
          have h2Le : 2 * (1 + normSq s) ≤ ((j + 1 : Nat) : Rational) :=
            Basic.le_trans _ _ _
              (Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide +kernel : (2 : Rational) ≤ 4)
                (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) (normSq_nonneg s)).le)
              h4Le
          have hPowB := natPow_condBlock_normLe (s := s1) h1s b (Nat.le_trans hqj (Nat.le_succ j))
          have hDiff := natPow_step_diff_normLe (Nat.succ_pos j) h2Le hPowB
          have hM1 := normLe_mul (hPrefNorm (j + 1)) hDiff
          have hEq : B * (4 * (1 + normSq s) *
              (1 / (((q1 ^ b : Nat) : Rational) * ((2 ^ b : Nat) : Rational)))) =
              Cstep * (1 / (((q1 ^ b : Nat) : Rational) * ((2 ^ b : Nat) : Rational))) := by
            unfold Cstep; ring1
          rwa [hEq] at hM1)
        (K := K) hMcut hMN0
      exact normLe_of_eqv (prefixSum_sub_append g M K)
        (normLe_mono hSubG (div_two_pow_le_eps hHalf (Nat.le_refl K1)))
    have hAbel := abel_summation_val
      (fun j => ofGaussian (a (j + 1))) (fun j => natPow (j + 1) (Nat.succ_pos j) (ofGaussian s)) M K
    have hDiffEq := eqv_trans (prefixSum_sub_append
      (fun j => ComplexVal.mul (ofGaussian (a (j + 1)))
        (natPow (j + 1) (Nat.succ_pos j) (ofGaussian s))) M K) hAbel
    have hTotal := normLe_add (normLe_sub hEnd1 hEnd0) hSumStep
    have hSumEps : eps / 4 + eps / 4 + eps / 2 = eps := by
      apply mul_right_cancel_of_ne (by decide +kernel : (4 : Rational) ≠ 0)
      calc
        (eps / 4 + eps / 4 + eps / 2) * 4 =
            eps / 4 * 4 + eps / 4 * 4 + (eps / 2 * 2) * 2 := by ring1
        _ = eps + eps + eps * 2 := by
              rw [div_mul_cancel_of_ne eps 4 (by decide +kernel),
                div_mul_cancel_of_ne eps 2 (by decide +kernel)]
        _ = eps * 4 := by ring1
    rw [hSumEps] at hTotal
    exact normLe_of_eqv (eqv_symm hDiffEq) hTotal
  rcases Nat.le_total m n with hmn | hnm
  · obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact normLe_sub_symm (hTail m K hm)
  · obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hnm
    exact hTail n K hn

private theorem nonPrincipal_prefix_normSq_le {q : Nat} (χ : DirichletChar q Canonical)
    (hZero : χ.periodSum = 0) {C : Rational} (hC : 0 ≤ C)
    (hBound : ∀ n : Nat, normSq (χ.val n) ≤ C ^ 2) (N : Nat) :
    normSq (Prefix.prefixSum N (fun j => χ.val (j + 1))) ≤ (((q + 1 : Nat) : Rational) * C) ^ 2 := by
  have hShift : ∀ n : Nat, Prefix.prefixSum (n + 1) χ.val =
      χ.val 0 + Prefix.prefixSum n (fun j => χ.val (j + 1)) := by
    intro n; induction n with
    | zero =>
        rw [Prefix.prefixSum_succ_last, Prefix.prefixSum_zero, Prefix.prefixSum_zero,
          _root_.zero_add, _root_.add_zero]
    | succ k ih =>
        conv_lhs => rw [Prefix.prefixSum_succ_last]
        conv_rhs => rw [Prefix.prefixSum_succ_last]
        rw [ih, _root_.add_assoc]
  have hMod := χ.prefixSum_mod_of_periodSum_zero hZero (N + 1)
  have hEq : Prefix.prefixSum N (fun j => χ.val (j + 1)) =
      Prefix.prefixSum ((N + 1) % q) χ.val - χ.val 0 := by
    rw [← hMod, hShift N]; ring1
  rw [hEq]
  have hModLt : (N + 1) % q < q := Nat.mod_lt (N + 1) χ.q_pos
  have hModNorm : normSq (Prefix.prefixSum ((N + 1) % q) χ.val) ≤ (((q : Nat) : Rational) * C) ^ 2 := by
    rw [prefixSum_eq_sum_canonical]
    have hP := (normSq_prefixSum_le_sq χ.val (fun _ => C) ((N + 1) % q) (fun j _ => ⟨hC, hBound j⟩)).2
    rw [coordinateSum_const_le C hC ((N + 1) % q)] at hP
    exact Basic.le_trans _ _ _ hP (Arithmetic.pow_le_pow_direct
      (Arithmetic.mul_nonneg_direct (natCast_rat_nonneg _) hC)
      (Arithmetic.mul_le_mul_of_nonneg_right_direct (natCast_le_direct (Nat.le_of_lt hModLt)) hC) 2)
  have hSub := Data.Gaussian.Norm.SharpTriangle.normSq_sub_le_sq
    (Arithmetic.mul_nonneg_direct (natCast_rat_nonneg q) hC) hC hModNorm (hBound 0)
  have hSum : ((q : Nat) : Rational) * C + C = ((q + 1 : Nat) : Rational) * C := by
    rw [NatCast.add, Nat.cast_one]; ring1
  rwa [hSum] at hSub

/-- **Non-principal Dirichlet `L`-function on the full half-plane `Re(s) > 0`** (including
`L(1, χ)` and the entire critical strip `0 < Re(s) < 1` and critical line `Re(s) = 1/2`),
constructed via complex Abel summation with zero `CCL` imports. -/
public def dirichletLNonPrincipal {q : Nat} (χ : DirichletChar q Canonical)
    (hZero : χ.periodSum = 0) (s : Canonical) (hRe : 0 < s.re) : ComplexVal :=
  ComplexVal.ofCauchySeq
    (fun N => dirichletLPartialVal χ N s)
    (fun eps _ => abelCutoff (((q + 1 : Nat) : Rational) * 1) s eps)
    (fun eps hEps m n hm hn =>
      abel_cauchy_re_pos χ.val
        (Arithmetic.mul_nonneg_direct (natCast_rat_nonneg (q + 1)) (by decide +kernel))
        (nonPrincipal_prefix_normSq_le χ hZero (by decide +kernel) (char_normSq_le_one_sq χ))
        hRe eps hEps m n hm hn)

/-- `dirichletLNonPrincipal` agrees with `dirichletL` everywhere on `Re(s) > 1`. -/
public theorem dirichletLNonPrincipal_eqv_dirichletL {q : Nat} (χ : DirichletChar q Canonical)
    (hZero : χ.periodSum = 0) (s : Canonical) (hRe1 : 1 < s.re) :
    Eqv (dirichletLNonPrincipal χ hZero s ((by decide +kernel : (0 : Rational) < 1).trans hRe1))
      (dirichletL χ s hRe1) :=
  ofCauchySeq_congr (fun _ => eqv_refl _)

private theorem alt_prefix_sum_cases (N : Nat) :
    Prefix.prefixSum N (fun j => (⟨(-1 : Rational) ^ j, 0⟩ : Canonical)) = 0 ∨
      Prefix.prefixSum N (fun j => (⟨(-1 : Rational) ^ j, 0⟩ : Canonical)) = 1 := by
  have hEvenOdd : ∀ k : Nat, (-1 : Rational) ^ k = if k % 2 = 0 then 1 else -1 := by
    intro k; induction k with
    | zero => rfl
    | succ t ih =>
        rw [pow_succ, ih]
        by_cases hE : t % 2 = 0
        · have hO : ¬ (t + 1) % 2 = 0 := by omega0
          rw [ite_eq_left hE, ite_eq_right hO]; ring1
        · have hE1 : (t + 1) % 2 = 0 := by omega0
          rw [ite_eq_right hE, ite_eq_left hE1]; ring1
  have hExact : ∀ k : Nat,
      Prefix.prefixSum k (fun j => (⟨(-1 : Rational) ^ j, 0⟩ : Canonical)) =
        if k % 2 = 0 then 0 else 1 := by
    intro k; induction k with
    | zero => rfl
    | succ t ih =>
        rw [Prefix.prefixSum_succ_last, ih, hEvenOdd t]
        by_cases hE : t % 2 = 0
        · have hO : ¬ (t + 1) % 2 = 0 := by omega0
          rw [ite_eq_left hE, ite_eq_left hE, ite_eq_right hO]
          apply ext
          · change (0 : Rational) + 1 = 1; ring1
          · change (0 : Rational) + 0 = 0; ring1
        · have hE1 : (t + 1) % 2 = 0 := by omega0
          rw [ite_eq_right hE, ite_eq_right hE, ite_eq_left hE1]
          apply ext
          · change (1 : Rational) + -1 = 0; ring1
          · change (0 : Rational) + 0 = 0; ring1
  rw [hExact N]
  by_cases hE : N % 2 = 0
  · exact Or.inl (ite_eq_left hE)
  · exact Or.inr (ite_eq_right hE)

/-- **Dirichlet eta function** `η(s) = ∑_{n=1}^∞ (-1)^{n-1} · n^{-s}` on the full half-plane
`Re(s) > 0` (including the entire critical strip `0 < Re(s) < 1` and critical line `Re(s) = 1/2`),
constructed via complex Abel summation with zero `CCL` imports. -/
public def dirichletEta (s : Canonical) (hRe : 0 < s.re) : ComplexVal :=
  ComplexVal.ofCauchySeq
    (fun N => etaPartialVal N s)
    (fun eps _ => abelCutoff 1 s eps)
    (fun eps hEps m n hm hn => by
      have hPref : ∀ N : Nat,
          normSq (Prefix.prefixSum N (fun j => (⟨(-1 : Rational) ^ j, 0⟩ : Canonical))) ≤ 1 ^ 2 := by
        intro N
        rcases alt_prefix_sum_cases N with h0 | h1
        · rw [h0, normSq_zero]; decide +kernel
        · rw [h1, normSq_one]; decide +kernel
      exact abel_cauchy_re_pos (fun k => ⟨(-1 : Rational) ^ (k - 1), 0⟩) (by decide +kernel)
        (fun N => by
          have hEq : Prefix.prefixSum N (fun j => (⟨(-1 : Rational) ^ (j + 1 - 1), 0⟩ : Canonical)) =
              Prefix.prefixSum N (fun j => (⟨(-1 : Rational) ^ j, 0⟩ : Canonical)) := rfl
          rw [hEq]; exact hPref N) hRe eps hEps m n hm hn)

/-- **Exact complex doubling identity for `etaPartialVal`**:
`etaPartialVal (2 * N) s ≈ zetaPartialVal (2 * N) s - (2 * 2^{-s}) * zetaPartialVal N s`. -/
public theorem etaPartialVal_doubling (N : Nat) (s : Canonical) :
    Eqv (etaPartialVal (2 * N) s)
      (ComplexVal.sub (zetaPartialVal (2 * N) s)
        (ComplexVal.mul (ComplexVal.mul (ofGaussian ⟨2, 0⟩) (natPow 2 (by omega0) (ofGaussian s)))
          (zetaPartialVal N s))) := by
  induction N with
  | zero =>
      unfold etaPartialVal zetaPartialVal
      rw [Nat.mul_zero, ComplexVal.prefixSum_zero, ComplexVal.prefixSum_zero]
      exact eqv_symm (eqv_trans (sub_congr (eqv_refl _) (mul_zero _)) (sub_zero_eqv ComplexVal.zero))
  | succ n ih =>
      have h2n : 2 * (n + 1) = (2 * n + 1) + 1 := by omega0
      unfold etaPartialVal zetaPartialVal at ih ⊢
      rw [h2n, ComplexVal.prefixSum_succ, ComplexVal.prefixSum_succ,
        ComplexVal.prefixSum_succ, ComplexVal.prefixSum_succ, ComplexVal.prefixSum_succ]
      have hEven : (-1 : Rational) ^ (2 * n) = 1 := by
        clear ih h2n
        induction n with
        | zero => rfl
        | succ k ihk =>
            have hK : 2 * (k + 1) = (2 * k + 1) + 1 := by omega0
            rw [hK, pow_succ, pow_succ, ihk]; ring1
      have hOdd : (-1 : Rational) ^ (2 * n + 1) = -1 := by
        rw [pow_succ, hEven]; ring1
      let tOdd := natPow (2 * n + 1) (Nat.succ_pos _) (ofGaussian s)
      let tEven := natPow (2 * n + 2) (Nat.succ_pos _) (ofGaussian s)
      let c2 := ComplexVal.mul (ofGaussian ⟨2, 0⟩) (natPow 2 (by omega0) (ofGaussian s))
      have hEvenMul : Eqv (ComplexVal.mul c2 (natPow (n + 1) (Nat.succ_pos n) (ofGaussian s)))
          (ComplexVal.add tEven tEven) := by
        dsimp only [c2, tEven]
        have hPow2 : Eqv (ComplexVal.mul (natPow 2 (by omega0) (ofGaussian s))
            (natPow (n + 1) (Nat.succ_pos n) (ofGaussian s)))
            (natPow (2 * n + 2) (Nat.succ_pos _) (ofGaussian s)) := by
          have hM := eqv_symm (natPow_mul (by omega0 : 1 ≤ 2) (Nat.succ_pos n) (ofGaussian s))
          have hEqN : natPow (2 * (n + 1)) (Nat.mul_pos (by omega0) (Nat.succ_pos n)) (ofGaussian s) =
              natPow (2 * n + 2) (Nat.succ_pos _) (ofGaussian s) := by congr 1
          rwa [hEqN] at hM
        apply eqv_trans (mul_assoc _ _ _)
        apply eqv_trans (mul_congr (eqv_refl _) hPow2)
        have hTwo : (⟨2, 0⟩ : Canonical) = 1 + 1 := by decide +kernel
        rw [hTwo]
        exact eqv_trans (mul_congr (ofGaussian_add 1 1) (eqv_refl _))
          (eqv_trans (right_distrib _ _ _) (add_congr (one_mul _) (one_mul _)))
      have hTermOdd : Eqv (ComplexVal.mul (ofGaussian ⟨(-1 : Rational) ^ (2 * n), 0⟩) tOdd) tOdd := by
        rw [hEven]; exact one_mul tOdd
      have hTermEven : Eqv (ComplexVal.mul (ofGaussian ⟨(-1 : Rational) ^ (2 * n + 1), 0⟩) tEven)
          (ComplexVal.neg tEven) := by
        rw [hOdd]
        have hN1 : (⟨-1, 0⟩ : Canonical) = -(1 : Canonical) := by decide +kernel
        rw [hN1]
        exact eqv_trans (mul_congr (ofGaussian_neg 1) (eqv_refl _))
          (eqv_trans (neg_mul ComplexVal.one tEven) (neg_congr (one_mul tEven)))
      let Z2 := ComplexVal.prefixSum (fun j => natPow (j + 1) (Nat.succ_pos j) (ofGaussian s)) (2 * n)
      let Z1 := ComplexVal.prefixSum (fun j => natPow (j + 1) (Nat.succ_pos j) (ofGaussian s)) n
      have hLHS : Eqv
          (ComplexVal.add
            (ComplexVal.add
              (ComplexVal.prefixSum
                (fun j => ComplexVal.mul (ofGaussian ⟨(-1 : Rational) ^ j, 0⟩)
                  (natPow (j + 1) (Nat.succ_pos j) (ofGaussian s))) (2 * n))
              (ComplexVal.mul (ofGaussian ⟨(-1 : Rational) ^ (2 * n), 0⟩) tOdd))
            (ComplexVal.mul (ofGaussian ⟨(-1 : Rational) ^ (2 * n + 1), 0⟩) tEven))
          (ComplexVal.add (ComplexVal.add (ComplexVal.sub Z2 (ComplexVal.mul c2 Z1)) tOdd)
            (ComplexVal.neg tEven)) :=
        add_congr (add_congr ih hTermOdd) hTermEven
      have hRHS : Eqv
          (ComplexVal.sub (ComplexVal.add (ComplexVal.add Z2 tOdd) tEven)
            (ComplexVal.mul c2 (ComplexVal.add Z1 (natPow (n + 1) (Nat.succ_pos n) (ofGaussian s)))))
          (ComplexVal.sub (ComplexVal.add (ComplexVal.add Z2 tOdd) tEven)
            (ComplexVal.add (ComplexVal.mul c2 Z1) (ComplexVal.add tEven tEven))) :=
        sub_congr (eqv_refl _) (eqv_trans (left_distrib _ _ _) (add_congr (eqv_refl _) hEvenMul))
      apply eqv_trans hLHS
      apply eqv_trans _ (eqv_symm hRHS)
      have hAb : ∀ a b c d : ComplexVal,
          Eqv (ComplexVal.add (ComplexVal.add (ComplexVal.sub a b) c) (ComplexVal.neg d))
            (ComplexVal.sub (ComplexVal.add (ComplexVal.add a c) d)
              (ComplexVal.add b (ComplexVal.add d d))) := by
        intro a b c d
        have h1 : Eqv (ComplexVal.add (ComplexVal.add (ComplexVal.sub a b) c) (ComplexVal.neg d))
            (ComplexVal.add (ComplexVal.add a c) (ComplexVal.add (ComplexVal.neg b) (ComplexVal.neg d))) := by
          apply eqv_trans (add_congr (add_congr (sub_eqv_add_neg a b) (eqv_refl c)) (eqv_refl _))
          apply eqv_trans (add_congr (add_assoc a (ComplexVal.neg b) c) (eqv_refl _))
          apply eqv_trans (add_congr (add_congr (eqv_refl a) (add_comm (ComplexVal.neg b) c)) (eqv_refl _))
          apply eqv_trans (add_congr (eqv_symm (add_assoc a c (ComplexVal.neg b))) (eqv_refl _))
          exact add_assoc (ComplexVal.add a c) (ComplexVal.neg b) (ComplexVal.neg d)
        have h2 : Eqv (ComplexVal.sub (ComplexVal.add (ComplexVal.add a c) d)
              (ComplexVal.add b (ComplexVal.add d d)))
            (ComplexVal.add (ComplexVal.add a c) (ComplexVal.add (ComplexVal.neg b) (ComplexVal.neg d))) := by
          apply eqv_trans (sub_eqv_add_neg _ _)
          apply eqv_trans (add_congr (eqv_refl _) (eqv_trans (neg_add b (ComplexVal.add d d))
            (add_congr (eqv_refl _) (neg_add d d))))
          apply eqv_trans (add_assoc (ComplexVal.add a c) d _)
          apply add_congr (eqv_refl _)
          apply eqv_trans (add_congr (eqv_refl d)
            (eqv_symm (add_assoc (ComplexVal.neg b) (ComplexVal.neg d) (ComplexVal.neg d))))
          apply eqv_trans (eqv_symm (add_assoc d (ComplexVal.add (ComplexVal.neg b) (ComplexVal.neg d))
            (ComplexVal.neg d)))
          apply eqv_trans (add_congr (eqv_trans (add_congr (eqv_refl d)
            (add_comm (ComplexVal.neg b) (ComplexVal.neg d)))
            (eqv_symm (add_assoc d (ComplexVal.neg d) (ComplexVal.neg b)))) (eqv_refl _))
          exact add_congr (eqv_trans (add_congr (add_neg_eqv_zero d) (eqv_refl _)) (zero_add _)) (eqv_refl _)
        exact eqv_trans h1 (eqv_symm h2)
      exact hAb Z2 (ComplexVal.mul c2 Z1) tOdd tEven

/-- **Exact analytic doubling law on `Re(s) > 1`**:
`η(s) ≈ (1 - 2 · 2^{-s}) · ζ(s)`. -/
public theorem dirichletEta_eqv_riemannZeta_mul (s : Canonical) (hRe1 : 1 < s.re) :
    Eqv (dirichletEta s ((by decide +kernel : (0 : Rational) < 1).trans hRe1))
      (ComplexVal.mul
        (ComplexVal.sub ComplexVal.one
          (ComplexVal.mul (ofGaussian ⟨2, 0⟩) (natPow 2 (by omega0) (ofGaussian s))))
        (riemannZeta s hRe1)) := by
  let c2 := ComplexVal.mul (ofGaussian ⟨2, 0⟩) (natPow 2 (by omega0) (ofGaussian s))
  apply eqv_of_forall_normLe_sub
  intro eps hEps
  have hRe0 : 0 < s.re := (by decide +kernel : (0 : Rational) < 1).trans hRe1
  have hBndC : NormLe c2 2 := by
    have hP1 : NormLe (natPow 2 (by omega0) (ofGaussian s)) 1 := by
      have h0 : NormLe (natPow 2 (by omega0) (ofGaussian ⟨0, 0⟩)) 1 :=
        normLe_of_eqv (eqv_symm (natPow_ofNat 2 (by omega0) 0)) normLe_one
      exact natPow_normLe_of_re_le 2 (by omega0) hRe0.le h0
    have h2 : NormLe (ofGaussian ⟨2, 0⟩) 2 :=
      (normLe_ofGaussian_iff _ (by decide +kernel)).mpr (by rw [normSq_real])
    have hM := normLe_mul h2 hP1
    rwa [_root_.mul_one] at hM
  have hQuarter : 0 < eps / 4 := Field.div_pos_direct hEps (by decide +kernel)
  have hEighth : 0 < eps / 8 := Field.div_pos_direct hEps (by decide +kernel)
  let N := Nat.max (abelCutoff 1 s (eps / 4))
    (Nat.max (dirichletCutoff 1 s.re (eps / 4)) (dirichletCutoff 1 s.re (eps / 8)))
  have h2NgeN : N ≤ 2 * N := Nat.le_mul_of_pos_left N (by decide : 0 < 2)
  have hEtaT : NormLe (ComplexVal.sub (dirichletEta s hRe0) (etaPartialVal (2 * N) s)) (eps / 4) := by
    apply ofCauchySeq_tail_bound hQuarter.le
    intro n hn
    have hPref : ∀ k : Nat, normSq (Prefix.prefixSum k (fun j => (⟨(-1 : Rational) ^ j, 0⟩ : Canonical))) ≤ 1 ^ 2 := by
      intro k; rcases alt_prefix_sum_cases k with h0 | h1
      · rw [h0, normSq_zero]; decide +kernel
      · rw [h1, normSq_one]; decide +kernel
    exact abel_cauchy_re_pos (fun k => ⟨(-1 : Rational) ^ (k - 1), 0⟩) (by decide +kernel)
      (fun k => hPref k) hRe0 (eps / 4) hQuarter n (2 * N)
      (Nat.le_trans (Nat.le_trans (Order.le_max_left _ _) h2NgeN) hn)
      (Nat.le_trans (Order.le_max_left _ _) h2NgeN)
  have hZeta2T : NormLe (ComplexVal.sub (riemannZeta s hRe1) (zetaPartialVal (2 * N) s)) (eps / 4) := by
    apply ofCauchySeq_tail_bound hQuarter.le
    intro n hn
    have hC := dirichlet_cauchy_re_gt_one (fun _ => ComplexVal.one) (by decide +kernel)
      (fun _ _ => normLe_one) hRe1 (eps / 4) hQuarter n (2 * N)
      (Nat.le_trans (Nat.le_trans (Nat.le_trans (Order.le_max_left _ _) (Order.le_max_right _ _)) h2NgeN) hn)
      (Nat.le_trans (Nat.le_trans (Order.le_max_left _ _) (Order.le_max_right _ _)) h2NgeN)
    have hEq : ∀ k, Eqv
        (ComplexVal.prefixSum
          (fun j => ComplexVal.mul ComplexVal.one (natPow (j + 1) (Nat.succ_pos j) (ofGaussian s))) k)
        (zetaPartialVal k s) := fun k => prefixSum_congr (fun j => one_mul _) k
    exact normLe_of_eqv (sub_congr (hEq n) (hEq (2 * N))) hC
  have hZeta1T : NormLe (ComplexVal.sub (riemannZeta s hRe1) (zetaPartialVal N s)) (eps / 8) := by
    apply ofCauchySeq_tail_bound hEighth.le
    intro n hn
    have hC := dirichlet_cauchy_re_gt_one (fun _ => ComplexVal.one) (by decide +kernel)
      (fun _ _ => normLe_one) hRe1 (eps / 8) hEighth n N
      (Nat.le_trans (Nat.le_trans (Order.le_max_right _ _) (Order.le_max_right _ _)) hn)
      (Nat.le_trans (Order.le_max_right _ _) (Order.le_max_right _ _))
    have hEq : ∀ k, Eqv
        (ComplexVal.prefixSum
          (fun j => ComplexVal.mul ComplexVal.one (natPow (j + 1) (Nat.succ_pos j) (ofGaussian s))) k)
        (zetaPartialVal k s) := fun k => prefixSum_congr (fun j => one_mul _) k
    exact normLe_of_eqv (sub_congr (hEq n) (hEq N)) hC
  have hProdT : NormLe (ComplexVal.sub (ComplexVal.mul (ComplexVal.sub ComplexVal.one c2) (riemannZeta s hRe1))
      (etaPartialVal (2 * N) s)) (eps / 4 + 2 * (eps / 8)) := by
    have hRightDistSub : ∀ a b x : ComplexVal,
        Eqv (ComplexVal.mul (ComplexVal.sub a b) x) (ComplexVal.sub (ComplexVal.mul a x) (ComplexVal.mul b x)) :=
      fun a b x => eqv_trans (mul_congr (sub_eqv_add_neg a b) (eqv_refl x))
        (eqv_trans (right_distrib a (ComplexVal.neg b) x)
          (eqv_trans (add_congr (eqv_refl _) (neg_mul b x)) (eqv_symm (sub_eqv_add_neg _ _))))
    have hSubSub : ∀ a b c d : ComplexVal,
        Eqv (ComplexVal.sub (ComplexVal.sub a b) (ComplexVal.sub c d))
          (ComplexVal.sub (ComplexVal.sub a c) (ComplexVal.sub b d)) := by
      intro a b c d
      have h1 : Eqv (ComplexVal.sub (ComplexVal.sub a b) (ComplexVal.sub c d))
          (ComplexVal.add (ComplexVal.add a (ComplexVal.neg c)) (ComplexVal.add (ComplexVal.neg b) d)) := by
        apply eqv_trans (sub_eqv_add_neg _ _)
        apply eqv_trans (add_congr (sub_eqv_add_neg a b) (eqv_trans (neg_sub c d)
          (eqv_trans (sub_eqv_add_neg d c) (add_comm d (ComplexVal.neg c)))))
        apply eqv_trans (add_assoc a (ComplexVal.neg b) _)
        apply eqv_trans (add_congr (eqv_refl a) (eqv_symm (add_assoc (ComplexVal.neg b) (ComplexVal.neg c) d)))
        apply eqv_trans (add_congr (eqv_refl a)
          (add_congr (add_comm (ComplexVal.neg b) (ComplexVal.neg c)) (eqv_refl d)))
        apply eqv_trans (add_congr (eqv_refl a) (add_assoc (ComplexVal.neg c) (ComplexVal.neg b) d))
        exact eqv_symm (add_assoc a (ComplexVal.neg c) (ComplexVal.add (ComplexVal.neg b) d))
      have h2 : Eqv (ComplexVal.sub (ComplexVal.sub a c) (ComplexVal.sub b d))
          (ComplexVal.add (ComplexVal.add a (ComplexVal.neg c)) (ComplexVal.add (ComplexVal.neg b) d)) := by
        apply eqv_trans (sub_eqv_add_neg _ _)
        exact add_congr (sub_eqv_add_neg a c)
          (eqv_trans (neg_sub b d) (eqv_trans (sub_eqv_add_neg d b) (add_comm d (ComplexVal.neg b))))
      exact eqv_trans h1 (eqv_symm h2)
    have hSplit : Eqv
        (ComplexVal.sub (ComplexVal.mul (ComplexVal.sub ComplexVal.one c2) (riemannZeta s hRe1))
          (etaPartialVal (2 * N) s))
        (ComplexVal.sub
          (ComplexVal.sub (riemannZeta s hRe1) (zetaPartialVal (2 * N) s))
          (ComplexVal.mul c2 (ComplexVal.sub (riemannZeta s hRe1) (zetaPartialVal N s)))) := by
      apply eqv_trans (sub_congr
        (eqv_trans (hRightDistSub ComplexVal.one c2 (riemannZeta s hRe1))
          (sub_congr (one_mul _) (eqv_refl _)))
        (etaPartialVal_doubling N s))
      exact eqv_trans (hSubSub _ _ _ _)
        (sub_congr (eqv_refl _) (eqv_symm (ComplexVal.left_distrib_sub c2 _ _)))
    exact normLe_of_eqv (eqv_symm hSplit) (normLe_sub hZeta2T (normLe_mul hBndC hZeta1T))
  have hTri := normLe_sub_trans hEtaT (normLe_sub_symm hProdT)
  refine normLe_mono hTri ?_
  have hEq : eps / 4 + (eps / 4 + 2 * (eps / 8)) = 3 * eps / 4 := by
    apply mul_right_cancel_of_ne (by decide +kernel : (8 : Rational) ≠ 0)
    calc
      (eps / 4 + (eps / 4 + 2 * (eps / 8))) * 8 =
          (eps / 4 * 4) * 2 + (eps / 4 * 4) * 2 + 2 * (eps / 8 * 8) := by ring1
      _ = eps * 2 + eps * 2 + 2 * eps := by
            rw [div_mul_cancel_of_ne eps 4 (by decide +kernel),
              div_mul_cancel_of_ne eps 8 (by decide +kernel)]
      _ = (3 * eps / 4 * 4) * 2 := by
            rw [div_mul_cancel_of_ne (3 * eps) 4 (by decide +kernel)]; ring1
      _ = 3 * eps / 4 * 8 := by ring1
  rw [hEq]
  apply (Field.div_le_iff_pos (by decide +kernel : (0 : Rational) < 4)).mpr
  have hD : eps * 4 - 3 * eps = eps := by ring1
  exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ hEps.le)

/-- **General analytic continuation of `ζ(s)` to `Re(s) > 0`**:
`ζ(s) = η(s) / (1 - 2 · 2^{-s})` at every `s` with `0 < s.re` where `1 - 2 · 2^{-s}` is bounded
away from zero by `δ > 0`. -/
public def riemannZetaCont (s : Canonical) (hRe : 0 < s.re) {δ : Rational} (hδ : 0 < δ)
    (hDen : NormGe (ComplexVal.sub ComplexVal.one
      (ComplexVal.mul (ofGaussian ⟨2, 0⟩) (natPow 2 (by omega0) (ofGaussian s)))) δ) : ComplexVal :=
  ComplexVal.mul (dirichletEta s hRe)
    (ComplexVal.inv (ComplexVal.sub ComplexVal.one
      (ComplexVal.mul (ofGaussian ⟨2, 0⟩) (natPow 2 (by omega0) (ofGaussian s)))) δ hδ hDen)

/-- `riemannZetaCont` satisfies `(1 - 2 · 2^{-s}) · ζ(s) ≈ η(s)` everywhere on `Re(s) > 0`. -/
public theorem riemannZetaCont_mul_factor (s : Canonical) (hRe : 0 < s.re) {δ : Rational}
    (hδ : 0 < δ)
    (hDen : NormGe (ComplexVal.sub ComplexVal.one
      (ComplexVal.mul (ofGaussian ⟨2, 0⟩) (natPow 2 (by omega0) (ofGaussian s)))) δ) :
    Eqv (ComplexVal.mul
          (ComplexVal.sub ComplexVal.one
            (ComplexVal.mul (ofGaussian ⟨2, 0⟩) (natPow 2 (by omega0) (ofGaussian s))))
          (riemannZetaCont s hRe hδ hDen))
        (dirichletEta s hRe) := by
  unfold riemannZetaCont
  let f := ComplexVal.sub ComplexVal.one
    (ComplexVal.mul (ofGaussian ⟨2, 0⟩) (natPow 2 (by omega0) (ofGaussian s)))
  apply eqv_trans (mul_congr (eqv_refl f) (mul_comm (dirichletEta s hRe) _))
  apply eqv_trans (eqv_symm (mul_assoc f _ (dirichletEta s hRe)))
  exact eqv_trans (mul_congr (mul_inv_eqv_one hδ hDen) (eqv_refl _)) (one_mul _)

/-- `riemannZetaCont` agrees with `riemannZeta` everywhere on `Re(s) > 1`. -/
public theorem riemannZetaCont_eqv_riemannZeta (s : Canonical) (hRe1 : 1 < s.re)
    {δ : Rational} (hδ : 0 < δ)
    (hDen : NormGe (ComplexVal.sub ComplexVal.one
      (ComplexVal.mul (ofGaussian ⟨2, 0⟩) (natPow 2 (by omega0) (ofGaussian s)))) δ) :
    Eqv (riemannZetaCont s ((by decide +kernel : (0 : Rational) < 1).trans hRe1) hδ hDen)
      (riemannZeta s hRe1) := by
  unfold riemannZetaCont
  let f := ComplexVal.sub ComplexVal.one
    (ComplexVal.mul (ofGaussian ⟨2, 0⟩) (natPow 2 (by omega0) (ofGaussian s)))
  apply eqv_trans (mul_congr (dirichletEta_eqv_riemannZeta_mul s hRe1) (eqv_refl _))
  apply eqv_trans (mul_assoc f (riemannZeta s hRe1) _)
  apply eqv_trans (mul_congr (eqv_refl f) (mul_comm (riemannZeta s hRe1) _))
  apply eqv_trans (eqv_symm (mul_assoc f _ (riemannZeta s hRe1)))
  exact eqv_trans (mul_congr (mul_inv_eqv_one hδ hDen) (eqv_refl _)) (one_mul _)

end Purelib.NumberTheory.Dirichlet
