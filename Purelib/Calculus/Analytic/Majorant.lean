module

public import Purelib.Algebra.FiniteSum.Prefix
public import Purelib.Data.Nat.Choose
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Algebra.Group.Negation
import Purelib.Algebra.NatCast
import Purelib.Data.Int.Order
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Purely rational majorant, geometric decay, and binomial bounds

Provides exact rational ceilings (`ratCeilNat`), closed-form geometric cutoffs (`geomCutoff`)
with zero logarithms or recursion, finite geometric and negative-binomial tail bounds
(`geom_tail_sum_le`, `succ_mul_pow_le`, `binom_series_sum_le`, `binom_tail_sum_le`),
finite triangular index swaps, and the exact rational square-root binomial coefficients
(`sqrtBinomCoeff`) with their Cauchy-square identity (`sqrtBinomCoeff_conv`).
Depends purely on `ℚ` with zero `ComplexVal` or approximation imports.
-/

namespace Purelib.Calculus.Analytic.Majorant

open Purelib.Algebra
open Purelib.Algebra.FiniteSum
open Purelib.Data.Nat.Choose.Pascal
  (choose choose_zero_right choose_self choose_succ_succ choose_eq_zero_of_lt)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct natCast_le_direct)
open Purelib.Data.Rat.Fraction.Field
  (div_mul_cancel_of_ne mul_right_cancel_of_ne inv_mul_cancel mul_pow_direct pow_ne_zero_direct)
open Purelib.Data.Rat.Fraction.Order

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

public section

private theorem rat_add_nonneg {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := Arithmetic.add_le_add_direct ha hb
  rwa [_root_.add_zero] at h

private theorem natCast_nonneg_rat (n : Nat) : (0 : Rational) ≤ (n : Rational) := by
  have h := natCast_le_direct (Nat.zero_le n)
  rwa [Nat.cast_zero] at h

/-- Strict lower midpoint bound: `a < b → a < (a + b) / 2`. -/
theorem mid_gt_left {a b : Rational} (h : a < b) : a < (a + b) / 2 := by
  have h2Pos : (0 : Rational) < 2 := by decide +kernel
  apply (Field.lt_div_iff_pos h2Pos).mpr
  have hDiff : (a + b) - a * 2 = b - a := by ring1
  exact Arithmetic.lt_of_sub_pos_direct (hDiff.symm ▸ Arithmetic.sub_pos_direct h)

/-- Strict upper midpoint bound: `a < b → (a + b) / 2 < b`. -/
theorem mid_lt_right {a b : Rational} (h : a < b) : (a + b) / 2 < b := by
  have h2Pos : (0 : Rational) < 2 := by decide +kernel
  apply (Field.div_lt_iff_pos h2Pos).mpr
  have hDiff : b * 2 - (a + b) = b - a := by ring1
  exact Arithmetic.lt_of_sub_pos_direct (hDiff.symm ▸ Arithmetic.sub_pos_direct h)

/-- Associativity of multiplication with rational division: `a * b / c = a / c * b`. -/
theorem mul_div_assoc_rat (a b c : Rational) (hc : c ≠ 0) : a * b / c = a / c * b := by
  apply mul_right_cancel_of_ne hc
  rw [div_mul_cancel_of_ne (a * b) c hc]
  symm
  calc a / c * b * c = (a / c * c) * b := by ring1
    _ = a * b := by rw [div_mul_cancel_of_ne a c hc]

/-- Power addition law on `Rational`: `a ^ (m + n) = a ^ m * a ^ n`. -/
theorem pow_add_rat (a : Rational) : ∀ m n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | m, 0 => by rw [Nat.add_zero, pow_zero, _root_.mul_one]
  | m, n + 1 => by
      rw [← Nat.add_assoc, pow_succ, pow_succ, pow_add_rat a m n]
      generalize a ^ m = am
      generalize a ^ n = an
      ring1

/-- Power of a quotient on `Rational`: `(a / b) ^ n = a ^ n / b ^ n` for `b ≠ 0`. -/
theorem div_pow_rat (a b : Rational) (hb : b ≠ 0) : ∀ n : Nat, (a / b) ^ n = a ^ n / b ^ n
  | 0 => by
      rw [pow_zero, pow_zero, pow_zero]
      have h := div_mul_cancel_of_ne (1 : Rational) 1 (by decide +kernel)
      rw [_root_.mul_one] at h
      exact h.symm
  | n + 1 => by
      rw [pow_succ, pow_succ, pow_succ, div_pow_rat a b hb n]
      have hbn : b ^ n ≠ 0 := pow_ne_zero_direct b hb n
      have hbn1 : b ^ n * b ≠ 0 := by
        rw [← pow_succ]; exact pow_ne_zero_direct b hb (n + 1)
      apply mul_right_cancel_of_ne hbn1
      rw [div_mul_cancel_of_ne (a ^ n * a) (b ^ n * b) hbn1]
      generalize a ^ n = an
      generalize b ^ n = bn at hbn ⊢
      calc an / bn * (a / b) * (bn * b) = (an / bn * bn) * (a / b * b) := by ring1
        _ = an * a := by
            rw [div_mul_cancel_of_ne an bn hbn, div_mul_cancel_of_ne a b hb]

/-- Nested rational division `a / b / c = a / (b * c)` for `b ≠ 0`, `c ≠ 0`. -/
theorem div_div_eq (a b c : Rational) (hb : b ≠ 0) (hc : c ≠ 0) :
    a / b / c = a / (b * c) := by
  have hbc : b * c ≠ 0 := by
    intro h
    have hMul := congrArg (b⁻¹ * ·) h
    have hInv : b⁻¹ * b = 1 := inv_mul_cancel _ hb
    have hL : b⁻¹ * (b * c) = c := by
      calc b⁻¹ * (b * c) = (b⁻¹ * b) * c := by ring1
        _ = 1 * c := by rw [hInv]
        _ = c := _root_.one_mul c
    have hR : b⁻¹ * 0 = 0 := by ring1
    rw [hL, hR] at hMul
    exact hc hMul
  apply mul_right_cancel_of_ne hbc
  rw [div_mul_cancel_of_ne a (b * c) hbc]
  calc a / b / c * (b * c) = (a / b / c * c) * b := by ring1
    _ = a / b * b := by rw [div_mul_cancel_of_ne (a / b) c hc]
    _ = a := div_mul_cancel_of_ne a b hb

/-- Natural powers of `q ∈ [0, 1]` stay at most `1`. -/
theorem pow_le_one_of_le_one {q : Rational} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ k : Nat, q ^ k ≤ 1
  | 0 => by rw [pow_zero]
  | k + 1 => by
      rw [pow_succ]
      have h := Arithmetic.mul_le_mul_direct (pow_le_one_of_le_one hq0 hq1 k) hq1 hq0 (by decide +kernel)
      rwa [_root_.mul_one] at h

/-- Natural powers of `q ∈ [0, 1]` are antitone: `m ≤ n → q ^ n ≤ q ^ m`. -/
theorem pow_antitone_of_le_one {q : Rational} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {m n : Nat} (hmn : m ≤ n) : q ^ n ≤ q ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add_rat q m k]
  have h := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (pow_le_one_of_le_one hq0 hq1 k) (Arithmetic.pow_nonneg_direct hq0 m)
  rwa [_root_.mul_one] at h

/-- Closed-form positive natural ceiling `x.num.toNat + 1` bounding any rational `x`. -/
@[expose] def ratCeilNat (x : Rational) : Nat :=
  x.num.toNat + 1

/-- Every rational is bounded above by `(ratCeilNat x : Rational)`. -/
theorem le_ratCeilNat (x : Rational) : x ≤ (ratCeilNat x : Rational) := by
  change x.num * ((ratCeilNat x : Rational).den : Int) ≤
    (ratCeilNat x : Rational).num * (x.den : Int)
  rw [Purelib.Data.Rat.Fraction.Cast.natCast_eq_fromInt]
  change x.num * 1 ≤ ((x.num.toNat + 1 : Nat) : Int) * (x.den : Int)
  rw [Purelib.Data.Int.Arithmetic.mul_one]
  have hDenGe1 : (1 : Int) ≤ (x.den : Int) := Purelib.Data.Int.Order.natCast_le_iff.mpr x.den_pos
  have hCeilPos : (0 : Int) ≤ ((x.num.toNat + 1 : Nat) : Int) := Int.natCast_nonneg _
  have hNumLe : x.num ≤ ((x.num.toNat + 1 : Nat) : Int) := by
    cases x.num with
    | ofNat m =>
        change (m : Int) ≤ ((m + 1 : Nat) : Int)
        exact Purelib.Data.Int.Order.natCast_le_iff.mpr (Nat.le_succ m)
    | negSucc m =>
        have hNeg : Int.negSucc m ≤ 0 := by omega0
        exact Purelib.Data.Int.Order.le_trans hNeg (Int.natCast_nonneg _)
  have hMul := Purelib.Data.Int.Order.mul_le_mul_of_nonneg_left hDenGe1 hCeilPos
  rw [Purelib.Data.Int.Arithmetic.mul_one] at hMul
  exact Purelib.Data.Int.Order.le_trans hNumLe hMul

private theorem one_le_one_add_pow {d : Rational} (hd : 0 ≤ d) :
    ∀ k : Nat, 1 ≤ (1 + d) ^ k
  | 0 => by rw [pow_zero]
  | k + 1 => by
      rw [pow_succ]
      have ih := one_le_one_add_pow hd k
      have hGe : (1 : Rational) ≤ 1 + d := by
        have h := Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) hd
        rwa [_root_.add_zero] at h
      have hM := Arithmetic.mul_le_mul_direct ih hGe (by decide +kernel)
        (Basic.le_trans _ _ _ (by decide +kernel : (0 : Rational) ≤ 1) ih)
      rwa [_root_.mul_one] at hM

/-- Bernoulli inequality `(N : Rational) * d ≤ (1 + d) ^ N` for `0 ≤ d`. -/
theorem bernoulli_linear {d : Rational} (hd : 0 ≤ d) :
    ∀ N : Nat, (N : Rational) * d ≤ (1 + d) ^ N
  | 0 => by
      rw [pow_zero]
      have h0 : ((0 : Nat) : Rational) * d = 0 := by
        rw [Nat.cast_zero]; ring1
      rw [h0]; decide +kernel
  | N + 1 => by
      rw [pow_succ, NatCast.add, Nat.cast_one]
      have ih := bernoulli_linear hd N
      have h1 := one_le_one_add_pow hd N
      have hA := Arithmetic.mul_le_mul_of_nonneg_right_direct h1 hd
      rw [_root_.one_mul] at hA
      have hStep2 := Arithmetic.add_le_add_direct ih hA
      have hExp : (1 + d) ^ N * (1 + d) = (1 + d) ^ N + (1 + d) ^ N * d := by
        rw [_root_.mul_add, _root_.mul_one]
      have hL : ((N : Rational) + 1) * d = (N : Rational) * d + d := by ring1
      rw [hExp, hL]
      exact hStep2

/-- Purely rational closed-form geometric cutoff `N` certifying `C * q ^ N ≤ ε` for
`0 ≤ q < 1`, `0 < ε`. Uses zero `log` and zero recursion. -/
def geomCutoff (q C eps : Rational) : Nat :=
  ratCeilNat (C / (eps * (1 - q)))

/-- Exact rational geometric tail decay theorem: `C * q ^ (geomCutoff q C eps) ≤ eps`. -/
theorem geomCutoff_spec {q C eps : Rational} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hEps : 0 < eps) :
    C * q ^ geomCutoff q C eps ≤ eps := by
  have hdPos : 0 < 1 - q := Arithmetic.sub_pos_direct hq1
  set N := geomCutoff q C eps
  have hProdLe : q * (1 + (1 - q)) ≤ 1 := by
    have hDiff : 1 - q * (1 + (1 - q)) = (1 - q) ^ 2 := by ring1
    exact Arithmetic.le_of_sub_nonneg_direct (hDiff.symm ▸ Arithmetic.sq_nonneg_direct (1 - q))
  have hPowLe1 : q ^ N * (1 + (1 - q)) ^ N ≤ 1 := by
    rw [← mul_pow_direct q (1 + (1 - q)) N]
    exact pow_le_one_of_le_one
      (Arithmetic.mul_nonneg_direct hq0 (rat_add_nonneg (by decide +kernel) hdPos.le))
      hProdLe N
  have hBern := bernoulli_linear hdPos.le N
  have hQNd : q ^ N * ((N : Rational) * (1 - q)) ≤ 1 :=
    Basic.le_trans _ _ _
      (Arithmetic.mul_le_mul_of_nonneg_left_direct hBern (Arithmetic.pow_nonneg_direct hq0 N)) hPowLe1
  have hDenPos : 0 < eps * (1 - q) := Arithmetic.mul_pos_direct hEps hdPos
  have hCeil : C / (eps * (1 - q)) ≤ (N : Rational) := le_ratCeilNat _
  have hCLe : C ≤ (N : Rational) * (eps * (1 - q)) := (Field.div_le_iff_pos hDenPos).mp hCeil
  have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct hCLe (Arithmetic.pow_nonneg_direct hq0 N)
  have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct hQNd hEps.le
  rw [_root_.mul_one] at h2
  have hEq : (N : Rational) * (eps * (1 - q)) * q ^ N = eps * (q ^ N * ((N : Rational) * (1 - q))) := by
    generalize q ^ N = p
    ring1
  rw [hEq] at h1
  exact Basic.le_trans _ _ _ h1 h2

/-- Finite geometric tail sum bound: `∑_{i < k} q^{N + i} ≤ q^N / (1 - q)`. -/
theorem geom_tail_sum_le {q : Rational} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : Nat) :
    ∀ k : Nat, Prefix.coordinateSum (fun i => q ^ (N + i)) k ≤ q ^ N / (1 - q) := by
  intro k
  have h1q : 0 < 1 - q := Arithmetic.sub_pos_direct hq1
  apply (Field.le_div_iff_pos h1q).mpr
  have hTele : ∀ m : Nat,
      Prefix.coordinateSum (fun i => q ^ (N + i)) m * (1 - q) = q ^ N - q ^ (N + m) := by
    intro m; induction m with
    | zero => rw [Prefix.coordinateSum_zero, Nat.add_zero]; ring1
    | succ m ih =>
        rw [Prefix.coordinateSum_succ]
        have hStep : (Prefix.coordinateSum (fun i => q ^ (N + i)) m + q ^ (N + m)) * (1 - q) =
            Prefix.coordinateSum (fun i => q ^ (N + i)) m * (1 - q) + q ^ (N + m) * (1 - q) := by
          ring1
        rw [hStep, ih, show N + (m + 1) = (N + m) + 1 by omega0, pow_succ]
        ring1
  rw [hTele k]
  have hNonneg := Arithmetic.pow_nonneg_direct hq0 (N + k)
  have h := Arithmetic.add_le_add_direct (Basic.le_refl (q ^ N - q ^ (N + k))) hNonneg
  rw [_root_.add_zero] at h
  have hR : q ^ N - q ^ (N + k) + q ^ (N + k) = q ^ N := by ring1
  rwa [hR] at h

/-- Purely rational sharp linear-times-geometric bound: `(n + 1) * q^n ≤ 1 / (1 - q)` for `0 ≤ q < 1`. -/
theorem succ_mul_pow_le {q : Rational} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : Nat) :
    ((n + 1 : Nat) : Rational) * q ^ n ≤ 1 / (1 - q) := by
  have hSumLe : ((n + 1 : Nat) : Rational) * q ^ n ≤ Prefix.coordinateSum (fun i => q ^ i) (n + 1) := by
    have hGen : ∀ m : Nat, m ≤ n + 1 →
        (m : Rational) * q ^ n ≤ Prefix.coordinateSum (fun i => q ^ i) m := by
      intro m hm
      induction m with
      | zero =>
          rw [Nat.cast_zero, Prefix.coordinateSum_zero]
          have h0 : (0 : Rational) * q ^ n = 0 := by ring1
          rw [h0]
      | succ k ih =>
          rw [Prefix.coordinateSum_succ, NatCast.add, Nat.cast_one]
          have hStep : ((k : Rational) + 1) * q ^ n = (k : Rational) * q ^ n + q ^ n := by ring1
          rw [hStep]
          exact Arithmetic.add_le_add_direct (ih (by omega0))
            (pow_antitone_of_le_one hq0 hq1.le (by omega0))
    exact hGen (n + 1) (Nat.le_refl _)
  have hGeo := geom_tail_sum_le hq0 hq1 0 (n + 1)
  have hCon : Prefix.coordinateSum (fun i => q ^ (0 + i)) (n + 1) =
      Prefix.coordinateSum (fun i => q ^ i) (n + 1) :=
    Prefix.coordinateSum_congr (fun i => by rw [Nat.zero_add]) (n + 1)
  rw [hCon, pow_zero] at hGeo
  exact Basic.le_trans _ _ _ hSumLe hGeo

/-- Monotonicity of `Prefix.coordinateSum` in the upper limit for nonnegative terms. -/
theorem coordSum_mono_len (f : Nat → Rational) (hf : ∀ k, 0 ≤ f k) :
    ∀ {m n : Nat}, m ≤ n → Prefix.coordinateSum f m ≤ Prefix.coordinateSum f n := by
  intro m n hmn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => rw [Nat.add_zero]
  | succ k ih =>
      rw [← Nat.add_assoc, Prefix.coordinateSum_succ]
      have hStep : Prefix.coordinateSum f (m + k) ≤ Prefix.coordinateSum f (m + k) + f (m + k) := by
        have h := Arithmetic.add_le_add_direct (Basic.le_refl (Prefix.coordinateSum f (m + k))) (hf (m + k))
        rwa [_root_.add_zero] at h
      exact Basic.le_trans _ _ _ ih hStep

/-- Pointwise comparison of finite rational prefix sums. -/
theorem coordSum_le_coordSum (f g : Nat → Rational) (n : Nat)
    (h : ∀ k, k < n → f k ≤ g k) :
    Prefix.coordinateSum f n ≤ Prefix.coordinateSum g n := by
  induction n with
  | zero => rw [Prefix.coordinateSum_zero, Prefix.coordinateSum_zero]
  | succ n ih =>
      rw [Prefix.coordinateSum_succ, Prefix.coordinateSum_succ]
      exact Arithmetic.add_le_add_direct
        (ih (fun k hk => h k (Nat.lt_succ_of_lt hk)))
        (h n (Nat.lt_succ_self n))

/-- Splitting a finite rational prefix sum into two contiguous blocks. -/
theorem coordSum_append (f : Nat → Rational) (m : Nat) :
    ∀ k : Nat, Prefix.coordinateSum f (m + k) =
      Prefix.coordinateSum f m + Prefix.coordinateSum (fun i => f (m + i)) k
  | 0 => by rw [Nat.add_zero, Prefix.coordinateSum_zero, _root_.add_zero]
  | k + 1 => by
      rw [← Nat.add_assoc, Prefix.coordinateSum_succ, Prefix.coordinateSum_succ,
        coordSum_append f m k]
      ring1

private theorem binom_series_telescope (q : Rational) (m : Nat) :
    ∀ J : Nat,
      (1 - q) * Prefix.coordinateSum (fun j => (choose (m + 1 + j) (m + 1) : Rational) * q ^ j) J =
        Prefix.coordinateSum (fun j => (choose (m + j) m : Rational) * q ^ j) J -
          (choose (m + J) (m + 1) : Rational) * q ^ J := by
  intro J
  induction J with
  | zero =>
      rw [Prefix.coordinateSum_zero, Prefix.coordinateSum_zero, Nat.add_zero,
        choose_eq_zero_of_lt (Nat.lt_succ_self m), Nat.cast_zero, pow_zero]
      ring1
  | succ J ih =>
      rw [Prefix.coordinateSum_succ, Prefix.coordinateSum_succ]
      have hMulDist : (1 - q) *
          (Prefix.coordinateSum (fun j => (choose (m + 1 + j) (m + 1) : Rational) * q ^ j) J +
            (choose (m + 1 + J) (m + 1) : Rational) * q ^ J) =
          (1 - q) * Prefix.coordinateSum (fun j => (choose (m + 1 + j) (m + 1) : Rational) * q ^ j) J +
            (1 - q) * ((choose (m + 1 + J) (m + 1) : Rational) * q ^ J) := by
        generalize q ^ J = qj
        ring1
      rw [hMulDist, ih]
      have hPascal : (choose (m + 1 + J) (m + 1) : Rational) =
          (choose (m + J) m : Rational) + (choose (m + J) (m + 1) : Rational) := by
        have hIdx : m + 1 + J = (m + J) + 1 := by omega0
        rw [hIdx, choose_succ_succ, NatCast.add]
      have hIdx2 : m + (J + 1) = m + 1 + J := by omega0
      rw [hIdx2, pow_succ]
      generalize q ^ J = qj
      rw [hPascal]
      ring1

/-- Purely rational negative-binomial series bound:
`∑_{j < J} C(m + j, m) * q^j ≤ 1 / (1 - q)^{m + 1}` for all `0 ≤ q < 1` and `m, J : Nat`. -/
theorem binom_series_sum_le {q : Rational} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∀ (m J : Nat),
      Prefix.coordinateSum (fun j => (choose (m + j) m : Rational) * q ^ j) J ≤
        1 / (1 - q) ^ (m + 1) := by
  have h1q : 0 < 1 - q := Arithmetic.sub_pos_direct hq1
  intro m
  induction m with
  | zero =>
      intro J
      have hEq : Prefix.coordinateSum (fun j => (choose (0 + j) 0 : Rational) * q ^ j) J =
          Prefix.coordinateSum (fun j => q ^ (0 + j)) J := by
        apply Prefix.coordinateSum_congr_lt
        intro j _
        rw [Nat.zero_add, choose_zero_right, Nat.cast_one, _root_.one_mul]
      rw [hEq, pow_one]
      have hGeom := geom_tail_sum_le hq0 hq1 0 J
      rwa [pow_zero] at hGeom
  | succ m ih =>
      intro J
      have hTele := binom_series_telescope q m J
      have hTailNonneg : 0 ≤ (choose (m + J) (m + 1) : Rational) * q ^ J :=
        Arithmetic.mul_nonneg_direct (natCast_nonneg_rat _) (Arithmetic.pow_nonneg_direct hq0 J)
      have hStepLe : (1 - q) *
          Prefix.coordinateSum (fun j => (choose (m + 1 + j) (m + 1) : Rational) * q ^ j) J ≤
          Prefix.coordinateSum (fun j => (choose (m + j) m : Rational) * q ^ j) J := by
        rw [hTele]
        have hSub : Prefix.coordinateSum (fun j => (choose (m + j) m : Rational) * q ^ j) J -
            (Prefix.coordinateSum (fun j => (choose (m + j) m : Rational) * q ^ j) J -
              (choose (m + J) (m + 1) : Rational) * q ^ J) =
            (choose (m + J) (m + 1) : Rational) * q ^ J := by
          generalize q ^ J = qj
          ring1
        exact Arithmetic.le_of_sub_nonneg_direct (hSub.symm ▸ hTailNonneg)
      have hBound := Basic.le_trans _ _ _ hStepLe (ih J)
      have hDiv : Prefix.coordinateSum (fun j => (choose (m + 1 + j) (m + 1) : Rational) * q ^ j) J ≤
          (1 / (1 - q) ^ (m + 1)) / (1 - q) := by
        apply (Field.le_div_iff_pos h1q).mpr
        rw [_root_.mul_comm]
        exact hBound
      have hEqDiv : (1 / (1 - q) ^ (m + 1)) / (1 - q) = 1 / (1 - q) ^ (m + 2) := by
        rw [div_div_eq 1 ((1 - q) ^ (m + 1)) (1 - q) (Arithmetic.pow_pos_direct h1q (m + 1)).ne' h1q.ne',
          ← pow_succ]
      rwa [hEqDiv] at hDiv

/-- Single-term rational bound on binomial powers:
`C(m + j, m) * r^j ≤ 1 / (1 - r)^{m + 1}` for all `0 ≤ r < 1`. -/
theorem binom_term_le {r : Rational} (hr0 : 0 ≤ r) (hr1 : r < 1) (m j : Nat) :
    (choose (m + j) m : Rational) * r ^ j ≤ 1 / (1 - r) ^ (m + 1) := by
  have hAll := binom_series_sum_le hr0 hr1 m (j + 1)
  have hPrevNonneg : 0 ≤ Prefix.coordinateSum (fun i => (choose (m + i) m : Rational) * r ^ i) j :=
    Prefix.coordinateSum_nonnegative _ (fun i =>
      Arithmetic.mul_nonneg_direct (natCast_nonneg_rat _) (Arithmetic.pow_nonneg_direct hr0 i)) j
  rw [Prefix.coordinateSum_succ] at hAll
  have hLe : (choose (m + j) m : Rational) * r ^ j ≤
      Prefix.coordinateSum (fun i => (choose (m + i) m : Rational) * r ^ i) j +
        (choose (m + j) m : Rational) * r ^ j := by
    have h := Arithmetic.add_le_add_direct hPrevNonneg (Basic.le_refl ((choose (m + j) m : Rational) * r ^ j))
    rwa [_root_.zero_add] at h
  exact Basic.le_trans _ _ _ hLe hAll

/-- Purely rational tail bound for the negative-binomial series using the midpoint ratio
`r = (1 + q) / 2`: for `0 ≤ q < 1`,
`∑_{i < K} C(m + N + i, m) * q^{N + i} ≤ (1 / (1 - r)^{m + 1}) * ((q / r)^N / (1 - q / r))`. -/
theorem binom_tail_sum_le {q : Rational} (hq0 : 0 ≤ q) (hq1 : q < 1) (m N K : Nat) :
    let r := (1 + q) / 2
    Prefix.coordinateSum (fun i => (choose (m + (N + i)) m : Rational) * q ^ (N + i)) K ≤
      (1 / (1 - r) ^ (m + 1)) * ((q / r) ^ N / (1 - q / r)) := by
  intro r
  have h2Pos : (0 : Rational) < 2 := by decide +kernel
  have h1qPos : 0 < 1 + q := by
    have h := Arithmetic.add_pos_of_nonneg_of_pos_direct hq0 (show (0 : Rational) < 1 by decide +kernel)
    rwa [_root_.add_comm] at h
  have hrPos : 0 < r := Field.div_pos_direct h1qPos h2Pos
  have h1q : 0 < 1 - q := Arithmetic.sub_pos_direct hq1
  have hrLt1 : r < 1 := by
    apply (Field.div_lt_iff_pos h2Pos).mpr
    have hDiff : 1 * 2 - (1 + q) = 1 - q := by ring1
    exact Arithmetic.lt_of_sub_pos_direct (hDiff.symm ▸ h1q)
  have h1r : 0 < 1 - r := Arithmetic.sub_pos_direct hrLt1
  have hqLtr : q < r := by
    apply (Field.lt_div_iff_pos h2Pos).mpr
    have hDiff : (1 + q) - q * 2 = 1 - q := by ring1
    exact Arithmetic.lt_of_sub_pos_direct (hDiff.symm ▸ h1q)
  have hqr0 : 0 ≤ q / r := Field.div_nonneg_direct hq0 hrPos.le
  have hqr1 : q / r < 1 := by
    apply (Field.div_lt_iff_pos hrPos).mpr
    rwa [_root_.one_mul]
  have hTermLe : ∀ i : Nat, i < K →
      (choose (m + (N + i)) m : Rational) * q ^ (N + i) ≤
        (1 / (1 - r) ^ (m + 1)) * (q / r) ^ (N + i) := by
    intro i _
    have hSplit : q ^ (N + i) = r ^ (N + i) * (q / r) ^ (N + i) := by
      rw [← mul_pow_direct r (q / r) (N + i)]
      have hMul : r * (q / r) = q := by
        rw [_root_.mul_comm]
        exact div_mul_cancel_of_ne q r hrPos.ne'
      rw [hMul]
    rw [hSplit, ← _root_.mul_assoc]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct
      (binom_term_le hrPos.le hrLt1 m (N + i)) (Arithmetic.pow_nonneg_direct hqr0 (N + i))
  have hSum1 := coordSum_le_coordSum _ _ K hTermLe
  rw [← Prefix.coordinateSum_scale_left] at hSum1
  have hGeom := geom_tail_sum_le hqr0 hqr1 N K
  have hCoeffNonneg : 0 ≤ 1 / (1 - r) ^ (m + 1) :=
    Field.div_nonneg_direct (by decide +kernel) (Arithmetic.pow_pos_direct h1r (m + 1)).le
  exact Basic.le_trans _ _ _ hSum1 (Arithmetic.mul_le_mul_of_nonneg_left_direct hGeom hCoeffNonneg)

/-- Finite triangular index swap for rational double sums. -/
theorem triangle_swap_rat (f : Nat → Nat → Rational) :
    ∀ L : Nat,
      Prefix.coordinateSum (fun k => Prefix.coordinateSum (fun m => f m (k - m)) (k + 1)) L =
        Prefix.coordinateSum (fun m => Prefix.coordinateSum (fun j => f m j) (L - m)) L := by
  intro L
  induction L with
  | zero => rfl
  | succ L ih =>
      rw [Prefix.coordinateSum_succ, ih]
      have hRhs : Prefix.coordinateSum (fun m => Prefix.coordinateSum (fun j => f m j) (L + 1 - m)) (L + 1) =
          Prefix.coordinateSum (fun m => Prefix.coordinateSum (fun j => f m j) (L - m)) L +
            Prefix.coordinateSum (fun m => f m (L - m)) (L + 1) := by
        rw [Prefix.coordinateSum_succ, show L + 1 - L = 1 by omega0,
          Prefix.coordinateSum_succ, Prefix.coordinateSum_zero, _root_.zero_add]
        have hPeel : Prefix.coordinateSum (fun m => Prefix.coordinateSum (fun j => f m j) (L + 1 - m)) L =
            Prefix.coordinateSum (fun m => Prefix.coordinateSum (fun j => f m j) (L - m) + f m (L - m)) L := by
          apply Prefix.coordinateSum_congr_lt
          intro m hm
          rw [show L + 1 - m = (L - m) + 1 by omega0, Prefix.coordinateSum_succ]
        rw [hPeel, Prefix.coordinateSum_add, Prefix.coordinateSum_succ, show L - L = 0 by omega0]
        ring1
      exact hRhs.symm

/-- Exact rational binomial expansion `(x + y)^k = ∑_{m ≤ k} C(k, m) x^m y^{k - m}`. -/
theorem binom_expand_rat (x y : Rational) :
    ∀ k : Nat,
      (x + y) ^ k =
        Prefix.coordinateSum (fun m => (choose k m : Rational) * x ^ m * y ^ (k - m)) (k + 1) := by
  intro k
  induction k with
  | zero =>
      rw [pow_zero, Prefix.coordinateSum_succ, Prefix.coordinateSum_zero, Nat.sub_zero,
        choose_zero_right, Nat.cast_one, pow_zero, pow_zero]
      ring1
  | succ k ih =>
      rw [pow_succ, ih]
      have hDist : Prefix.coordinateSum (fun m => (choose k m : Rational) * x ^ m * y ^ (k - m)) (k + 1) * (x + y) =
          Prefix.coordinateSum (fun m => (choose k m : Rational) * x ^ (m + 1) * y ^ (k - m)) (k + 1) +
            Prefix.coordinateSum (fun m => (choose k m : Rational) * x ^ m * y ^ (k - m + 1)) (k + 1) := by
        rw [_root_.mul_add, _root_.mul_comm _ x, _root_.mul_comm _ y,
          Prefix.coordinateSum_scale_left x, Prefix.coordinateSum_scale_left y]
        apply congrArg₂ (· + ·)
        · apply Prefix.coordinateSum_congr_lt; intro m _
          rw [pow_succ]; generalize x ^ m = xm; generalize y ^ (k - m) = ykm; ring1
        · apply Prefix.coordinateSum_congr_lt; intro m _
          rw [pow_succ]; generalize x ^ m = xm; generalize y ^ (k - m) = ykm; ring1
      rw [hDist]
      have hSplitFront : ∀ (g : Nat → Rational) (n : Nat),
          Prefix.coordinateSum g (n + 1) = g 0 + Prefix.coordinateSum (fun i => g (i + 1)) n := by
        intro g n; induction n with
        | zero =>
            rw [Prefix.coordinateSum_succ, Prefix.coordinateSum_zero, Prefix.coordinateSum_zero]
            ring1
        | succ n ihn =>
            rw [Prefix.coordinateSum_succ g (n + 1), ihn, Prefix.coordinateSum_succ (fun i => g (i + 1)) n]
            ring1
      rw [hSplitFront (fun m => (choose (k + 1) m : Rational) * x ^ m * y ^ (k + 1 - m)) (k + 1),
        Prefix.coordinateSum_succ
          (fun i => (choose (k + 1) (i + 1) : Rational) * x ^ (i + 1) * y ^ (k + 1 - (i + 1))) k,
        hSplitFront (fun m => (choose k m : Rational) * x ^ m * y ^ (k - m + 1)) k,
        Prefix.coordinateSum_succ (fun m => (choose k m : Rational) * x ^ (m + 1) * y ^ (k - m)) k]
      have h0 : (choose (k + 1) 0 : Rational) * x ^ 0 * y ^ (k + 1 - 0) =
          (choose k 0 : Rational) * x ^ 0 * y ^ (k - 0 + 1) := by
        rw [choose_zero_right, choose_zero_right, Nat.sub_zero, Nat.sub_zero]
      have hLast : (choose (k + 1) (k + 1) : Rational) * x ^ (k + 1) * y ^ (k + 1 - (k + 1)) =
          (choose k k : Rational) * x ^ (k + 1) * y ^ (k - k) := by
        rw [choose_self, choose_self, Nat.sub_self, Nat.sub_self]
      have hMid : Prefix.coordinateSum
            (fun i => (choose (k + 1) (i + 1) : Rational) * x ^ (i + 1) * y ^ (k + 1 - (i + 1))) k =
          Prefix.coordinateSum (fun m => (choose k m : Rational) * x ^ (m + 1) * y ^ (k - m)) k +
            Prefix.coordinateSum (fun i => (choose k (i + 1) : Rational) * x ^ (i + 1) * y ^ (k - (i + 1) + 1)) k := by
        rw [← Prefix.coordinateSum_add]
        apply Prefix.coordinateSum_congr_lt
        intro i hi
        rw [choose_succ_succ, NatCast.add, show k + 1 - (i + 1) = k - i by omega0,
          show k - (i + 1) + 1 = k - i by omega0]
        generalize x ^ (i + 1) = xi
        generalize y ^ (k - i) = yki
        ring1
      rw [h0, hLast, hMid]
      ring1

/-- Telescoping geometric difference identity:
`(v - u) * ∑_{j ≤ n} u^j v^{n - j} = v^{n + 1} - u^{n + 1}`. -/
theorem telescoping_pow_sum (u v : Rational) :
    ∀ n : Nat, (v - u) * Prefix.coordinateSum (fun j => u ^ j * v ^ (n - j)) (n + 1) =
      v ^ (n + 1) - u ^ (n + 1)
  | 0 => by
      rw [Prefix.coordinateSum_succ, Prefix.coordinateSum_zero, Nat.sub_zero, pow_zero, pow_zero, pow_one, pow_one]
      ring1
  | n + 1 => by
      rw [Prefix.coordinateSum_succ, Nat.sub_self, pow_zero]
      have hShift : Prefix.coordinateSum (fun j => u ^ j * v ^ (n + 1 - j)) (n + 1) =
          v * Prefix.coordinateSum (fun j => u ^ j * v ^ (n - j)) (n + 1) := by
        rw [Prefix.coordinateSum_scale_left]
        apply Prefix.coordinateSum_congr_lt
        intro j hj
        rw [show n + 1 - j = (n - j) + 1 by omega0, pow_succ]
        ring1
      rw [hShift]
      calc (v - u) * (v * Prefix.coordinateSum (fun j => u ^ j * v ^ (n - j)) (n + 1) + u ^ (n + 1) * 1)
          = v * ((v - u) * Prefix.coordinateSum (fun j => u ^ j * v ^ (n - j)) (n + 1)) +
              (v - u) * u ^ (n + 1) := by ring1
        _ = v * (v ^ (n + 1) - u ^ (n + 1)) + (v - u) * u ^ (n + 1) := by rw [telescoping_pow_sum u v n]
        _ = v ^ (n + 2) - u ^ (n + 2) := by rw [pow_succ v (n + 1), pow_succ u (n + 1)]; ring1

/-- Exact rational binomial series coefficients for `(1 + z)^{1/2}`:
`a_0 = 1`, `a_{k+1} = a_k * (1/2 - k) / (k + 1)`. -/
@[expose] def sqrtBinomCoeff : Nat → Rational
  | 0 => 1
  | k + 1 => sqrtBinomCoeff k * ((1 / 2 - (k : Rational)) / ((k + 1 : Nat) : Rational))

/-- Every coefficient `sqrtBinomCoeff k` satisfies `(sqrtBinomCoeff k)² ≤ 1`. -/
theorem sqrtBinomCoeff_sq_le_one : ∀ k : Nat, (sqrtBinomCoeff k) ^ 2 ≤ 1
  | 0 => by change (1 : Rational) ^ 2 ≤ 1; decide +kernel
  | k + 1 => by
      change (sqrtBinomCoeff k * ((1 / 2 - (k : Rational)) / ((k + 1 : Nat) : Rational))) ^ 2 ≤ 1
      have ih := sqrtBinomCoeff_sq_le_one k
      have hK1Pos : (0 : Rational) < ((k + 1 : Nat) : Rational) := natCast_pos_direct (Nat.succ_pos k)
      have hStepSq : ((1 / 2 - (k : Rational)) / ((k + 1 : Nat) : Rational)) ^ 2 ≤ 1 := by
        have hDen2 : 0 < ((k + 1 : Nat) : Rational) ^ 2 :=
          Arithmetic.mul_pos_direct hK1Pos hK1Pos |>.trans_eq (by ring1)
        have hEq : ((1 / 2 - (k : Rational)) / ((k + 1 : Nat) : Rational)) ^ 2 =
            (1 / 2 - (k : Rational)) ^ 2 / ((k + 1 : Nat) : Rational) ^ 2 :=
          div_pow_rat (1 / 2 - (k : Rational)) ((k + 1 : Nat) : Rational) hK1Pos.ne' 2
        rw [hEq]
        apply (Field.div_le_iff_pos hDen2).mpr
        rw [_root_.one_mul, NatCast.add, Nat.cast_one]
        have hDiff : ((k : Rational) + 1) ^ 2 - (1 / 2 - (k : Rational)) ^ 2 =
            3 * (k : Rational) + 3 / 4 := by
          have h4Ne : (4 : Rational) ≠ 0 := by decide +kernel
          apply mul_right_cancel_of_ne h4Ne
          have h2 : (1 : Rational) / 2 * 2 = 1 := div_mul_cancel_of_ne 1 2 (by decide +kernel)
          have h34 : (3 : Rational) / 4 * 4 = 3 := div_mul_cancel_of_ne 3 4 h4Ne
          calc (((k : Rational) + 1) ^ 2 - (1 / 2 - (k : Rational)) ^ 2) * 4
              = 4 * ((k : Rational) + 1) ^ 2 - (1 / 2 * 2 - 2 * (k : Rational)) ^ 2 := by ring1
            _ = 4 * ((k : Rational) + 1) ^ 2 - (1 - 2 * (k : Rational)) ^ 2 := by rw [h2]
            _ = 12 * (k : Rational) + 3 := by ring1
            _ = 12 * (k : Rational) + 3 / 4 * 4 := by rw [h34]
            _ = (3 * (k : Rational) + 3 / 4) * 4 := by ring1
        apply Arithmetic.le_of_sub_nonneg_direct
        rw [hDiff]
        exact rat_add_nonneg
          (Arithmetic.mul_nonneg_direct (by decide +kernel) (natCast_le_direct (Nat.zero_le k)))
          (by decide +kernel)
      have hMul := Arithmetic.mul_le_mul_direct ih hStepSq
        (Arithmetic.sq_nonneg_direct _) (by decide +kernel)
      rw [_root_.one_mul] at hMul
      have hSq : (sqrtBinomCoeff k * ((1 / 2 - (k : Rational)) / ((k + 1 : Nat) : Rational))) ^ 2 =
          (sqrtBinomCoeff k) ^ 2 * ((1 / 2 - (k : Rational)) / ((k + 1 : Nat) : Rational)) ^ 2 := by
        ring1
      rwa [hSq]

/-- Purely algebraic Cauchy-square identity for `sqrtBinomCoeff`:
`∑_{j ≤ n} a_j a_{n - j} = 1` for `n = 0, 1` and `0` for `n ≥ 2`. -/
theorem sqrtBinomCoeff_conv (n : Nat) :
    Prefix.prefixSum (n + 1) (fun j => sqrtBinomCoeff j * sqrtBinomCoeff (n - j)) =
      if n = 0 then 1 else if n = 1 then 1 else 0 := by
  let s : Nat → Rational :=
    fun m => Prefix.prefixSum (m + 1) (fun j => sqrtBinomCoeff j * sqrtBinomCoeff (m - j))
  have hStep : ∀ m : Nat, ((m + 1 : Nat) : Rational) * s (m + 1) = (1 - (m : Rational)) * s m := by
    intro m
    have hDeriv := Prefix.convolution_derivative_identity sqrtBinomCoeff sqrtBinomCoeff m
    have hRec : ∀ j : Nat, ((j + 1 : Nat) : Rational) * sqrtBinomCoeff (j + 1) =
        (1 / 2 - (j : Rational)) * sqrtBinomCoeff j := by
      intro j
      have hPos := natCast_pos_direct (Nat.succ_pos j)
      change ((j + 1 : Nat) : Rational) *
        (sqrtBinomCoeff j * ((1 / 2 - (j : Rational)) / ((j + 1 : Nat) : Rational))) = _
      calc ((j + 1 : Nat) : Rational) *
            (sqrtBinomCoeff j * ((1 / 2 - (j : Rational)) / ((j + 1 : Nat) : Rational)))
          = sqrtBinomCoeff j *
            ((1 / 2 - (j : Rational)) / ((j + 1 : Nat) : Rational) * ((j + 1 : Nat) : Rational)) := by
              ring1
        _ = sqrtBinomCoeff j * (1 / 2 - (j : Rational)) := by
              rw [div_mul_cancel_of_ne (1 / 2 - (j : Rational)) ((j + 1 : Nat) : Rational) hPos.ne']
        _ = (1 / 2 - (j : Rational)) * sqrtBinomCoeff j := by ring1
    have hLeft : Prefix.prefixSum (m + 1)
          (fun j => ((j + 1 : Nat) : Rational) * sqrtBinomCoeff (j + 1) * sqrtBinomCoeff (m - j)) =
        Prefix.prefixSum (m + 1)
          (fun j => (1 / 2 - (j : Rational)) * (sqrtBinomCoeff j * sqrtBinomCoeff (m - j))) :=
      Prefix.prefixSum_congr (m + 1) _ _ (fun j _ => by rw [hRec j]; ring1)
    have hRight : Prefix.prefixSum (m + 1)
          (fun j => sqrtBinomCoeff j * ((m - j + 1 : Nat) : Rational) * sqrtBinomCoeff (m - j + 1)) =
        Prefix.prefixSum (m + 1)
          (fun j => (1 / 2 - ((m - j : Nat) : Rational)) * (sqrtBinomCoeff j * sqrtBinomCoeff (m - j))) :=
      Prefix.prefixSum_congr (m + 1) _ _ (fun j _ => by
        have hM : sqrtBinomCoeff j * ((m - j + 1 : Nat) : Rational) * sqrtBinomCoeff (m - j + 1) =
            sqrtBinomCoeff j * (((m - j + 1 : Nat) : Rational) * sqrtBinomCoeff (m - j + 1)) := by ring1
        rw [hM, hRec (m - j)]; ring1)
    change ((m + 1 : Nat) : Rational) *
      Prefix.prefixSum (m + 2) (fun j => sqrtBinomCoeff j * sqrtBinomCoeff (m + 1 - j)) =
      (1 - (m : Rational)) * s m
    rw [hDeriv, hLeft, hRight, ← Prefix.prefixSum_add]
    have hComb : Prefix.prefixSum (m + 1)
          (fun j => (1 / 2 - (j : Rational)) * (sqrtBinomCoeff j * sqrtBinomCoeff (m - j)) +
            (1 / 2 - ((m - j : Nat) : Rational)) * (sqrtBinomCoeff j * sqrtBinomCoeff (m - j))) =
        Prefix.prefixSum (m + 1)
          (fun j => (1 - (m : Rational)) * (sqrtBinomCoeff j * sqrtBinomCoeff (m - j))) := by
      apply Prefix.prefixSum_congr
      intro j hj
      have hjm : j ≤ m := Nat.le_of_lt_succ hj
      have hAdd : (j : Rational) + ((m - j : Nat) : Rational) = (m : Rational) := by
        rw [← NatCast.add, Nat.add_sub_of_le hjm]
      have hHalf : (1 : Rational) / 2 + 1 / 2 = 1 := by decide +kernel
      calc (1 / 2 - (j : Rational)) * (sqrtBinomCoeff j * sqrtBinomCoeff (m - j)) +
            (1 / 2 - ((m - j : Nat) : Rational)) * (sqrtBinomCoeff j * sqrtBinomCoeff (m - j))
          = ((1 / 2 + 1 / 2) - ((j : Rational) + ((m - j : Nat) : Rational))) *
              (sqrtBinomCoeff j * sqrtBinomCoeff (m - j)) := by ring1
        _ = (1 - (m : Rational)) * (sqrtBinomCoeff j * sqrtBinomCoeff (m - j)) := by rw [hHalf, hAdd]
    rw [hComb, Prefix.prefixSum_mul_left]
  have hs0 : s 0 = 1 := by change 1 * 1 + 0 = 1; ring1
  have hs1 : s 1 = 1 := by
    have h0 := hStep 0
    rw [hs0, Nat.cast_zero, Nat.cast_one] at h0
    have ha : (1 : Rational) * s 1 = s 1 := by ring1
    have hb : (1 - (0 : Rational)) * 1 = 1 := by ring1
    rwa [ha, hb] at h0
  have hsGe2 : ∀ k : Nat, s (k + 2) = 0 := by
    intro k
    induction k with
    | zero =>
        have h1 := hStep 1
        rw [hs1, Nat.cast_one] at h1
        have hR : (1 - (1 : Rational)) * 1 = 0 := by ring1
        rw [hR] at h1
        have h2Ne : ((2 : Nat) : Rational) ≠ 0 := (natCast_pos_direct (by omega0)).ne'
        apply mul_right_cancel_of_ne h2Ne
        calc s 2 * ((2 : Nat) : Rational) = ((2 : Nat) : Rational) * s 2 := by ring1
          _ = 0 := h1
          _ = 0 * ((2 : Nat) : Rational) := by ring1
    | succ m ih =>
        have hM := hStep (m + 2)
        rw [ih] at hM
        have hR : (1 - ((m + 2 : Nat) : Rational)) * 0 = 0 := by ring1
        rw [hR] at hM
        have hPos := (natCast_pos_direct (Nat.succ_pos (m + 2))).ne'
        apply mul_right_cancel_of_ne hPos
        calc s (m + 3) * ((m + 3 : Nat) : Rational) = ((m + 3 : Nat) : Rational) * s (m + 3) := by ring1
          _ = 0 := hM
          _ = 0 * ((m + 3 : Nat) : Rational) := by ring1
  change s n = _
  match n with
  | 0 => exact hs0
  | 1 => exact hs1
  | k + 2 => exact hsGe2 k

end

end Purelib.Calculus.Analytic.Majorant
