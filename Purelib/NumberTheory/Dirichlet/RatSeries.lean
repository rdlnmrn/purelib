module

public import Purelib.Algebra.Box
public import Purelib.Algebra.FiniteSum.Prefix
public import Purelib.Calculus.Analytic.RatElement
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.NumberTheory.Dirichlet.Character
public import Purelib.NumberTheory.Dirichlet.EulerBox
import Purelib.Algebra.Group.Negation
import Purelib.Algebra.NatCast
import Purelib.Calculus.Analytic.Majorant
import Purelib.Data.Gaussian.Norm.SharpTriangle
import Purelib.Data.List.Filter
import Purelib.Data.List.Membership
import Purelib.Data.List.Range.Nodup
import Purelib.Data.Nat.Choose
import Purelib.Data.Nat.Divisibility
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Multiplication
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.NumberTheory.Prime.Basic
import Purelib.NumberTheory.Prime.Factor
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Exact rational Dirichlet series, Abel summation, Box Euler products, and Tier 1 analytic seeds

Tier 1 purely rational / Gaussian-rational development (zero `ComplexVal`, zero `CCL`,
zero `Approximation.*`, zero quotients, zero axioms):

- Exact rational partial sums `zetaPartial`, `dirichletLPartial`, `dirichletLPartialG`, and
  `etaPartial` (with the exact doubling law `etaPartial (2 * N) k = zetaPartial (2 * N) k -
  (2 / 2^k) * zetaPartial N k`).
- Exact telescoping rational tail bounds `≤ 1 / ((k - 1) * M^(k - 1))` for all `k ≥ 2`, plus
  purely rational non-vanishing certificates `1 / 4 ≤ dirichletLPartial χ N k` and
  `(1 / 4)^2 ≤ normSq (dirichletLPartialG χ N k)` for all `k ≥ 2`, `N ≥ 1`.
- Exact algebraic Abel summation by parts (`abel_summation`) over any `[CommRing R]`, yielding
  sharp rational tail bounds `≤ q / (M + 1)^k` for every non-principal `DirichletChar` at all
  `k : Nat` (including `k = 1`, e.g. Leibniz `L(1, χ₄)`) and `≤ 1 / (M + 1)^k` for `etaPartial`.
- Exact Box-Arithmetic finite Euler product theorem: exact `{0, 1}` characterization of
  `eulerBoxTrunc P K`, finite annihilation `eulerProdAnti_mul_eulerProdGeom`, and the
  quantitative rational Euler product error bound `≤ 1 / ((k - 1) * P^(k - 1))` for `P < 2^(K + 1)`.
- Exact Tier 1 `RatAnalyticElement` seeds `expRat` (`exp(z) = ∑ z^k / k!`) and `twoAtanhRat`
  (`2 atanh(z) = ∑_{odd k} 2 z^k / k`) together with the exact rational Cayley logarithm argument
  `natLogArg n = (n - 1) / (n + 1)` for the positive-integer logarithm.
-/

namespace Purelib.NumberTheory.Dirichlet

open Purelib.Algebra
open Purelib.Algebra.FiniteSum
open Purelib.Calculus.Analytic
open Purelib.Calculus.Analytic.Majorant
open Purelib.Data.Gaussian.Basic (Canonical ext)
open Purelib.Data.Gaussian.Norm.Basic
  (normSq normSq_eq_canonical normSq_nonneg normSq_zero normSq_one normSq_neg normSq_mul)
open Purelib.Data.Gaussian.Norm.SharpTriangle
  (normSq_add_le_sq normSq_sub_le_sq normSq_sub_ge_sq normSq_mul_le_sq normSq_prefixSum_le_sq)
open Purelib.Data.Nat
open Purelib.Data.Nat.Choose.Pascal (choose choose_zero_right choose_self choose_succ_succ)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct natCast_le_direct)
open Purelib.Data.Rat.Fraction.Field
  (div_mul_cancel_of_ne mul_right_cancel_of_ne mul_pow_direct inv_mul_cancel)
open Purelib.Data.Rat.Fraction.Order

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

/-! ### Elementary rational, Gaussian, and prefix-sum helpers -/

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

private theorem rat_add_nonneg {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := Arithmetic.add_le_add_direct ha hb
  rwa [_root_.add_zero] at h

private theorem natCast_rat_pos {n : Nat} (hn : 1 ≤ n) : (0 : Rational) < ((n : Nat) : Rational) :=
  natCast_pos_direct (by omega0)

private theorem natCast_rat_nonneg (n : Nat) : (0 : Rational) ≤ ((n : Nat) : Rational) := by
  have h := natCast_le_direct (Nat.zero_le n)
  rwa [Nat.cast_zero] at h

private theorem rat_pow_pos {a : Rational} (ha : 0 < a) (k : Nat) : 0 < a ^ k :=
  Arithmetic.pow_pos_direct ha k

private theorem one_pow_rat : ∀ k : Nat, ((1 : Nat) : Rational) ^ k = 1
  | 0 => rfl
  | k + 1 => by rw [pow_succ, one_pow_rat k]; ring1

private theorem natCast_pow_rat (a : Nat) :
    ∀ k : Nat, ((a ^ k : Nat) : Rational) = ((a : Nat) : Rational) ^ k
  | 0 => rfl
  | k + 1 => by rw [Nat.pow_succ, pow_succ, NatCast.mul, natCast_pow_rat a k]

private theorem two_pow_ge_two {k : Nat} (hk : 1 ≤ k) : 2 ≤ 2 ^ k := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction s with
  | zero => decide +kernel
  | succ t ih =>
      have hP : 2 ^ (1 + (t + 1)) = 2 ^ (1 + t) * 2 := rfl
      rw [hP]
      exact Nat.le_trans (ih (Nat.le_add_right 1 t)) (Nat.le_mul_of_pos_right _ (by decide : 0 < 2))

private theorem two_pow_ge_four {k : Nat} (hk : 2 ≤ k) : 4 ≤ 2 ^ k := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction s with
  | zero => decide +kernel
  | succ t ih =>
      have hP : 2 ^ (2 + (t + 1)) = 2 ^ (2 + t) * 2 := rfl
      rw [hP]
      exact Nat.le_trans (ih (Nat.le_add_right 2 t)) (Nat.le_mul_of_pos_right _ (by decide : 0 < 2))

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
  · change a + b = a + b; rfl
  · change (0 : Rational) + 0 = 0; ring1

private theorem prefixSum_add_gen {R : Type*} [CommRing R] (f g : Nat → R) :
    ∀ n : Nat, Prefix.prefixSum n (fun j => f j + g j) =
      Prefix.prefixSum n f + Prefix.prefixSum n g
  | 0 => by rw [Prefix.prefixSum_zero, Prefix.prefixSum_zero, Prefix.prefixSum_zero, _root_.add_zero]
  | n + 1 => by
      rw [Prefix.prefixSum_succ_last, Prefix.prefixSum_succ_last, Prefix.prefixSum_succ_last,
        prefixSum_add_gen f g n]
      ring1

private theorem prefixSum_sub_gen {R : Type*} [CommRing R] (f g : Nat → R) :
    ∀ n : Nat, Prefix.prefixSum n (fun j => f j - g j) =
      Prefix.prefixSum n f - Prefix.prefixSum n g
  | 0 => by
      rw [Prefix.prefixSum_zero, Prefix.prefixSum_zero, Prefix.prefixSum_zero]
      ring1
  | n + 1 => by
      rw [Prefix.prefixSum_succ_last, Prefix.prefixSum_succ_last, Prefix.prefixSum_succ_last,
        prefixSum_sub_gen f g n]
      ring1

private theorem prefixSum_scale_gen {R : Type*} [CommRing R] (c : R) (f : Nat → R) :
    ∀ n : Nat, Prefix.prefixSum n (fun j => c * f j) = c * Prefix.prefixSum n f
  | 0 => by rw [Prefix.prefixSum_zero, Prefix.prefixSum_zero, MulZeroClass.mul_zero]
  | n + 1 => by
      rw [Prefix.prefixSum_succ_last, Prefix.prefixSum_succ_last, prefixSum_scale_gen c f n,
        _root_.mul_add]

private theorem prefixSum_append_gen {R : Type*} [CommRing R] (f : Nat → R) (m : Nat) :
    ∀ k : Nat, Prefix.prefixSum (m + k) f =
      Prefix.prefixSum m f + Prefix.prefixSum k (fun j => f (m + j))
  | 0 => by rw [Nat.add_zero, Prefix.prefixSum_zero, _root_.add_zero]
  | k + 1 => by
      rw [← Nat.add_assoc, Prefix.prefixSum_succ_last, Prefix.prefixSum_succ_last,
        prefixSum_append_gen f m k, _root_.add_assoc]

private theorem prefixSum_telescope_gen {R : Type*} [CommRing R] (g : Nat → R) :
    ∀ n : Nat, Prefix.prefixSum n (fun j => g j - g (j + 1)) = g 0 - g n
  | 0 => by rw [Prefix.prefixSum_zero]; ring1
  | n + 1 => by
      rw [Prefix.prefixSum_succ_last, prefixSum_telescope_gen g n]
      ring1

private theorem prefixSum_le_prefixSum_rat (f g : Nat → Rational) :
    ∀ n : Nat, (∀ j, j < n → f j ≤ g j) →
      Prefix.prefixSum n f ≤ Prefix.prefixSum n g
  | 0, _ => Basic.le_refl 0
  | n + 1, h => by
      rw [Prefix.prefixSum_succ_last, Prefix.prefixSum_succ_last]
      exact Arithmetic.add_le_add_direct
        (prefixSum_le_prefixSum_rat f g n (fun j hj => h j (by omega0)))
        (h n (by omega0))

private theorem prefixSum_nonneg_rat (f : Nat → Rational) :
    ∀ n : Nat, (∀ j, j < n → 0 ≤ f j) → 0 ≤ Prefix.prefixSum n f
  | 0, _ => Basic.le_refl 0
  | n + 1, h => by
      rw [Prefix.prefixSum_succ_last]
      exact rat_add_nonneg (prefixSum_nonneg_rat f n (fun j hj => h j (by omega0))) (h n (by omega0))

private theorem prefixSum_eq_sum_canonical (f : Nat → Canonical) :
    ∀ n : Nat, Prefix.prefixSum n f = Prefix.sum f n
  | 0 => rfl
  | n + 1 => by
      rw [Prefix.prefixSum_succ_last, Prefix.sum_succ, prefixSum_eq_sum_canonical f n]

private theorem prefixSum_eq_coordSum_rat (f : Nat → Rational) :
    ∀ n : Nat, Prefix.prefixSum n f = Prefix.coordinateSum f n
  | 0 => rfl
  | n + 1 => by
      rw [Prefix.prefixSum_succ_last, Prefix.coordinateSum_succ, prefixSum_eq_coordSum_rat f n]

private theorem neg_one_pow_two_mul : ∀ m : Nat, (-1 : Rational) ^ (2 * m) = 1
  | 0 => rfl
  | r + 1 => by
      have hR : 2 * (r + 1) = (2 * r + 1) + 1 := by omega0
      rw [hR, pow_succ, pow_succ, neg_one_pow_two_mul r]; ring1

private theorem normSq_prefixSum_gen (f : Nat → Canonical) (r : Nat → Rational) (n : Nat)
    (hr : ∀ j, j < n → 0 ≤ r j)
    (hBound : ∀ j, j < n → normSq (f j) ≤ (r j) ^ 2) :
    normSq (Prefix.prefixSum n f) ≤ (Prefix.prefixSum n r) ^ 2 := by
  rw [prefixSum_eq_sum_canonical, prefixSum_eq_coordSum_rat]
  exact (normSq_prefixSum_le_sq f r n (fun j hj => ⟨hr j hj, hBound j hj⟩)).2

private theorem abs_rat_mul_le {x y B : Rational} (hxL : -1 ≤ x) (hxU : x ≤ 1) (hy : 0 ≤ y)
    (hyB : y ≤ B) : -B ≤ x * y ∧ x * y ≤ B := by
  have hLo : -y ≤ x * y := by
    have h := Arithmetic.mul_le_mul_of_nonneg_right_direct hxL hy
    have hEq : (-1 : Rational) * y = -y := by ring1
    rwa [hEq] at h
  have hHi : x * y ≤ y := by
    have h := Arithmetic.mul_le_mul_of_nonneg_right_direct hxU hy
    rwa [_root_.one_mul] at h
  exact ⟨Basic.le_trans _ _ _ (Arithmetic.neg_le_neg_direct hyB) hLo, Basic.le_trans _ _ _ hHi hyB⟩

private theorem rat_sub_nonneg_of_le {a b : Rational} (h : a ≤ b) : 0 ≤ b - a :=
  Arithmetic.sub_nonneg_direct h

/-! ### Exact rational Dirichlet partial sums and doubling law -/

/-- Exact rational partial sum `∑_{n=1}^N 1 / n^k` of the Riemann zeta function. -/
@[expose] public def zetaPartial (N k : Nat) : Rational :=
  Prefix.prefixSum N (fun j => 1 / ((j + 1 : Nat) : Rational) ^ k)

/-- Exact rational partial sum `∑_{n=1}^N χ(n) / n^k` of a rational Dirichlet `L`-series. -/
@[expose] public def dirichletLPartial {q : Nat} (χ : DirichletChar q Rational) (N k : Nat) :
    Rational :=
  Prefix.prefixSum N (fun j => χ.val (j + 1) / ((j + 1 : Nat) : Rational) ^ k)

/-- Exact Gaussian-rational partial sum `∑_{n=1}^N χ(n) / n^k ∈ ℚ(i)` of a Dirichlet `L`-series. -/
@[expose] public def dirichletLPartialG {q : Nat} (χ : DirichletChar q Canonical) (N k : Nat) :
    Canonical :=
  Prefix.prefixSum N (fun j => χ.val (j + 1) * ⟨1 / ((j + 1 : Nat) : Rational) ^ k, 0⟩)

/-- Exact rational partial sum `∑_{n=1}^N (-1)^(n - 1) / n^k` of the alternating Dirichlet eta
series. -/
@[expose] public def etaPartial (N k : Nat) : Rational :=
  Prefix.prefixSum N (fun j => (-1 : Rational) ^ j / ((j + 1 : Nat) : Rational) ^ k)

/-- `zetaPartial` is literally `dirichletLPartial` for the trivial character modulo `1`. -/
public theorem zetaPartial_eq_dirichletLPartial_trivial (N k : Nat) :
    zetaPartial N k = dirichletLPartial (DirichletChar.trivial (R := Rational)) N k := by
  unfold zetaPartial dirichletLPartial
  apply Prefix.prefixSum_congr
  intro j _
  rw [DirichletChar.trivial_val]

/-- `zetaPartial N k` is monotone non-decreasing in `N`. -/
public theorem zetaPartial_mono {M N : Nat} (hMN : M ≤ N) (k : Nat) :
    zetaPartial M k ≤ zetaPartial N k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMN
  unfold zetaPartial
  rw [prefixSum_append_gen]
  have hTail : 0 ≤ Prefix.prefixSum d (fun j => 1 / ((M + j + 1 : Nat) : Rational) ^ k) :=
    prefixSum_nonneg_rat _ d (fun j _ =>
      Field.div_nonneg_direct (by decide +kernel) (rat_pow_pos (natCast_rat_pos (by omega0)) k).le)
  have hAdd := Arithmetic.add_le_add_direct (Basic.le_refl (Prefix.prefixSum M
    (fun j => 1 / ((j + 1 : Nat) : Rational) ^ k))) hTail
  rwa [_root_.add_zero] at hAdd

/-- **Exact rational eta-zeta doubling identity**:
`η_{2N}(k) = ζ_{2N}(k) - (2 / 2^k) * ζ_N(k)`. -/
public theorem etaPartial_doubling (N k : Nat) :
    etaPartial (2 * N) k =
      zetaPartial (2 * N) k - (2 / (2 : Rational) ^ k) * zetaPartial N k := by
  induction N with
  | zero =>
      unfold etaPartial zetaPartial
      rw [Nat.mul_zero, Prefix.prefixSum_zero, Prefix.prefixSum_zero, MulZeroClass.mul_zero]
      ring1
  | succ m ih =>
      have hStep : 2 * (m + 1) = (2 * m + 1) + 1 := by omega0
      unfold etaPartial zetaPartial at ih ⊢
      rw [hStep, Prefix.prefixSum_succ_last (2 * m + 1), Prefix.prefixSum_succ_last (2 * m),
        Prefix.prefixSum_succ_last (2 * m + 1), Prefix.prefixSum_succ_last (2 * m),
        Prefix.prefixSum_succ_last m]
      have h2m : (-1 : Rational) ^ (2 * m) = 1 := neg_one_pow_two_mul m
      have h2m1 : (-1 : Rational) ^ (2 * m + 1) = -1 := by
        rw [pow_succ, h2m]; ring1
      rw [h2m, h2m1, _root_.mul_add]
      have hTwo : ((2 * m + 1 + 1 : Nat) : Rational) = 2 * ((m + 1 : Nat) : Rational) := by
        have hNat : 2 * m + 1 + 1 = 2 * (m + 1) := by omega0
        rw [hNat, NatCast.mul]; rfl
      have hPow : ((2 * m + 1 + 1 : Nat) : Rational) ^ k =
          (2 : Rational) ^ k * ((m + 1 : Nat) : Rational) ^ k := by
        rw [hTwo]
        exact mul_pow_direct 2 ((m + 1 : Nat) : Rational) k
      have h2kNZ : (2 : Rational) ^ k ≠ 0 := (rat_pow_pos (by decide +kernel) k).ne'
      have hm1kNZ : ((m + 1 : Nat) : Rational) ^ k ≠ 0 :=
        (rat_pow_pos (natCast_rat_pos (by omega0)) k).ne'
      have hTerm : (2 / (2 : Rational) ^ k) * (1 / ((m + 1 : Nat) : Rational) ^ k) =
          2 / ((2 * m + 1 + 1 : Nat) : Rational) ^ k := by
        rw [hPow]
        have hProdNZ : (2 : Rational) ^ k * ((m + 1 : Nat) : Rational) ^ k ≠ 0 :=
          (Arithmetic.mul_pos_direct (rat_pow_pos (by decide +kernel) k)
            (rat_pow_pos (natCast_rat_pos (by omega0)) k)).ne'
        apply mul_right_cancel_of_ne hProdNZ
        rw [div_mul_cancel_of_ne 2 _ hProdNZ]
        calc
          (2 / (2 : Rational) ^ k) * (1 / ((m + 1 : Nat) : Rational) ^ k) *
              ((2 : Rational) ^ k * ((m + 1 : Nat) : Rational) ^ k) =
            (2 / (2 : Rational) ^ k * (2 : Rational) ^ k) *
              (1 / ((m + 1 : Nat) : Rational) ^ k * ((m + 1 : Nat) : Rational) ^ k) := by ring1
          _ = 2 * 1 := by
              rw [div_mul_cancel_of_ne 2 _ h2kNZ, div_mul_cancel_of_ne 1 _ hm1kNZ]
          _ = 2 := by ring1
      have hNegDiv : (-1 : Rational) / ((2 * m + 1 + 1 : Nat) : Rational) ^ k =
          1 / ((2 * m + 1 + 1 : Nat) : Rational) ^ k -
            2 / ((2 * m + 1 + 1 : Nat) : Rational) ^ k := by
        have hDenNZ : ((2 * m + 1 + 1 : Nat) : Rational) ^ k ≠ 0 :=
          (rat_pow_pos (natCast_rat_pos (by omega0)) k).ne'
        apply mul_right_cancel_of_ne hDenNZ
        rw [div_mul_cancel_of_ne (-1) _ hDenNZ, _root_.sub_mul,
          div_mul_cancel_of_ne 1 _ hDenNZ, div_mul_cancel_of_ne 2 _ hDenNZ]
        ring1
      rw [hTerm, hNegDiv, ih]
      ring1

/-! ### Exact rational telescoping tail bounds & purely rational non-vanishing (`k ≥ 2`) -/

private theorem nat_pow_succ_ge (m : Nat) : ∀ r : Nat, 1 ≤ r →
    m ^ r + r * m ^ (r - 1) ≤ (m + 1) ^ r
  | 0, hr => by omega0
  | 1, _ => by
      change 1 * m + 1 * 1 ≤ 1 * (m + 1)
      rw [Nat.one_mul, Nat.one_mul, Nat.one_mul]
  | r + 2, _ => by
      have ih := nat_pow_succ_ge m (r + 1) (by omega0)
      have hSub1 : r + 1 - 1 = r := by omega0
      have hSub2 : r + 2 - 1 = r + 1 := by omega0
      rw [hSub1] at ih
      rw [hSub2]
      have hPow : (m + 1) ^ (r + 2) = (m + 1) ^ (r + 1) * (m + 1) := rfl
      have hMul := Nat.mul_le_mul_right (m + 1) ih
      have hLHS : (m ^ (r + 1) + (r + 1) * m ^ r) * (m + 1) =
          m ^ (r + 2) + (r + 2) * m ^ (r + 1) + (r + 1) * m ^ r := by
        have h1 : m ^ (r + 2) = m ^ (r + 1) * m := rfl
        have h2 : m ^ (r + 1) = m ^ r * m := rfl
        rw [h1, h2]; ring1
      omega0

/-- **Exact telescoping inequality for `1 / (m + 1)^k`**: for every `m ≥ 1` and `k ≥ 2`,
`1 / (m + 1)^k ≤ 1 / ((k - 1) * m^(k - 1)) - 1 / ((k - 1) * (m + 1)^(k - 1))`. -/
public theorem inv_pow_le_telescope {m k : Nat} (hm : 1 ≤ m) (hk : 2 ≤ k) :
    1 / ((m + 1 : Nat) : Rational) ^ k ≤
      1 / (((k - 1 : Nat) : Rational) * ((m : Nat) : Rational) ^ (k - 1)) -
        1 / (((k - 1 : Nat) : Rational) * ((m + 1 : Nat) : Rational) ^ (k - 1)) := by
  set r := k - 1
  have hr1 : 1 ≤ r := by omega0
  have hkEq : k = r + 1 := by omega0
  rw [hkEq]
  have hrPos : (0 : Rational) < ((r : Nat) : Rational) := natCast_rat_pos hr1
  have hmPos : (0 : Rational) < ((m : Nat) : Rational) := natCast_rat_pos hm
  have hm1Pos : (0 : Rational) < ((m + 1 : Nat) : Rational) := natCast_rat_pos (by omega0)
  have hmrPos : (0 : Rational) < ((m : Nat) : Rational) ^ r := rat_pow_pos hmPos r
  have hm1rPos : (0 : Rational) < ((m + 1 : Nat) : Rational) ^ r := rat_pow_pos hm1Pos r
  have hm1r1Pos : (0 : Rational) < ((m + 1 : Nat) : Rational) ^ (r + 1) := rat_pow_pos hm1Pos (r + 1)
  have hDen1Pos : (0 : Rational) < ((r : Nat) : Rational) * ((m : Nat) : Rational) ^ r :=
    Arithmetic.mul_pos_direct hrPos hmrPos
  have hDen2Pos : (0 : Rational) < ((r : Nat) : Rational) * ((m + 1 : Nat) : Rational) ^ r :=
    Arithmetic.mul_pos_direct hrPos hm1rPos
  have hProdPos : (0 : Rational) <
      ((r : Nat) : Rational) * ((m : Nat) : Rational) ^ r * ((m + 1 : Nat) : Rational) ^ (r + 1) :=
    Arithmetic.mul_pos_direct hDen1Pos hm1r1Pos
  apply Arithmetic.le_of_mul_le_mul_right_direct _ hProdPos
  have hLHS :
      (1 / ((m + 1 : Nat) : Rational) ^ (r + 1)) *
        (((r : Nat) : Rational) * ((m : Nat) : Rational) ^ r * ((m + 1 : Nat) : Rational) ^ (r + 1)) =
      ((r : Nat) : Rational) * ((m : Nat) : Rational) ^ r := by
    calc
      (1 / ((m + 1 : Nat) : Rational) ^ (r + 1)) *
          (((r : Nat) : Rational) * ((m : Nat) : Rational) ^ r * ((m + 1 : Nat) : Rational) ^ (r + 1)) =
        (1 / ((m + 1 : Nat) : Rational) ^ (r + 1) * ((m + 1 : Nat) : Rational) ^ (r + 1)) *
          (((r : Nat) : Rational) * ((m : Nat) : Rational) ^ r) := by ring1
      _ = ((r : Nat) : Rational) * ((m : Nat) : Rational) ^ r := by
          rw [div_mul_cancel_of_ne 1 _ hm1r1Pos.ne']; ring1
  have hRHS :
      (1 / (((r : Nat) : Rational) * ((m : Nat) : Rational) ^ r) -
        1 / (((r : Nat) : Rational) * ((m + 1 : Nat) : Rational) ^ r)) *
        (((r : Nat) : Rational) * ((m : Nat) : Rational) ^ r * ((m + 1 : Nat) : Rational) ^ (r + 1)) =
      ((m + 1 : Nat) : Rational) ^ (r + 1) -
        ((m : Nat) : Rational) ^ r * ((m + 1 : Nat) : Rational) := by
    rw [_root_.sub_mul]
    have hA :
        (1 / (((r : Nat) : Rational) * ((m : Nat) : Rational) ^ r)) *
          (((r : Nat) : Rational) * ((m : Nat) : Rational) ^ r * ((m + 1 : Nat) : Rational) ^ (r + 1)) =
        ((m + 1 : Nat) : Rational) ^ (r + 1) := by
      calc
        _ = (1 / (((r : Nat) : Rational) * ((m : Nat) : Rational) ^ r) *
              (((r : Nat) : Rational) * ((m : Nat) : Rational) ^ r)) *
              ((m + 1 : Nat) : Rational) ^ (r + 1) := by ring1
        _ = ((m + 1 : Nat) : Rational) ^ (r + 1) := by
            rw [div_mul_cancel_of_ne 1 _ hDen1Pos.ne']; ring1
    have hB :
        (1 / (((r : Nat) : Rational) * ((m + 1 : Nat) : Rational) ^ r)) *
          (((r : Nat) : Rational) * ((m : Nat) : Rational) ^ r * ((m + 1 : Nat) : Rational) ^ (r + 1)) =
        ((m : Nat) : Rational) ^ r * ((m + 1 : Nat) : Rational) := by
      rw [pow_succ ((m + 1 : Nat) : Rational) r]
      calc
        _ = (1 / (((r : Nat) : Rational) * ((m + 1 : Nat) : Rational) ^ r) *
              (((r : Nat) : Rational) * ((m + 1 : Nat) : Rational) ^ r)) *
              (((m : Nat) : Rational) ^ r * ((m + 1 : Nat) : Rational)) := by ring1
        _ = ((m : Nat) : Rational) ^ r * ((m + 1 : Nat) : Rational) := by
            rw [div_mul_cancel_of_ne 1 _ hDen2Pos.ne']; ring1
    rw [hA, hB]
  rw [hLHS, hRHS]
  have hNatIneq : r * m ^ r + m ^ r * (m + 1) ≤ (m + 1) ^ (r + 1) := by
    have hGe := nat_pow_succ_ge m r hr1
    have hMul := Nat.mul_le_mul_right (m + 1) hGe
    have hPow : (m + 1) ^ (r + 1) = (m + 1) ^ r * (m + 1) := rfl
    have hMr : m ^ r = m ^ (r - 1) * m := by
      obtain ⟨r', hr'⟩ := Nat.exists_eq_add_of_le hr1
      have hEq : r = r' + 1 := by omega0
      rw [hEq]; rfl
    have hStep : r * m ^ r + m ^ r * (m + 1) ≤ (m ^ r + r * m ^ (r - 1)) * (m + 1) := by
      rw [Multiplication.right_distrib, Nat.mul_add (r * m ^ (r - 1)) m 1, Nat.mul_one]
      have hEq : r * m ^ (r - 1) * m = r * m ^ r := by rw [hMr]; ring1
      omega0
    omega0
  have hRatIneq := natCast_le_direct hNatIneq
  rw [NatCast.add, NatCast.mul, NatCast.mul, natCast_pow_rat m r, natCast_pow_rat (m + 1) (r + 1)] at hRatIneq
  have hSub := Arithmetic.sub_le_sub_right_direct hRatIneq
    (((m : Nat) : Rational) ^ r * ((m + 1 : Nat) : Rational))
  have hCancel :
      ((r : Nat) : Rational) * ((m : Nat) : Rational) ^ r +
        ((m : Nat) : Rational) ^ r * ((m + 1 : Nat) : Rational) -
        ((m : Nat) : Rational) ^ r * ((m + 1 : Nat) : Rational) =
      ((r : Nat) : Rational) * ((m : Nat) : Rational) ^ r := by ring1
  rwa [hCancel] at hSub

/-- **Exact rational tail bound for `zetaPartial`** at every `k ≥ 2` and `1 ≤ M ≤ N`:
`0 ≤ ζ_N(k) - ζ_M(k) ≤ 1 / ((k - 1) * M^(k - 1))`. -/
public theorem zetaPartial_sub_le {M N k : Nat} (hM : 1 ≤ M) (hMN : M ≤ N) (hk : 2 ≤ k) :
    0 ≤ zetaPartial N k - zetaPartial M k ∧
      zetaPartial N k - zetaPartial M k ≤
        1 / (((k - 1 : Nat) : Rational) * ((M : Nat) : Rational) ^ (k - 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMN
  unfold zetaPartial
  rw [prefixSum_append_gen]
  have hDiff :
      Prefix.prefixSum M (fun j => 1 / ((j + 1 : Nat) : Rational) ^ k) +
        Prefix.prefixSum d (fun j => 1 / ((M + j + 1 : Nat) : Rational) ^ k) -
        Prefix.prefixSum M (fun j => 1 / ((j + 1 : Nat) : Rational) ^ k) =
      Prefix.prefixSum d (fun j => 1 / ((M + j + 1 : Nat) : Rational) ^ k) := by ring1
  rw [hDiff]
  refine ⟨prefixSum_nonneg_rat _ d (fun j _ =>
    Field.div_nonneg_direct (by decide +kernel) (rat_pow_pos (natCast_rat_pos (by omega0)) k).le), ?_⟩
  let g : Nat → Rational := fun j =>
    1 / (((k - 1 : Nat) : Rational) * ((M + j : Nat) : Rational) ^ (k - 1))
  have hStep : Prefix.prefixSum d (fun j => 1 / ((M + j + 1 : Nat) : Rational) ^ k) ≤
      Prefix.prefixSum d (fun j => g j - g (j + 1)) := by
    apply prefixSum_le_prefixSum_rat
    intro j _
    exact inv_pow_le_telescope (m := M + j) (k := k) (by omega0) hk
  rw [prefixSum_telescope_gen g d] at hStep
  have hgNonneg : 0 ≤ g d :=
    Field.div_nonneg_direct (by decide +kernel)
      (Arithmetic.mul_pos_direct (natCast_rat_pos (by omega0))
        (rat_pow_pos (natCast_rat_pos (by omega0)) (k - 1))).le
  have hDrop : g 0 - g d ≤ g 0 := by
    have h := Arithmetic.sub_le_sub_left_direct hgNonneg (g 0)
    have hZ : g 0 - 0 = g 0 := by ring1
    rwa [hZ] at h
  have hG0 : g 0 = 1 / (((k - 1 : Nat) : Rational) * ((M : Nat) : Rational) ^ (k - 1)) := by
    change 1 / (((k - 1 : Nat) : Rational) * ((M + 0 : Nat) : Rational) ^ (k - 1)) = _
    rw [Nat.add_zero]
  exact Basic.le_trans _ _ _ hStep (hG0 ▸ hDrop)

/-! ### Automatic unit-circle bounds for every `DirichletChar` over `ℚ` and `ℚ(i)` -/

private theorem rat_pow_lt_one_of_lt_one {x : Rational} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∀ {k : Nat}, 1 ≤ k → x ^ k < 1
  | 0, hk => absurd hk (by omega0)
  | 1, _ => by rwa [pow_one]
  | k + 2, _ => by
      have ih := rat_pow_lt_one_of_lt_one hx0 hx1 (k := k + 1) (by omega0)
      rw [pow_succ]
      have hM : x ^ (k + 1) * x ≤ 1 * x :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct ih.le hx0
      rw [_root_.one_mul] at hM
      exact hM.trans_lt hx1

private theorem rat_one_lt_pow_of_one_lt {x : Rational} (hx1 : 1 < x) :
    ∀ {k : Nat}, 1 ≤ k → 1 < x ^ k
  | 0, hk => absurd hk (by omega0)
  | 1, _ => by rwa [pow_one]
  | k + 2, _ => by
      have ih := rat_one_lt_pow_of_one_lt hx1 (k := k + 1) (by omega0)
      rw [pow_succ]
      have hM : 1 * x ≤ x ^ (k + 1) * x :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct ih.le
          ((by decide +kernel : (0 : Rational) ≤ 1).trans hx1.le)
      rw [_root_.one_mul] at hM
      exact hx1.trans_le hM

private theorem rat_eq_one_of_pow_eq_one {x : Rational} (hx0 : 0 ≤ x) {k : Nat} (hk : 1 ≤ k)
    (hPow : x ^ k = 1) : x = 1 := by
  by_cases hEq : x = 1
  · exact hEq
  · cases Basic.le_total x 1 with
    | inl hLe =>
        have hLt : x < 1 := lt_of_le_of_ne hLe hEq
        have hP := rat_pow_lt_one_of_lt_one hx0 hLt hk
        rw [hPow] at hP
        exact absurd hP (lt_irrefl 1)
    | inr hGe =>
        have hGt : 1 < x := lt_of_le_of_ne hGe (fun h => hEq h.symm)
        have hP := rat_one_lt_pow_of_one_lt hGt hk
        rw [hPow] at hP
        exact absurd hP (lt_irrefl 1)

private theorem rat_pow_add_local (x : Rational) (a : Nat) :
    ∀ b : Nat, x ^ (a + b) = x ^ a * x ^ b
  | 0 => by rw [Nat.add_zero, pow_zero, _root_.mul_one]
  | b + 1 => by rw [Nat.add_succ, pow_succ, pow_succ, rat_pow_add_local x a b]; ring1

private theorem rat_le_one_of_pow_eq_pow {x : Rational} (hx0 : 0 ≤ x) {i j : Nat}
    (hij : i < j) (hEq : x ^ j = x ^ i) : x ≤ 1 := by
  by_cases h0 : x = 0
  · rw [h0]; decide +kernel
  · have hPos : 0 < x := lt_of_le_of_ne hx0 (fun h => h0 h.symm)
    obtain ⟨d, hd⟩ : ∃ d : Nat, j = i + d := Nat.exists_eq_add_of_le (Nat.le_of_lt hij)
    have hd1 : 1 ≤ d := by omega0
    rw [hd, rat_pow_add_local] at hEq
    have hXiPos : 0 < x ^ i := rat_pow_pos hPos i
    have hXd : x ^ d = 1 := by
      apply mul_right_cancel_of_ne hXiPos.ne'
      calc
        x ^ d * x ^ i = x ^ i * x ^ d := by ring1
        _ = x ^ i := hEq
        _ = 1 * x ^ i := (_root_.one_mul _).symm
    rw [rat_eq_one_of_pow_eq_one hx0 hd1 hXd]

private theorem normSq_pow_local (z : Canonical) : ∀ k : Nat, normSq (z ^ k) = (normSq z) ^ k
  | 0 => by rw [pow_zero, pow_zero, normSq_one]
  | k + 1 => by rw [pow_succ, pow_succ, normSq_mul, normSq_pow_local z k]

/-- **Automatic unit-disk bound for every Gaussian-rational Dirichlet character**:
every `χ : DirichletChar q Canonical` automatically satisfies `normSq (χ.val n) ≤ 1` for all `n`
(from `DirichletChar.val_pow_eq_pow`). -/
public theorem DirichletChar.canonical_normSq_le_one {q : Nat} (χ : DirichletChar q Canonical)
    (n : Nat) : normSq (χ.val n) ≤ 1 := by
  rcases χ.val_pow_eq_pow n with ⟨i, j, hij, _, hEq⟩
  have hN : (normSq (χ.val n)) ^ j = (normSq (χ.val n)) ^ i := by
    rw [← normSq_pow_local, ← normSq_pow_local, hEq]
  exact rat_le_one_of_pow_eq_pow (normSq_nonneg _) hij hN

/-- **Automatic unit-interval bound for every rational Dirichlet character**:
every `χ : DirichletChar q Rational` automatically satisfies `-1 ≤ χ.val n ∧ χ.val n ≤ 1` for all
`n` (from `DirichletChar.val_pow_eq_pow`). -/
public theorem DirichletChar.rat_val_abs_le_one {q : Nat} (χ : DirichletChar q Rational)
    (n : Nat) : -1 ≤ χ.val n ∧ χ.val n ≤ 1 := by
  rcases χ.val_pow_eq_pow n with ⟨i, j, hij, _, hEq⟩
  have hSqPow : ∀ (a : Rational) (k : Nat), (a ^ 2) ^ k = (a ^ k) ^ 2 := by
    intro a k; induction k with
    | zero => rw [pow_zero, pow_zero]; ring1
    | succ s ih => rw [pow_succ (a ^ 2) s, ih, pow_succ a s]; ring1
  have hSqEq : ((χ.val n) ^ 2) ^ j = ((χ.val n) ^ 2) ^ i := by
    rw [hSqPow, hSqPow, hEq]
  have hSqLe : (χ.val n) ^ 2 ≤ 1 :=
    rat_le_one_of_pow_eq_pow (Arithmetic.sq_nonneg_direct _) hij hSqEq
  constructor
  · cases Basic.le_total (-1 : Rational) (χ.val n) with
    | inl h => exact h
    | inr h =>
        by_cases hEq1 : χ.val n = -1
        · rw [hEq1]
        · have hLt : χ.val n < -1 := lt_of_le_of_ne h hEq1
          have hGt1 : (1 : Rational) < -(χ.val n) := by
            have hN := Arithmetic.neg_lt_neg_direct hLt
            rwa [show -(-1 : Rational) = 1 by ring1] at hN
          have hGtSq : (1 : Rational) < (-(χ.val n)) ^ 2 := rat_one_lt_pow_of_one_lt hGt1 (k := 2) (by decide)
          have hEqSq : (-(χ.val n)) ^ 2 = (χ.val n) ^ 2 := by ring1
          rw [hEqSq] at hGtSq
          exact absurd (hGtSq.trans_le hSqLe) (lt_irrefl 1)
  · cases Basic.le_total (χ.val n) 1 with
    | inl h => exact h
    | inr h =>
        by_cases hEq1 : χ.val n = 1
        · rw [hEq1]
        · have hGt1 : (1 : Rational) < χ.val n := lt_of_le_of_ne h (fun he => hEq1 he.symm)
          have hGtSq : (1 : Rational) < (χ.val n) ^ 2 := rat_one_lt_pow_of_one_lt hGt1 (k := 2) (by decide)
          exact absurd (hGtSq.trans_le hSqLe) (lt_irrefl 1)

/-- **Exact rational tail bound for any rational Dirichlet `L`-series** at `k ≥ 2`:
for every `χ : DirichletChar q Rational` and all `1 ≤ M ≤ N`,
`|L_N(k, χ) - L_M(k, χ)| ≤ 1 / ((k - 1) * M^(k - 1))`. -/
public theorem dirichletLPartial_sub_abs_le {q : Nat} (χ : DirichletChar q Rational)
    {M N k : Nat} (hM : 1 ≤ M) (hMN : M ≤ N) (hk : 2 ≤ k) :
    -(1 / (((k - 1 : Nat) : Rational) * ((M : Nat) : Rational) ^ (k - 1))) ≤
        dirichletLPartial χ N k - dirichletLPartial χ M k ∧
      dirichletLPartial χ N k - dirichletLPartial χ M k ≤
        1 / (((k - 1 : Nat) : Rational) * ((M : Nat) : Rational) ^ (k - 1)) := by
  have hBound : ∀ n, -1 ≤ χ.val n ∧ χ.val n ≤ 1 := χ.rat_val_abs_le_one
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMN
  have hZeta := (zetaPartial_sub_le hM (Nat.le_add_right M d) hk).2
  unfold zetaPartial at hZeta
  unfold dirichletLPartial
  rw [prefixSum_append_gen] at hZeta ⊢
  have hDiffL :
      Prefix.prefixSum M (fun j => χ.val (j + 1) / ((j + 1 : Nat) : Rational) ^ k) +
        Prefix.prefixSum d (fun j => χ.val (M + j + 1) / ((M + j + 1 : Nat) : Rational) ^ k) -
        Prefix.prefixSum M (fun j => χ.val (j + 1) / ((j + 1 : Nat) : Rational) ^ k) =
      Prefix.prefixSum d (fun j => χ.val (M + j + 1) / ((M + j + 1 : Nat) : Rational) ^ k) := by ring1
  have hDiffZ :
      Prefix.prefixSum M (fun j => 1 / ((j + 1 : Nat) : Rational) ^ k) +
        Prefix.prefixSum d (fun j => 1 / ((M + j + 1 : Nat) : Rational) ^ k) -
        Prefix.prefixSum M (fun j => 1 / ((j + 1 : Nat) : Rational) ^ k) =
      Prefix.prefixSum d (fun j => 1 / ((M + j + 1 : Nat) : Rational) ^ k) := by ring1
  rw [hDiffL]
  rw [hDiffZ] at hZeta
  have hUpper : Prefix.prefixSum d (fun j => χ.val (M + j + 1) / ((M + j + 1 : Nat) : Rational) ^ k) ≤
      Prefix.prefixSum d (fun j => 1 / ((M + j + 1 : Nat) : Rational) ^ k) := by
    apply prefixSum_le_prefixSum_rat
    intro j _
    exact Field.divide_mono (hBound (M + j + 1)).2 (rat_pow_pos (natCast_rat_pos (by omega0)) k)
  have hLower : -(Prefix.prefixSum d (fun j => 1 / ((M + j + 1 : Nat) : Rational) ^ k)) ≤
      Prefix.prefixSum d (fun j => χ.val (M + j + 1) / ((M + j + 1 : Nat) : Rational) ^ k) := by
    have hNegSum : -(Prefix.prefixSum d (fun j => 1 / ((M + j + 1 : Nat) : Rational) ^ k)) =
        Prefix.prefixSum d (fun j => (-1 : Rational) / ((M + j + 1 : Nat) : Rational) ^ k) := by
      have hS := prefixSum_scale_gen (-1 : Rational)
        (fun j => 1 / ((M + j + 1 : Nat) : Rational) ^ k) d
      have hEq : Prefix.prefixSum d (fun j => (-1 : Rational) * (1 / ((M + j + 1 : Nat) : Rational) ^ k)) =
          Prefix.prefixSum d (fun j => (-1 : Rational) / ((M + j + 1 : Nat) : Rational) ^ k) := by
        apply Prefix.prefixSum_congr; intro j _
        change (-1 : Rational) * (1 * _) = (-1 : Rational) * _; ring1
      rw [hEq] at hS
      calc
        -(Prefix.prefixSum d (fun j => 1 / ((M + j + 1 : Nat) : Rational) ^ k)) =
            (-1 : Rational) * Prefix.prefixSum d (fun j => 1 / ((M + j + 1 : Nat) : Rational) ^ k) := by
              ring1
        _ = _ := hS.symm
    rw [hNegSum]
    apply prefixSum_le_prefixSum_rat
    intro j _
    exact Field.divide_mono (hBound (M + j + 1)).1 (rat_pow_pos (natCast_rat_pos (by omega0)) k)
  exact ⟨Basic.le_trans _ _ _ (Arithmetic.neg_le_neg_direct hZeta) hLower,
    Basic.le_trans _ _ _ hUpper hZeta⟩

/-- **Exact Gaussian-rational tail bound for `dirichletLPartialG`** at `k ≥ 2`:
for every `χ : DirichletChar q Canonical` and all `1 ≤ M ≤ N`,
`normSq (L_N(k, χ) - L_M(k, χ)) ≤ (1 / ((k - 1) * M^(k - 1)))^2`. -/
public theorem dirichletLPartialG_sub_normSq_le {q : Nat} (χ : DirichletChar q Canonical)
    {M N k : Nat} (hM : 1 ≤ M) (hMN : M ≤ N) (hk : 2 ≤ k) :
    normSq (dirichletLPartialG χ N k - dirichletLPartialG χ M k) ≤
      (1 / (((k - 1 : Nat) : Rational) * ((M : Nat) : Rational) ^ (k - 1))) ^ 2 := by
  have hBound : ∀ n, normSq (χ.val n) ≤ 1 := χ.canonical_normSq_le_one
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMN
  have hZeta := (zetaPartial_sub_le hM (Nat.le_add_right M d) hk).2
  unfold zetaPartial at hZeta
  unfold dirichletLPartialG
  rw [prefixSum_append_gen] at hZeta ⊢
  have hDiffL :
      Prefix.prefixSum M (fun j => χ.val (j + 1) * ⟨1 / ((j + 1 : Nat) : Rational) ^ k, 0⟩) +
        Prefix.prefixSum d (fun j => χ.val (M + j + 1) * ⟨1 / ((M + j + 1 : Nat) : Rational) ^ k, 0⟩) -
        Prefix.prefixSum M (fun j => χ.val (j + 1) * ⟨1 / ((j + 1 : Nat) : Rational) ^ k, 0⟩) =
      Prefix.prefixSum d (fun j => χ.val (M + j + 1) * ⟨1 / ((M + j + 1 : Nat) : Rational) ^ k, 0⟩) := by
    ring1
  have hDiffZ :
      Prefix.prefixSum M (fun j => 1 / ((j + 1 : Nat) : Rational) ^ k) +
        Prefix.prefixSum d (fun j => 1 / ((M + j + 1 : Nat) : Rational) ^ k) -
        Prefix.prefixSum M (fun j => 1 / ((j + 1 : Nat) : Rational) ^ k) =
      Prefix.prefixSum d (fun j => 1 / ((M + j + 1 : Nat) : Rational) ^ k) := by ring1
  rw [hDiffL]
  rw [hDiffZ] at hZeta
  have hNorm := normSq_prefixSum_gen
    (fun j => χ.val (M + j + 1) * ⟨1 / ((M + j + 1 : Nat) : Rational) ^ k, 0⟩)
    (fun j => 1 / ((M + j + 1 : Nat) : Rational) ^ k) d
    (fun j _ => Field.div_nonneg_direct (by decide +kernel)
      (rat_pow_pos (natCast_rat_pos (by omega0)) k).le)
    (fun j _ => by
      have h1 : normSq (χ.val (M + j + 1)) ≤ (1 : Rational) ^ 2 := by
        have hEq : (1 : Rational) ^ 2 = 1 := by ring1
        rw [hEq]; exact hBound (M + j + 1)
      have h2 : normSq (⟨1 / ((M + j + 1 : Nat) : Rational) ^ k, 0⟩ : Canonical) ≤
          (1 / ((M + j + 1 : Nat) : Rational) ^ k) ^ 2 := by
        rw [normSq_real]
      have hM := normSq_mul_le_sq h1 h2
      rwa [_root_.one_mul] at hM)
  have hSumNonneg : 0 ≤ Prefix.prefixSum d (fun j => 1 / ((M + j + 1 : Nat) : Rational) ^ k) :=
    prefixSum_nonneg_rat _ d (fun j _ => Field.div_nonneg_direct (by decide +kernel)
      (rat_pow_pos (natCast_rat_pos (by omega0)) k).le)
  exact Basic.le_trans _ _ _ hNorm (Arithmetic.pow_le_pow_direct hSumNonneg hZeta 2)

/-- For every `N ≥ 1` and `k`, `1 ≤ zetaPartial N k`. -/
public theorem zetaPartial_ge_one {N : Nat} (hN : 1 ≤ N) (k : Nat) : 1 ≤ zetaPartial N k := by
  have h1 : zetaPartial 1 k = 1 := by
    unfold zetaPartial
    rw [Prefix.prefixSum_succ, Prefix.prefixSum_zero, _root_.add_zero]
    have hOne : ((1 : Nat) : Rational) ^ k = 1 := by
      induction k with
      | zero => rfl
      | succ s ih => rw [pow_succ, ih]; ring1
    rw [hOne]
    have h := div_mul_cancel_of_ne (1 : Rational) 1 (by decide +kernel)
    rwa [_root_.mul_one] at h
  rw [← h1]
  exact zetaPartial_mono hN k

/-- For every `N` and `k ≥ 2`, `zetaPartial N k ≤ 2`. -/
public theorem zetaPartial_le_two (N : Nat) {k : Nat} (hk : 2 ≤ k) : zetaPartial N k ≤ 2 := by
  cases N with
  | zero =>
      unfold zetaPartial; rw [Prefix.prefixSum_zero]; decide +kernel
  | succ m =>
      have hTail := (zetaPartial_sub_le (M := 1) (N := m + 1) (k := k) (Nat.le_refl 1) (by omega0) hk).2
      have h1 : zetaPartial 1 k = 1 := by
        unfold zetaPartial
        rw [Prefix.prefixSum_succ, Prefix.prefixSum_zero, _root_.add_zero, one_pow_rat k]
        have h := div_mul_cancel_of_ne (1 : Rational) 1 (by decide +kernel)
        rwa [_root_.mul_one] at h
      have hBndLe1 : 1 / (((k - 1 : Nat) : Rational) * ((1 : Nat) : Rational) ^ (k - 1)) ≤ 1 := by
        rw [one_pow_rat (k - 1), _root_.mul_one]
        apply (Field.div_le_iff_pos (natCast_rat_pos (by omega0))).mpr
        rw [_root_.one_mul]
        have := natCast_le_direct (show 1 ≤ k - 1 by omega0)
        exact this
      have hSubLe1 := Basic.le_trans _ _ _ hTail hBndLe1
      rw [h1] at hSubLe1
      have hAdd := Arithmetic.add_le_add_right_direct hSubLe1 1
      have hL : zetaPartial (m + 1) k - 1 + 1 = zetaPartial (m + 1) k := by ring1
      have hR : (1 : Rational) + 1 = 2 := by ring1
      rwa [hL, hR] at hAdd

/-- **Purely rational non-vanishing lower bound (`k ≥ 2`)**:
for every `N ≥ 1`, `k ≥ 2`, and every rational Dirichlet character `χ`,
`1 / 4 ≤ dirichletLPartial χ N k`. -/
public theorem dirichletLPartial_ge_quarter {q : Nat} (χ : DirichletChar q Rational)
    {N k : Nat} (hN : 1 ≤ N) (hk : 2 ≤ k) :
    (1 / 4 : Rational) ≤ dirichletLPartial χ N k := by
  have hBound : ∀ n, -1 ≤ χ.val n ∧ χ.val n ≤ 1 := χ.rat_val_abs_le_one
  have hL1 : dirichletLPartial χ 1 k = 1 := by
    unfold dirichletLPartial
    rw [Prefix.prefixSum_succ, Prefix.prefixSum_zero, _root_.add_zero, χ.val_one, one_pow_rat k]
    have h := div_mul_cancel_of_ne (1 : Rational) 1 (by decide +kernel)
    rwa [_root_.mul_one] at h
  cases N with
  | zero => omega0
  | succ m =>
      cases m with
      | zero => rw [hL1]; decide +kernel
      | succ r =>
          have hL2 : dirichletLPartial χ 2 k = 1 + χ.val 2 / ((2 : Nat) : Rational) ^ k := by
            unfold dirichletLPartial
            rw [Prefix.prefixSum_succ_last 1]
            have h1 : Prefix.prefixSum 1 (fun j => χ.val (j + 1) / ((j + 1 : Nat) : Rational) ^ k) = 1 := hL1
            rw [h1]
          have hTwoPowGe4 : (4 : Rational) ≤ ((2 : Nat) : Rational) ^ k := by
            have hC := natCast_le_direct (two_pow_ge_four hk)
            rwa [natCast_pow_rat 2 k] at hC
          have hTerm2 : -(1 / 4 : Rational) ≤ χ.val 2 / ((2 : Nat) : Rational) ^ k := by
            have h2kPos : (0 : Rational) < ((2 : Nat) : Rational) ^ k :=
              rat_pow_pos (natCast_rat_pos (by omega0)) k
            have h1 : (-1 : Rational) / ((2 : Nat) : Rational) ^ k ≤
                χ.val 2 / ((2 : Nat) : Rational) ^ k :=
              Field.divide_mono (hBound 2).1 h2kPos
            have h2 : 1 / ((2 : Nat) : Rational) ^ k ≤ 1 / 4 :=
              Field.div_le_div_of_nonneg_left_direct (by decide +kernel) (by decide +kernel) hTwoPowGe4
            have hNeg : -(1 / 4 : Rational) ≤ (-1 : Rational) / ((2 : Nat) : Rational) ^ k := by
              have hEq : (-1 : Rational) / ((2 : Nat) : Rational) ^ k =
                  -(1 / ((2 : Nat) : Rational) ^ k) := by
                change (-1 : Rational) * _ = -(1 * _); ring1
              rw [hEq]
              exact Arithmetic.neg_le_neg_direct h2
            exact Basic.le_trans _ _ _ hNeg h1
          have hL2Ge : (3 / 4 : Rational) ≤ dirichletLPartial χ 2 k := by
            rw [hL2]
            have h := Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) hTerm2
            have hEq : (1 : Rational) + -(1 / 4 : Rational) = 3 / 4 := by decide +kernel
            rwa [hEq] at h
          have hTail := (dirichletLPartial_sub_abs_le χ (M := 2) (N := r + 2) (k := k)
            (by omega0) (by omega0) hk).1
          have hBndLeHalf :
              1 / (((k - 1 : Nat) : Rational) * ((2 : Nat) : Rational) ^ (k - 1)) ≤ 1 / 2 := by
            have hDenGe2 : (2 : Rational) ≤
                ((k - 1 : Nat) : Rational) * ((2 : Nat) : Rational) ^ (k - 1) := by
              have h1 : (1 : Rational) ≤ ((k - 1 : Nat) : Rational) :=
                natCast_le_direct (show 1 ≤ k - 1 by omega0)
              have h2 : (2 : Rational) ≤ ((2 : Nat) : Rational) ^ (k - 1) := by
                have hC := natCast_le_direct (two_pow_ge_two (show 1 ≤ k - 1 by omega0))
                rwa [natCast_pow_rat 2 (k - 1)] at hC
              have hM := Arithmetic.mul_le_mul_direct h1 h2 (by decide +kernel) (natCast_rat_nonneg (k - 1))
              rwa [_root_.one_mul] at hM
            exact Field.div_le_div_of_nonneg_left_direct (by decide +kernel) (by decide +kernel) hDenGe2
          have hTailHalf : -(1 / 2 : Rational) ≤
              dirichletLPartial χ (r + 2) k - dirichletLPartial χ 2 k :=
            Basic.le_trans _ _ _ (Arithmetic.neg_le_neg_direct hBndLeHalf) hTail
          have hSum := Arithmetic.add_le_add_direct hL2Ge hTailHalf
          have hL : (3 / 4 : Rational) + -(1 / 2 : Rational) = 1 / 4 := by decide +kernel
          have hR : dirichletLPartial χ 2 k +
              (dirichletLPartial χ (r + 2) k - dirichletLPartial χ 2 k) =
              dirichletLPartial χ (r + 2) k := by ring1
          rwa [hL, hR] at hSum

/-- **Purely Gaussian-rational non-vanishing lower bound (`k ≥ 2`)**:
for every `N ≥ 1`, `k ≥ 2`, and every `χ : DirichletChar q Canonical`,
`(1 / 4)^2 ≤ normSq (dirichletLPartialG χ N k)`. -/
public theorem dirichletLPartialG_normSq_ge_sixteenth {q : Nat} (χ : DirichletChar q Canonical)
    {N k : Nat} (hN : 1 ≤ N) (hk : 2 ≤ k) :
    (1 / 4 : Rational) ^ 2 ≤ normSq (dirichletLPartialG χ N k) := by
  have hBound : ∀ n, normSq (χ.val n) ≤ 1 := χ.canonical_normSq_le_one
  have hL1 : dirichletLPartialG χ 1 k = 1 := by
    unfold dirichletLPartialG
    rw [Prefix.prefixSum_succ, Prefix.prefixSum_zero, _root_.add_zero, χ.val_one, one_pow_rat k]
    have hDiv : (1 : Rational) / 1 = 1 := by
      have h := div_mul_cancel_of_ne (1 : Rational) 1 (by decide +kernel)
      rwa [_root_.mul_one] at h
    rw [hDiv, _root_.one_mul]
    rfl
  cases N with
  | zero => omega0
  | succ m =>
      cases m with
      | zero =>
          rw [hL1, normSq_one]; decide +kernel
      | succ r =>
          have hL2 : dirichletLPartialG χ 2 k =
              1 + χ.val 2 * ⟨1 / ((2 : Nat) : Rational) ^ k, 0⟩ := by
            unfold dirichletLPartialG
            rw [Prefix.prefixSum_succ_last 1]
            have h1 : Prefix.prefixSum 1
                (fun j => χ.val (j + 1) * ⟨1 / ((j + 1 : Nat) : Rational) ^ k, 0⟩) = 1 := hL1
            rw [h1]
          have hTwoPowGe4 : (4 : Rational) ≤ ((2 : Nat) : Rational) ^ k := by
            have hC := natCast_le_direct (two_pow_ge_four hk)
            rwa [natCast_pow_rat 2 k] at hC
          have hTerm2Norm : normSq (χ.val 2 * ⟨1 / ((2 : Nat) : Rational) ^ k, 0⟩) ≤
              (1 / 4 : Rational) ^ 2 := by
            have h2 : 1 / ((2 : Nat) : Rational) ^ k ≤ 1 / 4 :=
              Field.div_le_div_of_nonneg_left_direct (by decide +kernel) (by decide +kernel) hTwoPowGe4
            have h1 : normSq (χ.val 2) ≤ (1 : Rational) ^ 2 := by
              have hEq : (1 : Rational) ^ 2 = 1 := by ring1
              rw [hEq]; exact hBound 2
            have hR : normSq (⟨1 / ((2 : Nat) : Rational) ^ k, 0⟩ : Canonical) ≤ (1 / 4 : Rational) ^ 2 := by
              rw [normSq_real]
              exact Arithmetic.pow_le_pow_direct
                (Field.div_nonneg_direct (by decide +kernel)
                  (rat_pow_pos (natCast_rat_pos (by omega0)) k).le) h2 2
            have hM := normSq_mul_le_sq h1 hR
            rwa [_root_.one_mul] at hM
          have hTail := dirichletLPartialG_sub_normSq_le χ (M := 2) (N := r + 2) (k := k)
            (by omega0) (by omega0) hk
          have hBndLeHalf :
              1 / (((k - 1 : Nat) : Rational) * ((2 : Nat) : Rational) ^ (k - 1)) ≤ 1 / 2 := by
            have hDenGe2 : (2 : Rational) ≤
                ((k - 1 : Nat) : Rational) * ((2 : Nat) : Rational) ^ (k - 1) := by
              have h1 : (1 : Rational) ≤ ((k - 1 : Nat) : Rational) :=
                natCast_le_direct (show 1 ≤ k - 1 by omega0)
              have h2 : (2 : Rational) ≤ ((2 : Nat) : Rational) ^ (k - 1) := by
                have hC := natCast_le_direct (two_pow_ge_two (show 1 ≤ k - 1 by omega0))
                rwa [natCast_pow_rat 2 (k - 1)] at hC
              have hM := Arithmetic.mul_le_mul_direct h1 h2 (by decide +kernel) (natCast_rat_nonneg (k - 1))
              rwa [_root_.one_mul] at hM
            exact Field.div_le_div_of_nonneg_left_direct (by decide +kernel) (by decide +kernel) hDenGe2
          have hTailHalf : normSq (dirichletLPartialG χ (r + 2) k - dirichletLPartialG χ 2 k) ≤
              (1 / 2 : Rational) ^ 2 :=
            Basic.le_trans _ _ _ hTail
              (Arithmetic.pow_le_pow_direct
                (Field.div_nonneg_direct (by decide +kernel)
                  (Arithmetic.mul_pos_direct (natCast_rat_pos (by omega0))
                    (rat_pow_pos (natCast_rat_pos (by omega0)) (k - 1))).le)
                hBndLeHalf 2)
          have hDiffFromOne : normSq (1 - dirichletLPartialG χ (r + 2) k) ≤ (3 / 4 : Rational) ^ 2 := by
            have hSplit : (1 : Canonical) - dirichletLPartialG χ (r + 2) k =
                (-(χ.val 2 * ⟨1 / ((2 : Nat) : Rational) ^ k, 0⟩)) +
                  (-(dirichletLPartialG χ (r + 2) k - dirichletLPartialG χ 2 k)) := by
              rw [hL2]; ring1
            rw [hSplit]
            have hTri := normSq_add_le_sq (by decide +kernel : (0 : Rational) ≤ 1 / 4)
              (by decide +kernel : (0 : Rational) ≤ 1 / 2)
              (by rw [normSq_neg]; exact hTerm2Norm)
              (by rw [normSq_neg]; exact hTailHalf)
            have hSum : (1 / 4 : Rational) + 1 / 2 = 3 / 4 := by decide +kernel
            rwa [hSum] at hTri
          have hDecomp : dirichletLPartialG χ (r + 2) k =
              (1 : Canonical) - (1 - dirichletLPartialG χ (r + 2) k) := by ring1
          rw [hDecomp]
          have hOneGe : (1 : Rational) ^ 2 ≤ normSq (1 : Canonical) := by
            rw [normSq_one]; decide +kernel
          have hLow := normSq_sub_ge_sq (by decide +kernel : (0 : Rational) ≤ 3 / 4)
            (by decide +kernel : (3 / 4 : Rational) ≤ 1) hOneGe hDiffFromOne
          have hSub : (1 : Rational) - 3 / 4 = 1 / 4 := by decide +kernel
          rwa [hSub] at hLow

/-! ### Exact algebraic Abel summation by parts & rational `s = 1` tail bounds -/

/-- **Exact algebraic Abel summation by parts** over any commutative ring `R`:
writing `S(r) = ∑_{j=0}^{r-1} a(j)` (`S(0) = 0`),
`∑_{j=0}^{n-1} a(j) * b(j) = S(n) * b(n) + ∑_{j=0}^{n-1} S(j + 1) * (b(j) - b(j + 1))`. -/
public theorem abel_summation {R : Type*} [CommRing R] (a b : Nat → R) :
    ∀ n : Nat,
      Prefix.prefixSum n (fun j => a j * b j) =
        Prefix.prefixSum n a * b n +
          Prefix.prefixSum n (fun j => Prefix.prefixSum (j + 1) a * (b j - b (j + 1)))
  | 0 => by
      rw [Prefix.prefixSum_zero, Prefix.prefixSum_zero, Prefix.prefixSum_zero,
        MulZeroClass.zero_mul, _root_.add_zero]
  | n + 1 => by
      rw [Prefix.prefixSum_succ_last, abel_summation a b n,
        Prefix.prefixSum_succ_last n (fun j => Prefix.prefixSum (j + 1) a * (b j - b (j + 1))),
        Prefix.prefixSum_succ_last n a]
      ring1

private theorem char_shifted_prefixSum_bound_rat {q : Nat} (χ : DirichletChar q Rational)
    (hZero : χ.periodSum = 0) (hBound : ∀ n, -1 ≤ χ.val n ∧ χ.val n ≤ 1) (M r : Nat) :
    -((q : Nat) : Rational) ≤ Prefix.prefixSum r (fun j => χ.val (M + j + 1)) ∧
      Prefix.prefixSum r (fun j => χ.val (M + j + 1)) ≤ ((q : Nat) : Rational) := by
  -- Shifted sum equals `prefixSum (M + 1 + r) - prefixSum (M + 1)`, or reduce `r` modulo `q` directly!
  have hPeriodic : ∀ t : Nat,
      Prefix.prefixSum (t + q) (fun j => χ.val (M + j + 1)) =
        Prefix.prefixSum t (fun j => χ.val (M + j + 1)) := by
    intro t
    rw [prefixSum_append_gen]
    have hBlock : Prefix.prefixSum q (fun j => χ.val (M + (t + j) + 1)) = 0 := by
      have hShift : ∀ s : Nat,
          Prefix.prefixSum q (fun j => χ.val (s + j)) = χ.periodSum := by
        intro s
        induction s with
        | zero =>
            unfold DirichletChar.periodSum
            apply Prefix.prefixSum_congr; intro j _; rw [Nat.zero_add]
        | succ s' ih =>
            have h1 := Prefix.prefixSum_succ q (fun j => χ.val (s' + j))
            have h2 := Prefix.prefixSum_succ_last q (fun j => χ.val (s' + j))
            have hEq : χ.val (s' + q) = χ.val s' := χ.val_periodic s'
            have hStep : Prefix.prefixSum q (fun j => χ.val (s' + 1 + j)) =
                Prefix.prefixSum q (fun j => χ.val (s' + j)) := by
              have hCong : Prefix.prefixSum q (fun j => χ.val (s' + 1 + j)) =
                  Prefix.prefixSum q (fun j => χ.val (s' + (j + 1))) := by
                apply Prefix.prefixSum_congr; intro j _
                have : s' + 1 + j = s' + (j + 1) := by omega0
                rw [this]
              rw [hCong]
              calc
                Prefix.prefixSum q (fun j => χ.val (s' + (j + 1))) =
                    (χ.val (s' + 0) + Prefix.prefixSum q (fun j => χ.val (s' + (j + 1)))) - χ.val s' := by
                      rw [Nat.add_zero]; ring1
                _ = Prefix.prefixSum (q + 1) (fun j => χ.val (s' + j)) - χ.val s' := by rw [← h1]
                _ = (Prefix.prefixSum q (fun j => χ.val (s' + j)) + χ.val (s' + q)) - χ.val s' := by
                      rw [h2]
                _ = Prefix.prefixSum q (fun j => χ.val (s' + j)) := by rw [hEq]; ring1
            rw [hStep, ih]
      have hCong : Prefix.prefixSum q (fun j => χ.val (M + (t + j) + 1)) =
          Prefix.prefixSum q (fun j => χ.val ((M + t + 1) + j)) := by
        apply Prefix.prefixSum_congr; intro j _
        have : M + (t + j) + 1 = (M + t + 1) + j := by omega0
        rw [this]
      rw [hCong, hShift (M + t + 1), hZero]
    rw [hBlock, _root_.add_zero]
  have hMod : Prefix.prefixSum r (fun j => χ.val (M + j + 1)) =
      Prefix.prefixSum (r % q) (fun j => χ.val (M + j + 1)) := by
    have hDiv : r % q + (r / q) * q = r := by
      have := Division.mod_add_div r q; rw [Nat.mul_comm] at this; exact this
    have go : ∀ k, Prefix.prefixSum (r % q + k * q) (fun j => χ.val (M + j + 1)) =
        Prefix.prefixSum (r % q) (fun j => χ.val (M + j + 1)) := by
      intro k; induction k with
      | zero => rw [Nat.zero_mul, Nat.add_zero]
      | succ s ih =>
          have hS : r % q + (s + 1) * q = (r % q + s * q) + q := by
            rw [Multiplication.right_distrib, Nat.one_mul, Nat.add_assoc]
          rw [hS, hPeriodic, ih]
    conv_lhs => rw [← hDiv]
    exact go (r / q)
  rw [hMod]
  have hRemLt : r % q ≤ q := Nat.le_of_lt (Nat.mod_lt r χ.q_pos)
  have hSumOnes : ∀ m : Nat, Prefix.prefixSum m (fun _ => (1 : Rational)) = ((m : Nat) : Rational) := by
    intro m; induction m with
    | zero => rfl
    | succ s ih => rw [Prefix.prefixSum_succ_last, ih, NatCast.add]; rfl
  have hUpper : Prefix.prefixSum (r % q) (fun j => χ.val (M + j + 1)) ≤ ((r % q : Nat) : Rational) := by
    rw [← hSumOnes (r % q)]
    exact prefixSum_le_prefixSum_rat _ _ (r % q) (fun j _ => (hBound _).2)
  have hLower : -((r % q : Nat) : Rational) ≤ Prefix.prefixSum (r % q) (fun j => χ.val (M + j + 1)) := by
    have hNegOnes : -((r % q : Nat) : Rational) = Prefix.prefixSum (r % q) (fun _ => (-1 : Rational)) := by
      rw [← hSumOnes (r % q)]
      have hS := prefixSum_scale_gen (-1 : Rational) (fun _ => (1 : Rational)) (r % q)
      have hEq : Prefix.prefixSum (r % q) (fun _ => (-1 : Rational) * 1) =
          Prefix.prefixSum (r % q) (fun _ => (-1 : Rational)) := by
        apply Prefix.prefixSum_congr; intro _ _; ring1
      rw [hEq] at hS
      calc -Prefix.prefixSum (r % q) (fun _ => (1 : Rational)) =
            (-1 : Rational) * Prefix.prefixSum (r % q) (fun _ => (1 : Rational)) := by ring1
        _ = _ := hS.symm
    rw [hNegOnes]
    exact prefixSum_le_prefixSum_rat _ _ (r % q) (fun j _ => (hBound _).1)
  have hCastLe : ((r % q : Nat) : Rational) ≤ ((q : Nat) : Rational) := natCast_le_direct hRemLt
  exact ⟨Basic.le_trans _ _ _ (Arithmetic.neg_le_neg_direct hCastLe) hLower,
    Basic.le_trans _ _ _ hUpper hCastLe⟩

private theorem char_shifted_prefixSum_bound_gauss {q : Nat} (χ : DirichletChar q Canonical)
    (hZero : χ.periodSum = 0) (hBound : ∀ n, normSq (χ.val n) ≤ 1) (M r : Nat) :
    normSq (Prefix.prefixSum r (fun j => χ.val (M + j + 1))) ≤ (((q : Nat) : Rational)) ^ 2 := by
  have hPeriodic : ∀ t : Nat,
      Prefix.prefixSum (t + q) (fun j => χ.val (M + j + 1)) =
        Prefix.prefixSum t (fun j => χ.val (M + j + 1)) := by
    intro t
    rw [prefixSum_append_gen]
    have hBlock : Prefix.prefixSum q (fun j => χ.val (M + (t + j) + 1)) = 0 := by
      have hShift : ∀ s : Nat,
          Prefix.prefixSum q (fun j => χ.val (s + j)) = χ.periodSum := by
        intro s
        induction s with
        | zero =>
            unfold DirichletChar.periodSum
            apply Prefix.prefixSum_congr; intro j _; rw [Nat.zero_add]
        | succ s' ih =>
            have h1 := Prefix.prefixSum_succ q (fun j => χ.val (s' + j))
            have h2 := Prefix.prefixSum_succ_last q (fun j => χ.val (s' + j))
            have hEq : χ.val (s' + q) = χ.val s' := χ.val_periodic s'
            have hStep : Prefix.prefixSum q (fun j => χ.val (s' + 1 + j)) =
                Prefix.prefixSum q (fun j => χ.val (s' + j)) := by
              have hCong : Prefix.prefixSum q (fun j => χ.val (s' + 1 + j)) =
                  Prefix.prefixSum q (fun j => χ.val (s' + (j + 1))) := by
                apply Prefix.prefixSum_congr; intro j _
                have : s' + 1 + j = s' + (j + 1) := by omega0
                rw [this]
              rw [hCong]
              calc
                Prefix.prefixSum q (fun j => χ.val (s' + (j + 1))) =
                    (χ.val (s' + 0) + Prefix.prefixSum q (fun j => χ.val (s' + (j + 1)))) - χ.val s' := by
                      rw [Nat.add_zero]; ring1
                _ = Prefix.prefixSum (q + 1) (fun j => χ.val (s' + j)) - χ.val s' := by rw [← h1]
                _ = (Prefix.prefixSum q (fun j => χ.val (s' + j)) + χ.val (s' + q)) - χ.val s' := by
                      rw [h2]
                _ = Prefix.prefixSum q (fun j => χ.val (s' + j)) := by rw [hEq]; ring1
            rw [hStep, ih]
      have hCong : Prefix.prefixSum q (fun j => χ.val (M + (t + j) + 1)) =
          Prefix.prefixSum q (fun j => χ.val ((M + t + 1) + j)) := by
        apply Prefix.prefixSum_congr; intro j _
        have : M + (t + j) + 1 = (M + t + 1) + j := by omega0
        rw [this]
      rw [hCong, hShift (M + t + 1), hZero]
    rw [hBlock, _root_.add_zero]
  have hMod : Prefix.prefixSum r (fun j => χ.val (M + j + 1)) =
      Prefix.prefixSum (r % q) (fun j => χ.val (M + j + 1)) := by
    have hDiv : r % q + (r / q) * q = r := by
      have := Division.mod_add_div r q; rw [Nat.mul_comm] at this; exact this
    have go : ∀ k, Prefix.prefixSum (r % q + k * q) (fun j => χ.val (M + j + 1)) =
        Prefix.prefixSum (r % q) (fun j => χ.val (M + j + 1)) := by
      intro k; induction k with
      | zero => rw [Nat.zero_mul, Nat.add_zero]
      | succ s ih =>
          have hS : r % q + (s + 1) * q = (r % q + s * q) + q := by
            rw [Multiplication.right_distrib, Nat.one_mul, Nat.add_assoc]
          rw [hS, hPeriodic, ih]
    conv_lhs => rw [← hDiv]
    exact go (r / q)
  rw [hMod]
  have hNorm := normSq_prefixSum_gen (fun j => χ.val (M + j + 1)) (fun _ => (1 : Rational)) (r % q)
    (fun _ _ => by decide +kernel)
    (fun j _ => by
      have h1 : (1 : Rational) ^ 2 = 1 := by ring1
      rw [h1]; exact hBound _)
  have hSumOnes : ∀ m : Nat, Prefix.prefixSum m (fun _ => (1 : Rational)) = ((m : Nat) : Rational) := by
    intro m; induction m with
    | zero => rfl
    | succ s ih => rw [Prefix.prefixSum_succ_last, ih, NatCast.add]; rfl
  rw [hSumOnes] at hNorm
  have hRemLe : ((r % q : Nat) : Rational) ≤ ((q : Nat) : Rational) :=
    natCast_le_direct (Nat.le_of_lt (Nat.mod_lt r χ.q_pos))
  exact Basic.le_trans _ _ _ hNorm
    (Arithmetic.pow_le_pow_direct (natCast_rat_nonneg (r % q)) hRemLe 2)

/-- **Sharp rational Abel tail bound for non-principal Dirichlet `L`-series at ALL `k`**
(including `k = 1`, e.g. Leibniz `L(1, χ₄)`):
if `χ.periodSum = 0`, then for all `M ≤ N` and `k : Nat`,
`|L_N(k, χ) - L_M(k, χ)| ≤ q / (M + 1)^k`. -/
public theorem dirichletLPartial_abel_tail_le {q : Nat} (χ : DirichletChar q Rational)
    (hZero : χ.periodSum = 0) {M N : Nat} (hMN : M ≤ N) (k : Nat) :
    -(((q : Nat) : Rational) / ((M + 1 : Nat) : Rational) ^ k) ≤
        dirichletLPartial χ N k - dirichletLPartial χ M k ∧
      dirichletLPartial χ N k - dirichletLPartial χ M k ≤
        ((q : Nat) : Rational) / ((M + 1 : Nat) : Rational) ^ k := by
  have hBound : ∀ n, -1 ≤ χ.val n ∧ χ.val n ≤ 1 := χ.rat_val_abs_le_one
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMN
  unfold dirichletLPartial
  rw [prefixSum_append_gen]
  have hDiff :
      Prefix.prefixSum M (fun j => χ.val (j + 1) / ((j + 1 : Nat) : Rational) ^ k) +
        Prefix.prefixSum d (fun j => χ.val (M + j + 1) / ((M + j + 1 : Nat) : Rational) ^ k) -
        Prefix.prefixSum M (fun j => χ.val (j + 1) / ((j + 1 : Nat) : Rational) ^ k) =
      Prefix.prefixSum d (fun j => χ.val (M + j + 1) * (1 / ((M + j + 1 : Nat) : Rational) ^ k)) := by
    have hC : Prefix.prefixSum d (fun j => χ.val (M + j + 1) / ((M + j + 1 : Nat) : Rational) ^ k) =
        Prefix.prefixSum d (fun j => χ.val (M + j + 1) * (1 / ((M + j + 1 : Nat) : Rational) ^ k)) := by
      apply Prefix.prefixSum_congr; intro j _
      change χ.val (M + j + 1) * _ = χ.val (M + j + 1) * (1 * _); ring1
    rw [← hC]; ring1
  rw [hDiff]
  let a : Nat → Rational := fun j => χ.val (M + j + 1)
  let b : Nat → Rational := fun j => 1 / ((M + j + 1 : Nat) : Rational) ^ k
  rw [abel_summation a b d]
  have hbNonneg : ∀ j, 0 ≤ b j := fun j =>
    Field.div_nonneg_direct (by decide +kernel) (rat_pow_pos (natCast_rat_pos (by omega0)) k).le
  have hbDec : ∀ j, 0 ≤ b j - b (j + 1) := fun j => by
    apply rat_sub_nonneg_of_le
    apply Field.div_le_div_of_nonneg_left_direct (by decide +kernel)
      (rat_pow_pos (natCast_rat_pos (by omega0)) k)
    exact Arithmetic.pow_le_pow_direct (natCast_rat_nonneg (M + j + 1))
      (natCast_le_direct (by omega0)) k
  have hQPos : (0 : Rational) ≤ ((q : Nat) : Rational) := natCast_rat_nonneg q
  have hSumUpper : Prefix.prefixSum d (fun j => Prefix.prefixSum (j + 1) a * (b j - b (j + 1))) ≤
      ((q : Nat) : Rational) * (b 0 - b d) := by
    rw [← prefixSum_telescope_gen b d, ← prefixSum_scale_gen ((q : Nat) : Rational)]
    apply prefixSum_le_prefixSum_rat
    intro j _
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct
      (char_shifted_prefixSum_bound_rat χ hZero hBound M (j + 1)).2 (hbDec j)
  have hSumLower : -(((q : Nat) : Rational) * (b 0 - b d)) ≤
      Prefix.prefixSum d (fun j => Prefix.prefixSum (j + 1) a * (b j - b (j + 1))) := by
    have hNeg : -(((q : Nat) : Rational) * (b 0 - b d)) =
        Prefix.prefixSum d (fun j => -((q : Nat) : Rational) * (b j - b (j + 1))) := by
      rw [← prefixSum_telescope_gen b d, prefixSum_scale_gen (-((q : Nat) : Rational))]
      ring1
    rw [hNeg]
    apply prefixSum_le_prefixSum_rat
    intro j _
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct
      (char_shifted_prefixSum_bound_rat χ hZero hBound M (j + 1)).1 (hbDec j)
  have hLastUpper : Prefix.prefixSum d a * b d ≤ ((q : Nat) : Rational) * b d :=
    Arithmetic.mul_le_mul_of_nonneg_right_direct
      (char_shifted_prefixSum_bound_rat χ hZero hBound M d).2 (hbNonneg d)
  have hLastLower : -(((q : Nat) : Rational) * b d) ≤ Prefix.prefixSum d a * b d := by
    have h := Arithmetic.mul_le_mul_of_nonneg_right_direct
      (char_shifted_prefixSum_bound_rat χ hZero hBound M d).1 (hbNonneg d)
    have hEq : -((q : Nat) : Rational) * b d = -(((q : Nat) : Rational) * b d) := by ring1
    rwa [hEq] at h
  have hB0 : ((q : Nat) : Rational) * b 0 = ((q : Nat) : Rational) / ((M + 1 : Nat) : Rational) ^ k := by
    change ((q : Nat) : Rational) * (1 / ((M + 0 + 1 : Nat) : Rational) ^ k) = _
    rw [Nat.add_zero]
    change ((q : Nat) : Rational) * (1 * _) = ((q : Nat) : Rational) * _; ring1
  constructor
  · have hAdd := Arithmetic.add_le_add_direct hLastLower hSumLower
    have hEq : -(((q : Nat) : Rational) * b d) + -(((q : Nat) : Rational) * (b 0 - b d)) =
        -(((q : Nat) : Rational) * b 0) := by ring1
    rw [hEq, hB0] at hAdd; exact hAdd
  · have hAdd := Arithmetic.add_le_add_direct hLastUpper hSumUpper
    have hEq : ((q : Nat) : Rational) * b d + ((q : Nat) : Rational) * (b 0 - b d) =
        ((q : Nat) : Rational) * b 0 := by ring1
    rw [hEq, hB0] at hAdd; exact hAdd

/-- **Sharp Gaussian-rational Abel tail bound for non-principal Dirichlet `L`-series at ALL `k`**:
if `χ.periodSum = 0`, then for all `M ≤ N` and `k : Nat`,
`normSq (L_N(k, χ) - L_M(k, χ)) ≤ (q / (M + 1)^k)^2`. -/
public theorem dirichletLPartialG_abel_tail_normSq {q : Nat} (χ : DirichletChar q Canonical)
    (hZero : χ.periodSum = 0) {M N : Nat} (hMN : M ≤ N) (k : Nat) :
    normSq (dirichletLPartialG χ N k - dirichletLPartialG χ M k) ≤
      (((q : Nat) : Rational) / ((M + 1 : Nat) : Rational) ^ k) ^ 2 := by
  have hBound : ∀ n, normSq (χ.val n) ≤ 1 := χ.canonical_normSq_le_one
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMN
  unfold dirichletLPartialG
  rw [prefixSum_append_gen]
  have hDiff :
      Prefix.prefixSum M (fun j => χ.val (j + 1) * ⟨1 / ((j + 1 : Nat) : Rational) ^ k, 0⟩) +
        Prefix.prefixSum d (fun j => χ.val (M + j + 1) * ⟨1 / ((M + j + 1 : Nat) : Rational) ^ k, 0⟩) -
        Prefix.prefixSum M (fun j => χ.val (j + 1) * ⟨1 / ((j + 1 : Nat) : Rational) ^ k, 0⟩) =
      Prefix.prefixSum d (fun j => χ.val (M + j + 1) * ⟨1 / ((M + j + 1 : Nat) : Rational) ^ k, 0⟩) := by
    ring1
  rw [hDiff]
  let a : Nat → Canonical := fun j => χ.val (M + j + 1)
  let bRat : Nat → Rational := fun j => 1 / ((M + j + 1 : Nat) : Rational) ^ k
  let b : Nat → Canonical := fun j => ⟨bRat j, 0⟩
  rw [abel_summation a b d]
  have hbNonneg : ∀ j, 0 ≤ bRat j := fun j =>
    Field.div_nonneg_direct (by decide +kernel) (rat_pow_pos (natCast_rat_pos (by omega0)) k).le
  have hbDec : ∀ j, 0 ≤ bRat j - bRat (j + 1) := fun j => by
    apply rat_sub_nonneg_of_le
    apply Field.div_le_div_of_nonneg_left_direct (by decide +kernel)
      (rat_pow_pos (natCast_rat_pos (by omega0)) k)
    exact Arithmetic.pow_le_pow_direct (natCast_rat_nonneg (M + j + 1))
      (natCast_le_direct (by omega0)) k
  have hQNonneg : (0 : Rational) ≤ ((q : Nat) : Rational) := natCast_rat_nonneg q
  have hLast : normSq (Prefix.prefixSum d a * b d) ≤ (((q : Nat) : Rational) * bRat d) ^ 2 :=
    normSq_mul_le_sq (char_shifted_prefixSum_bound_gauss χ hZero hBound M d)
      (by rw [normSq_real])
  have hSum : normSq (Prefix.prefixSum d (fun j => Prefix.prefixSum (j + 1) a * (b j - b (j + 1)))) ≤
      (((q : Nat) : Rational) * (bRat 0 - bRat d)) ^ 2 := by
    have hRaw := normSq_prefixSum_gen
      (fun j => Prefix.prefixSum (j + 1) a * (b j - b (j + 1)))
      (fun j => ((q : Nat) : Rational) * (bRat j - bRat (j + 1))) d
      (fun j _ => Arithmetic.mul_nonneg_direct hQNonneg (hbDec j))
      (fun j _ => by
        have hSubEq : b j - b (j + 1) = ⟨bRat j - bRat (j + 1), 0⟩ := by
          apply ext
          · change bRat j - bRat (j + 1) = bRat j - bRat (j + 1); rfl
          · change (0 : Rational) - 0 = 0; ring1
        rw [hSubEq]
        exact normSq_mul_le_sq (char_shifted_prefixSum_bound_gauss χ hZero hBound M (j + 1))
          (by rw [normSq_real]))
    rw [prefixSum_scale_gen ((q : Nat) : Rational), prefixSum_telescope_gen bRat d] at hRaw
    exact hRaw
  have hTri := normSq_add_le_sq
    (Arithmetic.mul_nonneg_direct hQNonneg (hbNonneg d))
    (Arithmetic.mul_nonneg_direct hQNonneg (by
      rw [← prefixSum_telescope_gen bRat d]
      exact prefixSum_nonneg_rat _ d (fun j _ => hbDec j)))
    hLast hSum
  have hEq : ((q : Nat) : Rational) * bRat d + ((q : Nat) : Rational) * (bRat 0 - bRat d) =
      ((q : Nat) : Rational) / ((M + 1 : Nat) : Rational) ^ k := by
    have hB0 : bRat 0 = 1 / ((M + 1 : Nat) : Rational) ^ k := by
      change 1 / ((M + 0 + 1 : Nat) : Rational) ^ k = _
      rw [Nat.add_zero]
    calc
      ((q : Nat) : Rational) * bRat d + ((q : Nat) : Rational) * (bRat 0 - bRat d) =
          ((q : Nat) : Rational) * bRat 0 := by ring1
      _ = ((q : Nat) : Rational) * (1 / ((M + 1 : Nat) : Rational) ^ k) := by rw [hB0]
      _ = ((q : Nat) : Rational) / ((M + 1 : Nat) : Rational) ^ k := by
          change ((q : Nat) : Rational) * (1 * _) = ((q : Nat) : Rational) * _; ring1
  rwa [hEq] at hTri

/-- **Sharp alternating rational tail bound for `etaPartial`** at ALL `k ≥ 1`:
for all `M ≤ N` and `1 ≤ k`, `|η_N(k) - η_M(k)| ≤ 1 / (M + 1)^k`. -/
public theorem etaPartial_tail_le {M N : Nat} (hMN : M ≤ N) (k : Nat) :
    -(1 / ((M + 1 : Nat) : Rational) ^ k) ≤ etaPartial N k - etaPartial M k ∧
      etaPartial N k - etaPartial M k ≤ 1 / ((M + 1 : Nat) : Rational) ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMN
  unfold etaPartial
  rw [prefixSum_append_gen]
  have hDiff :
      Prefix.prefixSum M (fun j => (-1 : Rational) ^ j / ((j + 1 : Nat) : Rational) ^ k) +
        Prefix.prefixSum d (fun j => (-1 : Rational) ^ (M + j) / ((M + j + 1 : Nat) : Rational) ^ k) -
        Prefix.prefixSum M (fun j => (-1 : Rational) ^ j / ((j + 1 : Nat) : Rational) ^ k) =
      Prefix.prefixSum d (fun j => (-1 : Rational) ^ (M + j) * (1 / ((M + j + 1 : Nat) : Rational) ^ k)) := by
    have hC : Prefix.prefixSum d (fun j => (-1 : Rational) ^ (M + j) / ((M + j + 1 : Nat) : Rational) ^ k) =
        Prefix.prefixSum d (fun j => (-1 : Rational) ^ (M + j) * (1 / ((M + j + 1 : Nat) : Rational) ^ k)) := by
      apply Prefix.prefixSum_congr; intro j _
      change (-1 : Rational) ^ (M + j) * _ = (-1 : Rational) ^ (M + j) * (1 * _); ring1
    rw [← hC]; ring1
  rw [hDiff]
  let a : Nat → Rational := fun j => (-1 : Rational) ^ (M + j)
  let b : Nat → Rational := fun j => 1 / ((M + j + 1 : Nat) : Rational) ^ k
  have hAltBound : ∀ r : Nat, -1 ≤ Prefix.prefixSum r a ∧ Prefix.prefixSum r a ≤ 1 := by
    have hSign : ∀ m : Nat, (-1 : Rational) ^ m = 1 ∨ (-1 : Rational) ^ m = -1 := by
      intro m; induction m with
      | zero => exact Or.inl rfl
      | succ s ih =>
          rcases ih with h | h
          · exact Or.inr (by rw [pow_succ, h]; ring1)
          · exact Or.inl (by rw [pow_succ, h]; ring1)
    have hExact : ∀ r : Nat,
        Prefix.prefixSum r a = if r % 2 = 0 then 0 else (-1 : Rational) ^ M := by
      intro r; induction r with
      | zero => rfl
      | succ s ih =>
          rw [Prefix.prefixSum_succ_last, ih]
          by_cases hEven : s % 2 = 0
          · have hOdd : (s + 1) % 2 ≠ 0 := by omega0
            rw [ite_eq_left hEven, ite_eq_right hOdd, _root_.zero_add]
            have hPow : (-1 : Rational) ^ (M + s) = (-1 : Rational) ^ M := by
              rw [pow_add_rat]
              have hS : (-1 : Rational) ^ s = 1 := by
                have h2 : s = 2 * (s / 2) := by omega0
                rw [h2]
                induction (s / 2) with
                | zero => rfl
                | succ t ihT =>
                    have hT : 2 * (t + 1) = (2 * t + 1) + 1 := by omega0
                    rw [hT, pow_succ, pow_succ, ihT]; ring1
              rw [hS, _root_.mul_one]
            exact hPow
          · have hEven1 : (s + 1) % 2 = 0 := by omega0
            rw [ite_eq_right hEven, ite_eq_left hEven1]
            have hPow : (-1 : Rational) ^ (M + s) = -((-1 : Rational) ^ M) := by
              rw [pow_add_rat]
              have hS : (-1 : Rational) ^ s = -1 := by
                have h2 : s = 2 * (s / 2) + 1 := by omega0
                rw [h2, pow_succ]
                have hEv : (-1 : Rational) ^ (2 * (s / 2)) = 1 := by
                  induction (s / 2) with
                  | zero => rfl
                  | succ t ihT =>
                      have hT : 2 * (t + 1) = (2 * t + 1) + 1 := by omega0
                      rw [hT, pow_succ, pow_succ, ihT]; ring1
                rw [hEv]; ring1
              rw [hS]; ring1
            change (-1 : Rational) ^ M + (-1 : Rational) ^ (M + s) = 0
            rw [hPow]; ring1
    intro r
    rw [hExact r]
    by_cases hEv : r % 2 = 0
    · rw [ite_eq_left hEv]; exact ⟨by decide +kernel, by decide +kernel⟩
    · rw [ite_eq_right hEv]
      rcases hSign M with h | h <;> rw [h] <;> exact ⟨by decide +kernel, by decide +kernel⟩
  rw [abel_summation a b d]
  have hbNonneg : ∀ j, 0 ≤ b j := fun j =>
    Field.div_nonneg_direct (by decide +kernel) (rat_pow_pos (natCast_rat_pos (by omega0)) k).le
  have hbDec : ∀ j, 0 ≤ b j - b (j + 1) := fun j => by
    apply rat_sub_nonneg_of_le
    apply Field.div_le_div_of_nonneg_left_direct (by decide +kernel)
      (rat_pow_pos (natCast_rat_pos (by omega0)) k)
    exact Arithmetic.pow_le_pow_direct (natCast_rat_nonneg (M + j + 1))
      (natCast_le_direct (by omega0)) k
  have hSumUpper : Prefix.prefixSum d (fun j => Prefix.prefixSum (j + 1) a * (b j - b (j + 1))) ≤
      b 0 - b d := by
    rw [← prefixSum_telescope_gen b d]
    apply prefixSum_le_prefixSum_rat
    intro j _
    have h := Arithmetic.mul_le_mul_of_nonneg_right_direct (hAltBound (j + 1)).2 (hbDec j)
    rwa [_root_.one_mul] at h
  have hSumLower : -(b 0 - b d) ≤
      Prefix.prefixSum d (fun j => Prefix.prefixSum (j + 1) a * (b j - b (j + 1))) := by
    have hNeg : -(b 0 - b d) = Prefix.prefixSum d (fun j => (-1 : Rational) * (b j - b (j + 1))) := by
      rw [← prefixSum_telescope_gen b d, prefixSum_scale_gen (-1 : Rational)]; ring1
    rw [hNeg]
    apply prefixSum_le_prefixSum_rat
    intro j _
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct (hAltBound (j + 1)).1 (hbDec j)
  have hLastUpper : Prefix.prefixSum d a * b d ≤ b d := by
    have h := Arithmetic.mul_le_mul_of_nonneg_right_direct (hAltBound d).2 (hbNonneg d)
    rwa [_root_.one_mul] at h
  have hLastLower : -(b d) ≤ Prefix.prefixSum d a * b d := by
    have h := Arithmetic.mul_le_mul_of_nonneg_right_direct (hAltBound d).1 (hbNonneg d)
    have hEq : (-1 : Rational) * b d = -(b d) := by ring1
    rwa [hEq] at h
  have hB0 : b 0 = 1 / ((M + 1 : Nat) : Rational) ^ k := by
    change 1 / ((M + 0 + 1 : Nat) : Rational) ^ k = _
    rw [Nat.add_zero]
  constructor
  · have hAdd := Arithmetic.add_le_add_direct hLastLower hSumLower
    have hEq : -(b d) + -(b 0 - b d) = -(b 0) := by ring1
    rw [hEq, hB0] at hAdd; exact hAdd
  · have hAdd := Arithmetic.add_le_add_direct hLastUpper hSumUpper
    have hEq : b d + (b 0 - b d) = b 0 := by ring1
    rw [hEq, hB0] at hAdd; exact hAdd

/-! ### Exact Box-Arithmetic finite Euler product theorem in `ℚ` -/

private theorem prime_dvd_pow_iff {p q : Nat} (hq : NumberTheory.Prime q) :
    ∀ e : Nat, q ∣ p ^ e → e ≥ 1 ∧ q ∣ p
  | 0, h => by
      rw [Nat.pow_zero] at h
      exact False.elim (hq.not_dvd_one h)
  | e + 1, h => by
      rw [Nat.pow_succ] at h
      by_cases hqp : q ∣ p
      · exact ⟨by omega0, hqp⟩
      · have hL : q ∣ p ^ e := by
          rw [Nat.mul_comm] at h
          exact Prime.Factor.prime_dvd_right_of_dvd_mul_of_not_dvd hq hqp h
        exact ⟨by omega0, (prime_dvd_pow_iff hq e hL).2⟩

private theorem prime_dvd_pow_of_ne {p q : Nat} (hp : NumberTheory.Prime p)
    (hq : NumberTheory.Prime q) (hne : q ≠ p) (e : Nat) : ¬ q ∣ p ^ e := by
  intro h
  have hqp := (prime_dvd_pow_iff hq e h).2
  exact Prime.not_dvd_of_ne hq hp hne hqp

private theorem coprime_pow_dvd_cancel {p q : Nat} (hp : NumberTheory.Prime p)
    (hq : NumberTheory.Prime q) (hne : q ≠ p) :
    ∀ (e n : Nat), p ^ e ∣ n → ∀ m : Nat, q ^ m ∣ n ↔ q ^ m ∣ n / p ^ e := by
  intro e n hpe m
  have hMul : (n / p ^ e) * p ^ e = n := Division.div_mul_cancel hpe
  constructor
  · intro hqm
    -- Induction on `e` peeling off one `p` at a time via Euclid's lemma for `q^m`
    have hPeel : ∀ (k a : Nat), q ^ k ∣ a * p ^ e → q ^ k ∣ a := by
      intro k
      induction k with
      | zero => intro _ _; rw [Nat.pow_zero]; exact Nat.one_dvd _
      | succ k' ih =>
          intro a hDvd
          have hqDvd : q ∣ a * p ^ e := Divisibility.trans ⟨q ^ k', by rw [Nat.pow_succ, Nat.mul_comm]⟩ hDvd
          have hqDvdA : q ∣ a := by
            rw [Nat.mul_comm] at hqDvd
            exact Prime.Factor.prime_dvd_right_of_dvd_mul_of_not_dvd hq
              (prime_dvd_pow_of_ne hp hq hne e) hqDvd
          rcases hqDvdA with ⟨a', ha'⟩
          have hStep : q ^ k' ∣ a' * p ^ e := by
            rw [ha'] at hDvd
            rcases hDvd with ⟨c, hc⟩
            refine ⟨c, ?_⟩
            have hqPos : 0 < q := hq.pos
            have hEq : q * (a' * p ^ e) = q * (q ^ k' * c) := by
              have h1 : q * (a' * p ^ e) = q * a' * p ^ e := by ring1
              have h2 : q * (q ^ k' * c) = q ^ (k' + 1) * c := by rw [Nat.pow_succ]; ring1
              rw [h1, h2]; exact hc
            exact Nat.eq_of_mul_eq_mul_left hqPos hEq
          rcases ih a' hStep with ⟨d, hd⟩
          refine ⟨d, ?_⟩
          rw [ha', hd, Nat.pow_succ]; ring1
    rw [← hMul] at hqm
    exact hPeel m (n / p ^ e) hqm
  · intro hqm
    rw [← hMul]
    rcases hqm with ⟨c, hc⟩
    exact ⟨c * p ^ e, by rw [hc, Nat.mul_assoc]⟩

private theorem prefixSum_atMostOne_indicator (f : Nat → Int) :
    ∀ m : Nat, (∀ j, j < m → f j = 0 ∨ f j = 1) →
      (∀ j1 j2, j1 < m → j2 < m → f j1 = 1 → f j2 = 1 → j1 = j2) →
      (Prefix.prefixSum m f = 0 ∨ Prefix.prefixSum m f = 1) ∧
        (Prefix.prefixSum m f = 1 ↔ ∃ j, j < m ∧ f j = 1)
  | 0, _, _ => ⟨Or.inl rfl, ⟨(fun h => by cases h), (fun ⟨_, hj, _⟩ => False.elim (Nat.not_lt_zero _ hj))⟩⟩
  | m + 1, h01, hUniq => by
      have ih := prefixSum_atMostOne_indicator f m
        (fun j hj => h01 j (Nat.lt_succ_of_lt hj))
        (fun j1 j2 h1 h2 => hUniq j1 j2 (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2))
      rw [Prefix.prefixSum_succ_last]
      rcases h01 m (Nat.lt_succ_self m) with hm0 | hm1
      · rw [hm0, Int.add_zero]
        refine ⟨ih.1, ?_⟩
        constructor
        · intro h1
          rcases ih.2.mp h1 with ⟨j, hj, hfj⟩
          exact ⟨j, Nat.lt_succ_of_lt hj, hfj⟩
        · rintro ⟨j, hj, hfj⟩
          apply ih.2.mpr
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
          | inl hlt => exact ⟨j, hlt, hfj⟩
          | inr heq => subst heq; rw [hm0] at hfj; cases hfj
      · rw [hm1]
        have hPrev0 : Prefix.prefixSum m f = 0 := by
          rcases ih.1 with h0 | h1
          · exact h0
          · rcases ih.2.mp h1 with ⟨j, hj, hfj⟩
            have hEq := hUniq j m (Nat.lt_succ_of_lt hj) (Nat.lt_succ_self m) hfj hm1
            exact False.elim (Nat.ne_of_lt hj hEq)
        rw [hPrev0, Int.zero_add]
        exact ⟨Or.inr rfl, ⟨(fun _ => ⟨m, Nat.lt_succ_self m, hm1⟩), (fun _ => rfl)⟩⟩

private theorem exists_exact_pow_val (p n : Nat) :
    ∀ m : Nat, (¬ p ^ m ∣ n) ↔ ∃ j, j < m ∧ p ^ j ∣ n ∧ ¬ p ^ (j + 1) ∣ n
  | 0 => by
      rw [Nat.pow_zero]
      exact ⟨(fun h => False.elim (h (Nat.one_dvd n))), (fun ⟨_, hj, _⟩ => False.elim (Nat.not_lt_zero _ hj))⟩
  | m + 1 => by
      constructor
      · intro hNot
        by_cases hm : p ^ m ∣ n
        · exact ⟨m, Nat.lt_succ_self m, hm, hNot⟩
        · rcases (exists_exact_pow_val p n m).mp hm with ⟨j, hj, h1, h2⟩
          exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
      · rintro ⟨j, hj, _, hNot⟩ hDvd
        have hLe : j + 1 ≤ m + 1 := Nat.succ_le_of_lt hj
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hLe
        have hStep : p ^ (j + 1) ∣ p ^ (m + 1) := by
          refine ⟨p ^ d, ?_⟩
          rw [← Nat.pow_add, ← hd]
        exact hNot (Divisibility.trans hStep hDvd)

private theorem coeff_geomBoxProd :
    ∀ (ps : List Nat), (∀ p ∈ ps, NumberTheory.Prime p) → ps.Nodup →
      ∀ (K n : Nat), 1 ≤ n →
        ((geomBoxProd ps K).coeff (Box.ofNat n) = 0 ∨
          (geomBoxProd ps K).coeff (Box.ofNat n) = 1) ∧
        ((geomBoxProd ps K).coeff (Box.ofNat n) = 1 ↔
          (∀ q, NumberTheory.Prime q → q ∣ n → q ∈ ps) ∧
          (∀ p ∈ ps, ¬ p ^ (K + 1) ∣ n))
  | [], _, _, K, n, hn1 => by
      change ((natBox 1).coeff (Box.ofNat n) = 0 ∨ (natBox 1).coeff (Box.ofNat n) = 1) ∧
        ((natBox 1).coeff (Box.ofNat n) = 1 ↔ _)
      rw [coeff_natBox 1 n]
      cases Nat.lt_or_eq_of_le hn1 with
      | inr h1 =>
          subst h1
          rw [ite_eq_left rfl]
          exact ⟨Or.inr rfl, ⟨fun _ => ⟨fun q hq hd => False.elim (hq.not_dvd_one hd),
            fun _ hm => by cases hm⟩, fun _ => rfl⟩⟩
      | inl hGt =>
          have hNe : n ≠ 1 := by omega0
          rw [ite_eq_right hNe]
          refine ⟨Or.inl rfl, ⟨fun h => (by cases h), fun h => ?_⟩⟩
          have hFac := Prime.Factor.compute n (by omega0)
          have hMem := h.1 hFac.factor hFac.factorPrime hFac.factorDivides
          cases hMem
  | p :: ps, hPrimes, hNodup, K, n, hn1 => by
      have hp : NumberTheory.Prime p := hPrimes p List.mem_cons_self
      have hps : ∀ q ∈ ps, NumberTheory.Prime q := fun q hq => hPrimes q (List.mem_cons_of_mem p hq)
      have hNodupParts := List.pairwise_cons.mp hNodup
      have hNotMem : p ∉ ps := fun hm => hNodupParts.1 p hm rfl
      have hSupp : IsNatSupported (geomBoxProd ps K) :=
        isNatSupported_geomBoxProd ps K
          (fun q hq => Nat.le_trans (by decide) (hps q hq).two_le)
      have hCons : geomBoxProd (p :: ps) K =
          Box.caret (geomBoxProd ps K) (primeGeomTrunc p K) := by
        unfold geomBoxProd
        simp only [List.foldl_cons]
        have hFoldInit : ∀ (init : Box) (qs : List Nat),
            qs.foldl (fun acc q => Box.caret acc (primeGeomTrunc q K)) init =
              Box.caret init
                (qs.foldl (fun acc q => Box.caret acc (primeGeomTrunc q K)) (natBox 1)) := by
          intro init qs
          induction qs generalizing init with
          | nil => change init = Box.caret init Box.caretOne; rw [Box.caret_caretOne]
          | cons q qs ihQ =>
              simp only [List.foldl_cons]
              rw [ihQ (Box.caret init (primeGeomTrunc q K)),
                ihQ (Box.caret (natBox 1) (primeGeomTrunc q K)),
                natBox_one, Box.caretOne_caret, Box.caret_assoc]
        rw [hFoldInit, natBox_one, Box.caretOne_caret, Box.caret_comm]
      rw [hCons, coeff_caret_primeGeomTrunc hSupp
        (Nat.le_trans (by decide) hp.two_le) n K]
      let term : Nat → Int := fun j =>
        if p ^ j ∣ n then (geomBoxProd ps K).coeff (Box.ofNat (n / p ^ j)) else 0
      have hTerm01 : ∀ j, term j = 0 ∨ term j = 1 := by
        intro j; dsimp only [term]
        by_cases hDvd : p ^ j ∣ n
        · rw [ite_eq_left hDvd]
          have hQPos : 1 ≤ n / p ^ j := by
            have hMul := Division.div_mul_cancel hDvd
            cases hq : n / p ^ j with
            | zero => rw [hq, Nat.zero_mul] at hMul; omega0
            | succ _ => omega0
          exact (coeff_geomBoxProd ps hps hNodupParts.2 K (n / p ^ j) hQPos).1
        · rw [ite_eq_right hDvd]; exact Or.inl rfl
      have hTermIff : ∀ j, term j = 1 ↔
          p ^ j ∣ n ∧ ¬ p ^ (j + 1) ∣ n ∧
          (∀ q, NumberTheory.Prime q → q ∣ n → q ∈ p :: ps) ∧
          (∀ r ∈ ps, ¬ r ^ (K + 1) ∣ n) := by
        intro j; dsimp only [term]
        by_cases hDvd : p ^ j ∣ n
        · rw [ite_eq_left hDvd]
          have hQPos : 1 ≤ n / p ^ j := by
            have hMul := Division.div_mul_cancel hDvd
            cases hq : n / p ^ j with
            | zero => rw [hq, Nat.zero_mul] at hMul; omega0
            | succ _ => omega0
          have hRecIff := (coeff_geomBoxProd ps hps hNodupParts.2 K (n / p ^ j) hQPos).2
          constructor
          · intro h1
            rcases hRecIff.mp h1 with ⟨hAll, hNoPow⟩
            refine ⟨hDvd, ?_, ?_, ?_⟩
            · intro hSucc
              have hpDvdQ : p ∣ n / p ^ j := by
                rcases hSucc with ⟨c, hc⟩
                refine ⟨c, ?_⟩
                have hPowPos : 0 < p ^ j := Nat.pow_pos hp.pos
                have hMul := Division.div_mul_cancel hDvd
                have hEq : (n / p ^ j) * p ^ j = (p * c) * p ^ j := by
                  rw [hMul, hc, Nat.pow_succ]; ring1
                exact Nat.eq_of_mul_eq_mul_right hPowPos hEq
              exact hNotMem (hAll p hp hpDvdQ)
            · intro q hq hqn
              by_cases hqp : q = p
              · subst hqp; exact List.mem_cons_self
              · have hqDvdQ : q ∣ n / p ^ j := by
                  have hM := Division.div_mul_cancel hDvd
                  rw [← hM, Nat.mul_comm] at hqn
                  exact Prime.Factor.prime_dvd_right_of_dvd_mul_of_not_dvd hq
                    (prime_dvd_pow_of_ne hp hq hqp j) hqn
                exact List.mem_cons_of_mem p (hAll q hq hqDvdQ)
            · intro r hr hPowN
              have hrNe : r ≠ p := fun hEq => hNotMem (hEq ▸ hr)
              exact hNoPow r hr ((coprime_pow_dvd_cancel hp (hps r hr) hrNe j n hDvd (K + 1)).mp hPowN)
          · rintro ⟨_, hNotSucc, hAll, hNoPow⟩
            apply hRecIff.mpr
            refine ⟨?_, ?_⟩
            · intro q hq hqQ
              have hqN : q ∣ n := by
                rw [← Division.div_mul_cancel hDvd]
                rcases hqQ with ⟨c, hc⟩
                exact ⟨c * p ^ j, by rw [hc, Nat.mul_assoc]⟩
              have hMem := hAll q hq hqN
              cases Data.List.Membership.mem_cons.mp hMem with
              | inl hqp =>
                  subst hqp
                  exfalso; apply hNotSucc
                  rcases hqQ with ⟨c, hc⟩
                  refine ⟨c, ?_⟩
                  have hMul := Division.div_mul_cancel hDvd
                  rw [← hMul, hc, Nat.pow_succ]; ring1
              | inr hIn => exact hIn
            · intro r hr hPowQ
              have hrNe : r ≠ p := fun hEq => hNotMem (hEq ▸ hr)
              exact hNoPow r hr ((coprime_pow_dvd_cancel hp (hps r hr) hrNe j n hDvd (K + 1)).mpr hPowQ)
        · rw [ite_eq_right hDvd]
          exact ⟨fun h => (by cases h), fun h => False.elim (hDvd h.1)⟩
      have hUniq : ∀ j1 j2, j1 < K + 1 → j2 < K + 1 → term j1 = 1 → term j2 = 1 → j1 = j2 := by
        intro j1 j2 _ _ h1 h2
        have hp1 := (hTermIff j1).mp h1
        have hp2 := (hTermIff j2).mp h2
        cases Nat.lt_or_ge j1 j2 with
        | inl hLt =>
            exfalso
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hLt)
            have hD : p ^ (j1 + 1) ∣ p ^ j2 := ⟨p ^ d, by rw [← Nat.pow_add, ← hd]⟩
            exact hp1.2.1 (Divisibility.trans hD hp2.1)
        | inr hGe =>
            cases Nat.lt_or_eq_of_le hGe with
            | inr hEq => exact hEq.symm
            | inl hGt =>
                exfalso
                obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hGt)
                have hD : p ^ (j2 + 1) ∣ p ^ j1 := ⟨p ^ d, by rw [← Nat.pow_add, ← hd]⟩
                exact hp2.2.1 (Divisibility.trans hD hp1.1)
      have hRes := prefixSum_atMostOne_indicator term (K + 1) (fun j _ => hTerm01 j) hUniq
      refine ⟨hRes.1, ?_⟩
      constructor
      · intro h1
        rcases hRes.2.mp h1 with ⟨j, hj, htj⟩
        rcases (hTermIff j).mp htj with ⟨h1, h2, hAll, hNoPs⟩
        refine ⟨hAll, fun r hr => ?_⟩
        cases Data.List.Membership.mem_cons.mp hr with
        | inl hEq =>
            subst hEq
            exact (exists_exact_pow_val r n (K + 1)).mpr ⟨j, hj, h1, h2⟩
        | inr hIn => exact hNoPs r hIn
      · rintro ⟨hAll, hNoAll⟩
        apply hRes.2.mpr
        have hNoP : ¬ p ^ (K + 1) ∣ n := hNoAll p List.mem_cons_self
        rcases (exists_exact_pow_val p n (K + 1)).mp hNoP with ⟨j, hj, h1, h2⟩
        exact ⟨j, hj, (hTermIff j).mpr ⟨h1, h2, hAll, fun r hr => hNoAll r (List.mem_cons_of_mem p hr)⟩⟩

private theorem nodup_filter_rat {α : Type*} (p : α → Bool) :
    ∀ {xs : List α}, xs.Nodup → (xs.filter p).Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
      have hP := List.pairwise_cons.mp h
      cases hx : p x with
      | true =>
          rw [Data.List.Filter.filter_cons_of_pos hx]
          exact List.pairwise_cons.mpr ⟨fun y hy => hP.1 y (Data.List.Filter.mem_filter.mp hy).1,
            nodup_filter_rat p hP.2⟩
      | false =>
          rw [Data.List.Filter.filter_cons_of_neg (by rw [hx]; intro hc; cases hc)]
          exact nodup_filter_rat p hP.2

/-- Every coefficient of the truncated Euler product box `eulerBoxTrunc P K` at `[n]` (`n ≥ 1`)
is `0` or `1`. -/
public theorem coeff_eulerBoxTrunc_zero_or_one {P K n : Nat} (hn : 1 ≤ n) :
    (eulerBoxTrunc P K).coeff (Box.ofNat n) = 0 ∨
      (eulerBoxTrunc P K).coeff (Box.ofNat n) = 1 := by
  unfold eulerBoxTrunc
  have hNodup : (primesUpTo P).Nodup :=
    nodup_filter_rat isPrimeBool (Data.List.Range.Nodup.range_nodup (P + 1))
  exact (coeff_geomBoxProd (primesUpTo P)
    (fun _ hp => (mem_primesUpTo.mp hp).2) hNodup K n hn).1

/-- **Exact characterization of `eulerBoxTrunc P K`**: for every `n ≥ 1`,
`(eulerBoxTrunc P K).coeff [n] = 1` iff every prime dividing `n` is `≤ P` and no `p^(K+1)`
(`p ≤ P` prime) divides `n`. -/
public theorem coeff_eulerBoxTrunc_eq_one_iff {P K n : Nat} (hn : 1 ≤ n) :
    (eulerBoxTrunc P K).coeff (Box.ofNat n) = 1 ↔
      (∀ q, NumberTheory.Prime q → q ∣ n → q ≤ P) ∧
      (∀ p, p ≤ P → NumberTheory.Prime p → ¬ p ^ (K + 1) ∣ n) := by
  unfold eulerBoxTrunc
  have hNodup : (primesUpTo P).Nodup :=
    nodup_filter_rat isPrimeBool (Data.List.Range.Nodup.range_nodup (P + 1))
  have hG := (coeff_geomBoxProd (primesUpTo P)
    (fun _ hp => (mem_primesUpTo.mp hp).2) hNodup K n hn).2
  constructor
  · intro hC
    rcases hG.mp hC with ⟨h1, h2⟩
    exact ⟨fun q hq hd => (mem_primesUpTo.mp (h1 q hq hd)).1,
      fun p hp hP => h2 p (mem_primesUpTo.mpr ⟨hp, hP⟩)⟩
  · rintro ⟨h1, h2⟩
    exact hG.mpr ⟨fun q hq hd => mem_primesUpTo.mpr ⟨h1 q hq hd, hq⟩,
      fun p hp => let ⟨hle, hP⟩ := mem_primesUpTo.mp hp; h2 p hle hP⟩

private theorem two_pow_le_pow_rat {p : Nat} (hp : 2 ≤ p) : ∀ k : Nat, 2 ^ k ≤ p ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.mul_le_mul (two_pow_le_pow_rat hp k) hp

/-- For every `1 ≤ n ≤ P` and `n < 2 ^ (K + 1)`, `(eulerBoxTrunc P K).coeff [n] = 1`
(exponentially sharp in `K`). -/
public theorem coeff_eulerBoxTrunc_eq_one {P K n : Nat} (hn1 : 1 ≤ n) (hnP : n ≤ P)
    (hnK : n < 2 ^ (K + 1)) :
    (eulerBoxTrunc P K).coeff (Box.ofNat n) = 1 := by
  apply (coeff_eulerBoxTrunc_eq_one_iff hn1).mpr
  refine ⟨fun q _ hDvd => Nat.le_trans (Divisibility.le_of_dvd hn1 hDvd) hnP,
    fun p _ hP hDvd => ?_⟩
  have hGe := two_pow_le_pow_rat hP.two_le (K + 1)
  have hLe := Divisibility.le_of_dvd hn1 hDvd
  exact Nat.not_lt_of_le (Nat.le_trans hGe hLe) hnK

/-- Finite rational inverse Euler factor product `∏_{p ≤ P} (1 - χ(p) / p^k)`. -/
@[expose] public def eulerProdAnti {q : Nat} (χ : DirichletChar q Rational) (P k : Nat) : Rational :=
  (primesUpTo P).foldl
    (fun acc p => acc * (1 - χ.val p / ((p : Nat) : Rational) ^ k)) 1

/-- Finite rational geometric Euler product `∏_{p ≤ P} (∑_{j=0}^K (χ(p) / p^k)^j)`. -/
@[expose] public def eulerProdGeom {q : Nat} (χ : DirichletChar q Rational) (P K k : Nat) : Rational :=
  (primesUpTo P).foldl
    (fun acc p => acc * Prefix.prefixSum (K + 1) (fun j => (χ.val p / ((p : Nat) : Rational) ^ k) ^ j)) 1

private theorem char_div_pow_mul {q : Nat} (χ : DirichletChar q Rational) (k m n : Nat) :
    χ.val (m * n) / ((m * n : Nat) : Rational) ^ k =
      (χ.val m / ((m : Nat) : Rational) ^ k) * (χ.val n / ((n : Nat) : Rational) ^ k) := by
  rw [χ.val_mul, NatCast.mul, mul_pow_direct]
  change (χ.val m * χ.val n) * (((m : Nat) : Rational) ^ k * ((n : Nat) : Rational) ^ k)⁻¹ =
    (χ.val m * (((m : Nat) : Rational) ^ k)⁻¹) * (χ.val n * (((n : Nat) : Rational) ^ k)⁻¹)
  by_cases hm : ((m : Nat) : Rational) ^ k = 0
  · rw [hm, MulZeroClass.zero_mul]
    have hInv0 : (0 : Rational)⁻¹ = 0 := rfl
    rw [hInv0]; ring1
  · by_cases hn : ((n : Nat) : Rational) ^ k = 0
    · rw [hn, MulZeroClass.mul_zero]
      have hInv0 : (0 : Rational)⁻¹ = 0 := rfl
      rw [hInv0]; ring1
    · have hProdNZ : ((m : Nat) : Rational) ^ k * ((n : Nat) : Rational) ^ k ≠ 0 := by
        intro h
        have hMul := congrArg ((((m : Nat) : Rational) ^ k)⁻¹ * ·) h
        have hInv := inv_mul_cancel (((m : Nat) : Rational) ^ k) hm
        have hL : (((m : Nat) : Rational) ^ k)⁻¹ *
            (((m : Nat) : Rational) ^ k * ((n : Nat) : Rational) ^ k) =
            ((n : Nat) : Rational) ^ k := by
          calc _ = ((((m : Nat) : Rational) ^ k)⁻¹ * ((m : Nat) : Rational) ^ k) *
                ((n : Nat) : Rational) ^ k := by ring1
            _ = 1 * ((n : Nat) : Rational) ^ k := by rw [hInv]
            _ = ((n : Nat) : Rational) ^ k := _root_.one_mul _
        have hR : (((m : Nat) : Rational) ^ k)⁻¹ * 0 = 0 := by ring1
        rw [hL, hR] at hMul; exact hn hMul
      apply mul_right_cancel_of_ne hProdNZ
      have hInvProd := inv_mul_cancel _ hProdNZ
      have hInvM := inv_mul_cancel _ hm
      have hInvN := inv_mul_cancel _ hn
      calc
        (χ.val m * χ.val n) * (((m : Nat) : Rational) ^ k * ((n : Nat) : Rational) ^ k)⁻¹ *
            (((m : Nat) : Rational) ^ k * ((n : Nat) : Rational) ^ k) =
          (χ.val m * χ.val n) *
            ((((m : Nat) : Rational) ^ k * ((n : Nat) : Rational) ^ k)⁻¹ *
              (((m : Nat) : Rational) ^ k * ((n : Nat) : Rational) ^ k)) := by ring1
        _ = χ.val m * χ.val n := by rw [hInvProd, _root_.mul_one]
        _ = (χ.val m * ((((m : Nat) : Rational) ^ k)⁻¹ * ((m : Nat) : Rational) ^ k)) *
              (χ.val n * ((((n : Nat) : Rational) ^ k)⁻¹ * ((n : Nat) : Rational) ^ k)) := by
            rw [hInvM, hInvN, _root_.mul_one, _root_.mul_one]
        _ = (χ.val m * (((m : Nat) : Rational) ^ k)⁻¹) * (χ.val n * (((n : Nat) : Rational) ^ k)⁻¹) *
              (((m : Nat) : Rational) ^ k * ((n : Nat) : Rational) ^ k) := by ring1

private theorem char_div_pow_one {q : Nat} (χ : DirichletChar q Rational) (k : Nat) :
    χ.val 1 / ((1 : Nat) : Rational) ^ k = 1 := by
  rw [χ.val_one]
  have hOne : ((1 : Nat) : Rational) ^ k = 1 := by
    induction k with
    | zero => rfl
    | succ s ih => rw [pow_succ, ih]; ring1
  rw [hOne]
  have h := div_mul_cancel_of_ne (1 : Rational) 1 (by decide +kernel)
  rwa [_root_.mul_one] at h

/-- **Exact finite Euler-Möbius product identity in `ℚ`** (direct corollary of
`finite_euler_product_eval`):
`(∏_{p ≤ P} (1 - χ(p) / p^k)) * L_N(k, χ) = evalNatBox (χ(·) / ·^k) (mobiusBoxUpTo P ∧ zetaTrunc N)`. -/
public theorem eulerProdAnti_mul_dirichletLPartial {q : Nat} (χ : DirichletChar q Rational)
    (P N k : Nat) :
    eulerProdAnti χ P k * dirichletLPartial χ N k =
      evalNatBox (fun n => χ.val n / ((n : Nat) : Rational) ^ k)
        (Box.caret (mobiusBoxUpTo P) (zetaTrunc N)) :=
  finite_euler_product_eval (fun n => χ.val n / ((n : Nat) : Rational) ^ k)
    (char_div_pow_one χ k) (char_div_pow_mul χ k) P N

/-- `eulerProdGeom χ P K k` is literally `evalNatBox (χ(·) / ·^k) (eulerBoxTrunc P K)`. -/
public theorem eulerProdGeom_eq_evalNatBox {q : Nat} (χ : DirichletChar q Rational)
    (P K k : Nat) :
    eulerProdGeom χ P K k =
      evalNatBox (fun n => χ.val n / ((n : Nat) : Rational) ^ k)
        (eulerBoxTrunc P K) := by
  set φ : Nat → Rational := fun n => χ.val n / ((n : Nat) : Rational) ^ k
  have hOne : φ 1 = 1 := char_div_pow_one χ k
  have hMul : ∀ m n, φ (m * n) = φ m * φ n := char_div_pow_mul χ k
  have hGeomEval : ∀ p : Nat,
      evalNatBox φ (primeGeomTrunc p K) =
        Prefix.prefixSum (K + 1) (fun j => (φ p) ^ j) := by
    intro p
    have go : ∀ m : Nat,
        evalNatBox φ (primeGeomTrunc p m) =
          Prefix.prefixSum (m + 1) (fun j => (φ p) ^ j) := by
      intro m; induction m with
      | zero =>
          unfold primeGeomTrunc Box.geomBox
          change evalNatBox φ (natBox 1) = _
          rw [evalNatBox_natBox, hOne,
            Prefix.prefixSum_succ, Prefix.prefixSum_zero, pow_zero, _root_.add_zero]
      | succ s ih =>
          unfold primeGeomTrunc Box.geomBox
          change evalNatBox φ
            (primeGeomTrunc p s + Box.wrap (Box.iterOp Box.mul (Box.ofNat 1) (Box.ofNat p) (s + 1))) = _
          rw [iterOp_mul_ofNat p (s + 1)]
          change evalNatBox φ (primeGeomTrunc p s + natBox (p ^ (s + 1))) = _
          rw [evalNatBox_add, ih, evalNatBox_natBox, Prefix.prefixSum_succ_last (s + 1)]
          have hPow : ∀ e : Nat, φ (p ^ e) = (φ p) ^ e := by
            intro e; induction e with
            | zero => rw [Nat.pow_zero, pow_zero, hOne]
            | succ t ihT => rw [Nat.pow_succ, pow_succ, hMul, ihT]
          rw [hPow (s + 1)]
    exact go K
  have hProd : ∀ ps : List Nat, (∀ p ∈ ps, 1 ≤ p) →
      ps.foldl (fun acc p => acc * Prefix.prefixSum (K + 1) (fun j => (φ p) ^ j)) (1 : Rational) =
        evalNatBox φ (geomBoxProd ps K) := by
    intro ps
    induction ps with
    | nil =>
        intro _
        change (1 : Rational) = evalNatBox φ (natBox 1)
        rw [evalNatBox_natBox, hOne]
    | cons p ps ih =>
        intro h1
        have hps1 : ∀ r ∈ ps, 1 ≤ r := fun r hr => h1 r (List.mem_cons_of_mem p hr)
        have hFoldInit : ∀ (init : Rational) (qs : List Nat),
            qs.foldl (fun acc r => acc * Prefix.prefixSum (K + 1) (fun j => (φ r) ^ j)) init =
              init * qs.foldl (fun acc r => acc * Prefix.prefixSum (K + 1) (fun j => (φ r) ^ j)) 1 := by
          intro init qs
          induction qs generalizing init with
          | nil => rw [List.foldl_nil, List.foldl_nil, _root_.mul_one]
          | cons r qs ihQ =>
              simp only [List.foldl_cons]
              rw [ihQ (init * _), ihQ (1 * _), _root_.one_mul, _root_.mul_assoc]
        have hCons : geomBoxProd (p :: ps) K =
            Box.caret (geomBoxProd ps K) (primeGeomTrunc p K) := by
          unfold geomBoxProd
          simp only [List.foldl_cons]
          have hFI : ∀ (init : Box) (qs : List Nat),
              qs.foldl (fun acc r => Box.caret acc (primeGeomTrunc r K)) init =
                Box.caret init
                  (qs.foldl (fun acc r => Box.caret acc (primeGeomTrunc r K)) (natBox 1)) := by
            intro init qs; induction qs generalizing init with
            | nil => change init = Box.caret init Box.caretOne; rw [Box.caret_caretOne]
            | cons r qs ihQ =>
                simp only [List.foldl_cons]
                rw [ihQ (Box.caret init _), ihQ (Box.caret (natBox 1) _),
                  natBox_one, Box.caretOne_caret, Box.caret_assoc]
          rw [hFI, natBox_one, Box.caretOne_caret, Box.caret_comm]
        simp only [List.foldl_cons]
        rw [hFoldInit, _root_.one_mul, ih hps1, hCons,
          evalNatBox_caret φ hMul (isNatSupported_geomBoxProd ps K hps1)
            (isNatSupported_primeGeomTrunc (h1 p List.mem_cons_self) K),
          hGeomEval p, _root_.mul_comm]
  exact hProd (primesUpTo P)
    (fun _ hp => Nat.le_trans (by decide : 1 ≤ 2) (mem_primesUpTo.mp hp).2.two_le)

/-- **Exact finite Euler product annihilation in `ℚ`** (from `Box.antiBox_geom_annihilate`):
`(∏_{p ≤ P} (1 - χ(p) / p^k)) * (∏_{p ≤ P} ∑_{j=0}^K (χ(p) / p^k)^j) =
  ∏_{p ≤ P} (1 - (χ(p) / p^k)^(K + 1))`. -/
public theorem eulerProdAnti_mul_eulerProdGeom {q : Nat} (χ : DirichletChar q Rational)
    (P K k : Nat) :
    eulerProdAnti χ P k * eulerProdGeom χ P K k =
      (primesUpTo P).foldl
        (fun acc p => acc * (1 - (χ.val p / ((p : Nat) : Rational) ^ k) ^ (K + 1))) 1 := by
  set φ : Nat → Rational := fun n => χ.val n / ((n : Nat) : Rational) ^ k
  have hOne : φ 1 = 1 := char_div_pow_one χ k
  have hMul : ∀ m n, φ (m * n) = φ m * φ n := char_div_pow_mul χ k
  have hPow : ∀ (p e : Nat), φ (p ^ e) = (φ p) ^ e := by
    intro p e; induction e with
    | zero => rw [Nat.pow_zero, pow_zero, hOne]
    | succ s ih => rw [Nat.pow_succ, pow_succ, hMul, ih]
  have hPair : ∀ ps : List Nat,
      ps.foldl (fun acc p => acc * (1 - φ p)) (1 : Rational) *
        ps.foldl (fun acc p => acc * Prefix.prefixSum (K + 1) (fun j => (φ p) ^ j)) (1 : Rational) =
      ps.foldl (fun acc p => acc * (1 - (φ p) ^ (K + 1))) (1 : Rational) := by
    intro ps
    have hFI : ∀ (f : Nat → Rational) (init : Rational) (qs : List Nat),
        qs.foldl (fun acc p => acc * f p) init =
          init * qs.foldl (fun acc p => acc * f p) 1 := by
      intro f init qs
      induction qs generalizing init with
      | nil => rw [List.foldl_nil, List.foldl_nil, _root_.mul_one]
      | cons r qs ihQ =>
          simp only [List.foldl_cons]
          rw [ihQ (init * f r), ihQ (1 * f r), _root_.one_mul, _root_.mul_assoc]
    induction ps with
    | nil => change (1 : Rational) * 1 = 1; ring1
    | cons p ps ih =>
        simp only [List.foldl_cons]
        rw [hFI (fun r => 1 - φ r), hFI (fun r => Prefix.prefixSum (K + 1) (fun j => (φ r) ^ j)),
          hFI (fun r => 1 - (φ r) ^ (K + 1)), _root_.one_mul, _root_.one_mul, _root_.one_mul]
        have hFactor : (1 - φ p) * Prefix.prefixSum (K + 1) (fun j => (φ p) ^ j) =
            1 - (φ p) ^ (K + 1) := by
          have hTel : ∀ m : Nat, (1 - φ p) * Prefix.prefixSum (m + 1) (fun j => (φ p) ^ j) =
              1 - (φ p) ^ (m + 1) := by
            intro m; induction m with
            | zero =>
                rw [Prefix.prefixSum_succ, Prefix.prefixSum_zero, pow_zero, pow_one]; ring1
            | succ s ihS =>
                rw [Prefix.prefixSum_succ_last, _root_.mul_add, ihS, pow_succ]; ring1
          exact hTel K
        calc
          ((1 - φ p) * ps.foldl (fun acc r => acc * (1 - φ r)) 1) *
              (Prefix.prefixSum (K + 1) (fun j => (φ p) ^ j) *
                ps.foldl (fun acc r => acc * Prefix.prefixSum (K + 1) (fun j => (φ r) ^ j)) 1) =
            ((1 - φ p) * Prefix.prefixSum (K + 1) (fun j => (φ p) ^ j)) *
              (ps.foldl (fun acc r => acc * (1 - φ r)) 1 *
                ps.foldl (fun acc r => acc * Prefix.prefixSum (K + 1) (fun j => (φ r) ^ j)) 1) := by
              ring1
          _ = (1 - (φ p) ^ (K + 1)) * ps.foldl (fun acc r => acc * (1 - (φ r) ^ (K + 1))) 1 := by
              rw [hFactor, ih]
  exact hPair (primesUpTo P)

private def natRecon (A : Box) : Nat → Box
  | 0 => 0
  | m + 1 => natRecon A m + Box.singleton (Box.ofNat (m + 1)) (A.coeff (Box.ofNat (m + 1)))

private theorem evalNatBox_bound_of_coeffs (φ : Nat → Rational) (A : Box)
    (hSupp : IsNatSupported A) (M : Nat)
    (hSupport : ∀ n, M < n → A.coeff (Box.ofNat n) = 0) :
    evalNatBox φ A =
      Prefix.prefixSum M (fun j => (A.coeff (Box.ofNat (j + 1)) : Rational) * φ (j + 1)) := by
  have hReconCoeff : ∀ (m : Nat) (b : Box),
      (natRecon A m).coeff b =
        if 1 ≤ boxToNat b ∧ boxToNat b ≤ m ∧ b = Box.ofNat (boxToNat b) then A.coeff b else 0 := by
    intro m
    induction m with
    | zero =>
        intro b
        unfold natRecon
        rw [Box.coeff_zero]
        have hNo : ¬ (1 ≤ boxToNat b ∧ boxToNat b ≤ 0 ∧ b = Box.ofNat (boxToNat b)) :=
          fun h => Nat.not_lt_zero 0 (Nat.lt_of_lt_of_le h.1 h.2.1)
        rw [ite_eq_right hNo]
    | succ s ih =>
        intro b
        unfold natRecon
        rw [Box.coeff_add, ih b, Box.coeff_singleton]
        by_cases hb : b = Box.ofNat (s + 1)
        · subst hb
          have hBt : boxToNat (Box.ofNat (s + 1)) = s + 1 := boxToNat_ofNat (s + 1)
          have hNotLt : ¬ (1 ≤ boxToNat (Box.ofNat (s + 1)) ∧ boxToNat (Box.ofNat (s + 1)) ≤ s ∧
              Box.ofNat (s + 1) = Box.ofNat (boxToNat (Box.ofNat (s + 1)))) := by
            rw [hBt]; exact fun h => Nat.not_succ_le_self s h.2.1
          have hIn : 1 ≤ boxToNat (Box.ofNat (s + 1)) ∧ boxToNat (Box.ofNat (s + 1)) ≤ s + 1 ∧
              Box.ofNat (s + 1) = Box.ofNat (boxToNat (Box.ofNat (s + 1))) := by
            rw [hBt]; exact ⟨Nat.succ_pos s, Nat.le_refl _, rfl⟩
          rw [ite_eq_right hNotLt, ite_eq_left rfl, ite_eq_left hIn, Int.zero_add]
        · rw [ite_eq_right hb, Int.add_zero]
          by_cases h1 : 1 ≤ boxToNat b
          · by_cases hLe : boxToNat b ≤ s
            · by_cases hEq : b = Box.ofNat (boxToNat b)
              · rw [ite_eq_left ⟨h1, hLe, hEq⟩, ite_eq_left ⟨h1, Nat.le_succ_of_le hLe, hEq⟩]
              · rw [ite_eq_right (fun h => hEq h.2.2), ite_eq_right (fun h => hEq h.2.2)]
            · have hNotPrev : ¬ (1 ≤ boxToNat b ∧ boxToNat b ≤ s ∧ b = Box.ofNat (boxToNat b)) :=
                fun h => hLe h.2.1
              have hNotNow : ¬ (1 ≤ boxToNat b ∧ boxToNat b ≤ s + 1 ∧ b = Box.ofNat (boxToNat b)) := by
                rintro ⟨_, hLe1, hEq⟩
                cases Nat.lt_or_eq_of_le hLe1 with
                | inl hlt => exact hLe (Nat.le_of_lt_succ hlt)
                | inr heq => rw [heq] at hEq; exact hb hEq
              rw [ite_eq_right hNotPrev, ite_eq_right hNotNow]
          · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right (fun h => h1 h.1)]
  have hReconEq : A = natRecon A M := by
    apply Box.ext_coeff; intro b
    rw [hReconCoeff M b]
    by_cases h1 : 1 ≤ boxToNat b
    · by_cases hLe : boxToNat b ≤ M
      · by_cases hEq : b = Box.ofNat (boxToNat b)
        · rw [ite_eq_left ⟨h1, hLe, hEq⟩]
        · rw [ite_eq_right (fun h => hEq h.2.2)]
          by_cases h0 : A.coeff b = 0
          · exact h0
          · rcases hSupp b h0 with ⟨n, _, rfl⟩
            exact False.elim (hEq (by rw [boxToNat_ofNat]))
      · rw [ite_eq_right (fun h => hLe h.2.1)]
        by_cases h0 : A.coeff b = 0
        · exact h0
        · rcases hSupp b h0 with ⟨n, _, rfl⟩
          rw [boxToNat_ofNat] at hLe
          exact hSupport n (Nat.lt_of_not_ge hLe)
    · rw [ite_eq_right (fun h => h1 h.1)]
      by_cases h0 : A.coeff b = 0
      · exact h0
      · rcases hSupp b h0 with ⟨n, hn1, rfl⟩
        rw [boxToNat_ofNat] at h1
        exact False.elim (h1 hn1)
  have hEvalRecon : ∀ m : Nat,
      evalNatBox φ (natRecon A m) =
        Prefix.prefixSum m (fun j => (A.coeff (Box.ofNat (j + 1)) : Rational) * φ (j + 1)) := by
    intro m; induction m with
    | zero => rfl
    | succ s ih =>
        unfold natRecon
        rw [evalNatBox_add, ih, Prefix.prefixSum_succ_last]
        unfold evalNatBox
        rw [Box.evalBox_singleton, boxToNat_ofNat]
  conv_lhs => rw [hReconEq]
  exact hEvalRecon M

/-- **Quantitative Box-Arithmetic rational Euler product theorem (`k ≥ 2`)**:
for every rational Dirichlet character `χ`, every `k ≥ 2`, and every `1 ≤ P ≤ N` with
`P < 2 ^ (K + 1)`:
`|eulerProdGeom χ P K k - dirichletLPartial χ N k| ≤ 1 / ((k - 1) * P^(k - 1))`. -/
public theorem eulerProdGeom_sub_dirichletLPartial_le {q : Nat} (χ : DirichletChar q Rational)
    {P K N k : Nat} (hP : 1 ≤ P) (hPN : P ≤ N) (hPK : P < 2 ^ (K + 1)) (hk : 2 ≤ k) :
    -(1 / (((k - 1 : Nat) : Rational) * ((P : Nat) : Rational) ^ (k - 1))) ≤
        eulerProdGeom χ P K k - dirichletLPartial χ N k ∧
      eulerProdGeom χ P K k - dirichletLPartial χ N k ≤
        1 / (((k - 1 : Nat) : Rational) * ((P : Nat) : Rational) ^ (k - 1)) := by
  have hBound : ∀ n, -1 ≤ χ.val n ∧ χ.val n ≤ 1 := χ.rat_val_abs_le_one
  -- Compute an explicit support bound `M ≥ N` for `eulerBoxTrunc P K`:
  have hSuppBound : ∀ ps : List Nat, (∀ p ∈ ps, 1 ≤ p) →
      ∃ M : Nat, ∀ n : Nat, M < n → (geomBoxProd ps K).coeff (Box.ofNat n) = 0 := by
    intro ps
    induction ps with
    | nil =>
        intro _
        exact ⟨1, fun n hn => by
          change (natBox 1).coeff (Box.ofNat n) = 0
          rw [coeff_natBox 1 n, ite_eq_right (by omega0)]⟩
    | cons p ps ih =>
        intro h1
        have hp1 : 1 ≤ p := h1 p List.mem_cons_self
        have hps1 : ∀ r ∈ ps, 1 ≤ r := fun r hr => h1 r (List.mem_cons_of_mem p hr)
        rcases ih hps1 with ⟨M, hM⟩
        refine ⟨M * p ^ K, fun n hn => ?_⟩
        have hCons : geomBoxProd (p :: ps) K =
            Box.caret (geomBoxProd ps K) (primeGeomTrunc p K) := by
          unfold geomBoxProd
          simp only [List.foldl_cons]
          have hFI : ∀ (init : Box) (qs : List Nat),
              qs.foldl (fun acc r => Box.caret acc (primeGeomTrunc r K)) init =
                Box.caret init
                  (qs.foldl (fun acc r => Box.caret acc (primeGeomTrunc r K)) (natBox 1)) := by
            intro init qs; induction qs generalizing init with
            | nil => change init = Box.caret init Box.caretOne; rw [Box.caret_caretOne]
            | cons r qs ihQ =>
                simp only [List.foldl_cons]
                rw [ihQ (Box.caret init _), ihQ (Box.caret (natBox 1) _),
                  natBox_one, Box.caretOne_caret, Box.caret_assoc]
          rw [hFI, natBox_one, Box.caretOne_caret, Box.caret_comm]
        rw [hCons, coeff_caret_primeGeomTrunc
          (isNatSupported_geomBoxProd ps K hps1) hp1 n K]
        have hAll0 : ∀ m : Nat, m ≤ K + 1 →
            Prefix.prefixSum m (fun j =>
              if p ^ j ∣ n then (geomBoxProd ps K).coeff (Box.ofNat (n / p ^ j)) else 0) = 0 := by
          intro m hm
          induction m with
          | zero => rfl
          | succ s ihS =>
              rw [Prefix.prefixSum_succ_last, ihS (by omega0), Int.zero_add]
              by_cases hDvd : p ^ s ∣ n
              · rw [ite_eq_left hDvd]
                apply hM
                have hPowLe : p ^ s ≤ p ^ K := Nat.pow_le_pow_right hp1 (by omega0)
                have hMul := Division.div_mul_cancel hDvd
                by_cases hGt : M < n / p ^ s
                · exact hGt
                · exfalso
                  have hLe : n / p ^ s ≤ M := by omega0
                  have hProd : (n / p ^ s) * p ^ s ≤ M * p ^ K :=
                    Nat.mul_le_mul hLe hPowLe
                  omega0
              · rw [ite_eq_right hDvd]
        exact hAll0 (K + 1) (Nat.le_refl _)
  rcases hSuppBound (primesUpTo P)
    (fun _ hp => Nat.le_trans (by decide : 1 ≤ 2) (mem_primesUpTo.mp hp).2.two_le) with ⟨M0, hM0⟩
  let M := Nat.max M0 N
  have hMGeN : N ≤ M := Data.Nat.Order.le_max_right M0 N
  have hMGeP : P ≤ M := Nat.le_trans hPN hMGeN
  have hMGeM0 : M0 ≤ M := Data.Nat.Order.le_max_left M0 N
  set φ : Nat → Rational := fun n => χ.val n / ((n : Nat) : Rational) ^ k
  have hDiffBox :
      eulerProdGeom χ P K k - dirichletLPartial χ N k =
        evalNatBox φ (eulerBoxTrunc P K - zetaTrunc N) := by
    rw [eulerProdGeom_eq_evalNatBox, evalNatBox_sub, evalNatBox_zetaTrunc]
    rfl
  have hDiffSupp : IsNatSupported (eulerBoxTrunc P K - zetaTrunc N) :=
    isNatSupported_sub (isNatSupported_eulerBoxTrunc P K) (isNatSupported_zetaTrunc N)
  have hDiffBound : ∀ n, M < n →
      (eulerBoxTrunc P K - zetaTrunc N).coeff (Box.ofNat n) = 0 := by
    intro n hn
    rw [Box.coeff_sub]
    unfold eulerBoxTrunc
    have hGtM0 : M0 < n := Nat.lt_of_le_of_lt hMGeM0 hn
    have hNotN : ¬ (1 ≤ n ∧ n ≤ N) := fun h => Nat.not_lt_of_le (Nat.le_trans h.2 hMGeN) hn
    rw [hM0 n hGtM0, coeff_zetaTrunc N n, ite_eq_right hNotN]; rfl
  rw [hDiffBox, evalNatBox_bound_of_coeffs φ _ hDiffSupp M hDiffBound]
  -- Split the sum `0..M-1` at `P`: terms `0..P-1` are identically `0`, terms `P..M-1` have `|coeff| ≤ 1`!
  obtain ⟨d, hMd⟩ := Nat.exists_eq_add_of_le hMGeP
  rw [hMd, prefixSum_append_gen]
  have hHeadZero : Prefix.prefixSum P (fun j =>
      (((eulerBoxTrunc P K - zetaTrunc N).coeff (Box.ofNat (j + 1)) : Int) : Rational) *
        φ (j + 1)) = 0 := by
    have go : ∀ r, r ≤ P → Prefix.prefixSum r (fun j =>
        (((eulerBoxTrunc P K - zetaTrunc N).coeff (Box.ofNat (j + 1)) : Int) : Rational) *
          φ (j + 1)) = 0 := by
      intro r hr; induction r with
      | zero => rfl
      | succ s ihS =>
          rw [Prefix.prefixSum_succ_last, ihS (Nat.le_of_succ_le hr), _root_.zero_add, Box.coeff_sub,
            coeff_eulerBoxTrunc_eq_one (Nat.succ_pos s) hr (Nat.lt_of_le_of_lt hr hPK),
            coeff_zetaTrunc N (s + 1), ite_eq_left ⟨Nat.succ_pos s, Nat.le_trans hr hPN⟩]
          change (((0 : Int) : Rational)) * _ = 0; ring1
    exact go P (Nat.le_refl P)
  rw [hHeadZero, _root_.zero_add]
  have hCoeffBound : ∀ j,
      -1 ≤ (((eulerBoxTrunc P K - zetaTrunc N).coeff (Box.ofNat (P + j + 1)) : Int) : Rational) *
            χ.val (P + j + 1) ∧
      (((eulerBoxTrunc P K - zetaTrunc N).coeff (Box.ofNat (P + j + 1)) : Int) : Rational) *
            χ.val (P + j + 1) ≤ 1 := by
    intro j
    rw [Box.coeff_sub, coeff_zetaTrunc N (P + j + 1)]
    have hE01 := coeff_eulerBoxTrunc_zero_or_one (P := P) (K := K) (n := P + j + 1) (by omega0)
    have hZ01 : (if 1 ≤ P + j + 1 ∧ P + j + 1 ≤ N then (1 : Int) else 0) = 0 ∨
        (if 1 ≤ P + j + 1 ∧ P + j + 1 ≤ N then (1 : Int) else 0) = 1 := by
      by_cases h : 1 ≤ P + j + 1 ∧ P + j + 1 ≤ N
      · rw [ite_eq_left h]; exact Or.inr rfl
      · rw [ite_eq_right h]; exact Or.inl rfl
    have hChi := hBound (P + j + 1)
    rcases hE01 with hE | hE <;> rcases hZ01 with hZ | hZ <;> rw [hE, hZ]
    · have h0 : (((0 - 0 : Int) : Rational)) * χ.val (P + j + 1) = 0 := by
        change (0 : Rational) * _ = 0; ring1
      rw [h0]; exact ⟨by decide +kernel, by decide +kernel⟩
    · have hM1 : (((0 - 1 : Int) : Rational)) * χ.val (P + j + 1) = -(χ.val (P + j + 1)) := by
        change (-1 : Rational) * _ = _; ring1
      rw [hM1]
      exact ⟨Arithmetic.neg_le_neg_direct hChi.2,
        by have h := Arithmetic.neg_le_neg_direct hChi.1; rwa [show -(-1 : Rational) = 1 by ring1] at h⟩
    · have hP1 : (((1 - 0 : Int) : Rational)) * χ.val (P + j + 1) = χ.val (P + j + 1) := by
        change (1 : Rational) * _ = _; ring1
      rw [hP1]; exact hChi
    · have h0 : (((1 - 1 : Int) : Rational)) * χ.val (P + j + 1) = 0 := by
        change (0 : Rational) * _ = 0; ring1
      rw [h0]; exact ⟨by decide +kernel, by decide +kernel⟩
  have hZeta := (zetaPartial_sub_le hP (Nat.le_add_right P d) hk).2
  unfold zetaPartial at hZeta
  rw [prefixSum_append_gen] at hZeta
  have hDiffZ :
      Prefix.prefixSum P (fun j => 1 / ((j + 1 : Nat) : Rational) ^ k) +
        Prefix.prefixSum d (fun j => 1 / ((P + j + 1 : Nat) : Rational) ^ k) -
        Prefix.prefixSum P (fun j => 1 / ((j + 1 : Nat) : Rational) ^ k) =
      Prefix.prefixSum d (fun j => 1 / ((P + j + 1 : Nat) : Rational) ^ k) := by ring1
  rw [hDiffZ] at hZeta
  have hTermRew : ∀ j,
      (((eulerBoxTrunc P K - zetaTrunc N).coeff (Box.ofNat (P + j + 1)) : Int) : Rational) *
        φ (P + j + 1) =
      ((((eulerBoxTrunc P K - zetaTrunc N).coeff (Box.ofNat (P + j + 1)) : Int) : Rational) *
        χ.val (P + j + 1)) / ((P + j + 1 : Nat) : Rational) ^ k := by
    intro j
    change _ * (χ.val (P + j + 1) * _) = (_ * χ.val (P + j + 1)) * _; ring1
  have hCong :
      Prefix.prefixSum d (fun j =>
        (((eulerBoxTrunc P K - zetaTrunc N).coeff (Box.ofNat (P + j + 1)) : Int) : Rational) *
          φ (P + j + 1)) =
      Prefix.prefixSum d (fun j =>
        ((((eulerBoxTrunc P K - zetaTrunc N).coeff (Box.ofNat (P + j + 1)) : Int) : Rational) *
          χ.val (P + j + 1)) / ((P + j + 1 : Nat) : Rational) ^ k) := by
    apply Prefix.prefixSum_congr; intro j _; exact hTermRew j
  rw [hCong]
  have hUpper : Prefix.prefixSum d (fun j =>
      ((((eulerBoxTrunc P K - zetaTrunc N).coeff (Box.ofNat (P + j + 1)) : Int) : Rational) *
        χ.val (P + j + 1)) / ((P + j + 1 : Nat) : Rational) ^ k) ≤
      Prefix.prefixSum d (fun j => 1 / ((P + j + 1 : Nat) : Rational) ^ k) := by
    apply prefixSum_le_prefixSum_rat
    intro j _
    exact Field.divide_mono (hCoeffBound j).2 (rat_pow_pos (natCast_rat_pos (by omega0)) k)
  have hLower : -(Prefix.prefixSum d (fun j => 1 / ((P + j + 1 : Nat) : Rational) ^ k)) ≤
      Prefix.prefixSum d (fun j =>
        ((((eulerBoxTrunc P K - zetaTrunc N).coeff (Box.ofNat (P + j + 1)) : Int) : Rational) *
          χ.val (P + j + 1)) / ((P + j + 1 : Nat) : Rational) ^ k) := by
    have hNeg : -(Prefix.prefixSum d (fun j => 1 / ((P + j + 1 : Nat) : Rational) ^ k)) =
        Prefix.prefixSum d (fun j => (-1 : Rational) / ((P + j + 1 : Nat) : Rational) ^ k) := by
      have hS := prefixSum_scale_gen (-1 : Rational)
        (fun j => 1 / ((P + j + 1 : Nat) : Rational) ^ k) d
      have hEq : Prefix.prefixSum d (fun j => (-1 : Rational) * (1 / ((P + j + 1 : Nat) : Rational) ^ k)) =
          Prefix.prefixSum d (fun j => (-1 : Rational) / ((P + j + 1 : Nat) : Rational) ^ k) := by
        apply Prefix.prefixSum_congr; intro j _
        change (-1 : Rational) * (1 * _) = (-1 : Rational) * _; ring1
      rw [hEq] at hS
      calc -Prefix.prefixSum d (fun j => 1 / ((P + j + 1 : Nat) : Rational) ^ k) =
            (-1 : Rational) * Prefix.prefixSum d (fun j => 1 / ((P + j + 1 : Nat) : Rational) ^ k) := by
              ring1
        _ = _ := hS.symm
    rw [hNeg]
    apply prefixSum_le_prefixSum_rat
    intro j _
    exact Field.divide_mono (hCoeffBound j).1 (rat_pow_pos (natCast_rat_pos (by omega0)) k)
  exact ⟨Basic.le_trans _ _ _ (Arithmetic.neg_le_neg_direct hZeta) hLower,
    Basic.le_trans _ _ _ hUpper hZeta⟩

/-! ### Exact Tier 1 `RatAnalyticElement` seeds: `expRat` and `twoAtanhRat` (zero `CCL`) -/

private theorem nat_fact_pos (k : Nat) : 0 < Nat.factorial k :=
  Nat.factorial_pos k

/-- For `m ≥ 1`, every ratio `m ^ k / k!` is bounded by its peak `m ^ m`. -/
public theorem nat_pow_div_fact_le_peak (m : Nat) (hm : 1 ≤ m) :
    ∀ k : Nat, ((m : Nat) : Rational) ^ k / ((Nat.factorial k : Nat) : Rational) ≤
      ((m : Nat) : Rational) ^ m := by
  -- Prove `m^k ≤ m^m * k!` in `Nat` directly!
  have hNat : ∀ k : Nat, m ^ k ≤ m ^ m * Nat.factorial k := by
    intro k
    cases Nat.lt_or_ge m k with
    | inr hLe =>
        have h1 : m ^ k ≤ m ^ m := Nat.pow_le_pow_right hm hLe
        have h2 : 1 ≤ Nat.factorial k := nat_fact_pos k
        have h3 : m ^ m * 1 ≤ m ^ m * Nat.factorial k := Nat.mul_le_mul_left (m ^ m) h2
        rw [Nat.mul_one] at h3
        exact Nat.le_trans h1 h3
    | inl hGt =>
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ k by omega0)
        induction d with
        | zero =>
            have hStep : m ^ (m + 1) = m ^ m * m := rfl
            have hFac : m ≤ Nat.factorial (m + 1) := by
              have h1 : m + 1 ≤ Nat.factorial (m + 1) := by
                have hF : Nat.factorial (m + 1) = (m + 1) * Nat.factorial m := rfl
                have hP : 1 ≤ Nat.factorial m := nat_fact_pos m
                have hM := Nat.mul_le_mul_left (m + 1) hP
                rw [Nat.mul_one] at hM; omega0
              omega0
            rw [Nat.add_zero, hStep]
            exact Nat.mul_le_mul_left (m ^ m) hFac
        | succ t ih =>
            have hPow : m ^ (m + 1 + (t + 1)) = m ^ (m + 1 + t) * m := rfl
            have hFac : Nat.factorial (m + 1 + (t + 1)) =
                (m + 1 + t + 1) * Nat.factorial (m + 1 + t) := rfl
            rw [hPow, hFac]
            have h1 := Nat.mul_le_mul_right m (ih (by omega0))
            have h2 : m ≤ m + 1 + t + 1 := by omega0
            have h3 : m ^ m * Nat.factorial (m + 1 + t) * m ≤
                m ^ m * Nat.factorial (m + 1 + t) * (m + 1 + t + 1) :=
              Nat.mul_le_mul_left _ h2
            have hEq : m ^ m * Nat.factorial (m + 1 + t) * (m + 1 + t + 1) =
                m ^ m * ((m + 1 + t + 1) * Nat.factorial (m + 1 + t)) := by ring1
            omega0
  intro k
  have hFactPos : (0 : Rational) < ((Nat.factorial k : Nat) : Rational) :=
    natCast_rat_pos (nat_fact_pos k)
  apply (Field.div_le_iff_pos hFactPos).mpr
  have hC := natCast_le_direct (hNat k)
  have hPow : ∀ e : Nat, ((m ^ e : Nat) : Rational) = ((m : Nat) : Rational) ^ e := by
    intro e; induction e with
    | zero => rfl
    | succ s ih => rw [Nat.pow_succ, pow_succ, NatCast.mul, ih]
  rw [NatCast.mul, hPow k, hPow m] at hC
  exact hC

/-- Exact Tier 1 `RatAnalyticElement` for `exp(z) = ∑_{k=0}^∞ z^k / k!` on ANY rational disk
`D(0, R)` (`R > 0`), with closed-form rational Cauchy majorant `M = (ratCeilNat R)^(ratCeilNat R)`. -/
public def expRat (R : Rational) (hR : 0 < R) : RatAnalyticElement where
  center := 0
  radius := R
  radius_pos := hR
  majorant := ((ratCeilNat R : Nat) : Rational) ^ (ratCeilNat R)
  majorant_nonneg := Arithmetic.pow_nonneg_direct (natCast_rat_nonneg (ratCeilNat R)) (ratCeilNat R)
  coeff k := ⟨1 / ((Nat.factorial k : Nat) : Rational), 0⟩
  coeff_bound k := by
    rw [normSq_real]
    have hRkPos : 0 < R ^ k := rat_pow_pos hR k
    have hFactPos : (0 : Rational) < ((Nat.factorial k : Nat) : Rational) :=
      natCast_rat_pos (nat_fact_pos k)
    have h1 : 0 ≤ 1 / ((Nat.factorial k : Nat) : Rational) :=
      Field.div_nonneg_direct (by decide +kernel) hFactPos.le
    have hLe : 1 / ((Nat.factorial k : Nat) : Rational) ≤
        ((ratCeilNat R : Nat) : Rational) ^ (ratCeilNat R) / R ^ k := by
      apply (Field.le_div_iff_pos hRkPos).mpr
      have hCeil : R ≤ ((ratCeilNat R : Nat) : Rational) := le_ratCeilNat R
      have hRPow : R ^ k ≤ ((ratCeilNat R : Nat) : Rational) ^ k :=
        Arithmetic.pow_le_pow_direct hR.le hCeil k
      have hStep1 : 1 / ((Nat.factorial k : Nat) : Rational) * R ^ k ≤
          ((ratCeilNat R : Nat) : Rational) ^ k / ((Nat.factorial k : Nat) : Rational) := by
        have hEq : 1 / ((Nat.factorial k : Nat) : Rational) * R ^ k =
            R ^ k / ((Nat.factorial k : Nat) : Rational) := by
          change (1 * _) * R ^ k = R ^ k * _; ring1
        rw [hEq]
        exact Field.divide_mono hRPow hFactPos
      have hCeilPos : 1 ≤ ratCeilNat R := by unfold ratCeilNat; exact Nat.succ_pos _
      exact Basic.le_trans _ _ _ hStep1 (nat_pow_div_fact_le_peak (ratCeilNat R) hCeilPos k)
    exact Arithmetic.pow_le_pow_direct h1 hLe 2

/-- Center of `expRat R hR` is `0`. -/
@[simp] public theorem expRat_center (R : Rational) (hR : 0 < R) : (expRat R hR).center = 0 := by
  unfold expRat; rfl

/-- Radius of `expRat R hR` is `R`. -/
@[simp] public theorem expRat_radius (R : Rational) (hR : 0 < R) : (expRat R hR).radius = R := by
  unfold expRat; rfl

/-- Majorant of `expRat R hR`. -/
@[simp] public theorem expRat_majorant (R : Rational) (hR : 0 < R) :
    (expRat R hR).majorant = ((ratCeilNat R : Nat) : Rational) ^ (ratCeilNat R) := by
  unfold expRat; rfl

/-- `k`-th coefficient of `expRat R hR` is `⟨1 / k!, 0⟩`. -/
@[simp] public theorem expRat_coeff (R : Rational) (hR : 0 < R) (k : Nat) :
    (expRat R hR).coeff k = ⟨1 / ((Nat.factorial k : Nat) : Rational), 0⟩ := by
  unfold expRat; rfl

/-- **Exact Tier 1 differential equation of `expRat`**: `(expRat R).deriv` has literally the
same coefficients as `expRat R'` (`exp' = exp`). -/
public theorem expRat_deriv_coeffEq (R R' : Rational) (hR : 0 < R) (hR' : 0 < R') (hLt : R' < R) :
    RatAnalyticElement.CoeffEq
      ((expRat R hR).deriv R' hR' (by rw [expRat_radius]; exact hLt)) (expRat R' hR') := by
  refine ⟨by rw [RatAnalyticElement.deriv_center, expRat_center, expRat_center], fun k => ?_⟩
  rw [RatAnalyticElement.deriv_coeff, expRat_coeff, expRat_coeff]
  have hFac : Nat.factorial (k + 1) = (k + 1) * Nat.factorial k := rfl
  have hFkPos : (0 : Rational) < ((Nat.factorial k : Nat) : Rational) :=
    natCast_rat_pos (nat_fact_pos k)
  have hFk1Pos : (0 : Rational) < ((Nat.factorial (k + 1) : Nat) : Rational) :=
    natCast_rat_pos (nat_fact_pos (k + 1))
  have hRat : (((k + 1 : Nat) : Rational)) * (1 / ((Nat.factorial (k + 1) : Nat) : Rational)) =
      1 / ((Nat.factorial k : Nat) : Rational) := by
    apply mul_right_cancel_of_ne hFk1Pos.ne'
    have hCastFac : ((Nat.factorial (k + 1) : Nat) : Rational) =
        ((k + 1 : Nat) : Rational) * ((Nat.factorial k : Nat) : Rational) := by
      rw [hFac, NatCast.mul]
    calc
      ((k + 1 : Nat) : Rational) * (1 / ((Nat.factorial (k + 1) : Nat) : Rational)) *
          ((Nat.factorial (k + 1) : Nat) : Rational) =
        ((k + 1 : Nat) : Rational) *
          (1 / ((Nat.factorial (k + 1) : Nat) : Rational) *
            ((Nat.factorial (k + 1) : Nat) : Rational)) := by ring1
      _ = ((k + 1 : Nat) : Rational) := by rw [div_mul_cancel_of_ne 1 _ hFk1Pos.ne', _root_.mul_one]
      _ = ((k + 1 : Nat) : Rational) *
            (1 / ((Nat.factorial k : Nat) : Rational) * ((Nat.factorial k : Nat) : Rational)) := by
          rw [div_mul_cancel_of_ne 1 _ hFkPos.ne', _root_.mul_one]
      _ = 1 / ((Nat.factorial k : Nat) : Rational) *
            (((k + 1 : Nat) : Rational) * ((Nat.factorial k : Nat) : Rational)) := by ring1
      _ = 1 / ((Nat.factorial k : Nat) : Rational) *
            ((Nat.factorial (k + 1) : Nat) : Rational) := by rw [hCastFac]
  rw [real_mul_real, hRat]

/-- **Exact Tier 1 Cauchy-product addition identity for `expRat`**: for every `z w : Canonical`
and every `n : Nat`,
`∑_{j=0}^n (z^j / j!) * (w^(n - j) / (n - j)!) = (z + w)^n / n!`. -/
public theorem expRat_cauchy_mul_coeff (z w : Canonical) (n : Nat) :
    Prefix.prefixSum (n + 1) (fun j =>
      (⟨1 / ((Nat.factorial j : Nat) : Rational), 0⟩ * z ^ j) *
        (⟨1 / ((Nat.factorial (n - j) : Nat) : Rational), 0⟩ * w ^ (n - j))) =
      ⟨1 / ((Nat.factorial n : Nat) : Rational), 0⟩ * (z + w) ^ n := by
  have hChooseFac : ∀ j, j ≤ n →
      choose n j * (Nat.factorial j * Nat.factorial (n - j)) = Nat.factorial n := by
    clear z w
    induction n with
    | zero =>
        intro j hj
        have hj0 : j = 0 := by omega0
        subst hj0; rfl
    | succ m ih =>
        intro j hj
        cases j with
        | zero =>
            rw [choose_zero_right, Nat.sub_zero, Nat.one_mul, Nat.factorial_zero, Nat.one_mul]
        | succ j' =>
            cases Nat.lt_or_eq_of_le hj with
            | inr hEq =>
                have hjEq : j' = m := by omega0
                subst hjEq
                rw [choose_self, Nat.sub_self, Nat.one_mul, Nat.factorial_zero, Nat.mul_one]
            | inl hLt =>
                rw [choose_succ_succ, Multiplication.right_distrib]
                have hSub : m + 1 - (j' + 1) = m - j' := by omega0
                have hSubPrev : m - j' = (m - (j' + 1)) + 1 := by omega0
                rw [hSub]
                have hA : choose m j' * (Nat.factorial (j' + 1) * Nat.factorial (m - j')) =
                    (j' + 1) * Nat.factorial m := by
                  have hF : Nat.factorial (j' + 1) = (j' + 1) * Nat.factorial j' := rfl
                  rw [hF]
                  calc
                    choose m j' * ((j' + 1) * Nat.factorial j' * Nat.factorial (m - j')) =
                        (j' + 1) * (choose m j' * (Nat.factorial j' * Nat.factorial (m - j'))) := by
                          ring1
                    _ = (j' + 1) * Nat.factorial m := by rw [ih j' (by omega0)]
                have hB : choose m (j' + 1) * (Nat.factorial (j' + 1) * Nat.factorial (m - j')) =
                    (m - j') * Nat.factorial m := by
                  have hF : Nat.factorial (m - j') = (m - j') * Nat.factorial (m - (j' + 1)) := by
                    conv_lhs => rw [hSubPrev]
                    change ((m - (j' + 1)) + 1) * Nat.factorial (m - (j' + 1)) = _
                    rw [← hSubPrev]
                  rw [hF]
                  calc
                    choose m (j' + 1) * (Nat.factorial (j' + 1) * ((m - j') * Nat.factorial (m - (j' + 1)))) =
                        (m - j') * (choose m (j' + 1) * (Nat.factorial (j' + 1) * Nat.factorial (m - (j' + 1)))) := by
                          ring1
                    _ = (m - j') * Nat.factorial m := by rw [ih (j' + 1) (by omega0)]
                rw [hA, hB]
                have hSum : (j' + 1) * Nat.factorial m + (m - j') * Nat.factorial m =
                    (m + 1) * Nat.factorial m := by
                  rw [← Multiplication.right_distrib]
                  have : j' + 1 + (m - j') = m + 1 := by omega0
                  rw [this]
                exact hSum
  have hBinom : ∀ m : Nat, (z + w) ^ m =
      Prefix.prefixSum (m + 1) (fun j => ((choose m j : Nat) : Canonical) * z ^ j * w ^ (m - j)) := by
    intro m; induction m with
    | zero =>
        rw [pow_zero, Prefix.prefixSum_succ, Prefix.prefixSum_zero, choose_zero_right, Nat.sub_zero,
          pow_zero, pow_zero]
        change (1 : Canonical) = 1 * 1 * 1 + 0; ring1
    | succ r ih =>
        rw [pow_succ, ih, _root_.mul_add]
        have hZW :
            Prefix.prefixSum (r + 1) (fun j => ((choose r j : Nat) : Canonical) * z ^ j * w ^ (r - j)) * z +
            Prefix.prefixSum (r + 1) (fun j => ((choose r j : Nat) : Canonical) * z ^ j * w ^ (r - j)) * w =
            Prefix.prefixSum (r + 2) (fun j => ((choose (r + 1) j : Nat) : Canonical) * z ^ j * w ^ (r + 1 - j)) := by
          have hLeft : Prefix.prefixSum (r + 1) (fun j => ((choose r j : Nat) : Canonical) * z ^ j * w ^ (r - j)) * z =
              Prefix.prefixSum (r + 1) (fun j => ((choose r j : Nat) : Canonical) * z ^ (j + 1) * w ^ (r - j)) := by
            have hS := prefixSum_scale_gen z
              (fun j => ((choose r j : Nat) : Canonical) * z ^ j * w ^ (r - j)) (r + 1)
            rw [_root_.mul_comm, ← hS]
            apply Prefix.prefixSum_congr; intro j _; rw [pow_succ]; ring1
          have hRight : Prefix.prefixSum (r + 1) (fun j => ((choose r j : Nat) : Canonical) * z ^ j * w ^ (r - j)) * w =
              Prefix.prefixSum (r + 1) (fun j => ((choose r j : Nat) : Canonical) * z ^ j * w ^ (r - j + 1)) := by
            have hS := prefixSum_scale_gen w
              (fun j => ((choose r j : Nat) : Canonical) * z ^ j * w ^ (r - j)) (r + 1)
            rw [_root_.mul_comm, ← hS]
            apply Prefix.prefixSum_congr; intro j _; rw [pow_succ]; ring1
          rw [hLeft, hRight, Prefix.prefixSum_succ_last r, Prefix.prefixSum_succ r,
            Prefix.prefixSum_succ_last (r + 1), Prefix.prefixSum_succ r]
          have hMid :
              Prefix.prefixSum r (fun j => ((choose r j : Nat) : Canonical) * z ^ (j + 1) * w ^ (r - j)) +
              Prefix.prefixSum r (fun j =>
                ((choose r (j + 1) : Nat) : Canonical) * z ^ (j + 1) * w ^ (r - (j + 1) + 1)) =
              Prefix.prefixSum r (fun j =>
                ((choose (r + 1) (j + 1) : Nat) : Canonical) * z ^ (j + 1) * w ^ (r + 1 - (j + 1))) := by
            rw [← prefixSum_add_gen]
            apply Prefix.prefixSum_congr; intro j hj
            have hS1 : r - (j + 1) + 1 = r - j := by omega0
            have hS2 : r + 1 - (j + 1) = r - j := by omega0
            rw [hS1, hS2, choose_succ_succ, NatCast.add]; ring1
          have hTop : ((choose r r : Nat) : Canonical) * z ^ (r + 1) * w ^ (r - r) =
              ((choose (r + 1) (r + 1) : Nat) : Canonical) * z ^ (r + 1) * w ^ (r + 1 - (r + 1)) := by
            rw [choose_self, choose_self, Nat.sub_self, Nat.sub_self]
          have hBot : ((choose r 0 : Nat) : Canonical) * z ^ 0 * w ^ (r - 0 + 1) =
              ((choose (r + 1) 0 : Nat) : Canonical) * z ^ 0 * w ^ (r + 1 - 0) := by
            rw [choose_zero_right, choose_zero_right, Nat.sub_zero, Nat.sub_zero]
          calc
            (Prefix.prefixSum r (fun j => ((choose r j : Nat) : Canonical) * z ^ (j + 1) * w ^ (r - j)) +
              ((choose r r : Nat) : Canonical) * z ^ (r + 1) * w ^ (r - r)) +
            (((choose r 0 : Nat) : Canonical) * z ^ 0 * w ^ (r - 0 + 1) +
              Prefix.prefixSum r (fun j =>
                ((choose r (j + 1) : Nat) : Canonical) * z ^ (j + 1) * w ^ (r - (j + 1) + 1))) =
              (((choose r 0 : Nat) : Canonical) * z ^ 0 * w ^ (r - 0 + 1) +
                (Prefix.prefixSum r (fun j => ((choose r j : Nat) : Canonical) * z ^ (j + 1) * w ^ (r - j)) +
                  Prefix.prefixSum r (fun j =>
                    ((choose r (j + 1) : Nat) : Canonical) * z ^ (j + 1) * w ^ (r - (j + 1) + 1)))) +
              ((choose r r : Nat) : Canonical) * z ^ (r + 1) * w ^ (r - r) := by ring1
            _ = _ := by rw [hBot, hMid, hTop]
        exact hZW
  rw [hBinom n, ← prefixSum_scale_gen]
  apply Prefix.prefixSum_congr
  intro j hj
  have hjLe : j ≤ n := by omega0
  have hRatEq :
      (1 / ((Nat.factorial j : Nat) : Rational)) * (1 / ((Nat.factorial (n - j) : Nat) : Rational)) =
        (1 / ((Nat.factorial n : Nat) : Rational)) * ((choose n j : Nat) : Rational) := by
    have hFjPos : (0 : Rational) < ((Nat.factorial j : Nat) : Rational) :=
      natCast_rat_pos (nat_fact_pos j)
    have hFnjPos : (0 : Rational) < ((Nat.factorial (n - j) : Nat) : Rational) :=
      natCast_rat_pos (nat_fact_pos (n - j))
    have hFnPos : (0 : Rational) < ((Nat.factorial n : Nat) : Rational) :=
      natCast_rat_pos (nat_fact_pos n)
    have hDenPos : (0 : Rational) <
        ((Nat.factorial j : Nat) : Rational) * ((Nat.factorial (n - j) : Nat) : Rational) *
          ((Nat.factorial n : Nat) : Rational) :=
      Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct hFjPos hFnjPos) hFnPos
    apply mul_right_cancel_of_ne hDenPos.ne'
    have hCast : ((choose n j : Nat) : Rational) *
        (((Nat.factorial j : Nat) : Rational) * ((Nat.factorial (n - j) : Nat) : Rational)) =
        ((Nat.factorial n : Nat) : Rational) := by
      have hC := congrArg (fun t : Nat => (t : Rational)) (hChooseFac j hjLe)
      rw [NatCast.mul, NatCast.mul] at hC; exact hC
    calc
      (1 / ((Nat.factorial j : Nat) : Rational)) * (1 / ((Nat.factorial (n - j) : Nat) : Rational)) *
          (((Nat.factorial j : Nat) : Rational) * ((Nat.factorial (n - j) : Nat) : Rational) *
            ((Nat.factorial n : Nat) : Rational)) =
        (1 / ((Nat.factorial j : Nat) : Rational) * ((Nat.factorial j : Nat) : Rational)) *
          (1 / ((Nat.factorial (n - j) : Nat) : Rational) * ((Nat.factorial (n - j) : Nat) : Rational)) *
          ((Nat.factorial n : Nat) : Rational) := by ring1
      _ = ((Nat.factorial n : Nat) : Rational) := by
          rw [div_mul_cancel_of_ne 1 _ hFjPos.ne', div_mul_cancel_of_ne 1 _ hFnjPos.ne']; ring1
      _ = ((choose n j : Nat) : Rational) *
            (((Nat.factorial j : Nat) : Rational) * ((Nat.factorial (n - j) : Nat) : Rational)) := hCast.symm
      _ = (1 / ((Nat.factorial n : Nat) : Rational) * ((Nat.factorial n : Nat) : Rational)) *
            ((choose n j : Nat) : Rational) *
            (((Nat.factorial j : Nat) : Rational) * ((Nat.factorial (n - j) : Nat) : Rational)) := by
          rw [div_mul_cancel_of_ne 1 _ hFnPos.ne']; ring1
      _ = (1 / ((Nat.factorial n : Nat) : Rational)) * ((choose n j : Nat) : Rational) *
            (((Nat.factorial j : Nat) : Rational) * ((Nat.factorial (n - j) : Nat) : Rational) *
              ((Nat.factorial n : Nat) : Rational)) := by ring1
  have hCastG : ∀ m : Nat, ((m : Nat) : Canonical) = ⟨((m : Nat) : Rational), 0⟩ := by
    intro m; induction m with
    | zero => rfl
    | succ s ih =>
        rw [NatCast.add, NatCast.add, ih]
        apply ext
        · change ((s : Nat) : Rational) + 1 = ((s : Nat) : Rational) + 1; rfl
        · change (0 : Rational) + 0 = 0; ring1
  rw [hCastG (choose n j)]
  have hPair :
      (⟨1 / ((Nat.factorial j : Nat) : Rational), 0⟩ : Canonical) *
        ⟨1 / ((Nat.factorial (n - j) : Nat) : Rational), 0⟩ =
      (⟨1 / ((Nat.factorial n : Nat) : Rational), 0⟩ : Canonical) *
        ⟨((choose n j : Nat) : Rational), 0⟩ := by
    rw [real_mul_real, real_mul_real, hRatEq]
  calc
    (⟨1 / ((Nat.factorial j : Nat) : Rational), 0⟩ * z ^ j) *
        (⟨1 / ((Nat.factorial (n - j) : Nat) : Rational), 0⟩ * w ^ (n - j)) =
      ((⟨1 / ((Nat.factorial j : Nat) : Rational), 0⟩ : Canonical) *
        ⟨1 / ((Nat.factorial (n - j) : Nat) : Rational), 0⟩) * (z ^ j * w ^ (n - j)) := by ring1
    _ = ((⟨1 / ((Nat.factorial n : Nat) : Rational), 0⟩ : Canonical) *
        ⟨((choose n j : Nat) : Rational), 0⟩) * (z ^ j * w ^ (n - j)) := by rw [hPair]
    _ = ⟨1 / ((Nat.factorial n : Nat) : Rational), 0⟩ *
        (⟨((choose n j : Nat) : Rational), 0⟩ * z ^ j * w ^ (n - j)) := by ring1

/-- Exact Tier 1 `RatAnalyticElement` for `2 * atanh(z) = ∑_{odd k} (2 / k) * z^k` on any
rational disk `D(0, R)` with `0 < R < 1`, giving `log(n) = 2 * atanh((n - 1) / (n + 1))`
without any `CCL` imports. -/
public def twoAtanhRat (R : Rational) (hR0 : 0 < R) (hR1 : R < 1) :
    RatAnalyticElement where
  center := 0
  radius := R
  radius_pos := hR0
  majorant := 2
  majorant_nonneg := by decide +kernel
  coeff k := if k % 2 = 1 then ⟨2 / ((k : Nat) : Rational), 0⟩ else 0
  coeff_bound k := by
    have hRkPos : 0 < R ^ k := rat_pow_pos hR0 k
    have hRkLe1 : R ^ k ≤ 1 := pow_le_one_of_le_one hR0.le hR1.le k
    by_cases hOdd : k % 2 = 1
    · rw [ite_eq_left hOdd, normSq_real]
      have hk1 : 1 ≤ k := by omega0
      have hkPos : (0 : Rational) < ((k : Nat) : Rational) := natCast_rat_pos hk1
      have h2kNonneg : 0 ≤ 2 / ((k : Nat) : Rational) :=
        Field.div_nonneg_direct (by decide +kernel) hkPos.le
      have h2kLe2 : 2 / ((k : Nat) : Rational) ≤ 2 := by
        apply (Field.div_le_iff_pos hkPos).mpr
        have h1Le : (1 : Rational) ≤ ((k : Nat) : Rational) := natCast_le_direct hk1
        have hM := Arithmetic.mul_le_mul_of_nonneg_left_direct h1Le (by decide +kernel : (0 : Rational) ≤ 2)
        rwa [_root_.mul_one] at hM
      have h2LeDiv : (2 : Rational) ≤ 2 / R ^ k := by
        apply (Field.le_div_iff_pos hRkPos).mpr
        have hM := Arithmetic.mul_le_mul_of_nonneg_left_direct hRkLe1 (by decide +kernel : (0 : Rational) ≤ 2)
        rwa [_root_.mul_one] at hM
      exact Arithmetic.pow_le_pow_direct h2kNonneg (Basic.le_trans _ _ _ h2kLe2 h2LeDiv) 2
    · rw [ite_eq_right hOdd, normSq_zero]
      exact Arithmetic.sq_nonneg_direct (2 / R ^ k)

/-- Center of `twoAtanhRat` is `0`. -/
@[simp] public theorem twoAtanhRat_center (R : Rational) (hR0 : 0 < R) (hR1 : R < 1) :
    (twoAtanhRat R hR0 hR1).center = 0 := by unfold twoAtanhRat; rfl

/-- Radius of `twoAtanhRat` is `R`. -/
@[simp] public theorem twoAtanhRat_radius (R : Rational) (hR0 : 0 < R) (hR1 : R < 1) :
    (twoAtanhRat R hR0 hR1).radius = R := by unfold twoAtanhRat; rfl

/-- Majorant of `twoAtanhRat` is `2`. -/
@[simp] public theorem twoAtanhRat_majorant (R : Rational) (hR0 : 0 < R) (hR1 : R < 1) :
    (twoAtanhRat R hR0 hR1).majorant = 2 := by unfold twoAtanhRat; rfl

/-- `k`-th coefficient of `twoAtanhRat`. -/
@[simp] public theorem twoAtanhRat_coeff (R : Rational) (hR0 : 0 < R) (hR1 : R < 1) (k : Nat) :
    (twoAtanhRat R hR0 hR1).coeff k =
      if k % 2 = 1 then ⟨2 / ((k : Nat) : Rational), 0⟩ else 0 := by unfold twoAtanhRat; rfl

/-- Exact rational Cayley logarithm argument `natLogArg n = (n - 1) / (n + 1) ∈ [0, 1)` for
`n ≥ 1`, satisfying `log(n) = 2 * atanh(natLogArg n)`. -/
@[expose] public def natLogArg (n : Nat) : Rational :=
  (((n : Nat) : Rational) - 1) / (((n : Nat) : Rational) + 1)

/-- `natLogArg 1 = 0`. -/
@[simp] public theorem natLogArg_one : natLogArg 1 = 0 := by decide +kernel

/-- For every `n ≥ 1`, `0 ≤ natLogArg n < 1`. -/
public theorem natLogArg_bounds {n : Nat} (hn : 1 ≤ n) :
    0 ≤ natLogArg n ∧ natLogArg n < 1 := by
  unfold natLogArg
  have hn1 : (1 : Rational) ≤ ((n : Nat) : Rational) := natCast_le_direct hn
  have hDenPos : (0 : Rational) < ((n : Nat) : Rational) + 1 :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (natCast_rat_pos hn) (by decide +kernel)
  refine ⟨Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct hn1) hDenPos.le, ?_⟩
  apply (Field.div_lt_iff_pos hDenPos).mpr
  rw [_root_.one_mul]
  have hDiff : (((n : Nat) : Rational) + 1) - (((n : Nat) : Rational) - 1) = 2 := by ring1
  exact Arithmetic.lt_of_sub_pos_direct (hDiff.symm ▸ (by decide +kernel : (0 : Rational) < 2))

/-- **Exact rational Cayley addition law for `natLogArg`** (purely algebraic counterpart of
`log(m * n) = log(m) + log(n)`):
`natLogArg (m * n) = (natLogArg m + natLogArg n) / (1 + natLogArg m * natLogArg n)` for `m, n ≥ 1`. -/
public theorem natLogArg_mul {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    natLogArg (m * n) = (natLogArg m + natLogArg n) / (1 + natLogArg m * natLogArg n) := by
  unfold natLogArg
  rw [NatCast.mul]
  set M := ((m : Nat) : Rational)
  set N := ((n : Nat) : Rational)
  have hMPos : (0 : Rational) < M := natCast_rat_pos hm
  have hNPos : (0 : Rational) < N := natCast_rat_pos hn
  have hM1 : (0 : Rational) < M + 1 :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct hMPos (by decide +kernel)
  have hN1 : (0 : Rational) < N + 1 :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct hNPos (by decide +kernel)
  have hMN1 : (0 : Rational) < M * N + 1 :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (Arithmetic.mul_pos_direct hMPos hNPos) (by decide +kernel)
  have hDen : 1 + (M - 1) / (M + 1) * ((N - 1) / (N + 1)) =
      2 * (M * N + 1) / ((M + 1) * (N + 1)) := by
    have hProdPos : 0 < (M + 1) * (N + 1) := Arithmetic.mul_pos_direct hM1 hN1
    apply mul_right_cancel_of_ne hProdPos.ne'
    rw [div_mul_cancel_of_ne (2 * (M * N + 1)) _ hProdPos.ne', _root_.add_mul, _root_.one_mul]
    calc
      (M + 1) * (N + 1) + (M - 1) / (M + 1) * ((N - 1) / (N + 1)) * ((M + 1) * (N + 1)) =
        (M + 1) * (N + 1) + ((M - 1) / (M + 1) * (M + 1)) * ((N - 1) / (N + 1) * (N + 1)) := by ring1
      _ = (M + 1) * (N + 1) + (M - 1) * (N - 1) := by
          rw [div_mul_cancel_of_ne _ _ hM1.ne', div_mul_cancel_of_ne _ _ hN1.ne']
      _ = 2 * (M * N + 1) := by ring1
  have hNum : (M - 1) / (M + 1) + (N - 1) / (N + 1) =
      2 * (M * N - 1) / ((M + 1) * (N + 1)) := by
    have hProdPos : 0 < (M + 1) * (N + 1) := Arithmetic.mul_pos_direct hM1 hN1
    apply mul_right_cancel_of_ne hProdPos.ne'
    rw [div_mul_cancel_of_ne (2 * (M * N - 1)) _ hProdPos.ne', _root_.add_mul]
    calc
      (M - 1) / (M + 1) * ((M + 1) * (N + 1)) + (N - 1) / (N + 1) * ((M + 1) * (N + 1)) =
        ((M - 1) / (M + 1) * (M + 1)) * (N + 1) + ((N - 1) / (N + 1) * (N + 1)) * (M + 1) := by ring1
      _ = (M - 1) * (N + 1) + (N - 1) * (M + 1) := by
          rw [div_mul_cancel_of_ne _ _ hM1.ne', div_mul_cancel_of_ne _ _ hN1.ne']
      _ = 2 * (M * N - 1) := by ring1
  rw [hNum, hDen]
  have hProdPos : 0 < (M + 1) * (N + 1) := Arithmetic.mul_pos_direct hM1 hN1
  have hDen2Pos : 0 < 2 * (M * N + 1) / ((M + 1) * (N + 1)) :=
    Field.div_pos_direct (Arithmetic.mul_pos_direct (by decide +kernel) hMN1) hProdPos
  apply mul_right_cancel_of_ne hDen2Pos.ne'
  rw [div_mul_cancel_of_ne _ _ hDen2Pos.ne']
  apply mul_right_cancel_of_ne hProdPos.ne'
  rw [div_mul_cancel_of_ne (2 * (M * N - 1)) _ hProdPos.ne']
  calc
    (M * N - 1) / (M * N + 1) * (2 * (M * N + 1) / ((M + 1) * (N + 1))) * ((M + 1) * (N + 1)) =
      (M * N - 1) / (M * N + 1) *
        (2 * (M * N + 1) / ((M + 1) * (N + 1)) * ((M + 1) * (N + 1))) := by ring1
    _ = (M * N - 1) / (M * N + 1) * (2 * (M * N + 1)) := by
        rw [div_mul_cancel_of_ne _ _ hProdPos.ne']
    _ = 2 * ((M * N - 1) / (M * N + 1) * (M * N + 1)) := by ring1
    _ = 2 * (M * N - 1) := by rw [div_mul_cancel_of_ne _ _ hMN1.ne']

end Purelib.NumberTheory.Dirichlet
