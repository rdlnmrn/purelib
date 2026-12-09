module

public import Purelib.Algebra.FiniteSum.Prefix
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Field
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Algebra.Group.Negation
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Power
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Purely algebraic sharp squared-norm triangle inequalities on `ℚ(i)`

Establishes the exact sharp squared-norm triangle inequality
`normSq u ≤ r₁² → normSq v ≤ r₂² → normSq (u + v) ≤ (r₁ + r₂)²` (and its reverse,
product, power, inverse, and finite-sum forms) over Gaussian rationals using only
exact rational algebra and `gaussian_dot_sq_le_product_normSq` (zero square roots).
-/

namespace Purelib.Data.Gaussian.Norm.SharpTriangle

open Purelib.Algebra.FiniteSum
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic
  (normSq normSq_eq_canonical normSq_nonneg normSq_zero normSq_neg normSq_mul)
open Purelib.Data.Gaussian.Norm.Bounds (gaussian_dot_sq_le_product_normSq)
open Purelib.Data.Gaussian.Norm.Power (normSq_pow)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Field
  (div_mul_cancel_of_ne inv_mul_cancel mul_right_cancel_of_ne)
open Purelib.Data.Rat.Fraction.Order

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

public section

private theorem rat_lt_of_le_of_ne {a b : Rational} (hle : a ≤ b) (hne : a ≠ b) : a < b :=
  ⟨hle, fun hba => hne (Basic.le_antisymm a b hle hba)⟩

private theorem rat_add_nonneg {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := Arithmetic.add_le_add_direct ha hb
  rwa [_root_.add_zero] at h

private theorem rat_add_lt_add_of_lt_of_le {a b c d : Rational} (hab : a < b) (hcd : c ≤ d) :
    a + c < b + d :=
  (Arithmetic.add_lt_add_right_direct hab c).trans_le
    (Arithmetic.add_le_add_direct (Basic.le_refl b) hcd)

/-- Purely algebraic square-root monotonicity: `x² ≤ y²` and `0 ≤ y` imply `x ≤ y`. -/
theorem rat_le_of_sq_le_sq {x y : Rational} (hSq : x ^ 2 ≤ y ^ 2) (hy : 0 ≤ y) : x ≤ y := by
  rcases Basic.le_total x y with hle | hge
  · exact hle
  · rcases Basic.le_total 0 x with _ | hx0
    · by_cases hEq : x = y
      · rw [hEq]
      · have hxy : y < x := rat_lt_of_le_of_ne hge (fun h => hEq h.symm)
        have hSum : 0 < x + y := by
          have h0 := rat_add_lt_add_of_lt_of_le (hy.trans_lt hxy) hy
          rwa [_root_.add_zero] at h0
        have hSub : 0 < x - y := Arithmetic.sub_pos_direct hxy
        have hProd : 0 < (x - y) * (x + y) := Arithmetic.mul_pos_direct hSub hSum
        have hDiff : 0 ≤ y ^ 2 - x ^ 2 := Arithmetic.sub_nonneg_direct hSq
        have hNeg : (x - y) * (x + y) + (y ^ 2 - x ^ 2) = 0 := by ring1
        have hPos0 : (0 : Rational) < 0 := by
          have h1 : (0 : Rational) < (x - y) * (x + y) + 0 := by
            rw [_root_.add_zero]; exact hProd
          have h2 : (x - y) * (x + y) + 0 ≤ (x - y) * (x + y) + (y ^ 2 - x ^ 2) :=
            Arithmetic.add_le_add_direct (Basic.le_refl _) hDiff
          have h3 := h1.trans_le h2
          rwa [hNeg] at h3
        exact False.elim (hPos0.ne rfl)
    · exact Basic.le_trans x 0 y hx0 hy

/-- Limit-free rational squeeze: if `a ≤ b + η` for every `η > 0`, then `a ≤ b`. -/
theorem rat_le_of_forall_add_pos {a b : Rational}
    (h : ∀ η : Rational, 0 < η → a ≤ b + η) : a ≤ b := by
  rcases Basic.le_total a b with hle | hge
  · exact hle
  · by_cases hEq : a = b
    · rw [hEq]
    · have hba : b < a := rat_lt_of_le_of_ne hge (fun h => hEq h.symm)
      have hd : 0 < a - b := Arithmetic.sub_pos_direct hba
      have h2 : (0 : Rational) < 2 := by decide +kernel
      have hη : 0 < (a - b) / 2 := Field.div_pos_direct hd h2
      have hLe := h ((a - b) / 2) hη
      have h2Ne : (2 : Rational) ≠ 0 := by decide +kernel
      have hHalf : (a - b) / 2 * 2 = a - b := div_mul_cancel_of_ne (a - b) 2 h2Ne
      have hSub : 0 < a - (b + (a - b) / 2) := by
        have hEq2 : a - (b + (a - b) / 2) = (a - b) / 2 := by
          apply mul_right_cancel_of_ne h2Ne
          calc (a - (b + (a - b) / 2)) * 2 = (a - b) * 2 - ((a - b) / 2 * 2) := by ring1
            _ = (a - b) * 2 - (a - b) := by rw [hHalf]
            _ = a - b := by ring1
            _ = (a - b) / 2 * 2 := hHalf.symm
        rw [hEq2]; exact hη
      have hLt : b + (a - b) / 2 < a := Arithmetic.lt_of_sub_pos_direct hSub
      exact False.elim ((hLe.trans_lt hLt).ne rfl)

/-- Limit-free squared rational squeeze: if `0 ≤ b` and `a ≤ (b + η)²` for every `η > 0`,
then `a ≤ b²`. -/
theorem rat_le_sq_of_forall_add_pos {a b : Rational} (hb : 0 ≤ b)
    (h : ∀ η : Rational, 0 < η → a ≤ (b + η) ^ 2) : a ≤ b ^ 2 := by
  apply rat_le_of_forall_add_pos
  intro δ hδ
  have hDenPos : 0 < 2 * b + 1 := by
    have h2b : 0 ≤ 2 * b := Arithmetic.mul_nonneg_direct (by decide +kernel) hb
    exact (by decide +kernel : (0 : Rational) < 0 + 1).trans_le
      (Arithmetic.add_le_add_direct h2b (Basic.le_refl 1))
  have hDenNe : 2 * b + 1 ≠ 0 := hDenPos.ne'
  set η := min 1 (δ / (2 * b + 1))
  have hηPos : 0 < η := Basic.lt_min (by decide +kernel) (Field.div_pos_direct hδ hDenPos)
  have hη1 : η ≤ 1 := Basic.min_le_left _ _
  have hηD : η ≤ δ / (2 * b + 1) := Basic.min_le_right _ _
  have hηNonneg : 0 ≤ η := Arithmetic.le_of_lt_direct hηPos
  have hStep : (b + η) ^ 2 ≤ b ^ 2 + δ := by
    have hMul : η * (2 * b + 1) ≤ δ := by
      have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct hηD (Arithmetic.le_of_lt_direct hDenPos)
      rwa [div_mul_cancel_of_ne δ (2 * b + 1) hDenNe] at h1
    have hMid : η * (2 * b + η) ≤ η * (2 * b + 1) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct (Basic.le_refl _) hη1) hηNonneg
    have hExp : (b + η) ^ 2 = b ^ 2 + η * (2 * b + η) := by ring1
    rw [hExp]
    exact Basic.le_trans _ _ _
      (Arithmetic.add_le_add_direct (Basic.le_refl _) hMid)
      (Arithmetic.add_le_add_direct (Basic.le_refl _) hMul)
  exact Basic.le_trans _ _ _ (h η hηPos) hStep

/-- **Sharp squared-norm triangle inequality**:
`normSq u ≤ r₁²` and `normSq v ≤ r₂²` (`0 ≤ r₁, r₂`) imply `normSq (u + v) ≤ (r₁ + r₂)²`. -/
theorem normSq_add_le_sq {u v : Canonical} {r1 r2 : Rational}
    (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2)
    (hu : normSq u ≤ r1 ^ 2) (hv : normSq v ≤ r2 ^ 2) :
    normSq (u + v) ≤ (r1 + r2) ^ 2 := by
  have hDotSq : (u.re * v.re + u.im * v.im) ^ 2 ≤ (r1 * r2) ^ 2 := by
    have hProd : normSq u * normSq v ≤ r1 ^ 2 * r2 ^ 2 :=
      Arithmetic.mul_le_mul_direct hu hv (normSq_nonneg v) (Arithmetic.sq_nonneg_direct r1)
    have h1 := Basic.le_trans _ _ _ (gaussian_dot_sq_le_product_normSq u v) hProd
    have hEq : r1 ^ 2 * r2 ^ 2 = (r1 * r2) ^ 2 := by ring1
    rwa [hEq] at h1
  have hDot : u.re * v.re + u.im * v.im ≤ r1 * r2 :=
    rat_le_of_sq_le_sq hDotSq (Arithmetic.mul_nonneg_direct hr1 hr2)
  have hExp : normSq (u + v) = normSq u + normSq v + 2 * (u.re * v.re + u.im * v.im) := by
    unfold normSq
    rw [Purelib.Data.Gaussian.Basic.add_re, Purelib.Data.Gaussian.Basic.add_im]
    ring1
  rw [hExp]
  have h12 : normSq u + normSq v ≤ r1 ^ 2 + r2 ^ 2 := Arithmetic.add_le_add_direct hu hv
  have h2d : 2 * (u.re * v.re + u.im * v.im) ≤ 2 * (r1 * r2) :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct hDot (by decide +kernel)
  have hSum := Arithmetic.add_le_add_direct h12 h2d
  have hSq : r1 ^ 2 + r2 ^ 2 + 2 * (r1 * r2) = (r1 + r2) ^ 2 := by ring1
  rwa [hSq] at hSum

/-- **Sharp squared-norm difference triangle inequality**:
`normSq u ≤ r₁²` and `normSq v ≤ r₂²` (`0 ≤ r₁, r₂`) imply `normSq (u - v) ≤ (r₁ + r₂)²`. -/
theorem normSq_sub_le_sq {u v : Canonical} {r1 r2 : Rational}
    (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2)
    (hu : normSq u ≤ r1 ^ 2) (hv : normSq v ≤ r2 ^ 2) :
    normSq (u - v) ≤ (r1 + r2) ^ 2 := by
  have hSub : u - v = u + (-v) := by ring1
  rw [hSub]
  exact normSq_add_le_sq hr1 hr2 hu (by rw [normSq_neg]; exact hv)

/-- **Sharp reverse squared-norm triangle inequality**:
`r₁² ≤ normSq u` and `normSq v ≤ r₂²` (`0 ≤ r₂ ≤ r₁`) imply `(r₁ - r₂)² ≤ normSq (u - v)`. -/
theorem normSq_sub_ge_sq {u v : Canonical} {r1 r2 : Rational}
    (hr2 : 0 ≤ r2) (hLe : r2 ≤ r1)
    (hu : r1 ^ 2 ≤ normSq u) (hv : normSq v ≤ r2 ^ 2) :
    (r1 - r2) ^ 2 ≤ normSq (u - v) := by
  rcases Basic.le_total ((r1 - r2) ^ 2) (normSq (u - v)) with hOk | hBad
  · exact hOk
  · have hr12 : 0 ≤ r1 - r2 := Arithmetic.sub_nonneg_direct hLe
    have hU : u = (u - v) + v := by ring1
    have hUpper : normSq u ≤ r1 ^ 2 := by
      rw [hU]
      have hTri := normSq_add_le_sq hr12 hr2 hBad hv
      have hEq : r1 - r2 + r2 = r1 := by ring1
      rwa [hEq] at hTri
    have hEqSq : normSq u = r1 ^ 2 := Basic.le_antisymm _ _ hUpper hu
    by_cases hEq : normSq (u - v) = (r1 - r2) ^ 2
    · rw [hEq]
    · have hLt : normSq (u - v) < (r1 - r2) ^ 2 := rat_lt_of_le_of_ne hBad hEq
      have hDotSq : ((u - v).re * v.re + (u - v).im * v.im) ^ 2 ≤ ((r1 - r2) * r2) ^ 2 := by
        have hProd : normSq (u - v) * normSq v ≤ (r1 - r2) ^ 2 * r2 ^ 2 :=
          Arithmetic.mul_le_mul_direct hBad hv (normSq_nonneg v) (Arithmetic.sq_nonneg_direct _)
        have h1 := Basic.le_trans _ _ _ (gaussian_dot_sq_le_product_normSq (u - v) v) hProd
        have hEq2 : (r1 - r2) ^ 2 * r2 ^ 2 = ((r1 - r2) * r2) ^ 2 := by ring1
        rwa [hEq2] at h1
      have hDot : (u - v).re * v.re + (u - v).im * v.im ≤ (r1 - r2) * r2 :=
        rat_le_of_sq_le_sq hDotSq (Arithmetic.mul_nonneg_direct hr12 hr2)
      have hExp : normSq ((u - v) + v) =
          normSq (u - v) + normSq v + 2 * ((u - v).re * v.re + (u - v).im * v.im) := by
        unfold normSq
        rw [Purelib.Data.Gaussian.Basic.add_re, Purelib.Data.Gaussian.Basic.add_im]
        ring1
      have hStrict : normSq u < r1 ^ 2 := by
        rw [hU, hExp]
        have h12 : normSq (u - v) + normSq v < (r1 - r2) ^ 2 + r2 ^ 2 :=
          rat_add_lt_add_of_lt_of_le hLt hv
        have h2d : 2 * ((u - v).re * v.re + (u - v).im * v.im) ≤ 2 * ((r1 - r2) * r2) :=
          Arithmetic.mul_le_mul_of_nonneg_left_direct hDot (by decide +kernel)
        have hTot := rat_add_lt_add_of_lt_of_le h12 h2d
        have hSq : (r1 - r2) ^ 2 + r2 ^ 2 + 2 * ((r1 - r2) * r2) = r1 ^ 2 := by ring1
        rwa [hSq] at hTot
      exact False.elim ((hEqSq ▸ hStrict).ne rfl)

/-- Sharp reverse triangle inequality for addition: `(r₁ - r₂)² ≤ normSq (u + v)`. -/
theorem normSq_add_ge_sq {u v : Canonical} {r1 r2 : Rational}
    (hr2 : 0 ≤ r2) (hLe : r2 ≤ r1)
    (hu : r1 ^ 2 ≤ normSq u) (hv : normSq v ≤ r2 ^ 2) :
    (r1 - r2) ^ 2 ≤ normSq (u + v) := by
  have hAdd : u + v = u - (-v) := by ring1
  rw [hAdd]
  exact normSq_sub_ge_sq hr2 hLe hu (by rw [normSq_neg]; exact hv)

/-- Sharp squared-norm product bound: `normSq (u * v) ≤ (r₁ * r₂)²`. -/
theorem normSq_mul_le_sq {u v : Canonical} {r1 r2 : Rational}
    (hu : normSq u ≤ r1 ^ 2) (hv : normSq v ≤ r2 ^ 2) :
    normSq (u * v) ≤ (r1 * r2) ^ 2 := by
  rw [normSq_mul]
  calc normSq u * normSq v ≤ r1 ^ 2 * r2 ^ 2 :=
        Arithmetic.mul_le_mul_direct hu hv (normSq_nonneg v) (Arithmetic.sq_nonneg_direct r1)
    _ = (r1 * r2) ^ 2 := by ring1

/-- Sharp squared-norm power bound: `normSq (u ^ k) ≤ (r ^ k)²`. -/
theorem normSq_pow_le_sq {u : Canonical} {r : Rational}
    (hu : normSq u ≤ r ^ 2) (k : Nat) :
    normSq (u ^ k) ≤ (r ^ k) ^ 2 := by
  rw [normSq_pow]
  have h1 : normSq u ^ k ≤ (r ^ 2) ^ k :=
    Arithmetic.pow_le_pow_direct (normSq_nonneg u) hu k
  have hPow : ∀ n : Nat, (r ^ 2) ^ n = (r ^ n) ^ 2 := by
    intro n; induction n with
    | zero => rw [pow_zero, pow_zero]; ring1
    | succ m ih => rw [pow_succ (r ^ 2) m, pow_succ r m, ih]; ring1
  rwa [hPow k] at h1

/-- Sharp squared-norm bound for a finite prefix sum:
`normSq (∑_{i < n} u i) ≤ (∑_{i < n} r i)²`. -/
theorem normSq_prefixSum_le_sq (u : Nat → Canonical) (r : Nat → Rational) :
    ∀ n : Nat, (∀ i, i < n → 0 ≤ r i ∧ normSq (u i) ≤ (r i) ^ 2) →
      0 ≤ Prefix.coordinateSum r n ∧
        normSq (Prefix.sum u n) ≤ (Prefix.coordinateSum r n) ^ 2
  | 0, _ => by
      refine ⟨Basic.le_refl 0, ?_⟩
      change normSq 0 ≤ (0 : Rational) ^ 2
      rw [normSq_zero]; decide +kernel
  | n + 1, h => by
      have ih := normSq_prefixSum_le_sq u r n (fun i hi => h i (by omega0))
      have hLast := h n (Nat.lt_succ_self n)
      rw [Prefix.sum_succ, Prefix.coordinateSum_succ]
      exact ⟨rat_add_nonneg ih.1 hLast.1, normSq_add_le_sq ih.1 hLast.1 ih.2 hLast.2⟩

/-- Sharp squared-norm bound on Gaussian inversion: `0 < δ` and `δ² ≤ normSq u` imply
`u ≠ 0` and `normSq (u⁻¹) ≤ (1 / δ)²`. -/
theorem normSq_inv_le_sq {u : Canonical} {δ : Rational} (hδ : 0 < δ)
    (hu : δ ^ 2 ≤ normSq u) :
    u ≠ 0 ∧ normSq (u⁻¹) ≤ (1 / δ) ^ 2 := by
  have hδ2Pos : 0 < δ ^ 2 := by
    have h := Arithmetic.mul_pos_direct hδ hδ
    have hEq : δ * δ = δ ^ 2 := by ring1
    rwa [hEq] at h
  have hPos : 0 < normSq u := hδ2Pos.trans_le hu
  have huNe : u ≠ 0 := by
    intro h0; rw [h0, normSq_zero] at hPos; exact hPos.ne rfl
  refine ⟨huNe, ?_⟩
  rw [normSq_eq_canonical, Canonical.normSq_inv u huNe, ← normSq_eq_canonical]
  have hInvLe : (normSq u)⁻¹ ≤ (δ ^ 2)⁻¹ := Field.inv_le_inv_of_pos_direct hδ2Pos hu
  have hEq : (δ ^ 2)⁻¹ = (1 / δ) ^ 2 := by
    have hδNe : δ ≠ 0 := hδ.ne'
    have hδ2Ne : δ ^ 2 ≠ 0 := hδ2Pos.ne'
    apply mul_right_cancel_of_ne hδ2Ne
    rw [inv_mul_cancel (δ ^ 2) hδ2Ne]
    symm
    calc (1 / δ) ^ 2 * δ ^ 2 = (1 / δ * δ) ^ 2 := by ring1
      _ = 1 ^ 2 := by rw [div_mul_cancel_of_ne 1 δ hδNe]
      _ = 1 := by ring1
  rwa [← hEq]

/-- Sharp Lipschitz bound on Gaussian inversion:
`normSq (u⁻¹ - v⁻¹) ≤ (e / (δ₁ * δ₂))²`. -/
theorem normSq_inv_sub_inv_le_sq {u v : Canonical} {δ1 δ2 e : Rational}
    (hδ1 : 0 < δ1) (hδ2 : 0 < δ2)
    (hu : δ1 ^ 2 ≤ normSq u) (hv : δ2 ^ 2 ≤ normSq v)
    (hDiff : normSq (u - v) ≤ e ^ 2) :
    normSq (u⁻¹ - v⁻¹) ≤ (e / (δ1 * δ2)) ^ 2 := by
  have huInv := normSq_inv_le_sq hδ1 hu
  have hvInv := normSq_inv_le_sq hδ2 hv
  have hId : u⁻¹ - v⁻¹ = (v - u) * (u⁻¹ * v⁻¹) := by
    have huMul : u⁻¹ * u = 1 := Canonical.inv_mul_cancel u huInv.1
    have hvMul : v⁻¹ * v = 1 := Canonical.inv_mul_cancel v hvInv.1
    calc u⁻¹ - v⁻¹ = u⁻¹ * (v⁻¹ * v) - (u⁻¹ * u) * v⁻¹ := by rw [hvMul, huMul]; ring1
      _ = (v - u) * (u⁻¹ * v⁻¹) := by ring1
  rw [hId]
  have hVU : normSq (v - u) ≤ e ^ 2 := by
    have hNeg : v - u = -(u - v) := by ring1
    rw [hNeg, normSq_neg]; exact hDiff
  have hProd : normSq ((v - u) * (u⁻¹ * v⁻¹)) ≤ (e * ((1 / δ1) * (1 / δ2))) ^ 2 :=
    normSq_mul_le_sq hVU (normSq_mul_le_sq huInv.2 hvInv.2)
  have hEq : e * (1 / δ1 * (1 / δ2)) = e / (δ1 * δ2) := by
    have h1Ne : δ1 ≠ 0 := hδ1.ne'
    have h2Ne : δ2 ≠ 0 := hδ2.ne'
    have h12Pos : 0 < δ1 * δ2 := Arithmetic.mul_pos_direct hδ1 hδ2
    have h12Ne : δ1 * δ2 ≠ 0 := h12Pos.ne'
    apply mul_right_cancel_of_ne h12Ne
    rw [div_mul_cancel_of_ne e (δ1 * δ2) h12Ne]
    calc e * (1 / δ1 * (1 / δ2)) * (δ1 * δ2)
        = e * (1 / δ1 * δ1) * (1 / δ2 * δ2) := by ring1
      _ = e * 1 * 1 := by
            rw [div_mul_cancel_of_ne 1 δ1 h1Ne, div_mul_cancel_of_ne 1 δ2 h2Ne]
      _ = e := by ring1
  rwa [hEq] at hProd

end

end Purelib.Data.Gaussian.Norm.SharpTriangle
