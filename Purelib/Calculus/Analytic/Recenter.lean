module

import Purelib.Algebra.FiniteSum.Prefix
public import Purelib.Calculus.Analytic.ComplexVal
public import Purelib.Calculus.Analytic.Element
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Choose
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Algebra.Group.Negation
import Purelib.Algebra.NatCast
import Purelib.Data.Gaussian.Norm.SharpTriangle
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Constructive Taylor recentering of analytic elements

Re-expands an `AnalyticElement` centered at `c` with radius `R` around any new Gaussian rational
center `c'` with `normSq (c' - c) ≤ δ²` and `0 ≤ δ < R`, yielding a new `AnalyticElement` on the
disk of radius `R - δ` with sharp Cauchy majorant `M * R / (R - δ)` and proving exact evaluation
agreement on the overlap. All binomial-series majorants and cutoffs are purely rational with zero
transcendentals, zero square roots, and zero axioms.
-/

namespace Purelib.Calculus.Analytic

open Purelib.Algebra
open Purelib.Algebra.FiniteSum
open Purelib.Calculus.Analytic.ComplexVal
open Purelib.Calculus.Analytic.Majorant
open Purelib.Calculus.Analytic.AnalyticElement
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_eq_canonical)
open Purelib.Data.Gaussian.Norm.SharpTriangle (normSq_pow_le_sq)
open Purelib.Data.Nat.Choose.Pascal
  (choose choose_zero_right choose_self choose_succ_succ)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_le_direct)
open Purelib.Data.Rat.Fraction.Field
  (div_mul_cancel_of_ne mul_right_cancel_of_ne)
open Purelib.Data.Rat.Fraction.Order

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

namespace AnalyticElement

public section

private theorem rat_add_nonneg {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := Arithmetic.add_le_add_direct ha hb
  rwa [_root_.add_zero] at h

private theorem natCast_nonneg_rat (n : Nat) : (0 : Rational) ≤ (n : Rational) := by
  have h := natCast_le_direct (Nat.zero_le n)
  rwa [Nat.cast_zero] at h

private theorem choose_cast_nonneg (n k : Nat) : (0 : Rational) ≤ (choose n k : Rational) :=
  natCast_nonneg_rat _

private theorem normLe_ofRat_nonneg {q : Rational} (hq : 0 ≤ q) : NormLe (ofRat q) q := by
  apply (normLe_ofGaussian_iff ⟨q, 0⟩ hq).mpr
  rw [normSq_eq_canonical]
  change q * q + 0 * 0 ≤ q ^ 2
  have hEq : q * q + 0 * 0 = q ^ 2 := by ring1
  rw [hEq]

private theorem ofRat_add_eqv (a b : Rational) :
    Eqv (ComplexVal.add (ofRat a) (ofRat b)) (ofRat (a + b)) := by
  have hG : (⟨a, 0⟩ : Canonical) + ⟨b, 0⟩ = ⟨a + b, 0⟩ := by
    apply Purelib.Data.Gaussian.Basic.ext
    · rfl
    · change (0 : Rational) + 0 = 0; ring1
  exact eqv_trans (eqv_symm (ofGaussian_add ⟨a, 0⟩ ⟨b, 0⟩)) (by rw [hG]; exact eqv_refl _)

/-! ### Finite triangular index swap and binomial expansion for `ComplexVal` -/

private theorem triangle_swap_complex (f : Nat → Nat → ComplexVal) :
    ∀ L : Nat,
      Eqv (prefixSum (fun k => prefixSum (fun m => f m (k - m)) (k + 1)) L)
        (prefixSum (fun m => prefixSum (fun j => f m j) (L - m)) L) := by
  intro L
  induction L with
  | zero => exact eqv_refl zero
  | succ L ih =>
      change Eqv (ComplexVal.add
        (prefixSum (fun k => prefixSum (fun m => f m (k - m)) (k + 1)) L)
        (prefixSum (fun m => f m (L - m)) (L + 1))) _
      have h1 : Eqv (ComplexVal.add
          (prefixSum (fun k => prefixSum (fun m => f m (k - m)) (k + 1)) L)
          (prefixSum (fun m => f m (L - m)) (L + 1)))
        (ComplexVal.add
          (prefixSum (fun m => prefixSum (fun j => f m j) (L - m)) L)
          (prefixSum (fun m => f m (L - m)) (L + 1))) :=
        add_congr ih (eqv_refl _)
      have hPeel : Eqv
          (prefixSum (fun m => prefixSum (fun j => f m j) (L + 1 - m)) L)
          (ComplexVal.add
            (prefixSum (fun m => prefixSum (fun j => f m j) (L - m)) L)
            (prefixSum (fun m => f m (L - m)) L)) := by
        have hPoint : Eqv
            (prefixSum (fun m => prefixSum (fun j => f m j) (L + 1 - m)) L)
            (prefixSum (fun m => ComplexVal.add (prefixSum (fun j => f m j) (L - m)) (f m (L - m))) L) := by
          apply prefixSum_congr_lt
          intro m hm
          rw [show L + 1 - m = (L - m) + 1 by omega0]
          exact eqv_refl _
        exact eqv_trans hPoint (prefixSum_add _ _ L)
      have hLast : Eqv (prefixSum (fun j => f L j) (L + 1 - L)) (f L (L - L)) := by
        rw [show L + 1 - L = 1 by omega0, show L - L = 0 by omega0]
        exact zero_add (f L 0)
      have hRhs : Eqv
          (prefixSum (fun m => prefixSum (fun j => f m j) (L + 1 - m)) (L + 1))
          (ComplexVal.add
            (prefixSum (fun m => prefixSum (fun j => f m j) (L - m)) L)
            (prefixSum (fun m => f m (L - m)) (L + 1))) := by
        change Eqv (ComplexVal.add
          (prefixSum (fun m => prefixSum (fun j => f m j) (L + 1 - m)) L)
          (prefixSum (fun j => f L j) (L + 1 - L))) _
        exact eqv_trans (add_congr hPeel hLast) (add_assoc _ _ _)
      exact eqv_trans h1 (eqv_symm hRhs)

private theorem pow_add_eqv_binomial (a b : ComplexVal) :
    ∀ k : Nat,
      Eqv (ComplexVal.pow (ComplexVal.add a b) k)
        (prefixSum (fun m => ComplexVal.mul (ofRat (choose k m : Rational))
          (ComplexVal.mul (ComplexVal.pow a m) (ComplexVal.pow b (k - m)))) (k + 1)) := by
  intro k
  induction k with
  | zero =>
      have hR : Eqv (prefixSum (fun m => ComplexVal.mul (ofRat (choose 0 m : Rational))
          (ComplexVal.mul (ComplexVal.pow a m) (ComplexVal.pow b (0 - m)))) 1) one := by
        change Eqv (ComplexVal.add zero (ComplexVal.mul (ofRat (choose 0 0 : Rational))
          (ComplexVal.mul one one))) one
        rw [choose_zero_right, Nat.cast_one]
        exact eqv_trans (zero_add _) (eqv_trans (mul_congr (eqv_refl one) (mul_one one)) (mul_one one))
      exact eqv_symm hR
  | succ k ih =>
      have hStep1 : Eqv (ComplexVal.pow (ComplexVal.add a b) (k + 1))
          (ComplexVal.mul (prefixSum (fun m => ComplexVal.mul (ofRat (choose k m : Rational))
            (ComplexVal.mul (ComplexVal.pow a m) (ComplexVal.pow b (k - m)))) (k + 1))
            (ComplexVal.add a b)) :=
        mul_congr ih (eqv_refl _)
      have hMulDist : Eqv
          (ComplexVal.mul (prefixSum (fun m => ComplexVal.mul (ofRat (choose k m : Rational))
            (ComplexVal.mul (ComplexVal.pow a m) (ComplexVal.pow b (k - m)))) (k + 1))
            (ComplexVal.add a b))
          (ComplexVal.add
            (prefixSum (fun m => ComplexVal.mul (ofRat (choose k m : Rational))
              (ComplexVal.mul (ComplexVal.pow a (m + 1)) (ComplexVal.pow b (k - m)))) (k + 1))
            (prefixSum (fun m => ComplexVal.mul (ofRat (choose k m : Rational))
              (ComplexVal.mul (ComplexVal.pow a m) (ComplexVal.pow b (k - m + 1)))) (k + 1))) := by
        let f0 : Nat → ComplexVal := fun m => ComplexVal.mul (ofRat (choose k m : Rational))
          (ComplexVal.mul (ComplexVal.pow a m) (ComplexVal.pow b (k - m)))
        have hA : Eqv (ComplexVal.mul (prefixSum f0 (k + 1)) a)
            (prefixSum (fun m => ComplexVal.mul (ofRat (choose k m : Rational))
              (ComplexVal.mul (ComplexVal.pow a (m + 1)) (ComplexVal.pow b (k - m)))) (k + 1)) := by
          have h1 := eqv_trans (mul_comm (prefixSum f0 (k + 1)) a) (prefixSum_mul_left a f0 (k + 1))
          apply eqv_trans h1
          apply prefixSum_congr_lt
          intro m _
          exact eqv_trans (eqv_symm (mul_assoc a (ofRat (choose k m : Rational))
              (ComplexVal.mul (ComplexVal.pow a m) (ComplexVal.pow b (k - m)))))
            (eqv_trans (mul_congr (mul_comm a (ofRat (choose k m : Rational))) (eqv_refl _))
              (eqv_trans (mul_assoc (ofRat (choose k m : Rational)) a _)
                (mul_congr (eqv_refl _)
                  (eqv_trans (eqv_symm (mul_assoc a (ComplexVal.pow a m) (ComplexVal.pow b (k - m))))
                    (mul_congr (mul_comm a (ComplexVal.pow a m)) (eqv_refl _))))))
        have hB : Eqv (ComplexVal.mul (prefixSum f0 (k + 1)) b)
            (prefixSum (fun m => ComplexVal.mul (ofRat (choose k m : Rational))
              (ComplexVal.mul (ComplexVal.pow a m) (ComplexVal.pow b (k - m + 1)))) (k + 1)) := by
          have h1 := eqv_trans (mul_comm (prefixSum f0 (k + 1)) b) (prefixSum_mul_left b f0 (k + 1))
          apply eqv_trans h1
          apply prefixSum_congr_lt
          intro m _
          exact eqv_trans (eqv_symm (mul_assoc b (ofRat (choose k m : Rational))
              (ComplexVal.mul (ComplexVal.pow a m) (ComplexVal.pow b (k - m)))))
            (eqv_trans (mul_congr (mul_comm b (ofRat (choose k m : Rational))) (eqv_refl _))
              (eqv_trans (mul_assoc (ofRat (choose k m : Rational)) b _)
                (mul_congr (eqv_refl _)
                  (eqv_trans (eqv_symm (mul_assoc b (ComplexVal.pow a m) (ComplexVal.pow b (k - m))))
                    (eqv_trans (mul_congr (mul_comm b (ComplexVal.pow a m)) (eqv_refl _))
                      (eqv_trans (mul_assoc (ComplexVal.pow a m) b (ComplexVal.pow b (k - m)))
                        (mul_congr (eqv_refl _) (mul_comm b (ComplexVal.pow b (k - m))))))))))
        exact eqv_trans (ComplexVal.left_distrib (prefixSum f0 (k + 1)) a b) (add_congr hA hB)
      let termL : Nat → ComplexVal := fun m => ComplexVal.mul (ofRat (choose k m : Rational))
        (ComplexVal.mul (ComplexVal.pow a (m + 1)) (ComplexVal.pow b (k - m)))
      let termR : Nat → ComplexVal := fun m => ComplexVal.mul (ofRat (choose k m : Rational))
        (ComplexVal.mul (ComplexVal.pow a m) (ComplexVal.pow b (k - m + 1)))
      let termT : Nat → ComplexVal := fun m => ComplexVal.mul (ofRat (choose (k + 1) m : Rational))
        (ComplexVal.mul (ComplexVal.pow a m) (ComplexVal.pow b (k + 1 - m)))
      have h0 : Eqv (termR 0) (termT 0) := by
        show Eqv (ComplexVal.mul (ofRat (choose k 0 : Rational))
            (ComplexVal.mul (ComplexVal.pow a 0) (ComplexVal.pow b (k - 0 + 1))))
          (ComplexVal.mul (ofRat (choose (k + 1) 0 : Rational))
            (ComplexVal.mul (ComplexVal.pow a 0) (ComplexVal.pow b (k + 1 - 0))))
        rw [choose_zero_right, choose_zero_right, Nat.sub_zero, Nat.sub_zero]
        exact eqv_refl _
      have hLast : Eqv (termL k) (termT (k + 1)) := by
        show Eqv (ComplexVal.mul (ofRat (choose k k : Rational))
            (ComplexVal.mul (ComplexVal.pow a (k + 1)) (ComplexVal.pow b (k - k))))
          (ComplexVal.mul (ofRat (choose (k + 1) (k + 1) : Rational))
            (ComplexVal.mul (ComplexVal.pow a (k + 1)) (ComplexVal.pow b (k + 1 - (k + 1)))))
        rw [choose_self, choose_self, Nat.sub_self, Nat.sub_self]
        exact eqv_refl _
      have hMid : Eqv (ComplexVal.add (prefixSum termL k) (prefixSum (fun i => termR (i + 1)) k))
          (prefixSum (fun i => termT (i + 1)) k) := by
        apply eqv_trans (eqv_symm (prefixSum_add termL (fun i => termR (i + 1)) k))
        apply prefixSum_congr_lt
        intro i hi
        show Eqv (ComplexVal.add
            (ComplexVal.mul (ofRat (choose k i : Rational))
              (ComplexVal.mul (ComplexVal.pow a (i + 1)) (ComplexVal.pow b (k - i))))
            (ComplexVal.mul (ofRat (choose k (i + 1) : Rational))
              (ComplexVal.mul (ComplexVal.pow a (i + 1)) (ComplexVal.pow b (k - (i + 1) + 1)))))
          (ComplexVal.mul (ofRat (choose (k + 1) (i + 1) : Rational))
            (ComplexVal.mul (ComplexVal.pow a (i + 1)) (ComplexVal.pow b (k + 1 - (i + 1)))))
        rw [show k - (i + 1) + 1 = k - i by omega0, show k + 1 - (i + 1) = k - i by omega0,
          choose_succ_succ, NatCast.add]
        exact eqv_trans (eqv_symm (ComplexVal.right_distrib _ _ _))
          (mul_congr (ofRat_add_eqv _ _) (eqv_refl _))
      have hCombine : Eqv (ComplexVal.add (prefixSum termL (k + 1)) (prefixSum termR (k + 1)))
          (prefixSum termT (k + 2)) := by
        have hL1 : Eqv (ComplexVal.add (prefixSum termL (k + 1)) (prefixSum termR (k + 1)))
            (ComplexVal.add (ComplexVal.add (prefixSum termL k) (termL k))
              (ComplexVal.add (termR 0) (prefixSum (fun i => termR (i + 1)) k))) :=
          add_congr (eqv_refl _) (prefixSum_succ_front termR k)
        have hRearr : ∀ x1 x2 y1 y2 : ComplexVal,
            Eqv (ComplexVal.add (ComplexVal.add x1 x2) (ComplexVal.add y1 y2))
              (ComplexVal.add y1 (ComplexVal.add (ComplexVal.add x1 y2) x2)) := fun x1 x2 y1 y2 =>
          eqv_trans (add_assoc x1 x2 (ComplexVal.add y1 y2))
            (eqv_trans (add_congr (eqv_refl x1)
              (eqv_trans (eqv_symm (add_assoc x2 y1 y2))
                (eqv_trans (add_congr (add_comm x2 y1) (eqv_refl y2)) (add_assoc y1 x2 y2))))
              (eqv_trans (eqv_symm (add_assoc x1 y1 (ComplexVal.add x2 y2)))
                (eqv_trans (add_congr (add_comm x1 y1) (add_comm x2 y2))
                  (eqv_trans (add_assoc y1 x1 (ComplexVal.add y2 x2))
                    (add_congr (eqv_refl y1) (eqv_symm (add_assoc x1 y2 x2)))))))
        have hStep := eqv_trans hL1 (eqv_trans (hRearr _ _ _ _)
          (add_congr h0 (add_congr hMid hLast)))
        exact eqv_trans hStep (eqv_symm (prefixSum_succ_front termT (k + 1)))
      exact eqv_trans hStep1 (eqv_trans hMulDist hCombine)

/-! ### Recentered coefficients and element construction -/

/-- The `j`-th term in the Taylor recentering series for the `m`-th coefficient at `c'`. -/
def recenterTerm (E : AnalyticElement) (c' : Canonical) (m j : Nat) : ComplexVal :=
  ComplexVal.mul (ofRat (choose (m + j) m : Rational))
    (ComplexVal.mul (E.coeff (m + j)) (ofGaussian ((c' - E.center) ^ j)))

/-- Closed-form purely rational Cauchy cutoff for the `m`-th recentered Taylor coefficient. -/
def recenterCoeffCutoff (E : AnalyticElement) (δ : Rational) (m : Nat) (eps : Rational) : Nat :=
  let q := δ / E.radius
  let r := (1 + q) / 2
  let C := (E.majorant / E.radius ^ m) * (1 / (1 - r) ^ (m + 1)) / (1 - q / r)
  geomCutoff (q / r) C eps

private theorem recenterTerm_normLe (E : AnalyticElement) (c' : Canonical) (δ : Rational)
    (hδ0 : 0 ≤ δ) (hDist : normSq (c' - E.center) ≤ δ ^ 2) (m j : Nat) :
    NormLe (recenterTerm E c' m j)
      ((E.majorant / E.radius ^ m) * ((choose (m + j) m : Rational) * (δ / E.radius) ^ j)) := by
  have hRPos := E.radius_pos
  have hCho : NormLe (ofRat (choose (m + j) m : Rational)) (choose (m + j) m : Rational) :=
    normLe_ofRat_nonneg (choose_cast_nonneg _ _)
  have hCoeff : NormLe (E.coeff (m + j)) (E.majorant / E.radius ^ (m + j)) := E.coeff_bound (m + j)
  have hPow : NormLe (ofGaussian ((c' - E.center) ^ j)) (δ ^ j) :=
    (normLe_ofGaussian_iff _ (Arithmetic.pow_nonneg_direct hδ0 j)).mpr (normSq_pow_le_sq hDist j)
  have hMul := normLe_mul hCho (normLe_mul hCoeff hPow)
  have hEq : (choose (m + j) m : Rational) * (E.majorant / E.radius ^ (m + j) * δ ^ j) =
      (E.majorant / E.radius ^ m) * ((choose (m + j) m : Rational) * (δ / E.radius) ^ j) := by
    rw [pow_add_rat E.radius m j, div_pow_rat δ E.radius hRPos.ne' j]
    have hRm : E.radius ^ m ≠ 0 := (Arithmetic.pow_pos_direct hRPos m).ne'
    have hRj : E.radius ^ j ≠ 0 := (Arithmetic.pow_pos_direct hRPos j).ne'
    have hRmj : E.radius ^ m * E.radius ^ j ≠ 0 :=
      (Arithmetic.mul_pos_direct (Arithmetic.pow_pos_direct hRPos m) (Arithmetic.pow_pos_direct hRPos j)).ne'
    apply mul_right_cancel_of_ne hRmj
    generalize E.radius ^ m = rm at hRm hRmj ⊢
    generalize E.radius ^ j = rj at hRj hRmj ⊢
    generalize δ ^ j = dj
    calc (choose (m + j) m : Rational) * (E.majorant / (rm * rj) * dj) * (rm * rj)
        = (choose (m + j) m : Rational) * dj * (E.majorant / (rm * rj) * (rm * rj)) := by ring1
      _ = (choose (m + j) m : Rational) * dj * E.majorant := by
          rw [div_mul_cancel_of_ne E.majorant (rm * rj) hRmj]
      _ = (E.majorant / rm * rm) * ((choose (m + j) m : Rational) * (dj / rj * rj)) := by
          rw [div_mul_cancel_of_ne E.majorant rm hRm, div_mul_cancel_of_ne dj rj hRj]
          ring1
      _ = E.majorant / rm * ((choose (m + j) m : Rational) * (dj / rj)) * (rm * rj) := by ring1
  unfold recenterTerm
  rwa [hEq] at hMul

private theorem recenterCoeff_cauchy_ordered (E : AnalyticElement) (c' : Canonical) (δ : Rational)
    (hδ0 : 0 ≤ δ) (hδLt : δ < E.radius) (hDist : normSq (c' - E.center) ≤ δ ^ 2) (m : Nat)
    (eps : Rational) (hEps : 0 < eps) :
    ∀ n k : Nat, recenterCoeffCutoff E δ m eps ≤ n → n ≤ k →
      NormLe (ComplexVal.sub (prefixSum (recenterTerm E c' m) k) (prefixSum (recenterTerm E c' m) n)) eps := by
  intro n k hn hnk
  have hRPos := E.radius_pos
  have hq0 : 0 ≤ δ / E.radius := Field.div_nonneg_direct hδ0 hRPos.le
  have hq1 : δ / E.radius < 1 := by
    apply (Field.div_lt_iff_pos hRPos).mpr
    rwa [_root_.one_mul]
  set q := δ / E.radius
  set r := (1 + q) / 2
  have h2Pos : (0 : Rational) < 2 := by decide +kernel
  have h1q : 0 < 1 - q := Arithmetic.sub_pos_direct hq1
  have h1qPos : 0 < 1 + q := by
    have h := Arithmetic.add_pos_of_nonneg_of_pos_direct hq0 (show (0 : Rational) < 1 by decide +kernel)
    rwa [_root_.add_comm] at h
  have hrPos : 0 < r := Field.div_pos_direct h1qPos h2Pos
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
  have h1qr : 0 < 1 - q / r := Arithmetic.sub_pos_direct hqr1
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk
  have hSubTail : Eqv
      (ComplexVal.sub (prefixSum (recenterTerm E c' m) (n + d)) (prefixSum (recenterTerm E c' m) n))
      (prefixSum (fun i => recenterTerm E c' m (n + i)) d) :=
    prefixSum_sub_append (recenterTerm E c' m) n d
  have hTailNorm : NormLe (prefixSum (fun i => recenterTerm E c' m (n + i)) d)
      (Prefix.coordinateSum (fun i =>
        (E.majorant / E.radius ^ m) * ((choose (m + (n + i)) m : Rational) * q ^ (n + i))) d) := by
    apply normLe_prefixSum
    intro i _
    exact recenterTerm_normLe E c' δ hδ0 hDist m (n + i)
  rw [← Prefix.coordinateSum_scale_left] at hTailNorm
  have hTailLe := binom_tail_sum_le hq0 hq1 m n d
  have hMNonneg : 0 ≤ E.majorant / E.radius ^ m :=
    Field.div_nonneg_direct E.majorant_nonneg (Arithmetic.pow_pos_direct hRPos m).le
  have hBound1 := normLe_mono hTailNorm (Arithmetic.mul_le_mul_of_nonneg_left_direct hTailLe hMNonneg)
  have hPowAnti : (q / r) ^ n ≤ (q / r) ^ recenterCoeffCutoff E δ m eps := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add_rat]
    have hLe1 : ∀ s : Nat, (q / r) ^ s ≤ 1 := fun s => by
      induction s with
      | zero => rw [pow_zero]
      | succ s ihs =>
          rw [pow_succ]
          have h := Arithmetic.mul_le_mul_direct ihs hqr1.le hqr0 (by decide +kernel)
          rwa [_root_.mul_one] at h
    have h := Arithmetic.mul_le_mul_of_nonneg_left_direct (hLe1 t)
      (Arithmetic.pow_nonneg_direct hqr0 (recenterCoeffCutoff E δ m eps))
    rwa [_root_.mul_one] at h
  set C := (E.majorant / E.radius ^ m) * (1 / (1 - r) ^ (m + 1)) / (1 - q / r)
  have hCNonneg : 0 ≤ C := Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct hMNonneg
      (Field.div_nonneg_direct (by decide +kernel) (Arithmetic.pow_pos_direct h1r (m + 1)).le)) h1qr.le
  have hReorg : E.majorant / E.radius ^ m * (1 / (1 - r) ^ (m + 1) * ((q / r) ^ n / (1 - q / r))) =
      C * (q / r) ^ n := by
    change E.majorant / E.radius ^ m * (1 / (1 - r) ^ (m + 1) * ((q / r) ^ n / (1 - q / r))) =
      E.majorant / E.radius ^ m * (1 / (1 - r) ^ (m + 1)) / (1 - q / r) * (q / r) ^ n
    apply mul_right_cancel_of_ne h1qr.ne'
    generalize (q / r) ^ n = qrn
    generalize E.majorant / E.radius ^ m = mr
    generalize 1 / (1 - r) ^ (m + 1) = dr
    calc mr * (dr * (qrn / (1 - q / r))) * (1 - q / r)
        = mr * dr * (qrn / (1 - q / r) * (1 - q / r)) := by ring1
      _ = mr * dr * qrn := by rw [div_mul_cancel_of_ne qrn (1 - q / r) h1qr.ne']
      _ = (mr * dr / (1 - q / r) * (1 - q / r)) * qrn := by
          rw [div_mul_cancel_of_ne (mr * dr) (1 - q / r) h1qr.ne']
      _ = mr * dr / (1 - q / r) * qrn * (1 - q / r) := by ring1
  rw [hReorg] at hBound1
  have hBound2 : C * (q / r) ^ n ≤ eps :=
    Basic.le_trans _ _ _
      (Arithmetic.mul_le_mul_of_nonneg_left_direct hPowAnti hCNonneg)
      (geomCutoff_spec hqr0 hqr1 hEps)
  exact normLe_of_eqv (eqv_symm hSubTail) (normLe_mono hBound1 hBound2)

private theorem recenterCoeff_cauchy (E : AnalyticElement) (c' : Canonical) (δ : Rational)
    (hδ0 : 0 ≤ δ) (hδLt : δ < E.radius) (hDist : normSq (c' - E.center) ≤ δ ^ 2) (m : Nat)
    (eps : Rational) (hEps : 0 < eps) (n k : Nat)
    (hn : recenterCoeffCutoff E δ m eps ≤ n) (hk : recenterCoeffCutoff E δ m eps ≤ k) :
    NormLe (ComplexVal.sub (prefixSum (recenterTerm E c' m) n) (prefixSum (recenterTerm E c' m) k)) eps := by
  cases Nat.le_total n k with
  | inl hnk => exact normLe_sub_symm (recenterCoeff_cauchy_ordered E c' δ hδ0 hδLt hDist m eps hEps n k hn hnk)
  | inr hkn => exact recenterCoeff_cauchy_ordered E c' δ hδ0 hδLt hDist m eps hEps k n hk hkn

private theorem ofCauchySeq_normLe_of_forall {seq : Nat → ComplexVal}
    {cutoff : (eps : Rational) → 0 < eps → Nat}
    {hcauchy : ∀ eps (h : 0 < eps) m n, cutoff eps h ≤ m → cutoff eps h ≤ n →
      NormLe (ComplexVal.sub (seq m) (seq n)) eps}
    {B : Rational} (hB : 0 ≤ B) (hSeq : ∀ n : Nat, NormLe (seq n) B) :
    NormLe (ofCauchySeq seq cutoff hcauchy) B := by
  apply normLe_of_forall_add hB
  intro eps hEps
  have hTail : NormLe (ComplexVal.sub (ofCauchySeq seq cutoff hcauchy) (seq (cutoff eps hEps))) eps :=
    ofCauchySeq_tail_bound (N := cutoff eps hEps) hEps.le
      (fun n hn => hcauchy eps hEps n (cutoff eps hEps) hn (Nat.le_refl _))
  have hSum := normLe_add hTail (hSeq (cutoff eps hEps))
  have hEq : Eqv (ComplexVal.add
      (ComplexVal.sub (ofCauchySeq seq cutoff hcauchy) (seq (cutoff eps hEps))) (seq (cutoff eps hEps)))
      (ofCauchySeq seq cutoff hcauchy) :=
    eqv_trans (add_congr (sub_eqv_add_neg _ _) (eqv_refl _))
      (eqv_trans (add_assoc _ _ _)
        (eqv_trans (add_congr (eqv_refl _)
          (eqv_trans (add_comm _ _) (add_neg_eqv_zero _))) (add_zero _)))
  have hRes := normLe_of_eqv hEq hSum
  rwa [_root_.add_comm] at hRes

/-- The `m`-th Taylor coefficient of `E` recentered at `c'` with distance bound `δ < E.radius`:
`∑_{j ≥ 0} C(m + j, m) * E.coeff (m + j) * (c' - E.center)^j`. -/
def recenterCoeff (E : AnalyticElement) (c' : Canonical) (δ : Rational)
    (hδ0 : 0 ≤ δ) (hδLt : δ < E.radius) (hDist : normSq (c' - E.center) ≤ δ ^ 2)
    (m : Nat) : ComplexVal :=
  ofCauchySeq
    (fun N => prefixSum (recenterTerm E c' m) N)
    (fun eps _ => recenterCoeffCutoff E δ m eps)
    (recenterCoeff_cauchy E c' δ hδ0 hδLt hDist m)

/-- Tail bound for the partial sums defining `recenterCoeff`. -/
theorem recenterCoeff_tail_bound (E : AnalyticElement) (c' : Canonical) (δ : Rational)
    (hδ0 : 0 ≤ δ) (hδLt : δ < E.radius) (hDist : normSq (c' - E.center) ≤ δ ^ 2)
    (m : Nat) (eps : Rational) (hEps : 0 < eps) :
    ∀ n : Nat, recenterCoeffCutoff E δ m eps ≤ n →
      NormLe (ComplexVal.sub (recenterCoeff E c' δ hδ0 hδLt hDist m)
        (prefixSum (recenterTerm E c' m) n)) eps := by
  intro n hn
  exact ofCauchySeq_tail_bound (N := n) hEps.le
    (fun k hk => recenterCoeff_cauchy_ordered E c' δ hδ0 hδLt hDist m eps hEps n k hn hk)

/-- Exact Cauchy majorant bound on `recenterCoeff`:
`|b_m| ≤ (M * R / (R - δ)) / (R - δ)^m`. -/
theorem recenterCoeff_bound (E : AnalyticElement) (c' : Canonical) (δ : Rational)
    (hδ0 : 0 ≤ δ) (hδLt : δ < E.radius) (hDist : normSq (c' - E.center) ≤ δ ^ 2)
    (m : Nat) :
    NormLe (recenterCoeff E c' δ hδ0 hδLt hDist m)
      ((E.majorant * E.radius / (E.radius - δ)) / (E.radius - δ) ^ m) := by
  have hRPos := E.radius_pos
  have hRSubPos : 0 < E.radius - δ := Arithmetic.sub_pos_direct hδLt
  have hq0 : 0 ≤ δ / E.radius := Field.div_nonneg_direct hδ0 hRPos.le
  have hq1 : δ / E.radius < 1 := by
    apply (Field.div_lt_iff_pos hRPos).mpr
    rwa [_root_.one_mul]
  have hBNonneg : 0 ≤ (E.majorant * E.radius / (E.radius - δ)) / (E.radius - δ) ^ m :=
    Field.div_nonneg_direct
      (Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct E.majorant_nonneg hRPos.le) hRSubPos.le)
      (Arithmetic.pow_pos_direct hRSubPos m).le
  have hAlg : (E.majorant / E.radius ^ m) * (1 / (1 - δ / E.radius) ^ (m + 1)) =
      (E.majorant * E.radius / (E.radius - δ)) / (E.radius - δ) ^ m := by
    have h1qEq : 1 - δ / E.radius = (E.radius - δ) / E.radius := by
      apply mul_right_cancel_of_ne hRPos.ne'
      rw [div_mul_cancel_of_ne (E.radius - δ) E.radius hRPos.ne']
      calc (1 - δ / E.radius) * E.radius = E.radius - (δ / E.radius * E.radius) := by ring1
        _ = E.radius - δ := by rw [div_mul_cancel_of_ne δ E.radius hRPos.ne']
    rw [h1qEq, div_pow_rat (E.radius - δ) E.radius hRPos.ne' (m + 1)]
    have hRm : E.radius ^ m ≠ 0 := (Arithmetic.pow_pos_direct hRPos m).ne'
    have hRm1 : E.radius ^ (m + 1) ≠ 0 := (Arithmetic.pow_pos_direct hRPos (m + 1)).ne'
    have hDm : (E.radius - δ) ^ m ≠ 0 := (Arithmetic.pow_pos_direct hRSubPos m).ne'
    have hDm1 : (E.radius - δ) ^ (m + 1) ≠ 0 := (Arithmetic.pow_pos_direct hRSubPos (m + 1)).ne'
    have hFracNe : (E.radius - δ) ^ (m + 1) / E.radius ^ (m + 1) ≠ 0 :=
      (Field.div_pos_direct (Arithmetic.pow_pos_direct hRSubPos (m + 1)) (Arithmetic.pow_pos_direct hRPos (m + 1))).ne'
    have hInvFrac : 1 / ((E.radius - δ) ^ (m + 1) / E.radius ^ (m + 1)) =
        E.radius ^ (m + 1) / (E.radius - δ) ^ (m + 1) := by
      apply mul_right_cancel_of_ne hFracNe
      rw [div_mul_cancel_of_ne 1 _ hFracNe]
      apply mul_right_cancel_of_ne hRm1
      apply mul_right_cancel_of_ne hDm1
      generalize E.radius ^ (m + 1) = r1 at hRm1 ⊢
      generalize (E.radius - δ) ^ (m + 1) = d1 at hDm1 ⊢
      calc 1 * r1 * d1 = r1 * d1 := by ring1
        _ = (r1 / d1 * d1) * (d1 / r1 * r1) := by
            rw [div_mul_cancel_of_ne r1 d1 hDm1, div_mul_cancel_of_ne d1 r1 hRm1]
        _ = r1 / d1 * (d1 / r1) * r1 * d1 := by ring1
    rw [hInvFrac, div_div_eq (E.majorant * E.radius) (E.radius - δ) ((E.radius - δ) ^ m) hRSubPos.ne' hDm]
    have hDm1Eq : (E.radius - δ) * (E.radius - δ) ^ m = (E.radius - δ) ^ (m + 1) := by
      rw [pow_succ, _root_.mul_comm]
    rw [hDm1Eq]
    apply mul_right_cancel_of_ne hDm1
    rw [div_mul_cancel_of_ne (E.majorant * E.radius) _ hDm1]
    apply mul_right_cancel_of_ne hRm
    rw [pow_succ]
    generalize E.radius ^ m = rm at hRm ⊢
    generalize (E.radius - δ) ^ (m + 1) = d1 at hDm1 ⊢
    calc E.majorant / rm * (rm * E.radius / d1) * d1 * rm
        = (E.majorant / rm * rm) * (rm * E.radius / d1 * d1) := by ring1
      _ = E.majorant * (rm * E.radius) := by
          rw [div_mul_cancel_of_ne E.majorant rm hRm, div_mul_cancel_of_ne (rm * E.radius) d1 hDm1]
      _ = E.majorant * E.radius * rm := by ring1
  apply ofCauchySeq_normLe_of_forall hBNonneg
  intro N
  have hSumNorm : NormLe (prefixSum (recenterTerm E c' m) N)
      (Prefix.coordinateSum (fun j =>
        (E.majorant / E.radius ^ m) * ((choose (m + j) m : Rational) * (δ / E.radius) ^ j)) N) := by
    apply normLe_prefixSum
    intro j _
    exact recenterTerm_normLe E c' δ hδ0 hDist m j
  rw [← Prefix.coordinateSum_scale_left] at hSumNorm
  have hMNonneg : 0 ≤ E.majorant / E.radius ^ m :=
    Field.div_nonneg_direct E.majorant_nonneg (Arithmetic.pow_pos_direct hRPos m).le
  have hLe := Arithmetic.mul_le_mul_of_nonneg_left_direct (binom_series_sum_le hq0 hq1 m N) hMNonneg
  rw [hAlg] at hLe
  exact normLe_mono hSumNorm hLe

/-- Constructive Taylor recentering of `E` from `E.center` to `c'` with distance bound `δ < E.radius`.
Produces a new `AnalyticElement` on the disk of radius `E.radius - δ` with sharp Cauchy majorant
`E.majorant * E.radius / (E.radius - δ)`. -/
def recenter (E : AnalyticElement) (c' : Canonical) (δ : Rational)
    (hδ0 : 0 ≤ δ) (hδLt : δ < E.radius) (hDist : normSq (c' - E.center) ≤ δ ^ 2) :
    AnalyticElement where
  center := c'
  radius := E.radius - δ
  radius_pos := Arithmetic.sub_pos_direct hδLt
  majorant := E.majorant * E.radius / (E.radius - δ)
  majorant_nonneg := Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct E.majorant_nonneg E.radius_pos.le)
    (Arithmetic.sub_pos_direct hδLt).le
  coeff := recenterCoeff E c' δ hδ0 hδLt hDist
  coeff_bound := recenterCoeff_bound E c' δ hδ0 hδLt hDist

/-- Center of `recenter`. -/
@[simp] theorem recenter_center (E : AnalyticElement) (c' : Canonical) (δ : Rational)
    (hδ0 : 0 ≤ δ) (hδLt : δ < E.radius) (hDist : normSq (c' - E.center) ≤ δ ^ 2) :
    (recenter E c' δ hδ0 hδLt hDist).center = c' := by rfl

/-- Radius of `recenter`. -/
@[simp] theorem recenter_radius (E : AnalyticElement) (c' : Canonical) (δ : Rational)
    (hδ0 : 0 ≤ δ) (hδLt : δ < E.radius) (hDist : normSq (c' - E.center) ≤ δ ^ 2) :
    (recenter E c' δ hδ0 hδLt hDist).radius = E.radius - δ := by rfl

/-- Majorant of `recenter`. -/
@[simp] theorem recenter_majorant (E : AnalyticElement) (c' : Canonical) (δ : Rational)
    (hδ0 : 0 ≤ δ) (hδLt : δ < E.radius) (hDist : normSq (c' - E.center) ≤ δ ^ 2) :
    (recenter E c' δ hδ0 hδLt hDist).majorant = E.majorant * E.radius / (E.radius - δ) := by rfl

/-- Coefficients of `recenter`. -/
@[simp] theorem recenter_coeff (E : AnalyticElement) (c' : Canonical) (δ : Rational)
    (hδ0 : 0 ≤ δ) (hδLt : δ < E.radius) (hDist : normSq (c' - E.center) ≤ δ ^ 2) (m : Nat) :
    (recenter E c' δ hδ0 hδLt hDist).coeff m = recenterCoeff E c' δ hδ0 hδLt hDist m := by rfl

/-! ### Helper lemmas for `eval_recenter` -/

private theorem sub_add_sub_eqv (z : ComplexVal) (c c' : Canonical) :
    Eqv (ComplexVal.add (ComplexVal.sub z (ofGaussian c')) (ofGaussian (c' - c)))
      (ComplexVal.sub z (ofGaussian c)) := by
  have hDiff : Eqv (ofGaussian (c' - c)) (ComplexVal.sub (ofGaussian c') (ofGaussian c)) :=
    ofGaussian_sub c' c
  exact eqv_trans (add_congr (sub_eqv_add_neg z (ofGaussian c'))
      (eqv_trans hDiff (sub_eqv_add_neg (ofGaussian c') (ofGaussian c))))
    (eqv_trans (add_assoc z (ComplexVal.neg (ofGaussian c')) _)
      (eqv_trans (add_congr (eqv_refl z)
        (eqv_trans (eqv_symm (add_assoc (ComplexVal.neg (ofGaussian c')) (ofGaussian c') _))
          (eqv_trans (add_congr (eqv_trans (add_comm _ _) (add_neg_eqv_zero (ofGaussian c'))) (eqv_refl _))
            (zero_add _))))
        (eqv_symm (sub_eqv_add_neg z (ofGaussian c)))))

private theorem normLe_sub_of_recenter (z : ComplexVal) (c c' : Canonical) (ρ δ : Rational)
    (hδ0 : 0 ≤ δ) (hDist : normSq (c' - c) ≤ δ ^ 2)
    (hb : NormLe (ComplexVal.sub z (ofGaussian c')) ρ) :
    NormLe (ComplexVal.sub z (ofGaussian c)) (ρ + δ) := by
  have hB : NormLe (ofGaussian (c' - c)) δ := (normLe_ofGaussian_iff _ hδ0).mpr hDist
  exact normLe_of_eqv (sub_add_sub_eqv z c c') (normLe_add hb hB)

private def uniformCutoff (E : AnalyticElement) (δ ρ eps : Rational) (total : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
      let prev := uniformCutoff E δ ρ eps total k
      let tol := eps / (4 * ((total : Rational) + 1) * (ρ ^ k + 1))
      prev + recenterCoeffCutoff E δ k tol

private theorem uniformCutoff_ge (E : AnalyticElement) (δ ρ eps : Rational) (total : Nat) :
    ∀ (k m : Nat), m < k →
      recenterCoeffCutoff E δ m (eps / (4 * ((total : Rational) + 1) * (ρ ^ m + 1))) ≤
        uniformCutoff E δ ρ eps total k
  | 0, _, hm => (Nat.not_lt_zero _ hm).elim
  | k + 1, m, hm => by
      by_cases hEq : m = k
      · subst hEq
        exact Nat.le_add_left _ _
      · have hmLt : m < k := by omega0
        exact Nat.le_trans (uniformCutoff_ge E δ ρ eps total k m hmLt) (Nat.le_add_right _ _)

private theorem complexVal_four_step_sub (a b c d e : ComplexVal) {r1 r2 r3 r4 : Rational}
    (h1 : NormLe (ComplexVal.sub a b) r1)
    (h2 : NormLe (ComplexVal.sub b c) r2)
    (h3 : NormLe (ComplexVal.sub c d) r3)
    (h4 : NormLe (ComplexVal.sub d e) r4) :
    NormLe (ComplexVal.sub a e) (r1 + r2 + r3 + r4) :=
  normLe_sub_trans (normLe_sub_trans (normLe_sub_trans h1 h2) h3) h4

/-- **Recenter Agreement Theorem**: evaluating `recenter E c' δ` at any point `z` in the recentered
disk `|z - c'| ≤ ρ < R - δ` agrees with evaluating `E` at `z` in its original disk. -/
theorem eval_recenter (E : AnalyticElement) (c' : Canonical) (δ : Rational)
    (hδ0 : 0 ≤ δ) (hδLt : δ < E.radius) (hDist : normSq (c' - E.center) ≤ δ ^ 2)
    (z : ComplexVal)
    (ρ : Rational) (hρ0 : 0 ≤ ρ) (hρLt : ρ < (recenter E c' δ hδ0 hδLt hDist).radius)
    (hb : NormLe (ComplexVal.sub z (ofGaussian (recenter E c' δ hδ0 hδLt hDist).center)) ρ)
    (ρE : Rational) (hρE0 : 0 ≤ ρE) (hρELt : ρE < E.radius)
    (hbE : NormLe (ComplexVal.sub z (ofGaussian E.center)) ρE) :
    Eqv (eval (recenter E c' δ hδ0 hδLt hDist) z ρ hρ0 hρLt hb)
        (eval E z ρE hρE0 hρELt hbE) := by
  set E' := recenter E c' δ hδ0 hδLt hDist
  have hρLt' : ρ < E.radius - δ := castLt hρLt (recenter_radius E c' δ hδ0 hδLt hDist)
  have hb' : NormLe (ComplexVal.sub z (ofGaussian c')) ρ :=
    castCenter hb (recenter_center E c' δ hδ0 hδLt hDist)
  have hρδ0 : 0 ≤ ρ + δ := rat_add_nonneg hρ0 hδ0
  have hρδLt : ρ + δ < E.radius := by
    have h1 := Arithmetic.add_lt_add_right_direct hρLt' δ
    have hEq : E.radius - δ + δ = E.radius := by ring1
    rwa [hEq] at h1
  have hbSum : NormLe (ComplexVal.sub z (ofGaussian E.center)) (ρ + δ) :=
    normLe_sub_of_recenter z E.center c' ρ δ hδ0 hDist hb'
  -- Reduce to comparing against `eval E z (ρ + δ)`
  suffices hMain : Eqv (eval E' z ρ hρ0 hρLt hb) (eval E z (ρ + δ) hρδ0 hρδLt hbSum) by
    exact eqv_trans hMain (eval_congr_point E hρδ0 hρδLt hbSum hρE0 hρELt hbE (eqv_refl z))
  have hRPos := E.radius_pos
  have hq0 : 0 ≤ (ρ + δ) / E.radius := Field.div_nonneg_direct hρδ0 hRPos.le
  have hq1 : (ρ + δ) / E.radius < 1 := by
    apply (Field.div_lt_iff_pos hRPos).mpr
    rwa [_root_.one_mul]
  have h1q : 0 < 1 - (ρ + δ) / E.radius := Arithmetic.sub_pos_direct hq1
  apply eqv_of_forall_normLe_sub
  intro eps hEps
  have h4Pos : (0 : Rational) < 4 := by decide +kernel
  have hQtrPos : 0 < eps / 4 := Field.div_pos_direct hEps h4Pos
  let N1 := E'.evalCutoff ρ (eps / 4)
  let N2 := E.evalCutoff (ρ + δ) (eps / 4)
  let N3 := geomCutoff ((ρ + δ) / E.radius) (E.majorant / (1 - (ρ + δ) / E.radius)) (eps / 4)
  let N := N1 + N2 + N3
  let J := N + uniformCutoff E δ ρ eps N N
  have hN1 : N1 ≤ N := Nat.le_trans (Nat.le_add_right N1 N2) (Nat.le_add_right _ N3)
  have hN2 : N2 ≤ N := Nat.le_trans (Nat.le_add_left N2 N1) (Nat.le_add_right _ N3)
  have hN3 : N3 ≤ N := Nat.le_add_left N3 (N1 + N2)
  have hStep1 : NormLe (ComplexVal.sub (eval E' z ρ hρ0 hρLt hb) (partialSum E' z N)) (eps / 4) :=
    eval_tail_le_eps E' z ρ hρ0 hρLt hb (eps / 4) hQtrPos N hN1
  have hStep4 : NormLe (ComplexVal.sub (partialSum E z N)
      (eval E z (ρ + δ) hρδ0 hρδLt hbSum)) (eps / 4) :=
    normLe_sub_symm (eval_tail_le_eps E z (ρ + δ) hρδ0 hρδLt hbSum (eps / 4) hQtrPos N hN2)
  let a := ComplexVal.sub z (ofGaussian c')
  let S_NJ : ComplexVal := prefixSum (fun m =>
    ComplexVal.mul (prefixSum (recenterTerm E c' m) J) (ComplexVal.pow a m)) N
  have hStep2 : NormLe (ComplexVal.sub (partialSum E' z N) S_NJ) (eps / 4) := by
    have hDiffEq : Eqv (ComplexVal.sub (partialSum E' z N) S_NJ)
        (prefixSum (fun m => ComplexVal.mul
          (ComplexVal.sub (recenterCoeff E c' δ hδ0 hδLt hDist m) (prefixSum (recenterTerm E c' m) J))
          (ComplexVal.pow a m)) N) := by
      have hSub := prefixSum_sub
        (fun m => ComplexVal.mul (E'.coeff m) (ComplexVal.pow (ComplexVal.sub z (ofGaussian E'.center)) m))
        (fun m => ComplexVal.mul (prefixSum (recenterTerm E c' m) J) (ComplexVal.pow a m)) N
      apply eqv_trans (eqv_symm hSub)
      apply prefixSum_congr_lt
      intro m _
      have hC : E'.center = c' := recenter_center E c' δ hδ0 hδLt hDist
      have hCf : E'.coeff m = recenterCoeff E c' δ hδ0 hδLt hDist m :=
        recenter_coeff E c' δ hδ0 hδLt hDist m
      rw [hC, hCf]
      exact eqv_symm (ComplexVal.right_distrib_sub _ _ _)
    have hN1Pos : (0 : Rational) < (N : Rational) + 1 :=
      Arithmetic.add_pos_of_nonneg_of_pos_direct (natCast_nonneg_rat N) (by decide +kernel)
    have h4NPos : 0 < 4 * ((N : Rational) + 1) := Arithmetic.mul_pos_direct h4Pos hN1Pos
    have hNorm : NormLe (prefixSum (fun m => ComplexVal.mul
        (ComplexVal.sub (recenterCoeff E c' δ hδ0 hδLt hDist m) (prefixSum (recenterTerm E c' m) J))
        (ComplexVal.pow a m)) N)
        (Prefix.coordinateSum (fun _ => eps / (4 * ((N : Rational) + 1))) N) := by
      apply normLe_prefixSum
      intro m hm
      have hρm1Pos : (0 : Rational) < ρ ^ m + 1 :=
        Arithmetic.add_pos_of_nonneg_of_pos_direct (Arithmetic.pow_nonneg_direct hρ0 m) (by decide +kernel)
      have hDenPos : 0 < 4 * ((N : Rational) + 1) * (ρ ^ m + 1) :=
        Arithmetic.mul_pos_direct h4NPos hρm1Pos
      set tol := eps / (4 * ((N : Rational) + 1) * (ρ ^ m + 1))
      have hTolPos : 0 < tol := Field.div_pos_direct hEps hDenPos
      have hJGe : recenterCoeffCutoff E δ m tol ≤ J :=
        Nat.le_trans (uniformCutoff_ge E δ ρ eps N N m hm) (Nat.le_add_left _ N)
      have hCoeffErr := recenterCoeff_tail_bound E c' δ hδ0 hδLt hDist m tol hTolPos J hJGe
      have hPowNorm : NormLe (ComplexVal.pow a m) (ρ ^ m) := normLe_pow hb' m
      have hProd := normLe_mul hCoeffErr hPowNorm
      have hBoundLe : tol * ρ ^ m ≤ eps / (4 * ((N : Rational) + 1)) := by
        apply (Field.le_div_iff_pos h4NPos).mpr
        have hEq : tol * ρ ^ m * (4 * ((N : Rational) + 1)) =
            eps * (ρ ^ m / (ρ ^ m + 1)) := by
          change eps / (4 * ((N : Rational) + 1) * (ρ ^ m + 1)) * ρ ^ m * (4 * ((N : Rational) + 1)) = _
          apply mul_right_cancel_of_ne hρm1Pos.ne'
          generalize ρ ^ m = rm at hρm1Pos hDenPos ⊢
          calc eps / (4 * ((N : Rational) + 1) * (rm + 1)) * rm * (4 * ((N : Rational) + 1)) * (rm + 1)
              = (eps / (4 * ((N : Rational) + 1) * (rm + 1)) * (4 * ((N : Rational) + 1) * (rm + 1))) * rm := by
                ring1
            _ = eps * rm := by rw [div_mul_cancel_of_ne eps _ hDenPos.ne']
            _ = eps * (rm / (rm + 1) * (rm + 1)) := by rw [div_mul_cancel_of_ne rm (rm + 1) hρm1Pos.ne']
            _ = eps * (rm / (rm + 1)) * (rm + 1) := by ring1
        rw [hEq]
        have hFracLe1 : ρ ^ m / (ρ ^ m + 1) ≤ 1 := by
          apply (Field.div_le_iff_pos hρm1Pos).mpr
          rw [_root_.one_mul]
          have h := Arithmetic.add_le_add_direct (Basic.le_refl (ρ ^ m)) (by decide +kernel : (0 : Rational) ≤ 1)
          rwa [_root_.add_zero] at h
        have hM := Arithmetic.mul_le_mul_of_nonneg_left_direct hFracLe1 hEps.le
        rwa [_root_.mul_one] at hM
      exact normLe_mono hProd hBoundLe
    have hConstSum : ∀ (c0 : Rational) (k : Nat),
        Prefix.coordinateSum (fun _ => c0) k = (k : Rational) * c0 := by
      intro c0 k; induction k with
      | zero => rw [Prefix.coordinateSum_zero, Nat.cast_zero]; ring1
      | succ k ihk => rw [Prefix.coordinateSum_succ, ihk, NatCast.add, Nat.cast_one]; ring1
    rw [hConstSum] at hNorm
    have hSumLeQtr : (N : Rational) * (eps / (4 * ((N : Rational) + 1))) ≤ eps / 4 := by
      apply (Field.le_div_iff_pos h4Pos).mpr
      have hEq : (N : Rational) * (eps / (4 * ((N : Rational) + 1))) * 4 =
          eps * ((N : Rational) / ((N : Rational) + 1)) := by
        apply mul_right_cancel_of_ne hN1Pos.ne'
        calc (N : Rational) * (eps / (4 * ((N : Rational) + 1))) * 4 * ((N : Rational) + 1)
            = (N : Rational) * (eps / (4 * ((N : Rational) + 1)) * (4 * ((N : Rational) + 1))) := by ring1
          _ = (N : Rational) * eps := by rw [div_mul_cancel_of_ne eps _ h4NPos.ne']
          _ = eps * ((N : Rational) / ((N : Rational) + 1) * ((N : Rational) + 1)) := by
              rw [div_mul_cancel_of_ne (N : Rational) _ hN1Pos.ne']; ring1
          _ = eps * ((N : Rational) / ((N : Rational) + 1)) * ((N : Rational) + 1) := by ring1
      rw [hEq]
      have hFracLe1 : (N : Rational) / ((N : Rational) + 1) ≤ 1 := by
        apply (Field.div_le_iff_pos hN1Pos).mpr
        rw [_root_.one_mul]
        have h := Arithmetic.add_le_add_direct (Basic.le_refl (N : Rational)) (by decide +kernel : (0 : Rational) ≤ 1)
        rwa [_root_.add_zero] at h
      have hM := Arithmetic.mul_le_mul_of_nonneg_left_direct hFracLe1 hEps.le
      rwa [_root_.mul_one] at hM
    exact normLe_of_eqv (eqv_symm hDiffEq) (normLe_mono hNorm hSumLeQtr)
  have hStep3 : NormLe (ComplexVal.sub S_NJ (partialSum E z N)) (eps / 4) := by
    let termC : Nat → Nat → ComplexVal := fun m j =>
      ComplexVal.mul (recenterTerm E c' m j) (ComplexVal.pow a m)
    have hS_split : Eqv S_NJ
        (ComplexVal.add
          (prefixSum (fun m => prefixSum (fun j => termC m j) (N - m)) N)
          (prefixSum (fun m => prefixSum (fun i => termC m ((N - m) + i)) (J - (N - m))) N)) := by
      have hPush : Eqv S_NJ (prefixSum (fun m => prefixSum (fun j => termC m j) J) N) := by
        apply prefixSum_congr_lt
        intro m _
        exact prefixSum_mul_right (recenterTerm E c' m) (ComplexVal.pow a m) J
      have hSplitEach : Eqv (prefixSum (fun m => prefixSum (fun j => termC m j) J) N)
          (prefixSum (fun m => ComplexVal.add
            (prefixSum (fun j => termC m j) (N - m))
            (prefixSum (fun i => termC m ((N - m) + i)) (J - (N - m)))) N) := by
        apply prefixSum_congr_lt
        intro m hm
        have hApp := prefixSum_append (fun j => termC m j) (N - m) (J - (N - m))
        rwa [show (N - m) + (J - (N - m)) = J by omega0] at hApp
      exact eqv_trans hPush (eqv_trans hSplitEach (prefixSum_add _ _ N))
    have hTriEq : Eqv (prefixSum (fun m => prefixSum (fun j => termC m j) (N - m)) N)
        (partialSum E z N) := by
      have hSwap := eqv_symm (triangle_swap_complex termC N)
      apply eqv_trans hSwap
      apply prefixSum_congr_lt
      intro k _
      have hPowZ : Eqv (ComplexVal.pow (ComplexVal.sub z (ofGaussian E.center)) k)
          (prefixSum (fun m => ComplexVal.mul (ofRat (choose k m : Rational))
            (ComplexVal.mul (ComplexVal.pow a m) (ComplexVal.pow (ofGaussian (c' - E.center)) (k - m))))
            (k + 1)) :=
        eqv_trans (pow_congr (eqv_symm (sub_add_sub_eqv z E.center c')) k)
          (pow_add_eqv_binomial a (ofGaussian (c' - E.center)) k)
      have hMulZ := eqv_trans (mul_congr (eqv_refl (E.coeff k)) hPowZ)
        (prefixSum_mul_left (E.coeff k) _ (k + 1))
      apply eqv_trans _ (eqv_symm hMulZ)
      apply prefixSum_congr_lt
      intro m hm
      have hAddSub : m + (k - m) = k := Nat.add_sub_of_le (Nat.le_of_lt_succ hm)
      show Eqv (ComplexVal.mul (ComplexVal.mul (ofRat (choose (m + (k - m)) m : Rational))
          (ComplexVal.mul (E.coeff (m + (k - m))) (ofGaussian ((c' - E.center) ^ (k - m)))))
          (ComplexVal.pow a m))
        (ComplexVal.mul (E.coeff k) (ComplexVal.mul (ofRat (choose k m : Rational))
          (ComplexVal.mul (ComplexVal.pow a m) (ComplexVal.pow (ofGaussian (c' - E.center)) (k - m)))))
      rw [hAddSub]
      have hPowG := ofGaussian_pow (c' - E.center) (k - m)
      exact eqv_trans (mul_congr (mul_congr (eqv_refl _) (mul_congr (eqv_refl _) hPowG)) (eqv_refl _))
        (eqv_trans (mul_assoc (ofRat (choose k m : Rational)) _ _)
          (eqv_trans (mul_congr (eqv_refl _)
            (eqv_trans (mul_assoc (E.coeff k) _ _)
              (mul_congr (eqv_refl _) (mul_comm _ _))))
            (eqv_trans (eqv_symm (mul_assoc (ofRat (choose k m : Rational)) (E.coeff k) _))
              (eqv_trans (mul_congr (mul_comm _ _) (eqv_refl _))
                (mul_assoc (E.coeff k) (ofRat (choose k m : Rational)) _)))))
    let corner : ComplexVal :=
      prefixSum (fun m => prefixSum (fun i => termC m ((N - m) + i)) (J - (N - m))) N
    have hDiffCorner : Eqv (ComplexVal.sub S_NJ (partialSum E z N)) corner := by
      have h1 := sub_congr (eqv_trans hS_split (add_congr hTriEq (eqv_refl corner))) (eqv_refl (partialSum E z N))
      have hCancel : ∀ x y : ComplexVal, Eqv (ComplexVal.sub (ComplexVal.add x y) x) y := fun x y =>
        eqv_trans (sub_eqv_add_neg (ComplexVal.add x y) x)
          (eqv_trans (add_congr (add_comm x y) (eqv_refl (ComplexVal.neg x)))
            (eqv_trans (add_assoc y x (ComplexVal.neg x))
              (eqv_trans (add_congr (eqv_refl y) (add_neg_eqv_zero x)) (add_zero y))))
      exact eqv_trans h1 (hCancel _ _)
    let termR : Nat → Nat → Rational := fun m j =>
      (E.majorant / E.radius ^ m) * ((choose (m + j) m : Rational) * (δ / E.radius) ^ j) * ρ ^ m
    have hTermRNonneg : ∀ m j : Nat, 0 ≤ termR m j := fun m j =>
      Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct
          (Field.div_nonneg_direct E.majorant_nonneg (Arithmetic.pow_pos_direct hRPos m).le)
          (Arithmetic.mul_nonneg_direct (choose_cast_nonneg _ _)
            (Arithmetic.pow_nonneg_direct (Field.div_nonneg_direct hδ0 hRPos.le) j)))
        (Arithmetic.pow_nonneg_direct hρ0 m)
    have hCornerNorm : NormLe corner
        (Prefix.coordinateSum (fun m =>
          Prefix.coordinateSum (fun i => termR m ((N - m) + i)) (J - (N - m))) N) := by
      apply normLe_prefixSum
      intro m _
      apply normLe_prefixSum
      intro i _
      exact normLe_mul (recenterTerm_normLe E c' δ hδ0 hDist m ((N - m) + i)) (normLe_pow hb' m)
    let triRat : Nat → Rational := fun L =>
      Prefix.coordinateSum (fun m => Prefix.coordinateSum (fun j => termR m j) (L - m)) L
    have hCornerPlusTri : triRat N +
        Prefix.coordinateSum (fun m =>
          Prefix.coordinateSum (fun i => termR m ((N - m) + i)) (J - (N - m))) N ≤
        triRat (N + J) := by
      show Prefix.coordinateSum (fun m => Prefix.coordinateSum (fun j => termR m j) (N - m)) N +
          Prefix.coordinateSum (fun m =>
            Prefix.coordinateSum (fun i => termR m ((N - m) + i)) (J - (N - m))) N ≤
        Prefix.coordinateSum (fun m => Prefix.coordinateSum (fun j => termR m j) (N + J - m)) (N + J)
      rw [← Prefix.coordinateSum_add]
      have hCombine : Prefix.coordinateSum (fun m =>
          Prefix.coordinateSum (fun j => termR m j) (N - m) +
            Prefix.coordinateSum (fun i => termR m ((N - m) + i)) (J - (N - m))) N =
          Prefix.coordinateSum (fun m => Prefix.coordinateSum (fun j => termR m j) J) N := by
        apply Prefix.coordinateSum_congr_lt
        intro m hm
        have hJeq : J = (N - m) + (J - (N - m)) := by omega0
        rw [← coordSum_append (fun j => termR m j) (N - m) (J - (N - m)), ← hJeq]
      rw [hCombine]
      have hStepA : Prefix.coordinateSum (fun m => Prefix.coordinateSum (fun j => termR m j) J) N ≤
          Prefix.coordinateSum (fun m => Prefix.coordinateSum (fun j => termR m j) (N + J - m)) N := by
        apply coordSum_le_coordSum
        intro m hm
        exact coordSum_mono_len (fun j => termR m j) (hTermRNonneg m) (by omega0)
      have hStepB : Prefix.coordinateSum (fun m => Prefix.coordinateSum (fun j => termR m j) (N + J - m)) N ≤
          Prefix.coordinateSum (fun m => Prefix.coordinateSum (fun j => termR m j) (N + J - m)) (N + J) :=
        coordSum_mono_len _ (fun m => Prefix.coordinateSum_nonnegative _ (hTermRNonneg m) _) (Nat.le_add_right N J)
      exact Basic.le_trans _ _ _ hStepA hStepB
    have hTriEval : ∀ L : Nat, triRat L =
        E.majorant * Prefix.coordinateSum (fun k => ((ρ + δ) / E.radius) ^ k) L := by
      intro L
      show Prefix.coordinateSum (fun m => Prefix.coordinateSum (fun j => termR m j) (L - m)) L = _
      rw [← triangle_swap_rat termR L, Prefix.coordinateSum_scale_left]
      apply Prefix.coordinateSum_congr_lt
      intro k _
      have hInner : Prefix.coordinateSum (fun m => termR m (k - m)) (k + 1) =
          (E.majorant / E.radius ^ k) *
            Prefix.coordinateSum (fun m => (choose k m : Rational) * ρ ^ m * δ ^ (k - m)) (k + 1) := by
        rw [Prefix.coordinateSum_scale_left]
        apply Prefix.coordinateSum_congr_lt
        intro m hm
        have hAddSub : m + (k - m) = k := Nat.add_sub_of_le (Nat.le_of_lt_succ hm)
        show (E.majorant / E.radius ^ m) * ((choose (m + (k - m)) m : Rational) *
            (δ / E.radius) ^ (k - m)) * ρ ^ m =
          (E.majorant / E.radius ^ k) * ((choose k m : Rational) * ρ ^ m * δ ^ (k - m))
        rw [hAddSub, div_pow_rat δ E.radius hRPos.ne' (k - m)]
        have hRk : E.radius ^ k = E.radius ^ m * E.radius ^ (k - m) := by
          rw [← pow_add_rat, hAddSub]
        rw [hRk]
        have hRm : E.radius ^ m ≠ 0 := (Arithmetic.pow_pos_direct hRPos m).ne'
        have hRkm : E.radius ^ (k - m) ≠ 0 := (Arithmetic.pow_pos_direct hRPos (k - m)).ne'
        have hProdNe : E.radius ^ m * E.radius ^ (k - m) ≠ 0 :=
          (Arithmetic.mul_pos_direct (Arithmetic.pow_pos_direct hRPos m) (Arithmetic.pow_pos_direct hRPos (k - m))).ne'
        apply mul_right_cancel_of_ne hProdNe
        generalize E.radius ^ m = rm at hRm hProdNe ⊢
        generalize E.radius ^ (k - m) = rkm at hRkm hProdNe ⊢
        generalize ρ ^ m = pm
        generalize δ ^ (k - m) = dkm
        calc E.majorant / rm * ((choose k m : Rational) * (dkm / rkm)) * pm * (rm * rkm)
            = (E.majorant / rm * rm) * ((choose k m : Rational) * pm * (dkm / rkm * rkm)) := by ring1
          _ = E.majorant * ((choose k m : Rational) * pm * dkm) := by
              rw [div_mul_cancel_of_ne E.majorant rm hRm, div_mul_cancel_of_ne dkm rkm hRkm]
          _ = (E.majorant / (rm * rkm) * (rm * rkm)) * ((choose k m : Rational) * pm * dkm) := by
              rw [div_mul_cancel_of_ne E.majorant (rm * rkm) hProdNe]
          _ = E.majorant / (rm * rkm) * ((choose k m : Rational) * pm * dkm) * (rm * rkm) := by ring1
      rw [hInner, ← binom_expand_rat ρ δ k, div_pow_rat (ρ + δ) E.radius hRPos.ne' k]
      have hRk : E.radius ^ k ≠ 0 := (Arithmetic.pow_pos_direct hRPos k).ne'
      apply mul_right_cancel_of_ne hRk
      generalize E.radius ^ k = rk at hRk ⊢
      generalize (ρ + δ) ^ k = pdk
      calc E.majorant / rk * pdk * rk = (E.majorant / rk * rk) * pdk := by ring1
        _ = E.majorant * pdk := by rw [div_mul_cancel_of_ne E.majorant rk hRk]
        _ = E.majorant * (pdk / rk * rk) := by rw [div_mul_cancel_of_ne pdk rk hRk]
        _ = E.majorant * (pdk / rk) * rk := by ring1
    have hCornerBoundLe : Prefix.coordinateSum (fun m =>
        Prefix.coordinateSum (fun i => termR m ((N - m) + i)) (J - (N - m))) N ≤ eps / 4 := by
      have hSub1 : Prefix.coordinateSum (fun m =>
          Prefix.coordinateSum (fun i => termR m ((N - m) + i)) (J - (N - m))) N ≤
          triRat (N + J) - triRat N := by
        have hDiff : triRat (N + J) - triRat N -
            Prefix.coordinateSum (fun m =>
              Prefix.coordinateSum (fun i => termR m ((N - m) + i)) (J - (N - m))) N =
            triRat (N + J) - (triRat N +
              Prefix.coordinateSum (fun m =>
                Prefix.coordinateSum (fun i => termR m ((N - m) + i)) (J - (N - m))) N) := by
          ring1
        exact Arithmetic.le_of_sub_nonneg_direct (hDiff.symm ▸ Arithmetic.sub_nonneg_direct hCornerPlusTri)
      have hTailEq : triRat (N + J) - triRat N =
          E.majorant * Prefix.coordinateSum (fun i => ((ρ + δ) / E.radius) ^ (N + i)) J := by
        rw [hTriEval (N + J), hTriEval N, coordSum_append]
        ring1
      rw [hTailEq] at hSub1
      have hGeom := geom_tail_sum_le hq0 hq1 N J
      have hBoundM := Arithmetic.mul_le_mul_of_nonneg_left_direct hGeom E.majorant_nonneg
      have hPowAnti : ((ρ + δ) / E.radius) ^ N ≤ ((ρ + δ) / E.radius) ^ N3 := by
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hN3
        rw [ht, pow_add_rat]
        have hLe1 : ∀ s : Nat, ((ρ + δ) / E.radius) ^ s ≤ 1 := fun s => by
          induction s with
          | zero => rw [pow_zero]
          | succ s ihs =>
              rw [pow_succ]
              have h := Arithmetic.mul_le_mul_direct ihs hq1.le hq0 (by decide +kernel)
              rwa [_root_.mul_one] at h
        have h := Arithmetic.mul_le_mul_of_nonneg_left_direct (hLe1 t) (Arithmetic.pow_nonneg_direct hq0 N3)
        rwa [_root_.mul_one] at h
      have hMDiv : E.majorant * (((ρ + δ) / E.radius) ^ N / (1 - (ρ + δ) / E.radius)) =
          (E.majorant / (1 - (ρ + δ) / E.radius)) * ((ρ + δ) / E.radius) ^ N := by
        apply mul_right_cancel_of_ne h1q.ne'
        generalize ((ρ + δ) / E.radius) ^ N = qn
        calc E.majorant * (qn / (1 - (ρ + δ) / E.radius)) * (1 - (ρ + δ) / E.radius)
            = E.majorant * (qn / (1 - (ρ + δ) / E.radius) * (1 - (ρ + δ) / E.radius)) := by ring1
          _ = E.majorant * qn := by rw [div_mul_cancel_of_ne qn _ h1q.ne']
          _ = (E.majorant / (1 - (ρ + δ) / E.radius) * (1 - (ρ + δ) / E.radius)) * qn := by
              rw [div_mul_cancel_of_ne E.majorant _ h1q.ne']
          _ = E.majorant / (1 - (ρ + δ) / E.radius) * qn * (1 - (ρ + δ) / E.radius) := by ring1
      rw [hMDiv] at hBoundM
      have hCut := geomCutoff_spec hq0 hq1 hQtrPos (C := E.majorant / (1 - (ρ + δ) / E.radius))
      have hCNonneg : 0 ≤ E.majorant / (1 - (ρ + δ) / E.radius) :=
        Field.div_nonneg_direct E.majorant_nonneg h1q.le
      exact Basic.le_trans _ _ _ hSub1
        (Basic.le_trans _ _ _ hBoundM
          (Basic.le_trans _ _ _ (Arithmetic.mul_le_mul_of_nonneg_left_direct hPowAnti hCNonneg) hCut))
    exact normLe_of_eqv (eqv_symm hDiffCorner) (normLe_mono hCornerNorm hCornerBoundLe)
  have hFour := complexVal_four_step_sub _ _ _ _ _ hStep1 hStep2 hStep3 hStep4
  have hEpsEq : eps / 4 + eps / 4 + eps / 4 + eps / 4 = eps := by
    apply mul_right_cancel_of_ne h4Pos.ne'
    calc (eps / 4 + eps / 4 + eps / 4 + eps / 4) * 4 = 4 * (eps / 4 * 4) := by ring1
      _ = 4 * eps := by rw [div_mul_cancel_of_ne eps 4 h4Pos.ne']
      _ = eps * 4 := by ring1
  rwa [hEpsEq] at hFour

/-- Recenter agreement specialized to a Gaussian rational evaluation point `z : Canonical`. -/
theorem evalG_recenter (E : AnalyticElement) (c' : Canonical) (δ : Rational)
    (hδ0 : 0 ≤ δ) (hδLt : δ < E.radius) (hDist : normSq (c' - E.center) ≤ δ ^ 2)
    (z : Canonical)
    (ρ : Rational) (hρ0 : 0 ≤ ρ) (hρLt : ρ < (recenter E c' δ hδ0 hδLt hDist).radius)
    (hb : normSq (z - (recenter E c' δ hδ0 hδLt hDist).center) ≤ ρ ^ 2)
    (ρE : Rational) (hρE0 : 0 ≤ ρE) (hρELt : ρE < E.radius)
    (hbE : normSq (z - E.center) ≤ ρE ^ 2) :
    Eqv (evalG (recenter E c' δ hδ0 hδLt hDist) z ρ hρ0 hρLt hb)
        (evalG E z ρE hρE0 hρELt hbE) := by
  rw [evalG_eq_eval, evalG_eq_eval]
  exact eval_recenter E c' δ hδ0 hδLt hDist (ofGaussian z) ρ hρ0 hρLt
    (normLe_of_eqv (ofGaussian_sub z _) ((normLe_ofGaussian_iff _ hρ0).mpr hb))
    ρE hρE0 hρELt
    (normLe_of_eqv (ofGaussian_sub z _) ((normLe_ofGaussian_iff _ hρE0).mpr hbE))

/-- Recentering preserves vanishing of all Taylor coefficients (`AllZero`). -/
theorem recenter_allZero (E : AnalyticElement) (hZ : E.AllZero) (c' : Canonical) (δ : Rational)
    (hδ0 : 0 ≤ δ) (hδLt : δ < E.radius) (hDist : normSq (c' - E.center) ≤ δ ^ 2) :
    (recenter E c' δ hδ0 hδLt hDist).AllZero := by
  intro m
  apply eqv_of_forall_normLe_sub
  intro eps hEps
  have hTail := recenterCoeff_tail_bound E c' δ hδ0 hδLt hDist m eps hEps
    (recenterCoeffCutoff E δ m eps) (Nat.le_refl _)
  have hSumZero : Eqv (prefixSum (recenterTerm E c' m) (recenterCoeffCutoff E δ m eps)) zero := by
    apply prefixSum_eqv_zero
    intro j _
    exact eqv_trans (mul_congr (eqv_refl _)
      (eqv_trans (mul_congr (hZ (m + j)) (eqv_refl _)) (zero_mul _))) (mul_zero _)
  exact normLe_of_eqv (sub_congr (eqv_refl _) hSumZero) hTail

/-- Recentering preserves coefficientwise equivalence (`CoeffEqv`). -/
theorem recenter_congr {E1 E2 : AnalyticElement} (hEq : E1.CoeffEqv E2) (c' : Canonical)
    (δ1 δ2 : Rational) (hδ10 : 0 ≤ δ1) (hδ1Lt : δ1 < E1.radius)
    (hDist1 : normSq (c' - E1.center) ≤ δ1 ^ 2)
    (hδ20 : 0 ≤ δ2) (hδ2Lt : δ2 < E2.radius)
    (hDist2 : normSq (c' - E2.center) ≤ δ2 ^ 2) :
    CoeffEqv (recenter E1 c' δ1 hδ10 hδ1Lt hDist1) (recenter E2 c' δ2 hδ20 hδ2Lt hDist2) := by
  refine ⟨rfl, ?_⟩
  intro m
  apply eqv_of_forall_normLe_sub
  intro eps hEps
  have h2Pos : (0 : Rational) < 2 := by decide +kernel
  have hHalfPos : 0 < eps / 2 := Field.div_pos_direct hEps h2Pos
  let N := recenterCoeffCutoff E1 δ1 m (eps / 2) + recenterCoeffCutoff E2 δ2 m (eps / 2)
  have h1 := recenterCoeff_tail_bound E1 c' δ1 hδ10 hδ1Lt hDist1 m (eps / 2) hHalfPos N (Nat.le_add_right _ _)
  have h2 := normLe_sub_symm (recenterCoeff_tail_bound E2 c' δ2 hδ20 hδ2Lt hDist2 m (eps / 2) hHalfPos N
    (Nat.le_add_left _ _))
  have hSumEq : Eqv (prefixSum (recenterTerm E1 c' m) N) (prefixSum (recenterTerm E2 c' m) N) := by
    apply prefixSum_congr_lt
    intro j _
    have hCenter := hEq.1
    show Eqv (ComplexVal.mul (ofRat (choose (m + j) m : Rational))
        (ComplexVal.mul (E1.coeff (m + j)) (ofGaussian ((c' - E1.center) ^ j))))
      (ComplexVal.mul (ofRat (choose (m + j) m : Rational))
        (ComplexVal.mul (E2.coeff (m + j)) (ofGaussian ((c' - E2.center) ^ j))))
    rw [hCenter]
    exact mul_congr (eqv_refl _) (mul_congr (hEq.2 (m + j)) (eqv_refl _))
  have hTri : Eqv (ComplexVal.add
      (ComplexVal.sub (recenterCoeff E1 c' δ1 hδ10 hδ1Lt hDist1 m) (prefixSum (recenterTerm E1 c' m) N))
      (ComplexVal.sub (prefixSum (recenterTerm E2 c' m) N) (recenterCoeff E2 c' δ2 hδ20 hδ2Lt hDist2 m)))
      (ComplexVal.sub (recenterCoeff E1 c' δ1 hδ10 hδ1Lt hDist1 m)
        (recenterCoeff E2 c' δ2 hδ20 hδ2Lt hDist2 m)) := by
    have hMid := add_congr
      (sub_congr (eqv_refl (recenterCoeff E1 c' δ1 hδ10 hδ1Lt hDist1 m)) hSumEq)
      (eqv_refl (ComplexVal.sub (prefixSum (recenterTerm E2 c' m) N)
        (recenterCoeff E2 c' δ2 hδ20 hδ2Lt hDist2 m)))
    have hCancel : ∀ a b c : ComplexVal, Eqv (ComplexVal.add (ComplexVal.sub a b) (ComplexVal.sub b c))
        (ComplexVal.sub a c) := fun a b c =>
      eqv_trans (add_congr (sub_eqv_add_neg a b) (sub_eqv_add_neg b c))
        (eqv_trans (add_assoc a (ComplexVal.neg b) _)
          (eqv_trans (add_congr (eqv_refl a)
            (eqv_trans (eqv_symm (add_assoc (ComplexVal.neg b) b _))
              (eqv_trans (add_congr (eqv_trans (add_comm _ _) (add_neg_eqv_zero b)) (eqv_refl _))
                (zero_add _))))
            (eqv_symm (sub_eqv_add_neg a c))))
    exact eqv_trans hMid (hCancel _ _ _)
  have hHalfEq : eps / 2 + eps / 2 = eps := by
    apply mul_right_cancel_of_ne h2Pos.ne'
    calc (eps / 2 + eps / 2) * 2 = 2 * (eps / 2 * 2) := by ring1
      _ = 2 * eps := by rw [div_mul_cancel_of_ne eps 2 h2Pos.ne']
      _ = eps * 2 := by ring1
  have hSum := normLe_of_eqv hTri (normLe_add h1 h2)
  rwa [hHalfEq] at hSum

/-- Recentering an element at its own center with ANY distance bound `0 ≤ δ < E.radius` leaves
all Taylor coefficients unchanged. -/
theorem recenter_same_center (E : AnalyticElement) (δ : Rational)
    (hδ0 : 0 ≤ δ) (hδLt : δ < E.radius)
    (hDist : normSq (E.center - E.center) ≤ δ ^ 2) :
    CoeffEqv (recenter E E.center δ hδ0 hδLt hDist) E := by
  refine ⟨rfl, ?_⟩
  intro m
  apply eqv_of_forall_normLe_sub
  intro eps hEps
  let N := recenterCoeffCutoff E δ m eps + 1
  have hTail := recenterCoeff_tail_bound E E.center δ hδ0 hδLt hDist m eps hEps N (Nat.le_add_right _ 1)
  have hSumEq : Eqv (prefixSum (recenterTerm E E.center m) N) (E.coeff m) := by
    have hSplit := prefixSum_append (recenterTerm E E.center m) 1 (recenterCoeffCutoff E δ m eps)
    have hN1 : 1 + recenterCoeffCutoff E δ m eps = N := by omega0
    rw [hN1] at hSplit
    have hHead : Eqv (prefixSum (recenterTerm E E.center m) 1) (E.coeff m) := by
      change Eqv (ComplexVal.add zero (ComplexVal.mul (ofRat (choose (m + 0) m : Rational))
        (ComplexVal.mul (E.coeff (m + 0)) (ofGaussian ((E.center - E.center) ^ 0))))) (E.coeff m)
      rw [Nat.add_zero, choose_self, Nat.cast_one, pow_zero]
      exact eqv_trans (zero_add _)
        (eqv_trans (mul_congr (eqv_refl one) (eqv_trans (mul_congr (eqv_refl _) (eqv_refl one)) (mul_one _)))
          (one_mul _))
    have hZeroTail : Eqv (prefixSum (fun i => recenterTerm E E.center m (1 + i))
        (recenterCoeffCutoff E δ m eps)) zero := by
      apply prefixSum_eqv_zero
      intro i _
      show Eqv (ComplexVal.mul (ofRat (choose (m + (1 + i)) m : Rational))
        (ComplexVal.mul (E.coeff (m + (1 + i))) (ofGaussian ((E.center - E.center) ^ (1 + i))))) zero
      have hSub : E.center - E.center = 0 := by ring1
      have hPow : (0 : Canonical) ^ (1 + i) = 0 := by
        rw [show 1 + i = i + 1 by omega0, pow_succ]
        generalize (0 : Canonical) ^ i = zi
        change zi * 0 = 0; ring1
      rw [hSub, hPow]
      exact eqv_trans (mul_congr (eqv_refl _)
        (eqv_trans (mul_congr (eqv_refl _) (eqv_refl zero)) (mul_zero _))) (mul_zero _)
    exact eqv_trans hSplit (eqv_trans (add_congr hHead hZeroTail) (add_zero _))
  exact normLe_of_eqv (sub_congr (eqv_refl _) hSumEq) hTail

end

end AnalyticElement

end Purelib.Calculus.Analytic
