module

public import Purelib.Algebra.Radical.BallValue
public import Purelib.Algebra.Radical.Elimination
public import Purelib.Algebra.Radical.Newton
public import Purelib.Data.Fin.Bijection.Derived
public import Purelib.Data.Fin.Bijection.Generated
public import Purelib.Polynomial.Multivariate.Gaussian.Bounds
public import Purelib.Polynomial.Vieta.Loop
import Purelib.Algebra.Radical.RootTable
import Purelib.Data.Fin.Bijection.Derived.Projection
import Purelib.Data.Fin.Bijection.Derived.RatioKernel
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Analytic continuation and solvable monodromy of finite integral radical towers

Constructs explicit magnitude, Lipschitz, and Drazin-gap bounds for any
denominator-free `IntegralTower n h r` over Gaussian rationals, enumerates all
valid `BallValue` branch tables at regular basepoints, performs certified
step-by-step Newton continuation along finely subdivided coefficient-space
loops, and proves by structural induction on tower height that the resulting
monodromy action is solvable with derived length at most `h`.
-/

public section

namespace Purelib.Algebra.Radical.Continuation

open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection (Action)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg normSq_zero normSq_mul)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct natCast_le_direct)
open Purelib.Data.Rat.Fraction.Field (div_eq_mul_inv_direct mul_inv_cancel)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Order.Field
open Purelib.Polynomial.Multivariate.Gaussian.Bounds (normSqBound normSqBound_nonneg normSq_eval_le
  lipschitzSqBound lipschitzSqBound_nonneg normSq_eval_sub_le)
open Purelib.Polynomial.Vieta.Loop (AdjacentSteps)
open Purelib.Algebra.Radical
open Purelib.Algebra.Radical.BallValue (ApproxEq IsZero NormSqLe NormSqGe
  ofGaussian zero one add neg sub mul pow ringEval
  approxEq_refl approxEq_symm approxEq_trans
  isZero_of_not_not normSqLe_of_pow_le normSqGe_of_pow_ge
  normSqGe_of_mul_eqv_ofGaussian false_of_normSqLe_and_normSqGe
  not_isZero_of_normSqGe decideZeroOrGap normSq_sub_comm
  mul_sub_mul normSqLe_ofGaussian normSqLe_ofGaussian_sub)
open Purelib.Algebra.Radical.CharPoly (charPoly lowestTermDecomp charPoly_terms_ne_nil
  lowestTermDecomp_coeff_ne_zero)
open Purelib.Algebra.Radical.Elimination
open Purelib.Algebra.Radical.Newton (dMin dMin_pos newtonRadius newtonRadius_pos
  newtonRoot newtonRoot_pow_eq newtonRoot_close_of_res
  ratioMoveBound ratioMoveBound_pos unique_dth_root_in_ball transport_preserves_ratio)
open Purelib.Algebra.Radical.RootTable (allDthRoots)

attribute [local irreducible] Purelib.Algebra.Radical.Newton.ceilLog4

/-! ## Elementary rational and `BallValue` helpers -/

private theorem rat_min_le_left (a b : Rational) : min a b ≤ a := Basic.min_le_left a b

private theorem rat_min_le_right (a b : Rational) : min a b ≤ b := Basic.min_le_right a b

private theorem rat_lt_min {a b c : Rational} (ha : a < b) (hc : a < c) : a < min b c :=
  Basic.lt_min ha hc

private theorem rat_le_max_left (a b : Rational) : a ≤ max a b := Basic.le_max_left a b

private theorem rat_le_max_right (a b : Rational) : b ≤ max a b := Basic.le_max_right a b

private theorem rat_max_eq_right {a b : Rational} (h : a ≤ b) : max a b = b := Basic.max_eq_right h

private theorem div_mul_cancel_of_ne (a b : Rational) (hb : b ≠ 0) : (a / b) * b = a := by
  rw [div_eq_mul_inv_direct]
  calc a * b⁻¹ * b = a * (b * b⁻¹) := by ring1
  _ = a * 1 := by rw [mul_inv_cancel b hb]
  _ = a := by ring1

private theorem mul_div_cancel_left_of_ne (a b : Rational) (hb : b ≠ 0) : b * (a / b) = a := by
  rw [_root_.mul_comm b (a / b)]; exact div_mul_cancel_of_ne a b hb

private theorem rat_one_le_of_pos_natCast {m : Nat} (hm : 0 < m) : (1 : Rational) ≤ ((m : Nat) : Rational) := by
  have h := natCast_le_direct hm
  rwa [Nat.cast_one] at h

private theorem rat_one_le_mul {a b : Rational} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := by
  have h1 : (1 : Rational) * 1 ≤ a * b :=
    mul_le_mul_direct ha hb (by decide +kernel) ((by decide +kernel : (0 : Rational) ≤ 1).trans ha)
  rwa [_root_.one_mul] at h1

private theorem rat_one_le_pow {a : Rational} (ha : 1 ≤ a) : (k : Nat) → 1 ≤ a ^ k
  | 0 => by rw [pow_zero]
  | k + 1 => by rw [pow_succ]; exact rat_one_le_mul (rat_one_le_pow ha k) ha

private theorem rat_pow_le_pow_of_one_le {a : Rational} (ha : 1 ≤ a) {k m : Nat} (hkm : k ≤ m) :
    a ^ k ≤ a ^ m := by
  have hSub : k + (m - k) = m := Nat.add_sub_of_le hkm
  rw [← hSub, pow_add]
  have h1 : 1 ≤ a ^ (m - k) := rat_one_le_pow ha (m - k)
  have hK : 0 ≤ a ^ k := ((by decide +kernel : (0 : Rational) ≤ 1).trans (rat_one_le_pow ha k))
  calc a ^ k = a ^ k * 1 := by ring1
  _ ≤ a ^ k * a ^ (m - k) := mul_le_mul_of_nonneg_left_direct h1 hK

private theorem rat_pos_of_one_le {a : Rational} (ha : 1 ≤ a) : 0 < a :=
  lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1) ha

private theorem rat_nonneg_of_one_le {a : Rational} (ha : 1 ≤ a) : 0 ≤ a :=
  (rat_pos_of_one_le ha).le

private theorem normSqLe_sub_ofGaussian_approx (x : BallValue) {e : Rational} (he : 0 < e) :
    NormSqLe (sub x (ofGaussian (x.approx e he))) (4 * e) := by
  intro tol hTol
  refine ⟨e, he, fun d hd hdLe => ?_⟩
  have hd4 : 0 < d / 4 := div_pos_direct hd (by decide +kernel)
  have hd4Le : d / 4 ≤ e := by
    have h4 : d / 4 ≤ d := by
      rw [div_eq_mul_inv_direct]
      calc d * (4 : Rational)⁻¹ ≤ d * 1 := mul_le_mul_of_nonneg_left_direct (by decide +kernel) hd.le
      _ = d := by ring1
    exact h4.trans hdLe
  have hC := x.cauchy (d / 4) e hd4 he
  change normSq (x.approx (d / 4) hd4 + -(x.approx e he)) ≤ 4 * e + tol
  rw [← Purelib.Data.Gaussian.Basic.sub_eq_add_neg]
  calc normSq (x.approx (d / 4) hd4 - x.approx e he) ≤ 2 * (d / 4 + e) := hC
  _ ≤ 2 * (e + e) := mul_le_mul_of_nonneg_left_direct (add_le_add_direct hd4Le (le_refl e)) (by decide +kernel)
  _ = 4 * e := by ring1
  _ = 4 * e + 0 := by ring1
  _ ≤ 4 * e + tol := add_le_add_direct (le_refl _) hTol.le

private theorem normSqLe_ofGaussian_approx_sub (x : BallValue) {e : Rational} (he : 0 < e) :
    NormSqLe (sub (ofGaussian (x.approx e he)) x) (4 * e) :=
  BallValue.NormSqLe.congr (BallValue.neg_sub x (ofGaussian (x.approx e he)))
    (BallValue.NormSqLe.neg (normSqLe_sub_ofGaussian_approx x he))

private theorem normSqLe_ofGaussian_le_of_ball {x : BallValue} {B e : Rational}
    (hx : NormSqLe x B) (he : 0 < e) :
    NormSqLe (ofGaussian (x.approx e he)) (2 * B + 8 * e) := by
  have hEq : ApproxEq (add x (sub (ofGaussian (x.approx e he)) x)) (ofGaussian (x.approx e he)) := by
    have s1 := BallValue.add_comm x (sub (ofGaussian (x.approx e he)) x)
    have s2 := BallValue.add_assoc (ofGaussian (x.approx e he)) (neg x) x
    exact approxEq_trans s1 (approxEq_trans s2
      (approxEq_trans (BallValue.add_congr (approxEq_refl _) (BallValue.neg_add_cancel x)) (ringEval.add_zero _)))
  have hSum := BallValue.NormSqLe.add hx (normSqLe_ofGaussian_approx_sub x he)
  have hR : 2 * (B + 4 * e) = 2 * B + 8 * e := by ring1
  rw [hR] at hSum
  exact BallValue.NormSqLe.congr hEq hSum

/-- Explicit squared-norm Lipschitz constant for `x ↦ x ^ k` on `{|x|² ≤ B}`. -/
@[expose] def powLipConst (B : Rational) : Nat → Rational
  | 0 => 0
  | k + 1 => 2 * (B ^ k + B * powLipConst B k)

/-- `powLipConst B k` is nonnegative whenever `0 ≤ B`. -/
theorem powLipConst_nonneg {B : Rational} (hB : 0 ≤ B) : (k : Nat) → 0 ≤ powLipConst B k
  | 0 => le_refl 0
  | k + 1 =>
      mul_nonneg_direct (by decide +kernel)
        (add_nonneg (pow_nonneg_direct hB k) (mul_nonneg_direct hB (powLipConst_nonneg hB k)))

/-- `powLipConst B k` is monotone in the exponent when `1 ≤ B`. -/
theorem powLipConst_mono {B : Rational} (hB : 1 ≤ B) : {k m : Nat} → k ≤ m →
    powLipConst B k ≤ powLipConst B m := by
  have hStep : ∀ k, powLipConst B k ≤ powLipConst B (k + 1) := fun k => by
    have hBNN := rat_nonneg_of_one_le hB
    have hLP := powLipConst_nonneg hBNN k
    have hPow := pow_nonneg_direct hBNN k
    change powLipConst B k ≤ 2 * (B ^ k + B * powLipConst B k)
    have h1 : powLipConst B k ≤ B * powLipConst B k := by
      calc powLipConst B k = 1 * powLipConst B k := by ring1
      _ ≤ B * powLipConst B k := mul_le_mul_of_nonneg_right_direct hB hLP
    have h2 : B * powLipConst B k ≤ B ^ k + B * powLipConst B k := by
      calc B * powLipConst B k = 0 + B * powLipConst B k := by ring1
      _ ≤ B ^ k + B * powLipConst B k := add_le_add_direct hPow (le_refl _)
    have h3 : B ^ k + B * powLipConst B k ≤ 2 * (B ^ k + B * powLipConst B k) := by
      have hS := add_nonneg hPow (mul_nonneg_direct hBNN hLP)
      calc B ^ k + B * powLipConst B k = 1 * (B ^ k + B * powLipConst B k) := by ring1
      _ ≤ 2 * (B ^ k + B * powLipConst B k) := mul_le_mul_of_nonneg_right_direct (by decide +kernel) hS
    exact (h1.trans h2).trans h3
  intro k m hkm
  induction m with
  | zero =>
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm
      rw [hk0]
  | succ m ih =>
      by_cases hEq : k = m + 1
      · rw [hEq]
      · exact (ih (by omega0)).trans (hStep m)

private theorem sub_telescope_ball (a b c : BallValue) :
    ApproxEq (add (sub a b) (sub b c)) (sub a c) := by
  have s1 := BallValue.add_assoc a (neg b) (add b (neg c))
  have s2 : ApproxEq (add (neg b) (add b (neg c))) (neg c) :=
    approxEq_trans (approxEq_symm (BallValue.add_assoc (neg b) b (neg c)))
      (approxEq_trans (BallValue.add_congr (BallValue.neg_add_cancel b) (approxEq_refl _)) (BallValue.zero_add _))
  exact approxEq_trans s1 (BallValue.add_congr (approxEq_refl a) s2)

/-- Squared-norm Lipschitz bound for natural powers in `BallValue`. -/
theorem normSqLe_pow_sub_pow {x y : BallValue} {B d : Rational} (hB : 0 ≤ B) (hd : 0 ≤ d)
    (hx : NormSqLe x B) (hy : NormSqLe y B) (hxy : NormSqLe (sub x y) d) :
    (k : Nat) → NormSqLe (sub (pow x k) (pow y k)) (powLipConst B k * d)
  | 0 => by
      have h0 : powLipConst B 0 * d = 0 := by change 0 * d = 0; ring1
      rw [h0]
      exact BallValue.NormSqLe.congr (approxEq_symm (BallValue.sub_self one)) BallValue.NormSqLe.zero
  | k + 1 => by
      have ih := normSqLe_pow_sub_pow hB hd hx hy hxy k
      have hId : ApproxEq (add (mul (sub (pow x k) (pow y k)) x) (mul (pow y k) (sub x y)))
          (sub (pow x (k + 1)) (pow y (k + 1))) :=
        mul_sub_mul (pow y k) (pow x k) y x
      have hT1 : NormSqLe (mul (sub (pow x k) (pow y k)) x) (powLipConst B k * d * B) :=
        BallValue.NormSqLe.mul (mul_nonneg_direct (powLipConst_nonneg hB k) hd) hB ih hx
      have hT2 : NormSqLe (mul (pow y k) (sub x y)) (B ^ k * d) :=
        BallValue.NormSqLe.mul (pow_nonneg_direct hB k) hd (BallValue.NormSqLe.pow hB hy k) hxy
      have hSum := BallValue.NormSqLe.add hT1 hT2
      have hEq : 2 * (powLipConst B k * d * B + B ^ k * d) = powLipConst B (k + 1) * d := by
        change 2 * (powLipConst B k * d * B + B ^ k * d) = 2 * (B ^ k + B * powLipConst B k) * d
        ring1
      rw [hEq] at hSum
      exact BallValue.NormSqLe.congr hId hSum

private theorem sumFin_sub_ball : {m : Nat} → (f g : Fin m → BallValue) →
    ApproxEq (ringEval.sumFin fun i => sub (f i) (g i)) (sub (ringEval.sumFin f) (ringEval.sumFin g))
  | 0, _, _ => approxEq_symm (BallValue.sub_self zero)
  | _ + 1, f, g => by
      have ih := sumFin_sub_ball (fun i => f i.succ) (fun i => g i.succ)
      change ApproxEq (add (sub (f 0) (g 0)) (ringEval.sumFin fun i => sub (f i.succ) (g i.succ)))
        (sub (add (f 0) (ringEval.sumFin fun i => f i.succ)) (add (g 0) (ringEval.sumFin fun i => g i.succ)))
      have s1 := BallValue.add_congr (approxEq_refl (sub (f 0) (g 0))) ih
      have rearr : ∀ a b c d : BallValue,
          ApproxEq (add (sub a b) (sub c d)) (sub (add a c) (add b d)) := fun a b c d => by
        have r1 := BallValue.add_assoc a (neg b) (add c (neg d))
        have r2 : ApproxEq (add (neg b) (add c (neg d))) (add c (add (neg b) (neg d))) :=
          approxEq_trans (approxEq_symm (BallValue.add_assoc (neg b) c (neg d)))
            (approxEq_trans (BallValue.add_congr (BallValue.add_comm (neg b) c) (approxEq_refl _))
              (BallValue.add_assoc c (neg b) (neg d)))
        have r3 := approxEq_trans r1 (approxEq_trans (BallValue.add_congr (approxEq_refl a) r2)
          (approxEq_symm (BallValue.add_assoc a c (add (neg b) (neg d)))))
        exact approxEq_trans r3 (BallValue.add_congr (approxEq_refl _) (approxEq_symm (ringEval.neg_add b d)))
      exact approxEq_trans s1 (rearr _ _ _ _)

/-! ## Quantitative magnitude, Lipschitz, and Drazin-gap bounds for `IntegralTower` -/

/-- Maximum of `1` and a `Fin m`-indexed family of rationals. -/
@[expose] def finMaxRat : {m : Nat} → (Fin m → Rational) → Rational
  | 0, _ => 1
  | _ + 1, f => max (f 0) (finMaxRat fun i => f i.succ)

/-- `1 ≤ finMaxRat f`. -/
theorem one_le_finMaxRat : {m : Nat} → (f : Fin m → Rational) → 1 ≤ finMaxRat f
  | 0, _ => le_refl 1
  | _ + 1, f => (one_le_finMaxRat fun i => f i.succ).trans (rat_le_max_right _ _)

/-- Every entry is bounded above by `finMaxRat f`. -/
theorem le_finMaxRat : {m : Nat} → (f : Fin m → Rational) → (i : Fin m) → f i ≤ finMaxRat f
  | 0, _, i => Fin.elim0 i
  | _ + 1, f, i =>
      Fin.cases (rat_le_max_left _ _)
        (fun j => (le_finMaxRat (fun k => f k.succ) j).trans (rat_le_max_right _ _)) i

/-- Uniform upper bound (`≥ 1`) on squared norms of all base coefficients of `w : AlgElem n r`. -/
@[expose] def algCoeffMaxNormSq {n r : Nat} (w : AlgElem n r) (aBound : Rational) : Rational :=
  finMaxRat fun idx => normSqBound (w idx) aBound

/-- Uniform upper bound (`≥ 1`) on Lipschitz constants of all base coefficients of `w : AlgElem n r`. -/
@[expose] def algCoeffMaxLip {n r : Nat} (w : AlgElem n r) (aBound : Rational) : Rational :=
  finMaxRat fun idx => lipschitzSqBound (w idx) aBound

/-- Uniform upper bound (`≥ 1`) on every basis element `evalBasis ringEval T v idx` for valid states. -/
@[expose] def basisBound {n : Nat} : {j r : Nat} → IntegralTower n j r → Rational → Rational
  | 0, 1, .nil, _ => 1
  | _ + 1, _, .snoc (r := r) base d _ rel, aBound =>
      let bBase := basisBound base aBound
      let radBound := ((r : Nat) : Rational) ^ 2 * algCoeffMaxNormSq rel aBound * bBase
      bBase * radBound ^ d

/-- `1 ≤ basisBound T aBound`. -/
theorem one_le_basisBound {n : Nat} : {j r : Nat} → (T : IntegralTower n j r) → (aBound : Rational) →
    1 ≤ basisBound T aBound
  | 0, 1, .nil, _ => le_refl 1
  | _ + 1, _, .snoc (r := r) base d _ rel, aBound => by
      have hBase := one_le_basisBound base aBound
      have hR : (1 : Rational) ≤ ((r : Nat) : Rational) ^ 2 := by
        rw [pow_two]; exact rat_one_le_mul (rat_one_le_of_pos_natCast base.rank_pos)
          (rat_one_le_of_pos_natCast base.rank_pos)
      have hC := one_le_finMaxRat (fun idx => normSqBound (rel idx) aBound)
      have hRad : 1 ≤ ((r : Nat) : Rational) ^ 2 * algCoeffMaxNormSq rel aBound * basisBound base aBound :=
        rat_one_le_mul (rat_one_le_mul hR hC) hBase
      exact rat_one_le_mul hBase (rat_one_le_pow hRad d)

/-- Uniform upper bound (`≥ 1`) on `evalAlg ringEval T a v w` over the `aBound` box. -/
@[expose] def algElemBound {n j r : Nat} (T : IntegralTower n j r) (w : AlgElem n r)
    (aBound : Rational) : Rational :=
  ((r : Nat) : Rational) ^ 2 * algCoeffMaxNormSq w aBound * basisBound T aBound

/-- `1 ≤ algElemBound T w aBound`. -/
theorem one_le_algElemBound {n j r : Nat} (T : IntegralTower n j r) (w : AlgElem n r)
    (aBound : Rational) : 1 ≤ algElemBound T w aBound := by
  have hR : (1 : Rational) ≤ ((r : Nat) : Rational) ^ 2 := by
    rw [pow_two]; exact rat_one_le_mul (rat_one_le_of_pos_natCast T.rank_pos)
      (rat_one_le_of_pos_natCast T.rank_pos)
  exact rat_one_le_mul (rat_one_le_mul hR (one_le_finMaxRat _)) (one_le_basisBound T aBound)

private theorem nat_div_lt_of_lt_mul : {c a b : Nat} → a < b * c → a / b < c
  | 0, a, b, h => False.elim (Nat.not_lt_zero a (by rw [Nat.mul_zero] at h; exact h))
  | c + 1, a, b, h => by
      by_cases hb : b = 0
      · subst hb; rw [Nat.zero_mul] at h; exact False.elim (Nat.not_lt_zero a h)
      · have hbPos : 0 < b := Nat.pos_of_ne_zero hb
        by_cases hab : a < b
        · rw [Nat.div_eq_of_lt hab]; exact Nat.zero_lt_succ c
        · have haEq : a = (a - b) + b * 1 := by omega0
          have hSubLt : a - b < b * c := by
            rw [Nat.mul_succ] at h; omega0
          rw [haEq, Nat.add_mul_div_left (a - b) 1 hbPos]
          exact Nat.succ_lt_succ (nat_div_lt_of_lt_mul hSubLt)

/-- Every `evalBasis` entry of a valid integral tuple is bounded by `basisBound T aBound`. -/
theorem evalBasis_normSqLe {n : Nat} : {j r : Nat} → (T : IntegralTower n j r) →
    {aBound : Rational} → 1 ≤ aBound → (a : Fin n → Canonical) →
    (∀ k, normSq (a k) ≤ aBound) → (v : Fin j → BallValue) → ValidIntegral ringEval T a v →
    ∀ idx : Fin r, NormSqLe (evalBasis ringEval T v idx) (basisBound T aBound)
  | 0, 1, .nil, _, _, _, _, _, _, _ => BallValue.NormSqLe.one
  | j + 1, _, .snoc (r := r) base d dPos rel, aBound, hAB, a, ha, v, hVal, idx => by
      obtain ⟨hBaseVal, hPowEq⟩ := hVal
      have hBaseB := evalBasis_normSqLe base hAB a ha (fun i => v i.castSucc) hBaseVal
      have hRadLe : NormSqLe (evalAlg ringEval base a (fun i => v i.castSucc) rel)
          (algElemBound base rel aBound) := by
        have hTerm : ∀ i : Fin r,
            NormSqLe (mul (ofGaussian ((rel i).eval a)) (evalBasis ringEval base (fun k => v k.castSucc) i))
              (algCoeffMaxNormSq rel aBound * basisBound base aBound) := fun i =>
          BallValue.NormSqLe.mul (rat_nonneg_of_one_le (one_le_finMaxRat _))
            (rat_nonneg_of_one_le (one_le_basisBound base aBound))
            (BallValue.NormSqLe.mono (normSqLe_ofGaussian ((rel i).eval a))
              ((normSq_eval_le (rel i) (rat_nonneg_of_one_le hAB) a ha).trans
                (le_finMaxRat (fun m => normSqBound (rel m) aBound) i)))
            (hBaseB i)
        have hSum := BallValue.NormSqLe.sumFin
          (mul_nonneg_direct (rat_nonneg_of_one_le (one_le_finMaxRat _))
            (rat_nonneg_of_one_le (one_le_basisBound base aBound))) hTerm
        have hEq : ((r : Nat) : Rational) ^ 2 * ((finMaxRat fun idx => normSqBound (rel idx) aBound) *
            basisBound base aBound) = algElemBound base rel aBound := by
          unfold algElemBound algCoeffMaxNormSq; ring1
        rwa [hEq] at hSum
      have hRadGe1 : 1 ≤ algElemBound base rel aBound := one_le_algElemBound base rel aBound
      have hVLastLe : NormSqLe (v ⟨j, Nat.lt_succ_self j⟩) (algElemBound base rel aBound) := by
        have h1 := normSqLe_of_pow_le dPos (rat_nonneg_of_one_le hRadGe1)
          (BallValue.NormSqLe.congr (approxEq_symm hPowEq) hRadLe)
        have hMax : max (1 : Rational) (algElemBound base rel aBound) = algElemBound base rel aBound :=
          Basic.max_eq_right hRadGe1
        rwa [hMax] at h1
      let q : Nat := idx.val / r
      have hqLt : q < d := nat_div_lt_of_lt_mul idx.isLt
      have hPowLe : NormSqLe (pow (v ⟨j, Nat.lt_succ_self j⟩) q) (algElemBound base rel aBound ^ d) :=
        BallValue.NormSqLe.mono (BallValue.NormSqLe.pow (rat_nonneg_of_one_le hRadGe1) hVLastLe q)
          (rat_pow_le_pow_of_one_le hRadGe1 (Nat.le_of_lt hqLt))
      exact BallValue.NormSqLe.mul (rat_nonneg_of_one_le (one_le_basisBound base aBound))
        (rat_nonneg_of_one_le (rat_one_le_pow hRadGe1 d))
        (hBaseB ⟨idx.val % r, Nat.mod_lt _ base.rank_pos⟩) hPowLe

/-- Every `evalAlg` value at a valid integral tuple is bounded by `algElemBound T w aBound`. -/
theorem evalAlg_normSqLe {n j r : Nat} (T : IntegralTower n j r) (w : AlgElem n r)
    {aBound : Rational} (hAB : 1 ≤ aBound) (a : Fin n → Canonical)
    (ha : ∀ k, normSq (a k) ≤ aBound) (v : Fin j → BallValue) (hVal : ValidIntegral ringEval T a v) :
    NormSqLe (evalAlg ringEval T a v w) (algElemBound T w aBound) := by
  have hBaseB := evalBasis_normSqLe T hAB a ha v hVal
  have hTerm : ∀ i : Fin r,
      NormSqLe (mul (ofGaussian ((w i).eval a)) (evalBasis ringEval T v i))
        (algCoeffMaxNormSq w aBound * basisBound T aBound) := fun i =>
    BallValue.NormSqLe.mul (rat_nonneg_of_one_le (one_le_finMaxRat _))
      (rat_nonneg_of_one_le (one_le_basisBound T aBound))
      (BallValue.NormSqLe.mono (normSqLe_ofGaussian ((w i).eval a))
        ((normSq_eval_le (w i) (rat_nonneg_of_one_le hAB) a ha).trans
          (le_finMaxRat (fun m => normSqBound (w m) aBound) i)))
      (hBaseB i)
  have hSum := BallValue.NormSqLe.sumFin
    (mul_nonneg_direct (rat_nonneg_of_one_le (one_le_finMaxRat _))
      (rat_nonneg_of_one_le (one_le_basisBound T aBound))) hTerm
  have hEq : ((r : Nat) : Rational) ^ 2 * ((finMaxRat fun idx => normSqBound (w idx) aBound) *
      basisBound T aBound) = algElemBound T w aBound := by
    unfold algElemBound algCoeffMaxNormSq; ring1
  rwa [hEq] at hSum

/-- Coordinate bound on the top radical of a `.snoc` tower. -/
theorem validIntegral_last_normSqLe {n j r : Nat} (base : IntegralTower n j r) (d : Nat)
    (dPos : 0 < d) (rel : AlgElem n r) {aBound : Rational} (hAB : 1 ≤ aBound)
    (a : Fin n → Canonical) (ha : ∀ k, normSq (a k) ≤ aBound)
    (v : Fin (j + 1) → BallValue) (hVal : ValidIntegral ringEval (.snoc base d dPos rel) a v) :
    NormSqLe (v ⟨j, Nat.lt_succ_self j⟩) (algElemBound base rel aBound) := by
  have hRadLe := evalAlg_normSqLe base rel hAB a ha (fun i => v i.castSucc) hVal.1
  have hRadGe1 := one_le_algElemBound base rel aBound
  have h1 := normSqLe_of_pow_le dPos (rat_nonneg_of_one_le hRadGe1)
    (BallValue.NormSqLe.congr (approxEq_symm hVal.2) hRadLe)
  have hMax : max (1 : Rational) (algElemBound base rel aBound) = algElemBound base rel aBound :=
    Basic.max_eq_right hRadGe1
  rwa [hMax] at h1

/-- Uniform Lipschitz constant (`≥ 1`) of `evalBasis` with respect to the radical tuple `v`. -/
@[expose] def basisLipBound {n : Nat} : {j r : Nat} → IntegralTower n j r → Rational → Rational
  | 0, 1, .nil, _ => 1
  | _ + 1, _, .snoc base d _ rel, aBound =>
      let bBase := basisBound base aBound
      let radBound := algElemBound base rel aBound
      2 * (basisLipBound base aBound * radBound ^ d + bBase * powLipConst radBound d)

/-- `1 ≤ basisLipBound T aBound`. -/
theorem one_le_basisLipBound {n : Nat} : {j r : Nat} → (T : IntegralTower n j r) → (aBound : Rational) →
    1 ≤ basisLipBound T aBound
  | 0, 1, .nil, _ => le_refl 1
  | _ + 1, _, .snoc base d _ rel, aBound => by
      have hL := one_le_basisLipBound base aBound
      have hRad := one_le_algElemBound base rel aBound
      have hP := rat_one_le_pow hRad d
      have hT1 := rat_one_le_mul hL hP
      have hT2 : 0 ≤ basisBound base aBound * powLipConst (algElemBound base rel aBound) d :=
        mul_nonneg_direct (rat_nonneg_of_one_le (one_le_basisBound base aBound))
          (powLipConst_nonneg (rat_nonneg_of_one_le hRad) d)
      have hSum : 1 ≤ basisLipBound base aBound * algElemBound base rel aBound ^ d +
          basisBound base aBound * powLipConst (algElemBound base rel aBound) d :=
        hT1.trans (by
          calc _ = _ + 0 := by ring1
          _ ≤ _ + _ := add_le_add_direct (le_refl _) hT2)
      exact hSum.trans (by
        calc _ = 1 * _ := by ring1
        _ ≤ 2 * _ := mul_le_mul_of_nonneg_right_direct (by decide +kernel) (rat_nonneg_of_one_le hSum))

/-- Lipschitz bound on `evalBasis` between two valid integral tuples. -/
theorem evalBasis_sub_normSqLe {n : Nat} : {j r : Nat} → (T : IntegralTower n j r) →
    {aBound dv : Rational} → 1 ≤ aBound → 0 ≤ dv →
    (a1 a2 : Fin n → Canonical) → (∀ k, normSq (a1 k) ≤ aBound) → (∀ k, normSq (a2 k) ≤ aBound) →
    (v1 v2 : Fin j → BallValue) → ValidIntegral ringEval T a1 v1 → ValidIntegral ringEval T a2 v2 →
    (∀ i, NormSqLe (sub (v2 i) (v1 i)) dv) →
    ∀ idx : Fin r, NormSqLe (sub (evalBasis ringEval T v2 idx) (evalBasis ringEval T v1 idx))
      (basisLipBound T aBound * dv)
  | 0, 1, .nil, _, dv, _, hdv, _, _, _, _, _, _, _, _, _, _ => by
      change NormSqLe (sub one one) (1 * dv)
      rw [_root_.one_mul]
      exact BallValue.NormSqLe.mono
        (BallValue.NormSqLe.congr (approxEq_symm (BallValue.sub_self one)) BallValue.NormSqLe.zero) hdv
  | j + 1, _, .snoc (r := r) base d dPos rel, aBound, dv, hAB, hdv, a1, a2, ha1, ha2, v1, v2,
      hVal1, hVal2, hdvAll, idx => by
      have hB1 := evalBasis_normSqLe base hAB a1 ha1 (fun i => v1 i.castSucc) hVal1.1
      have hV1 := validIntegral_last_normSqLe base d dPos rel hAB a1 ha1 v1 hVal1
      have hV2 := validIntegral_last_normSqLe base d dPos rel hAB a2 ha2 v2 hVal2
      have hRadGe1 := one_le_algElemBound base rel aBound
      have hBaseLip := evalBasis_sub_normSqLe base hAB hdv a1 a2 ha1 ha2
        (fun i => v1 i.castSucc) (fun i => v2 i.castSucc) hVal1.1 hVal2.1
        (fun i => hdvAll i.castSucc)
      let iMod : Fin r := ⟨idx.val % r, Nat.mod_lt _ base.rank_pos⟩
      let q : Nat := idx.val / r
      have hqLt : q < d := nat_div_lt_of_lt_mul idx.isLt
      let b1 := evalBasis ringEval base (fun i => v1 i.castSucc) iMod
      let b2 := evalBasis ringEval base (fun i => v2 i.castSucc) iMod
      let p1 := pow (v1 ⟨j, Nat.lt_succ_self j⟩) q
      let p2 := pow (v2 ⟨j, Nat.lt_succ_self j⟩) q
      have hId : ApproxEq (add (mul (sub b2 b1) p2) (mul b1 (sub p2 p1))) (sub (mul b2 p2) (mul b1 p1)) :=
        mul_sub_mul b1 b2 p1 p2
      have hP2Le : NormSqLe p2 (algElemBound base rel aBound ^ d) :=
        BallValue.NormSqLe.mono (BallValue.NormSqLe.pow (rat_nonneg_of_one_le hRadGe1) hV2 q)
          (rat_pow_le_pow_of_one_le hRadGe1 (Nat.le_of_lt hqLt))
      have hPowDiff : NormSqLe (sub p2 p1) (powLipConst (algElemBound base rel aBound) d * dv) :=
        BallValue.NormSqLe.mono
          (normSqLe_pow_sub_pow (rat_nonneg_of_one_le hRadGe1) hdv hV2 hV1
            (hdvAll ⟨j, Nat.lt_succ_self j⟩) q)
          (mul_le_mul_of_nonneg_right_direct (powLipConst_mono hRadGe1 (Nat.le_of_lt hqLt)) hdv)
      have hT1 := BallValue.NormSqLe.mul
        (mul_nonneg_direct (rat_nonneg_of_one_le (one_le_basisLipBound base aBound)) hdv)
        (rat_nonneg_of_one_le (rat_one_le_pow hRadGe1 d)) (hBaseLip iMod) hP2Le
      have hT2 := BallValue.NormSqLe.mul
        (rat_nonneg_of_one_le (one_le_basisBound base aBound))
        (mul_nonneg_direct (powLipConst_nonneg (rat_nonneg_of_one_le hRadGe1) d) hdv) (hB1 iMod) hPowDiff
      have hSum := BallValue.NormSqLe.add hT1 hT2
      have hEq : 2 * (basisLipBound base aBound * dv * algElemBound base rel aBound ^ d +
          basisBound base aBound * (powLipConst (algElemBound base rel aBound) d * dv)) =
          basisLipBound (.snoc base d dPos rel) aBound * dv := by
        change _ = (2 * (basisLipBound base aBound * algElemBound base rel aBound ^ d +
          basisBound base aBound * powLipConst (algElemBound base rel aBound) d)) * dv
        ring1
      rw [hEq] at hSum
      exact BallValue.NormSqLe.congr hId hSum

/-- Lipschitz constant (`≥ 1`) of `evalAlg T _ _ w` in the base coordinates `a`. -/
@[expose] def algElemLipA {n j r : Nat} (T : IntegralTower n j r) (w : AlgElem n r)
    (aBound : Rational) : Rational :=
  2 * ((r : Nat) : Rational) ^ 2 * algCoeffMaxLip w aBound * basisBound T aBound

/-- Lipschitz constant (`≥ 1`) of `evalAlg T _ _ w` in the radical tuple `v`. -/
@[expose] def algElemLipV {n j r : Nat} (T : IntegralTower n j r) (w : AlgElem n r)
    (aBound : Rational) : Rational :=
  2 * ((r : Nat) : Rational) ^ 2 * algCoeffMaxNormSq w aBound * basisLipBound T aBound

/-- `1 ≤ algElemLipA T w aBound`. -/
theorem one_le_algElemLipA {n j r : Nat} (T : IntegralTower n j r) (w : AlgElem n r)
    (aBound : Rational) : 1 ≤ algElemLipA T w aBound := by
  have hR : (1 : Rational) ≤ ((r : Nat) : Rational) ^ 2 := by
    rw [pow_two]; exact rat_one_le_mul (rat_one_le_of_pos_natCast T.rank_pos)
      (rat_one_le_of_pos_natCast T.rank_pos)
  exact rat_one_le_mul (rat_one_le_mul (rat_one_le_mul (by decide +kernel) hR) (one_le_finMaxRat _))
    (one_le_basisBound T aBound)

/-- `1 ≤ algElemLipV T w aBound`. -/
theorem one_le_algElemLipV {n j r : Nat} (T : IntegralTower n j r) (w : AlgElem n r)
    (aBound : Rational) : 1 ≤ algElemLipV T w aBound := by
  have hR : (1 : Rational) ≤ ((r : Nat) : Rational) ^ 2 := by
    rw [pow_two]; exact rat_one_le_mul (rat_one_le_of_pos_natCast T.rank_pos)
      (rat_one_le_of_pos_natCast T.rank_pos)
  exact rat_one_le_mul (rat_one_le_mul (rat_one_le_mul (by decide +kernel) hR) (one_le_finMaxRat _))
    (one_le_basisLipBound T aBound)

/-- Combined Lipschitz bound on `evalAlg` in both `a` and `v`. -/
theorem evalAlg_sub_normSqLe {n j r : Nat} (T : IntegralTower n j r) (w : AlgElem n r)
    {aBound da dv : Rational} (hAB : 1 ≤ aBound) (hda : 0 ≤ da) (hdv : 0 ≤ dv)
    (a1 a2 : Fin n → Canonical) (ha1 : ∀ k, normSq (a1 k) ≤ aBound) (ha2 : ∀ k, normSq (a2 k) ≤ aBound)
    (hdaAll : ∀ k, normSq (a2 k - a1 k) ≤ da)
    (v1 v2 : Fin j → BallValue) (hVal1 : ValidIntegral ringEval T a1 v1) (hVal2 : ValidIntegral ringEval T a2 v2)
    (hdvAll : ∀ i, NormSqLe (sub (v2 i) (v1 i)) dv) :
    NormSqLe (sub (evalAlg ringEval T a2 v2 w) (evalAlg ringEval T a1 v1 w))
      (algElemLipA T w aBound * da + algElemLipV T w aBound * dv) := by
  have hB2 := evalBasis_normSqLe T hAB a2 ha2 v2 hVal2
  have hBLip := evalBasis_sub_normSqLe T hAB hdv a1 a2 ha1 ha2 v1 v2 hVal1 hVal2 hdvAll
  have hSubSum := sumFin_sub_ball
    (fun idx => mul (ofGaussian ((w idx).eval a2)) (evalBasis ringEval T v2 idx))
    (fun idx => mul (ofGaussian ((w idx).eval a1)) (evalBasis ringEval T v1 idx))
  let perTerm : Rational :=
    2 * (algCoeffMaxLip w aBound * da * basisBound T aBound +
      algCoeffMaxNormSq w aBound * (basisLipBound T aBound * dv))
  have hPerNN : 0 ≤ perTerm :=
    mul_nonneg_direct (by decide +kernel)
      (add_nonneg
        (mul_nonneg_direct (mul_nonneg_direct (rat_nonneg_of_one_le (one_le_finMaxRat _)) hda)
          (rat_nonneg_of_one_le (one_le_basisBound T aBound)))
        (mul_nonneg_direct (rat_nonneg_of_one_le (one_le_finMaxRat _))
          (mul_nonneg_direct (rat_nonneg_of_one_le (one_le_basisLipBound T aBound)) hdv)))
  have hEach : ∀ idx : Fin r,
      NormSqLe (sub (mul (ofGaussian ((w idx).eval a2)) (evalBasis ringEval T v2 idx))
          (mul (ofGaussian ((w idx).eval a1)) (evalBasis ringEval T v1 idx))) perTerm := fun idx => by
    have hId := mul_sub_mul (ofGaussian ((w idx).eval a1)) (ofGaussian ((w idx).eval a2))
      (evalBasis ringEval T v1 idx) (evalBasis ringEval T v2 idx)
    have hCDiff : NormSqLe (sub (ofGaussian ((w idx).eval a2)) (ofGaussian ((w idx).eval a1)))
        (algCoeffMaxLip w aBound * da) :=
      BallValue.NormSqLe.mono (normSqLe_ofGaussian_sub ((w idx).eval a2) ((w idx).eval a1))
        ((normSq_eval_sub_le (w idx) (rat_nonneg_of_one_le hAB) hda a2 a1 ha2 ha1 hdaAll).trans
          (mul_le_mul_of_nonneg_right_direct (le_finMaxRat (fun m => lipschitzSqBound (w m) aBound) idx) hda))
    have hC1 : NormSqLe (ofGaussian ((w idx).eval a1)) (algCoeffMaxNormSq w aBound) :=
      BallValue.NormSqLe.mono (normSqLe_ofGaussian ((w idx).eval a1))
        ((normSq_eval_le (w idx) (rat_nonneg_of_one_le hAB) a1 ha1).trans
          (le_finMaxRat (fun m => normSqBound (w m) aBound) idx))
    have hT1 := BallValue.NormSqLe.mul
      (mul_nonneg_direct (rat_nonneg_of_one_le (one_le_finMaxRat _)) hda)
      (rat_nonneg_of_one_le (one_le_basisBound T aBound)) hCDiff (hB2 idx)
    have hT2 := BallValue.NormSqLe.mul (rat_nonneg_of_one_le (one_le_finMaxRat _))
      (mul_nonneg_direct (rat_nonneg_of_one_le (one_le_basisLipBound T aBound)) hdv) hC1 (hBLip idx)
    exact BallValue.NormSqLe.congr hId (BallValue.NormSqLe.add hT1 hT2)
  have hSum := BallValue.NormSqLe.sumFin hPerNN hEach
  have hEq : ((r : Nat) : Rational) ^ 2 * perTerm =
      algElemLipA T w aBound * da + algElemLipV T w aBound * dv := by
    dsimp only [perTerm]; unfold algElemLipA algElemLipV; ring1
  rw [hEq] at hSum
  exact BallValue.NormSqLe.congr hSubSum hSum

/-- Explicit Drazin gap lower bound for `evalAlg T a v W` when `cMin ≤ normSq (d.coeff.eval a)`. -/
@[expose] def elemGap {n j r : Nat} (T : IntegralTower n j r) (W : AlgElem n r)
    (aBound cMin : Rational) : Rational :=
  let d := lowestTermDecomp (charPoly (mulMat T W)) (charPoly_terms_ne_nil _ basePoly_one_ne_zero)
  let invVec := algNeg (algPolyApply T W d.tail)
  cMin / algElemBound T invVec aBound

/-- `0 < elemGap T W aBound cMin` whenever `0 < cMin`. -/
theorem elemGap_pos {n j r : Nat} (T : IntegralTower n j r) (W : AlgElem n r)
    (aBound : Rational) {cMin : Rational} (hc : 0 < cMin) : 0 < elemGap T W aBound cMin :=
  div_pos_direct hc (rat_pos_of_one_le (one_le_algElemBound T _ aBound))

/-- Quantitative Drazin dichotomy for any `W : AlgElem n r`: either `evalAlg W ≈ 0` or
`NormSqGe (evalAlg W) (elemGap T W aBound cMin)`. -/
theorem algElem_dichotomy {n j r : Nat} (T : IntegralTower n j r) (W : AlgElem n r)
    {aBound cMin : Rational} (hAB : 1 ≤ aBound) (_hcPos : 0 < cMin)
    (a : Fin n → Canonical) (ha : ∀ k, normSq (a k) ≤ aBound)
    (hcMin : cMin ≤ normSq ((lowestTermDecomp (charPoly (mulMat T W))
      (charPoly_terms_ne_nil _ basePoly_one_ne_zero)).coeff.eval a))
    (v : Fin j → BallValue) (hVal : ValidIntegral ringEval T a v)
    (hNz : ¬ IsZero (evalAlg ringEval T a v W)) :
    NormSqGe (evalAlg ringEval T a v W) (elemGap T W aBound cMin) := by
  let d := lowestTermDecomp (charPoly (mulMat T W)) (charPoly_terms_ne_nil _ basePoly_one_ne_zero)
  let invVec := algNeg (algPolyApply T W d.tail)
  have hDrazin := charPoly_dichotomy_drazin ringEval T a v hVal W hNz
  have hInvLe := evalAlg_normSqLe T invVec hAB a ha v hVal
  have hBPos : 0 < algElemBound T invVec aBound := rat_pos_of_one_le (one_le_algElemBound T invVec aBound)
  have hGe := normSqGe_of_mul_eqv_ofGaussian hDrazin hInvLe hBPos
  have hLe : elemGap T W aBound cMin ≤ normSq (d.coeff.eval a) / algElemBound T invVec aBound := by
    change cMin / algElemBound T invVec aBound ≤ _
    rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
    exact mul_le_mul_of_nonneg_right_direct hcMin (inv_pos_direct hBPos).le
  exact BallValue.NormSqGe.mono hGe hLe

/-- Constructively decide whether `evalAlg T a v W` is zero or bounded below by `elemGap`. -/
def decideAlgElemZeroOrGap {n j r : Nat} (T : IntegralTower n j r) (W : AlgElem n r)
    {aBound cMin : Rational} (hAB : 1 ≤ aBound) (hcPos : 0 < cMin)
    (a : Fin n → Canonical) (ha : ∀ k, normSq (a k) ≤ aBound)
    (hcMin : cMin ≤ normSq ((lowestTermDecomp (charPoly (mulMat T W))
      (charPoly_terms_ne_nil _ basePoly_one_ne_zero)).coeff.eval a))
    (v : Fin j → BallValue) (hVal : ValidIntegral ringEval T a v) :
    PSum (IsZero (evalAlg ringEval T a v W))
      (NormSqGe (evalAlg ringEval T a v W) (elemGap T W aBound cMin)) :=
  decideZeroOrGap (elemGap_pos T W aBound hcPos)
    (algElem_dichotomy T W hAB hcPos a ha hcMin v hVal)

/-- Split a lower bound on `normSq ((p * q).eval a)` onto the left factor `p`. -/
theorem normSq_factor_left_ge {n : Nat} (p q : BasePoly n) {aBound cMin : Rational}
    (hAB : 1 ≤ aBound) (a : Fin n → Canonical) (ha : ∀ k, normSq (a k) ≤ aBound)
    (hProd : cMin ≤ normSq ((p * q).eval a)) :
    cMin / (normSqBound q aBound + 1) ≤ normSq (p.eval a) := by
  have hQNN := normSqBound_nonneg q (rat_nonneg_of_one_le hAB)
  have hDenPos : 0 < normSqBound q aBound + 1 := add_pos_of_nonneg_of_pos_direct hQNN (by decide +kernel)
  have hQLe : normSq (q.eval a) ≤ normSqBound q aBound + 1 :=
    (normSq_eval_le q (rat_nonneg_of_one_le hAB) a ha).trans (by
      calc normSqBound q aBound = normSqBound q aBound + 0 := by ring1
      _ ≤ normSqBound q aBound + 1 := add_le_add_direct (le_refl _) (by decide +kernel))
  rw [basePoly_eval_mul, normSq_mul] at hProd
  apply (div_le_iff_pos hDenPos).mpr
  exact hProd.trans (mul_le_mul_of_nonneg_left_direct hQLe (normSq_nonneg _))

/-- Split a lower bound on `normSq ((p * q).eval a)` onto the right factor `q`. -/
theorem normSq_factor_right_ge {n : Nat} (p q : BasePoly n) {aBound cMin : Rational}
    (hAB : 1 ≤ aBound) (a : Fin n → Canonical) (ha : ∀ k, normSq (a k) ≤ aBound)
    (hProd : cMin ≤ normSq ((p * q).eval a)) :
    cMin / (normSqBound p aBound + 1) ≤ normSq (q.eval a) := by
  have hPNN := normSqBound_nonneg p (rat_nonneg_of_one_le hAB)
  have hDenPos : 0 < normSqBound p aBound + 1 := add_pos_of_nonneg_of_pos_direct hPNN (by decide +kernel)
  have hPLe : normSq (p.eval a) ≤ normSqBound p aBound + 1 :=
    (normSq_eval_le p (rat_nonneg_of_one_le hAB) a ha).trans (by
      calc normSqBound p aBound = normSqBound p aBound + 0 := by ring1
      _ ≤ normSqBound p aBound + 1 := add_le_add_direct (le_refl _) (by decide +kernel))
  rw [basePoly_eval_mul, normSq_mul] at hProd
  apply (div_le_iff_pos hDenPos).mpr
  calc cMin ≤ normSq (p.eval a) * normSq (q.eval a) := hProd
  _ = normSq (q.eval a) * normSq (p.eval a) := by ring1
  _ ≤ normSq (q.eval a) * (normSqBound p aBound + 1) := mul_le_mul_of_nonneg_left_direct hPLe (normSq_nonneg _)

/-- Lower bound on the top stage's Drazin coefficient from `excMin ≤ normSq ((integralTowerGapPoly T).eval a)`. -/
@[expose] def topCoeffMin {n j r : Nat} (base : IntegralTower n j r) (aBound excMin : Rational) : Rational :=
  excMin / (normSqBound (integralTowerGapPoly base) aBound + 1)

/-- Lower bound on `integralTowerGapPoly base` from `excMin ≤ normSq ((integralTowerGapPoly T).eval a)`. -/
@[expose] def baseGapMin {n j r : Nat} (base : IntegralTower n j r) (rel : AlgElem n r)
    (aBound excMin : Rational) : Rational :=
  let d := lowestTermDecomp (charPoly (mulMat base rel)) (charPoly_terms_ne_nil _ basePoly_one_ne_zero)
  excMin / (normSqBound d.coeff aBound + 1)

/-- `0 < topCoeffMin base aBound excMin` whenever `1 ≤ aBound` and `0 < excMin`. -/
theorem topCoeffMin_pos {n j r : Nat} (base : IntegralTower n j r) {aBound excMin : Rational}
    (hAB : 1 ≤ aBound) (hExc : 0 < excMin) : 0 < topCoeffMin base aBound excMin :=
  div_pos_direct hExc
    (add_pos_of_nonneg_of_pos_direct (normSqBound_nonneg _ (rat_nonneg_of_one_le hAB)) (by decide +kernel))

/-- `0 < baseGapMin base rel aBound excMin` whenever `1 ≤ aBound` and `0 < excMin`. -/
theorem baseGapMin_pos {n j r : Nat} (base : IntegralTower n j r) (rel : AlgElem n r)
    {aBound excMin : Rational} (hAB : 1 ≤ aBound) (hExc : 0 < excMin) :
    0 < baseGapMin base rel aBound excMin :=
  div_pos_direct hExc
    (add_pos_of_nonneg_of_pos_direct (normSqBound_nonneg _ (rat_nonneg_of_one_le hAB)) (by decide +kernel))

/-- Top stage radicand Drazin gap for `.snoc base d dPos rel`. -/
@[expose] def stageRadGap {n j r : Nat} (base : IntegralTower n j r) (rel : AlgElem n r)
    (aBound excMin : Rational) : Rational :=
  elemGap base rel aBound (topCoeffMin base aBound excMin)

/-- `0 < stageRadGap base rel aBound excMin`. -/
theorem stageRadGap_pos {n j r : Nat} (base : IntegralTower n j r) (rel : AlgElem n r)
    {aBound excMin : Rational} (hAB : 1 ≤ aBound) (hExc : 0 < excMin) :
    0 < stageRadGap base rel aBound excMin :=
  elemGap_pos base rel aBound (topCoeffMin_pos base hAB hExc)

/-- Top-stage uniqueness radius `min 1 gap / (d - 1)^2` for `.snoc base d dPos rel`. -/
@[expose] def stageUniqRadius {n j r : Nat} (base : IntegralTower n j r) (d : Nat) (rel : AlgElem n r)
    (aBound excMin : Rational) : Rational :=
  min 1 (stageRadGap base rel aBound excMin) / (((d - 1 : Nat) : Rational) ^ 2)

/-- `0 < stageUniqRadius base d rel aBound excMin` whenever `2 ≤ d`, `1 ≤ aBound`, `0 < excMin`. -/
theorem stageUniqRadius_pos {n j r : Nat} (base : IntegralTower n j r) {d : Nat} (hd : 2 ≤ d)
    (rel : AlgElem n r) {aBound excMin : Rational} (hAB : 1 ≤ aBound) (hExc : 0 < excMin) :
    0 < stageUniqRadius base d rel aBound excMin := by
  have hd1 := natCast_pos_direct (Nat.sub_pos_of_lt hd)
  exact div_pos_direct (rat_lt_min (by decide +kernel) (stageRadGap_pos base rel hAB hExc))
    (by rw [pow_two]; exact mul_pos_direct hd1 hd1)

/-- Uniform per-stage displacement cap guaranteeing both uniqueness and ratio preservation at every stage. -/
@[expose] def towerMoveCap {n : Nat} : {j r : Nat} → IntegralTower n j r → Rational → Rational → Rational
  | 0, 1, .nil, _, _ => 1
  | _ + 1, _, .snoc base d _ rel, aBound, excMin =>
      let gap := stageRadGap base rel aBound excMin
      let radB := algElemBound base rel aBound
      let uniq := stageUniqRadius base d rel aBound excMin
      let rMove := ratioMoveBound d gap radB
      let bMin := baseGapMin base rel aBound excMin
      min (min (uniq / 4) rMove) (towerMoveCap base aBound bMin)

/-- `0 < towerMoveCap T aBound excMin`. -/
theorem towerMoveCap_pos {n : Nat} : {j r : Nat} → (T : IntegralTower n j r) → AllDegGeTwo T →
    {aBound excMin : Rational} → 1 ≤ aBound → 0 < excMin → 0 < towerMoveCap T aBound excMin
  | 0, 1, .nil, _, _, _, _, _ => by change (0 : Rational) < 1; decide +kernel
  | _ + 1, _, .snoc base d _ rel, hDeg, _, _, hAB, hExc => by
      unfold towerMoveCap
      exact rat_lt_min
        (rat_lt_min (div_pos_direct (stageUniqRadius_pos base hDeg.2 rel hAB hExc) (by decide +kernel))
          (ratioMoveBound_pos hDeg.2 (stageRadGap_pos base rel hAB hExc)))
        (towerMoveCap_pos base hDeg.1 hAB (baseGapMin_pos base rel hAB hExc))

/-! ## Single-step certified continuation and uniqueness -/

/-- Compute the base-coordinate step threshold `stepReq T aBound excMin dvOut > 0` guaranteeing that
moving `a1 → a2` by at most `stepReq` transports any valid tower state `v1` to a valid `v2` within
`min dvOut (towerMoveCap T aBound excMin)` at every coordinate. -/
@[expose] def stepReq {n : Nat} : {j r : Nat} → IntegralTower n j r →
    Rational → Rational → Rational → Rational
  | 0, 1, .nil, _, _, _ => 1
  | _ + 1, _, .snoc base d dPos rel, aBound, excMin, dvOut =>
      let gap := stageRadGap base rel aBound excMin
      let radB := algElemBound base rel aBound
      let cap := towerMoveCap (.snoc base d dPos rel) aBound excMin
      let dvTop := min dvOut cap
      let rStep := min (newtonRadius d gap radB) (dvTop * dMin d gap / 16)
      let drad := min (gap / 4) (rStep / 8)
      let daTop := drad / (2 * algElemLipA base rel aBound)
      let dvBase := min dvTop (drad / (2 * algElemLipV base rel aBound))
      min daTop (stepReq base aBound (baseGapMin base rel aBound excMin) dvBase)

/-- `0 < stepReq T aBound excMin dvOut`. -/
theorem stepReq_pos {n : Nat} : {j r : Nat} → (T : IntegralTower n j r) → AllDegGeTwo T →
    {aBound excMin dvOut : Rational} → 1 ≤ aBound → 0 < excMin → 0 < dvOut →
    0 < stepReq T aBound excMin dvOut
  | 0, 1, .nil, _, _, _, _, _, _, _ => by change (0 : Rational) < 1; decide +kernel
  | _ + 1, _, .snoc base d dPos rel, hDeg, aBound, excMin, dvOut, hAB, hExc, hDv => by
      have hGap := stageRadGap_pos base rel hAB hExc
      have hCap := towerMoveCap_pos (.snoc base d dPos rel) hDeg hAB hExc
      have hDvTop := rat_lt_min hDv hCap
      have hd1 : 1 ≤ d := Nat.le_trans (by decide : 1 ≤ 2) hDeg.2
      have hDMin := dMin_pos hd1 hGap
      have hRStep := rat_lt_min (newtonRadius_pos hDeg.2 (B := algElemBound base rel aBound) hGap)
        (div_pos_direct (mul_pos_direct hDvTop hDMin) (by decide +kernel : (0 : Rational) < 16))
      have hDrad := rat_lt_min (div_pos_direct hGap (by decide +kernel : (0 : Rational) < 4))
        (div_pos_direct hRStep (by decide +kernel : (0 : Rational) < 8))
      have hDaTop := div_pos_direct hDrad
        (mul_pos_direct (by decide +kernel : (0 : Rational) < 2)
          (rat_pos_of_one_le (one_le_algElemLipA base rel aBound)))
      have hDvBase := rat_lt_min hDvTop
        (div_pos_direct hDrad
          (mul_pos_direct (by decide +kernel : (0 : Rational) < 2)
            (rat_pos_of_one_le (one_le_algElemLipV base rel aBound))))
      exact rat_lt_min hDaTop (stepReq_pos base hDeg.1 hAB (baseGapMin_pos base rel hAB hExc) hDvBase)

/-- Append a new coordinate `last` to `init : Fin j → BallValue`. -/
@[expose] def snocVec {j : Nat} (init : Fin j → BallValue) (last : BallValue) : Fin (j + 1) → BallValue :=
  fun i => if h : i.val < j then init ⟨i.val, h⟩ else last

private theorem snocVec_castSucc {j : Nat} (init : Fin j → BallValue) (last : BallValue) (i : Fin j) :
    snocVec init last i.castSucc = init i := by
  change (if h : i.val < j then init ⟨i.val, h⟩ else last) = init i
  rw [dite_eq_left i.isLt]

private theorem snocVec_last {j : Nat} (init : Fin j → BallValue) (last : BallValue) :
    snocVec init last ⟨j, Nat.lt_succ_self j⟩ = last := by
  change (if h : j < j then init ⟨j, h⟩ else last) = last
  rw [dite_eq_right (Nat.lt_irrefl j)]

private theorem rat_lip_half_sum {A B drad dvBase : Rational}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hdv : dvBase ≤ drad / (2 * B)) :
    A * (drad / (2 * A)) + B * dvBase ≤ drad := by
  have hAPos := rat_pos_of_one_le hA
  have hBPos := rat_pos_of_one_le hB
  have hCancel : ∀ {X : Rational}, 0 < X → X * (drad / (2 * X)) = drad / 2 := fun {X} hX => by
    have h2XNe := (mul_pos_direct (by decide +kernel : (0 : Rational) < 2) hX).ne'
    have hEq : (2 * X) * (X * (drad / (2 * X))) = (2 * X) * (drad / 2) := by
      calc (2 * X) * (X * (drad / (2 * X))) = X * ((2 * X) * (drad / (2 * X))) := by ring1
      _ = X * drad := by rw [mul_div_cancel_left_of_ne drad _ h2XNe]
      _ = X * (2 * (drad / 2)) := by rw [mul_div_cancel_left_of_ne drad 2 (by decide +kernel)]
      _ = (2 * X) * (drad / 2) := by ring1
    have hCan : ∀ u : Rational, (2 * X)⁻¹ * ((2 * X) * u) = u := fun u => by
      calc _ = ((2 * X) * (2 * X)⁻¹) * u := by ring1
      _ = 1 * u := by rw [mul_inv_cancel _ h2XNe]
      _ = u := by ring1
    have hDone := congrArg (fun u => (2 * X)⁻¹ * u) hEq
    rwa [hCan, hCan] at hDone
  have hT1 : A * (drad / (2 * A)) = drad / 2 := hCancel hAPos
  have hT2 : B * dvBase ≤ drad / 2 := by
    have hMul := mul_le_mul_of_nonneg_left_direct hdv hBPos.le
    rwa [hCancel hBPos] at hMul
  have hSum : drad / 2 + drad / 2 = drad := by
    rw [div_eq_mul_inv_direct]
    have h2 : (2 : Rational)⁻¹ + (2 : Rational)⁻¹ = 1 := by decide +kernel
    calc drad * (2 : Rational)⁻¹ + drad * (2 : Rational)⁻¹ = drad * ((2 : Rational)⁻¹ + (2 : Rational)⁻¹) := by ring1
    _ = drad * 1 := by rw [h2]
    _ = drad := by ring1
  calc A * (drad / (2 * A)) + B * dvBase = drad / 2 + B * dvBase := by rw [hT1]
  _ ≤ drad / 2 + drad / 2 := add_le_add_direct (le_refl _) hT2
  _ = drad := hSum

private theorem stepReq_snoc_le_daTop {n j r : Nat} (base : IntegralTower n j r) (d : Nat)
    (dPos : 0 < d) (rel : AlgElem n r) (aBound excMin dvOut : Rational) :
    let gap := stageRadGap base rel aBound excMin
    let radB := algElemBound base rel aBound
    let cap := towerMoveCap (.snoc base d dPos rel) aBound excMin
    let dvTop := min dvOut cap
    let rStep := min (newtonRadius d gap radB) (dvTop * dMin d gap / 16)
    let drad := min (gap / 4) (rStep / 8)
    stepReq (.snoc base d dPos rel) aBound excMin dvOut ≤ drad / (2 * algElemLipA base rel aBound) :=
  rat_min_le_left _ _

private theorem stepReq_snoc_le_base {n j r : Nat} (base : IntegralTower n j r) (d : Nat)
    (dPos : 0 < d) (rel : AlgElem n r) (aBound excMin dvOut : Rational) :
    let gap := stageRadGap base rel aBound excMin
    let radB := algElemBound base rel aBound
    let cap := towerMoveCap (.snoc base d dPos rel) aBound excMin
    let dvTop := min dvOut cap
    let rStep := min (newtonRadius d gap radB) (dvTop * dMin d gap / 16)
    let drad := min (gap / 4) (rStep / 8)
    let dvBase := min dvTop (drad / (2 * algElemLipV base rel aBound))
    stepReq (.snoc base d dPos rel) aBound excMin dvOut ≤
      stepReq base aBound (baseGapMin base rel aBound excMin) dvBase :=
  rat_min_le_right _ _

private theorem towerMoveCap_snoc_le_uniq {n j r : Nat} (base : IntegralTower n j r) (d : Nat)
    (dPos : 0 < d) (rel : AlgElem n r) (aBound excMin : Rational) :
    towerMoveCap (.snoc base d dPos rel) aBound excMin ≤ stageUniqRadius base d rel aBound excMin / 4 :=
  (rat_min_le_left _ _).trans (rat_min_le_left _ _)

private theorem towerMoveCap_snoc_le_ratio {n j r : Nat} (base : IntegralTower n j r) (d : Nat)
    (dPos : 0 < d) (rel : AlgElem n r) (aBound excMin : Rational) :
    towerMoveCap (.snoc base d dPos rel) aBound excMin ≤
      ratioMoveBound d (stageRadGap base rel aBound excMin) (algElemBound base rel aBound) :=
  (rat_min_le_left _ _).trans (rat_min_le_right _ _)

private theorem towerMoveCap_snoc_le_base {n j r : Nat} (base : IntegralTower n j r) (d : Nat)
    (dPos : 0 < d) (rel : AlgElem n r) (aBound excMin : Rational) :
    towerMoveCap (.snoc base d dPos rel) aBound excMin ≤
      towerMoveCap base aBound (baseGapMin base rel aBound excMin) :=
  rat_min_le_right _ _

attribute [local irreducible] algElemBound basisBound basisLipBound
  algElemLipA algElemLipV elemGap towerMoveCap stepReq

/-- Uniqueness of nearby valid integral tower states: two valid states at `a` within `towerMoveCap`
of a common reference state `ref` (hence within `stageUniqRadius` of each other at every stage) agree. -/
theorem validIntegral_unique_near {n : Nat} : {j r : Nat} → (T : IntegralTower n j r) → AllDegGeTwo T →
    {aBound excMin : Rational} → 1 ≤ aBound → 0 < excMin →
    (a : Fin n → Canonical) → (∀ k, normSq (a k) ≤ aBound) →
    excMin ≤ normSq ((integralTowerGapPoly T).eval a) →
    (ref v1 v2 : Fin j → BallValue) →
    ValidIntegral ringEval T a v1 → ValidIntegral ringEval T a v2 →
    (∀ i, NormSqLe (sub (v1 i) (ref i)) (towerMoveCap T aBound excMin)) →
    (∀ i, NormSqLe (sub (v2 i) (ref i)) (towerMoveCap T aBound excMin)) →
    ∀ i, ApproxEq (v1 i) (v2 i)
  | 0, 1, .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, i => Fin.elim0 i
  | j + 1, _, .snoc base d dPos rel, hDeg, aBound, excMin, hAB, hExc, a, ha, hGapAll,
      ref, v1, v2, hVal1, hVal2, hNear1, hNear2, i => by
      have hBaseGap : baseGapMin base rel aBound excMin ≤ normSq ((integralTowerGapPoly base).eval a) :=
        normSq_factor_left_ge _ _ hAB a ha hGapAll
      have hCapLeBase : towerMoveCap (.snoc base d dPos rel) aBound excMin ≤
          towerMoveCap base aBound (baseGapMin base rel aBound excMin) :=
        towerMoveCap_snoc_le_base base d dPos rel aBound excMin
      have hInitEq : ∀ k : Fin j, ApproxEq (v1 k.castSucc) (v2 k.castSucc) :=
        validIntegral_unique_near base hDeg.1 hAB (baseGapMin_pos base rel hAB hExc) a ha hBaseGap
          (fun k => ref k.castSucc) (fun k => v1 k.castSucc) (fun k => v2 k.castSucc) hVal1.1 hVal2.1
          (fun k => BallValue.NormSqLe.mono (hNear1 k.castSucc) hCapLeBase)
          (fun k => BallValue.NormSqLe.mono (hNear2 k.castSucc) hCapLeBase)
      by_cases hi : i.val < j
      · have hEqIdx : (⟨i.val, hi⟩ : Fin j).castSucc = i := Fin.ext rfl
        rw [← hEqIdx]; exact hInitEq ⟨i.val, hi⟩
      · have hEqIdx : (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)) = i :=
          Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt hi) (Nat.le_of_lt_succ i.isLt))
        rw [← hEqIdx]
        let rad1 := evalAlg ringEval base a (fun k => v1 k.castSucc) rel
        let rad2 := evalAlg ringEval base a (fun k => v2 k.castSucc) rel
        have hRadEq : ApproxEq rad1 rad2 := evalAlg_congr_v ringEval base a hInitEq rel
        have hTopC := normSq_factor_right_ge (integralTowerGapPoly base)
          (lowestTermDecomp (charPoly (mulMat base rel)) (charPoly_terms_ne_nil _ basePoly_one_ne_zero)).coeff
          hAB a ha hGapAll
        match decideAlgElemZeroOrGap base rel hAB (topCoeffMin_pos base hAB hExc) a ha hTopC
            (fun k => v1 k.castSucc) hVal1.1 with
        | PSum.inl hZ1 =>
            have hV1Z : IsZero (v1 ⟨j, Nat.lt_succ_self j⟩) :=
              ringEval.isZero_of_pow_zero (approxEq_trans hVal1.2 hZ1)
            have hV2Z : IsZero (v2 ⟨j, Nat.lt_succ_self j⟩) :=
              ringEval.isZero_of_pow_zero (approxEq_trans hVal2.2 (approxEq_trans (approxEq_symm hRadEq) hZ1))
            exact approxEq_trans hV1Z (approxEq_symm hV2Z)
        | PSum.inr hGe1 =>
            have hPow2 : ApproxEq (pow (v2 ⟨j, Nat.lt_succ_self j⟩) d) rad1 :=
              approxEq_trans hVal2.2 (approxEq_symm hRadEq)
            have hCapUniq : towerMoveCap (.snoc base d dPos rel) aBound excMin ≤
                stageUniqRadius base d rel aBound excMin / 4 :=
              towerMoveCap_snoc_le_uniq base d dPos rel aBound excMin
            have h1 := BallValue.NormSqLe.mono (hNear1 ⟨j, Nat.lt_succ_self j⟩) hCapUniq
            have h2 := BallValue.NormSqLe.congr
              (BallValue.neg_sub (v2 ⟨j, Nat.lt_succ_self j⟩) (ref ⟨j, Nat.lt_succ_self j⟩))
              (BallValue.NormSqLe.neg (BallValue.NormSqLe.mono (hNear2 ⟨j, Nat.lt_succ_self j⟩) hCapUniq))
            have hDiff := BallValue.NormSqLe.congr
              (sub_telescope_ball (v1 ⟨j, Nat.lt_succ_self j⟩)
                (ref ⟨j, Nat.lt_succ_self j⟩) (v2 ⟨j, Nat.lt_succ_self j⟩))
              (BallValue.NormSqLe.add h1 h2)
            have hEqU : 2 * (stageUniqRadius base d rel aBound excMin / 4 +
                stageUniqRadius base d rel aBound excMin / 4) = stageUniqRadius base d rel aBound excMin := by
              rw [div_eq_mul_inv_direct]
              have h4 : (2 : Rational) * ((4 : Rational)⁻¹ + (4 : Rational)⁻¹) = 1 := by decide +kernel
              calc 2 * (stageUniqRadius base d rel aBound excMin * (4 : Rational)⁻¹ +
                    stageUniqRadius base d rel aBound excMin * (4 : Rational)⁻¹)
                  = (2 * ((4 : Rational)⁻¹ + (4 : Rational)⁻¹)) * stageUniqRadius base d rel aBound excMin := by ring1
              _ = 1 * stageUniqRadius base d rel aBound excMin := by rw [h4]
              _ = stageUniqRadius base d rel aBound excMin := by ring1
            rw [hEqU] at hDiff
            exact unique_dth_root_in_ball hDeg.2 (stageRadGap_pos base rel hAB hExc) hGe1 hVal1.2 hPow2 hDiff

/-- Certified single-step continuation of a valid integral tower state from `a1` to `a2`. -/
def stepTower {n : Nat} : {j r : Nat} → (T : IntegralTower n j r) → AllDegGeTwo T →
    {aBound excMin dvOut : Rational} → 1 ≤ aBound → 0 < excMin → 0 < dvOut →
    (a1 a2 : Fin n → Canonical) →
    (∀ k, normSq (a1 k) ≤ aBound) → (∀ k, normSq (a2 k) ≤ aBound) →
    excMin ≤ normSq ((integralTowerGapPoly T).eval a1) →
    excMin ≤ normSq ((integralTowerGapPoly T).eval a2) →
    (∀ k, normSq (a2 k - a1 k) ≤ stepReq T aBound excMin dvOut) →
    (v1 : Fin j → BallValue) → ValidIntegral ringEval T a1 v1 →
    { v2 : Fin j → BallValue //
      ValidIntegral ringEval T a2 v2 ∧
      ∀ i : Fin j, NormSqLe (sub (v2 i) (v1 i)) (min dvOut (towerMoveCap T aBound excMin)) }
  | 0, 1, .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
      ⟨Fin.elim0, True.intro, fun i => Fin.elim0 i⟩
  | j + 1, _, .snoc base d dPos rel, hDeg, aBound, excMin, dvOut, hAB, hExc, hDv,
      a1, a2, ha1, ha2, hGap1, hGap2, hStep, v1, hVal1 =>
      let gap := stageRadGap base rel aBound excMin
      let radB := algElemBound base rel aBound
      let bMin := baseGapMin base rel aBound excMin
      let cap := towerMoveCap (.snoc base d dPos rel) aBound excMin
      let dvTop := min dvOut cap
      let rStep := min (newtonRadius d gap radB) (dvTop * dMin d gap / 16)
      let drad := min (gap / 4) (rStep / 8)
      let daTop := drad / (2 * algElemLipA base rel aBound)
      let dvBase := min dvTop (drad / (2 * algElemLipV base rel aBound))
      have hGapPos : 0 < gap := stageRadGap_pos base rel hAB hExc
      have hRadBGe1 : 1 ≤ radB := one_le_algElemBound base rel aBound
      have hBMinPos : 0 < bMin := baseGapMin_pos base rel hAB hExc
      have hCapPos : 0 < cap := towerMoveCap_pos (.snoc base d dPos rel) hDeg hAB hExc
      have hDvTopPos : 0 < dvTop := rat_lt_min hDv hCapPos
      have hd1 : 1 ≤ d := Nat.le_trans (by decide : 1 ≤ 2) hDeg.2
      have hDMinPos : 0 < dMin d gap := dMin_pos hd1 hGapPos
      have hRStepPos : 0 < rStep := rat_lt_min (newtonRadius_pos hDeg.2 hGapPos)
        (div_pos_direct (mul_pos_direct hDvTopPos hDMinPos) (by decide +kernel))
      have hDradPos : 0 < drad := rat_lt_min (div_pos_direct hGapPos (by decide +kernel))
        (div_pos_direct hRStepPos (by decide +kernel))
      have hDvBasePos : 0 < dvBase := rat_lt_min hDvTopPos
        (div_pos_direct hDradPos
          (mul_pos_direct (by decide +kernel : (0 : Rational) < 2)
            (rat_pos_of_one_le (one_le_algElemLipV base rel aBound))))
      have hGapBase1 : bMin ≤ normSq ((integralTowerGapPoly base).eval a1) :=
        normSq_factor_left_ge _ _ hAB a1 ha1 hGap1
      have hGapBase2 : bMin ≤ normSq ((integralTowerGapPoly base).eval a2) :=
        normSq_factor_left_ge _ _ hAB a2 ha2 hGap2
      have hStepBase : ∀ k, normSq (a2 k - a1 k) ≤ stepReq base aBound bMin dvBase := fun k =>
        (hStep k).trans (stepReq_snoc_le_base base d dPos rel aBound excMin dvOut)
      let ⟨v2Init, hVal2Init, hMoveInit⟩ :=
        stepTower base hDeg.1 hAB hBMinPos hDvBasePos a1 a2 ha1 ha2 hGapBase1 hGapBase2 hStepBase
          (fun i => v1 i.castSucc) hVal1.1
      let rad1 := evalAlg ringEval base a1 (fun i => v1 i.castSucc) rel
      let rad2 := evalAlg ringEval base a2 v2Init rel
      have hRadDiff : NormSqLe (sub rad2 rad1) drad := by
        have hDaPos : 0 < daTop := div_pos_direct hDradPos
          (mul_pos_direct (by decide +kernel : (0 : Rational) < 2)
            (rat_pos_of_one_le (one_le_algElemLipA base rel aBound)))
        have hMoveDvBase : ∀ i, NormSqLe (sub (v2Init i) (v1 i.castSucc)) dvBase :=
          fun i => BallValue.NormSqLe.mono (hMoveInit i) (rat_min_le_left _ _)
        have hLip := evalAlg_sub_normSqLe base rel hAB hDaPos.le hDvBasePos.le
          a1 a2 ha1 ha2 (fun k => (hStep k).trans (stepReq_snoc_le_daTop base d dPos rel aBound excMin dvOut))
          (fun i => v1 i.castSucc) v2Init hVal1.1 hVal2Init hMoveDvBase
        exact BallValue.NormSqLe.mono hLip
          (rat_lip_half_sum (one_le_algElemLipA base rel aBound) (one_le_algElemLipV base rel aBound)
            (rat_min_le_right _ _))
      have hTopC1 := normSq_factor_right_ge (integralTowerGapPoly base)
        (lowestTermDecomp (charPoly (mulMat base rel)) (charPoly_terms_ne_nil _ basePoly_one_ne_zero)).coeff
        hAB a1 ha1 hGap1
      have hTopC2 := normSq_factor_right_ge (integralTowerGapPoly base)
        (lowestTermDecomp (charPoly (mulMat base rel)) (charPoly_terms_ne_nil _ basePoly_one_ne_zero)).coeff
        hAB a2 ha2 hGap2
      have hInitMove : ∀ i : Fin j, NormSqLe (sub (v2Init i) (v1 i.castSucc)) dvTop := fun i =>
        BallValue.NormSqLe.mono (hMoveInit i) ((rat_min_le_left _ _).trans (rat_min_le_left _ _))
      match decideAlgElemZeroOrGap base rel hAB (topCoeffMin_pos base hAB hExc) a1 ha1 hTopC1
          (fun i => v1 i.castSucc) hVal1.1 with
      | PSum.inl hZ1 =>
          have hZ2 : IsZero rad2 := by
            apply isZero_of_not_not
            intro hNz2
            have hGe2 := algElem_dichotomy base rel hAB (topCoeffMin_pos base hAB hExc) a2 ha2 hTopC2
              v2Init hVal2Init hNz2
            have hLe2 : NormSqLe rad2 (gap / 4) := by
              have hEq : ApproxEq (sub rad2 rad1) rad2 :=
                approxEq_trans (BallValue.sub_congr (approxEq_refl rad2) hZ1) (BallValue.sub_zero rad2)
              exact BallValue.NormSqLe.mono (BallValue.NormSqLe.congr hEq hRadDiff) (rat_min_le_left _ _)
            have hLt : gap / 4 < gap := by
              rw [div_eq_mul_inv_direct]
              calc gap * (4 : Rational)⁻¹ = (4 : Rational)⁻¹ * gap := by ring1
              _ < 1 * gap := mul_lt_mul_of_pos_right_direct (by decide +kernel) hGapPos
              _ = gap := by ring1
            exact false_of_normSqLe_and_normSqGe hLt hLe2 hGe2
          have hV1Z : IsZero (v1 ⟨j, Nat.lt_succ_self j⟩) :=
            ringEval.isZero_of_pow_zero (approxEq_trans hVal1.2 hZ1)
          have hPowZero : ApproxEq (pow zero d) rad2 := by
            have hP0 : ApproxEq (pow zero d) zero := by
              have hEq : d = (d - 1) + 1 := (Nat.sub_add_cancel hd1).symm
              rw [hEq]
              exact ringEval.mul_zero (pow zero (d - 1))
            exact approxEq_trans hP0 (approxEq_symm hZ2)
          ⟨snocVec v2Init zero,
            ⟨ValidIntegral.congr ringEval (fun i => by
                change ApproxEq (v2Init i) (snocVec v2Init zero i.castSucc)
                rw [snocVec_castSucc]; exact approxEq_refl _) hVal2Init,
              by
                have hLast := snocVec_last v2Init zero
                have hInitEq : ∀ i : Fin j, ApproxEq (v2Init i) (snocVec v2Init zero i.castSucc) := fun i => by
                  rw [snocVec_castSucc]; exact approxEq_refl _
                change ApproxEq (pow (snocVec v2Init zero ⟨j, Nat.lt_succ_self j⟩) d) _
                rw [hLast]
                exact approxEq_trans hPowZero (evalAlg_congr_v ringEval base a2 hInitEq rel)⟩,
            fun i => by
              by_cases hi : i.val < j
              · have hEqI : (⟨i.val, hi⟩ : Fin j).castSucc = i := Fin.ext rfl
                rw [← hEqI, snocVec_castSucc]; exact hInitMove ⟨i.val, hi⟩
              · have hEqI : (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)) = i :=
                  Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt hi) (Nat.le_of_lt_succ i.isLt))
                rw [← hEqI, snocVec_last]
                have hDiffZ : ApproxEq zero (sub zero (v1 ⟨j, Nat.lt_succ_self j⟩)) :=
                  approxEq_symm (approxEq_trans (BallValue.sub_congr (approxEq_refl zero) hV1Z)
                    (BallValue.sub_self zero))
                exact BallValue.NormSqLe.mono (BallValue.NormSqLe.congr hDiffZ BallValue.NormSqLe.zero) hDvTopPos.le⟩
      | PSum.inr hGe1 =>
          have hGe2 : NormSqGe rad2 gap := by
            apply algElem_dichotomy base rel hAB (topCoeffMin_pos base hAB hExc) a2 ha2 hTopC2 v2Init hVal2Init
            intro hZ2
            have hLe1 : NormSqLe rad1 (gap / 4) := by
              have hEq : ApproxEq (neg (sub rad2 rad1)) rad1 :=
                approxEq_trans (BallValue.neg_sub rad2 rad1)
                  (approxEq_trans (BallValue.sub_congr (approxEq_refl rad1) hZ2) (BallValue.sub_zero rad1))
              exact BallValue.NormSqLe.mono
                (BallValue.NormSqLe.congr hEq (BallValue.NormSqLe.neg hRadDiff)) (rat_min_le_left _ _)
            have hLt : gap / 4 < gap := by
              rw [div_eq_mul_inv_direct]
              calc gap * (4 : Rational)⁻¹ = (4 : Rational)⁻¹ * gap := by ring1
              _ < 1 * gap := mul_lt_mul_of_pos_right_direct (by decide +kernel) hGapPos
              _ = gap := by ring1
            exact false_of_normSqLe_and_normSqGe hLt hLe1 hGe1
          have hRad2Le : NormSqLe rad2 radB := evalAlg_normSqLe base rel hAB a2 ha2 v2Init hVal2Init
          let v1Last := v1 ⟨j, Nat.lt_succ_self j⟩
          have hV1Le : NormSqLe v1Last radB := validIntegral_last_normSqLe base d dPos rel hAB a1 ha1 v1 hVal1
          let B3 : Rational := 3 * radB
          have hB3NN : 0 ≤ B3 := mul_nonneg_direct (by decide +kernel) (rat_nonneg_of_one_le hRadBGe1)
          let pLip : Rational := powLipConst B3 d + 1
          have hpLipPos : 0 < pLip :=
            add_pos_of_nonneg_of_pos_direct (powLipConst_nonneg hB3NN d) (by decide +kernel)
          let eSample : Rational := min (radB / 8) (min (dvTop / 16) (rStep / (32 * pLip)))
          have heSample : 0 < eSample := rat_lt_min (div_pos_direct (rat_pos_of_one_le hRadBGe1) (by decide +kernel))
            (rat_lt_min (div_pos_direct hDvTopPos (by decide +kernel))
              (div_pos_direct hRStepPos (mul_pos_direct (by decide +kernel) hpLipPos)))
          let z0 : Canonical := v1Last.approx eSample heSample
          have hz0Close : NormSqLe (sub (ofGaussian z0) v1Last) (4 * eSample) :=
            normSqLe_ofGaussian_approx_sub v1Last heSample
          have h4eLeDv : 4 * eSample ≤ dvTop / 4 := by
            have h1 : eSample ≤ dvTop / 16 := (rat_min_le_right _ _).trans (rat_min_le_left _ _)
            have h2 := mul_le_mul_of_nonneg_left_direct h1 (by decide +kernel : (0 : Rational) ≤ 4)
            have hEq : 4 * (dvTop / 16) = dvTop / 4 := by
              rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
              have hC : (4 : Rational) * (16 : Rational)⁻¹ = (4 : Rational)⁻¹ := by decide +kernel
              calc 4 * (dvTop * (16 : Rational)⁻¹) = (4 * (16 : Rational)⁻¹) * dvTop := by ring1
              _ = (4 : Rational)⁻¹ * dvTop := by rw [hC]
              _ = dvTop * (4 : Rational)⁻¹ := by ring1
            rwa [hEq] at h2
          have hz0B3 : NormSqLe (ofGaussian z0) B3 := by
            have h1 := normSqLe_ofGaussian_le_of_ball hV1Le heSample
            have heLe : 8 * eSample ≤ radB := by
              have h0 : eSample ≤ radB / 8 := rat_min_le_left _ _
              have h := mul_le_mul_of_nonneg_left_direct h0 (by decide +kernel : (0 : Rational) ≤ 8)
              rwa [mul_div_cancel_left_of_ne radB 8 (by decide +kernel)] at h
            exact BallValue.NormSqLe.mono h1 (by
              change 2 * radB + 8 * eSample ≤ 3 * radB
              calc 2 * radB + 8 * eSample ≤ 2 * radB + radB := add_le_add_direct (le_refl _) heLe
              _ = 3 * radB := by ring1)
          have hV1B3 : NormSqLe v1Last B3 := BallValue.NormSqLe.mono hV1Le (by
            change radB ≤ 3 * radB
            calc radB = 1 * radB := by ring1
            _ ≤ 3 * radB := mul_le_mul_of_nonneg_right_direct (by decide +kernel) (rat_nonneg_of_one_le hRadBGe1))
          have hInitRes : NormSqLe (sub (ofGaussian (z0 ^ d)) rad2) (rStep / 2) := by
            have hPowDiff := normSqLe_pow_sub_pow hB3NN (mul_nonneg_direct (by decide +kernel) heSample.le)
              hz0B3 hV1B3 hz0Close d
            have hPowLe8 : powLipConst B3 d * (4 * eSample) ≤ rStep / 8 := by
              have heR : eSample ≤ rStep / (32 * pLip) := (rat_min_le_right _ _).trans (rat_min_le_right _ _)
              have hPLe : powLipConst B3 d ≤ pLip := by
                change powLipConst B3 d ≤ powLipConst B3 d + 1
                calc powLipConst B3 d = powLipConst B3 d + 0 := by ring1
                _ ≤ powLipConst B3 d + 1 := add_le_add_direct (le_refl _) (by decide +kernel)
              have hMul := mul_le_mul_direct hPLe
                (mul_le_mul_of_nonneg_left_direct heR (by decide +kernel : (0 : Rational) ≤ 4))
                (mul_nonneg_direct (by decide +kernel) heSample.le) hpLipPos.le
              have hEq : pLip * (4 * (rStep / (32 * pLip))) = rStep / 8 := by
                have h32Ne := (mul_pos_direct (by decide +kernel : (0 : Rational) < 32) hpLipPos).ne'
                have hStep2 : (32 * pLip) * (pLip * (4 * (rStep / (32 * pLip)))) = (32 * pLip) * (rStep / 8) := by
                  calc (32 * pLip) * (pLip * (4 * (rStep / (32 * pLip))))
                      = 4 * pLip * ((32 * pLip) * (rStep / (32 * pLip))) := by ring1
                  _ = 4 * pLip * rStep := by rw [mul_div_cancel_left_of_ne rStep _ h32Ne]
                  _ = 4 * pLip * (8 * (rStep / 8)) := by rw [mul_div_cancel_left_of_ne rStep 8 (by decide +kernel)]
                  _ = (32 * pLip) * (rStep / 8) := by ring1
                have hCan : ∀ x : Rational, (32 * pLip)⁻¹ * ((32 * pLip) * x) = x := fun x => by
                  calc _ = ((32 * pLip) * (32 * pLip)⁻¹) * x := by ring1
                  _ = 1 * x := by rw [mul_inv_cancel _ h32Ne]
                  _ = x := by ring1
                have hDone := congrArg (fun u => (32 * pLip)⁻¹ * u) hStep2
                rwa [hCan, hCan] at hDone
              exact hMul.trans (by rw [hEq])
            have hT1 : NormSqLe (sub (ofGaussian (z0 ^ d)) rad1) (rStep / 8) :=
              BallValue.NormSqLe.mono
                (BallValue.NormSqLe.congr
                  (BallValue.sub_congr (approxEq_symm (ringEval.ofGaussian_pow z0 d)) hVal1.2) hPowDiff)
                hPowLe8
            have hT2 : NormSqLe (sub rad1 rad2) (rStep / 8) :=
              BallValue.NormSqLe.mono
                (BallValue.NormSqLe.congr (BallValue.neg_sub rad2 rad1) (BallValue.NormSqLe.neg hRadDiff))
                (rat_min_le_right _ _)
            have hSum := BallValue.NormSqLe.congr (sub_telescope_ball (ofGaussian (z0 ^ d)) rad1 rad2)
              (BallValue.NormSqLe.add hT1 hT2)
            have hEq : 2 * (rStep / 8 + rStep / 8) = rStep / 2 := by
              rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
              have hC : (2 : Rational) * ((8 : Rational)⁻¹ + (8 : Rational)⁻¹) = (2 : Rational)⁻¹ := by decide +kernel
              calc 2 * (rStep * (8 : Rational)⁻¹ + rStep * (8 : Rational)⁻¹)
                  = (2 * ((8 : Rational)⁻¹ + (8 : Rational)⁻¹)) * rStep := by ring1
              _ = (2 : Rational)⁻¹ * rStep := by rw [hC]
              _ = rStep * (2 : Rational)⁻¹ := by ring1
            rwa [hEq] at hSum
          have hInitRad : NormSqLe (sub (ofGaussian (z0 ^ d)) rad2) (newtonRadius d gap radB / 2) :=
            BallValue.NormSqLe.mono hInitRes (by
              rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
              exact mul_le_mul_of_nonneg_right_direct (rat_min_le_left _ _) (by decide +kernel))
          let v2Last := newtonRoot d hDeg.2 rad2 hGapPos hRadBGe1 hGe2 hRad2Le z0 hInitRad
          have hv2Pow : ApproxEq (pow v2Last d) rad2 :=
            newtonRoot_pow_eq d hDeg.2 rad2 hGapPos hRadBGe1 hGe2 hRad2Le z0 hInitRad
          have hv2CloseZ0 : NormSqLe (sub v2Last (ofGaussian z0)) (dvTop / 4) := by
            have hN := newtonRoot_close_of_res d hDeg.2 rad2 hGapPos hRadBGe1 hGe2 hRad2Le
              hRStepPos (rat_min_le_left _ _) z0 hInitRes
            have hRLe : 4 * (rStep / dMin d gap) ≤ dvTop / 4 := by
              have h1 : rStep ≤ dvTop * dMin d gap / 16 := rat_min_le_right _ _
              have h2 := mul_le_mul_of_nonneg_left_direct
                (mul_le_mul_of_nonneg_right_direct h1 (inv_pos_direct hDMinPos).le)
                (by decide +kernel : (0 : Rational) ≤ 4)
              rw [← div_eq_mul_inv_direct] at h2
              have hEq : 4 * ((dvTop * dMin d gap / 16) * (dMin d gap)⁻¹) = dvTop / 4 := by
                rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
                have hC : (4 : Rational) * (16 : Rational)⁻¹ = (4 : Rational)⁻¹ := by decide +kernel
                calc 4 * ((dvTop * dMin d gap * (16 : Rational)⁻¹) * (dMin d gap)⁻¹)
                    = (4 * (16 : Rational)⁻¹) * (dMin d gap * (dMin d gap)⁻¹) * dvTop := by ring1
                _ = (4 : Rational)⁻¹ * 1 * dvTop := by rw [hC, mul_inv_cancel _ hDMinPos.ne']
                _ = dvTop * (4 : Rational)⁻¹ := by ring1
              rwa [hEq] at h2
            exact BallValue.NormSqLe.mono hN hRLe
          have hv2Move : NormSqLe (sub v2Last v1Last) dvTop := by
            have hSum := BallValue.NormSqLe.congr (sub_telescope_ball v2Last (ofGaussian z0) v1Last)
              (BallValue.NormSqLe.add hv2CloseZ0 (BallValue.NormSqLe.mono hz0Close h4eLeDv))
            have hEq : 2 * (dvTop / 4 + dvTop / 4) = dvTop := by
              rw [div_eq_mul_inv_direct]
              have hC : (2 : Rational) * ((4 : Rational)⁻¹ + (4 : Rational)⁻¹) = 1 := by decide +kernel
              calc 2 * (dvTop * (4 : Rational)⁻¹ + dvTop * (4 : Rational)⁻¹)
                  = (2 * ((4 : Rational)⁻¹ + (4 : Rational)⁻¹)) * dvTop := by ring1
              _ = 1 * dvTop := by rw [hC]
              _ = dvTop := by ring1
            rwa [hEq] at hSum
          ⟨snocVec v2Init v2Last,
            ⟨ValidIntegral.congr ringEval (fun i => by
                change ApproxEq (v2Init i) (snocVec v2Init v2Last i.castSucc)
                rw [snocVec_castSucc]; exact approxEq_refl _) hVal2Init,
              by
                have hLast := snocVec_last v2Init v2Last
                have hInitEq : ∀ i : Fin j, ApproxEq (v2Init i) (snocVec v2Init v2Last i.castSucc) := fun i => by
                  rw [snocVec_castSucc]; exact approxEq_refl _
                change ApproxEq (pow (snocVec v2Init v2Last ⟨j, Nat.lt_succ_self j⟩) d) _
                rw [hLast]
                exact approxEq_trans hv2Pow (evalAlg_congr_v ringEval base a2 hInitEq rel)⟩,
            fun i => by
              by_cases hi : i.val < j
              · have hEqI : (⟨i.val, hi⟩ : Fin j).castSucc = i := Fin.ext rfl
                rw [← hEqI, snocVec_castSucc]; exact hInitMove ⟨i.val, hi⟩
              · have hEqI : (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)) = i :=
                  Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt hi) (Nat.le_of_lt_succ i.isLt))
                rw [← hEqI, snocVec_last]; exact hv2Move⟩

/-- `stepTower` is compatible with reversing the step: stepping `a1 → a2` and back `a2 → a1` recovers `v1`. -/
theorem stepTower_reverse_cancel {n j r : Nat} (T : IntegralTower n j r) (hDeg : AllDegGeTwo T)
    {aBound excMin dvOut : Rational} (hAB : 1 ≤ aBound) (hExc : 0 < excMin) (hDv : 0 < dvOut)
    (a1 a2 : Fin n → Canonical)
    (ha1 : ∀ k, normSq (a1 k) ≤ aBound) (ha2 : ∀ k, normSq (a2 k) ≤ aBound)
    (hGap1 : excMin ≤ normSq ((integralTowerGapPoly T).eval a1))
    (hGap2 : excMin ≤ normSq ((integralTowerGapPoly T).eval a2))
    (hStep12 : ∀ k, normSq (a2 k - a1 k) ≤ stepReq T aBound excMin dvOut)
    (v1 : Fin j → BallValue) (hVal1 : ValidIntegral ringEval T a1 v1) :
    have hStep21 : ∀ k, normSq (a1 k - a2 k) ≤ stepReq T aBound excMin dvOut := fun k => by
      rw [normSq_sub_comm]; exact hStep12 k
    let s12 := stepTower T hDeg hAB hExc hDv a1 a2 ha1 ha2 hGap1 hGap2 hStep12 v1 hVal1
    let s21 := stepTower T hDeg hAB hExc hDv a2 a1 ha2 ha1 hGap2 hGap1 hStep21 s12.val s12.property.1
    ∀ i : Fin j, ApproxEq (s21.val i) (v1 i) := by
  intro hStep21 s12 s21
  exact validIntegral_unique_near T hDeg hAB hExc a1 ha1 hGap1 s12.val s21.val v1
    s21.property.1 hVal1
    (fun i => BallValue.NormSqLe.mono (s21.property.2 i) (rat_min_le_right _ _))
    (fun i => BallValue.NormSqLe.congr (BallValue.neg_sub (s12.val i) (v1 i))
      (BallValue.NormSqLe.neg (BallValue.NormSqLe.mono (s12.property.2 i) (rat_min_le_right _ _))))

/-- `stepTower` respects pointwise `ApproxEq` on its input state. -/
theorem stepTower_congr {n j r : Nat} (T : IntegralTower n j r) (hDeg : AllDegGeTwo T)
    {aBound excMin dvOut : Rational} (hAB : 1 ≤ aBound) (hExc : 0 < excMin) (hDv : 0 < dvOut)
    (a1 a2 : Fin n → Canonical)
    (ha1 : ∀ k, normSq (a1 k) ≤ aBound) (ha2 : ∀ k, normSq (a2 k) ≤ aBound)
    (hGap1 : excMin ≤ normSq ((integralTowerGapPoly T).eval a1))
    (hGap2 : excMin ≤ normSq ((integralTowerGapPoly T).eval a2))
    (hStep : ∀ k, normSq (a2 k - a1 k) ≤ stepReq T aBound excMin dvOut)
    {v1 v1' : Fin j → BallValue} (hVal1 : ValidIntegral ringEval T a1 v1)
    (hVal1' : ValidIntegral ringEval T a1 v1') (hEq : ∀ i, ApproxEq (v1 i) (v1' i)) :
    let s := stepTower T hDeg hAB hExc hDv a1 a2 ha1 ha2 hGap1 hGap2 hStep v1 hVal1
    let s' := stepTower T hDeg hAB hExc hDv a1 a2 ha1 ha2 hGap1 hGap2 hStep v1' hVal1'
    ∀ i : Fin j, ApproxEq (s.val i) (s'.val i) := by
  intro s s'
  exact validIntegral_unique_near T hDeg hAB hExc a2 ha2 hGap2 v1 s.val s'.val s.property.1 s'.property.1
    (fun i => BallValue.NormSqLe.mono (s.property.2 i) (rat_min_le_right _ _))
    (fun i => BallValue.NormSqLe.congr (BallValue.sub_congr (approxEq_refl _) (approxEq_symm (hEq i)))
      (BallValue.NormSqLe.mono (s'.property.2 i) (rat_min_le_right _ _)))

attribute [local irreducible] stepTower

/-! ## Finite flattened sigma indexing for tower branch tables -/

/-- Total size `∑_{p < m} sz p`. -/
@[expose] def sigmaCount : {m : Nat} → (Fin m → Nat) → Nat
  | 0, _ => 0
  | _ + 1, sz => sz 0 + sigmaCount fun p => sz p.succ

/-- Encode `(p, c)` into `Fin (sigmaCount sz)`. -/
@[expose] def sigmaEncode : {m : Nat} → {sz : Fin m → Nat} →
    (p : Fin m) → Fin (sz p) → Fin (sigmaCount sz)
  | 0, _, p, _ => Fin.elim0 p
  | m + 1, sz, p, c =>
      if h : p.val = 0 then
        have hEq : p = 0 := Fin.ext h
        ⟨c.val, Nat.lt_of_lt_of_le (hEq ▸ c.isLt) (Nat.le_add_right _ _)⟩
      else
        let p' : Fin m := ⟨p.val - 1, by have := p.isLt; omega0⟩
        have hEq : p'.succ = p := Fin.ext (by change (p.val - 1) + 1 = p.val; omega0)
        let sub := sigmaEncode (sz := fun k => sz k.succ) p' (hEq ▸ c)
        ⟨sz 0 + sub.val, Nat.add_lt_add_left sub.isLt (sz 0)⟩

/-- Decode `Fin (sigmaCount sz)` into `(p, c)`. -/
@[expose] def sigmaDecode : {m : Nat} → {sz : Fin m → Nat} →
    Fin (sigmaCount sz) → (p : Fin m) × Fin (sz p)
  | 0, _, idx => Fin.elim0 idx
  | _ + 1, sz, idx =>
      if h : idx.val < sz 0 then
        ⟨0, ⟨idx.val, h⟩⟩
      else
        let sub := sigmaDecode (sz := fun k => sz k.succ)
          ⟨idx.val - sz 0, by have := idx.isLt; change idx.val < sz 0 + sigmaCount _ at this; omega0⟩
        ⟨sub.1.succ, sub.2⟩

/-- `sigmaDecode` is a left inverse to `sigmaEncode`. -/
theorem sigmaDecode_encode : {m : Nat} → {sz : Fin m → Nat} →
    (p : Fin m) → (c : Fin (sz p)) → sigmaDecode (sigmaEncode p c) = ⟨p, c⟩
  | 0, _, p, _ => Fin.elim0 p
  | m + 1, sz, p, c => by
      by_cases h : p.val = 0
      · have hEq : p = 0 := Fin.ext h
        subst hEq
        have hEnc : sigmaEncode (sz := sz) (0 : Fin (m + 1)) c =
            ⟨c.val, Nat.lt_of_lt_of_le c.isLt (Nat.le_add_right _ _)⟩ := by
          change (if h' : (0 : Fin (m + 1)).val = 0 then _ else _) = _
          rw [dite_eq_left h]
        rw [hEnc]
        change (if h' : c.val < sz 0 then (⟨0, ⟨c.val, h'⟩⟩ : (k : Fin (m + 1)) × Fin (sz k)) else _) = _
        rw [dite_eq_left c.isLt]
      · let p' : Fin m := ⟨p.val - 1, by have := p.isLt; omega0⟩
        have hEq : p'.succ = p := Fin.ext (by change (p.val - 1) + 1 = p.val; omega0)
        let sub := sigmaEncode (sz := fun k => sz k.succ) p' (hEq ▸ c)
        have hEnc : sigmaEncode (sz := sz) p c =
            ⟨sz 0 + sub.val, Nat.add_lt_add_left sub.isLt (sz 0)⟩ := by
          change (if h' : p.val = 0 then _ else _) = _
          rw [dite_eq_right h]
        rw [hEnc]
        change (if h' : sz 0 + sub.val < sz 0 then _ else _) = _
        have hNotLt : ¬ sz 0 + sub.val < sz 0 := Nat.not_lt_of_le (Nat.le_add_right _ _)
        rw [dite_eq_right hNotLt]
        have hSub : sz 0 + sub.val - sz 0 = sub.val := Nat.add_sub_cancel_left (sz 0) sub.val
        have hFinEq : (⟨sz 0 + sub.val - sz 0,
            by rw [hSub]; exact sub.isLt⟩ : Fin (sigmaCount fun k => sz k.succ)) = sub :=
          Fin.ext hSub
        have hDecSub : sigmaDecode (sz := fun k => sz k.succ)
            ⟨sz 0 + sub.val - sz 0, by have := sub.isLt; omega0⟩ = ⟨p', hEq ▸ c⟩ := by
          rw [show (⟨sz 0 + sub.val - sz 0, by have := sub.isLt; omega0⟩ :
              Fin (sigmaCount fun k => sz k.succ)) = sub from hFinEq]
          exact sigmaDecode_encode (sz := fun k => sz k.succ) p' (hEq ▸ c)
        have hPair : ∀ {q : Fin (m + 1)} (hqp : q = p),
            (⟨q, hqp ▸ c⟩ : (k : Fin (m + 1)) × Fin (sz k)) = ⟨p, c⟩ := by
          intro q hqp; subst hqp; rfl
        have hRes : ∀ (d : (k : Fin m) × Fin (sz k.succ)), d = ⟨p', hEq ▸ c⟩ →
            (⟨d.1.succ, d.2⟩ : (k : Fin (m + 1)) × Fin (sz k)) = ⟨p, c⟩ := by
          intro d hd; rw [hd]; exact hPair hEq
        exact hRes _ hDecSub

/-- `sigmaEncode` is a left inverse to `sigmaDecode`. -/
theorem sigmaEncode_decode : {m : Nat} → {sz : Fin m → Nat} →
    (idx : Fin (sigmaCount sz)) → sigmaEncode (sigmaDecode idx).1 (sigmaDecode idx).2 = idx
  | 0, _, idx => Fin.elim0 idx
  | m + 1, sz, idx => by
      by_cases h : idx.val < sz 0
      · have hDec : sigmaDecode (sz := sz) idx = ⟨0, ⟨idx.val, h⟩⟩ := by
          change (if h' : idx.val < sz 0 then (⟨0, ⟨idx.val, h'⟩⟩ : (p : Fin (m + 1)) × Fin (sz p)) else _) = _
          rw [dite_eq_left h]
        rw [hDec]
        apply Fin.ext
        change (if h0 : (0 : Fin (m + 1)).val = 0 then
          (⟨idx.val, Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)⟩ : Fin (sigmaCount sz)) else _).val = idx.val
        have hZ : (0 : Fin (m + 1)).val = 0 := rfl
        rw [dite_eq_left hZ]
      · let subIdx : Fin (sigmaCount fun k => sz k.succ) :=
          ⟨idx.val - sz 0, by have := idx.isLt; change idx.val < sz 0 + sigmaCount _ at this; omega0⟩
        let sub := sigmaDecode (sz := fun k => sz k.succ) subIdx
        have hDec : sigmaDecode (sz := sz) idx = ⟨sub.1.succ, sub.2⟩ := by
          change (if h' : idx.val < sz 0 then _ else
            (⟨(sigmaDecode (sz := fun k => sz k.succ) subIdx).1.succ,
              (sigmaDecode (sz := fun k => sz k.succ) subIdx).2⟩ : (p : Fin (m + 1)) × Fin (sz p))) = _
          rw [dite_eq_right h]
        rw [hDec]
        have ih := sigmaEncode_decode subIdx
        change (if h0 : sub.1.succ.val = 0 then _ else _) = idx
        have hNe0 : sub.1.succ.val ≠ 0 := Nat.succ_ne_zero _
        rw [dite_eq_right hNe0]
        apply Fin.ext
        dsimp only
        have hpEq : (⟨sub.1.succ.val - 1, by have := sub.1.isLt; omega0⟩ : Fin m) = sub.1 :=
          Fin.ext (Nat.add_sub_cancel _ 1)
        have hEqSucc : (⟨sub.1.succ.val - 1, by have := sub.1.isLt; omega0⟩ : Fin m).succ = sub.1.succ :=
          congrArg Fin.succ hpEq
        have hSubEq : (sigmaEncode (sz := fun k => sz k.succ)
            (⟨sub.1.succ.val - 1, by have := sub.1.isLt; omega0⟩ : Fin m) (hEqSucc ▸ sub.2)).val =
            (sigmaEncode (sz := fun k => sz k.succ) sub.1 sub.2).val := by
          cases hpEq; rfl
        rw [hSubEq, ih]
        change sz 0 + (idx.val - sz 0) = idx.val
        omega0

/-! ## Constructive branch table for an `IntegralTower` at a regular basepoint -/

set_option genInjectivity false in
/-- Complete finite enumeration of all valid `BallValue` branch states of `T` at basepoint `a`. -/
structure TowerTable {n j r : Nat} (T : IntegralTower n j r) (a : Fin n → Canonical) where
  /-- Number of distinct valid branch states. -/
  count : Nat
  /-- Branch state vector for each index `s : Fin count`. -/
  state : Fin count → Fin j → BallValue
  /-- Every tabulated state satisfies `ValidIntegral ringEval T a`. -/
  valid : ∀ s, ValidIntegral ringEval T a (state s)
  /-- Distinct table entries disagree in at least one coordinate. -/
  distinct : ∀ s1 s2, s1 ≠ s2 → ∃ i : Fin j, ¬ ApproxEq (state s1 i) (state s2 i)
  /-- Constructive lookup locating the unique table index matching any valid state `v`. -/
  lookup : ∀ v, ValidIntegral ringEval T a v → { s : Fin count // ∀ i, ApproxEq (v i) (state s i) }

constructive_injectivity TowerTable

/-- Two indices of a `TowerTable` whose states agree pointwise are equal. -/
theorem TowerTable.eq_of_approxEq {n j r : Nat} {T : IntegralTower n j r} {a : Fin n → Canonical}
    (tab : TowerTable T a) {s1 s2 : Fin tab.count}
    (hEq : ∀ i, ApproxEq (tab.state s1 i) (tab.state s2 i)) : s1 = s2 := by
  by_cases h : s1 = s2
  · exact h
  · obtain ⟨i, hNe⟩ := tab.distinct s1 s2 h
    exact False.elim (hNe (hEq i))

set_option genInjectivity false in
/-- Fiber-local `d`-th root enumeration data over one parent state. -/
private structure StageFiberData (d : Nat) (rad : BallValue) where
  count : Nat
  vals : Fin count → BallValue
  is_root : ∀ k, ApproxEq (pow (vals k) d) rad
  distinct : ∀ k1 k2, k1 ≠ k2 → ¬ ApproxEq (vals k1) (vals k2)
  findRoot : ∀ x, ApproxEq (pow x d) rad → { k : Fin count // ApproxEq x (vals k) }

/-- Fiber-local table at the top stage of `.snoc base d dPos rel` over parent `p`. -/
private def stageFiberTable {n j r : Nat} (base : IntegralTower n j r) (d : Nat) (hd2 : 2 ≤ d)
    (rel : AlgElem n r) {aBound excMin : Rational} (hAB : 1 ≤ aBound) (hExc : 0 < excMin)
    (a : Fin n → Canonical) (ha : ∀ k, normSq (a k) ≤ aBound)
    (hTopC : topCoeffMin base aBound excMin ≤ normSq ((lowestTermDecomp (charPoly (mulMat base rel))
      (charPoly_terms_ne_nil _ basePoly_one_ne_zero)).coeff.eval a))
    (vInit : Fin j → BallValue) (hValInit : ValidIntegral ringEval base a vInit) :
    StageFiberData d (evalAlg ringEval base a vInit rel) :=
  let rad := evalAlg ringEval base a vInit rel
  match decideAlgElemZeroOrGap base rel hAB (topCoeffMin_pos base hAB hExc) a ha hTopC vInit hValInit with
  | PSum.inl hZ =>
      have hd1 : 1 ≤ d := Nat.le_trans (by decide : 1 ≤ 2) hd2
      have hPowZ : ApproxEq (pow zero d) rad := by
        have hEq : d = (d - 1) + 1 := (Nat.sub_add_cancel hd1).symm
        have hP0 : ApproxEq (pow zero d) zero := by rw [hEq]; exact ringEval.mul_zero (pow zero (d - 1))
        exact approxEq_trans hP0 (approxEq_symm hZ)
      { count := 1
        vals := fun _ => zero
        is_root := fun _ => hPowZ
        distinct := fun k1 k2 hNe =>
          False.elim (hNe (Fin.ext (by have := k1.isLt; have := k2.isLt; omega0)))
        findRoot := fun x hx => ⟨0, ringEval.isZero_of_pow_zero (approxEq_trans hx hZ)⟩ }
  | PSum.inr hGe =>
      let dt := allDthRoots d (Nat.le_trans (by decide : 1 ≤ 2) hd2) rad (stageRadGap_pos base rel hAB hExc)
        (one_le_algElemBound base rel aBound) hGe (evalAlg_normSqLe base rel hAB a ha vInit hValInit)
      { count := d
        vals := dt.roots
        is_root := dt.pow_eq
        distinct := fun k1 k2 hNe hEq =>
          not_isZero_of_normSqGe dt.sep_pos (dt.pairwise_sep k1 k2 hNe)
            (approxEq_trans (BallValue.sub_congr hEq (approxEq_refl _)) (BallValue.sub_self _))
        findRoot := dt.findRoot }

attribute [local irreducible] stageFiberTable

private theorem snocState_eq_of_decode {j count : Nat} {baseState : Fin count → Fin j → BallValue}
    {sz : Fin count → Nat} {vals : (p : Fin count) → Fin (sz p) → BallValue}
    {s : Fin (sigmaCount sz)} {p : Fin count} {c : Fin (sz p)}
    (hD : sigmaDecode (sz := sz) s = ⟨p, c⟩) :
    snocVec (baseState (sigmaDecode s).1) (vals (sigmaDecode s).1 (sigmaDecode s).2) =
      snocVec (baseState p) (vals p c) := by
  rw [hD]

/-- Extend a prefix `TowerTable base a` across one `.snoc base d dPos rel` stage. -/
private def snocTowerTable {n j r : Nat} (base : IntegralTower n j r) (d : Nat) (dPos : 0 < d)
    (rel : AlgElem n r) (hd2 : 2 ≤ d) {aBound excMin : Rational} (hAB : 1 ≤ aBound) (hExc : 0 < excMin)
    (a : Fin n → Canonical) (ha : ∀ k, normSq (a k) ≤ aBound)
    (hGapAll : excMin ≤ normSq ((integralTowerGapPoly (.snoc base d dPos rel)).eval a))
    (baseTab : TowerTable base a) : TowerTable (.snoc base d dPos rel) a :=
  have hTopC := normSq_factor_right_ge (integralTowerGapPoly base)
    (lowestTermDecomp (charPoly (mulMat base rel)) (charPoly_terms_ne_nil _ basePoly_one_ne_zero)).coeff
    hAB a ha hGapAll
  let fibers := fun p : Fin baseTab.count =>
    stageFiberTable base d hd2 rel hAB hExc a ha hTopC (baseTab.state p) (baseTab.valid p)
  let sz : Fin baseTab.count → Nat := fun p => (fibers p).count
  { count := sigmaCount sz
    state := fun s =>
      let dc := sigmaDecode (sz := sz) s
      snocVec (baseTab.state dc.1) ((fibers dc.1).vals dc.2)
    valid := fun s => by
      let dc := sigmaDecode (sz := sz) s
      refine ⟨?_, ?_⟩
      · exact ValidIntegral.congr ringEval (fun i => by
          change ApproxEq (baseTab.state dc.1 i) (snocVec (baseTab.state dc.1) _ i.castSucc)
          rw [snocVec_castSucc]; exact approxEq_refl _) (baseTab.valid dc.1)
      · have hLast := snocVec_last (baseTab.state dc.1) ((fibers dc.1).vals dc.2)
        have hInitEq : ∀ i : Fin j, ApproxEq (baseTab.state dc.1 i)
            (snocVec (baseTab.state dc.1) ((fibers dc.1).vals dc.2) i.castSucc) := fun i => by
          rw [snocVec_castSucc]; exact approxEq_refl _
        change ApproxEq (pow (snocVec _ _ ⟨j, Nat.lt_succ_self j⟩) d) _
        rw [hLast]
        exact approxEq_trans ((fibers dc.1).is_root dc.2) (evalAlg_congr_v ringEval base a hInitEq rel)
    distinct := fun s1 s2 hNe => by
      cases hD1 : sigmaDecode (sz := sz) s1 with | mk p1 c1 =>
      cases hD2 : sigmaDecode (sz := sz) s2 with | mk p2 c2 =>
      by_cases hp : p1 = p2
      · subst hp
        have hcNe : c1 ≠ c2 := fun hEqC => by
          subst hEqC
          apply hNe
          rw [← sigmaEncode_decode s1, ← sigmaEncode_decode s2, hD1, hD2]
        refine ⟨⟨j, Nat.lt_succ_self j⟩, fun hEq => ?_⟩
        dsimp only at hEq
        rw [snocVec_last, snocVec_last] at hEq
        exact (fibers p1).distinct c1 c2 hcNe hEq
      · obtain ⟨i, hNeI⟩ := baseTab.distinct p1 p2 hp
        refine ⟨i.castSucc, fun hEq => hNeI ?_⟩
        dsimp only at hEq
        rw [snocVec_castSucc, snocVec_castSucc] at hEq
        exact hEq
    lookup := fun v hVal =>
      let ⟨p, hpEq⟩ := baseTab.lookup (fun i => v i.castSucc) hVal.1
      have hPowAtP : ApproxEq (pow (v ⟨j, Nat.lt_succ_self j⟩) d)
          (evalAlg ringEval base a (baseTab.state p) rel) :=
        approxEq_trans hVal.2 (evalAlg_congr_v ringEval base a hpEq rel)
      let ⟨c, hcEq⟩ := (fibers p).findRoot (v ⟨j, Nat.lt_succ_self j⟩) hPowAtP
      let s := sigmaEncode (sz := sz) p c
      ⟨s, fun i => by
        have hS := snocState_eq_of_decode (baseState := baseTab.state) (vals := fun q => (fibers q).vals)
          (sigmaDecode_encode p c)
        have hAt := congrFun hS i
        change ApproxEq (v i) _
        rw [hAt]
        by_cases hi : i.val < j
        · have hEqI : (⟨i.val, hi⟩ : Fin j).castSucc = i := Fin.ext rfl
          rw [← hEqI, snocVec_castSucc]; exact hpEq ⟨i.val, hi⟩
        · have hEqI : (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)) = i :=
            Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt hi) (Nat.le_of_lt_succ i.isLt))
          rw [← hEqI, snocVec_last]; exact hcEq⟩ }

/-- Build the complete `TowerTable` for `T` at a regular basepoint `a`. -/
def buildTowerTable {n : Nat} : {j r : Nat} → (T : IntegralTower n j r) → AllDegGeTwo T →
    {aBound excMin : Rational} → 1 ≤ aBound → 0 < excMin →
    (a : Fin n → Canonical) → (∀ k, normSq (a k) ≤ aBound) →
    excMin ≤ normSq ((integralTowerGapPoly T).eval a) → TowerTable T a
  | 0, 1, .nil, _, _, _, _, _, _, _, _ =>
      { count := 1
        state := fun _ => Fin.elim0
        valid := fun _ => True.intro
        distinct := fun s1 s2 hNe =>
          False.elim (hNe (Fin.ext (by have := s1.isLt; have := s2.isLt; omega0)))
        lookup := fun _ _ => ⟨0, fun i => Fin.elim0 i⟩ }
  | _ + 1, _, .snoc base d dPos rel, hDeg, aBound, excMin, hAB, hExc, a, ha, hGapAll =>
      snocTowerTable base d dPos rel hDeg.2 hAB hExc a ha hGapAll
        (buildTowerTable base hDeg.1 hAB (baseGapMin_pos base rel hAB hExc) a ha
          (normSq_factor_left_ge _ _ hAB a ha hGapAll))

/-- Extract the prefix `AllDegGeTwo` witness from a `.snoc` tower. -/
theorem allDegBase {n j r : Nat} {base : IntegralTower n j r} {d : Nat} {dPos : 0 < d}
    {rel : AlgElem n r} (hDeg : AllDegGeTwo (.snoc base d dPos rel)) : AllDegGeTwo base :=
  hDeg.1

/-- Extract the prefix gap clearance from a `.snoc` tower. -/
theorem stageGapBase {n j r : Nat} {base : IntegralTower n j r} {d : Nat} {dPos : 0 < d}
    {rel : AlgElem n r} {aBound excMin : Rational} (hAB : 1 ≤ aBound) (a : Fin n → Canonical)
    (ha : ∀ k, normSq (a k) ≤ aBound)
    (hGap : excMin ≤ normSq ((integralTowerGapPoly (.snoc base d dPos rel)).eval a)) :
    baseGapMin base rel aBound excMin ≤ normSq ((integralTowerGapPoly base).eval a) :=
  normSq_factor_left_ge _ _ hAB a ha hGap

/-- Projection from the branch table of `.snoc base d dPos rel` to the branch table of `base`. -/
def tableProj {n j r : Nat} (base : IntegralTower n j r) (d : Nat) (dPos : 0 < d) (rel : AlgElem n r)
    (hDeg : AllDegGeTwo (.snoc base d dPos rel)) {aBound excMin : Rational}
    (hAB : 1 ≤ aBound) (hExc : 0 < excMin) (a : Fin n → Canonical)
    (ha : ∀ k, normSq (a k) ≤ aBound)
    (hGapAll : excMin ≤ normSq ((integralTowerGapPoly (.snoc base d dPos rel)).eval a)) :
    Fin (buildTowerTable (.snoc base d dPos rel) hDeg hAB hExc a ha hGapAll).count →
      Fin (buildTowerTable base (allDegBase hDeg) hAB (baseGapMin_pos base rel hAB hExc) a ha
        (stageGapBase hAB a ha hGapAll)).count :=
  fun s =>
    let baseTab := buildTowerTable base (allDegBase hDeg) hAB (baseGapMin_pos base rel hAB hExc) a ha
      (stageGapBase hAB a ha hGapAll)
    let tab := buildTowerTable (.snoc base d dPos rel) hDeg hAB hExc a ha hGapAll
    (baseTab.lookup (fun i => tab.state s i.castSucc) (tab.valid s).1).val

/-- The prefix of `tab.state s` agrees with `baseTab.state (tableProj ... s)`. -/
theorem tableProj_spec {n j r : Nat} (base : IntegralTower n j r) (d : Nat) (dPos : 0 < d)
    (rel : AlgElem n r) (hDeg : AllDegGeTwo (.snoc base d dPos rel)) {aBound excMin : Rational}
    (hAB : 1 ≤ aBound) (hExc : 0 < excMin) (a : Fin n → Canonical)
    (ha : ∀ k, normSq (a k) ≤ aBound)
    (hGapAll : excMin ≤ normSq ((integralTowerGapPoly (.snoc base d dPos rel)).eval a))
    (s : Fin (buildTowerTable (.snoc base d dPos rel) hDeg hAB hExc a ha hGapAll).count)
    (i : Fin j) :
    ApproxEq ((buildTowerTable (.snoc base d dPos rel) hDeg hAB hExc a ha hGapAll).state s i.castSucc)
      ((buildTowerTable base (allDegBase hDeg) hAB (baseGapMin_pos base rel hAB hExc) a ha
        (stageGapBase hAB a ha hGapAll)).state
        (tableProj base d dPos rel hDeg hAB hExc a ha hGapAll s) i) :=
  let baseTab := buildTowerTable base (allDegBase hDeg) hAB (baseGapMin_pos base rel hAB hExc) a ha
    (stageGapBase hAB a ha hGapAll)
  let tab := buildTowerTable (.snoc base d dPos rel) hDeg hAB hExc a ha hGapAll
  (baseTab.lookup (fun k => tab.state s k.castSucc) (tab.valid s).1).property i

private theorem buildTowerTable_nil_count {n : Nat} (hDeg : AllDegGeTwo (.nil : IntegralTower n 0 1))
    {aBound excMin : Rational} (hAB : 1 ≤ aBound) (hExc : 0 < excMin) (a : Fin n → Canonical)
    (ha : ∀ k, normSq (a k) ≤ aBound)
    (hGap : excMin ≤ normSq ((integralTowerGapPoly (.nil : IntegralTower n 0 1)).eval a)) :
    (buildTowerTable (.nil : IntegralTower n 0 1) hDeg hAB hExc a ha hGap).count = 1 := rfl

attribute [local irreducible] buildTowerTable

/-! ## Multi-step continuation along coefficient loops and solvable monodromy -/

/-- Coordinatewise squared-norm step proximity `∀ k, |y k - x k|² ≤ bound`. -/
@[expose] def StepClose {n : Nat} (bound : Rational) (x y : Fin n → Canonical) : Prop :=
  ∀ k : Fin n, normSq (y k - x k) ≤ bound

set_option genInjectivity false in
/-- A finite polygonal coefficient-space loop based at `a0` staying inside the `aBound` box
and clear of `integralTowerGapPoly T` by at least `excMin` with steps `≤ stepBound`. -/
structure CoeffLoop {n j r : Nat} (T : IntegralTower n j r)
    (a0 : Fin n → Canonical) (aBound excMin stepBound : Rational) where
  /-- Ordered coefficient vertices starting and ending at `a0`. -/
  points : List (Fin n → Canonical)
  /-- Nonempty chain starting at `a0`. -/
  starts : points.head? = some a0
  /-- Chain ends at `a0`. -/
  ends : points.getLast? = some a0
  /-- Every vertex lies in the `aBound` box. -/
  bounded : ∀ a ∈ points, ∀ k : Fin n, normSq (a k) ≤ aBound
  /-- Every vertex clears `integralTowerGapPoly T` by at least `excMin`. -/
  gap_clear : ∀ a ∈ points, excMin ≤ normSq ((integralTowerGapPoly T).eval a)
  /-- Consecutive vertices move by at most `stepBound` in every coordinate. -/
  small_steps : AdjacentSteps (StepClose stepBound) points

constructive_injectivity CoeffLoop

/-- Restrict a `CoeffLoop` on `.snoc base d dPos rel` to its prefix tower `base`. -/
def CoeffLoop.toBase {n j r : Nat} {base : IntegralTower n j r} {d : Nat} {dPos : 0 < d}
    {rel : AlgElem n r} {a0 : Fin n → Canonical} {aBound excMin stepBound : Rational}
    (hAB : 1 ≤ aBound) (loop : CoeffLoop (.snoc base d dPos rel) a0 aBound excMin stepBound) :
    CoeffLoop base a0 aBound (baseGapMin base rel aBound excMin) stepBound where
  points := loop.points
  starts := loop.starts
  ends := loop.ends
  bounded := loop.bounded
  gap_clear := fun a ha => normSq_factor_left_ge _ _ hAB a (loop.bounded a ha) (loop.gap_clear a ha)
  small_steps := loop.small_steps

/-- Transport a valid state along an arbitrary chain of coefficient vertices `a1 :: rest`. -/
def transportChain {n j r : Nat} (T : IntegralTower n j r) (hDeg : AllDegGeTwo T)
    {aBound excMin dvOut stepBound : Rational} (hAB : 1 ≤ aBound) (hExc : 0 < excMin) (hDv : 0 < dvOut)
    (hStepLe : stepBound ≤ stepReq T aBound excMin dvOut)
    (a1 : Fin n → Canonical) (rest : List (Fin n → Canonical))
    (hB : ∀ a ∈ a1 :: rest, ∀ k, normSq (a k) ≤ aBound)
    (hG : ∀ a ∈ a1 :: rest, excMin ≤ normSq ((integralTowerGapPoly T).eval a))
    (hSteps : AdjacentSteps (StepClose stepBound) (a1 :: rest))
    (v : Fin j → BallValue) (hVal : ValidIntegral ringEval T a1 v) :
    { vEnd : Fin j → BallValue //
      ValidIntegral ringEval T ((a1 :: rest).getLast (by intro h; cases h)) vEnd } :=
  match rest with
  | [] => ⟨v, hVal⟩
  | a2 :: tail =>
      let ⟨vNext, hValNext, _⟩ :=
        stepTower T hDeg hAB hExc hDv a1 a2
          (hB a1 (.head _)) (hB a2 (.tail _ (.head _)))
          (hG a1 (.head _)) (hG a2 (.tail _ (.head _))) (fun k => (hSteps.1 k).trans hStepLe) v hVal
      transportChain T hDeg hAB hExc hDv hStepLe a2 tail
        (fun a ha => hB a (.tail _ ha))
        (fun a ha => hG a (.tail _ ha))
        hSteps.2 vNext hValNext

/-- One-vertex `transportChain` leaves the state unchanged. -/
theorem transportChain_nil {n j r : Nat} (T : IntegralTower n j r) (hDeg : AllDegGeTwo T)
    {aBound excMin dvOut stepBound : Rational} (hAB : 1 ≤ aBound) (hExc : 0 < excMin) (hDv : 0 < dvOut)
    (hStepLe : stepBound ≤ stepReq T aBound excMin dvOut)
    (a1 : Fin n → Canonical)
    (hB : ∀ a ∈ [a1], ∀ k, normSq (a k) ≤ aBound)
    (hG : ∀ a ∈ [a1], excMin ≤ normSq ((integralTowerGapPoly T).eval a))
    (hSteps : AdjacentSteps (StepClose stepBound) [a1])
    (v : Fin j → BallValue) (hVal : ValidIntegral ringEval T a1 v) :
    (transportChain T hDeg hAB hExc hDv hStepLe a1 [] hB hG hSteps v hVal).val = v := by rfl

/-- Multi-vertex `transportChain` unfolds one `stepTower` step at the front. -/
theorem transportChain_cons {n j r : Nat} (T : IntegralTower n j r) (hDeg : AllDegGeTwo T)
    {aBound excMin dvOut stepBound : Rational} (hAB : 1 ≤ aBound) (hExc : 0 < excMin) (hDv : 0 < dvOut)
    (hStepLe : stepBound ≤ stepReq T aBound excMin dvOut)
    (a1 a2 : Fin n → Canonical) (tail : List (Fin n → Canonical))
    (hB : ∀ a ∈ a1 :: a2 :: tail, ∀ k, normSq (a k) ≤ aBound)
    (hG : ∀ a ∈ a1 :: a2 :: tail, excMin ≤ normSq ((integralTowerGapPoly T).eval a))
    (hSteps : AdjacentSteps (StepClose stepBound) (a1 :: a2 :: tail))
    (v : Fin j → BallValue) (hVal : ValidIntegral ringEval T a1 v) :
    (transportChain T hDeg hAB hExc hDv hStepLe a1 (a2 :: tail) hB hG hSteps v hVal).val =
      let s := stepTower T hDeg hAB hExc hDv a1 a2
        (hB a1 (.head _)) (hB a2 (.tail _ (.head _)))
        (hG a1 (.head _)) (hG a2 (.tail _ (.head _))) (fun k => (hSteps.1 k).trans hStepLe) v hVal
      (transportChain T hDeg hAB hExc hDv hStepLe a2 tail
        (fun a ha => hB a (.tail _ ha)) (fun a ha => hG a (.tail _ ha)) hSteps.2 s.val s.property.1).val := by rfl

/-- Transport along a chain respects pointwise `ApproxEq`. -/
theorem transportChain_congr {n j r : Nat} (T : IntegralTower n j r) (hDeg : AllDegGeTwo T)
    {aBound excMin dvOut stepBound : Rational} (hAB : 1 ≤ aBound) (hExc : 0 < excMin) (hDv : 0 < dvOut)
    (hStepLe : stepBound ≤ stepReq T aBound excMin dvOut)
    (a1 : Fin n → Canonical) (rest : List (Fin n → Canonical))
    (hB : ∀ a ∈ a1 :: rest, ∀ k, normSq (a k) ≤ aBound)
    (hG : ∀ a ∈ a1 :: rest, excMin ≤ normSq ((integralTowerGapPoly T).eval a))
    (hSteps : AdjacentSteps (StepClose stepBound) (a1 :: rest))
    {v1 v2 : Fin j → BallValue}
    (hVal1 : ValidIntegral ringEval T a1 v1) (hVal2 : ValidIntegral ringEval T a1 v2)
    (hEq : ∀ i, ApproxEq (v1 i) (v2 i)) :
    ∀ i, ApproxEq
      ((transportChain T hDeg hAB hExc hDv hStepLe a1 rest hB hG hSteps v1 hVal1).val i)
      ((transportChain T hDeg hAB hExc hDv hStepLe a1 rest hB hG hSteps v2 hVal2).val i) := by
  induction rest generalizing a1 v1 v2 with
  | nil => intro i; exact hEq i
  | cons a2 tail ih =>
      have hStepEq := stepTower_congr T hDeg hAB hExc hDv a1 a2
        (hB a1 (.head _)) (hB a2 (.tail _ (.head _)))
        (hG a1 (.head _)) (hG a2 (.tail _ (.head _))) (fun k => (hSteps.1 k).trans hStepLe) hVal1 hVal2 hEq
      exact ih a2 (fun a ha => hB a (.tail _ ha)) (fun a ha => hG a (.tail _ ha)) hSteps.2 _ _ hStepEq

/-- Reverse transport along `a1 :: rest` (walking backwards from the last vertex to `a1`). -/
def transportChainBack {n j r : Nat} (T : IntegralTower n j r) (hDeg : AllDegGeTwo T)
    {aBound excMin dvOut stepBound : Rational} (hAB : 1 ≤ aBound) (hExc : 0 < excMin) (hDv : 0 < dvOut)
    (hStepLe : stepBound ≤ stepReq T aBound excMin dvOut)
    (a1 : Fin n → Canonical) (rest : List (Fin n → Canonical))
    (hB : ∀ a ∈ a1 :: rest, ∀ k, normSq (a k) ≤ aBound)
    (hG : ∀ a ∈ a1 :: rest, excMin ≤ normSq ((integralTowerGapPoly T).eval a))
    (hSteps : AdjacentSteps (StepClose stepBound) (a1 :: rest))
    (vEnd : Fin j → BallValue)
    (hVal : ValidIntegral ringEval T ((a1 :: rest).getLast (by intro h; cases h)) vEnd) :
    { vStart : Fin j → BallValue // ValidIntegral ringEval T a1 vStart } :=
  match rest with
  | [] => ⟨vEnd, hVal⟩
  | a2 :: tail =>
      let ⟨vMid, hValMid⟩ :=
        transportChainBack T hDeg hAB hExc hDv hStepLe a2 tail
          (fun a ha => hB a (.tail _ ha))
          (fun a ha => hG a (.tail _ ha))
          hSteps.2 vEnd hVal
      have hSRev : ∀ k, normSq (a1 k - a2 k) ≤ stepReq T aBound excMin dvOut := fun k => by
        rw [normSq_sub_comm]; exact (hSteps.1 k).trans hStepLe
      let ⟨vStart, hValStart, _⟩ :=
        stepTower T hDeg hAB hExc hDv a2 a1
          (hB a2 (.tail _ (.head _))) (hB a1 (.head _))
          (hG a2 (.tail _ (.head _))) (hG a1 (.head _)) hSRev vMid hValMid
      ⟨vStart, hValStart⟩

/-- Backward transport inverts forward transport pointwise. -/
theorem transportChainBack_forward {n j r : Nat} (T : IntegralTower n j r) (hDeg : AllDegGeTwo T)
    {aBound excMin dvOut stepBound : Rational} (hAB : 1 ≤ aBound) (hExc : 0 < excMin) (hDv : 0 < dvOut)
    (hStepLe : stepBound ≤ stepReq T aBound excMin dvOut)
    (a1 : Fin n → Canonical) (rest : List (Fin n → Canonical))
    (hB : ∀ a ∈ a1 :: rest, ∀ k, normSq (a k) ≤ aBound)
    (hG : ∀ a ∈ a1 :: rest, excMin ≤ normSq ((integralTowerGapPoly T).eval a))
    (hSteps : AdjacentSteps (StepClose stepBound) (a1 :: rest))
    (v : Fin j → BallValue) (hVal : ValidIntegral ringEval T a1 v) :
    ∀ i, ApproxEq
      ((transportChainBack T hDeg hAB hExc hDv hStepLe a1 rest hB hG hSteps
        (transportChain T hDeg hAB hExc hDv hStepLe a1 rest hB hG hSteps v hVal).val
        (transportChain T hDeg hAB hExc hDv hStepLe a1 rest hB hG hSteps v hVal).property).val i)
      (v i) := by
  induction rest generalizing a1 v with
  | nil => intro i; exact approxEq_refl (v i)
  | cons a2 tail ih =>
      obtain ⟨hS, hRest⟩ := hSteps
      have hSReq : ∀ k, normSq (a2 k - a1 k) ≤ stepReq T aBound excMin dvOut := fun k => (hS k).trans hStepLe
      let s12 := stepTower T hDeg hAB hExc hDv a1 a2
        (hB a1 (.head _)) (hB a2 (.tail _ (.head _)))
        (hG a1 (.head _)) (hG a2 (.tail _ (.head _))) hSReq v hVal
      have hRec := ih a2 (fun a ha => hB a (.tail _ ha)) (fun a ha => hG a (.tail _ ha)) hRest s12.val s12.property.1
      have hSRev : ∀ k, normSq (a1 k - a2 k) ≤ stepReq T aBound excMin dvOut := fun k => by
        rw [normSq_sub_comm]; exact hSReq k
      have hValMid : ValidIntegral ringEval T a2
          (transportChainBack T hDeg hAB hExc hDv hStepLe a2 tail
            (fun a ha => hB a (.tail _ ha)) (fun a ha => hG a (.tail _ ha)) hRest
            (transportChain T hDeg hAB hExc hDv hStepLe a2 tail
              (fun a ha => hB a (.tail _ ha)) (fun a ha => hG a (.tail _ ha)) hRest
              s12.val s12.property.1).val
            (transportChain T hDeg hAB hExc hDv hStepLe a2 tail
              (fun a ha => hB a (.tail _ ha)) (fun a ha => hG a (.tail _ ha)) hRest
              s12.val s12.property.1).property).val :=
        (transportChainBack T hDeg hAB hExc hDv hStepLe a2 tail
          (fun a ha => hB a (.tail _ ha)) (fun a ha => hG a (.tail _ ha)) hRest _ _).property
      have hCongr := stepTower_congr T hDeg hAB hExc hDv a2 a1
        (hB a2 (.tail _ (.head _))) (hB a1 (.head _))
        (hG a2 (.tail _ (.head _))) (hG a1 (.head _)) hSRev hValMid s12.property.1 hRec
      have hCancel := stepTower_reverse_cancel T hDeg hAB hExc hDv a1 a2
        (hB a1 (.head _)) (hB a2 (.tail _ (.head _)))
        (hG a1 (.head _)) (hG a2 (.tail _ (.head _))) hSReq v hVal
      intro i
      exact approxEq_trans (hCongr i) (hCancel i)

/-- Forward transport inverts backward transport pointwise. -/
theorem transportChain_backward {n j r : Nat} (T : IntegralTower n j r) (hDeg : AllDegGeTwo T)
    {aBound excMin dvOut stepBound : Rational} (hAB : 1 ≤ aBound) (hExc : 0 < excMin) (hDv : 0 < dvOut)
    (hStepLe : stepBound ≤ stepReq T aBound excMin dvOut)
    (a1 : Fin n → Canonical) (rest : List (Fin n → Canonical))
    (hB : ∀ a ∈ a1 :: rest, ∀ k, normSq (a k) ≤ aBound)
    (hG : ∀ a ∈ a1 :: rest, excMin ≤ normSq ((integralTowerGapPoly T).eval a))
    (hSteps : AdjacentSteps (StepClose stepBound) (a1 :: rest))
    (vEnd : Fin j → BallValue)
    (hVal : ValidIntegral ringEval T ((a1 :: rest).getLast (by intro h; cases h)) vEnd) :
    ∀ i, ApproxEq
      ((transportChain T hDeg hAB hExc hDv hStepLe a1 rest hB hG hSteps
        (transportChainBack T hDeg hAB hExc hDv hStepLe a1 rest hB hG hSteps vEnd hVal).val
        (transportChainBack T hDeg hAB hExc hDv hStepLe a1 rest hB hG hSteps vEnd hVal).property).val i)
      (vEnd i) := by
  induction rest generalizing a1 vEnd with
  | nil => intro i; exact approxEq_refl (vEnd i)
  | cons a2 tail ih =>
      obtain ⟨hS, hRest⟩ := hSteps
      have hSReq : ∀ k, normSq (a2 k - a1 k) ≤ stepReq T aBound excMin dvOut := fun k => (hS k).trans hStepLe
      let bMid := transportChainBack T hDeg hAB hExc hDv hStepLe a2 tail
        (fun a ha => hB a (.tail _ ha)) (fun a ha => hG a (.tail _ ha)) hRest vEnd hVal
      have hSRev : ∀ k, normSq (a1 k - a2 k) ≤ stepReq T aBound excMin dvOut := fun k => by
        rw [normSq_sub_comm]; exact hSReq k
      have hBackFwd := stepTower_reverse_cancel T hDeg hAB hExc hDv a2 a1
        (hB a2 (.tail _ (.head _))) (hB a1 (.head _))
        (hG a2 (.tail _ (.head _))) (hG a1 (.head _)) hSRev bMid.val bMid.property
      let sStart := stepTower T hDeg hAB hExc hDv a2 a1
        (hB a2 (.tail _ (.head _))) (hB a1 (.head _))
        (hG a2 (.tail _ (.head _))) (hG a1 (.head _)) hSRev bMid.val bMid.property
      let sFwd := stepTower T hDeg hAB hExc hDv a1 a2
        (hB a1 (.head _)) (hB a2 (.tail _ (.head _)))
        (hG a1 (.head _)) (hG a2 (.tail _ (.head _))) hSReq sStart.val sStart.property.1
      have hCongr := transportChain_congr T hDeg hAB hExc hDv hStepLe a2 tail
        (fun a ha => hB a (.tail _ ha)) (fun a ha => hG a (.tail _ ha)) hRest sFwd.property.1 bMid.property hBackFwd
      have hRec := ih a2 (fun a ha => hB a (.tail _ ha)) (fun a ha => hG a (.tail _ ha)) hRest vEnd hVal
      intro i
      exact approxEq_trans (hCongr i) (hRec i)

/-- Prefix compatibility of `transportChain` between `.snoc base d dPos rel` and `base`. -/
theorem transportChain_prefix {n j r : Nat} (base : IntegralTower n j r) (d : Nat) (dPos : 0 < d)
    (rel : AlgElem n r) (hDeg : AllDegGeTwo (.snoc base d dPos rel))
    {aBound excMin dvOut dvBaseOut stepBound : Rational} (hAB : 1 ≤ aBound) (hExc : 0 < excMin)
    (hDv : 0 < dvOut) (hDvB : 0 < dvBaseOut)
    (hStepLe : stepBound ≤ stepReq (.snoc base d dPos rel) aBound excMin dvOut)
    (hStepBLe : stepBound ≤ stepReq base aBound (baseGapMin base rel aBound excMin) dvBaseOut)
    (a1 : Fin n → Canonical) (rest : List (Fin n → Canonical))
    (hB : ∀ a ∈ a1 :: rest, ∀ k, normSq (a k) ≤ aBound)
    (hG : ∀ a ∈ a1 :: rest, excMin ≤ normSq ((integralTowerGapPoly (.snoc base d dPos rel)).eval a))
    (hGB : ∀ a ∈ a1 :: rest, baseGapMin base rel aBound excMin ≤ normSq ((integralTowerGapPoly base).eval a))
    (hSteps : AdjacentSteps (StepClose stepBound) (a1 :: rest))
    (v : Fin (j + 1) → BallValue) (hVal : ValidIntegral ringEval (.snoc base d dPos rel) a1 v) :
    ∀ i : Fin j, ApproxEq
      ((transportChain (.snoc base d dPos rel) hDeg hAB hExc hDv hStepLe a1 rest hB hG hSteps v hVal).val i.castSucc)
      ((transportChain base (allDegBase hDeg) hAB (baseGapMin_pos base rel hAB hExc) hDvB hStepBLe a1 rest hB hGB hSteps
        (fun k => v k.castSucc) hVal.1).val i) := by
  induction rest generalizing a1 v with
  | nil => intro i; exact approxEq_refl _
  | cons a2 tail ih =>
      obtain ⟨hS, hRest⟩ := hSteps
      let sTop := stepTower (.snoc base d dPos rel) hDeg hAB hExc hDv a1 a2
        (hB a1 (.head _)) (hB a2 (.tail _ (.head _)))
        (hG a1 (.head _)) (hG a2 (.tail _ (.head _))) (fun k => (hS k).trans hStepLe) v hVal
      let sBase := stepTower base (allDegBase hDeg) hAB (baseGapMin_pos base rel hAB hExc) hDvB a1 a2
        (hB a1 (.head _)) (hB a2 (.tail _ (.head _)))
        (hGB a1 (.head _)) (hGB a2 (.tail _ (.head _))) (fun k => (hS k).trans hStepBLe) (fun k => v k.castSucc) hVal.1
      have hStepPref : ∀ i : Fin j, ApproxEq (sTop.val i.castSucc) (sBase.val i) :=
        validIntegral_unique_near base (allDegBase hDeg) hAB (baseGapMin_pos base rel hAB hExc) a2
          (hB a2 (.tail _ (.head _))) (hGB a2 (.tail _ (.head _)))
          (fun k => v k.castSucc) (fun k => sTop.val k.castSucc) sBase.val sTop.property.1.1 sBase.property.1
          (fun k => BallValue.NormSqLe.mono (sTop.property.2 k.castSucc)
            ((rat_min_le_right _ _).trans (towerMoveCap_snoc_le_base base d dPos rel aBound excMin)))
          (fun k => BallValue.NormSqLe.mono (sBase.property.2 k) (rat_min_le_right _ _))
      have hRec := ih a2 (fun a ha => hB a (.tail _ ha)) (fun a ha => hG a (.tail _ ha))
        (fun a ha => hGB a (.tail _ ha)) hRest sTop.val sTop.property.1
      have hBaseCongr := transportChain_congr base (allDegBase hDeg) hAB (baseGapMin_pos base rel hAB hExc) hDvB
        hStepBLe a2 tail (fun a ha => hB a (.tail _ ha)) (fun a ha => hGB a (.tail _ ha)) hRest
        sTop.property.1.1 sBase.property.1 hStepPref
      intro i
      exact approxEq_trans (hRec i) (hBaseCongr i)

/-- Single-step ratio preservation and zero/nonzero preservation at the top stage of `.snoc`. -/
theorem stepTower_top_ratio_and_zero {n j r : Nat} (base : IntegralTower n j r) (d : Nat)
    (dPos : 0 < d) (rel : AlgElem n r) (hDeg : AllDegGeTwo (.snoc base d dPos rel))
    {aBound excMin dvOut : Rational} (hAB : 1 ≤ aBound) (hExc : 0 < excMin) (hDv : 0 < dvOut)
    (a1 a2 : Fin n → Canonical)
    (ha1 : ∀ k, normSq (a1 k) ≤ aBound) (ha2 : ∀ k, normSq (a2 k) ≤ aBound)
    (hGap1 : excMin ≤ normSq ((integralTowerGapPoly (.snoc base d dPos rel)).eval a1))
    (hGap2 : excMin ≤ normSq ((integralTowerGapPoly (.snoc base d dPos rel)).eval a2))
    (hStep : ∀ k, normSq (a2 k - a1 k) ≤ stepReq (.snoc base d dPos rel) aBound excMin dvOut)
    (vx vy : Fin (j + 1) → BallValue)
    (hValX : ValidIntegral ringEval (.snoc base d dPos rel) a1 vx)
    (hValY : ValidIntegral ringEval (.snoc base d dPos rel) a1 vy)
    (hSameBase : ∀ i : Fin j, ApproxEq (vx i.castSucc) (vy i.castSucc)) :
    let sx := stepTower (.snoc base d dPos rel) hDeg hAB hExc hDv a1 a2 ha1 ha2 hGap1 hGap2 hStep vx hValX
    let sy := stepTower (.snoc base d dPos rel) hDeg hAB hExc hDv a1 a2 ha1 ha2 hGap1 hGap2 hStep vy hValY
    (∀ i : Fin j, ApproxEq (sx.val i.castSucc) (sy.val i.castSucc)) ∧
    (IsZero (vx ⟨j, Nat.lt_succ_self j⟩) ↔ IsZero (sx.val ⟨j, Nat.lt_succ_self j⟩)) ∧
    (¬ IsZero (vx ⟨j, Nat.lt_succ_self j⟩) →
      ApproxEq (mul (sx.val ⟨j, Nat.lt_succ_self j⟩) (vy ⟨j, Nat.lt_succ_self j⟩))
        (mul (vx ⟨j, Nat.lt_succ_self j⟩) (sy.val ⟨j, Nat.lt_succ_self j⟩))) := by
  intro sx sy
  have hBaseGap2 : baseGapMin base rel aBound excMin ≤ normSq ((integralTowerGapPoly base).eval a2) :=
    normSq_factor_left_ge _ _ hAB a2 ha2 hGap2
  have hInitEq : ∀ i : Fin j, ApproxEq (sx.val i.castSucc) (sy.val i.castSucc) :=
    validIntegral_unique_near base hDeg.1 hAB (baseGapMin_pos base rel hAB hExc) a2 ha2 hBaseGap2
      (fun i => vx i.castSucc) (fun i => sx.val i.castSucc) (fun i => sy.val i.castSucc)
      sx.property.1.1 sy.property.1.1
      (fun i => BallValue.NormSqLe.mono (sx.property.2 i.castSucc)
        ((rat_min_le_right _ _).trans (towerMoveCap_snoc_le_base base d dPos rel aBound excMin)))
      (fun i => BallValue.NormSqLe.congr (BallValue.sub_congr (approxEq_refl _) (approxEq_symm (hSameBase i)))
        (BallValue.NormSqLe.mono (sy.property.2 i.castSucc)
          ((rat_min_le_right _ _).trans (towerMoveCap_snoc_le_base base d dPos rel aBound excMin))))
  have hTopC1 := normSq_factor_right_ge (integralTowerGapPoly base)
    (lowestTermDecomp (charPoly (mulMat base rel)) (charPoly_terms_ne_nil _ basePoly_one_ne_zero)).coeff
    hAB a1 ha1 hGap1
  have hTopC2 := normSq_factor_right_ge (integralTowerGapPoly base)
    (lowestTermDecomp (charPoly (mulMat base rel)) (charPoly_terms_ne_nil _ basePoly_one_ne_zero)).coeff
    hAB a2 ha2 hGap2
  have hRadX1Le := evalAlg_normSqLe base rel hAB a1 ha1 (fun i => vx i.castSucc) hValX.1
  have hRadX2Le := evalAlg_normSqLe base rel hAB a2 ha2 (fun i => sx.val i.castSucc) sx.property.1.1
  have hGapPos := stageRadGap_pos base rel hAB hExc
  have hRadBGe1 := one_le_algElemBound base rel aBound
  have hRadY1Eq : ApproxEq (evalAlg ringEval base a1 (fun i => vy i.castSucc) rel)
      (evalAlg ringEval base a1 (fun i => vx i.castSucc) rel) :=
    evalAlg_congr_v ringEval base a1 (fun i => approxEq_symm (hSameBase i)) rel
  have hRadY2Eq : ApproxEq (evalAlg ringEval base a2 (fun i => sy.val i.castSucc) rel)
      (evalAlg ringEval base a2 (fun i => sx.val i.castSucc) rel) :=
    evalAlg_congr_v ringEval base a2 (fun i => approxEq_symm (hInitEq i)) rel
  have hMoveX : NormSqLe (sub (sx.val ⟨j, Nat.lt_succ_self j⟩) (vx ⟨j, Nat.lt_succ_self j⟩))
      (ratioMoveBound d (stageRadGap base rel aBound excMin) (algElemBound base rel aBound)) :=
    BallValue.NormSqLe.mono (sx.property.2 ⟨j, Nat.lt_succ_self j⟩)
      ((rat_min_le_right _ _).trans (towerMoveCap_snoc_le_ratio base d dPos rel aBound excMin))
  have hMoveY : NormSqLe (sub (sy.val ⟨j, Nat.lt_succ_self j⟩) (vy ⟨j, Nat.lt_succ_self j⟩))
      (ratioMoveBound d (stageRadGap base rel aBound excMin) (algElemBound base rel aBound)) :=
    BallValue.NormSqLe.mono (sy.property.2 ⟨j, Nat.lt_succ_self j⟩)
      ((rat_min_le_right _ _).trans (towerMoveCap_snoc_le_ratio base d dPos rel aBound excMin))
  have hUniqLe : NormSqLe (sub (sx.val ⟨j, Nat.lt_succ_self j⟩) (vx ⟨j, Nat.lt_succ_self j⟩))
      (stageUniqRadius base d rel aBound excMin / 4) :=
    BallValue.NormSqLe.mono (sx.property.2 ⟨j, Nat.lt_succ_self j⟩)
      ((rat_min_le_right _ _).trans (towerMoveCap_snoc_le_uniq base d dPos rel aBound excMin))
  have hZeroIff : IsZero (vx ⟨j, Nat.lt_succ_self j⟩) ↔ IsZero (sx.val ⟨j, Nat.lt_succ_self j⟩) := by
    have hUniqLt : stageUniqRadius base d rel aBound excMin / 4 < min 1 (stageRadGap base rel aBound excMin) := by
      have hmPos : 0 < min 1 (stageRadGap base rel aBound excMin) := rat_lt_min (by decide +kernel) hGapPos
      have hd1Ge1 : (1 : Rational) ≤ (((d - 1 : Nat) : Rational) ^ 2) := by
        rw [pow_two]
        have h := rat_one_le_of_pos_natCast (Nat.sub_pos_of_lt hDeg.2)
        exact rat_one_le_mul h h
      have hULe : stageUniqRadius base d rel aBound excMin ≤ min 1 (stageRadGap base rel aBound excMin) := by
        unfold stageUniqRadius
        apply (div_le_iff_pos (rat_pos_of_one_le hd1Ge1)).mpr
        calc min 1 (stageRadGap base rel aBound excMin) = min 1 (stageRadGap base rel aBound excMin) * 1 := by ring1
        _ ≤ min 1 (stageRadGap base rel aBound excMin) * (((d - 1 : Nat) : Rational) ^ 2) :=
          mul_le_mul_of_nonneg_left_direct hd1Ge1 hmPos.le
      calc stageUniqRadius base d rel aBound excMin / 4 ≤ min 1 (stageRadGap base rel aBound excMin) / 4 := by
            rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
            exact mul_le_mul_of_nonneg_right_direct hULe (by decide +kernel)
      _ < min 1 (stageRadGap base rel aBound excMin) := by
            rw [div_eq_mul_inv_direct]
            calc min 1 _ * (4 : Rational)⁻¹ = (4 : Rational)⁻¹ * min 1 _ := by ring1
            _ < 1 * min 1 _ := mul_lt_mul_of_pos_right_direct (by decide +kernel) hmPos
            _ = min 1 _ := by ring1
    constructor
    · intro hZx
      apply isZero_of_not_not; intro hNz2
      have hRadNz2 : ¬ IsZero (evalAlg ringEval base a2 (fun i => sx.val i.castSucc) rel) := fun hRZ =>
        hNz2 (ringEval.isZero_of_pow_zero (approxEq_trans sx.property.1.2 hRZ))
      have hGeRad2 := algElem_dichotomy base rel hAB (topCoeffMin_pos base hAB hExc) a2 ha2 hTopC2
        (fun i => sx.val i.castSucc) sx.property.1.1 hRadNz2
      have hGe2 := normSqGe_of_pow_ge dPos hGapPos (BallValue.NormSqGe.congr (approxEq_symm sx.property.1.2) hGeRad2)
      have hLe2 : NormSqLe (sx.val ⟨j, Nat.lt_succ_self j⟩) (stageUniqRadius base d rel aBound excMin / 4) :=
        BallValue.NormSqLe.congr
          (approxEq_trans (BallValue.sub_congr (approxEq_refl _) hZx) (BallValue.sub_zero _)) hUniqLe
      exact false_of_normSqLe_and_normSqGe hUniqLt hLe2 hGe2
    · intro hZs
      apply isZero_of_not_not; intro hNz1
      have hRadNz1 : ¬ IsZero (evalAlg ringEval base a1 (fun i => vx i.castSucc) rel) := fun hRZ =>
        hNz1 (ringEval.isZero_of_pow_zero (approxEq_trans hValX.2 hRZ))
      have hGeRad1 := algElem_dichotomy base rel hAB (topCoeffMin_pos base hAB hExc) a1 ha1 hTopC1
        (fun i => vx i.castSucc) hValX.1 hRadNz1
      have hGe1 := normSqGe_of_pow_ge dPos hGapPos (BallValue.NormSqGe.congr (approxEq_symm hValX.2) hGeRad1)
      have hLe1 : NormSqLe (vx ⟨j, Nat.lt_succ_self j⟩) (stageUniqRadius base d rel aBound excMin / 4) :=
        BallValue.NormSqLe.congr
          (approxEq_trans (BallValue.neg_sub _ _)
            (approxEq_trans (BallValue.sub_congr (approxEq_refl _) hZs) (BallValue.sub_zero _)))
          (BallValue.NormSqLe.neg hUniqLe)
      exact false_of_normSqLe_and_normSqGe hUniqLt hLe1 hGe1
  refine ⟨hInitEq, hZeroIff, fun hNzX => ?_⟩
  have hNzS : ¬ IsZero (sx.val ⟨j, Nat.lt_succ_self j⟩) := fun h => hNzX (hZeroIff.mpr h)
  have hRadNz1 : ¬ IsZero (evalAlg ringEval base a1 (fun i => vx i.castSucc) rel) := fun hRZ =>
    hNzX (ringEval.isZero_of_pow_zero (approxEq_trans hValX.2 hRZ))
  have hRadNz2 : ¬ IsZero (evalAlg ringEval base a2 (fun i => sx.val i.castSucc) rel) := fun hRZ =>
    hNzS (ringEval.isZero_of_pow_zero (approxEq_trans sx.property.1.2 hRZ))
  have hGeRad1 := algElem_dichotomy base rel hAB (topCoeffMin_pos base hAB hExc) a1 ha1 hTopC1
    (fun i => vx i.castSucc) hValX.1 hRadNz1
  have hGeRad2 := algElem_dichotomy base rel hAB (topCoeffMin_pos base hAB hExc) a2 ha2 hTopC2
    (fun i => sx.val i.castSucc) sx.property.1.1 hRadNz2
  exact transport_preserves_ratio hDeg.2 hGapPos hRadBGe1 hGeRad1 hRadX1Le hGeRad2 hRadX2Le
    hValX.2 (approxEq_trans hValY.2 hRadY1Eq) sx.property.1.2 (approxEq_trans sy.property.1.2 hRadY2Eq)
    hMoveX hMoveY

/-- Multi-step chain ratio and zero/nonzero preservation at the top stage of `.snoc`. -/
theorem transportChain_top_ratio_and_zero {n j r : Nat} (base : IntegralTower n j r) (d : Nat)
    (dPos : 0 < d) (rel : AlgElem n r) (hDeg : AllDegGeTwo (.snoc base d dPos rel))
    {aBound excMin dvOut stepBound : Rational} (hAB : 1 ≤ aBound) (hExc : 0 < excMin) (hDv : 0 < dvOut)
    (hStepLe : stepBound ≤ stepReq (.snoc base d dPos rel) aBound excMin dvOut)
    (a1 : Fin n → Canonical) (rest : List (Fin n → Canonical))
    (hB : ∀ a ∈ a1 :: rest, ∀ k, normSq (a k) ≤ aBound)
    (hG : ∀ a ∈ a1 :: rest, excMin ≤ normSq ((integralTowerGapPoly (.snoc base d dPos rel)).eval a))
    (hSteps : AdjacentSteps (StepClose stepBound) (a1 :: rest))
    (vx vy : Fin (j + 1) → BallValue)
    (hValX : ValidIntegral ringEval (.snoc base d dPos rel) a1 vx)
    (hValY : ValidIntegral ringEval (.snoc base d dPos rel) a1 vy)
    (hSameBase : ∀ i : Fin j, ApproxEq (vx i.castSucc) (vy i.castSucc)) :
    let tx := transportChain (.snoc base d dPos rel) hDeg hAB hExc hDv hStepLe a1 rest hB hG hSteps vx hValX
    let ty := transportChain (.snoc base d dPos rel) hDeg hAB hExc hDv hStepLe a1 rest hB hG hSteps vy hValY
    (IsZero (vx ⟨j, Nat.lt_succ_self j⟩) ↔ IsZero (tx.val ⟨j, Nat.lt_succ_self j⟩)) ∧
    (¬ IsZero (vx ⟨j, Nat.lt_succ_self j⟩) →
      ApproxEq (mul (tx.val ⟨j, Nat.lt_succ_self j⟩) (vy ⟨j, Nat.lt_succ_self j⟩))
        (mul (vx ⟨j, Nat.lt_succ_self j⟩) (ty.val ⟨j, Nat.lt_succ_self j⟩))) := by
  induction rest generalizing a1 vx vy with
  | nil => exact ⟨Iff.rfl, fun _ => approxEq_refl _⟩
  | cons a2 tail ih =>
      obtain ⟨hS, hRest⟩ := hSteps
      have hSReq : ∀ k, normSq (a2 k - a1 k) ≤ stepReq (.snoc base d dPos rel) aBound excMin dvOut :=
        fun k => (hS k).trans hStepLe
      let sx := stepTower (.snoc base d dPos rel) hDeg hAB hExc hDv a1 a2
        (hB a1 (.head _)) (hB a2 (.tail _ (.head _)))
        (hG a1 (.head _)) (hG a2 (.tail _ (.head _))) hSReq vx hValX
      let sy := stepTower (.snoc base d dPos rel) hDeg hAB hExc hDv a1 a2
        (hB a1 (.head _)) (hB a2 (.tail _ (.head _)))
        (hG a1 (.head _)) (hG a2 (.tail _ (.head _))) hSReq vy hValY
      obtain ⟨hSameMid, hZero1, hRatio1⟩ := stepTower_top_ratio_and_zero base d dPos rel hDeg hAB hExc hDv
        a1 a2 (hB a1 (.head _)) (hB a2 (.tail _ (.head _)))
        (hG a1 (.head _)) (hG a2 (.tail _ (.head _))) hSReq vx vy hValX hValY hSameBase
      obtain ⟨hZero2, hRatio2⟩ := ih a2 (fun a ha => hB a (.tail _ ha)) (fun a ha => hG a (.tail _ ha))
        hRest sx.val sy.val sx.property.1 sy.property.1 hSameMid
      refine ⟨hZero1.trans hZero2, fun hNzX => ?_⟩
      have hNzMid : ¬ IsZero (sx.val ⟨j, Nat.lt_succ_self j⟩) := fun h => hNzX (hZero1.mpr h)
      have r1 := hRatio1 hNzX
      have r2 := hRatio2 hNzMid
      let x0 := vx ⟨j, Nat.lt_succ_self j⟩
      let y0 := vy ⟨j, Nat.lt_succ_self j⟩
      let x1 := sx.val ⟨j, Nat.lt_succ_self j⟩
      let y1 := sy.val ⟨j, Nat.lt_succ_self j⟩
      let x2 := (transportChain (.snoc base d dPos rel) hDeg hAB hExc hDv hStepLe a2 tail
        (fun a ha => hB a (.tail _ ha)) (fun a ha => hG a (.tail _ ha)) hRest sx.val sx.property.1).val
        ⟨j, Nat.lt_succ_self j⟩
      let y2 := (transportChain (.snoc base d dPos rel) hDeg hAB hExc hDv hStepLe a2 tail
        (fun a ha => hB a (.tail _ ha)) (fun a ha => hG a (.tail _ ha)) hRest sy.val sy.property.1).val
        ⟨j, Nat.lt_succ_self j⟩
      apply ringEval.eqv_of_mul_cancel_left hNzMid
      have s1 : ApproxEq (mul x1 (mul x2 y0)) (mul x2 (mul x1 y0)) :=
        approxEq_trans (approxEq_symm (BallValue.mul_assoc x1 x2 y0))
          (approxEq_trans (BallValue.mul_congr (BallValue.mul_comm x1 x2) (approxEq_refl y0))
            (BallValue.mul_assoc x2 x1 y0))
      have s2 : ApproxEq (mul x2 (mul x1 y0)) (mul x0 (mul x2 y1)) :=
        approxEq_trans (BallValue.mul_congr (approxEq_refl x2) r1)
          (approxEq_trans (approxEq_symm (BallValue.mul_assoc x2 x0 y1))
            (approxEq_trans (BallValue.mul_congr (BallValue.mul_comm x2 x0) (approxEq_refl y1))
              (BallValue.mul_assoc x0 x2 y1)))
      have s3 : ApproxEq (mul x0 (mul x2 y1)) (mul x1 (mul x0 y2)) :=
        approxEq_trans (BallValue.mul_congr (approxEq_refl x0) r2)
          (approxEq_trans (approxEq_symm (BallValue.mul_assoc x0 x1 y2))
            (approxEq_trans (BallValue.mul_congr (BallValue.mul_comm x0 x1) (approxEq_refl y2))
              (BallValue.mul_assoc x1 x0 y2)))
      exact approxEq_trans s1 (approxEq_trans s2 s3)

/-- Helper: extract the `head :: tail` representation of `loop.points` with `head = a0` and `getLast = a0`. -/
private theorem coeffLoop_decomp {n j r : Nat} {T : IntegralTower n j r}
    {a0 : Fin n → Canonical} {aBound excMin stepBound : Rational}
    (loop : CoeffLoop T a0 aBound excMin stepBound) :
    ∃ tail, loop.points = a0 :: tail ∧ (a0 :: tail).getLast (by intro h; cases h) = a0 := by
  cases hPts : loop.points with
  | nil =>
      have hs := loop.starts; rw [hPts] at hs; exact nomatch hs
  | cons hd tl =>
      have hHead : hd = a0 := Option.some.inj (by have hs := loop.starts; rwa [hPts] at hs)
      subst hd
      have hLast : (a0 :: tl).getLast (by intro h; cases h) = a0 := by
        have he := loop.ends; rw [hPts] at he
        have hEq : (a0 :: tl).getLast? = some ((a0 :: tl).getLast (by intro h; cases h)) := by
          cases tl with
          | nil => rfl
          | cons b rest =>
              have hAux : ∀ (x : Fin n → Canonical) (ys : List (Fin n → Canonical)),
                  (x :: ys).getLast? = some ((x :: ys).getLast (by intro h; cases h)) := by
                intro x ys
                induction ys generalizing x with
                | nil => rfl
                | cons y zs ih => exact ih y
              exact hAux a0 (b :: rest)
        rw [hEq] at he
        exact Option.some.inj he
      exact ⟨tl, rfl, hLast⟩

/-- Congruence of `transportChainBack` under `ApproxEq`-equivalent terminal states. -/
private theorem transportChainBack_congr {n j r : Nat} (T : IntegralTower n j r) (hDeg : AllDegGeTwo T)
    {aBound excMin dvOut stepBound : Rational} (hAB : 1 ≤ aBound) (hExc : 0 < excMin) (hDv : 0 < dvOut)
    (hStepLe : stepBound ≤ stepReq T aBound excMin dvOut)
    (a1 : Fin n → Canonical) (rest : List (Fin n → Canonical))
    (hB : ∀ a ∈ a1 :: rest, ∀ k, normSq (a k) ≤ aBound)
    (hG : ∀ a ∈ a1 :: rest, excMin ≤ normSq ((integralTowerGapPoly T).eval a))
    (hSteps : AdjacentSteps (StepClose stepBound) (a1 :: rest))
    {u1 u2 : Fin j → BallValue}
    (hu1 : ValidIntegral ringEval T ((a1 :: rest).getLast (by intro h; cases h)) u1)
    (hu2 : ValidIntegral ringEval T ((a1 :: rest).getLast (by intro h; cases h)) u2)
    (hEq : ∀ k, ApproxEq (u1 k) (u2 k)) :
    ∀ k, ApproxEq
      ((transportChainBack T hDeg hAB hExc hDv hStepLe a1 rest hB hG hSteps u1 hu1).val k)
      ((transportChainBack T hDeg hAB hExc hDv hStepLe a1 rest hB hG hSteps u2 hu2).val k) := by
  induction rest generalizing a1 with
  | nil => intro k; exact hEq k
  | cons a2 tail ih =>
      obtain ⟨hS1, hSR⟩ := hSteps
      have hMid := ih a2 (fun a ha => hB a (.tail _ ha)) (fun a ha => hG a (.tail _ ha)) hSR hu1 hu2
      have hS1Rev : ∀ m, normSq (a1 m - a2 m) ≤ stepReq T aBound excMin dvOut := fun m => by
        rw [normSq_sub_comm]; exact (hS1 m).trans hStepLe
      exact stepTower_congr T hDeg hAB hExc hDv a2 a1
        (hB a2 (.tail _ (.head _))) (hB a1 (.head _))
        (hG a2 (.tail _ (.head _))) (hG a1 (.head _)) hS1Rev
        (transportChainBack T hDeg hAB hExc hDv hStepLe a2 tail
          (fun a ha => hB a (.tail _ ha)) (fun a ha => hG a (.tail _ ha)) hSR u1 hu1).property
        (transportChainBack T hDeg hAB hExc hDv hStepLe a2 tail
          (fun a ha => hB a (.tail _ ha)) (fun a ha => hG a (.tail _ ha)) hSR u2 hu2).property hMid

/-- Construct the monodromy `Bijection` on `buildTowerTable T ...` induced by one `CoeffLoop`. -/
def loopBijection {n j r : Nat} (T : IntegralTower n j r) (hDeg : AllDegGeTwo T)
    {aBound excMin dvOut stepBound : Rational} (hAB : 1 ≤ aBound) (hExc : 0 < excMin) (hDv : 0 < dvOut)
    (hStepLe : stepBound ≤ stepReq T aBound excMin dvOut)
    {a0 : Fin n → Canonical} (ha0 : ∀ k, normSq (a0 k) ≤ aBound)
    (hGap0 : excMin ≤ normSq ((integralTowerGapPoly T).eval a0))
    (loop : CoeffLoop T a0 aBound excMin stepBound) :
    let tab := buildTowerTable T hDeg hAB hExc a0 ha0 hGap0
    Bijection tab.count tab.count :=
  let tab := buildTowerTable T hDeg hAB hExc a0 ha0 hGap0
  match hPts : loop.points with
  | [] => False.elim (by have hs := loop.starts; rw [hPts] at hs; exact nomatch hs)
  | hd :: tl =>
      have hHead : hd = a0 := Option.some.inj (by have hs := loop.starts; rwa [hPts] at hs)
      have hLastEq : (hd :: tl).getLast (by intro h; cases h) = a0 := by
        obtain ⟨tl', hEq, hLast⟩ := coeffLoop_decomp loop
        rw [hPts] at hEq
        have h1 : hd = a0 := (List.cons.inj hEq).1
        have h2 : tl = tl' := (List.cons.inj hEq).2
        subst h1; subst h2; exact hLast
      have hB : ∀ a ∈ hd :: tl, ∀ k, normSq (a k) ≤ aBound := fun a ha =>
        loop.bounded a (by rw [hPts]; exact ha)
      have hG : ∀ a ∈ hd :: tl, excMin ≤ normSq ((integralTowerGapPoly T).eval a) := fun a ha =>
        loop.gap_clear a (by rw [hPts]; exact ha)
      have hSteps : AdjacentSteps (StepClose stepBound) (hd :: tl) := by
        rw [← hPts]; exact loop.small_steps
      { forward := fun s =>
          let t := transportChain T hDeg hAB hExc hDv hStepLe hd tl hB hG hSteps
            (tab.state s) (hHead.symm ▸ tab.valid s)
          (tab.lookup t.val (hLastEq ▸ t.property)).val
        backward := fun s =>
          let t := transportChainBack T hDeg hAB hExc hDv hStepLe hd tl hB hG hSteps
            (tab.state s) (hLastEq.symm ▸ tab.valid s)
          (tab.lookup t.val (hHead ▸ t.property)).val
        backward_forward := fun s => by
          apply tab.eq_of_approxEq
          intro i
          let tFwd := transportChain T hDeg hAB hExc hDv hStepLe hd tl hB hG hSteps
            (tab.state s) (hHead.symm ▸ tab.valid s)
          let idxF := tab.lookup tFwd.val (hLastEq ▸ tFwd.property)
          let tBwd := transportChainBack T hDeg hAB hExc hDv hStepLe hd tl hB hG hSteps
            (tab.state idxF.val) (hLastEq.symm ▸ tab.valid idxF.val)
          let idxB := tab.lookup tBwd.val (hHead ▸ tBwd.property)
          have h1 : ApproxEq (tab.state idxB.val i) (tBwd.val i) := approxEq_symm (idxB.property i)
          have hBackCongr := transportChainBack_congr T hDeg hAB hExc hDv hStepLe hd tl hB hG hSteps
            (hLastEq.symm ▸ tab.valid idxF.val) tFwd.property (fun k => approxEq_symm (idxF.property k)) i
          have hCancel := transportChainBack_forward T hDeg hAB hExc hDv hStepLe hd tl hB hG hSteps
            (tab.state s) (hHead.symm ▸ tab.valid s) i
          exact approxEq_trans h1 (approxEq_trans hBackCongr hCancel)
        forward_backward := fun s => by
          apply tab.eq_of_approxEq
          intro i
          let tBwd := transportChainBack T hDeg hAB hExc hDv hStepLe hd tl hB hG hSteps
            (tab.state s) (hLastEq.symm ▸ tab.valid s)
          let idxB := tab.lookup tBwd.val (hHead ▸ tBwd.property)
          let tFwd := transportChain T hDeg hAB hExc hDv hStepLe hd tl hB hG hSteps
            (tab.state idxB.val) (hHead.symm ▸ tab.valid idxB.val)
          let idxF := tab.lookup tFwd.val (hLastEq ▸ tFwd.property)
          have h1 : ApproxEq (tab.state idxF.val i) (tFwd.val i) := approxEq_symm (idxF.property i)
          have hFwdCongr := transportChain_congr T hDeg hAB hExc hDv hStepLe hd tl hB hG hSteps
            (hHead.symm ▸ tab.valid idxB.val) tBwd.property (fun k => approxEq_symm (idxB.property k)) i
          have hCancel := transportChain_backward T hDeg hAB hExc hDv hStepLe hd tl hB hG hSteps
            (tab.state s) (hLastEq.symm ▸ tab.valid s) i
          exact approxEq_trans h1 (approxEq_trans hFwdCongr hCancel) }

/-- Specification of the forward image of `loopBijection` in terms of `transportChain`. -/
theorem loopBijection_forward_spec {n j r : Nat} (T : IntegralTower n j r) (hDeg : AllDegGeTwo T)
    {aBound excMin dvOut stepBound : Rational} (hAB : 1 ≤ aBound) (hExc : 0 < excMin) (hDv : 0 < dvOut)
    (hStepLe : stepBound ≤ stepReq T aBound excMin dvOut)
    {a0 : Fin n → Canonical} (ha0 : ∀ k, normSq (a0 k) ≤ aBound)
    (hGap0 : excMin ≤ normSq ((integralTowerGapPoly T).eval a0))
    (loop : CoeffLoop T a0 aBound excMin stepBound)
    {hd : Fin n → Canonical} {tl : List (Fin n → Canonical)} (hPts : loop.points = hd :: tl)
    (hHead : hd = a0)
    (hB : ∀ a ∈ hd :: tl, ∀ k, normSq (a k) ≤ aBound)
    (hG : ∀ a ∈ hd :: tl, excMin ≤ normSq ((integralTowerGapPoly T).eval a))
    (hSteps : AdjacentSteps (StepClose stepBound) (hd :: tl))
    (s : Fin (buildTowerTable T hDeg hAB hExc a0 ha0 hGap0).count) :
    let tab := buildTowerTable T hDeg hAB hExc a0 ha0 hGap0
    let bij := loopBijection T hDeg hAB hExc hDv hStepLe ha0 hGap0 loop
    ∀ i, ApproxEq
      ((transportChain T hDeg hAB hExc hDv hStepLe hd tl hB hG hSteps
        (tab.state s) (hHead.symm ▸ tab.valid s)).val i)
      (tab.state (bij.forward s) i) := by
  intro tab bij i
  dsimp only [bij]
  unfold loopBijection
  split
  · rename_i hNil; rw [hPts] at hNil; exact nomatch hNil
  · rename_i hd' tl' hCons
    rw [hPts] at hCons
    have hEq1 : hd = hd' := (List.cons.inj hCons).1
    have hEq2 : tl = tl' := (List.cons.inj hCons).2
    subst hEq1; subst hEq2
    exact (tab.lookup _ _).property i

/-- `loopBijection` at `.snoc base d dPos rel` projects to `loopBijection` at `base` via `tableProj`. -/
theorem loopBijection_related_proj {n j r : Nat} (base : IntegralTower n j r) (d : Nat)
    (dPos : 0 < d) (rel : AlgElem n r) (hDeg : AllDegGeTwo (.snoc base d dPos rel))
    {aBound excMin dvOut dvBaseOut stepBound : Rational}
    (hAB : 1 ≤ aBound) (hExc : 0 < excMin) (hDv : 0 < dvOut) (hDvB : 0 < dvBaseOut)
    (hStepLe : stepBound ≤ stepReq (.snoc base d dPos rel) aBound excMin dvOut)
    (hStepBLe : stepBound ≤ stepReq base aBound (baseGapMin base rel aBound excMin) dvBaseOut)
    {a0 : Fin n → Canonical} (ha0 : ∀ k, normSq (a0 k) ≤ aBound)
    (hGap0 : excMin ≤ normSq ((integralTowerGapPoly (.snoc base d dPos rel)).eval a0))
    (loop : CoeffLoop (.snoc base d dPos rel) a0 aBound excMin stepBound) :
    Action.Related (tableProj base d dPos rel hDeg hAB hExc a0 ha0 hGap0)
      (loopBijection (.snoc base d dPos rel) hDeg hAB hExc hDv hStepLe ha0 hGap0 loop)
      (loopBijection base (allDegBase hDeg) hAB (baseGapMin_pos base rel hAB hExc) hDvB hStepBLe ha0
        (stageGapBase hAB a0 ha0 hGap0) (loop.toBase hAB)) := by
  let tab := buildTowerTable (.snoc base d dPos rel) hDeg hAB hExc a0 ha0 hGap0
  let baseTab := buildTowerTable base (allDegBase hDeg) hAB (baseGapMin_pos base rel hAB hExc) a0 ha0
    (stageGapBase hAB a0 ha0 hGap0)
  intro s
  apply baseTab.eq_of_approxEq
  intro i
  cases hPts : loop.points with
  | nil => exact False.elim (by have hs := loop.starts; rw [hPts] at hs; exact nomatch hs)
  | cons hd tl =>
      have hHead : hd = a0 := Option.some.inj (by have hs := loop.starts; rwa [hPts] at hs)
      subst hd
      have hB : ∀ a ∈ a0 :: tl, ∀ k, normSq (a k) ≤ aBound := fun a ha =>
        loop.bounded a (by rw [hPts]; exact ha)
      have hG : ∀ a ∈ a0 :: tl, excMin ≤ normSq ((integralTowerGapPoly (.snoc base d dPos rel)).eval a) :=
        fun a ha => loop.gap_clear a (by rw [hPts]; exact ha)
      have hGB : ∀ a ∈ a0 :: tl, baseGapMin base rel aBound excMin ≤ normSq ((integralTowerGapPoly base).eval a) :=
        fun a ha => normSq_factor_left_ge _ _ hAB a (hB a ha) (hG a ha)
      have hSteps : AdjacentSteps (StepClose stepBound) (a0 :: tl) := by
        rw [← hPts]; exact loop.small_steps
      have hFwdTop := loopBijection_forward_spec (.snoc base d dPos rel) hDeg hAB hExc hDv hStepLe
        ha0 hGap0 loop hPts rfl hB hG hSteps s i.castSucc
      have hFwdBase := loopBijection_forward_spec base (allDegBase hDeg) hAB
        (baseGapMin_pos base rel hAB hExc) hDvB hStepBLe ha0 (stageGapBase hAB a0 ha0 hGap0)
        (loop.toBase hAB) hPts rfl hB hGB hSteps
        (tableProj base d dPos rel hDeg hAB hExc a0 ha0 hGap0 s) i
      have hPref := transportChain_prefix base d dPos rel hDeg hAB hExc hDv hDvB hStepLe hStepBLe
        a0 tl hB hG hGB hSteps (tab.state s) (tab.valid s) i
      have hBaseCongr := transportChain_congr base (allDegBase hDeg) hAB (baseGapMin_pos base rel hAB hExc) hDvB
        hStepBLe a0 tl hB hGB hSteps (tab.valid s).1
        (baseTab.valid (tableProj base d dPos rel hDeg hAB hExc a0 ha0 hGap0 s))
        (tableProj_spec base d dPos rel hDeg hAB hExc a0 ha0 hGap0 s) i
      have hLhs1 := approxEq_symm (tableProj_spec base d dPos rel hDeg hAB hExc a0 ha0 hGap0
        ((loopBijection (.snoc base d dPos rel) hDeg hAB hExc hDv hStepLe ha0 hGap0 loop).forward s) i)
      exact approxEq_trans hLhs1 (approxEq_trans (approxEq_symm hFwdTop)
        (approxEq_trans hPref (approxEq_trans hBaseCongr hFwdBase)))

/-- `loopBijection` preserves top-coordinate zero status and pairwise ratios within every fiber. -/
theorem loopBijection_ratio_and_zero {n j r : Nat} (base : IntegralTower n j r) (d : Nat)
    (dPos : 0 < d) (rel : AlgElem n r) (hDeg : AllDegGeTwo (.snoc base d dPos rel))
    {aBound excMin dvOut stepBound : Rational}
    (hAB : 1 ≤ aBound) (hExc : 0 < excMin) (hDv : 0 < dvOut)
    (hStepLe : stepBound ≤ stepReq (.snoc base d dPos rel) aBound excMin dvOut)
    {a0 : Fin n → Canonical} (ha0 : ∀ k, normSq (a0 k) ≤ aBound)
    (hGap0 : excMin ≤ normSq ((integralTowerGapPoly (.snoc base d dPos rel)).eval a0))
    (loop : CoeffLoop (.snoc base d dPos rel) a0 aBound excMin stepBound) :
    let tab := buildTowerTable (.snoc base d dPos rel) hDeg hAB hExc a0 ha0 hGap0
    let proj := tableProj base d dPos rel hDeg hAB hExc a0 ha0 hGap0
    let bij := loopBijection (.snoc base d dPos rel) hDeg hAB hExc hDv hStepLe ha0 hGap0 loop
    let topVal := fun s : Fin tab.count => tab.state s ⟨j, Nat.lt_succ_self j⟩
    (∀ s, IsZero (topVal s) ↔ IsZero (topVal (bij.forward s))) ∧
    (∀ x y, proj x = proj y → ¬ IsZero (topVal x) →
      ApproxEq (mul (topVal (bij.forward x)) (topVal y)) (mul (topVal x) (topVal (bij.forward y)))) := by
  intro tab proj bij topVal
  cases hPts : loop.points with
  | nil => exact False.elim (by have hs := loop.starts; rw [hPts] at hs; exact nomatch hs)
  | cons hd tl =>
      have hHead : hd = a0 := Option.some.inj (by have hs := loop.starts; rwa [hPts] at hs)
      have hB : ∀ a ∈ hd :: tl, ∀ k, normSq (a k) ≤ aBound := fun a ha =>
        loop.bounded a (by rw [hPts]; exact ha)
      have hG : ∀ a ∈ hd :: tl, excMin ≤ normSq ((integralTowerGapPoly (.snoc base d dPos rel)).eval a) :=
        fun a ha => loop.gap_clear a (by rw [hPts]; exact ha)
      have hSteps : AdjacentSteps (StepClose stepBound) (hd :: tl) := by
        rw [← hPts]; exact loop.small_steps
      have hFwdEq : ∀ s, ApproxEq
          ((transportChain (.snoc base d dPos rel) hDeg hAB hExc hDv hStepLe hd tl hB hG hSteps
            (tab.state s) (hHead.symm ▸ tab.valid s)).val ⟨j, Nat.lt_succ_self j⟩)
          (topVal (bij.forward s)) := fun s =>
        loopBijection_forward_spec (.snoc base d dPos rel) hDeg hAB hExc hDv hStepLe
          ha0 hGap0 loop hPts hHead hB hG hSteps s ⟨j, Nat.lt_succ_self j⟩
      constructor
      · intro s
        obtain ⟨hZ, _⟩ := transportChain_top_ratio_and_zero base d dPos rel hDeg hAB hExc hDv hStepLe
          hd tl hB hG hSteps (tab.state s) (tab.state s) (hHead.symm ▸ tab.valid s)
          (hHead.symm ▸ tab.valid s) (fun i => approxEq_refl _)
        exact hZ.trans ⟨fun h => approxEq_trans (approxEq_symm (hFwdEq s)) h,
          fun h => approxEq_trans (hFwdEq s) h⟩
      · intro x y hProj hNzX
        have hSameBase : ∀ i : Fin j, ApproxEq (tab.state x i.castSucc) (tab.state y i.castSucc) := fun i =>
          approxEq_trans (tableProj_spec base d dPos rel hDeg hAB hExc a0 ha0 hGap0 x i)
            (by
              dsimp only [proj] at hProj
              rw [hProj]
              exact approxEq_symm (tableProj_spec base d dPos rel hDeg hAB hExc a0 ha0 hGap0 y i))
        obtain ⟨_, hRatio⟩ := transportChain_top_ratio_and_zero base d dPos rel hDeg hAB hExc hDv hStepLe
          hd tl hB hG hSteps (tab.state x) (tab.state y) (hHead.symm ▸ tab.valid x)
          (hHead.symm ▸ tab.valid y) hSameBase
        exact approxEq_trans
          (BallValue.mul_congr (approxEq_symm (hFwdEq x)) (approxEq_refl _))
          (approxEq_trans (hRatio hNzX) (BallValue.mul_congr (approxEq_refl _) (hFwdEq y)))

/-- Monodromy action generated by a finite family of `m` coefficient loops on `buildTowerTable T`. -/
@[expose] def towerMonodromyAction {n j r m : Nat} (T : IntegralTower n j r) (hDeg : AllDegGeTwo T)
    {aBound excMin dvOut stepBound : Rational} (hAB : 1 ≤ aBound) (hExc : 0 < excMin) (hDv : 0 < dvOut)
    (hStepLe : stepBound ≤ stepReq T aBound excMin dvOut)
    {a0 : Fin n → Canonical} (ha0 : ∀ k, normSq (a0 k) ≤ aBound)
    (hGap0 : excMin ≤ normSq ((integralTowerGapPoly T).eval a0))
    (loops : Fin m → CoeffLoop T a0 aBound excMin stepBound) :
    Action (buildTowerTable T hDeg hAB hExc a0 ha0 hGap0).count :=
  Action.generated fun g => loopBijection T hDeg hAB hExc hDv hStepLe ha0 hGap0 (loops g)

/-- Lift `Action.Projects` from generator-wise `Action.Related` on generated actions. -/
private theorem projects_of_generated {sourceCount targetCount m : Nat}
    {sGens : Fin m → Bijection sourceCount sourceCount}
    {tGens : Fin m → Bijection targetCount targetCount}
    {observe : Fin sourceCount → Fin targetCount}
    (hGen : ∀ g, Action.Related observe (sGens g) (tGens g)) :
    Action.Projects (Action.generated sGens) (Action.generated tGens) observe := by
  intro v hMem
  induction hMem with
  | identity => exact ⟨Bijection.identity targetCount, .identity, Action.related_identity observe⟩
  | generator g => exact ⟨tGens g, .generator g, hGen g⟩
  | reverse _ ih =>
      obtain ⟨t, ht, hRel⟩ := ih
      exact ⟨t.reverse, .reverse ht, hRel.reverse⟩
  | comp _ _ ihL ihR =>
      obtain ⟨tL, htL, hRelL⟩ := ihL
      obtain ⟨tR, htR, hRelR⟩ := ihR
      exact ⟨Bijection.comp tR tL, .comp htL htR, hRelL.comp hRelR⟩
  | same _ hSame ih =>
      obtain ⟨t, ht, hRel⟩ := ih
      exact ⟨t, ht, hRel.source_same hSame⟩

/-- Core topological theorem: the monodromy action of ANY `IntegralTower n h r` along ANY finite
family of gap-avoiding coefficient loops is solvable with derived length at most `h`! -/
theorem tower_monodromy_solvable {n : Nat} : {h r m : Nat} → (T : IntegralTower n h r) →
    (hDeg : AllDegGeTwo T) → {aBound excMin dvOut stepBound : Rational} →
    (hAB : 1 ≤ aBound) → (hExc : 0 < excMin) → (hDv : 0 < dvOut) →
    (hStepLe : stepBound ≤ stepReq T aBound excMin dvOut) →
    {a0 : Fin n → Canonical} → (ha0 : ∀ k, normSq (a0 k) ≤ aBound) →
    (hGap0 : excMin ≤ normSq ((integralTowerGapPoly T).eval a0)) →
    (loops : Fin m → CoeffLoop T a0 aBound excMin stepBound) →
    Action.Trivial (Bijection.derivedAt
      (towerMonodromyAction T hDeg hAB hExc hDv hStepLe ha0 hGap0 loops) h)
  | 0, 1, _, .nil, hDeg, _, _, _, _, hAB, hExc, _, _, _, ha0, hGap0, _ => by
      intro v _ idx
      apply Fin.ext
      have hC := buildTowerTable_nil_count hDeg hAB hExc _ ha0 hGap0
      have h0 : idx.val < 1 := Nat.lt_of_lt_of_eq idx.isLt hC
      have h1 : (v.forward idx).val < 1 := Nat.lt_of_lt_of_eq (v.forward idx).isLt hC
      omega0
  | j + 1, _, m, .snoc base d dPos rel, hDeg, aBound, excMin, dvOut, stepBound,
      hAB, hExc, hDv, hStepLe, a0, ha0, hGap0, loops => by
      let bMin := baseGapMin base rel aBound excMin
      have hBMinPos : 0 < bMin := baseGapMin_pos base rel hAB hExc
      have hGapBase0 : bMin ≤ normSq ((integralTowerGapPoly base).eval a0) :=
        stageGapBase hAB a0 ha0 hGap0
      let gap := stageRadGap base rel aBound excMin
      let radB := algElemBound base rel aBound
      let cap := towerMoveCap (.snoc base d dPos rel) aBound excMin
      let dvTop := min dvOut cap
      let rStep := min (newtonRadius d gap radB) (dvTop * dMin d gap / 16)
      let drad := min (gap / 4) (rStep / 8)
      let dvBase := min dvTop (drad / (2 * algElemLipV base rel aBound))
      have hGapPos : 0 < gap := stageRadGap_pos base rel hAB hExc
      have hCapPos : 0 < cap := towerMoveCap_pos (.snoc base d dPos rel) hDeg hAB hExc
      have hDvTopPos : 0 < dvTop := rat_lt_min hDv hCapPos
      have hd1 : 1 ≤ d := Nat.le_trans (by decide : 1 ≤ 2) hDeg.2
      have hRStepPos : 0 < rStep := rat_lt_min (newtonRadius_pos hDeg.2 hGapPos)
        (div_pos_direct (mul_pos_direct hDvTopPos (dMin_pos hd1 hGapPos)) (by decide +kernel))
      have hDradPos : 0 < drad := rat_lt_min (div_pos_direct hGapPos (by decide +kernel))
        (div_pos_direct hRStepPos (by decide +kernel))
      have hDvBasePos : 0 < dvBase := rat_lt_min hDvTopPos
        (div_pos_direct hDradPos
          (mul_pos_direct (by decide +kernel : (0 : Rational) < 2)
            (rat_pos_of_one_le (one_le_algElemLipV base rel aBound))))
      have hStepBLe : stepBound ≤ stepReq base aBound bMin dvBase :=
        hStepLe.trans (stepReq_snoc_le_base base d dPos rel aBound excMin dvOut)
      let proj := tableProj base d dPos rel hDeg hAB hExc a0 ha0 hGap0
      let srcAct := towerMonodromyAction (.snoc base d dPos rel) hDeg hAB hExc hDv hStepLe ha0 hGap0 loops
      let tgtAct := towerMonodromyAction base (allDegBase hDeg) hAB hBMinPos hDvBasePos hStepBLe ha0 hGapBase0
        (fun g => (loops g).toBase hAB)
      have hProj : Action.Projects srcAct tgtAct proj :=
        projects_of_generated fun g =>
          loopBijection_related_proj base d dPos rel hDeg hAB hExc hDv hDvBasePos hStepLe hStepBLe
            ha0 hGap0 (loops g)
      have ih := tower_monodromy_solvable base (allDegBase hDeg) hAB hBMinPos hDvBasePos hStepBLe ha0 hGapBase0
        (fun g => (loops g).toBase hAB)
      let tab := buildTowerTable (.snoc base d dPos rel) hDeg hAB hExc a0 ha0 hGap0
      let topVal : Fin tab.count → BallValue := fun s => tab.state s ⟨j, Nat.lt_succ_self j⟩
      have hInv : ∀ ⦃gamma : Bijection tab.count tab.count⦄, srcAct.contains gamma →
          (∀ x y, proj x = proj y → proj (gamma.forward x) = proj (gamma.forward y)) ∧
          (∀ x, IsZero (topVal x) ↔ IsZero (topVal (gamma.forward x))) ∧
          (∀ x y, proj x = proj y → ¬ IsZero (topVal x) →
            ApproxEq (mul (topVal (gamma.forward x)) (topVal y))
              (mul (topVal x) (topVal (gamma.forward y)))) := by
        intro gamma hMem
        change Action.GeneratedMember _ gamma at hMem
        induction hMem with
        | identity => exact ⟨fun _ _ h => h, fun _ => Iff.rfl, fun _ _ _ _ => approxEq_refl _⟩
        | generator g =>
            have hRel := loopBijection_related_proj base d dPos rel hDeg hAB hExc hDv hDvBasePos hStepLe hStepBLe
              ha0 hGap0 (loops g)
            obtain ⟨hZ, hR⟩ := loopBijection_ratio_and_zero base d dPos rel hDeg hAB hExc hDv hStepLe
              ha0 hGap0 (loops g)
            exact ⟨fun x y hxy => by dsimp only [proj]; rw [hRel x, hRel y]; exact congrArg _ hxy, hZ, hR⟩
        | @reverse g _ ihg =>
            obtain ⟨hF, hZ, hR⟩ := ihg
            have hFRev : ∀ x y, proj x = proj y → proj (g.backward x) = proj (g.backward y) := by
              intro x y hxy
              obtain ⟨t, _, hRel⟩ := hProj (by assumption)
              have hRelRev := hRel.reverse
              change proj (g.reverse.forward x) = proj (g.reverse.forward y)
              rw [hRelRev x, hRelRev y, hxy]
            have hZRev : ∀ x, IsZero (topVal x) ↔ IsZero (topVal (g.backward x)) := fun x => by
              have h := hZ (g.backward x)
              rw [g.forward_backward x] at h
              exact h.symm
            refine ⟨hFRev, hZRev, fun x y hxy hNzX => ?_⟩
            have hNzBack : ¬ IsZero (topVal (g.backward x)) := fun hz => hNzX ((hZRev x).mpr hz)
            have hRatio := hR (g.backward x) (g.backward y) (hFRev x y hxy) hNzBack
            rw [g.forward_backward x, g.forward_backward y] at hRatio
            exact approxEq_symm hRatio
        | @comp g1 g2 _ _ ih1 ih2 =>
            obtain ⟨hF1, hZ1, hR1⟩ := ih1
            obtain ⟨hF2, hZ2, hR2⟩ := ih2
            refine ⟨fun x y hxy => hF2 _ _ (hF1 x y hxy), fun x => (hZ1 x).trans (hZ2 _),
              fun x y hxy hNzX => ?_⟩
            have hNz1 : ¬ IsZero (topVal (g1.forward x)) := fun hz => hNzX ((hZ1 x).mpr hz)
            have r1 := hR1 x y hxy hNzX
            have r2 := hR2 (g1.forward x) (g1.forward y) (hF1 x y hxy) hNz1
            change ApproxEq (mul (topVal (g2.forward (g1.forward x))) (topVal y))
              (mul (topVal x) (topVal (g2.forward (g1.forward y))))
            apply ringEval.eqv_of_mul_cancel_left hNz1
            have s1 : ApproxEq (mul (topVal (g1.forward x)) (mul (topVal (g2.forward (g1.forward x))) (topVal y)))
                (mul (topVal (g2.forward (g1.forward x))) (mul (topVal (g1.forward x)) (topVal y))) :=
              approxEq_trans (approxEq_symm (BallValue.mul_assoc _ _ _))
                (approxEq_trans (BallValue.mul_congr (BallValue.mul_comm _ _) (approxEq_refl _))
                  (BallValue.mul_assoc _ _ _))
            have s2 : ApproxEq (mul (topVal (g2.forward (g1.forward x))) (mul (topVal (g1.forward x)) (topVal y)))
                (mul (topVal x) (mul (topVal (g2.forward (g1.forward x))) (topVal (g1.forward y)))) :=
              approxEq_trans (BallValue.mul_congr (approxEq_refl _) r1)
                (approxEq_trans (approxEq_symm (BallValue.mul_assoc _ _ _))
                  (approxEq_trans (BallValue.mul_congr (BallValue.mul_comm _ _) (approxEq_refl _))
                    (BallValue.mul_assoc _ _ _)))
            have s3 : ApproxEq (mul (topVal x) (mul (topVal (g2.forward (g1.forward x))) (topVal (g1.forward y))))
                (mul (topVal (g1.forward x)) (mul (topVal x) (topVal (g2.forward (g1.forward y))))) :=
              approxEq_trans (BallValue.mul_congr (approxEq_refl _) r2)
                (approxEq_trans (approxEq_symm (BallValue.mul_assoc _ _ _))
                  (approxEq_trans (BallValue.mul_congr (BallValue.mul_comm _ _) (approxEq_refl _))
                    (BallValue.mul_assoc _ _ _)))
            exact approxEq_trans s1 (approxEq_trans s2 s3)
        | @same g1 g2 _ hSame ih1 =>
            obtain ⟨hF1, hZ1, hR1⟩ := ih1
            exact ⟨fun x y hxy => by rw [← hSame x, ← hSame y]; exact hF1 x y hxy,
              fun x => by rw [← hSame x]; exact hZ1 x,
              fun x y hxy hNz => by rw [← hSame x, ← hSame y]; exact hR1 x y hxy hNz⟩
      have hKernel : Action.FiberKernelCommutes srcAct proj := by
        apply Action.FiberKernelCommutes.of_ratio_or_singleton srcAct proj mul ApproxEq topVal
          (fun h => approxEq_symm h) (fun h1 h2 => approxEq_trans h1 h2) BallValue.mul_comm
        intro sBase
        have hTopC0 := normSq_factor_right_ge (integralTowerGapPoly base)
          (lowestTermDecomp (charPoly (mulMat base rel)) (charPoly_terms_ne_nil _ basePoly_one_ne_zero)).coeff
          hAB a0 ha0 hGap0
        match decideAlgElemZeroOrGap base rel hAB (topCoeffMin_pos base hAB hExc) a0 ha0 hTopC0
            (fun i => tab.state sBase i.castSucc) (tab.valid sBase).1 with
        | PSum.inl hZRad =>
            apply Or.inl
            intro x hxProj
            apply tab.eq_of_approxEq
            intro i
            by_cases hi : i.val < j
            · have hEqI : (⟨i.val, hi⟩ : Fin j).castSucc = i := Fin.ext rfl
              rw [← hEqI]
              exact approxEq_trans (tableProj_spec base d dPos rel hDeg hAB hExc a0 ha0 hGap0 x ⟨i.val, hi⟩)
                (by
                  dsimp only [proj] at hxProj
                  rw [hxProj]
                  exact approxEq_symm (tableProj_spec base d dPos rel hDeg hAB hExc a0 ha0 hGap0 sBase ⟨i.val, hi⟩))
            · have hEqI : (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)) = i :=
                Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt hi) (Nat.le_of_lt_succ i.isLt))
              rw [← hEqI]
              have hSameInit : ∀ k : Fin j, ApproxEq (tab.state x k.castSucc) (tab.state sBase k.castSucc) := fun k =>
                approxEq_trans (tableProj_spec base d dPos rel hDeg hAB hExc a0 ha0 hGap0 x k)
                  (by
                    dsimp only [proj] at hxProj
                    rw [hxProj]
                    exact approxEq_symm (tableProj_spec base d dPos rel hDeg hAB hExc a0 ha0 hGap0 sBase k))
              have hZx : IsZero (tab.state x ⟨j, Nat.lt_succ_self j⟩) :=
                ringEval.isZero_of_pow_zero
                  (approxEq_trans (tab.valid x).2
                    (approxEq_trans (evalAlg_congr_v ringEval base a0 hSameInit rel) hZRad))
              have hZb : IsZero (tab.state sBase ⟨j, Nat.lt_succ_self j⟩) :=
                ringEval.isZero_of_pow_zero (approxEq_trans (tab.valid sBase).2 hZRad)
              exact approxEq_trans hZx (approxEq_symm hZb)
        | PSum.inr hGeRad =>
            apply Or.inr
            have hNzBase : ¬ IsZero (topVal sBase) := fun hZ => by
              have hPowZ : IsZero (evalAlg ringEval base a0 (fun i => tab.state sBase i.castSucc) rel) := by
                have hEq : d = (d - 1) + 1 := (Nat.sub_add_cancel hd1).symm
                have hP0 : IsZero (pow (topVal sBase) d) := by
                  rw [hEq]
                  exact approxEq_trans (BallValue.mul_congr (approxEq_refl _) hZ) (ringEval.mul_zero _)
                exact approxEq_trans (approxEq_symm (tab.valid sBase).2) hP0
              exact not_isZero_of_normSqGe hGapPos hGeRad hPowZ
            refine ⟨fun hMul => ringEval.eqv_of_mul_cancel_right hNzBase hMul, ?_, ?_⟩
            · intro x y hxProj hyProj hTopEq
              apply tab.eq_of_approxEq
              intro i
              by_cases hi : i.val < j
              · have hEqI : (⟨i.val, hi⟩ : Fin j).castSucc = i := Fin.ext rfl
                rw [← hEqI]
                exact approxEq_trans (tableProj_spec base d dPos rel hDeg hAB hExc a0 ha0 hGap0 x ⟨i.val, hi⟩)
                  (by
                    dsimp only [proj] at hxProj hyProj
                    rw [hxProj, ← hyProj]
                    exact approxEq_symm (tableProj_spec base d dPos rel hDeg hAB hExc a0 ha0 hGap0 y ⟨i.val, hi⟩))
              · have hEqI : (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)) = i :=
                  Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt hi) (Nat.le_of_lt_succ i.isLt))
                rw [← hEqI]; exact hTopEq
            · intro gamma hMem _ x y hxProj hyProj
              have hSameBaseX : ∀ k : Fin j, ApproxEq (tab.state x k.castSucc) (tab.state sBase k.castSucc) := fun k =>
                approxEq_trans (tableProj_spec base d dPos rel hDeg hAB hExc a0 ha0 hGap0 x k)
                  (by
                    dsimp only [proj] at hxProj
                    rw [hxProj]
                    exact approxEq_symm (tableProj_spec base d dPos rel hDeg hAB hExc a0 ha0 hGap0 sBase k))
              have hNzX : ¬ IsZero (topVal x) := fun hZ => by
                have hEq : d = (d - 1) + 1 := (Nat.sub_add_cancel hd1).symm
                have hP0 : IsZero (pow (topVal x) d) := by
                  rw [hEq]
                  exact approxEq_trans (BallValue.mul_congr (approxEq_refl _) hZ) (ringEval.mul_zero _)
                have hRadZ : IsZero (evalAlg ringEval base a0 (fun i => tab.state sBase i.castSucc) rel) :=
                  approxEq_trans (approxEq_symm (evalAlg_congr_v ringEval base a0 hSameBaseX rel))
                    (approxEq_trans (approxEq_symm (tab.valid x).2) hP0)
                exact not_isZero_of_normSqGe hGapPos hGeRad hRadZ
              exact (hInv hMem).2.2 x y (hxProj.trans hyProj.symm) hNzX
      exact Action.Projects.trivial_derivedAt_succ hProj hKernel j ih

end Purelib.Algebra.Radical.Continuation
