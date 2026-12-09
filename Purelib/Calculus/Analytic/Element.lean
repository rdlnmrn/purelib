module

import Purelib.Algebra.FiniteSum.Prefix
public import Purelib.Calculus.Analytic.ComplexVal
public import Purelib.Calculus.Analytic.Majorant
public import Purelib.Calculus.Analytic.RatElement
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Field
public import Purelib.Data.Gaussian.Norm.Basic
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
# Certified Weierstrass analytic function elements

Defines `AnalyticElement` on a rational disk `D(c, R)` via a coefficient
sequence `Nat → ComplexVal` and an explicit rational Cauchy majorant `M ≥ 0`
certifying `NormLe (coeff k) (M / R ^ k)`. Provides purely rational geometric
tail cutoffs, finite-request evaluation `eval`, exact constructors (`const`,
`ofPoly`, `geometric`, `sqrtOnePlus`, `sqrtAt`), and algebraic/differential
closure (`add`, `neg`, `sub`, `scale`, `mul`, `deriv`, `antideriv`, `inv`).
-/

namespace Purelib.Calculus.Analytic

open Purelib.Algebra
open Purelib.Algebra.FiniteSum
open Purelib.Calculus.Analytic.ComplexVal
open Purelib.Calculus.Analytic.Majorant
open Purelib.Data.Gaussian.Basic (Canonical ext)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg normSq_zero)
open Purelib.Data.Gaussian.Norm.SharpTriangle
  (normSq_inv_le_sq normSq_pow_le_sq normSq_mul_le_sq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct natCast_le_direct)
open Purelib.Data.Rat.Fraction.Field
  (div_mul_cancel_of_ne mul_right_cancel_of_ne zero_div_direct div_eq_mul_inv_direct)
open Purelib.Data.Rat.Fraction.Order

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

public section

set_option genInjectivity false in
/-- A certified Weierstrass analytic function element on the rational disk `D(center, radius)`,
carrying coefficients `coeff k : ComplexVal` and an explicit rational Cauchy majorant `majorant`. -/
structure AnalyticElement where
  /-- Rational Gaussian center `c ∈ ℚ(i)`. -/
  center : Canonical
  /-- Positive rational radius of convergence `R > 0`. -/
  radius : Rational
  /-- Proof that `radius > 0`. -/
  radius_pos : 0 < radius
  /-- Nonnegative rational Cauchy majorant `M ≥ 0`. -/
  majorant : Rational
  /-- Proof that `majorant ≥ 0`. -/
  majorant_nonneg : 0 ≤ majorant
  /-- Power-series coefficient sequence `a_k`. -/
  coeff : Nat → ComplexVal
  /-- Cauchy majorant bound `|a_k| ≤ M / R^k` for every `k : Nat`. -/
  coeff_bound : ∀ k : Nat, NormLe (coeff k) (majorant / radius ^ k)

namespace AnalyticElement

-- ============================================================================
-- Purely rational geometric decay and ceiling helpers (zero log / recursion)
-- ============================================================================

private theorem rat_add_nonneg {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := Arithmetic.add_le_add_direct ha hb
  rwa [_root_.add_zero] at h

private theorem div_one_eq (a : Rational) : a / 1 = a := by
  have h := div_mul_cancel_of_ne a 1 (by decide +kernel)
  rwa [_root_.mul_one] at h

-- ============================================================================
-- Coefficient equivalence, partial sums, and finite-request evaluation `eval`
-- ============================================================================

/-- Coefficientwise equivalence of two `AnalyticElement`s with the same center. -/
@[expose] def CoeffEqv (E1 E2 : AnalyticElement) : Prop :=
  E1.center = E2.center ∧ ∀ k : Nat, Eqv (E1.coeff k) (E2.coeff k)

/-- Reflexivity of `CoeffEqv`. -/
theorem coeffEqv_refl (E : AnalyticElement) : CoeffEqv E E :=
  ⟨rfl, fun _ => eqv_refl _⟩

/-- Symmetry of `CoeffEqv`. -/
theorem coeffEqv_symm {E1 E2 : AnalyticElement} (h : CoeffEqv E1 E2) : CoeffEqv E2 E1 :=
  ⟨h.1.symm, fun k => eqv_symm (h.2 k)⟩

/-- Transitivity of `CoeffEqv`. -/
theorem coeffEqv_trans {E1 E2 E3 : AnalyticElement} (h12 : CoeffEqv E1 E2) (h23 : CoeffEqv E2 E3) :
    CoeffEqv E1 E3 :=
  ⟨h12.1.trans h23.1, fun k => eqv_trans (h12.2 k) (h23.2 k)⟩

/-- All coefficients of an `AnalyticElement` are equivalent to zero. -/
@[expose] def AllZero (E : AnalyticElement) : Prop :=
  ∀ k : Nat, Eqv (E.coeff k) zero

/-- Finite `n`-term partial sum `∑_{k < n} a_k (z - c)^k` of an analytic element. -/
@[expose] def partialSum (E : AnalyticElement) (z : ComplexVal) (n : Nat) : ComplexVal :=
  prefixSum (fun k => mul (E.coeff k) (pow (sub z (ofGaussian E.center)) k)) n

private theorem term_normLe (E : AnalyticElement) (z : ComplexVal) {ρ : Rational}
    (hBound : NormLe (sub z (ofGaussian E.center)) ρ) (k : Nat) :
    NormLe (mul (E.coeff k) (pow (sub z (ofGaussian E.center)) k))
      (E.majorant * (ρ / E.radius) ^ k) := by
  have h := normLe_mul (E.coeff_bound k) (normLe_pow hBound k)
  have hEq : E.majorant / E.radius ^ k * ρ ^ k = E.majorant * (ρ / E.radius) ^ k := by
    have hRkPos : 0 < E.radius ^ k := Arithmetic.pow_pos_direct E.radius_pos k
    apply mul_right_cancel_of_ne hRkPos.ne'
    have hPowDiv : ∀ n : Nat, (ρ / E.radius) ^ n * E.radius ^ n = ρ ^ n := fun n => by
      induction n with
      | zero => rw [pow_zero, pow_zero, pow_zero, _root_.mul_one]
      | succ m ih =>
          rw [pow_succ, pow_succ, pow_succ]
          calc (ρ / E.radius) ^ m * (ρ / E.radius) * (E.radius ^ m * E.radius)
              = ((ρ / E.radius) ^ m * E.radius ^ m) * (ρ / E.radius * E.radius) := by ring1
            _ = ρ ^ m * ρ := by rw [ih, div_mul_cancel_of_ne ρ E.radius E.radius_pos.ne']
    calc E.majorant / E.radius ^ k * ρ ^ k * E.radius ^ k
        = (E.majorant / E.radius ^ k * E.radius ^ k) * ρ ^ k := by ring1
      _ = E.majorant * ρ ^ k := by rw [div_mul_cancel_of_ne E.majorant (E.radius ^ k) hRkPos.ne']
      _ = E.majorant * ((ρ / E.radius) ^ k * E.radius ^ k) := by rw [hPowDiv k]
      _ = E.majorant * (ρ / E.radius) ^ k * E.radius ^ k := by ring1
  rwa [hEq] at h

/-- Explicit tail bound on differences of partial sums: for `m ≤ n`,
`|partialSum E z n - partialSum E z m| ≤ M * (ρ / R)^m / (1 - ρ / R)`. -/
theorem partialSum_sub_normLe (E : AnalyticElement) (z : ComplexVal) {ρ : Rational}
    (hρ0 : 0 ≤ ρ) (hρLt : ρ < E.radius)
    (hBound : NormLe (sub z (ofGaussian E.center)) ρ) {m n : Nat} (hmn : m ≤ n) :
    NormLe (sub (partialSum E z n) (partialSum E z m))
      (E.majorant * (ρ / E.radius) ^ m / (1 - ρ / E.radius)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  set f := fun j => mul (E.coeff j) (pow (sub z (ofGaussian E.center)) j)
  have hDiff : Eqv (prefixSum (fun i => f (m + i)) k) (sub (partialSum E z (m + k)) (partialSum E z m)) :=
    eqv_symm (prefixSum_sub_append f m k)
  have hSum := normLe_prefixSum (fun i => f (m + i))
    (fun i => E.majorant * (ρ / E.radius) ^ (m + i)) k
    (fun i _ => term_normLe E z hBound (m + i))
  have hFactor : Prefix.coordinateSum (fun i => E.majorant * (ρ / E.radius) ^ (m + i)) k =
      E.majorant * Prefix.coordinateSum (fun i => (ρ / E.radius) ^ (m + i)) k :=
    (Prefix.coordinateSum_scale_left E.majorant (fun i => (ρ / E.radius) ^ (m + i)) k).symm
  rw [hFactor] at hSum
  have hq0 : 0 ≤ ρ / E.radius := Field.div_nonneg_direct hρ0 E.radius_pos.le
  have hq1 : ρ / E.radius < 1 := by
    apply (Field.div_lt_iff_pos E.radius_pos).mpr
    rwa [_root_.one_mul]
  have hGeo := geom_tail_sum_le hq0 hq1 m k
  have hMul := Arithmetic.mul_le_mul_of_nonneg_left_direct hGeo E.majorant_nonneg
  have hEq : E.majorant * ((ρ / E.radius) ^ m / (1 - ρ / E.radius)) =
      E.majorant * (ρ / E.radius) ^ m / (1 - ρ / E.radius) := by
    have h1q : 0 < 1 - ρ / E.radius := Arithmetic.sub_pos_direct hq1
    apply mul_right_cancel_of_ne h1q.ne'
    rw [div_mul_cancel_of_ne (E.majorant * (ρ / E.radius) ^ m) (1 - ρ / E.radius) h1q.ne']
    calc E.majorant * ((ρ / E.radius) ^ m / (1 - ρ / E.radius)) * (1 - ρ / E.radius)
        = E.majorant * ((ρ / E.radius) ^ m / (1 - ρ / E.radius) * (1 - ρ / E.radius)) := by ring1
      _ = E.majorant * (ρ / E.radius) ^ m := by
          rw [div_mul_cancel_of_ne ((ρ / E.radius) ^ m) (1 - ρ / E.radius) h1q.ne']
  rw [hEq] at hMul
  exact normLe_of_eqv hDiff (normLe_mono hSum hMul)

/-- Explicit rational cutoff degree for evaluating `E` on `D(c, ρ)` to tolerance `eps`. -/
def evalCutoff (E : AnalyticElement) (ρ eps : Rational) : Nat :=
  geomCutoff (ρ / E.radius) (E.majorant / (1 - ρ / E.radius)) eps

private theorem eval_cauchy (E : AnalyticElement) (z : ComplexVal) {ρ : Rational}
    (hρ0 : 0 ≤ ρ) (hρLt : ρ < E.radius)
    (hBound : NormLe (sub z (ofGaussian E.center)) ρ)
    (eps : Rational) (hEps : 0 < eps) (m n : Nat)
    (hm : evalCutoff E ρ eps ≤ m) (hn : evalCutoff E ρ eps ≤ n) :
    NormLe (sub (partialSum E z m) (partialSum E z n)) eps := by
  have hq0 : 0 ≤ ρ / E.radius := Field.div_nonneg_direct hρ0 E.radius_pos.le
  have hq1 : ρ / E.radius < 1 := by
    apply (Field.div_lt_iff_pos E.radius_pos).mpr
    rwa [_root_.one_mul]
  have h1qPos : 0 < 1 - ρ / E.radius := Arithmetic.sub_pos_direct hq1
  have hC : 0 ≤ E.majorant / (1 - ρ / E.radius) := Field.div_nonneg_direct E.majorant_nonneg h1qPos.le
  have hTailLe : ∀ k : Nat, evalCutoff E ρ eps ≤ k →
      E.majorant * (ρ / E.radius) ^ k / (1 - ρ / E.radius) ≤ eps := by
    intro k hk
    have hPow := pow_antitone_of_le_one hq0 hq1.le hk
    have hSpec := geomCutoff_spec (C := E.majorant / (1 - ρ / E.radius)) hq0 hq1 hEps
    rw [mul_div_assoc_rat E.majorant ((ρ / E.radius) ^ k) (1 - ρ / E.radius) h1qPos.ne']
    exact Basic.le_trans _ _ _ (Arithmetic.mul_le_mul_of_nonneg_left_direct hPow hC) hSpec
  rcases Nat.le_total n m with hnm | hmn
  · exact normLe_mono (partialSum_sub_normLe E z hρ0 hρLt hBound hnm) (hTailLe n hn)
  · exact normLe_sub_symm (normLe_mono (partialSum_sub_normLe E z hρ0 hρLt hBound hmn) (hTailLe m hm))

/-- Constructive finite-request evaluation of an `AnalyticElement` at any `z : ComplexVal`
with certified rational distance `|z - c| ≤ ρ < R`. -/
def eval (E : AnalyticElement) (z : ComplexVal) (ρ : Rational)
    (hρ0 : 0 ≤ ρ) (hρLt : ρ < E.radius)
    (hBound : NormLe (sub z (ofGaussian E.center)) ρ) : ComplexVal :=
  ofCauchySeq (partialSum E z) (fun eps _ => evalCutoff E ρ eps)
    (eval_cauchy E z hρ0 hρLt hBound)

/-- Convenience evaluation of an `AnalyticElement` at an exact Gaussian rational `z ∈ ℚ(i)`. -/
def evalG (E : AnalyticElement) (z : Canonical) (ρ : Rational)
    (hρ0 : 0 ≤ ρ) (hρLt : ρ < E.radius)
    (hBound : normSq (z - E.center) ≤ ρ ^ 2) : ComplexVal :=
  eval E (ofGaussian z) ρ hρ0 hρLt
    (normLe_of_eqv (ofGaussian_sub z E.center) ((normLe_ofGaussian_iff (z - E.center) hρ0).mpr hBound))

/-- `evalG` unfolds to `eval` at `ofGaussian z`. -/
theorem evalG_eq_eval (E : AnalyticElement) (z : Canonical) (ρ : Rational)
    (hρ0 : 0 ≤ ρ) (hρLt : ρ < E.radius)
    (hBound : normSq (z - E.center) ≤ ρ ^ 2) :
    evalG E z ρ hρ0 hρLt hBound =
      eval E (ofGaussian z) ρ hρ0 hρLt
        (normLe_of_eqv (ofGaussian_sub z E.center)
          ((normLe_ofGaussian_iff (z - E.center) hρ0).mpr hBound)) := by rfl

/-- Exact truncation tail bound for `eval`:
`|eval E z - partialSum E z N| ≤ M * (ρ / R)^N / (1 - ρ / R)`. -/
theorem eval_tail_bound (E : AnalyticElement) (z : ComplexVal) (ρ : Rational)
    (hρ0 : 0 ≤ ρ) (hρLt : ρ < E.radius)
    (hBound : NormLe (sub z (ofGaussian E.center)) ρ) (N : Nat) :
    NormLe (sub (eval E z ρ hρ0 hρLt hBound) (partialSum E z N))
      (E.majorant * (ρ / E.radius) ^ N / (1 - ρ / E.radius)) := by
  have hq0 : 0 ≤ ρ / E.radius := Field.div_nonneg_direct hρ0 E.radius_pos.le
  have hq1 : ρ / E.radius < 1 := by
    apply (Field.div_lt_iff_pos E.radius_pos).mpr; rwa [_root_.one_mul]
  have hNonneg : 0 ≤ E.majorant * (ρ / E.radius) ^ N / (1 - ρ / E.radius) :=
    Field.div_nonneg_direct
      (Arithmetic.mul_nonneg_direct E.majorant_nonneg (Arithmetic.pow_nonneg_direct hq0 N))
      (Arithmetic.sub_pos_direct hq1).le
  exact ofCauchySeq_tail_bound (N := N) hNonneg
    (fun n hn => partialSum_sub_normLe E z hρ0 hρLt hBound hn)

/-- For any `N ≥ E.evalCutoff ρ eps`, the truncation tail `|eval E z - partialSum E z N|`
is at most `eps`. -/
theorem eval_tail_le_eps (E : AnalyticElement) (z : ComplexVal) (ρ : Rational)
    (hρ0 : 0 ≤ ρ) (hρLt : ρ < E.radius) (hb : NormLe (ComplexVal.sub z (ofGaussian E.center)) ρ)
    (eps : Rational) (hEps : 0 < eps) (N : Nat) (hN : E.evalCutoff ρ eps ≤ N) :
    NormLe (ComplexVal.sub (eval E z ρ hρ0 hρLt hb) (partialSum E z N)) eps := by
  have hTail := eval_tail_bound E z ρ hρ0 hρLt hb N
  have hq0 : 0 ≤ ρ / E.radius := Field.div_nonneg_direct hρ0 E.radius_pos.le
  have hq1 : ρ / E.radius < 1 := by
    apply (Field.div_lt_iff_pos E.radius_pos).mpr
    rwa [_root_.one_mul]
  have h1q : 0 < 1 - ρ / E.radius := Arithmetic.sub_pos_direct hq1
  rw [mul_div_assoc_rat E.majorant ((ρ / E.radius) ^ N) (1 - ρ / E.radius) h1q.ne'] at hTail
  have hC : 0 ≤ E.majorant / (1 - ρ / E.radius) :=
    Field.div_nonneg_direct E.majorant_nonneg h1q.le
  exact normLe_mono hTail (Basic.le_trans _ _ _
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (pow_antitone_of_le_one hq0 hq1.le hN) hC)
    (geomCutoff_spec hq0 hq1 hEps))

/-- Uniform modulus bound on `eval` over `D(c, ρ)`: `|eval E z| ≤ M / (1 - ρ / R)`. -/
theorem eval_normLe (E : AnalyticElement) (z : ComplexVal) (ρ : Rational)
    (hρ0 : 0 ≤ ρ) (hρLt : ρ < E.radius)
    (hBound : NormLe (sub z (ofGaussian E.center)) ρ) :
    NormLe (eval E z ρ hρ0 hρLt hBound) (E.majorant / (1 - ρ / E.radius)) := by
  have h0 := eval_tail_bound E z ρ hρ0 hρLt hBound 0
  rw [pow_zero, _root_.mul_one] at h0
  have hEqv : Eqv (sub (eval E z ρ hρ0 hρLt hBound) zero) (eval E z ρ hρ0 hρLt hBound) :=
    eqv_trans (sub_eqv_add_neg _ zero)
      (eqv_trans (add_congr (eqv_refl _) (eqv_symm (ofGaussian_neg 0))) (add_zero _))
  exact normLe_of_eqv hEqv h0

/-- Evaluation at the center `c` equals the constant term `E.coeff 0`. -/
theorem eval_center (E : AnalyticElement) :
    Eqv (eval E (ofGaussian E.center) 0 (Basic.le_refl 0) E.radius_pos
      (normLe_of_eqv (ofGaussian_sub E.center E.center)
        ((normLe_ofGaussian_iff (E.center - E.center) (Basic.le_refl 0)).mpr (by
          have h0 : E.center - E.center = 0 := by ring1
          rw [h0, normSq_zero]; decide +kernel)))) (E.coeff 0) := by
  have hTail := eval_tail_bound E (ofGaussian E.center) 0 (Basic.le_refl 0) E.radius_pos
    (normLe_of_eqv (ofGaussian_sub E.center E.center)
      ((normLe_ofGaussian_iff (E.center - E.center) (Basic.le_refl 0)).mpr (by
        have h0 : E.center - E.center = 0 := by ring1
        rw [h0, normSq_zero]; decide +kernel))) 1
  have hZeroR : E.majorant * (0 / E.radius) ^ 1 / (1 - 0 / E.radius) = 0 := by
    rw [zero_div_direct, pow_one]
    have h1 : E.majorant * 0 = 0 := by ring1
    rw [h1, zero_div_direct]
  rw [hZeroR] at hTail
  have hP1 : Eqv (partialSum E (ofGaussian E.center) 1) (E.coeff 0) := by
    change Eqv (add zero (mul (E.coeff 0) one)) (E.coeff 0)
    exact eqv_trans (zero_add _) (mul_one _)
  exact eqv_trans ((eqv_iff_normLe_sub_zero _ _).mpr hTail) hP1

/-- Evaluation respects `Eqv` on the evaluation point AND is independent of the chosen radius `ρ`. -/
theorem eval_congr_point (E : AnalyticElement) {z1 z2 : ComplexVal}
    {ρ1 ρ2 : Rational} (h10 : 0 ≤ ρ1) (h1Lt : ρ1 < E.radius)
    (hb1 : NormLe (sub z1 (ofGaussian E.center)) ρ1)
    (h20 : 0 ≤ ρ2) (h2Lt : ρ2 < E.radius)
    (hb2 : NormLe (sub z2 (ofGaussian E.center)) ρ2)
    (hz : Eqv z1 z2) :
    Eqv (eval E z1 ρ1 h10 h1Lt hb1) (eval E z2 ρ2 h20 h2Lt hb2) :=
  ofCauchySeq_congr (fun n => prefixSum_congr
    (fun k => mul_congr (eqv_refl _) (pow_congr (sub_congr hz (eqv_refl _)) k)) n)

/-- Evaluation respects coefficientwise equivalence `CoeffEqv`. -/
theorem eval_congr_coeff {E1 E2 : AnalyticElement} (hEq : CoeffEqv E1 E2)
    (z : ComplexVal) {ρ1 ρ2 : Rational}
    (h10 : 0 ≤ ρ1) (h1Lt : ρ1 < E1.radius) (hb1 : NormLe (sub z (ofGaussian E1.center)) ρ1)
    (h20 : 0 ≤ ρ2) (h2Lt : ρ2 < E2.radius) (hb2 : NormLe (sub z (ofGaussian E2.center)) ρ2) :
    Eqv (eval E1 z ρ1 h10 h1Lt hb1) (eval E2 z ρ2 h20 h2Lt hb2) :=
  ofCauchySeq_congr (fun n => prefixSum_congr (fun k => by
    rw [hEq.1]
    exact mul_congr (hEq.2 k) (eqv_refl _)) n)

/-- Transport a strict radius upper bound across a radius equality. -/
theorem castLt {ρ r1 r2 : Rational} (h : ρ < r1) (heq : r1 = r2) : ρ < r2 :=
  heq ▸ h

/-- Transport a disk-membership norm bound across a center equality. -/
theorem castCenter {z : ComplexVal} {c1 c2 : Canonical} {ρ : Rational}
    (hb : NormLe (ComplexVal.sub z (ofGaussian c1)) ρ) (heq : c1 = c2) :
    NormLe (ComplexVal.sub z (ofGaussian c2)) ρ :=
  heq ▸ hb

/-- Transport a `NormGe (sub z (ofGaussian c1)) d` bound along an equality of centers `c1 = c2`. -/
theorem castCenterGe {z : ComplexVal} {c1 c2 : Canonical} {d : Rational}
    (h : NormGe (ComplexVal.sub z (ofGaussian c1)) d) (heq : c1 = c2) :
    NormGe (ComplexVal.sub z (ofGaussian c2)) d :=
  heq ▸ h

-- ============================================================================
-- Exact constructors (`const`, `zeroElem`, `coordElem`, `ofPoly`, `geometric`, `sqrtOnePlus`, `sqrtAt`)
-- ============================================================================

/-- Restrict an `AnalyticElement` to a smaller positive radius `R' ≤ R` with the same coefficients. -/
def restrict (E : AnalyticElement) (R' : Rational) (hR'0 : 0 < R') (hR'Le : R' ≤ E.radius) :
    AnalyticElement where
  center := E.center
  radius := R'
  radius_pos := hR'0
  majorant := E.majorant
  majorant_nonneg := E.majorant_nonneg
  coeff := E.coeff
  coeff_bound k := by
    apply normLe_mono (E.coeff_bound k)
    exact Field.div_le_div_of_nonneg_left_direct E.majorant_nonneg (Arithmetic.pow_pos_direct hR'0 k)
      (Arithmetic.pow_le_pow_direct hR'0.le hR'Le k)

/-- Center of `restrict`. -/
@[simp] theorem restrict_center (E : AnalyticElement) (R' : Rational) (hR'0 : 0 < R') (hR'Le : R' ≤ E.radius) :
    (restrict E R' hR'0 hR'Le).center = E.center := by rfl

/-- Radius of `restrict`. -/
@[simp] theorem restrict_radius (E : AnalyticElement) (R' : Rational) (hR'0 : 0 < R') (hR'Le : R' ≤ E.radius) :
    (restrict E R' hR'0 hR'Le).radius = R' := by rfl

/-- Coefficients of `restrict`. -/
@[simp] theorem restrict_coeff (E : AnalyticElement) (R' : Rational) (hR'0 : 0 < R') (hR'Le : R' ≤ E.radius)
    (k : Nat) : (restrict E R' hR'0 hR'Le).coeff k = E.coeff k := by rfl

/-- Constant analytic element with value `v` and upper bound `M`. -/
def const (c : Canonical) (R : Rational) (hR : 0 < R)
    (v : ComplexVal) (M : Rational) (hM : NormLe v M) : AnalyticElement where
  center := c
  radius := R
  radius_pos := hR
  majorant := M
  majorant_nonneg := hM.1
  coeff
    | 0 => v
    | _ + 1 => zero
  coeff_bound
    | 0 => by rw [pow_zero, div_one_eq]; exact hM
    | k + 1 =>
        normLe_mono normLe_zero (Field.div_nonneg_direct hM.1 (Arithmetic.pow_pos_direct hR (k + 1)).le)

/-- Center of `const`. -/
@[simp] theorem const_center (c : Canonical) (R : Rational) (hR : 0 < R)
    (v : ComplexVal) (M : Rational) (hM : NormLe v M) :
    (const c R hR v M hM).center = c := by rfl

/-- Radius of `const`. -/
@[simp] theorem const_radius (c : Canonical) (R : Rational) (hR : 0 < R)
    (v : ComplexVal) (M : Rational) (hM : NormLe v M) :
    (const c R hR v M hM).radius = R := by rfl

/-- Majorant of `const`. -/
@[simp] theorem const_majorant (c : Canonical) (R : Rational) (hR : 0 < R)
    (v : ComplexVal) (M : Rational) (hM : NormLe v M) :
    (const c R hR v M hM).majorant = M := by rfl

/-- Zero-th coefficient of `const`. -/
@[simp] theorem const_coeff_zero (c : Canonical) (R : Rational) (hR : 0 < R)
    (v : ComplexVal) (M : Rational) (hM : NormLe v M) :
    (const c R hR v M hM).coeff 0 = v := by rfl

/-- Higher coefficients of `const` vanish. -/
@[simp] theorem const_coeff_succ (c : Canonical) (R : Rational) (hR : 0 < R)
    (v : ComplexVal) (M : Rational) (hM : NormLe v M) (k : Nat) :
    (const c R hR v M hM).coeff (k + 1) = zero := by rfl

/-- Evaluating `const` at any point in `D(c, R)` returns `v`. -/
theorem eval_const (c : Canonical) (R : Rational) (hR : 0 < R)
    (v : ComplexVal) (M : Rational) (hM : NormLe v M)
    (z : ComplexVal) (ρ : Rational) (hρ0 : 0 ≤ ρ) (hρLt : ρ < R)
    (hb : NormLe (ComplexVal.sub z (ofGaussian c)) ρ) :
    Eqv (eval (const c R hR v M hM) z ρ hρ0
          (castLt hρLt (const_radius c R hR v M hM).symm)
          (castCenter hb (const_center c R hR v M hM).symm)) v := by
  apply ofCauchySeq_eqv_of_tail
  intro eps hEps
  refine ⟨1, ?_⟩
  intro n hn
  have hEq : Eqv (partialSum (const c R hR v M hM) z n) v := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hSplit := prefixSum_append
      (fun k => ComplexVal.mul ((const c R hR v M hM).coeff k) (pow (ComplexVal.sub z (ofGaussian c)) k)) 1 m
    have hHead : Eqv (prefixSum
        (fun k => ComplexVal.mul ((const c R hR v M hM).coeff k) (pow (ComplexVal.sub z (ofGaussian c)) k)) 1) v :=
      eqv_trans (zero_add _) (mul_one v)
    have hTail : Eqv (prefixSum
        (fun i => ComplexVal.mul ((const c R hR v M hM).coeff (1 + i))
          (pow (ComplexVal.sub z (ofGaussian c)) (1 + i))) m) zero :=
      prefixSum_eqv_zero _ m (fun i _ => by
        rw [show 1 + i = i + 1 by omega0]; exact zero_mul _)
    exact eqv_trans hSplit (eqv_trans (add_congr hHead hTail) (add_zero v))
  have hSub0 : NormLe (ComplexVal.sub (partialSum (const c R hR v M hM) z n) v) 0 :=
    (eqv_iff_normLe_sub_zero _ _).mp hEq
  exact normLe_mono hSub0 hEps.le

/-- Zero analytic element on `D(c, R)`. -/
def zeroElem (c : Canonical) (R : Rational) (hR : 0 < R) : AnalyticElement :=
  const c R hR zero 0 normLe_zero

/-- Center of `zeroElem`. -/
@[simp] theorem zeroElem_center (c : Canonical) (R : Rational) (hR : 0 < R) :
    (zeroElem c R hR).center = c := by rfl

/-- Radius of `zeroElem`. -/
@[simp] theorem zeroElem_radius (c : Canonical) (R : Rational) (hR : 0 < R) :
    (zeroElem c R hR).radius = R := by rfl

/-- Coordinate analytic element `z = c + (z - c)` on `D(c, R)`. -/
def coordElem (c : Canonical) (R : Rational) (hR : 0 < R) : AnalyticElement where
  center := c
  radius := R
  radius_pos := hR
  majorant := (1 + normSq c) + R
  majorant_nonneg := rat_add_nonneg (rat_add_nonneg (by decide +kernel) (normSq_nonneg c)) hR.le
  coeff
    | 0 => ofGaussian c
    | 1 => one
    | _ + 2 => zero
  coeff_bound
    | 0 => by
        rw [pow_zero, div_one_eq]
        apply normLe_mono ((normLe_ofGaussian_iff c
          (rat_add_nonneg (by decide +kernel : (0 : Rational) ≤ 1) (normSq_nonneg c))).mpr ?_)
        · have h := Arithmetic.add_le_add_direct (Basic.le_refl (1 + normSq c)) hR.le
          rwa [_root_.add_zero] at h
        · have hDiff : (1 + normSq c) ^ 2 - normSq c = 1 + normSq c + normSq c * normSq c := by ring1
          exact Arithmetic.le_of_sub_nonneg_direct (hDiff.symm ▸
            rat_add_nonneg (rat_add_nonneg (by decide +kernel : (0 : Rational) ≤ 1) (normSq_nonneg c))
              (Arithmetic.mul_nonneg_direct (normSq_nonneg c) (normSq_nonneg c)))
    | 1 => by
        rw [pow_one]
        apply normLe_mono normLe_one
        apply (Field.le_div_iff_pos hR).mpr
        rw [_root_.one_mul]
        have h := Arithmetic.add_le_add_direct
          (rat_add_nonneg (by decide +kernel : (0 : Rational) ≤ 1) (normSq_nonneg c)) (Basic.le_refl R)
        rwa [_root_.zero_add] at h
    | k + 2 =>
        normLe_mono normLe_zero (Field.div_nonneg_direct
          (rat_add_nonneg (rat_add_nonneg (by decide +kernel : (0 : Rational) ≤ 1) (normSq_nonneg c)) hR.le)
          (Arithmetic.pow_pos_direct hR (k + 2)).le)

/-- Center of `coordElem`. -/
@[simp] theorem coordElem_center (c : Canonical) (R : Rational) (hR : 0 < R) :
    (coordElem c R hR).center = c := by rfl

/-- Radius of `coordElem`. -/
@[simp] theorem coordElem_radius (c : Canonical) (R : Rational) (hR : 0 < R) :
    (coordElem c R hR).radius = R := by rfl

/-- Evaluating `coordElem c R hR` at any `z ∈ D(c, R)` returns `z`. -/
theorem eval_coordElem (c : Canonical) (R : Rational) (hR : 0 < R)
    (z : ComplexVal) (ρ : Rational) (hρ0 : 0 ≤ ρ) (hρLt : ρ < R)
    (hb : NormLe (ComplexVal.sub z (ofGaussian c)) ρ) :
    Eqv (eval (coordElem c R hR) z ρ hρ0
          (castLt hρLt (coordElem_radius c R hR).symm)
          (castCenter hb (coordElem_center c R hR).symm)) z := by
  apply ofCauchySeq_eqv_of_tail
  intro eps hEps
  refine ⟨2, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hSplit := prefixSum_append
    (fun k => ComplexVal.mul ((coordElem c R hR).coeff k) (pow (ComplexVal.sub z (ofGaussian c)) k)) 2 m
  have hTail : Eqv (prefixSum
      (fun i => ComplexVal.mul ((coordElem c R hR).coeff (2 + i))
        (pow (ComplexVal.sub z (ofGaussian c)) (2 + i))) m) zero :=
    prefixSum_eqv_zero _ m (fun i _ => by rw [show 2 + i = i + 2 by omega0]; exact zero_mul _)
  have hHead : Eqv (partialSum (coordElem c R hR) z 2) z := by
    change Eqv (ComplexVal.add (ComplexVal.add zero (ComplexVal.mul (ofGaussian c) one))
      (ComplexVal.mul one (ComplexVal.mul one (ComplexVal.sub z (ofGaussian c))))) z
    have h0 : Eqv (ComplexVal.add zero (ComplexVal.mul (ofGaussian c) one)) (ofGaussian c) :=
      eqv_trans (zero_add _) (mul_one _)
    have h1 : Eqv (ComplexVal.mul one (ComplexVal.mul one (ComplexVal.sub z (ofGaussian c))))
        (ComplexVal.sub z (ofGaussian c)) :=
      eqv_trans (one_mul _) (one_mul _)
    have hSum : Eqv (ComplexVal.add (ofGaussian c) (ComplexVal.sub z (ofGaussian c))) z :=
      eqv_trans (add_congr (eqv_refl _) (sub_eqv_add_neg z (ofGaussian c)))
        (eqv_trans (add_comm (ofGaussian c) (ComplexVal.add z (ComplexVal.neg (ofGaussian c))))
          (eqv_trans (add_assoc z (ComplexVal.neg (ofGaussian c)) (ofGaussian c))
            (eqv_trans (add_congr (eqv_refl z)
              (eqv_trans (add_comm _ _) (add_neg_eqv_zero (ofGaussian c))))
              (add_zero z))))
    exact eqv_trans (add_congr h0 h1) hSum
  have hEq := eqv_trans hSplit (eqv_trans (add_congr hHead hTail) (add_zero z))
  exact normLe_mono ((eqv_iff_normLe_sub_zero _ _).mp hEq) hEps.le

/-- Geometric series element `1 / (1 - (z - c) / R)` centered at `c` with radius `R` and majorant `1`. -/
def geometric (c : Canonical) (R : Rational) (hR : 0 < R) : AnalyticElement where
  center := c
  radius := R
  radius_pos := hR
  majorant := 1
  majorant_nonneg := by decide +kernel
  coeff k := ofRat (1 / R ^ k)
  coeff_bound k := by
    have hPos := Arithmetic.pow_pos_direct hR k
    have hDivNonneg : 0 ≤ 1 / R ^ k := (Field.div_pos_direct (by decide +kernel) hPos).le
    apply (normLe_ofGaussian_iff ⟨1 / R ^ k, 0⟩ hDivNonneg).mpr
    unfold normSq
    have h0 : (1 / R ^ k) ^ 2 + (0 : Rational) ^ 2 = (1 / R ^ k) ^ 2 := by ring1
    rw [h0]

/-- Center of `geometric`. -/
@[simp] theorem geometric_center (c : Canonical) (R : Rational) (hR : 0 < R) :
    (geometric c R hR).center = c := by rfl

/-- Radius of `geometric`. -/
@[simp] theorem geometric_radius (c : Canonical) (R : Rational) (hR : 0 < R) :
    (geometric c R hR).radius = R := by rfl

/-- Majorant of `geometric`. -/
@[simp] theorem geometric_majorant (c : Canonical) (R : Rational) (hR : 0 < R) :
    (geometric c R hR).majorant = 1 := by rfl

/-- Coefficients of `geometric`. -/
@[simp] theorem geometric_coeff (c : Canonical) (R : Rational) (hR : 0 < R) (k : Nat) :
    (geometric c R hR).coeff k = ofRat (1 / R ^ k) := by rfl

/-- Exact analytic element for `(1 + z)^{1/2}` on `D(0, 1)` with majorant `1` (purely rational). -/
def sqrtOnePlus : AnalyticElement where
  center := 0
  radius := 1
  radius_pos := by decide +kernel
  majorant := 1
  majorant_nonneg := by decide +kernel
  coeff k := ofRat (sqrtBinomCoeff k)
  coeff_bound k := by
    have hOne : (1 : Rational) ^ k = 1 := by
      induction k with
      | zero => rw [pow_zero]
      | succ m ih => rw [pow_succ, ih, _root_.mul_one]
    rw [hOne, div_one_eq]
    apply (normLe_ofGaussian_iff ⟨sqrtBinomCoeff k, 0⟩ (by decide +kernel)).mpr
    unfold normSq
    have h0 : (sqrtBinomCoeff k) ^ 2 + (0 : Rational) ^ 2 = (sqrtBinomCoeff k) ^ 2 := by ring1
    have h1 : (1 : Rational) ^ 2 = 1 := by ring1
    rw [h0, h1]
    exact sqrtBinomCoeff_sq_le_one k

/-- Center of `sqrtOnePlus`. -/
@[simp] theorem sqrtOnePlus_center : sqrtOnePlus.center = 0 := by rfl

/-- Radius of `sqrtOnePlus`. -/
@[simp] theorem sqrtOnePlus_radius : sqrtOnePlus.radius = 1 := by rfl

/-- Coefficients of `sqrtOnePlus`. -/
@[simp] theorem sqrtOnePlus_coeff (k : Nat) : sqrtOnePlus.coeff k = ofRat (sqrtBinomCoeff k) := by rfl

/-- Exact analytic branch of `√z` centered at any nonzero Gaussian rational `c = root²`,
valid on `D(c, R)` whenever `0 < R` and `R² ≤ normSq c`. -/
def sqrtAt (c root : Canonical) (R : Rational) (hR : 0 < R) (hRc : R ^ 2 ≤ normSq c) :
    AnalyticElement where
  center := c
  radius := R
  radius_pos := hR
  majorant := 1 + normSq root
  majorant_nonneg := rat_add_nonneg (by decide +kernel) (normSq_nonneg root)
  coeff k := ofGaussian (root * ⟨sqrtBinomCoeff k, 0⟩ * (c⁻¹) ^ k)
  coeff_bound k := by
    have hMNonneg : 0 ≤ 1 + normSq root := rat_add_nonneg (by decide +kernel) (normSq_nonneg root)
    have hDivNonneg : 0 ≤ (1 + normSq root) / R ^ k :=
      Field.div_nonneg_direct hMNonneg (Arithmetic.pow_pos_direct hR k).le
    apply (normLe_ofGaussian_iff _ hDivNonneg).mpr
    have hRootSq : normSq root ≤ (1 + normSq root) ^ 2 := by
      have hDiff : (1 + normSq root) ^ 2 - normSq root =
          1 + normSq root + normSq root * normSq root := by ring1
      exact Arithmetic.le_of_sub_nonneg_direct (hDiff.symm ▸
        rat_add_nonneg (rat_add_nonneg (by decide +kernel) (normSq_nonneg root))
          (Arithmetic.mul_nonneg_direct (normSq_nonneg root) (normSq_nonneg root)))
    have hCoeffSq : normSq (⟨sqrtBinomCoeff k, 0⟩ : Canonical) ≤ 1 ^ 2 := by
      unfold normSq
      have h0 : (sqrtBinomCoeff k) ^ 2 + (0 : Rational) ^ 2 = (sqrtBinomCoeff k) ^ 2 := by ring1
      have h1 : (1 : Rational) ^ 2 = 1 := by ring1
      rw [h0, h1]; exact sqrtBinomCoeff_sq_le_one k
    have hCInv := (normSq_inv_le_sq hR hRc).2
    have hCInvPow := normSq_pow_le_sq hCInv k
    have hProd := normSq_mul_le_sq (normSq_mul_le_sq hRootSq hCoeffSq) hCInvPow
    have hEq : (1 + normSq root) * 1 * (1 / R) ^ k = (1 + normSq root) / R ^ k := by
      have hRkPos := Arithmetic.pow_pos_direct hR k
      apply mul_right_cancel_of_ne hRkPos.ne'
      rw [div_mul_cancel_of_ne (1 + normSq root) (R ^ k) hRkPos.ne']
      have hPow1 : ∀ n : Nat, (1 / R) ^ n * R ^ n = 1 := fun n => by
        induction n with
        | zero => rw [pow_zero, pow_zero, _root_.mul_one]
        | succ m ih =>
            rw [pow_succ, pow_succ]
            calc (1 / R) ^ m * (1 / R) * (R ^ m * R)
                = ((1 / R) ^ m * R ^ m) * (1 / R * R) := by ring1
              _ = 1 * 1 := by rw [ih, div_mul_cancel_of_ne 1 R hR.ne']
              _ = 1 := by ring1
      calc (1 + normSq root) * 1 * (1 / R) ^ k * R ^ k
          = (1 + normSq root) * ((1 / R) ^ k * R ^ k) := by ring1
        _ = (1 + normSq root) * 1 := by rw [hPow1 k]
        _ = 1 + normSq root := by ring1
    rwa [hEq] at hProd

/-- Center of `sqrtAt`. -/
@[simp] theorem sqrtAt_center (c root : Canonical) (R : Rational) (hR : 0 < R) (hRc : R ^ 2 ≤ normSq c) :
    (sqrtAt c root R hR hRc).center = c := by rfl

/-- Radius of `sqrtAt`. -/
@[simp] theorem sqrtAt_radius (c root : Canonical) (R : Rational) (hR : 0 < R) (hRc : R ^ 2 ≤ normSq c) :
    (sqrtAt c root R hR hRc).radius = R := by rfl

/-- Majorant of `sqrtAt`. -/
@[simp] theorem sqrtAt_majorant (c root : Canonical) (R : Rational) (hR : 0 < R) (hRc : R ^ 2 ≤ normSq c) :
    (sqrtAt c root R hR hRc).majorant = 1 + normSq root := by rfl

/-- Coefficients of `sqrtAt`. -/
@[simp] theorem sqrtAt_coeff (c root : Canonical) (R : Rational) (hR : 0 < R) (hRc : R ^ 2 ≤ normSq c)
    (k : Nat) : (sqrtAt c root R hR hRc).coeff k = ofGaussian (root * ⟨sqrtBinomCoeff k, 0⟩ * (c⁻¹) ^ k) := by rfl

/-- Structural list indexing with zero default (avoids `Option`/`getD` reduction overhead). -/
@[expose] def listCoeff : List Canonical → Nat → Canonical
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: rest, k + 1 => listCoeff rest k

private theorem listCoeff_ge_length : ∀ (coeffs : List Canonical) (k : Nat),
    coeffs.length ≤ k → listCoeff coeffs k = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp only [List.length] at h; omega0
  | _ :: rest, k + 1, h => by
      simp only [List.length] at h
      exact listCoeff_ge_length rest k (by omega0)

/-- Exact polynomial analytic element `∑ a_k (z - c)^k` from a list of Gaussian-rational coefficients. -/
def ofPoly (c : Canonical) (R : Rational) (hR : 0 < R) (coeffs : List Canonical) :
    AnalyticElement where
  center := c
  radius := R
  radius_pos := hR
  majorant := Prefix.coordinateSum (fun k => (1 + normSq (listCoeff coeffs k)) * R ^ k) coeffs.length
  majorant_nonneg := Prefix.coordinateSum_nonnegative _ (fun k =>
    Arithmetic.mul_nonneg_direct (rat_add_nonneg (by decide +kernel) (normSq_nonneg _))
      (Arithmetic.pow_nonneg_direct hR.le k)) _
  coeff k := ofGaussian (listCoeff coeffs k)
  coeff_bound k := by
    have hMNonneg : 0 ≤ Prefix.coordinateSum (fun j => (1 + normSq (listCoeff coeffs j)) * R ^ j) coeffs.length :=
      Prefix.coordinateSum_nonnegative _ (fun j =>
        Arithmetic.mul_nonneg_direct (rat_add_nonneg (by decide +kernel) (normSq_nonneg _))
          (Arithmetic.pow_nonneg_direct hR.le j)) _
    by_cases hk : k < coeffs.length
    · have hTermLe : (1 + normSq (listCoeff coeffs k)) * R ^ k ≤
          Prefix.coordinateSum (fun j => (1 + normSq (listCoeff coeffs j)) * R ^ j) coeffs.length := by
        rw [Prefix.coordinateSum_eq_prefixSum]
        exact Prefix.term_le_prefixSum coeffs.length _ (fun j =>
          Arithmetic.mul_nonneg_direct (rat_add_nonneg (by decide +kernel) (normSq_nonneg _))
            (Arithmetic.pow_nonneg_direct hR.le j)) k hk
      have hLe : 1 + normSq (listCoeff coeffs k) ≤
          Prefix.coordinateSum (fun j => (1 + normSq (listCoeff coeffs j)) * R ^ j) coeffs.length / R ^ k :=
        (Field.le_div_iff_pos (Arithmetic.pow_pos_direct hR k)).mpr hTermLe
      have hG : NormLe (ofGaussian (listCoeff coeffs k)) (1 + normSq (listCoeff coeffs k)) :=
        (normLe_ofGaussian_iff _ (rat_add_nonneg (by decide +kernel) (normSq_nonneg _))).mpr (by
          have hDiff : (1 + normSq (listCoeff coeffs k)) ^ 2 - normSq (listCoeff coeffs k) =
              1 + normSq (listCoeff coeffs k) + normSq (listCoeff coeffs k) * normSq (listCoeff coeffs k) := by ring1
          exact Arithmetic.le_of_sub_nonneg_direct (hDiff.symm ▸
            rat_add_nonneg (rat_add_nonneg (by decide +kernel) (normSq_nonneg _))
              (Arithmetic.mul_nonneg_direct (normSq_nonneg _) (normSq_nonneg _))))
      exact normLe_mono hG hLe
    · rw [listCoeff_ge_length coeffs k (by omega0)]
      exact normLe_mono normLe_zero (Field.div_nonneg_direct hMNonneg (Arithmetic.pow_pos_direct hR k).le)

/-- Center of `ofPoly`. -/
@[simp] theorem ofPoly_center (c : Canonical) (R : Rational) (hR : 0 < R) (coeffs : List Canonical) :
    (ofPoly c R hR coeffs).center = c := by rfl

/-- Radius of `ofPoly`. -/
@[simp] theorem ofPoly_radius (c : Canonical) (R : Rational) (hR : 0 < R) (coeffs : List Canonical) :
    (ofPoly c R hR coeffs).radius = R := by rfl

/-- Coefficients of `ofPoly`. -/
@[simp] theorem ofPoly_coeff (c : Canonical) (R : Rational) (hR : 0 < R) (coeffs : List Canonical) (k : Nat) :
    (ofPoly c R hR coeffs).coeff k = ofGaussian (listCoeff coeffs k) := by rfl

-- ============================================================================
-- Algebraic and calculus closure on `AnalyticElement`
-- ============================================================================

/-- Negation of an `AnalyticElement`. -/
def neg (E : AnalyticElement) : AnalyticElement where
  center := E.center
  radius := E.radius
  radius_pos := E.radius_pos
  majorant := E.majorant
  majorant_nonneg := E.majorant_nonneg
  coeff k := ComplexVal.neg (E.coeff k)
  coeff_bound k := normLe_neg (E.coeff_bound k)

/-- Center of `neg`. -/
@[simp] theorem neg_center (E : AnalyticElement) : (neg E).center = E.center := by rfl

/-- Radius of `neg`. -/
@[simp] theorem neg_radius (E : AnalyticElement) : (neg E).radius = E.radius := by rfl

/-- Coefficients of `neg`. -/
@[simp] theorem neg_coeff (E : AnalyticElement) (k : Nat) : (neg E).coeff k = ComplexVal.neg (E.coeff k) := by rfl

/-- Evaluating `neg E` equals negating `eval E`. -/
theorem eval_neg (E : AnalyticElement) (z : ComplexVal) (ρ : Rational)
    (hρ0 : 0 ≤ ρ) (hρLt : ρ < E.radius) (hb : NormLe (ComplexVal.sub z (ofGaussian E.center)) ρ) :
    Eqv (eval (neg E) z ρ hρ0 (castLt hρLt (neg_radius E).symm) (castCenter hb (neg_center E).symm))
      (ComplexVal.neg (eval E z ρ hρ0 hρLt hb)) := by
  apply ofCauchySeq_eqv_of_tail
  intro eps hEps
  refine ⟨evalCutoff E ρ eps, ?_⟩
  intro n hn
  have hPn : Eqv (partialSum (neg E) z n) (ComplexVal.neg (partialSum E z n)) :=
    eqv_trans (prefixSum_congr (fun k => neg_mul (E.coeff k) _) n) (prefixSum_neg _ n)
  have hTail : NormLe (ComplexVal.sub (eval E z ρ hρ0 hρLt hb) (partialSum E z n)) eps := by
    have h := eval_tail_bound E z ρ hρ0 hρLt hb n
    have hq0 : 0 ≤ ρ / E.radius := Field.div_nonneg_direct hρ0 E.radius_pos.le
    have hq1 : ρ / E.radius < 1 := by
      apply (Field.div_lt_iff_pos E.radius_pos).mpr; rwa [_root_.one_mul]
    have h1qPos : 0 < 1 - ρ / E.radius := Arithmetic.sub_pos_direct hq1
    have hC : 0 ≤ E.majorant / (1 - ρ / E.radius) := Field.div_nonneg_direct E.majorant_nonneg h1qPos.le
    have hSpec := geomCutoff_spec (C := E.majorant / (1 - ρ / E.radius)) hq0 hq1 hEps
    rw [mul_div_assoc_rat E.majorant ((ρ / E.radius) ^ n) (1 - ρ / E.radius) h1qPos.ne'] at h
    exact normLe_mono h (Basic.le_trans _ _ _
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (pow_antitone_of_le_one hq0 hq1.le hn) hC) hSpec)
  have hSubEqv : Eqv (ComplexVal.sub (eval E z ρ hρ0 hρLt hb) (partialSum E z n))
      (ComplexVal.sub (partialSum (neg E) z n) (ComplexVal.neg (eval E z ρ hρ0 hρLt hb))) := by
    have h1 : Eqv (ComplexVal.sub (ComplexVal.neg (partialSum E z n)) (ComplexVal.neg (eval E z ρ hρ0 hρLt hb)))
        (ComplexVal.sub (eval E z ρ hρ0 hρLt hb) (partialSum E z n)) :=
      eqv_trans (sub_eqv_add_neg _ _)
        (eqv_trans (add_congr (eqv_refl _) (neg_neg_eqv _))
          (eqv_trans (add_comm _ _) (eqv_symm (sub_eqv_add_neg _ _))))
    exact eqv_trans (eqv_symm h1) (sub_congr (eqv_symm hPn) (eqv_refl _))
  exact normLe_of_eqv hSubEqv hTail

/-- Scale an `AnalyticElement` by an exact Gaussian rational `q`. -/
def scale (q : Canonical) (E : AnalyticElement) : AnalyticElement where
  center := E.center
  radius := E.radius
  radius_pos := E.radius_pos
  majorant := (1 + normSq q) * E.majorant
  majorant_nonneg := Arithmetic.mul_nonneg_direct
    (rat_add_nonneg (by decide +kernel) (normSq_nonneg q)) E.majorant_nonneg
  coeff k := ComplexVal.scale q (E.coeff k)
  coeff_bound k := by
    have hqBound : NormLe (ofGaussian q) (1 + normSq q) :=
      (normLe_ofGaussian_iff q (rat_add_nonneg (by decide +kernel) (normSq_nonneg q))).mpr (by
        have hDiff : (1 + normSq q) ^ 2 - normSq q = 1 + normSq q + normSq q * normSq q := by ring1
        exact Arithmetic.le_of_sub_nonneg_direct (hDiff.symm ▸
          rat_add_nonneg (rat_add_nonneg (by decide +kernel) (normSq_nonneg q))
            (Arithmetic.mul_nonneg_direct (normSq_nonneg q) (normSq_nonneg q))))
    have h := normLe_mul hqBound (E.coeff_bound k)
    have hRkPos := Arithmetic.pow_pos_direct E.radius_pos k
    have hEq : (1 + normSq q) * (E.majorant / E.radius ^ k) =
        (1 + normSq q) * E.majorant / E.radius ^ k := by
      apply mul_right_cancel_of_ne hRkPos.ne'
      rw [div_mul_cancel_of_ne _ _ hRkPos.ne']
      calc (1 + normSq q) * (E.majorant / E.radius ^ k) * E.radius ^ k
          = (1 + normSq q) * (E.majorant / E.radius ^ k * E.radius ^ k) := by ring1
        _ = (1 + normSq q) * E.majorant := by rw [div_mul_cancel_of_ne E.majorant _ hRkPos.ne']
    rwa [hEq] at h

/-- Center of `scale`. -/
@[simp] theorem scale_center (q : Canonical) (E : AnalyticElement) : (scale q E).center = E.center := by rfl

/-- Radius of `scale`. -/
@[simp] theorem scale_radius (q : Canonical) (E : AnalyticElement) : (scale q E).radius = E.radius := by rfl

/-- Coefficients of `scale`. -/
@[simp] theorem scale_coeff (q : Canonical) (E : AnalyticElement) (k : Nat) :
    (scale q E).coeff k = ComplexVal.scale q (E.coeff k) := by rfl

/-- Addition of two co-centered `AnalyticElement`s on `min R₁ R₂`. -/
def add (E1 E2 : AnalyticElement) (_hC : E1.center = E2.center) : AnalyticElement where
  center := E1.center
  radius := min E1.radius E2.radius
  radius_pos := Basic.lt_min E1.radius_pos E2.radius_pos
  majorant := E1.majorant + E2.majorant
  majorant_nonneg := rat_add_nonneg E1.majorant_nonneg E2.majorant_nonneg
  coeff k := ComplexVal.add (E1.coeff k) (E2.coeff k)
  coeff_bound k := by
    set R := min E1.radius E2.radius
    have hRPos : 0 < R := Basic.lt_min E1.radius_pos E2.radius_pos
    have hRkPos : 0 < R ^ k := Arithmetic.pow_pos_direct hRPos k
    have h1 := normLe_mono (E1.coeff_bound k)
      (Field.div_le_div_of_nonneg_left_direct E1.majorant_nonneg hRkPos
        (Arithmetic.pow_le_pow_direct hRPos.le (Basic.min_le_left _ _) k))
    have h2 := normLe_mono (E2.coeff_bound k)
      (Field.div_le_div_of_nonneg_left_direct E2.majorant_nonneg hRkPos
        (Arithmetic.pow_le_pow_direct hRPos.le (Basic.min_le_right _ _) k))
    have hSum := normLe_add h1 h2
    have hEq : E1.majorant / R ^ k + E2.majorant / R ^ k = (E1.majorant + E2.majorant) / R ^ k := by
      apply mul_right_cancel_of_ne hRkPos.ne'
      rw [div_mul_cancel_of_ne _ _ hRkPos.ne']
      calc (E1.majorant / R ^ k + E2.majorant / R ^ k) * R ^ k
          = E1.majorant / R ^ k * R ^ k + E2.majorant / R ^ k * R ^ k := by ring1
        _ = E1.majorant + E2.majorant := by
            rw [div_mul_cancel_of_ne E1.majorant _ hRkPos.ne',
                div_mul_cancel_of_ne E2.majorant _ hRkPos.ne']
    rwa [hEq] at hSum

/-- Center of `add`. -/
@[simp] theorem add_center (E1 E2 : AnalyticElement) (hC : E1.center = E2.center) :
    (add E1 E2 hC).center = E1.center := by rfl

/-- Radius of `add`. -/
@[simp] theorem add_radius (E1 E2 : AnalyticElement) (hC : E1.center = E2.center) :
    (add E1 E2 hC).radius = min E1.radius E2.radius := by rfl

/-- Coefficients of `add`. -/
@[simp] theorem add_coeff (E1 E2 : AnalyticElement) (hC : E1.center = E2.center) (k : Nat) :
    (add E1 E2 hC).coeff k = ComplexVal.add (E1.coeff k) (E2.coeff k) := by rfl

/-- Evaluating `add E1 E2` equals adding `eval E1` and `eval E2`. -/
theorem eval_add (E1 E2 : AnalyticElement) (hC : E1.center = E2.center)
    (z : ComplexVal) (ρ : Rational) (hρ0 : 0 ≤ ρ)
    (hρLt : ρ < (add E1 E2 hC).radius)
    (hb : NormLe (ComplexVal.sub z (ofGaussian (add E1 E2 hC).center)) ρ) :
    Eqv (eval (add E1 E2 hC) z ρ hρ0 hρLt hb)
      (ComplexVal.add
        (eval E1 z ρ hρ0 ((castLt hρLt (add_radius E1 E2 hC)).trans_le (Basic.min_le_left _ _))
          (castCenter hb (add_center E1 E2 hC)))
        (eval E2 z ρ hρ0 ((castLt hρLt (add_radius E1 E2 hC)).trans_le (Basic.min_le_right _ _))
          (castCenter hb ((add_center E1 E2 hC).trans hC)))) := by
  have hρMin : ρ < min E1.radius E2.radius := castLt hρLt (add_radius E1 E2 hC)
  have hρ1 : ρ < E1.radius := hρMin.trans_le (Basic.min_le_left _ _)
  have hρ2 : ρ < E2.radius := hρMin.trans_le (Basic.min_le_right _ _)
  have hb1 : NormLe (ComplexVal.sub z (ofGaussian E1.center)) ρ := castCenter hb (add_center E1 E2 hC)
  have hb2 : NormLe (ComplexVal.sub z (ofGaussian E2.center)) ρ := castCenter hb ((add_center E1 E2 hC).trans hC)
  apply ofCauchySeq_eqv_of_tail
  intro eps hEps
  have hHalf : 0 < eps / 2 := Field.div_pos_direct hEps (by decide +kernel)
  set N := evalCutoff E1 ρ (eps / 2) + evalCutoff E2 ρ (eps / 2)
  refine ⟨N, ?_⟩
  intro n hn
  have h1Tail : NormLe (ComplexVal.sub (eval E1 z ρ hρ0 hρ1 hb1) (partialSum E1 z n)) (eps / 2) := by
    have h := eval_tail_bound E1 z ρ hρ0 hρ1 hb1 n
    have hq0 : 0 ≤ ρ / E1.radius := Field.div_nonneg_direct hρ0 E1.radius_pos.le
    have hq1 : ρ / E1.radius < 1 := (Field.div_lt_iff_pos E1.radius_pos).mpr (by rwa [_root_.one_mul])
    have h1q : 0 < 1 - ρ / E1.radius := Arithmetic.sub_pos_direct hq1
    have hC1 : 0 ≤ E1.majorant / (1 - ρ / E1.radius) := Field.div_nonneg_direct E1.majorant_nonneg h1q.le
    rw [mul_div_assoc_rat E1.majorant ((ρ / E1.radius) ^ n) (1 - ρ / E1.radius) h1q.ne'] at h
    exact normLe_mono h (Basic.le_trans _ _ _
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (pow_antitone_of_le_one hq0 hq1.le (Nat.le_trans (Nat.le_add_right _ _) hn)) hC1)
      (geomCutoff_spec (C := E1.majorant / (1 - ρ / E1.radius)) hq0 hq1 hHalf))
  have h2Tail : NormLe (ComplexVal.sub (eval E2 z ρ hρ0 hρ2 hb2) (partialSum E2 z n)) (eps / 2) := by
    have h := eval_tail_bound E2 z ρ hρ0 hρ2 hb2 n
    have hq0 : 0 ≤ ρ / E2.radius := Field.div_nonneg_direct hρ0 E2.radius_pos.le
    have hq1 : ρ / E2.radius < 1 := (Field.div_lt_iff_pos E2.radius_pos).mpr (by rwa [_root_.one_mul])
    have h1q : 0 < 1 - ρ / E2.radius := Arithmetic.sub_pos_direct hq1
    have hC2 : 0 ≤ E2.majorant / (1 - ρ / E2.radius) := Field.div_nonneg_direct E2.majorant_nonneg h1q.le
    rw [mul_div_assoc_rat E2.majorant ((ρ / E2.radius) ^ n) (1 - ρ / E2.radius) h1q.ne'] at h
    exact normLe_mono h (Basic.le_trans _ _ _
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (pow_antitone_of_le_one hq0 hq1.le (Nat.le_trans (Nat.le_add_left _ _) hn)) hC2)
      (geomCutoff_spec (C := E2.majorant / (1 - ρ / E2.radius)) hq0 hq1 hHalf))
  have hSum := normLe_add (normLe_neg h1Tail) (normLe_neg h2Tail)
  have hHalfAdd : eps / 2 + eps / 2 = eps := by
    have h2Ne : (2 : Rational) ≠ 0 := by decide +kernel
    apply mul_right_cancel_of_ne h2Ne
    calc (eps / 2 + eps / 2) * 2 = eps / 2 * 2 + eps / 2 * 2 := by ring1
      _ = eps + eps := by rw [div_mul_cancel_of_ne eps 2 h2Ne]
      _ = eps * 2 := by ring1
  rw [hHalfAdd] at hSum
  have hPn : Eqv (partialSum (add E1 E2 hC) z n)
      (ComplexVal.add (partialSum E1 z n) (partialSum E2 z n)) := by
    have h1 := prefixSum_congr (fun k => right_distrib (E1.coeff k) (E2.coeff k)
      (pow (sub z (ofGaussian E1.center)) k)) n
    have h2 := prefixSum_add (fun k => mul (E1.coeff k) (pow (sub z (ofGaussian E1.center)) k))
      (fun k => mul (E2.coeff k) (pow (sub z (ofGaussian E1.center)) k)) n
    have hE2 : Eqv (prefixSum (fun k => mul (E2.coeff k) (pow (sub z (ofGaussian E1.center)) k)) n)
        (partialSum E2 z n) := by rw [hC]; exact eqv_refl _
    exact eqv_trans h1 (eqv_trans h2 (add_congr (eqv_refl _) hE2))
  -- Negation flips `sub a b` to `sub b a`
  have hNegSub : ∀ a b : ComplexVal, Eqv (ComplexVal.neg (sub a b)) (sub b a) := fun a b => by
    have hS : Eqv (ComplexVal.add (sub b a) (sub a b)) zero :=
      eqv_trans (add_congr (sub_eqv_add_neg b a) (sub_eqv_add_neg a b))
        (eqv_trans (add_assoc _ _ _)
          (eqv_trans (add_congr (eqv_refl b)
            (eqv_trans (eqv_symm (add_assoc _ _ _))
              (eqv_trans (add_congr (eqv_trans (add_comm _ _) (add_neg_eqv_zero a)) (eqv_refl _))
                (zero_add _))))
            (add_neg_eqv_zero b)))
    have hL := eqv_trans (add_congr hS (eqv_refl (ComplexVal.neg (sub a b)))) (zero_add _)
    have hR := eqv_trans (add_assoc (sub b a) (sub a b) (ComplexVal.neg (sub a b)))
      (eqv_trans (add_congr (eqv_refl _) (add_neg_eqv_zero _)) (add_zero _))
    exact eqv_trans (eqv_symm hL) hR
  have hAddSub : ∀ a b c d : ComplexVal,
      Eqv (ComplexVal.add (sub a b) (sub c d)) (sub (ComplexVal.add a c) (ComplexVal.add b d)) := by
    intro a b c d
    have hNegAdd : Eqv (ComplexVal.add (ComplexVal.neg b) (ComplexVal.neg d))
        (ComplexVal.neg (ComplexVal.add b d)) := by
      have hS : Eqv (ComplexVal.add (ComplexVal.add (ComplexVal.neg b) (ComplexVal.neg d))
          (ComplexVal.add b d)) zero :=
        eqv_trans (add_assoc _ _ _)
          (eqv_trans (add_congr (eqv_refl _)
            (eqv_trans (add_congr (eqv_refl _) (add_comm b d))
              (eqv_trans (eqv_symm (add_assoc _ _ _))
                (eqv_trans (add_congr (eqv_trans (add_comm _ _) (add_neg_eqv_zero d)) (eqv_refl b))
                  (zero_add b)))))
            (eqv_trans (add_comm _ _) (add_neg_eqv_zero b)))
      have hL := eqv_trans (add_congr hS (eqv_refl (ComplexVal.neg (ComplexVal.add b d)))) (zero_add _)
      have hR := eqv_trans (add_assoc (ComplexVal.add (ComplexVal.neg b) (ComplexVal.neg d))
          (ComplexVal.add b d) (ComplexVal.neg (ComplexVal.add b d)))
        (eqv_trans (add_congr (eqv_refl _) (add_neg_eqv_zero _)) (add_zero _))
      exact eqv_trans (eqv_symm hR) hL
    have hMid : Eqv (ComplexVal.add (ComplexVal.add a (ComplexVal.neg b))
        (ComplexVal.add c (ComplexVal.neg d)))
        (ComplexVal.add (ComplexVal.add a c) (ComplexVal.add (ComplexVal.neg b) (ComplexVal.neg d))) :=
      eqv_trans (add_assoc _ _ _)
        (eqv_trans (add_congr (eqv_refl a)
          (eqv_trans (eqv_symm (add_assoc _ _ _))
            (eqv_trans (add_congr (add_comm _ _) (eqv_refl _)) (add_assoc _ _ _))))
          (eqv_symm (add_assoc _ _ _)))
    exact eqv_trans (add_congr (sub_eqv_add_neg a b) (sub_eqv_add_neg c d))
      (eqv_trans hMid (eqv_trans (add_congr (eqv_refl _) hNegAdd) (eqv_symm (sub_eqv_add_neg _ _))))
  have hRearr := eqv_trans
    (add_congr (hNegSub (eval E1 z ρ hρ0 hρ1 hb1) (partialSum E1 z n))
      (hNegSub (eval E2 z ρ hρ0 hρ2 hb2) (partialSum E2 z n)))
    (eqv_trans (hAddSub _ _ _ _) (sub_congr (eqv_symm hPn) (eqv_refl _)))
  exact normLe_of_eqv hRearr hSum

/-- Subtraction of two co-centered `AnalyticElement`s. -/
def sub (E1 E2 : AnalyticElement) (hC : E1.center = E2.center) : AnalyticElement :=
  add E1 (neg E2) hC

/-- Center of `sub`. -/
@[simp] theorem sub_center (E1 E2 : AnalyticElement) (hC : E1.center = E2.center) :
    (sub E1 E2 hC).center = E1.center := by rfl

/-- Radius of `sub`. -/
@[simp] theorem sub_radius (E1 E2 : AnalyticElement) (hC : E1.center = E2.center) :
    (sub E1 E2 hC).radius = min E1.radius E2.radius := by rfl

/-- Coefficients of `sub`. -/
@[simp] theorem sub_coeff (E1 E2 : AnalyticElement) (hC : E1.center = E2.center) (k : Nat) :
    (sub E1 E2 hC).coeff k = ComplexVal.add (E1.coeff k) (ComplexVal.neg (E2.coeff k)) := by rfl

/-- Evaluating `sub E1 E2` equals subtracting `eval E2` from `eval E1`. -/
theorem eval_sub (E1 E2 : AnalyticElement) (hC : E1.center = E2.center)
    (z : ComplexVal) (ρ : Rational) (hρ0 : 0 ≤ ρ)
    (hρLt : ρ < (sub E1 E2 hC).radius)
    (hb : NormLe (ComplexVal.sub z (ofGaussian (sub E1 E2 hC).center)) ρ) :
    Eqv (eval (sub E1 E2 hC) z ρ hρ0 hρLt hb)
      (ComplexVal.sub
        (eval E1 z ρ hρ0 ((castLt hρLt (sub_radius E1 E2 hC)).trans_le (Basic.min_le_left _ _))
          (castCenter hb (sub_center E1 E2 hC)))
        (eval E2 z ρ hρ0 ((castLt hρLt (sub_radius E1 E2 hC)).trans_le (Basic.min_le_right _ _))
          (castCenter hb ((sub_center E1 E2 hC).trans hC)))) :=
  eqv_trans (eval_add E1 (neg E2) hC z ρ hρ0 hρLt hb)
    (eqv_trans (add_congr (eqv_refl _)
      (eval_neg E2 z ρ hρ0 ((castLt hρLt (sub_radius E1 E2 hC)).trans_le (Basic.min_le_right _ _))
        (castCenter hb ((sub_center E1 E2 hC).trans hC))))
      (eqv_symm (sub_eqv_add_neg _ _)))

/-- Cauchy product of two co-centered `AnalyticElement`s on any shrunk positive radius `R' < min R₁ R₂`. -/
def mul (E1 E2 : AnalyticElement) (_hC : E1.center = E2.center)
    (R' : Rational) (hR'0 : 0 < R') (hR'1 : R' < E1.radius) (hR'2 : R' < E2.radius) :
    AnalyticElement where
  center := E1.center
  radius := R'
  radius_pos := hR'0
  majorant := E1.majorant * E2.majorant / (1 - R' / min E1.radius E2.radius)
  majorant_nonneg := by
    have hRMin : 0 < min E1.radius E2.radius := Basic.lt_min E1.radius_pos E2.radius_pos
    have hRLt : R' < min E1.radius E2.radius := Basic.lt_min hR'1 hR'2
    have hq1 : R' / min E1.radius E2.radius < 1 :=
      (Field.div_lt_iff_pos hRMin).mpr (by rwa [_root_.one_mul])
    exact Field.div_nonneg_direct
      (Arithmetic.mul_nonneg_direct E1.majorant_nonneg E2.majorant_nonneg)
      (Arithmetic.sub_pos_direct hq1).le
  coeff n := prefixSum (fun j => ComplexVal.mul (E1.coeff j) (E2.coeff (n - j))) (n + 1)
  coeff_bound n := by
    set R := min E1.radius E2.radius
    have hRPos : 0 < R := Basic.lt_min E1.radius_pos E2.radius_pos
    have hRLt : R' < R := Basic.lt_min hR'1 hR'2
    have hq0 : 0 ≤ R' / R := Field.div_nonneg_direct hR'0.le hRPos.le
    have hq1 : R' / R < 1 := (Field.div_lt_iff_pos hRPos).mpr (by rwa [_root_.one_mul])
    have h1q : 0 < 1 - R' / R := Arithmetic.sub_pos_direct hq1
    have hTerm : ∀ j : Nat, j < n + 1 →
        NormLe (ComplexVal.mul (E1.coeff j) (E2.coeff (n - j)))
          (E1.majorant * E2.majorant / R ^ n) := by
      intro j hj
      have h1 := normLe_mono (E1.coeff_bound j)
        (Field.div_le_div_of_nonneg_left_direct E1.majorant_nonneg (Arithmetic.pow_pos_direct hRPos j)
          (Arithmetic.pow_le_pow_direct hRPos.le (Basic.min_le_left _ _) j))
      have h2 := normLe_mono (E2.coeff_bound (n - j))
        (Field.div_le_div_of_nonneg_left_direct E2.majorant_nonneg (Arithmetic.pow_pos_direct hRPos (n - j))
          (Arithmetic.pow_le_pow_direct hRPos.le (Basic.min_le_right _ _) (n - j)))
      have hProd := normLe_mul h1 h2
      have hPowAdd : R ^ j * R ^ (n - j) = R ^ n := by
        have hSplit : ∀ a b : Nat, R ^ a * R ^ b = R ^ (a + b) := fun a b => by
          induction b with
          | zero => rw [Nat.add_zero, pow_zero, _root_.mul_one]
          | succ b ih => rw [← Nat.add_assoc, pow_succ, pow_succ, ← ih]; ring1
        rw [hSplit j (n - j), Nat.add_sub_of_le (Nat.le_of_lt_succ hj)]
      have hEq : E1.majorant / R ^ j * (E2.majorant / R ^ (n - j)) =
          E1.majorant * E2.majorant / R ^ n := by
        have hRnPos := Arithmetic.pow_pos_direct hRPos n
        apply mul_right_cancel_of_ne hRnPos.ne'
        rw [div_mul_cancel_of_ne _ _ hRnPos.ne', ← hPowAdd]
        calc E1.majorant / R ^ j * (E2.majorant / R ^ (n - j)) * (R ^ j * R ^ (n - j))
            = (E1.majorant / R ^ j * R ^ j) * (E2.majorant / R ^ (n - j) * R ^ (n - j)) := by ring1
          _ = E1.majorant * E2.majorant := by
              rw [div_mul_cancel_of_ne E1.majorant _ (Arithmetic.pow_pos_direct hRPos j).ne',
                  div_mul_cancel_of_ne E2.majorant _ (Arithmetic.pow_pos_direct hRPos (n - j)).ne']
      rwa [hEq] at hProd
    have hSum := normLe_prefixSum
      (fun j => ComplexVal.mul (E1.coeff j) (E2.coeff (n - j)))
      (fun _ => E1.majorant * E2.majorant / R ^ n) (n + 1) hTerm
    have hConstSum : Prefix.coordinateSum (fun _ => E1.majorant * E2.majorant / R ^ n) (n + 1) =
        ((n + 1 : Nat) : Rational) * (E1.majorant * E2.majorant / R ^ n) := by
      rw [Prefix.coordinateSum_eq_prefixSum]
      have h := Prefix.prefixSum_mul_left (n + 1) (E1.majorant * E2.majorant / R ^ n) (fun _ => (1 : Rational))
      rw [Prefix.prefixSum_one] at h
      have hCon : Prefix.prefixSum (n + 1) (fun _ => E1.majorant * E2.majorant / R ^ n * (1 : Rational)) =
          Prefix.prefixSum (n + 1) (fun _ => E1.majorant * E2.majorant / R ^ n) :=
        Prefix.prefixSum_congr (n + 1) _ _ (fun _ _ => _root_.mul_one _)
      rw [hCon] at h
      rw [h]; ring1
    rw [hConstSum] at hSum
    apply normLe_mono hSum
    have hKey := succ_mul_pow_le hq0 hq1 n
    have hR'nPos := Arithmetic.pow_pos_direct hR'0 n
    have hRnPos := Arithmetic.pow_pos_direct hRPos n
    have hBound : ((n + 1 : Nat) : Rational) * (E1.majorant * E2.majorant / R ^ n) ≤
        E1.majorant * E2.majorant / (1 - R' / R) / R' ^ n := by
      apply (Field.le_div_iff_pos hR'nPos).mpr
      have hScaled := Arithmetic.mul_le_mul_of_nonneg_left_direct hKey
        (Arithmetic.mul_nonneg_direct E1.majorant_nonneg E2.majorant_nonneg)
      have hL : ((n + 1 : Nat) : Rational) * (E1.majorant * E2.majorant / R ^ n) * R' ^ n =
          E1.majorant * E2.majorant * (((n + 1 : Nat) : Rational) * (R' / R) ^ n) := by
        apply mul_right_cancel_of_ne hRnPos.ne'
        have hPowDiv : ∀ k : Nat, (R' / R) ^ k * R ^ k = R' ^ k := fun k => by
          induction k with
          | zero => rw [pow_zero, pow_zero, pow_zero, _root_.mul_one]
          | succ m ih =>
              rw [pow_succ, pow_succ, pow_succ]
              calc (R' / R) ^ m * (R' / R) * (R ^ m * R)
                  = ((R' / R) ^ m * R ^ m) * (R' / R * R) := by ring1
                _ = R' ^ m * R' := by rw [ih, div_mul_cancel_of_ne R' R hRPos.ne']
        calc ((n + 1 : Nat) : Rational) * (E1.majorant * E2.majorant / R ^ n) * R' ^ n * R ^ n
            = ((n + 1 : Nat) : Rational) * (E1.majorant * E2.majorant / R ^ n * R ^ n) * R' ^ n := by ring1
          _ = ((n + 1 : Nat) : Rational) * (E1.majorant * E2.majorant) * R' ^ n := by
              rw [div_mul_cancel_of_ne _ _ hRnPos.ne']
          _ = ((n + 1 : Nat) : Rational) * (E1.majorant * E2.majorant) * ((R' / R) ^ n * R ^ n) := by
              rw [hPowDiv n]
          _ = E1.majorant * E2.majorant * (((n + 1 : Nat) : Rational) * (R' / R) ^ n) * R ^ n := by ring1
      have hR : E1.majorant * E2.majorant * (1 / (1 - R' / R)) =
          E1.majorant * E2.majorant / (1 - R' / R) := by
        apply mul_right_cancel_of_ne h1q.ne'
        rw [div_mul_cancel_of_ne _ _ h1q.ne']
        calc E1.majorant * E2.majorant * (1 / (1 - R' / R)) * (1 - R' / R)
            = E1.majorant * E2.majorant * (1 / (1 - R' / R) * (1 - R' / R)) := by ring1
          _ = E1.majorant * E2.majorant * 1 := by rw [div_mul_cancel_of_ne 1 _ h1q.ne']
          _ = E1.majorant * E2.majorant := by ring1
      rw [hL, ← hR]
      exact hScaled
    exact hBound

/-- Center of `mul`. -/
@[simp] theorem mul_center (E1 E2 : AnalyticElement) (hC : E1.center = E2.center)
    (R' : Rational) (hR'0 : 0 < R') (hR'1 : R' < E1.radius) (hR'2 : R' < E2.radius) :
    (mul E1 E2 hC R' hR'0 hR'1 hR'2).center = E1.center := by rfl

/-- Radius of `mul`. -/
@[simp] theorem mul_radius (E1 E2 : AnalyticElement) (hC : E1.center = E2.center)
    (R' : Rational) (hR'0 : 0 < R') (hR'1 : R' < E1.radius) (hR'2 : R' < E2.radius) :
    (mul E1 E2 hC R' hR'0 hR'1 hR'2).radius = R' := by rfl

/-- Coefficients of `mul`. -/
@[simp] theorem mul_coeff (E1 E2 : AnalyticElement) (hC : E1.center = E2.center)
    (R' : Rational) (hR'0 : 0 < R') (hR'1 : R' < E1.radius) (hR'2 : R' < E2.radius) (n : Nat) :
    (mul E1 E2 hC R' hR'0 hR'1 hR'2).coeff n =
      prefixSum (fun j => ComplexVal.mul (E1.coeff j) (E2.coeff (n - j))) (n + 1) := by rfl

/-- Finite Cauchy-product decomposition: the product of `N`-term partial sums differs from
the `N`-term Cauchy-product partial sum by the upper-triangle terms `i + j ≥ N` (`i, j < N`). -/
private theorem cauchy_product_split (a b : Nat → ComplexVal) (w : ComplexVal) :
    ∀ N : Nat,
      Eqv (ComplexVal.sub
            (ComplexVal.mul (prefixSum (fun i => ComplexVal.mul (a i) (pow w i)) N)
              (prefixSum (fun j => ComplexVal.mul (b j) (pow w j)) N))
            (prefixSum (fun n => ComplexVal.mul
              (prefixSum (fun j => ComplexVal.mul (a j) (b (n - j))) (n + 1)) (pow w n)) N))
          (prefixSum (fun i =>
            prefixSum (fun k =>
              ComplexVal.mul (ComplexVal.mul (a i) (b (N - i + k))) (pow w (N + k))) i) N) := by
  intro N
  -- Helper: `a i * w^i * (b j * w^j) ≈ (a i * b j) * w^(i + j)`
  have hTerm : ∀ i j : Nat,
      Eqv (ComplexVal.mul (ComplexVal.mul (a i) (pow w i)) (ComplexVal.mul (b j) (pow w j)))
          (ComplexVal.mul (ComplexVal.mul (a i) (b j)) (pow w (i + j))) := fun i j => by
    have h1 := mul_assoc (a i) (pow w i) (ComplexVal.mul (b j) (pow w j))
    have h2 : Eqv (ComplexVal.mul (pow w i) (ComplexVal.mul (b j) (pow w j)))
        (ComplexVal.mul (b j) (pow w (i + j))) :=
      eqv_trans (eqv_symm (mul_assoc (pow w i) (b j) (pow w j)))
        (eqv_trans (mul_congr (mul_comm (pow w i) (b j)) (eqv_refl _))
          (eqv_trans (mul_assoc (b j) (pow w i) (pow w j))
            (mul_congr (eqv_refl _) (eqv_symm (pow_add_eqv w i j)))))
    exact eqv_trans h1 (eqv_trans (mul_congr (eqv_refl _) h2) (eqv_symm (mul_assoc _ _ _)))
  -- Express `partialSum A N * partialSum B N` as `∑_{i < N} ∑_{j < N} (a i * b j) w^(i + j)`
  have hProd : Eqv (ComplexVal.mul (prefixSum (fun i => ComplexVal.mul (a i) (pow w i)) N)
      (prefixSum (fun j => ComplexVal.mul (b j) (pow w j)) N))
      (prefixSum (fun i => prefixSum (fun j =>
        ComplexVal.mul (ComplexVal.mul (a i) (b j)) (pow w (i + j))) N) N) := by
    have h1 := prefixSum_mul_right (fun i => ComplexVal.mul (a i) (pow w i))
      (prefixSum (fun j => ComplexVal.mul (b j) (pow w j)) N) N
    have h2 := prefixSum_congr (fun i =>
      eqv_trans (prefixSum_mul_left (ComplexVal.mul (a i) (pow w i))
          (fun j => ComplexVal.mul (b j) (pow w j)) N)
        (prefixSum_congr (fun j => hTerm i j) N)) N
    exact eqv_trans h1 h2
  -- Split each inner sum `j < N` at `N - i`: `N = (N - i) + i`
  have hSplitRow : ∀ i : Nat, i < N →
      Eqv (prefixSum (fun j => ComplexVal.mul (ComplexVal.mul (a i) (b j)) (pow w (i + j))) N)
        (ComplexVal.add
          (prefixSum (fun j => ComplexVal.mul (ComplexVal.mul (a i) (b j)) (pow w (i + j))) (N - i))
          (prefixSum (fun k => ComplexVal.mul (ComplexVal.mul (a i) (b (N - i + k))) (pow w (N + k))) i)) := by
    intro i hi
    have hEqN : N = (N - i) + i := by omega0
    have hApp := prefixSum_append (fun j => ComplexVal.mul (ComplexVal.mul (a i) (b j)) (pow w (i + j)))
      (N - i) i
    rw [← hEqN] at hApp
    have hIdx : Eqv (prefixSum (fun k => ComplexVal.mul (ComplexVal.mul (a i) (b (N - i + k)))
        (pow w (i + (N - i + k)))) i)
        (prefixSum (fun k => ComplexVal.mul (ComplexVal.mul (a i) (b (N - i + k))) (pow w (N + k))) i) :=
      prefixSum_congr (fun k => by rw [show i + (N - i + k) = N + k by omega0]; exact eqv_refl _) i
    exact eqv_trans hApp (add_congr (eqv_refl _) hIdx)
  -- Re-index lower triangle: `∑_{i < N} ∑_{j < N - i} (a i * b j) w^(i + j) = ∑_{n < N} (∑_{i ≤ n} ...) w^n`
  have hLower : ∀ M : Nat,
      Eqv (prefixSum (fun i => prefixSum (fun j =>
            ComplexVal.mul (ComplexVal.mul (a i) (b j)) (pow w (i + j))) (M - i)) M)
          (prefixSum (fun n => ComplexVal.mul
            (prefixSum (fun i => ComplexVal.mul (a i) (b (n - i))) (n + 1)) (pow w n)) M) := by
    intro M
    induction M with
    | zero => exact eqv_refl zero
    | succ M ih =>
        rw [prefixSum_succ, prefixSum_succ]
        -- Last term on LHS has `M + 1 - M = 1`: `(a M * b 0) * w^M`
        have hLastL : Eqv (prefixSum (fun j =>
              ComplexVal.mul (ComplexVal.mul (a M) (b j)) (pow w (M + j))) (M + 1 - M))
            (ComplexVal.mul (ComplexVal.mul (a M) (b 0)) (pow w M)) := by
          rw [show M + 1 - M = 1 by omega0, prefixSum_succ, prefixSum_zero, Nat.add_zero]
          exact zero_add _
        -- Each row `i < M` splits `M + 1 - i = (M - i) + 1`
        have hRow : ∀ i : Nat, i < M →
            Eqv (prefixSum (fun j =>
                  ComplexVal.mul (ComplexVal.mul (a i) (b j)) (pow w (i + j))) (M + 1 - i))
                (ComplexVal.add
                  (prefixSum (fun j =>
                    ComplexVal.mul (ComplexVal.mul (a i) (b j)) (pow w (i + j))) (M - i))
                  (ComplexVal.mul (ComplexVal.mul (a i) (b (M - i))) (pow w M))) := by
          intro i hi
          rw [show M + 1 - i = (M - i) + 1 by omega0, prefixSum_succ,
            show i + (M - i) = M by omega0]
          exact eqv_refl _
        have hPref := eqv_trans (prefixSum_congr_lt M hRow)
          (prefixSum_add
            (fun i => prefixSum (fun j =>
              ComplexVal.mul (ComplexVal.mul (a i) (b j)) (pow w (i + j))) (M - i))
            (fun i => ComplexVal.mul (ComplexVal.mul (a i) (b (M - i))) (pow w M)) M)
        have hDiag : Eqv (ComplexVal.add
              (prefixSum (fun i => ComplexVal.mul (ComplexVal.mul (a i) (b (M - i))) (pow w M)) M)
              (ComplexVal.mul (ComplexVal.mul (a M) (b 0)) (pow w M)))
            (ComplexVal.mul
              (prefixSum (fun i => ComplexVal.mul (a i) (b (M - i))) (M + 1)) (pow w M)) := by
          have h1 : Eqv (prefixSum (fun i => ComplexVal.mul (ComplexVal.mul (a i) (b (M - i))) (pow w M)) (M + 1))
              (ComplexVal.add
                (prefixSum (fun i => ComplexVal.mul (ComplexVal.mul (a i) (b (M - i))) (pow w M)) M)
                (ComplexVal.mul (ComplexVal.mul (a M) (b 0)) (pow w M))) := by
            rw [prefixSum_succ, Nat.sub_self]; exact eqv_refl _
          exact eqv_trans (eqv_symm h1)
            (eqv_symm (prefixSum_mul_right (fun i => ComplexVal.mul (a i) (b (M - i))) (pow w M) (M + 1)))
        exact eqv_trans (add_congr hPref hLastL)
          (eqv_trans (add_assoc _ _ _) (add_congr ih hDiag))
  have hCombined := eqv_trans hProd
    (eqv_trans (prefixSum_congr_lt N hSplitRow)
      (eqv_trans (prefixSum_add _ _ N) (add_congr (hLower N) (eqv_refl _))))
  -- Subtract lower triangle from `lower + upper` to get `upper`
  have hSubCancel : ∀ u v : ComplexVal, Eqv (ComplexVal.sub (ComplexVal.add u v) u) v := fun u v =>
    eqv_trans (sub_eqv_add_neg _ _)
      (eqv_trans (add_congr (add_comm u v) (eqv_refl _))
        (eqv_trans (add_assoc v u (ComplexVal.neg u))
          (eqv_trans (add_congr (eqv_refl v) (add_neg_eqv_zero u)) (add_zero v))))
  exact eqv_trans (sub_congr hCombined (eqv_refl _)) (hSubCancel _ _)

/-- Evaluating the Cauchy product `mul E1 E2` equals multiplying `eval E1` and `eval E2`. -/
theorem eval_mul (E1 E2 : AnalyticElement) (hC : E1.center = E2.center)
    (R' : Rational) (hR'0 : 0 < R') (hR'1 : R' < E1.radius) (hR'2 : R' < E2.radius)
    (z : ComplexVal) (ρ : Rational) (hρ0 : 0 ≤ ρ) (hρLt : ρ < R')
    (hb : NormLe (ComplexVal.sub z (ofGaussian E1.center)) ρ) :
    Eqv (eval (mul E1 E2 hC R' hR'0 hR'1 hR'2) z ρ hρ0
          (castLt hρLt (mul_radius E1 E2 hC R' hR'0 hR'1 hR'2).symm)
          (castCenter hb (mul_center E1 E2 hC R' hR'0 hR'1 hR'2).symm))
      (ComplexVal.mul
        (eval E1 z ρ hρ0 (hρLt.trans hR'1) hb)
        (eval E2 z ρ hρ0 (hρLt.trans hR'2) (castCenter hb hC))) := by
  set R := min E1.radius E2.radius
  have hRPos : 0 < R := Basic.lt_min E1.radius_pos E2.radius_pos
  have hRLt : R' < R := Basic.lt_min hR'1 hR'2
  have hρR : ρ < R := hρLt.trans hRLt
  have hq0 : 0 ≤ ρ / R := Field.div_nonneg_direct hρ0 hRPos.le
  have hq1 : ρ / R < 1 := (Field.div_lt_iff_pos hRPos).mpr (by rwa [_root_.one_mul])
  have h1q : 0 < 1 - ρ / R := Arithmetic.sub_pos_direct hq1
  have h1q2 : 0 < (1 - ρ / R) ^ 2 :=
    (Arithmetic.mul_pos_direct h1q h1q).trans_eq (by ring1)
  have hρ1 : ρ < E1.radius := hρLt.trans hR'1
  have hρ2 : ρ < E2.radius := hρLt.trans hR'2
  set E1z := eval E1 z ρ hρ0 hρ1 hb
  set E2z := eval E2 z ρ hρ0 hρ2 (hC ▸ hb)
  apply ofCauchySeq_eqv_of_tail
  intro eps hEps
  have hEps3 : 0 < eps / 3 := Field.div_pos_direct hEps (by decide +kernel)
  -- Bound the 3 error pieces by `eps / 3` each:
  -- Piece 1: `|(partialSum E1 N) * (partialSum E2 N) - partialSum (mul E1 E2) N| ≤ eps / 3`
  -- Piece 2: `|(partialSum E1 N - E1z) * partialSum E2 N| ≤ eps / 3`
  -- Piece 3: `|E1z * (partialSum E2 N - E2z)| ≤ eps / 3`
  have hB1 : NormLe E1z (E1.majorant / (1 - ρ / E1.radius)) := eval_normLe E1 z ρ hρ0 hρ1 hb
  have hB2 : ∀ n : Nat, NormLe (partialSum E2 z n) (E2.majorant / (1 - ρ / E2.radius)) := by
    intro n
    have h0 := partialSum_sub_normLe E2 z hρ0 hρ2 (hC ▸ hb) (Nat.zero_le n)
    rw [pow_zero, _root_.mul_one] at h0
    have hEqv : Eqv (ComplexVal.sub (partialSum E2 z n) zero) (partialSum E2 z n) :=
      eqv_trans (sub_eqv_add_neg _ zero)
        (eqv_trans (add_congr (eqv_refl _) (eqv_symm (ofGaussian_neg 0))) (add_zero _))
    exact normLe_of_eqv hEqv h0
  set M12 := E1.majorant * E2.majorant
  have hM12 : 0 ≤ M12 := Arithmetic.mul_nonneg_direct E1.majorant_nonneg E2.majorant_nonneg
  set C1 := 2 * M12 / (1 - ρ / R) ^ 2
  have hC1 : 0 ≤ C1 := Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) hM12) h1q2.le
  set N1 := 2 * geomCutoff (ρ / R) C1 (eps / 3)
  set K2 := E2.majorant / (1 - ρ / E2.radius) + 1
  have hK2Pos : 0 < K2 := (by decide +kernel : (0 : Rational) < 1).trans_le (by
    have hq21 : ρ / E2.radius < 1 := (Field.div_lt_iff_pos E2.radius_pos).mpr (by rwa [_root_.one_mul])
    have h := Arithmetic.add_le_add_direct
      (Field.div_nonneg_direct E2.majorant_nonneg (Arithmetic.sub_pos_direct hq21).le) (Basic.le_refl (1 : Rational))
    rwa [_root_.zero_add] at h)
  set N2 := evalCutoff E1 ρ ((eps / 3) / K2)
  set K3 := E1.majorant / (1 - ρ / E1.radius) + 1
  have hK3Pos : 0 < K3 := (by decide +kernel : (0 : Rational) < 1).trans_le (by
    have hq11 : ρ / E1.radius < 1 := (Field.div_lt_iff_pos E1.radius_pos).mpr (by rwa [_root_.one_mul])
    have h := Arithmetic.add_le_add_direct
      (Field.div_nonneg_direct E1.majorant_nonneg (Arithmetic.sub_pos_direct hq11).le) (Basic.le_refl (1 : Rational))
    rwa [_root_.zero_add] at h)
  set N3 := evalCutoff E2 ρ ((eps / 3) / K3)
  refine ⟨N1 + N2 + N3, ?_⟩
  intro n hn
  -- Bound Piece 1 via `cauchy_product_split`
  have hP1 : NormLe (ComplexVal.sub
      (ComplexVal.mul (partialSum E1 z n) (partialSum E2 z n))
      (partialSum (mul E1 E2 hC R' hR'0 hR'1 hR'2) z n)) (eps / 3) := by
    have hSplit := cauchy_product_split E1.coeff E2.coeff (ComplexVal.sub z (ofGaussian E1.center)) n
    have hE2Center : Eqv (partialSum E2 z n)
        (prefixSum (fun j => ComplexVal.mul (E2.coeff j) (pow (ComplexVal.sub z (ofGaussian E1.center)) j)) n) := by
      rw [hC]; exact eqv_refl _
    have hEqv := eqv_trans (eqv_symm hSplit)
      (sub_congr (mul_congr (eqv_refl _) (eqv_symm hE2Center)) (eqv_refl _))
    -- Bound the upper triangle double sum by `n * (M12 * q^n / (1 - q))`
    have hRowB : ∀ i : Nat, i < n →
        NormLe (prefixSum (fun k =>
            ComplexVal.mul (ComplexVal.mul (E1.coeff i) (E2.coeff (n - i + k)))
              (pow (ComplexVal.sub z (ofGaussian E1.center)) (n + k))) i)
          (M12 * (ρ / R) ^ n / (1 - ρ / R)) := by
      intro i _
      have hTermB : ∀ k : Nat, k < i →
          NormLe (ComplexVal.mul (ComplexVal.mul (E1.coeff i) (E2.coeff (n - i + k)))
              (pow (ComplexVal.sub z (ofGaussian E1.center)) (n + k)))
            (M12 * (ρ / R) ^ (n + k)) := by
        intro k _
        have h1 := normLe_mono (E1.coeff_bound i)
          (Field.div_le_div_of_nonneg_left_direct E1.majorant_nonneg (Arithmetic.pow_pos_direct hRPos i)
            (Arithmetic.pow_le_pow_direct hRPos.le (Basic.min_le_left _ _) i))
        have h2 := normLe_mono (E2.coeff_bound (n - i + k))
          (Field.div_le_div_of_nonneg_left_direct E2.majorant_nonneg (Arithmetic.pow_pos_direct hRPos (n - i + k))
            (Arithmetic.pow_le_pow_direct hRPos.le (Basic.min_le_right _ _) (n - i + k)))
        have hP := normLe_mul (normLe_mul h1 h2) (normLe_pow hb (n + k))
        have hEq : E1.majorant / R ^ i * (E2.majorant / R ^ (n - i + k)) * ρ ^ (n + k) =
            M12 * (ρ / R) ^ (n + k) := by
          have hiLe : i ≤ n := by omega0
          have hSumIdx : i + (n - i + k) = n + k := by omega0
          have hPowAdd : R ^ i * R ^ (n - i + k) = R ^ (n + k) := by
            have hS : ∀ a b : Nat, R ^ a * R ^ b = R ^ (a + b) := fun a b => by
              induction b with
              | zero => rw [Nat.add_zero, pow_zero, _root_.mul_one]
              | succ b ih => rw [← Nat.add_assoc, pow_succ, pow_succ, ← ih]; ring1
            rw [hS, hSumIdx]
          have hRnPos := Arithmetic.pow_pos_direct hRPos (n + k)
          apply mul_right_cancel_of_ne hRnPos.ne'
          have hPowDiv : ∀ m : Nat, (ρ / R) ^ m * R ^ m = ρ ^ m := fun m => by
            induction m with
            | zero => rw [pow_zero, pow_zero, pow_zero, _root_.mul_one]
            | succ m ih =>
                rw [pow_succ, pow_succ, pow_succ]
                calc (ρ / R) ^ m * (ρ / R) * (R ^ m * R)
                    = ((ρ / R) ^ m * R ^ m) * (ρ / R * R) := by ring1
                  _ = ρ ^ m * ρ := by rw [ih, div_mul_cancel_of_ne ρ R hRPos.ne']
          calc E1.majorant / R ^ i * (E2.majorant / R ^ (n - i + k)) * ρ ^ (n + k) * R ^ (n + k)
              = (E1.majorant / R ^ i * R ^ i) * (E2.majorant / R ^ (n - i + k) * R ^ (n - i + k)) *
                  ρ ^ (n + k) := by rw [← hPowAdd]; ring1
            _ = M12 * ρ ^ (n + k) := by
                rw [div_mul_cancel_of_ne E1.majorant _ (Arithmetic.pow_pos_direct hRPos i).ne',
                    div_mul_cancel_of_ne E2.majorant _ (Arithmetic.pow_pos_direct hRPos (n - i + k)).ne']
            _ = M12 * ((ρ / R) ^ (n + k) * R ^ (n + k)) := by rw [hPowDiv (n + k)]
            _ = M12 * (ρ / R) ^ (n + k) * R ^ (n + k) := by ring1
        rwa [hEq] at hP
      have hS := normLe_prefixSum _ (fun k => M12 * (ρ / R) ^ (n + k)) i hTermB
      rw [← Prefix.coordinateSum_scale_left] at hS
      have hG := Arithmetic.mul_le_mul_of_nonneg_left_direct (geom_tail_sum_le hq0 hq1 n i) hM12
      have hEq : M12 * ((ρ / R) ^ n / (1 - ρ / R)) = M12 * (ρ / R) ^ n / (1 - ρ / R) := by
        apply mul_right_cancel_of_ne h1q.ne'
        rw [div_mul_cancel_of_ne _ _ h1q.ne']
        calc M12 * ((ρ / R) ^ n / (1 - ρ / R)) * (1 - ρ / R)
            = M12 * ((ρ / R) ^ n / (1 - ρ / R) * (1 - ρ / R)) := by ring1
          _ = M12 * (ρ / R) ^ n := by rw [div_mul_cancel_of_ne _ _ h1q.ne']
      rw [hEq] at hG
      exact normLe_mono hS hG
    have hOuter := normLe_prefixSum _ (fun _ => M12 * (ρ / R) ^ n / (1 - ρ / R)) n hRowB
    have hConst : Prefix.coordinateSum (fun _ => M12 * (ρ / R) ^ n / (1 - ρ / R)) n =
        (n : Rational) * (M12 * (ρ / R) ^ n / (1 - ρ / R)) := by
      rw [Prefix.coordinateSum_eq_prefixSum]
      have h := Prefix.prefixSum_mul_left n (M12 * (ρ / R) ^ n / (1 - ρ / R)) (fun _ => (1 : Rational))
      rw [Prefix.prefixSum_one] at h
      have hCon : Prefix.prefixSum n (fun _ => M12 * (ρ / R) ^ n / (1 - ρ / R) * (1 : Rational)) =
          Prefix.prefixSum n (fun _ => M12 * (ρ / R) ^ n / (1 - ρ / R)) :=
        Prefix.prefixSum_congr n _ _ (fun _ _ => _root_.mul_one _)
      rw [hCon] at h; rw [h]; ring1
    rw [hConst] at hOuter
    -- Bound `n * (M12 * q^n / (1 - q)) ≤ C1 * q^(n / 2) ≤ eps / 3`
    set k := n / 2
    have hNLe : (n : Rational) ≤ 2 * ((k + 1 : Nat) : Rational) := by
      have hNat : n ≤ 2 * (k + 1) := by omega0
      have h1 := natCast_le_direct hNat
      have h2 : ((2 * (k + 1) : Nat) : Rational) = 2 * ((k + 1 : Nat) : Rational) := by
        rw [NatCast.mul]; rfl
      rwa [h2] at h1
    have hPowSplit : (ρ / R) ^ n ≤ (ρ / R) ^ k * (ρ / R) ^ k := by
      have h2k : k + k ≤ n := by omega0
      have hAnti := pow_antitone_of_le_one hq0 hq1.le h2k
      have hSplit : ∀ a b : Nat, (ρ / R) ^ (a + b) = (ρ / R) ^ a * (ρ / R) ^ b := fun a b => by
        induction b with
        | zero => rw [Nat.add_zero, pow_zero, _root_.mul_one]
        | succ b ih => rw [← Nat.add_assoc, pow_succ, pow_succ, ih]; ring1
      rwa [hSplit k k] at hAnti
    have hNqn : (n : Rational) * (ρ / R) ^ n ≤ 2 / (1 - ρ / R) * (ρ / R) ^ k := by
      have h1 := Arithmetic.mul_le_mul_direct hNLe hPowSplit
        (Arithmetic.pow_nonneg_direct hq0 n)
        (Arithmetic.mul_nonneg_direct (by decide +kernel) (natCast_le_direct (Nat.zero_le (k + 1))))
      have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct (succ_mul_pow_le hq0 hq1 k)
        (by decide +kernel : (0 : Rational) ≤ 2)
      have h3 := Arithmetic.mul_le_mul_of_nonneg_right_direct h2 (Arithmetic.pow_nonneg_direct hq0 k)
      have hEq1 : 2 * ((k + 1 : Nat) : Rational) * ((ρ / R) ^ k * (ρ / R) ^ k) =
          2 * (((k + 1 : Nat) : Rational) * (ρ / R) ^ k) * (ρ / R) ^ k := by ring1
      have hEq2 : 2 * (1 / (1 - ρ / R)) = 2 / (1 - ρ / R) := by
        apply mul_right_cancel_of_ne h1q.ne'
        rw [div_mul_cancel_of_ne 2 _ h1q.ne']
        calc 2 * (1 / (1 - ρ / R)) * (1 - ρ / R) = 2 * (1 / (1 - ρ / R) * (1 - ρ / R)) := by ring1
          _ = 2 * 1 := by rw [div_mul_cancel_of_ne 1 _ h1q.ne']
          _ = 2 := by ring1
      rw [hEq1] at h1; rw [hEq2] at h3
      exact Basic.le_trans _ _ _ h1 h3
    have hFinal : (n : Rational) * (M12 * (ρ / R) ^ n / (1 - ρ / R)) ≤ eps / 3 := by
      have hEqL : (n : Rational) * (M12 * (ρ / R) ^ n / (1 - ρ / R)) =
          M12 / (1 - ρ / R) * ((n : Rational) * (ρ / R) ^ n) := by
        apply mul_right_cancel_of_ne h1q.ne'
        calc (n : Rational) * (M12 * (ρ / R) ^ n / (1 - ρ / R)) * (1 - ρ / R)
            = (n : Rational) * (M12 * (ρ / R) ^ n / (1 - ρ / R) * (1 - ρ / R)) := by ring1
          _ = (n : Rational) * (M12 * (ρ / R) ^ n) := by rw [div_mul_cancel_of_ne _ _ h1q.ne']
          _ = (M12 / (1 - ρ / R) * (1 - ρ / R)) * ((n : Rational) * (ρ / R) ^ n) := by
              rw [div_mul_cancel_of_ne M12 _ h1q.ne']; ring1
          _ = M12 / (1 - ρ / R) * ((n : Rational) * (ρ / R) ^ n) * (1 - ρ / R) := by ring1
      have hEqR : M12 / (1 - ρ / R) * (2 / (1 - ρ / R) * (ρ / R) ^ k) = C1 * (ρ / R) ^ k := by
        apply mul_right_cancel_of_ne h1q2.ne'
        change M12 / (1 - ρ / R) * (2 / (1 - ρ / R) * (ρ / R) ^ k) * (1 - ρ / R) ^ 2 =
          2 * M12 / (1 - ρ / R) ^ 2 * (ρ / R) ^ k * (1 - ρ / R) ^ 2
        calc M12 / (1 - ρ / R) * (2 / (1 - ρ / R) * (ρ / R) ^ k) * (1 - ρ / R) ^ 2
            = (M12 / (1 - ρ / R) * (1 - ρ / R)) * (2 / (1 - ρ / R) * (1 - ρ / R)) * (ρ / R) ^ k := by
                ring1
          _ = M12 * 2 * (ρ / R) ^ k := by
              rw [div_mul_cancel_of_ne M12 _ h1q.ne', div_mul_cancel_of_ne 2 _ h1q.ne']
          _ = (2 * M12 / (1 - ρ / R) ^ 2 * (1 - ρ / R) ^ 2) * (ρ / R) ^ k := by
              rw [div_mul_cancel_of_ne (2 * M12) _ h1q2.ne']; ring1
          _ = 2 * M12 / (1 - ρ / R) ^ 2 * (ρ / R) ^ k * (1 - ρ / R) ^ 2 := by ring1
      rw [hEqL]
      have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hNqn
        (Field.div_nonneg_direct hM12 h1q.le)
      rw [hEqR] at h1
      have hkGe : geomCutoff (ρ / R) C1 (eps / 3) ≤ k := by omega0
      have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct (pow_antitone_of_le_one hq0 hq1.le hkGe) hC1
      exact Basic.le_trans _ _ _ h1 (Basic.le_trans _ _ _ h2 (geomCutoff_spec (C := C1) hq0 hq1 hEps3))
    exact normLe_of_eqv hEqv (normLe_mono hOuter hFinal)
  -- Bound Piece 2: `|(E1z - partialSum E1 n) * partialSum E2 n| ≤ eps / 3`
  have hP2 : NormLe (ComplexVal.mul (ComplexVal.sub E1z (partialSum E1 z n)) (partialSum E2 z n)) (eps / 3) := by
    have hT := eval_tail_bound E1 z ρ hρ0 hρ1 hb n
    have hq10 : 0 ≤ ρ / E1.radius := Field.div_nonneg_direct hρ0 E1.radius_pos.le
    have hq11 : ρ / E1.radius < 1 := (Field.div_lt_iff_pos E1.radius_pos).mpr (by rwa [_root_.one_mul])
    have h1q1 : 0 < 1 - ρ / E1.radius := Arithmetic.sub_pos_direct hq11
    have hCE1 : 0 ≤ E1.majorant / (1 - ρ / E1.radius) := Field.div_nonneg_direct E1.majorant_nonneg h1q1.le
    rw [mul_div_assoc_rat E1.majorant ((ρ / E1.radius) ^ n) (1 - ρ / E1.radius) h1q1.ne'] at hT
    have hTLe := normLe_mono hT (Basic.le_trans _ _ _
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (pow_antitone_of_le_one hq10 hq11.le (by omega0 : N2 ≤ n)) hCE1)
      (geomCutoff_spec (C := E1.majorant / (1 - ρ / E1.radius)) hq10 hq11 (Field.div_pos_direct hEps3 hK2Pos)))
    have hB2K : NormLe (partialSum E2 z n) K2 :=
      normLe_mono (hB2 n) (by
        have h := Arithmetic.add_le_add_direct (Basic.le_refl (E2.majorant / (1 - ρ / E2.radius)))
          (by decide +kernel : (0 : Rational) ≤ 1)
        rwa [_root_.add_zero] at h)
    have hProd := normLe_mul hTLe hB2K
    rwa [div_mul_cancel_of_ne (eps / 3) K2 hK2Pos.ne'] at hProd
  -- Bound Piece 3: `|E1z * (E2z - partialSum E2 n)| ≤ eps / 3`
  have hP3 : NormLe (ComplexVal.mul E1z (ComplexVal.sub E2z (partialSum E2 z n))) (eps / 3) := by
    have hT := eval_tail_bound E2 z ρ hρ0 hρ2 (hC ▸ hb) n
    have hq20 : 0 ≤ ρ / E2.radius := Field.div_nonneg_direct hρ0 E2.radius_pos.le
    have hq21 : ρ / E2.radius < 1 := (Field.div_lt_iff_pos E2.radius_pos).mpr (by rwa [_root_.one_mul])
    have h1q2' : 0 < 1 - ρ / E2.radius := Arithmetic.sub_pos_direct hq21
    have hCE2 : 0 ≤ E2.majorant / (1 - ρ / E2.radius) := Field.div_nonneg_direct E2.majorant_nonneg h1q2'.le
    rw [mul_div_assoc_rat E2.majorant ((ρ / E2.radius) ^ n) (1 - ρ / E2.radius) h1q2'.ne'] at hT
    have hTLe := normLe_mono hT (Basic.le_trans _ _ _
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (pow_antitone_of_le_one hq20 hq21.le (by omega0 : N3 ≤ n)) hCE2)
      (geomCutoff_spec (C := E2.majorant / (1 - ρ / E2.radius)) hq20 hq21 (Field.div_pos_direct hEps3 hK3Pos)))
    have hB1K : NormLe E1z K3 :=
      normLe_mono hB1 (by
        have h := Arithmetic.add_le_add_direct (Basic.le_refl (E1.majorant / (1 - ρ / E1.radius)))
          (by decide +kernel : (0 : Rational) ≤ 1)
        rwa [_root_.add_zero] at h)
    have hProd := normLe_mul hB1K hTLe
    have hComm : K3 * (eps / 3 / K3) = eps / 3 := by
      calc K3 * (eps / 3 / K3) = eps / 3 / K3 * K3 := by ring1
        _ = eps / 3 := div_mul_cancel_of_ne (eps / 3) K3 hK3Pos.ne'
    rwa [hComm] at hProd
  -- Combine: `partialSum (mul E1 E2) n - E1z * E2z = -P1 - P2 - P3`
  have hTot := normLe_add (normLe_neg hP1) (normLe_add (normLe_neg hP2) (normLe_neg hP3))
  have h3Eps : eps / 3 + (eps / 3 + eps / 3) = eps := by
    have h3Ne : (3 : Rational) ≠ 0 := by decide +kernel
    apply mul_right_cancel_of_ne h3Ne
    calc (eps / 3 + (eps / 3 + eps / 3)) * 3 = eps / 3 * 3 + eps / 3 * 3 + eps / 3 * 3 := by ring1
      _ = eps + eps + eps := by rw [div_mul_cancel_of_ne eps 3 h3Ne]
      _ = eps * 3 := by ring1
  rw [h3Eps] at hTot
  -- Telescoping identity on `ComplexVal`:
  -- `-(P1n*P2n - M_n) + (-( (E1z - P1n)*P2n ) + -(E1z*(E2z - P2n))) ≈ M_n - E1z*E2z`
  have hTele : ∀ A B C D : ComplexVal,
      Eqv (ComplexVal.add (ComplexVal.neg (ComplexVal.sub (ComplexVal.mul A B) C))
            (ComplexVal.add (ComplexVal.neg (ComplexVal.mul (ComplexVal.sub D A) B))
              (ComplexVal.neg (ComplexVal.mul D (ComplexVal.sub E2z B)))))
          (ComplexVal.sub C (ComplexVal.mul D E2z)) := by
    intro A B C D
    have hNegSub : ∀ u v : ComplexVal, Eqv (ComplexVal.neg (ComplexVal.sub u v)) (ComplexVal.sub v u) := by
      intro u v
      have hS : Eqv (ComplexVal.add (ComplexVal.sub v u) (ComplexVal.sub u v)) zero :=
        eqv_trans (add_congr (sub_eqv_add_neg v u) (sub_eqv_add_neg u v))
          (eqv_trans (add_assoc _ _ _)
            (eqv_trans (add_congr (eqv_refl v)
              (eqv_trans (eqv_symm (add_assoc _ _ _))
                (eqv_trans (add_congr (eqv_trans (add_comm _ _) (add_neg_eqv_zero u)) (eqv_refl _))
                  (zero_add _))))
              (add_neg_eqv_zero v)))
      have hL := eqv_trans (add_congr hS (eqv_refl (ComplexVal.neg (ComplexVal.sub u v)))) (zero_add _)
      have hR := eqv_trans (add_assoc (ComplexVal.sub v u) (ComplexVal.sub u v)
          (ComplexVal.neg (ComplexVal.sub u v)))
        (eqv_trans (add_congr (eqv_refl _) (add_neg_eqv_zero _)) (add_zero _))
      exact eqv_trans (eqv_symm hL) hR
    have hSubTele : ∀ u v w : ComplexVal,
        Eqv (ComplexVal.add (ComplexVal.sub u v) (ComplexVal.sub v w)) (ComplexVal.sub u w) := by
      intro u v w
      exact eqv_trans (add_congr (sub_eqv_add_neg u v) (sub_eqv_add_neg v w))
        (eqv_trans (add_assoc u (ComplexVal.neg v) (ComplexVal.add v (ComplexVal.neg w)))
          (eqv_trans (add_congr (eqv_refl u)
            (eqv_trans (eqv_symm (add_assoc _ _ _))
              (eqv_trans (add_congr (eqv_trans (add_comm _ _) (add_neg_eqv_zero v)) (eqv_refl _))
                (zero_add _))))
            (eqv_symm (sub_eqv_add_neg u w))))
    have hT1 := hNegSub (ComplexVal.mul A B) C
    have hT2 : Eqv (ComplexVal.neg (ComplexVal.mul (ComplexVal.sub D A) B))
        (ComplexVal.sub (ComplexVal.mul A B) (ComplexVal.mul D B)) :=
      eqv_trans (neg_congr (right_distrib_sub D A B)) (hNegSub (ComplexVal.mul D B) (ComplexVal.mul A B))
    have hT3 : Eqv (ComplexVal.neg (ComplexVal.mul D (ComplexVal.sub E2z B)))
        (ComplexVal.sub (ComplexVal.mul D B) (ComplexVal.mul D E2z)) :=
      eqv_trans (neg_congr (left_distrib_sub D E2z B)) (hNegSub (ComplexVal.mul D E2z) (ComplexVal.mul D B))
    exact eqv_trans (add_congr hT1 (eqv_trans (add_congr hT2 hT3) (hSubTele _ _ _))) (hSubTele _ _ _)
  exact normLe_of_eqv (hTele (partialSum E1 z n) (partialSum E2 z n)
    (partialSum (mul E1 E2 hC R' hR'0 hR'1 hR'2) z n) E1z) hTot

/-- Formal and analytic derivative `E'` on any shrunk positive radius `R' < R`, with exact
Cauchy majorant `M / (R - R')`. -/
def deriv (E : AnalyticElement) (R' : Rational) (hR'0 : 0 < R') (hR'Lt : R' < E.radius) :
    AnalyticElement where
  center := E.center
  radius := R'
  radius_pos := hR'0
  majorant := E.majorant / (E.radius - R')
  majorant_nonneg := Field.div_nonneg_direct E.majorant_nonneg (Arithmetic.sub_pos_direct hR'Lt).le
  coeff k := ComplexVal.mul (ofRat ((k + 1 : Nat) : Rational)) (E.coeff (k + 1))
  coeff_bound k := by
    have hKPos := natCast_pos_direct (Nat.succ_pos k)
    have hKBound : NormLe (ofRat ((k + 1 : Nat) : Rational)) ((k + 1 : Nat) : Rational) :=
      (normLe_ofGaussian_iff ⟨((k + 1 : Nat) : Rational), 0⟩ hKPos.le).mpr (by
        unfold normSq
        have h0 : ((k + 1 : Nat) : Rational) ^ 2 + (0 : Rational) ^ 2 =
            ((k + 1 : Nat) : Rational) ^ 2 := by ring1
        rw [h0])
    have hProd := normLe_mul hKBound (E.coeff_bound (k + 1))
    apply normLe_mono hProd
    have hq0 : 0 ≤ R' / E.radius := Field.div_nonneg_direct hR'0.le E.radius_pos.le
    have hq1 : R' / E.radius < 1 := (Field.div_lt_iff_pos E.radius_pos).mpr (by rwa [_root_.one_mul])
    have hKey := succ_mul_pow_le hq0 hq1 k
    have hDiffPos : 0 < E.radius - R' := Arithmetic.sub_pos_direct hR'Lt
    have h1qPos : 0 < 1 - R' / E.radius := Arithmetic.sub_pos_direct hq1
    have hR'kPos := Arithmetic.pow_pos_direct hR'0 k
    have hRkPos := Arithmetic.pow_pos_direct E.radius_pos k
    have hRk1Pos := Arithmetic.pow_pos_direct E.radius_pos (k + 1)
    apply (Field.le_div_iff_pos hR'kPos).mpr
    have hScaled := Arithmetic.mul_le_mul_of_nonneg_left_direct hKey
      (Field.div_nonneg_direct E.majorant_nonneg E.radius_pos.le)
    have hL : ((k + 1 : Nat) : Rational) * (E.majorant / E.radius ^ (k + 1)) * R' ^ k =
        E.majorant / E.radius * (((k + 1 : Nat) : Rational) * (R' / E.radius) ^ k) := by
      apply mul_right_cancel_of_ne hRk1Pos.ne'
      have hPowDiv : ∀ m : Nat, (R' / E.radius) ^ m * E.radius ^ m = R' ^ m := fun m => by
        induction m with
        | zero => rw [pow_zero, pow_zero, pow_zero, _root_.mul_one]
        | succ m ih =>
            rw [pow_succ, pow_succ, pow_succ]
            calc (R' / E.radius) ^ m * (R' / E.radius) * (E.radius ^ m * E.radius)
                = ((R' / E.radius) ^ m * E.radius ^ m) * (R' / E.radius * E.radius) := by ring1
              _ = R' ^ m * R' := by rw [ih, div_mul_cancel_of_ne R' E.radius E.radius_pos.ne']
      calc ((k + 1 : Nat) : Rational) * (E.majorant / E.radius ^ (k + 1)) * R' ^ k * E.radius ^ (k + 1)
          = ((k + 1 : Nat) : Rational) * (E.majorant / E.radius ^ (k + 1) * E.radius ^ (k + 1)) * R' ^ k := by
              ring1
        _ = ((k + 1 : Nat) : Rational) * E.majorant * R' ^ k := by
            rw [div_mul_cancel_of_ne E.majorant _ hRk1Pos.ne']
        _ = ((k + 1 : Nat) : Rational) * (E.majorant / E.radius * E.radius) *
              ((R' / E.radius) ^ k * E.radius ^ k) := by
            rw [div_mul_cancel_of_ne E.majorant E.radius E.radius_pos.ne', hPowDiv k]
        _ = E.majorant / E.radius * (((k + 1 : Nat) : Rational) * (R' / E.radius) ^ k) *
              E.radius ^ (k + 1) := by rw [pow_succ]; ring1
    have hR : E.majorant / E.radius * (1 / (1 - R' / E.radius)) = E.majorant / (E.radius - R') := by
      have hRel : E.radius * (1 - R' / E.radius) = E.radius - R' := by
        calc E.radius * (1 - R' / E.radius) = E.radius - (R' / E.radius * E.radius) := by ring1
          _ = E.radius - R' := by rw [div_mul_cancel_of_ne R' E.radius E.radius_pos.ne']
      apply mul_right_cancel_of_ne hDiffPos.ne'
      rw [div_mul_cancel_of_ne E.majorant (E.radius - R') hDiffPos.ne', ← hRel]
      calc E.majorant / E.radius * (1 / (1 - R' / E.radius)) * (E.radius * (1 - R' / E.radius))
          = (E.majorant / E.radius * E.radius) * (1 / (1 - R' / E.radius) * (1 - R' / E.radius)) := by ring1
        _ = E.majorant * 1 := by
            rw [div_mul_cancel_of_ne E.majorant E.radius E.radius_pos.ne',
                div_mul_cancel_of_ne 1 _ h1qPos.ne']
        _ = E.majorant := by ring1
    rw [hL, ← hR]
    exact hScaled

/-- Center of `deriv`. -/
@[simp] theorem deriv_center (E : AnalyticElement) (R' : Rational) (hR'0 : 0 < R') (hR'Lt : R' < E.radius) :
    (deriv E R' hR'0 hR'Lt).center = E.center := by rfl

/-- Radius of `deriv`. -/
@[simp] theorem deriv_radius (E : AnalyticElement) (R' : Rational) (hR'0 : 0 < R') (hR'Lt : R' < E.radius) :
    (deriv E R' hR'0 hR'Lt).radius = R' := by rfl

/-- Coefficients of `deriv`. -/
@[simp] theorem deriv_coeff (E : AnalyticElement) (R' : Rational) (hR'0 : 0 < R') (hR'Lt : R' < E.radius)
    (k : Nat) :
    (deriv E R' hR'0 hR'Lt).coeff k =
      ComplexVal.mul (ofRat ((k + 1 : Nat) : Rational)) (E.coeff (k + 1)) := by rfl

/-- Constructive antiderivative of `E` on the exact same disk `D(c, R)` with constant term `c0`. -/
def antideriv (E : AnalyticElement) (c0 : ComplexVal) (B0 : Rational) (hB0 : NormLe c0 B0) :
    AnalyticElement where
  center := E.center
  radius := E.radius
  radius_pos := E.radius_pos
  majorant := B0 + E.majorant * E.radius
  majorant_nonneg := rat_add_nonneg hB0.1 (Arithmetic.mul_nonneg_direct E.majorant_nonneg E.radius_pos.le)
  coeff
    | 0 => c0
    | k + 1 => ComplexVal.mul (ofRat (1 / ((k + 1 : Nat) : Rational))) (E.coeff k)
  coeff_bound
    | 0 => by
        rw [pow_zero, div_one_eq]
        apply normLe_mono hB0
        have h := Arithmetic.add_le_add_direct (Basic.le_refl B0)
          (Arithmetic.mul_nonneg_direct E.majorant_nonneg E.radius_pos.le)
        rwa [_root_.add_zero] at h
    | k + 1 => by
        have hKPos := natCast_pos_direct (Nat.succ_pos k)
        have hInvPos : 0 < 1 / ((k + 1 : Nat) : Rational) := Field.div_pos_direct (by decide +kernel) hKPos
        have hInvLe1 : 1 / ((k + 1 : Nat) : Rational) ≤ 1 := by
          apply (Field.div_le_iff_pos hKPos).mpr
          rw [_root_.one_mul]
          exact natCast_le_direct (Nat.succ_le_succ (Nat.zero_le k))
        have hC : NormLe (ofRat (1 / ((k + 1 : Nat) : Rational))) 1 :=
          normLe_mono ((normLe_ofGaussian_iff _ hInvPos.le).mpr (by
            unfold normSq
            have h0 : (1 / ((k + 1 : Nat) : Rational)) ^ 2 + (0 : Rational) ^ 2 =
                (1 / ((k + 1 : Nat) : Rational)) ^ 2 := by ring1
            rw [h0])) hInvLe1
        have hP := normLe_mul hC (E.coeff_bound k)
        rw [_root_.one_mul] at hP
        apply normLe_mono hP
        have hRkPos := Arithmetic.pow_pos_direct E.radius_pos k
        have hRk1Pos := Arithmetic.pow_pos_direct E.radius_pos (k + 1)
        have hEq : E.majorant / E.radius ^ k = E.majorant * E.radius / E.radius ^ (k + 1) := by
          apply mul_right_cancel_of_ne hRk1Pos.ne'
          rw [div_mul_cancel_of_ne _ _ hRk1Pos.ne', pow_succ]
          calc E.majorant / E.radius ^ k * (E.radius ^ k * E.radius)
              = (E.majorant / E.radius ^ k * E.radius ^ k) * E.radius := by ring1
            _ = E.majorant * E.radius := by rw [div_mul_cancel_of_ne E.majorant _ hRkPos.ne']
        rw [hEq]
        apply (Field.div_le_iff_pos hRk1Pos).mpr
        have h1 := Arithmetic.add_le_add_direct hB0.1 (Basic.le_refl (E.majorant * E.radius))
        rw [_root_.zero_add] at h1
        rwa [div_mul_cancel_of_ne (B0 + E.majorant * E.radius) _ hRk1Pos.ne']

/-- Center of `antideriv`. -/
@[simp] theorem antideriv_center (E : AnalyticElement) (c0 : ComplexVal) (B0 : Rational) (hB0 : NormLe c0 B0) :
    (antideriv E c0 B0 hB0).center = E.center := by rfl

/-- Radius of `antideriv`. -/
@[simp] theorem antideriv_radius (E : AnalyticElement) (c0 : ComplexVal) (B0 : Rational) (hB0 : NormLe c0 B0) :
    (antideriv E c0 B0 hB0).radius = E.radius := by rfl

/-- Differentiating `antideriv E` recovers `E` coefficientwise. -/
theorem deriv_antideriv (E : AnalyticElement) (c0 : ComplexVal) (B0 : Rational) (hB0 : NormLe c0 B0)
    (R' : Rational) (hR'0 : 0 < R') (hR'Lt : R' < E.radius) :
    CoeffEqv (deriv (antideriv E c0 B0 hB0) R' hR'0 (castLt hR'Lt (antideriv_radius E c0 B0 hB0).symm))
      (restrict E R' hR'0 hR'Lt.le) := by
  refine ⟨rfl, ?_⟩
  intro k
  change Eqv (ComplexVal.mul (ofRat ((k + 1 : Nat) : Rational))
    (ComplexVal.mul (ofRat (1 / ((k + 1 : Nat) : Rational))) (E.coeff k))) (E.coeff k)
  have hKPos := natCast_pos_direct (Nat.succ_pos k)
  have hProd : (⟨((k + 1 : Nat) : Rational), 0⟩ : Canonical) * ⟨1 / ((k + 1 : Nat) : Rational), 0⟩ = 1 := by
    apply ext
    · change ((k + 1 : Nat) : Rational) * (1 / ((k + 1 : Nat) : Rational)) - 0 * 0 = 1
      calc ((k + 1 : Nat) : Rational) * (1 / ((k + 1 : Nat) : Rational)) - 0 * 0
          = 1 / ((k + 1 : Nat) : Rational) * ((k + 1 : Nat) : Rational) := by ring1
        _ = 1 := div_mul_cancel_of_ne 1 ((k + 1 : Nat) : Rational) hKPos.ne'
    · change ((k + 1 : Nat) : Rational) * 0 + 0 * (1 / ((k + 1 : Nat) : Rational)) = 0
      ring1
  exact eqv_trans (eqv_symm (mul_assoc _ _ _))
    (eqv_trans (mul_congr (eqv_trans (eqv_symm (ofGaussian_mul _ _)) (by rw [hProd]; exact eqv_refl one))
      (eqv_refl _)) (one_mul _))

-- ============================================================================
-- Multiplicative inverse `inv` of an AnalyticElement (pure structural recursion)
-- ============================================================================

/-- Structurally recursive prefix table computing the power-series reciprocal coefficients `b_n`. -/
private def invCoeffFn (a : Nat → ComplexVal) (a0Inv : ComplexVal) : Nat → (Nat → ComplexVal)
  | 0 => fun _ => a0Inv
  | n + 1 =>
      let prev := invCoeffFn a a0Inv n
      let next := ComplexVal.neg (ComplexVal.mul a0Inv
        (prefixSum (fun j => ComplexVal.mul (a (j + 1)) (prev (n - j))) (n + 1)))
      fun k => if k ≤ n then prev k else next

/-- `n`-th coefficient of the reciprocal power series `1 / ∑ a_k z^k`. -/
private def invCoeff (a : Nat → ComplexVal) (a0Inv : ComplexVal) (n : Nat) : ComplexVal :=
  invCoeffFn a a0Inv n n

private theorem invCoeffFn_stable (a : Nat → ComplexVal) (a0Inv : ComplexVal) :
    ∀ n k : Nat, k ≤ n → invCoeffFn a a0Inv n k = invCoeff a a0Inv k
  | 0, k, hk => by
      have hk0 : k = 0 := by omega0
      subst hk0; rfl
  | n + 1, k, hk => by
      by_cases hkn : k ≤ n
      · change (if k ≤ n then invCoeffFn a a0Inv n k else _) = invCoeff a a0Inv k
        rw [ite_eq_left hkn]
        exact invCoeffFn_stable a a0Inv n k hkn
      · have hEq : k = n + 1 := by omega0
        subst hEq; rfl

private theorem invCoeff_succ_eqv (a : Nat → ComplexVal) (a0Inv : ComplexVal) (n : Nat) :
    Eqv (invCoeff a a0Inv (n + 1))
      (ComplexVal.neg (ComplexVal.mul a0Inv
        (prefixSum (fun j => ComplexVal.mul (a (j + 1)) (invCoeff a a0Inv (n - j))) (n + 1)))) := by
  change Eqv (if n + 1 ≤ n then _ else _) _
  have hNot : ¬ (n + 1 ≤ n) := by omega0
  rw [ite_eq_right hNot]
  exact neg_congr (mul_congr (eqv_refl a0Inv) (prefixSum_congr_lt (n + 1) (fun j hj => by
    rw [invCoeffFn_stable a a0Inv n (n - j) (by omega0)]
    exact eqv_refl _)))

/-- Multiplicative inverse `1 / E` of an `AnalyticElement` whose constant term satisfies
`NormGe (E.coeff 0) δ` (`0 < δ`), certified on `D(c, R * δ / (δ + M))` with majorant `1 / δ`. -/
def inv (E : AnalyticElement) (δ : Rational) (hδ : 0 < δ) (hGe : NormGe (E.coeff 0) δ) :
    AnalyticElement where
  center := E.center
  radius := E.radius * δ / (δ + E.majorant)
  radius_pos := Field.div_pos_direct (Arithmetic.mul_pos_direct E.radius_pos hδ)
    (hδ.trans_le (by
      have h := Arithmetic.add_le_add_direct (Basic.le_refl δ) E.majorant_nonneg
      rwa [_root_.add_zero] at h))
  majorant := 1 / δ
  majorant_nonneg := (Field.div_pos_direct (by decide +kernel) hδ).le
  coeff n := invCoeff E.coeff (ComplexVal.inv (E.coeff 0) δ hδ hGe) n
  coeff_bound := by
    set a0Inv := ComplexVal.inv (E.coeff 0) δ hδ hGe
    set R' := E.radius * δ / (δ + E.majorant)
    have hδM : 0 < δ + E.majorant := hδ.trans_le (by
      have h := Arithmetic.add_le_add_direct (Basic.le_refl δ) E.majorant_nonneg
      rwa [_root_.add_zero] at h)
    have hR'Pos : 0 < R' := Field.div_pos_direct (Arithmetic.mul_pos_direct E.radius_pos hδ) hδM
    set u := 1 / E.radius
    set v := 1 / R'
    have huPos : 0 < u := Field.div_pos_direct (by decide +kernel) E.radius_pos
    have hvPos : 0 < v := Field.div_pos_direct (by decide +kernel) hR'Pos
    have hVu : v - u = E.majorant / δ * u := by
      have hDenPos := Arithmetic.mul_pos_direct E.radius_pos hδ
      have hvEq : v = (δ + E.majorant) / (E.radius * δ) := by
        apply mul_right_cancel_of_ne hR'Pos.ne'
        rw [div_mul_cancel_of_ne 1 R' hR'Pos.ne']
        symm
        calc (δ + E.majorant) / (E.radius * δ) * (E.radius * δ / (δ + E.majorant))
            = ((δ + E.majorant) / (E.radius * δ) * (E.radius * δ)) / (δ + E.majorant) := by
                simp only [div_eq_mul_inv_direct]; ring1
          _ = (δ + E.majorant) / (δ + E.majorant) := by
                rw [div_mul_cancel_of_ne (δ + E.majorant) _ hDenPos.ne']
          _ = 1 := by
                apply mul_right_cancel_of_ne hδM.ne'
                rw [div_mul_cancel_of_ne (δ + E.majorant) (δ + E.majorant) hδM.ne', _root_.one_mul]
      rw [hvEq]
      apply mul_right_cancel_of_ne hDenPos.ne'
      calc ((δ + E.majorant) / (E.radius * δ) - 1 / E.radius) * (E.radius * δ)
          = (δ + E.majorant) / (E.radius * δ) * (E.radius * δ) - (1 / E.radius * E.radius) * δ := by ring1
        _ = (δ + E.majorant) - 1 * δ := by
            rw [div_mul_cancel_of_ne _ _ hDenPos.ne', div_mul_cancel_of_ne 1 E.radius E.radius_pos.ne']
        _ = E.majorant := by ring1
        _ = (E.majorant / δ * δ) * (1 / E.radius * E.radius) := by
            rw [div_mul_cancel_of_ne E.majorant δ hδ.ne', div_mul_cancel_of_ne 1 E.radius E.radius_pos.ne']
            ring1
        _ = E.majorant / δ * (1 / E.radius) * (E.radius * δ) := by ring1
    -- Clean structural induction on `N`: `∀ m ≤ N, NormLe (invCoeff E.coeff a0Inv m) ((1 / δ) * v ^ m)`
    have hStrong : ∀ N : Nat, ∀ m : Nat, m ≤ N →
        NormLe (invCoeff E.coeff a0Inv m) ((1 / δ) * v ^ m) := by
      intro N
      induction N with
      | zero =>
          intro m hm
          have hm0 : m = 0 := by omega0
          subst hm0
          rw [pow_zero, _root_.mul_one]
          exact normLe_inv hδ hGe
      | succ N ih =>
          intro m hm
          by_cases hmN : m ≤ N
          · exact ih m hmN
          · have hmEq : m = N + 1 := by omega0
            subst hmEq
            have hTerm : ∀ j : Nat, j < N + 1 →
                NormLe (ComplexVal.mul (E.coeff (j + 1)) (invCoeff E.coeff a0Inv (N - j)))
                  (E.majorant * (1 / δ) * (u ^ (j + 1) * v ^ (N - j))) := by
              intro j hj
              have hA := E.coeff_bound (j + 1)
              have hB := ih (N - j) (by omega0)
              have hP := normLe_mul hA hB
              have hEq : E.majorant / E.radius ^ (j + 1) * ((1 / δ) * v ^ (N - j)) =
                  E.majorant * (1 / δ) * (u ^ (j + 1) * v ^ (N - j)) := by
                have hRkPos := Arithmetic.pow_pos_direct E.radius_pos (j + 1)
                apply mul_right_cancel_of_ne hRkPos.ne'
                have hPow1 : ∀ k : Nat, u ^ k * E.radius ^ k = 1 := fun k => by
                  induction k with
                  | zero => rw [pow_zero, pow_zero, _root_.mul_one]
                  | succ r ihr =>
                      rw [pow_succ, pow_succ]
                      calc u ^ r * u * (E.radius ^ r * E.radius)
                          = (u ^ r * E.radius ^ r) * (u * E.radius) := by ring1
                        _ = 1 * 1 := by rw [ihr, div_mul_cancel_of_ne 1 E.radius E.radius_pos.ne']
                        _ = 1 := by ring1
                calc E.majorant / E.radius ^ (j + 1) * ((1 / δ) * v ^ (N - j)) * E.radius ^ (j + 1)
                    = (E.majorant / E.radius ^ (j + 1) * E.radius ^ (j + 1)) * ((1 / δ) * v ^ (N - j)) := by
                        ring1
                  _ = E.majorant * ((1 / δ) * v ^ (N - j)) := by
                        rw [div_mul_cancel_of_ne E.majorant _ hRkPos.ne']
                  _ = E.majorant * (1 / δ) * ((u ^ (j + 1) * E.radius ^ (j + 1)) * v ^ (N - j)) := by
                        rw [hPow1 (j + 1)]; ring1
                  _ = E.majorant * (1 / δ) * (u ^ (j + 1) * v ^ (N - j)) * E.radius ^ (j + 1) := by ring1
              rwa [hEq] at hP
            have hSum := normLe_prefixSum _
              (fun j => E.majorant * (1 / δ) * (u ^ (j + 1) * v ^ (N - j))) (N + 1) hTerm
            have hMul := normLe_neg (normLe_mul (normLe_inv hδ hGe) hSum)
            have hBound := normLe_of_eqv (eqv_symm (invCoeff_succ_eqv E.coeff a0Inv N)) hMul
            apply normLe_mono hBound
            rw [← Prefix.coordinateSum_scale_left]
            have hShiftU : Prefix.coordinateSum (fun j => u ^ (j + 1) * v ^ (N - j)) (N + 1) =
                u * Prefix.coordinateSum (fun j => u ^ j * v ^ (N - j)) (N + 1) := by
              rw [Prefix.coordinateSum_scale_left]
              apply Prefix.coordinateSum_congr
              intro j; rw [pow_succ]; ring1
            rw [hShiftU]
            have hEqT : 1 / δ * (E.majorant * (1 / δ) *
                  (u * Prefix.coordinateSum (fun j => u ^ j * v ^ (N - j)) (N + 1))) =
                1 / δ * ((v - u) * Prefix.coordinateSum (fun j => u ^ j * v ^ (N - j)) (N + 1)) := by
              rw [hVu]
              have hMδ : E.majorant * (1 / δ) = E.majorant / δ := by
                apply mul_right_cancel_of_ne hδ.ne'
                rw [div_mul_cancel_of_ne E.majorant δ hδ.ne']
                calc E.majorant * (1 / δ) * δ = E.majorant * (1 / δ * δ) := by ring1
                  _ = E.majorant * 1 := by rw [div_mul_cancel_of_ne 1 δ hδ.ne']
                  _ = E.majorant := by ring1
              rw [hMδ]; ring1
            rw [hEqT, telescoping_pow_sum u v N]
            apply Arithmetic.mul_le_mul_of_nonneg_left_direct _
              (Field.div_pos_direct (by decide +kernel) hδ).le
            have h := Arithmetic.add_le_add_direct
              (Basic.le_refl (v ^ (N + 1) - u ^ (N + 1))) (Arithmetic.pow_nonneg_direct huPos.le (N + 1))
            rw [_root_.add_zero] at h
            have hR : v ^ (N + 1) - u ^ (N + 1) + u ^ (N + 1) = v ^ (N + 1) := by ring1
            rwa [hR] at h
    intro n
    have hRes := hStrong n n (Nat.le_refl n)
    have hEq : 1 / δ * v ^ n = 1 / δ / R' ^ n := by
      have hR'nPos := Arithmetic.pow_pos_direct hR'Pos n
      apply mul_right_cancel_of_ne hR'nPos.ne'
      rw [div_mul_cancel_of_ne (1 / δ) (R' ^ n) hR'nPos.ne']
      have hPow1 : ∀ k : Nat, v ^ k * R' ^ k = 1 := fun k => by
        induction k with
        | zero => rw [pow_zero, pow_zero, _root_.mul_one]
        | succ m ih =>
            rw [pow_succ, pow_succ]
            calc v ^ m * v * (R' ^ m * R') = (v ^ m * R' ^ m) * (v * R') := by ring1
              _ = 1 * 1 := by rw [ih, div_mul_cancel_of_ne 1 R' hR'Pos.ne']
              _ = 1 := by ring1
      calc 1 / δ * v ^ n * R' ^ n = 1 / δ * (v ^ n * R' ^ n) := by ring1
        _ = 1 / δ * 1 := by rw [hPow1 n]
        _ = 1 / δ := by ring1
    rwa [hEq] at hRes

/-- Center of `inv`. -/
@[simp] theorem inv_center (E : AnalyticElement) (δ : Rational) (hδ : 0 < δ) (hGe : NormGe (E.coeff 0) δ) :
    (inv E δ hδ hGe).center = E.center := by rfl

/-- Radius of `inv`. -/
@[simp] theorem inv_radius (E : AnalyticElement) (δ : Rational) (hδ : 0 < δ) (hGe : NormGe (E.coeff 0) δ) :
    (inv E δ hδ hGe).radius = E.radius * δ / (δ + E.majorant) := by rfl

/-- The convergence radius of `inv E` never exceeds `E.radius`. -/
theorem inv_radius_le (E : AnalyticElement) (δ : Rational) (hδ : 0 < δ) (hGe : NormGe (E.coeff 0) δ) :
    (inv E δ hδ hGe).radius ≤ E.radius := by
  rw [inv_radius]
  have hDenPos : 0 < δ + E.majorant := by
    have h := Arithmetic.add_lt_add_right_direct hδ E.majorant
    rw [_root_.zero_add] at h
    exact E.majorant_nonneg.trans_lt h
  apply (Field.div_le_iff_pos hDenPos).mpr
  have hLe : δ ≤ δ + E.majorant := by
    have h := Arithmetic.add_le_add_direct (Basic.le_refl δ) E.majorant_nonneg
    rwa [_root_.add_zero] at h
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct hLe E.radius_pos.le

/-- Exact multiplicative inverse law for `AnalyticElement`:
the Cauchy product `mul E (inv E δ hδ hGe)` is coefficientwise equivalent to `1`. -/
theorem mul_inv_coeffEqv_one (E : AnalyticElement) (δ : Rational) (hδ : 0 < δ)
    (hGe : NormGe (E.coeff 0) δ)
    (R' : Rational) (hR'0 : 0 < R')
    (hR'2 : R' < (inv E δ hδ hGe).radius) :
    CoeffEqv (mul E (inv E δ hδ hGe) (inv_center E δ hδ hGe).symm R' hR'0
        (hR'2.trans_le (inv_radius_le E δ hδ hGe)) hR'2)
      (const E.center R' hR'0 one 1 normLe_one) := by
  refine ⟨rfl, ?_⟩
  intro n
  cases n with
  | zero =>
      change Eqv (ComplexVal.add zero (ComplexVal.mul (E.coeff 0) (ComplexVal.inv (E.coeff 0) δ hδ hGe))) one
      exact eqv_trans (zero_add _) (mul_inv_eqv_one hδ hGe)
  | succ m =>
      change Eqv (prefixSum (fun j => ComplexVal.mul (E.coeff j)
          (invCoeff E.coeff (ComplexVal.inv (E.coeff 0) δ hδ hGe) (m + 1 - j))) (m + 2)) zero
      rw [show m + 2 = (m + 1) + 1 by omega0]
      have hFront := prefixSum_succ_front (fun j => ComplexVal.mul (E.coeff j)
        (invCoeff E.coeff (ComplexVal.inv (E.coeff 0) δ hδ hGe) (m + 1 - j))) (m + 1)
      set S := prefixSum (fun j => ComplexVal.mul (E.coeff (j + 1))
        (invCoeff E.coeff (ComplexVal.inv (E.coeff 0) δ hδ hGe) (m - j))) (m + 1)
      have hTail : Eqv (prefixSum (fun j => ComplexVal.mul (E.coeff (j + 1))
          (invCoeff E.coeff (ComplexVal.inv (E.coeff 0) δ hδ hGe) (m + 1 - (j + 1)))) (m + 1)) S :=
        prefixSum_congr (fun j => by rw [Nat.succ_sub_succ_eq_sub]; exact eqv_refl _) (m + 1)
      have hHead : Eqv (ComplexVal.mul (E.coeff 0)
          (invCoeff E.coeff (ComplexVal.inv (E.coeff 0) δ hδ hGe) (m + 1))) (ComplexVal.neg S) := by
        have h1 := mul_congr (eqv_refl (E.coeff 0))
          (invCoeff_succ_eqv E.coeff (ComplexVal.inv (E.coeff 0) δ hδ hGe) m)
        have h2 := mul_neg (E.coeff 0) (ComplexVal.mul (ComplexVal.inv (E.coeff 0) δ hδ hGe) S)
        have h3 := neg_congr (eqv_trans (eqv_symm (mul_assoc _ _ _))
          (eqv_trans (mul_congr (mul_inv_eqv_one hδ hGe) (eqv_refl S)) (one_mul S)))
        exact eqv_trans h1 (eqv_trans h2 h3)
      exact eqv_trans hFront (eqv_trans (add_congr hHead hTail)
        (eqv_trans (add_comm (ComplexVal.neg S) S) (add_neg_eqv_zero S)))

/-- Evaluation law for `inv`: `(eval E z) * (eval (inv E) z) ≈ 1` on `D(c, (inv E).radius)`. -/
theorem eval_mul_inv (E : AnalyticElement) (δ : Rational) (hδ : 0 < δ)
    (hGe : NormGe (E.coeff 0) δ)
    (z : ComplexVal) (ρ : Rational) (hρ0 : 0 ≤ ρ)
    (hρLt : ρ < (inv E δ hδ hGe).radius)
    (hb : NormLe (ComplexVal.sub z (ofGaussian E.center)) ρ) :
    Eqv (ComplexVal.mul (eval E z ρ hρ0 (hρLt.trans_le (inv_radius_le E δ hδ hGe)) hb)
          (eval (inv E δ hδ hGe) z ρ hρ0 hρLt (castCenter hb (inv_center E δ hδ hGe).symm))) one := by
  set R' := (ρ + (inv E δ hδ hGe).radius) / 2
  have h2Pos : (0 : Rational) < 2 := by decide +kernel
  have hρR' : ρ < R' := by
    apply (Field.lt_div_iff_pos h2Pos).mpr
    have h1 := Arithmetic.add_lt_add_left_direct hρLt ρ
    have hL : ρ + ρ = ρ * 2 := by ring1
    rwa [hL] at h1
  have hR'0 : 0 < R' := hρ0.trans_lt hρR'
  have hR'2 : R' < (inv E δ hδ hGe).radius := by
    apply (Field.div_lt_iff_pos h2Pos).mpr
    have h1 := Arithmetic.add_lt_add_right_direct hρLt (inv E δ hδ hGe).radius
    have hR : (inv E δ hδ hGe).radius + (inv E δ hδ hGe).radius = (inv E δ hδ hGe).radius * 2 := by ring1
    rwa [hR] at h1
  have hR'1 : R' < E.radius := hR'2.trans_le (inv_radius_le E δ hδ hGe)
  have hMul := eval_mul E (inv E δ hδ hGe) (inv_center E δ hδ hGe).symm R' hR'0 hR'1 hR'2 z ρ hρ0 hρR' hb
  have hCoeff := eval_congr_coeff (mul_inv_coeffEqv_one E δ hδ hGe R' hR'0 hR'2) z
    hρ0 (castLt hρR' (mul_radius _ _ _ _ _ _ _).symm) (castCenter hb (mul_center _ _ _ _ _ _ _).symm)
    hρ0 (castLt hρR' (const_radius _ _ _ _ _ _).symm) (castCenter hb (const_center _ _ _ _ _ _).symm)
  have hConst := eval_const E.center R' hR'0 one 1 normLe_one z ρ hρ0 hρR' hb
  exact eqv_trans (eqv_symm hMul) (eqv_trans hCoeff hConst)

/-- Exact square identity for `sqrtAt`: when `root * root = c`, the Cauchy square of
`sqrtAt c root R hR hRc` is coefficientwise equivalent to `coordElem c R' hR'0`. -/
theorem sqrtAt_sq_coeffEqv (c root : Canonical) (hRoot : root * root = c)
    (R : Rational) (hR : 0 < R) (hRc : R ^ 2 ≤ normSq c)
    (R' : Rational) (hR'0 : 0 < R') (hR'Lt : R' < R) :
    CoeffEqv (mul (sqrtAt c root R hR hRc) (sqrtAt c root R hR hRc) rfl R' hR'0
        (castLt hR'Lt (sqrtAt_radius c root R hR hRc).symm)
        (castLt hR'Lt (sqrtAt_radius c root R hR hRc).symm))
      (coordElem c R' hR'0) := by
  have hcNe : c ≠ 0 := (normSq_inv_le_sq hR hRc).1
  have hCInvMul : c⁻¹ * c = 1 := Canonical.inv_mul_cancel c hcNe
  refine ⟨rfl, ?_⟩
  intro n
  have hConvRat := sqrtBinomCoeff_conv n
  rw [← Prefix.coordinateSum_eq_prefixSum] at hConvRat
  have hTermEq : ∀ j : Nat, j < n + 1 →
      Eqv (ComplexVal.mul ((sqrtAt c root R hR hRc).coeff j) ((sqrtAt c root R hR hRc).coeff (n - j)))
          (ofGaussian (c * (c⁻¹) ^ n * ⟨sqrtBinomCoeff j * sqrtBinomCoeff (n - j), 0⟩)) := by
    intro j hj
    have hPowAdd : (c⁻¹) ^ j * (c⁻¹) ^ (n - j) = (c⁻¹) ^ n := by
      have hS : ∀ a b : Nat, (c⁻¹) ^ a * (c⁻¹) ^ b = (c⁻¹) ^ (a + b) := fun a b => by
        induction b with
        | zero => rw [Nat.add_zero, pow_zero, _root_.mul_one]
        | succ b ih => rw [← Nat.add_assoc, pow_succ, pow_succ, ← ih]; ring1
      rw [hS, Nat.add_sub_of_le (Nat.le_of_lt_succ hj)]
    have hRatMul : (⟨sqrtBinomCoeff j, 0⟩ : Canonical) * ⟨sqrtBinomCoeff (n - j), 0⟩ =
        ⟨sqrtBinomCoeff j * sqrtBinomCoeff (n - j), 0⟩ := by
      apply ext
      · change sqrtBinomCoeff j * sqrtBinomCoeff (n - j) - 0 * 0 = _
        ring1
      · change sqrtBinomCoeff j * 0 + 0 * sqrtBinomCoeff (n - j) = 0
        ring1
    have hG : (root * ⟨sqrtBinomCoeff j, 0⟩ * (c⁻¹) ^ j) *
        (root * ⟨sqrtBinomCoeff (n - j), 0⟩ * (c⁻¹) ^ (n - j)) =
        c * (c⁻¹) ^ n * ⟨sqrtBinomCoeff j * sqrtBinomCoeff (n - j), 0⟩ := by
      set pa := (c⁻¹) ^ j
      set pb := (c⁻¹) ^ (n - j)
      calc _ = (root * root) * (pa * pb) *
            ((⟨sqrtBinomCoeff j, 0⟩ : Canonical) * ⟨sqrtBinomCoeff (n - j), 0⟩) := by ring1
        _ = c * (c⁻¹) ^ n * ⟨sqrtBinomCoeff j * sqrtBinomCoeff (n - j), 0⟩ := by
            rw [hRoot, hPowAdd, hRatMul]
    exact eqv_trans (eqv_symm (ofGaussian_mul _ _)) (by rw [hG]; exact eqv_refl _)
  have hSumEqv : Eqv (prefixSum (fun j => ComplexVal.mul ((sqrtAt c root R hR hRc).coeff j)
        ((sqrtAt c root R hR hRc).coeff (n - j))) (n + 1))
      (ofGaussian (c * (c⁻¹) ^ n *
        ⟨Prefix.coordinateSum (fun j => sqrtBinomCoeff j * sqrtBinomCoeff (n - j)) (n + 1), 0⟩)) := by
    have h1 := prefixSum_congr_lt (n + 1) hTermEq
    have h2 := eqv_symm (prefixSum_ofGaussian
      (fun j => c * (c⁻¹) ^ n * ⟨sqrtBinomCoeff j * sqrtBinomCoeff (n - j), 0⟩) (n + 1))
    have hG : Prefix.sum (fun j => c * (c⁻¹) ^ n * ⟨sqrtBinomCoeff j * sqrtBinomCoeff (n - j), 0⟩) (n + 1) =
        c * (c⁻¹) ^ n *
          ⟨Prefix.coordinateSum (fun j => sqrtBinomCoeff j * sqrtBinomCoeff (n - j)) (n + 1), 0⟩ := by
      rw [← Prefix.mul_sum_left]
      apply congrArg (c * (c⁻¹) ^ n * ·)
      have hEmbed : ∀ (f : Nat → Rational) (m : Nat),
          Prefix.sum (fun j => (⟨f j, 0⟩ : Canonical)) m = ⟨Prefix.coordinateSum f m, 0⟩ := by
        intro f m; induction m with
        | zero => rfl
        | succ m ih =>
            rw [Prefix.sum_succ, Prefix.coordinateSum_succ, ih]
            apply ext
            · rfl
            · change (0 : Rational) + 0 = 0; ring1
      exact hEmbed _ (n + 1)
    rw [hG] at h2
    exact eqv_trans h1 h2
  rw [hConvRat] at hSumEqv
  cases n with
  | zero =>
      have hEq : c * (c⁻¹) ^ 0 * ⟨1, 0⟩ = c := by
        rw [pow_zero]; change c * 1 * 1 = c; ring1
      have hIf0 : (if (0 : Nat) = 0 then (1 : Rational) else if (0 : Nat) = 1 then 1 else 0) = 1 := rfl
      rw [hIf0, hEq] at hSumEqv
      exact hSumEqv
  | succ m =>
      cases m with
      | zero =>
          have hEq : c * (c⁻¹) ^ 1 * ⟨1, 0⟩ = 1 := by
            rw [pow_one]; change c * c⁻¹ * 1 = 1
            calc c * c⁻¹ * 1 = c⁻¹ * c := by ring1
              _ = 1 := hCInvMul
          have hIf : (if (1 : Nat) = 0 then (1 : Rational) else if (1 : Nat) = 1 then 1 else 0) = 1 := rfl
          rw [hIf, hEq] at hSumEqv
          exact hSumEqv
      | succ k =>
          have hIf : (if k + 2 = 0 then (1 : Rational) else if k + 2 = 1 then 1 else 0) = 0 := rfl
          have hEq : c * (c⁻¹) ^ (k + 2) * (⟨0, 0⟩ : Canonical) = 0 := by
            set p := (c⁻¹) ^ (k + 2)
            change c * p * 0 = 0; ring1
          rw [hIf, hEq] at hSumEqv
          exact hSumEqv

/-- Evaluating `sqrtAt c root R` at any point `z` satisfies `(eval z)² ≈ z`. -/
theorem eval_sqrtAt_sq (c root : Canonical) (hRoot : root * root = c)
    (R : Rational) (hR : 0 < R) (hRc : R ^ 2 ≤ normSq c)
    (z : ComplexVal) (ρ : Rational) (hρ0 : 0 ≤ ρ) (hρLt : ρ < R)
    (hb : NormLe (ComplexVal.sub z (ofGaussian c)) ρ) :
    Eqv (ComplexVal.mul
          (eval (sqrtAt c root R hR hRc) z ρ hρ0
            (castLt hρLt (sqrtAt_radius c root R hR hRc).symm)
            (castCenter hb (sqrtAt_center c root R hR hRc).symm))
          (eval (sqrtAt c root R hR hRc) z ρ hρ0
            (castLt hρLt (sqrtAt_radius c root R hR hRc).symm)
            (castCenter hb (sqrtAt_center c root R hR hRc).symm))) z := by
  let E := sqrtAt c root R hR hRc
  set R' := (ρ + R) / 2
  have h2Pos : (0 : Rational) < 2 := by decide +kernel
  have hρR' : ρ < R' := by
    apply (Field.lt_div_iff_pos h2Pos).mpr
    have h1 := Arithmetic.add_lt_add_left_direct hρLt ρ
    have hL : ρ + ρ = ρ * 2 := by ring1
    rwa [hL] at h1
  have hR'0 : 0 < R' := hρ0.trans_lt hρR'
  have hR'R : R' < R := by
    apply (Field.div_lt_iff_pos h2Pos).mpr
    have h1 := Arithmetic.add_lt_add_right_direct hρLt R
    have hR2 : R + R = R * 2 := by ring1
    rwa [hR2] at h1
  have hSq := sqrtAt_sq_coeffEqv c root hRoot R hR hRc R' hR'0 hR'R
  have hMul := eval_mul E E rfl R' hR'0
    (castLt hR'R (sqrtAt_radius c root R hR hRc).symm)
    (castLt hR'R (sqrtAt_radius c root R hR hRc).symm)
    z ρ hρ0 hρR' (castCenter hb (sqrtAt_center c root R hR hRc).symm)
  have hEv1 := eval_congr_point E
    hρ0 (castLt hρLt (sqrtAt_radius c root R hR hRc).symm)
    (castCenter hb (sqrtAt_center c root R hR hRc).symm)
    hρ0 (hρR'.trans (castLt hR'R (sqrtAt_radius c root R hR hRc).symm))
    (castCenter hb (sqrtAt_center c root R hR hRc).symm) (eqv_refl z)
  have hCoeff := eval_congr_coeff hSq z
    hρ0 (castLt hρR' (mul_radius E E rfl R' hR'0 _ _).symm)
    (castCenter hb ((sqrtAt_center c root R hR hRc).symm.trans (mul_center E E rfl R' hR'0 _ _).symm))
    hρ0 (castLt hρR' (coordElem_radius c R' hR'0).symm)
    (castCenter hb (coordElem_center c R' hR'0).symm)
  have hCoord := eval_coordElem c R' hR'0 z ρ hρ0 hρR' hb
  exact eqv_trans (mul_congr hEv1 hEv1) (eqv_trans (eqv_symm hMul) (eqv_trans hCoeff hCoord))

/-- Evaluating `scale q E` equals multiplying `eval E` by `ofGaussian q`. -/
theorem eval_scale (q : Canonical) (E : AnalyticElement) (z : ComplexVal) (ρ : Rational)
    (hρ0 : 0 ≤ ρ) (hρLt : ρ < E.radius) (hb : NormLe (ComplexVal.sub z (ofGaussian E.center)) ρ) :
    Eqv (eval (scale q E) z ρ hρ0 (castLt hρLt (scale_radius q E).symm) (castCenter hb (scale_center q E).symm))
      (ComplexVal.scale q (eval E z ρ hρ0 hρLt hb)) := by
  set R' := (ρ + E.radius) / 2
  have h2Pos : (0 : Rational) < 2 := by decide +kernel
  have hρR' : ρ < R' := by
    apply (Field.lt_div_iff_pos h2Pos).mpr
    have h1 := Arithmetic.add_lt_add_left_direct hρLt ρ
    have hL : ρ + ρ = ρ * 2 := by ring1
    rwa [hL] at h1
  have hR'0 : 0 < R' := hρ0.trans_lt hρR'
  have hR'E : R' < E.radius := by
    apply (Field.div_lt_iff_pos h2Pos).mpr
    have h1 := Arithmetic.add_lt_add_right_direct hρLt E.radius
    have hR : E.radius + E.radius = E.radius * 2 := by ring1
    rwa [hR] at h1
  have hqB : NormLe (ofGaussian q) (1 + normSq q) :=
    (normLe_ofGaussian_iff q (rat_add_nonneg (by decide +kernel) (normSq_nonneg q))).mpr (by
      have hDiff : (1 + normSq q) ^ 2 - normSq q = 1 + normSq q + normSq q * normSq q := by ring1
      exact Arithmetic.le_of_sub_nonneg_direct (hDiff.symm ▸
        rat_add_nonneg (rat_add_nonneg (by decide +kernel) (normSq_nonneg q))
          (Arithmetic.mul_nonneg_direct (normSq_nonneg q) (normSq_nonneg q))))
  set C := const E.center E.radius E.radius_pos (ofGaussian q) (1 + normSq q) hqB
  have hCoeff : CoeffEqv (scale q E)
      (mul C E (const_center _ _ _ _ _ _) R' hR'0 (castLt hR'E (const_radius _ _ _ _ _ _).symm) hR'E) := by
    refine ⟨rfl, ?_⟩
    intro n
    change Eqv (ComplexVal.mul (ofGaussian q) (E.coeff n))
      (prefixSum (fun j => ComplexVal.mul (C.coeff j) (E.coeff (n - j))) (n + 1))
    have hFront := prefixSum_succ_front (fun j => ComplexVal.mul (C.coeff j) (E.coeff (n - j))) n
    rw [Nat.sub_zero] at hFront
    have hTail := prefixSum_eqv_zero (fun j => ComplexVal.mul (C.coeff (j + 1)) (E.coeff (n - (j + 1)))) n
      (fun j _ => zero_mul _)
    exact eqv_symm (eqv_trans hFront (eqv_trans (add_congr (eqv_refl _) hTail) (add_zero _)))
  have h1 := eval_congr_coeff hCoeff z hρ0 (castLt hρLt (scale_radius q E).symm) (castCenter hb (scale_center q E).symm)
    hρ0 (castLt hρR' (mul_radius C E (const_center _ _ _ _ _ _) R' hR'0
      (castLt hR'E (const_radius _ _ _ _ _ _).symm) hR'E).symm)
    (castCenter hb ((const_center _ _ _ _ _ _).symm.trans
      (mul_center C E (const_center _ _ _ _ _ _) R' hR'0
        (castLt hR'E (const_radius _ _ _ _ _ _).symm) hR'E).symm))
  have h2 := eval_mul C E (const_center _ _ _ _ _ _) R' hR'0
    (castLt hR'E (const_radius _ _ _ _ _ _).symm) hR'E z ρ hρ0 hρR' (castCenter hb (const_center _ _ _ _ _ _).symm)
  have h3 := eval_const E.center E.radius E.radius_pos (ofGaussian q) (1 + normSq q) hqB z ρ hρ0 hρLt hb
  exact eqv_trans h1 (eqv_trans h2 (mul_congr h3 (eqv_refl _)))

/-- Exact algebraic identity for `geometric c R hR`:
`(1 - (z - c) / R) * eval (geometric c R hR) z ≈ 1`. -/
theorem eval_geometric_mul (c : Canonical) (R : Rational) (hR : 0 < R)
    (z : ComplexVal) (ρ : Rational) (hρ0 : 0 ≤ ρ) (hρLt : ρ < R)
    (hb : NormLe (ComplexVal.sub z (ofGaussian c)) ρ) :
    Eqv (ComplexVal.mul
          (ComplexVal.sub one (ComplexVal.mul (ofRat (1 / R)) (ComplexVal.sub z (ofGaussian c))))
          (eval (geometric c R hR) z ρ hρ0
            (castLt hρLt (geometric_radius c R hR).symm)
            (castCenter hb (geometric_center c R hR).symm))) one := by
  set R' := (ρ + R) / 2
  have h2Pos : (0 : Rational) < 2 := by decide +kernel
  have hρR' : ρ < R' := by
    apply (Field.lt_div_iff_pos h2Pos).mpr
    have h1 := Arithmetic.add_lt_add_left_direct hρLt ρ
    have hL : ρ + ρ = ρ * 2 := by ring1
    rwa [hL] at h1
  have hR'0 : 0 < R' := hρ0.trans_lt hρR'
  have hR'R : R' < R := by
    apply (Field.div_lt_iff_pos h2Pos).mpr
    have h1 := Arithmetic.add_lt_add_right_direct hρLt R
    have hR2 : R + R = R * 2 := by ring1
    rwa [hR2] at h1
  set L : AnalyticElement := ofPoly c R hR [1, ⟨-(1 / R), 0⟩]
  have hLCoeff : CoeffEqv (mul L (geometric c R hR)
        ((ofPoly_center c R hR _).trans (geometric_center c R hR).symm) R' hR'0
        (castLt hR'R (ofPoly_radius c R hR _).symm) (castLt hR'R (geometric_radius c R hR).symm))
      (const c R' hR'0 one 1 normLe_one) := by
    refine ⟨rfl, ?_⟩
    intro n
    match n with
    | 0 =>
        change Eqv (ComplexVal.add zero (ComplexVal.mul one (ofRat (1 / R ^ 0)))) one
        rw [pow_zero, div_one_eq]
        exact eqv_trans (zero_add _) (mul_one one)
    | m + 1 =>
        change Eqv (prefixSum (fun j => ComplexVal.mul (L.coeff j) (ofRat (1 / R ^ (m + 1 - j)))) (m + 2)) zero
        rw [show m + 2 = (m + 1) + 1 by omega0]
        have h1 := prefixSum_succ_front (fun j => ComplexVal.mul (L.coeff j) (ofRat (1 / R ^ (m + 1 - j)))) (m + 1)
        have h2 := prefixSum_succ_front
          (fun j => ComplexVal.mul (L.coeff (j + 1)) (ofRat (1 / R ^ (m + 1 - (j + 1))))) m
        have hTail : Eqv (prefixSum (fun j => ComplexVal.mul (L.coeff (j + 2))
            (ofRat (1 / R ^ (m + 1 - (j + 2))))) m) zero :=
          prefixSum_eqv_zero _ m (fun j _ => zero_mul _)
        have hT0 : Eqv (ComplexVal.mul (L.coeff 0) (ofRat (1 / R ^ (m + 1 - 0)))) (ofRat (1 / R ^ (m + 1))) := by
          rw [Nat.sub_zero]; exact one_mul _
        have hT1 : Eqv (ComplexVal.mul (L.coeff 1) (ofRat (1 / R ^ (m + 1 - 1))))
            (ComplexVal.neg (ofRat (1 / R ^ (m + 1)))) := by
          rw [show m + 1 - 1 = m by omega0]
          change Eqv (ComplexVal.mul (ofGaussian ⟨-(1 / R), 0⟩) (ofRat (1 / R ^ m))) _
          have hG : (⟨-(1 / R), 0⟩ : Canonical) * ⟨1 / R ^ m, 0⟩ = -(⟨1 / R ^ (m + 1), 0⟩ : Canonical) := by
            apply ext
            · change -(1 / R) * (1 / R ^ m) - 0 * 0 = -(1 / R ^ (m + 1))
              have hRmPos := Arithmetic.pow_pos_direct hR m
              have hRm1Pos := Arithmetic.pow_pos_direct hR (m + 1)
              apply mul_right_cancel_of_ne hRm1Pos.ne'
              rw [pow_succ]
              have hL1 : (-(1 / R) * (1 / R ^ m) - 0 * 0) * (R ^ m * R) =
                  -((1 / R * R) * (1 / R ^ m * R ^ m)) := by ring1
              have hR1 : -(1 / (R ^ m * R)) * (R ^ m * R) = -(1 / (R ^ m * R) * (R ^ m * R)) := by ring1
              rw [hL1, hR1, div_mul_cancel_of_ne 1 R hR.ne', div_mul_cancel_of_ne 1 (R ^ m) hRmPos.ne',
                div_mul_cancel_of_ne 1 (R ^ m * R) (Arithmetic.mul_pos_direct hRmPos hR).ne']
              ring1
            · change -(1 / R) * 0 + 0 * (1 / R ^ m) = -0; ring1
          exact eqv_trans (eqv_symm (ofGaussian_mul _ _))
            (by rw [hG]; exact ofGaussian_neg _)
        exact eqv_trans h1 (eqv_trans (add_congr hT0
          (eqv_trans h2 (eqv_trans (add_congr hT1 hTail) (add_zero _)))) (add_neg_eqv_zero _))
  have hEvalL : Eqv (eval L z ρ hρ0 (castLt hρLt (ofPoly_radius c R hR _).symm)
        (castCenter hb (ofPoly_center c R hR _).symm))
      (ComplexVal.sub one (ComplexVal.mul (ofRat (1 / R)) (ComplexVal.sub z (ofGaussian c)))) := by
    apply ofCauchySeq_eqv_of_tail
    intro eps hEps
    refine ⟨2, ?_⟩
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hApp := prefixSum_append (fun j => ComplexVal.mul (L.coeff j) (pow (ComplexVal.sub z (ofGaussian c)) j)) 2 k
    have hTail := prefixSum_eqv_zero
      (fun i => ComplexVal.mul (L.coeff (2 + i)) (pow (ComplexVal.sub z (ofGaussian c)) (2 + i))) k
      (fun i _ => by
        change Eqv (ComplexVal.mul (ofGaussian (listCoeff [1, ⟨-(1 / R), 0⟩] (2 + i))) _) zero
        rw [listCoeff_ge_length [1, ⟨-(1 / R), 0⟩] (2 + i) (by simp only [List.length]; omega0)]
        exact zero_mul _)
    have hHead : Eqv (partialSum L z 2)
        (ComplexVal.sub one (ComplexVal.mul (ofRat (1 / R)) (ComplexVal.sub z (ofGaussian c)))) := by
      change Eqv (ComplexVal.add (ComplexVal.add zero (ComplexVal.mul one one))
        (ComplexVal.mul (ofGaussian ⟨-(1 / R), 0⟩) (ComplexVal.mul one (ComplexVal.sub z (ofGaussian c))))) _
      have hNeg : Eqv (ofGaussian ⟨-(1 / R), 0⟩) (ComplexVal.neg (ofRat (1 / R))) := by
        have hG : (⟨-(1 / R), 0⟩ : Canonical) = -(⟨1 / R, 0⟩ : Canonical) := by
          apply ext
          · rfl
          · change (0 : Rational) = -0; ring1
        rw [hG]; exact ofGaussian_neg _
      have h0 : Eqv (ComplexVal.add zero (ComplexVal.mul one one)) one := eqv_trans (zero_add _) (mul_one one)
      have h1 : Eqv (ComplexVal.mul (ofGaussian ⟨-(1 / R), 0⟩)
          (ComplexVal.mul one (ComplexVal.sub z (ofGaussian c))))
          (ComplexVal.neg (ComplexVal.mul (ofRat (1 / R)) (ComplexVal.sub z (ofGaussian c)))) :=
        eqv_trans (mul_congr hNeg (one_mul _)) (neg_mul _ _)
      exact eqv_trans (add_congr h0 h1) (eqv_symm (sub_eqv_add_neg _ _))
    have hEq := eqv_trans hApp (eqv_trans (add_congr hHead hTail) (add_zero _))
    exact normLe_mono ((eqv_iff_normLe_sub_zero _ _).mp hEq) hEps.le
  have hMul := eval_mul L (geometric c R hR)
    ((ofPoly_center c R hR _).trans (geometric_center c R hR).symm) R' hR'0
    (castLt hR'R (ofPoly_radius c R hR _).symm) (castLt hR'R (geometric_radius c R hR).symm)
    z ρ hρ0 hρR' (castCenter hb (ofPoly_center c R hR _).symm)
  have hCoeff := eval_congr_coeff hLCoeff z
    hρ0 (castLt hρR' (mul_radius L (geometric c R hR)
      ((ofPoly_center c R hR _).trans (geometric_center c R hR).symm) R' hR'0
      (castLt hR'R (ofPoly_radius c R hR _).symm) (castLt hR'R (geometric_radius c R hR).symm)).symm)
    (castCenter hb ((ofPoly_center c R hR _).symm.trans (mul_center L (geometric c R hR)
      ((ofPoly_center c R hR _).trans (geometric_center c R hR).symm) R' hR'0
      (castLt hR'R (ofPoly_radius c R hR _).symm) (castLt hR'R (geometric_radius c R hR).symm)).symm))
    hρ0 (castLt hρR' (const_radius c R' hR'0 one 1 normLe_one).symm)
    (castCenter hb (const_center c R' hR'0 one 1 normLe_one).symm)
  have hConst := eval_const c R' hR'0 one 1 normLe_one z ρ hρ0 hρR' hb
  exact eqv_trans (mul_congr (eqv_symm hEvalL) (eqv_refl _))
    (eqv_trans (eqv_symm hMul) (eqv_trans hCoeff hConst))

end AnalyticElement

-- ============================================================================
-- Tier 1 → Tier 2 canonical lift (`RatAnalyticElement.toAnalytic`)
-- ============================================================================

namespace RatAnalyticElement

/-- Canonical lift of a purely Gaussian-rational `RatAnalyticElement` to a general
`ComplexVal`-coefficient `AnalyticElement`, preserving center, radius, and majorant. -/
def toAnalytic (E : RatAnalyticElement) : AnalyticElement where
  center := E.center
  radius := E.radius
  radius_pos := E.radius_pos
  majorant := E.majorant
  majorant_nonneg := E.majorant_nonneg
  coeff k := ofGaussian (E.coeff k)
  coeff_bound k :=
    (normLe_ofGaussian_iff (E.coeff k)
      (Field.div_nonneg_direct E.majorant_nonneg (Arithmetic.pow_pos_direct E.radius_pos k).le)).mpr
      (E.coeff_bound k)

/-- Center of `toAnalytic`. -/
@[simp] theorem toAnalytic_center (E : RatAnalyticElement) : E.toAnalytic.center = E.center := by rfl

/-- Radius of `toAnalytic`. -/
@[simp] theorem toAnalytic_radius (E : RatAnalyticElement) : E.toAnalytic.radius = E.radius := by rfl

/-- Majorant of `toAnalytic`. -/
@[simp] theorem toAnalytic_majorant (E : RatAnalyticElement) : E.toAnalytic.majorant = E.majorant := by rfl

/-- Coefficients of `toAnalytic`. -/
@[simp] theorem toAnalytic_coeff (E : RatAnalyticElement) (k : Nat) :
    E.toAnalytic.coeff k = ofGaussian (E.coeff k) := by rfl

/-- Exact coefficientwise equality on `RatAnalyticElement` is equivalent to `CoeffEqv` after lifting. -/
theorem toAnalytic_coeffEq_iff {E1 E2 : RatAnalyticElement} :
    E1.CoeffEq E2 ↔ AnalyticElement.CoeffEqv E1.toAnalytic E2.toAnalytic := by
  constructor
  · intro h
    refine ⟨(toAnalytic_center E1).trans (h.1.trans (toAnalytic_center E2).symm), ?_⟩
    intro k
    rw [toAnalytic_coeff, toAnalytic_coeff, h.2 k]
    exact eqv_refl _
  · intro h
    refine ⟨(toAnalytic_center E1).symm.trans (h.1.trans (toAnalytic_center E2)), ?_⟩
    intro k
    have hk := h.2 k
    rw [toAnalytic_coeff, toAnalytic_coeff] at hk
    exact (eqv_ofGaussian_iff _ _).mp hk

/-- `AllZero` on `RatAnalyticElement` is equivalent to `AllZero` after lifting. -/
theorem toAnalytic_allZero_iff {E : RatAnalyticElement} :
    E.AllZero ↔ E.toAnalytic.AllZero := by
  constructor
  · intro h k
    rw [toAnalytic_coeff, h k]
    exact eqv_refl zero
  · intro h k
    have hk := h k
    rw [toAnalytic_coeff] at hk
    exact (eqv_ofGaussian_iff (E.coeff k) 0).mp hk

/-- Every `ComplexVal` partial sum of `E.toAnalytic` at `ofGaussian z` is equivalent to the exact
Gaussian-rational partial sum `ofGaussian (E.partialSumG z n)`. -/
theorem partialSum_toAnalytic_eqv (E : RatAnalyticElement) (z : Canonical) :
    ∀ n : Nat, Eqv (AnalyticElement.partialSum E.toAnalytic (ofGaussian z) n)
      (ofGaussian (E.partialSumG z n))
  | 0 => eqv_refl zero
  | n + 1 => by
      have ih := partialSum_toAnalytic_eqv E z n
      have hSub : Eqv (ComplexVal.sub (ofGaussian z) (ofGaussian E.toAnalytic.center))
          (ofGaussian (z - E.center)) := by
        rw [toAnalytic_center]
        exact eqv_symm (ofGaussian_sub z E.center)
      have hPow : Eqv (ComplexVal.pow (ComplexVal.sub (ofGaussian z) (ofGaussian E.toAnalytic.center)) n)
          (ofGaussian ((z - E.center) ^ n)) :=
        eqv_trans (pow_congr hSub n) (eqv_symm (ofGaussian_pow (z - E.center) n))
      have hTerm : Eqv (ComplexVal.mul (E.toAnalytic.coeff n)
            (ComplexVal.pow (ComplexVal.sub (ofGaussian z) (ofGaussian E.toAnalytic.center)) n))
          (ofGaussian (E.coeff n * (z - E.center) ^ n)) := by
        rw [toAnalytic_coeff]
        exact eqv_trans (mul_congr (eqv_refl _) hPow) (eqv_symm (ofGaussian_mul _ _))
      change Eqv (ComplexVal.add (AnalyticElement.partialSum E.toAnalytic (ofGaussian z) n) _)
        (ofGaussian (E.partialSumG z n + E.coeff n * (z - E.center) ^ n))
      exact eqv_trans (add_congr ih hTerm) (eqv_symm (ofGaussian_add _ _))

/-- Sharp tail bound comparing `evalG E.toAnalytic z` directly to the exact `ℚ(i)` partial sum
`ofGaussian (E.partialSumG z N)` with exact rational error radius `E.tailBound ρ N`. -/
theorem evalG_toAnalytic_tail_bound (E : RatAnalyticElement) (z : Canonical) (ρ : Rational)
    (hρ0 : 0 ≤ ρ) (hρLt : ρ < E.toAnalytic.radius)
    (hb : normSq (z - E.toAnalytic.center) ≤ ρ ^ 2) (N : Nat) :
    NormLe (ComplexVal.sub (AnalyticElement.evalG E.toAnalytic z ρ hρ0 hρLt hb)
        (ofGaussian (E.partialSumG z N))) (E.tailBound ρ N) := by
  rw [AnalyticElement.evalG_eq_eval]
  have hTail := AnalyticElement.eval_tail_bound E.toAnalytic (ofGaussian z) ρ hρ0 hρLt
    (normLe_of_eqv (ofGaussian_sub z E.toAnalytic.center) ((normLe_ofGaussian_iff _ hρ0).mpr hb)) N
  rw [toAnalytic_majorant, toAnalytic_radius] at hTail
  exact normLe_of_eqv (sub_congr (eqv_refl _) (partialSum_toAnalytic_eqv E z N)) hTail

/-- Direct single-`ofCauchySeq` evaluator for a `RatAnalyticElement` at `z ∈ ℚ(i)`: computes
purely in `ℚ(i)` via `partialSumG` and enters `ComplexVal` only at the outermost limit. -/
def evalRatG (E : RatAnalyticElement) (z : Canonical) (ρ : Rational)
    (hρ0 : 0 ≤ ρ) (hρLt : ρ < E.radius) (hb : normSq (z - E.center) ≤ ρ ^ 2) : ComplexVal :=
  ofCauchySeq (fun n => ofGaussian (E.partialSumG z n)) (fun eps _ => E.evalCutoff ρ eps)
    (fun _ hEps m n hm hn =>
      normLe_of_eqv (ofGaussian_sub (E.partialSumG z m) (E.partialSumG z n))
        ((normLe_ofGaussian_iff _ hEps.le).mpr (E.partialSumG_cauchy z hρ0 hρLt hb hEps hm hn)))

/-- `evalRatG` agrees with `AnalyticElement.evalG E.toAnalytic`. -/
theorem evalRatG_eqv_evalG (E : RatAnalyticElement) (z : Canonical) (ρ : Rational)
    (hρ0 : 0 ≤ ρ) (hρLt : ρ < E.radius) (hb : normSq (z - E.center) ≤ ρ ^ 2) :
    Eqv (E.evalRatG z ρ hρ0 hρLt hb)
      (AnalyticElement.evalG E.toAnalytic z ρ hρ0
        (AnalyticElement.castLt hρLt (toAnalytic_radius E).symm)
        ((toAnalytic_center E).symm ▸ hb)) := by
  rw [AnalyticElement.evalG_eq_eval]
  exact ofCauchySeq_congr (fun n => eqv_symm (partialSum_toAnalytic_eqv E z n))

/-- Lift a purely rational Tier 1 lower-bound certificate directly to `NormGe (evalG E.toAnalytic z) δ`. -/
theorem normGe_evalG_of_partialSumG (E : RatAnalyticElement) (z : Canonical) {ρ δ s : Rational}
    (hρ0 : 0 ≤ ρ) (hρLt : ρ < E.toAnalytic.radius)
    (hb : normSq (z - E.toAnalytic.center) ≤ ρ ^ 2)
    (hδ : 0 ≤ δ) (N : Nat)
    (hMargin : E.tailBound ρ N + δ ≤ s)
    (hLower : s ^ 2 ≤ normSq (E.partialSumG z N)) :
    NormGe (AnalyticElement.evalG E.toAnalytic z ρ hρ0 hρLt hb) δ := by
  have hTail := evalG_toAnalytic_tail_bound E z ρ hρ0 hρLt hb N
  have hTNonneg := tailBound_nonneg E hρ0 (AnalyticElement.castLt hρLt (toAnalytic_radius E)) N
  have hSGe : NormGe (ofGaussian (E.partialSumG z N)) s :=
    (normGe_ofGaussian_iff (E.partialSumG z N) (Basic.le_trans _ _ _ (by
      have h := Arithmetic.add_le_add_direct hTNonneg hδ; rwa [_root_.add_zero] at h) hMargin)).mpr hLower
  have hTailLeS : E.tailBound ρ N ≤ s :=
    Basic.le_trans _ _ _ (by
      have h := Arithmetic.add_le_add_direct (Basic.le_refl (E.tailBound ρ N)) hδ
      rwa [_root_.add_zero] at h) hMargin
  have hSubGe := normGe_sub_of_ge_le hTailLeS hSGe (normLe_sub_symm hTail)
  have hEqv : Eqv (ComplexVal.sub (ofGaussian (E.partialSumG z N))
        (ComplexVal.sub (ofGaussian (E.partialSumG z N)) (AnalyticElement.evalG E.toAnalytic z ρ hρ0 hρLt hb)))
      (AnalyticElement.evalG E.toAnalytic z ρ hρ0 hρLt hb) :=
    eqv_trans (sub_eqv_add_neg _ _)
      (eqv_trans (add_congr (eqv_refl _) (neg_sub _ _))
        (eqv_trans (add_comm _ _)
          (eqv_trans (add_congr (sub_eqv_add_neg _ _) (eqv_refl _))
            (eqv_trans (add_assoc _ _ _)
              (eqv_trans (add_congr (eqv_refl _)
                (eqv_trans (add_comm _ _) (add_neg_eqv_zero _))) (add_zero _))))))
  have hδLe : δ ≤ s - E.tailBound ρ N := by
    have h := Arithmetic.sub_nonneg_direct hMargin
    have hEq : s - (E.tailBound ρ N + δ) = (s - E.tailBound ρ N) - δ := by ring1
    exact Arithmetic.le_of_sub_nonneg_direct (hEq ▸ h)
  exact normGe_mono hδ hδLe (normGe_of_eqv hEqv hSubGe)

/-- `toAnalytic` commutes with `neg`. -/
theorem toAnalytic_neg_coeffEqv (E : RatAnalyticElement) :
    AnalyticElement.CoeffEqv E.neg.toAnalytic (AnalyticElement.neg E.toAnalytic) := by
  refine ⟨by rw [toAnalytic_center, neg_center, AnalyticElement.neg_center, toAnalytic_center], ?_⟩
  intro k
  rw [toAnalytic_coeff, neg_coeff, AnalyticElement.neg_coeff, toAnalytic_coeff]
  exact ofGaussian_neg (E.coeff k)

/-- `toAnalytic` commutes with `add`. -/
theorem toAnalytic_add_coeffEqv (E1 E2 : RatAnalyticElement) (hC : E1.center = E2.center) :
    AnalyticElement.CoeffEqv (E1.add E2 hC).toAnalytic
      (AnalyticElement.add E1.toAnalytic E2.toAnalytic
        ((toAnalytic_center E1).trans (hC.trans (toAnalytic_center E2).symm))) := by
  refine ⟨by rw [toAnalytic_center, add_center, AnalyticElement.add_center, toAnalytic_center], ?_⟩
  intro k
  rw [toAnalytic_coeff, add_coeff, AnalyticElement.add_coeff, toAnalytic_coeff, toAnalytic_coeff]
  exact ofGaussian_add (E1.coeff k) (E2.coeff k)

/-- `toAnalytic` commutes with `mul`. -/
theorem toAnalytic_mul_coeffEqv (E1 E2 : RatAnalyticElement) (hC : E1.center = E2.center)
    (R' : Rational) (hR'0 : 0 < R') (h1 : R' < E1.radius) (h2 : R' < E2.radius) :
    AnalyticElement.CoeffEqv (E1.mul E2 hC R' hR'0 h1 h2).toAnalytic
      (AnalyticElement.mul E1.toAnalytic E2.toAnalytic
        ((toAnalytic_center E1).trans (hC.trans (toAnalytic_center E2).symm)) R' hR'0
        (AnalyticElement.castLt h1 (toAnalytic_radius E1).symm)
        (AnalyticElement.castLt h2 (toAnalytic_radius E2).symm)) := by
  refine ⟨by rw [toAnalytic_center, mul_center, AnalyticElement.mul_center, toAnalytic_center], ?_⟩
  intro n
  rw [toAnalytic_coeff, mul_coeff, AnalyticElement.mul_coeff]
  have h1' := prefixSum_ofGaussian (fun j => E1.coeff j * E2.coeff (n - j)) (n + 1)
  apply eqv_trans h1'
  apply prefixSum_congr_lt
  intro j _
  rw [toAnalytic_coeff, toAnalytic_coeff]
  exact ofGaussian_mul (E1.coeff j) (E2.coeff (n - j))

/-- `toAnalytic` commutes with `deriv`. -/
theorem toAnalytic_deriv_coeffEqv (E : RatAnalyticElement)
    (R' : Rational) (hR'0 : 0 < R') (hR'Lt : R' < E.radius) :
    AnalyticElement.CoeffEqv (E.deriv R' hR'0 hR'Lt).toAnalytic
      (AnalyticElement.deriv E.toAnalytic R' hR'0
        (AnalyticElement.castLt hR'Lt (toAnalytic_radius E).symm)) := by
  refine ⟨by rw [toAnalytic_center, deriv_center, AnalyticElement.deriv_center, toAnalytic_center], ?_⟩
  intro k
  rw [toAnalytic_coeff, deriv_coeff, AnalyticElement.deriv_coeff, toAnalytic_coeff]
  exact ofGaussian_mul _ _

/-- `toAnalytic` commutes with `sqrtAt`. -/
theorem toAnalytic_sqrtAt_coeffEqv (c root : Canonical) (R : Rational) (hR : 0 < R)
    (hRc : R ^ 2 ≤ normSq c) :
    AnalyticElement.CoeffEqv (RatAnalyticElement.sqrtAt c root R hR hRc).toAnalytic
      (AnalyticElement.sqrtAt c root R hR hRc) := by
  refine ⟨by rw [toAnalytic_center, sqrtAt_center, AnalyticElement.sqrtAt_center], ?_⟩
  intro k
  rw [toAnalytic_coeff, sqrtAt_coeff, AnalyticElement.sqrtAt_coeff]
  exact eqv_refl _

/-- `toAnalytic` commutes with `geometric`. -/
theorem toAnalytic_geometric_coeffEqv (c : Canonical) (R : Rational) (hR : 0 < R) :
    AnalyticElement.CoeffEqv (RatAnalyticElement.geometric c R hR).toAnalytic
      (AnalyticElement.geometric c R hR) := by
  refine ⟨by rw [toAnalytic_center, geometric_center, AnalyticElement.geometric_center], ?_⟩
  intro k
  rw [toAnalytic_coeff, geometric_coeff, AnalyticElement.geometric_coeff]
  exact eqv_refl _

end RatAnalyticElement

end

end Purelib.Calculus.Analytic
