module

public import Purelib.Calculus.Analytic.ComplexVal
public import Purelib.Calculus.Analytic.Element
public import Purelib.Calculus.Analytic.RatElement
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.NumberTheory.Dirichlet.ComplexExp
public import Purelib.NumberTheory.Dirichlet.RatSeries
public import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Algebra.Group.Negation
import Purelib.Algebra.NatCast
import Purelib.Calculus.Analytic.Majorant
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

public import Purelib.NumberTheory.Dirichlet.ComplexLog.Horner
public import Purelib.NumberTheory.Dirichlet.ComplexLog.Positive
public import Purelib.NumberTheory.Dirichlet.ComplexLog.Series
import Purelib.Data.Gaussian.Norm.Power.Square

/-! Native CCL logarithms, completely multiplicative Dirichlet powers, and sharp real bounds. -/

namespace Purelib.NumberTheory.Dirichlet

open Purelib.Algebra
open Purelib.Calculus.Analytic
open Purelib.Calculus.Analytic.ComplexVal
open Purelib.Calculus.Analytic.Majorant
open Purelib.Data.Gaussian.Basic (Canonical ext)
open Purelib.Data.Gaussian.Norm.Basic
  (normSq normSq_eq_canonical normSq_nonneg normSq_zero normSq_one normSq_neg normSq_mul)
open Purelib.Data.Nat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct natCast_le_direct)
open Purelib.Data.Rat.Fraction.Field (div_mul_cancel_of_ne mul_right_cancel_of_ne two_halves)
open Purelib.Data.Rat.Fraction.Order

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

open Purelib.Data.Gaussian.Norm.Power (normSq_le_one_add_normSq_sq)

private theorem normSq_real (q : Rational) : normSq (⟨q, 0⟩ : Canonical) = q ^ 2 :=
  Purelib.Data.Gaussian.RationalEmbedding.normSq_realPoint q

private theorem real_mul_real (a b : Rational) :
    (⟨a, 0⟩ : Canonical) * (⟨b, 0⟩ : Canonical) = ⟨a * b, 0⟩ :=
  (Purelib.Data.Gaussian.RationalEmbedding.coordinate_mul a b).symm

private theorem real_pow (q : Rational) : ∀ k : Nat, (⟨q, 0⟩ : Canonical) ^ k = ⟨q ^ k, 0⟩
  | 0 => rfl
  | k + 1 => by rw [pow_succ, pow_succ, real_pow q k, real_mul_real]

private theorem cayley_pos {x : Rational} (nonneg : 0 ≤ x) (small : x < 1) : 0 < (1 + x) / (1 - x) :=
  Field.div_pos_direct (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) nonneg) (Arithmetic.sub_pos_direct small)

/-- Twice the real inverse hyperbolic tangent, read from the positive logarithm at the exact Cayley endpoint. -/
public def twoAtanhVal (x : Rational) (hx0 : 0 ≤ x) (hx1 : x < 1) : ComplexVal :=
  positiveLogVal ((1 + x) / (1 - x)) (cayley_pos hx0 hx1) 0

/-- The sharp native logarithm at a positive Cayley endpoint is real. -/
public theorem twoAtanhVal_isReal (x : Rational) (hx0 : 0 ≤ x) (hx1 : x < 1) : IsRealVal (twoAtanhVal x hx0 hx1) :=
  (positiveLogVal_spec _ (cayley_pos hx0 hx1) 0).1

/-- Exponentiating the native logarithm returns the exact Cayley endpoint. -/
public theorem expVal_twoAtanhVal {x : Rational} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Eqv (expVal (twoAtanhVal x hx0 hx1)) (ofGaussian ⟨(1 + x) / (1 - x), 0⟩) :=
  (positiveLogVal_spec _ (cayley_pos hx0 hx1) 0).2

/-- The native positive logarithm agrees with the rational odd series on its disk of convergence. -/
public theorem twoAtanhVal_eqv_series {x : Rational} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Eqv (twoAtanhVal x hx0 hx1) (twoAtanhSeries x hx0 hx1) :=
  expVal_real_inj (twoAtanhVal_isReal _ hx0 hx1) (twoAtanhSeries_isReal _ hx0 hx1)
    (eqv_trans (expVal_twoAtanhVal hx0 hx1) (eqv_symm (expVal_twoAtanhSeries hx0 hx1)))

/-- Evaluating `twoAtanhRat R` at `⟨x, 0⟩` for any `x < R < 1` agrees with `twoAtanhVal x`. -/
public theorem twoAtanhVal_eqv_eval (x R : Rational) (hx0 : 0 ≤ x) (hxLt : x < R) (hR1 : R < 1) :
    Eqv (twoAtanhVal x hx0 (hxLt.trans hR1))
      (AnalyticElement.eval (twoAtanhRat R (hx0.trans_lt hxLt) hR1).toAnalytic (ofGaussian ⟨x, 0⟩) x hx0
        (by rw [RatAnalyticElement.toAnalytic_radius, twoAtanhRat_radius]; exact hxLt)
        (by
          rw [RatAnalyticElement.toAnalytic_center, twoAtanhRat_center]
          exact normLe_sub_zero_of_normLe ((normLe_ofGaussian_iff ⟨x, 0⟩ hx0).mpr (by rw [normSq_real])))) := by
  exact eqv_trans (twoAtanhVal_eqv_series hx0 _) (twoAtanhSeries_eqv_eval x R hx0 hxLt hR1)

/-- `twoAtanhVal x` depends only on the value `x` (proof irrelevance in `Eqv`). -/
private theorem twoAtanhVal_eq_of_eq {x y : Rational} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hy0 : 0 ≤ y) (hy1 : y < 1) (h : x = y) :
    Eqv (twoAtanhVal x hx0 hx1) (twoAtanhVal y hy0 hy1) := by
  subst h; exact eqv_refl _

/-- `twoAtanhVal 0 ≈ 0`. -/
public theorem twoAtanhVal_zero :
    Eqv (twoAtanhVal 0 (Basic.le_refl 0) (by decide +kernel)) ComplexVal.zero := by
  exact eqv_trans (twoAtanhVal_eqv_series _ _) twoAtanhSeries_zero

private theorem twoAtanhVal_step_bound {t h x : Rational} (ht : 0 ≤ t) (hh : 0 ≤ h)
    (htx : t + h ≤ x) (hx1 : x < 1) :
    NormLe
      (ComplexVal.sub
        (ComplexVal.sub (twoAtanhVal (t + h) (_root_.add_nonneg ht hh) (htx.trans_lt hx1))
          (twoAtanhVal t ht ((Basic.le_trans _ _ _ (by
            have hD : (t + h) - t = h := by ring1
            exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ hh)) htx).trans_lt hx1)))
        (ofGaussian ⟨2 * h / (1 - t ^ 2), 0⟩))
      (2 * h ^ 2 / (1 - x) ^ 2) := by
  exact normLe_of_eqv (sub_congr (sub_congr (eqv_symm (twoAtanhVal_eqv_series _ _))
    (eqv_symm (twoAtanhVal_eqv_series _ _))) (eqv_refl _)) (twoAtanhSeries_step_bound ht hh htx hx1)

private theorem twoAtanhVal_approx_nonneg_real {x : Rational} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (eps : Rational) (hEps : 0 < eps) :
    ∃ r : Rational, 0 ≤ r ∧ NormLe (ComplexVal.sub (twoAtanhVal x hx0 hx1) (ofGaussian ⟨r, 0⟩)) eps := by
  obtain ⟨r, hr, bound⟩ := twoAtanhSeries_approx_nonneg_real hx0 hx1 eps hEps
  exact ⟨r, hr, normLe_of_eqv (sub_congr (eqv_symm (twoAtanhVal_eqv_series _ _)) (eqv_refl _)) bound⟩

/-- Every local Horner readback agrees with the automatically charted logarithm at its positive Cayley endpoint. -/
public theorem twoAtanhVal_horner_readback (x : Rational) (nonneg : 0 ≤ x)
    (safe : Purelib.Data.Gaussian.Norm.Basic.normSq (Purelib.Data.Gaussian.RationalEmbedding.realPoint x) ≤ 1 / 9)
    (bits : Nat) : Eqv (localLogVal x safe bits) (twoAtanhVal x nonneg (real_lt_one_of_safe safe)) :=
  eqv_trans (twoAtanhSeries_horner_readback x nonneg safe bits)
    (eqv_symm (twoAtanhVal_eqv_series nonneg (real_lt_one_of_safe safe)))

/-! ### Natural logarithm `logNat` and completely multiplicative Dirichlet powers `natPow` -/

/-- The native logarithm of a positive integer, charted at its rational Cayley argument. -/
public def logNat (n : Nat) (hn : 1 ≤ n) : ComplexVal :=
  twoAtanhVal (natLogArg n) (natLogArg_bounds hn).1 (natLogArg_bounds hn).2

private theorem positiveLogVal_eq {a b : Rational} (ha : 0 < a) (hb : 0 < b) (same : a = b) (bits : Nat) :
    positiveLogVal a ha bits = positiveLogVal b hb bits := by
  cases same
  rfl

/-- The natural logarithm reads exactly the automatic positive CCL channel of the original integer. -/
public theorem logNat_eq_positiveLogVal (n : Nat) (hn : 1 ≤ n) :
    logNat n hn = positiveLogVal (n : Rational) (natCast_pos_direct hn) 0 := by
  have defined : (n : Rational) + 1 ≠ 0 :=
    (Arithmetic.add_pos_of_pos_of_nonneg_direct (natCast_pos_direct hn) (by decide)).ne'
  have endpoint : (1 + natLogArg n) / (1 - natLogArg n) = (n : Rational) :=
    Purelib.Approximation.Rat.Logarithm.Reduction.cayley_reducedArgument defined
  exact positiveLogVal_eq _ _ endpoint 0

/-- Each sharp approximation of a natural logarithm is the corresponding reading of the native positive channel. -/
public theorem logNat_approx (n : Nat) (hn : 1 ≤ n) (eps : Rational) (he : 0 < eps) :
    (logNat n hn).approx eps he =
      (cursorReading (Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Positive.Coherent.exact
        (n : Rational) (natCast_pos_direct hn)) eps he 0).val := by
  rw [logNat_eq_positiveLogVal]
  rfl

/-- `logNat 1 ≈ 0`. -/
public theorem logNat_one : Eqv (logNat 1 (Nat.le_refl 1)) ComplexVal.zero := by
  unfold logNat
  exact eqv_trans (twoAtanhVal_eq_of_eq (natLogArg_bounds (Nat.le_refl 1)).1
    (natLogArg_bounds (Nat.le_refl 1)).2 (Basic.le_refl 0) (by decide +kernel) natLogArg_one)
    twoAtanhVal_zero

/-- `logNat n` is real (`IsRealVal (logNat n hn)`). -/
public theorem logNat_isReal (n : Nat) (hn : 1 ≤ n) : IsRealVal (logNat n hn) :=
  twoAtanhVal_isReal (natLogArg n) (natLogArg_bounds hn).1 (natLogArg_bounds hn).2

/-- **Exact exponential-logarithm identity for positive integers**:
`exp(log n) ≈ n` for every `n ≥ 1`. -/
public theorem expVal_logNat (n : Nat) (hn : 1 ≤ n) :
    Eqv (expVal (logNat n hn)) (ofGaussian ⟨((n : Nat) : Rational), 0⟩) := by
  rw [logNat_eq_positiveLogVal]
  exact (positiveLogVal_spec _ (natCast_pos_direct hn) 0).2

/-- **Exact multiplicativity of `logNat`**: `log(m * n) ≈ log(m) + log(n)` for all `m, n ≥ 1`. -/
public theorem logNat_mul {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Eqv (logNat (m * n) (Nat.mul_pos hm hn)) (ComplexVal.add (logNat m hm) (logNat n hn)) := by
  rw [logNat_eq_positiveLogVal, logNat_eq_positiveLogVal, logNat_eq_positiveLogVal]
  have inputs := positiveLogVal_eq (natCast_pos_direct (Nat.mul_pos hm hn))
    (Arithmetic.mul_pos_direct (natCast_pos_direct hm) (natCast_pos_direct hn)) (NatCast.mul m n) 0
  rw [inputs]
  exact positiveLogVal_mul _ _ _ _ 0 0 0

/-- Completely multiplicative Dirichlet power `n^{-s} = exp(-s * log n)` on sharp complex values. -/
public def natPow (n : Nat) (hn : 1 ≤ n) (s : ComplexVal) : ComplexVal :=
  expVal (ComplexVal.mul (ComplexVal.neg s) (logNat n hn))

/-- `1^{-s} ≈ 1` for every `s : ComplexVal`. -/
public theorem natPow_one (s : ComplexVal) :
    Eqv (natPow 1 (Nat.le_refl 1) s) ComplexVal.one := by
  unfold natPow
  exact eqv_trans (expVal_congr (eqv_trans (mul_congr (eqv_refl _) logNat_one) (mul_zero _))) expVal_zero

/-- `natPow` respects `Eqv` in the exponent `s`. -/
public theorem natPow_congr (n : Nat) (hn : 1 ≤ n) {s1 s2 : ComplexVal} (h : Eqv s1 s2) :
    Eqv (natPow n hn s1) (natPow n hn s2) :=
  expVal_congr (mul_congr (neg_congr h) (eqv_refl _))

/-- **Complete multiplicativity of `natPow`**: `(m * n)^{-s} ≈ m^{-s} * n^{-s}` for every
`m, n ≥ 1` and every `s : ComplexVal`. -/
public theorem natPow_mul {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) (s : ComplexVal) :
    Eqv (natPow (m * n) (Nat.mul_pos hm hn) s) (ComplexVal.mul (natPow m hm s) (natPow n hn s)) := by
  unfold natPow
  exact eqv_trans
    (expVal_congr (eqv_trans (mul_congr (eqv_refl _) (logNat_mul hm hn)) (left_distrib _ _ _)))
    (expVal_add _ _)

/-- **Exact Tier 1 ↔ Tier 2 agreement**: at every natural integer `s = k`,
`natPow n hn (ofGaussian ⟨k, 0⟩) ≈ ofGaussian ⟨1 / n^k, 0⟩`. -/
public theorem natPow_ofNat (n : Nat) (hn : 1 ≤ n) (k : Nat) :
    Eqv (natPow n hn (ofGaussian ⟨((k : Nat) : Rational), 0⟩))
      (ofGaussian ⟨1 / ((n : Nat) : Rational) ^ k, 0⟩) := by
  have hInv : Eqv (expVal (ComplexVal.neg (logNat n hn))) (ofGaussian ⟨1 / ((n : Nat) : Rational), 0⟩) := by
    have hNPos : (0 : Rational) < ((n : Nat) : Rational) := natCast_pos_direct hn
    have hMul : Eqv (ComplexVal.mul (expVal (logNat n hn)) (expVal (ComplexVal.neg (logNat n hn)))) ComplexVal.one :=
      expVal_neg_mul (logNat n hn)
    have hMul2 : Eqv (ComplexVal.mul (ofGaussian ⟨((n : Nat) : Rational), 0⟩)
        (expVal (ComplexVal.neg (logNat n hn)))) ComplexVal.one :=
      eqv_trans (mul_congr (eqv_symm (expVal_logNat n hn)) (eqv_refl _)) hMul
    have hCancel : (⟨1 / ((n : Nat) : Rational), 0⟩ : Canonical) * ⟨((n : Nat) : Rational), 0⟩ = 1 := by
      rw [real_mul_real, div_mul_cancel_of_ne 1 ((n : Nat) : Rational) hNPos.ne']; rfl
    apply eqv_trans (eqv_symm (one_mul _))
    change Eqv (ComplexVal.mul (ofGaussian 1) _) _
    rw [← hCancel]
    exact eqv_trans (mul_congr (ofGaussian_mul _ _) (eqv_refl _))
      (eqv_trans (mul_assoc _ _ _) (eqv_trans (mul_congr (eqv_refl _) hMul2) (mul_one _)))
  unfold natPow
  have hNegMul : Eqv (ComplexVal.mul (ComplexVal.neg (ofGaussian ⟨((k : Nat) : Rational), 0⟩)) (logNat n hn))
      (ComplexVal.mul (ofGaussian ⟨((k : Nat) : Rational), 0⟩) (ComplexVal.neg (logNat n hn))) :=
    eqv_trans (neg_mul _ _) (eqv_symm (mul_neg _ _))
  apply eqv_trans (expVal_congr hNegMul)
  apply eqv_trans (eqv_symm (expVal_pow (ComplexVal.neg (logNat n hn)) k))
  apply eqv_trans (pow_congr hInv k)
  apply eqv_trans (eqv_symm (ofGaussian_pow _ k))
  rw [real_pow, div_pow_rat 1 ((n : Nat) : Rational) (natCast_pos_direct hn).ne' k, _root_.one_pow k]
  exact eqv_refl _

/-- Every `logNat n hn` (`n ≥ 1`) admits a nonnegative rational approximation within any `eps > 0`. -/
public theorem logNat_approx_nonneg_real (n : Nat) (hn : 1 ≤ n) (eps : Rational) (hEps : 0 < eps) :
    ∃ r : Rational, 0 ≤ r ∧ NormLe (ComplexVal.sub (logNat n hn) (ofGaussian ⟨r, 0⟩)) eps := by
  exact twoAtanhVal_approx_nonneg_real (natLogArg_bounds hn).1 (natLogArg_bounds hn).2 eps hEps

private theorem expVal_imag_mul_logNat_normLe (n : Nat) (hn : 1 ≤ n) (y : Rational) :
    NormLe (expVal (ComplexVal.mul (ofGaussian ⟨0, y⟩) (logNat n hn))) 1 := by
  apply normLe_of_forall_add (by decide +kernel : (0 : Rational) ≤ 1)
  intro eps hEps
  have hyBound : NormLe (ofGaussian ⟨0, y⟩) (1 + normSq ⟨0, y⟩) :=
    (normLe_ofGaussian_iff _ (_root_.add_nonneg (by decide +kernel) (normSq_nonneg _))).mpr
      (normSq_le_one_add_normSq_sq _)
  let Cy := 1 + normSq (⟨0, y⟩ : Canonical)
  have hCyPos : 0 < Cy := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) (normSq_nonneg _)
  let B := Cy * (boundOf (logNat n hn) + 1)
  have hBNN : 0 ≤ B := Arithmetic.mul_nonneg_direct hCyPos.le
    (_root_.add_nonneg ((by decide +kernel : (0 : Rational) ≤ 2).trans (boundOf_ge_two _)) (by decide +kernel))
  let L := expLipConst B
  have hLPos : 0 < L := expLipConst_pos B
  obtain ⟨δ, hδEq⟩ : ∃ δ : Rational, δ = min 1 (eps / (Cy * L)) := ⟨_, rfl⟩
  have hδPos : 0 < δ := by
    rw [hδEq]
    exact Basic.lt_min (by decide +kernel)
      (Field.div_pos_direct hEps (Arithmetic.mul_pos_direct hCyPos hLPos))
  rcases logNat_approx_nonneg_real n hn δ hδPos with ⟨r, _, hr⟩
  have hMulG : (⟨0, y⟩ : Canonical) * ⟨r, 0⟩ = ⟨0, y * r⟩ := by
    apply ext
    · change 0 * r - y * 0 = 0; ring1
    · change 0 * 0 + y * r = y * r; ring1
  have hProdDiff : NormLe (ComplexVal.sub
      (ComplexVal.mul (ofGaussian ⟨0, y⟩) (logNat n hn))
      (ofGaussian ⟨0, y * r⟩)) (Cy * δ) := by
    have hEq : Eqv
        (ComplexVal.mul (ofGaussian ⟨0, y⟩) (ComplexVal.sub (logNat n hn) (ofGaussian ⟨r, 0⟩)))
        (ComplexVal.sub (ComplexVal.mul (ofGaussian ⟨0, y⟩) (logNat n hn)) (ofGaussian ⟨0, y * r⟩)) :=
      eqv_trans (ComplexVal.left_distrib_sub _ _ _)
        (sub_congr (eqv_refl _) (by rw [← hMulG]; exact eqv_symm (ofGaussian_mul _ _)))
    exact normLe_of_eqv hEq (normLe_mul hyBound hr)
  have h1B : NormLe (ComplexVal.mul (ofGaussian ⟨0, y⟩) (logNat n hn)) B :=
    normLe_mono (normLe_mul hyBound (normLe_boundOf _)) (by
      have hD : B - Cy * boundOf (logNat n hn) = Cy := by unfold B; ring1
      exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ hCyPos.le))
  have h2B : NormLe (ofGaussian ⟨0, y * r⟩) B := by
    have hδLe1 : δ ≤ 1 := by rw [hδEq]; exact Basic.min_le_left _ _
    have hrB : NormLe (ofGaussian ⟨r, 0⟩) (boundOf (logNat n hn) + 1) :=
      normLe_mono (normLe_of_eqv (add_sub_cancel_eqv (logNat n hn) (ofGaussian ⟨r, 0⟩))
        (normLe_add (normLe_boundOf (logNat n hn)) (normLe_sub_symm hr)))
        (Arithmetic.add_le_add_direct (Basic.le_refl _) hδLe1)
    exact normLe_of_eqv (by rw [← hMulG]; exact eqv_symm (ofGaussian_mul _ _)) (normLe_mul hyBound hrB)
  have hLip := expVal_lipschitz hBNN h1B h2B hProdDiff
  have hSum := normLe_of_eqv (add_sub_cancel_eqv (expVal (ofGaussian ⟨0, y * r⟩)) _)
    (normLe_add (expVal_imag_normLe (y * r)) hLip)
  refine normLe_mono hSum ?_
  have hErrLe : Cy * δ * L ≤ eps := by
    have hLe : δ ≤ eps / (Cy * L) := by rw [hδEq]; exact Basic.min_le_right 1 (eps / (Cy * L))
    have hM := Arithmetic.mul_le_mul_of_nonneg_right_direct hLe (Arithmetic.mul_pos_direct hCyPos hLPos).le
    rw [div_mul_cancel_of_ne eps _ (Arithmetic.mul_pos_direct hCyPos hLPos).ne'] at hM
    have hE : δ * (Cy * L) = Cy * δ * L := by ring1
    rwa [hE] at hM
  exact Arithmetic.add_le_add_direct (Basic.le_refl 1) hErrLe

private theorem expVal_neg_real_mul_logNat_normLe (n : Nat) (hn : 1 ≤ n) {a : Rational} (ha : 0 ≤ a) :
    NormLe (expVal (ComplexVal.mul (ofGaussian ⟨-a, 0⟩) (logNat n hn))) 1 := by
  apply normLe_of_forall_add (by decide +kernel : (0 : Rational) ≤ 1)
  intro eps hEps
  have haBound : NormLe (ofGaussian ⟨-a, 0⟩) (a + 1) := by
    refine (normLe_ofGaussian_iff _ (_root_.add_nonneg ha (by decide +kernel))).mpr ?_
    rw [normSq_real]
    have hNeg : (-a) ^ 2 = a ^ 2 := by ring1
    rw [hNeg]
    exact Arithmetic.pow_le_pow_direct ha (by
      have hD : (a + 1) - a = 1 := by ring1
      exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ (by decide +kernel : (0 : Rational) ≤ 1))) 2
  let Ca := a + 1
  have hCaPos : 0 < Ca := Arithmetic.add_pos_of_nonneg_of_pos_direct ha (by decide +kernel)
  let B := Ca * (boundOf (logNat n hn) + 1)
  have hBNN : 0 ≤ B := Arithmetic.mul_nonneg_direct hCaPos.le
    (_root_.add_nonneg ((by decide +kernel : (0 : Rational) ≤ 2).trans (boundOf_ge_two _)) (by decide +kernel))
  let L := expLipConst B
  have hLPos : 0 < L := expLipConst_pos B
  obtain ⟨δ, hδEq⟩ : ∃ δ : Rational, δ = min 1 (eps / (Ca * L)) := ⟨_, rfl⟩
  have hδPos : 0 < δ := by
    rw [hδEq]
    exact Basic.lt_min (by decide +kernel)
      (Field.div_pos_direct hEps (Arithmetic.mul_pos_direct hCaPos hLPos))
  rcases logNat_approx_nonneg_real n hn δ hδPos with ⟨r, hr0, hr⟩
  have hMulG : (⟨-a, 0⟩ : Canonical) * ⟨r, 0⟩ = ⟨-(a * r), 0⟩ := by
    rw [real_mul_real]; apply ext
    · change (-a) * r = -(a * r); ring1
    · rfl
  have hProdDiff : NormLe (ComplexVal.sub
      (ComplexVal.mul (ofGaussian ⟨-a, 0⟩) (logNat n hn))
      (ofGaussian ⟨-(a * r), 0⟩)) (Ca * δ) := by
    have hEq : Eqv
        (ComplexVal.mul (ofGaussian ⟨-a, 0⟩) (ComplexVal.sub (logNat n hn) (ofGaussian ⟨r, 0⟩)))
        (ComplexVal.sub (ComplexVal.mul (ofGaussian ⟨-a, 0⟩) (logNat n hn)) (ofGaussian ⟨-(a * r), 0⟩)) :=
      eqv_trans (ComplexVal.left_distrib_sub _ _ _)
        (sub_congr (eqv_refl _) (by rw [← hMulG]; exact eqv_symm (ofGaussian_mul _ _)))
    exact normLe_of_eqv hEq (normLe_mul haBound hr)
  have h1B : NormLe (ComplexVal.mul (ofGaussian ⟨-a, 0⟩) (logNat n hn)) B :=
    normLe_mono (normLe_mul haBound (normLe_boundOf _)) (by
      have hD : B - Ca * boundOf (logNat n hn) = Ca := by unfold B; ring1
      exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ hCaPos.le))
  have h2B : NormLe (ofGaussian ⟨-(a * r), 0⟩) B := by
    have hδLe1 : δ ≤ 1 := by rw [hδEq]; exact Basic.min_le_left _ _
    have hrB : NormLe (ofGaussian ⟨r, 0⟩) (boundOf (logNat n hn) + 1) :=
      normLe_mono (normLe_of_eqv (add_sub_cancel_eqv (logNat n hn) (ofGaussian ⟨r, 0⟩))
        (normLe_add (normLe_boundOf (logNat n hn)) (normLe_sub_symm hr)))
        (Arithmetic.add_le_add_direct (Basic.le_refl _) hδLe1)
    exact normLe_of_eqv (by rw [← hMulG]; exact eqv_symm (ofGaussian_mul _ _)) (normLe_mul haBound hrB)
  have hLip := expVal_lipschitz hBNN h1B h2B hProdDiff
  have hSum := normLe_of_eqv (add_sub_cancel_eqv (expVal (ofGaussian ⟨-(a * r), 0⟩)) _)
    (normLe_add (expVal_real_neg_normLe (Arithmetic.mul_nonneg_direct ha hr0)) hLip)
  refine normLe_mono hSum ?_
  have hErrLe : Ca * δ * L ≤ eps := by
    have hLe : δ ≤ eps / (Ca * L) := by rw [hδEq]; exact Basic.min_le_right 1 (eps / (Ca * L))
    have hM := Arithmetic.mul_le_mul_of_nonneg_right_direct hLe (Arithmetic.mul_pos_direct hCaPos hLPos).le
    rw [div_mul_cancel_of_ne eps _ (Arithmetic.mul_pos_direct hCaPos hLPos).ne'] at hM
    have hE : δ * (Ca * L) = Ca * δ * L := by ring1
    rwa [hE] at hM
  exact Arithmetic.add_le_add_direct (Basic.le_refl 1) hErrLe

/-- **General half-plane monotonicity of `natPow`**: if `s1.re ≤ s2.re` and
`NormLe (natPow n hn (ofGaussian s1)) B`, then `NormLe (natPow n hn (ofGaussian s2)) B`. -/
public theorem natPow_normLe_of_re_le (n : Nat) (hn : 1 ≤ n) {s1 s2 : Canonical} {B : Rational}
    (hRe : s1.re ≤ s2.re) (hB : NormLe (natPow n hn (ofGaussian s1)) B) :
    NormLe (natPow n hn (ofGaussian s2)) B := by
  have hSplit : -s2 = -s1 + (⟨-(s2.re - s1.re), 0⟩ + ⟨0, -(s2.im - s1.im)⟩) := by
    apply ext
    · change -s2.re = -s1.re + (-(s2.re - s1.re) + 0); ring1
    · change -s2.im = -s1.im + (0 + -(s2.im - s1.im)); ring1
  have hFactor : Eqv
      (ComplexVal.mul (natPow n hn (ofGaussian s1))
        (ComplexVal.mul
          (expVal (ComplexVal.mul (ofGaussian ⟨-(s2.re - s1.re), 0⟩) (logNat n hn)))
          (expVal (ComplexVal.mul (ofGaussian ⟨0, -(s2.im - s1.im)⟩) (logNat n hn)))))
      (natPow n hn (ofGaussian s2)) := by
    unfold natPow
    apply eqv_trans (mul_congr (eqv_refl _) (eqv_symm (expVal_add _ _)))
    apply eqv_trans (eqv_symm (expVal_add _ _))
    apply expVal_congr
    apply eqv_trans (add_congr (eqv_refl _) (eqv_symm (right_distrib _ _ _)))
    apply eqv_trans (eqv_symm (right_distrib _ _ _))
    apply mul_congr _ (eqv_refl _)
    apply eqv_trans (add_congr (eqv_symm (ofGaussian_neg s1)) (eqv_symm (ofGaussian_add _ _)))
    apply eqv_trans (eqv_symm (ofGaussian_add _ _))
    rw [← hSplit]
    exact ofGaussian_neg s2
  have h1 := expVal_neg_real_mul_logNat_normLe n hn (Arithmetic.sub_nonneg_direct hRe)
  have h2 := expVal_imag_mul_logNat_normLe n hn (-(s2.im - s1.im))
  have hProd := normLe_mul hB (normLe_mul h1 h2)
  rw [_root_.mul_one, _root_.mul_one] at hProd
  exact normLe_of_eqv hFactor hProd

/-- **Uniform half-plane bound at integer abscissas**: for every `n ≥ 1`, every `k : Nat`, and
every Gaussian rational `s = ⟨σ, t⟩` with `k ≤ σ`,
`NormLe (natPow n hn (ofGaussian s)) (1 / n^k)`. -/
public theorem natPow_normLe_of_re_ge_nat (n : Nat) (hn : 1 ≤ n) {s : Canonical} {k : Nat}
    (hRe : ((k : Nat) : Rational) ≤ s.re) :
    NormLe (natPow n hn (ofGaussian s)) (1 / ((n : Nat) : Rational) ^ k) := by
  have hAtK : NormLe (natPow n hn (ofGaussian ⟨((k : Nat) : Rational), 0⟩))
      (1 / ((n : Nat) : Rational) ^ k) := by
    apply normLe_of_eqv (eqv_symm (natPow_ofNat n hn k))
    refine (normLe_ofGaussian_iff _
      (Field.div_nonneg_direct (by decide +kernel)
        (Arithmetic.pow_pos_direct (natCast_pos_direct hn) k).le)).mpr ?_
    rw [normSq_real]
  exact natPow_normLe_of_re_le n hn (s1 := ⟨((k : Nat) : Rational), 0⟩) hRe hAtK

/-- **Exact `d`-th root power law**: for every `n ≥ 1` and `d ≥ 1`,
`(n^{-(1/d)})^d ≈ 1 / n`. -/
public theorem natPow_inv_nat_pow_eq_inv (n : Nat) (hn : 1 ≤ n) (d : Nat) (hd : 1 ≤ d) :
    Eqv (ComplexVal.pow (natPow n hn (ofGaussian ⟨1 / ((d : Nat) : Rational), 0⟩)) d)
      (ofGaussian ⟨1 / ((n : Nat) : Rational), 0⟩) := by
  unfold natPow
  apply eqv_trans (expVal_pow _ d)
  have h1 : Eqv (natPow n hn (ofGaussian ⟨((1 : Nat) : Rational), 0⟩))
      (ofGaussian ⟨1 / ((n : Nat) : Rational), 0⟩) := by
    have h := natPow_ofNat n hn 1
    rwa [pow_one] at h
  apply eqv_trans _ h1
  unfold natPow
  apply expVal_congr
  apply eqv_trans (eqv_symm (mul_assoc _ _ _))
  apply mul_congr _ (eqv_refl _)
  apply eqv_trans (mul_congr (eqv_refl _) (eqv_symm (ofGaussian_neg _)))
  apply eqv_trans (eqv_symm (ofGaussian_mul _ _))
  apply eqv_trans _ (ofGaussian_neg _)
  have hProd : (⟨((d : Nat) : Rational), 0⟩ : Canonical) * -(⟨1 / ((d : Nat) : Rational), 0⟩ : Canonical) =
      -(⟨((1 : Nat) : Rational), 0⟩ : Canonical) := by
    have hNeg : -(⟨1 / ((d : Nat) : Rational), 0⟩ : Canonical) = ⟨-(1 / ((d : Nat) : Rational)), 0⟩ := by
      apply ext
      · change -(1 / ((d : Nat) : Rational)) = -(1 / ((d : Nat) : Rational)); rfl
      · change -(0 : Rational) = 0; ring1
    have hNeg1 : -(⟨((1 : Nat) : Rational), 0⟩ : Canonical) = ⟨-1, 0⟩ := by
      apply ext
      · change -((1 : Nat) : Rational) = -1; rfl
      · change -(0 : Rational) = 0; ring1
    rw [hNeg, hNeg1, real_mul_real]
    apply ext
    · change ((d : Nat) : Rational) * -(1 / ((d : Nat) : Rational)) = -1
      have hCancel : ((d : Nat) : Rational) * (1 / ((d : Nat) : Rational)) = 1 := by
        rw [_root_.mul_comm]; exact div_mul_cancel_of_ne 1 _ (natCast_pos_direct hd).ne'
      calc ((d : Nat) : Rational) * -(1 / ((d : Nat) : Rational)) =
            -(((d : Nat) : Rational) * (1 / ((d : Nat) : Rational))) := by ring1
        _ = -1 := by rw [hCancel]
    · rfl
  rw [hProd]; exact eqv_refl _

/-- **Exponent addition law for `natPow`**: `n^{-(s₁ + s₂)} ≈ n^{-s₁} * n^{-s₂}`. -/
public theorem natPow_add_exp (n : Nat) (hn : 1 ≤ n) (s1 s2 : ComplexVal) :
    Eqv (natPow n hn (ComplexVal.add s1 s2))
      (ComplexVal.mul (natPow n hn s1) (natPow n hn s2)) := by
  unfold natPow
  exact eqv_trans
    (expVal_congr (eqv_trans (mul_congr (neg_add s1 s2) (eqv_refl _)) (right_distrib _ _ _)))
    (expVal_add _ _)

/-- **Base power law for `natPow`**: `(m^k)^{-s} ≈ (m^{-s})^k`. -/
public theorem natPow_pow_base (m : Nat) (hm : 1 ≤ m) (s : ComplexVal) :
    ∀ k : Nat, Eqv (natPow (m ^ k) (Nat.pow_pos hm) s) (ComplexVal.pow (natPow m hm s) k)
  | 0 => natPow_one s
  | k + 1 =>
      eqv_trans (natPow_mul (Nat.pow_pos hm) hm s)
        (mul_congr (natPow_pow_base m hm s k) (eqv_refl _))

/-- Exact rational value of `(m^d)^{-(1 + 1/d)} ≈ 1 / (m^d * m)` for `m ≥ 1, d ≥ 1`. -/
public theorem natPow_pow_one_add_inv (m : Nat) (hm : 1 ≤ m) (d : Nat) (hd : 1 ≤ d) :
    Eqv (natPow (m ^ d) (Nat.pow_pos hm) (ofGaussian ⟨1 + 1 / ((d : Nat) : Rational), 0⟩))
      (ofGaussian ⟨1 / (((m ^ d : Nat) : Rational) * ((m : Nat) : Rational)), 0⟩) := by
  have hSplit : (⟨1 + 1 / ((d : Nat) : Rational), 0⟩ : Canonical) =
      ⟨((1 : Nat) : Rational), 0⟩ + ⟨1 / ((d : Nat) : Rational), 0⟩ := by
    rfl
  rw [hSplit]
  apply eqv_trans (natPow_congr _ _ (ofGaussian_add _ _))
  apply eqv_trans (natPow_add_exp _ _ _ _)
  have h1 : Eqv (natPow (m ^ d) (Nat.pow_pos hm) (ofGaussian ⟨((1 : Nat) : Rational), 0⟩))
      (ofGaussian ⟨1 / ((m ^ d : Nat) : Rational), 0⟩) := by
    have h := natPow_ofNat (m ^ d) (Nat.pow_pos hm) 1
    rwa [pow_one] at h
  have h2 : Eqv (natPow (m ^ d) (Nat.pow_pos hm) (ofGaussian ⟨1 / ((d : Nat) : Rational), 0⟩))
      (ofGaussian ⟨1 / ((m : Nat) : Rational), 0⟩) :=
    eqv_trans (natPow_pow_base m hm _ d) (natPow_inv_nat_pow_eq_inv m hm d hd)
  apply eqv_trans (mul_congr h1 h2)
  apply eqv_trans (eqv_symm (ofGaussian_mul _ _))
  rw [real_mul_real]
  have hEq : 1 / ((m ^ d : Nat) : Rational) * (1 / ((m : Nat) : Rational)) =
      1 / (((m ^ d : Nat) : Rational) * ((m : Nat) : Rational)) := by
    have hA : (0 : Rational) < ((m ^ d : Nat) : Rational) := natCast_pos_direct (Nat.pow_pos hm)
    have hB : (0 : Rational) < ((m : Nat) : Rational) := natCast_pos_direct hm
    have hAB : (0 : Rational) < ((m ^ d : Nat) : Rational) * ((m : Nat) : Rational) :=
      Arithmetic.mul_pos_direct hA hB
    apply mul_right_cancel_of_ne hAB.ne'
    rw [div_mul_cancel_of_ne 1 _ hAB.ne']
    calc
      1 / ((m ^ d : Nat) : Rational) * (1 / ((m : Nat) : Rational)) *
          (((m ^ d : Nat) : Rational) * ((m : Nat) : Rational)) =
        (1 / ((m ^ d : Nat) : Rational) * ((m ^ d : Nat) : Rational)) *
          (1 / ((m : Nat) : Rational) * ((m : Nat) : Rational)) := by ring1
      _ = 1 * 1 := by rw [div_mul_cancel_of_ne 1 _ hA.ne', div_mul_cancel_of_ne 1 _ hB.ne']
      _ = 1 := _root_.one_mul 1
  rw [hEq]; exact eqv_refl _

private theorem mul_real_canonical (c : Canonical) (r : Rational) :
    c * ⟨r, 0⟩ = ⟨c.re * r, c.im * r⟩ := by
  apply ext
  · change c.re * r - c.im * 0 = c.re * r; ring1
  · change c.re * 0 + c.im * r = c.im * r; ring1

private theorem expVal_mul_real_approx_normLe_one (v : ComplexVal)
    (hApprox : ∀ eps : Rational, 0 < eps → ∃ r : Rational, 0 ≤ r ∧ NormLe (ComplexVal.sub v (ofGaussian ⟨r, 0⟩)) eps)
    (c : Canonical) (hNorm : ∀ r : Rational, 0 ≤ r → NormLe (expVal (ofGaussian ⟨c.re * r, c.im * r⟩)) 1) :
    NormLe (expVal (ComplexVal.mul (ofGaussian c) v)) 1 := by
  apply normLe_of_forall_add (by decide +kernel : (0 : Rational) ≤ 1)
  intro eps hEps
  obtain ⟨C, hCEq⟩ : ∃ C : Rational, C = 1 + normSq c := ⟨_, rfl⟩
  have hCPos : 0 < C := by
    rw [hCEq]; exact Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) (normSq_nonneg c)
  have hcBound : NormLe (ofGaussian c) C := by
    rw [hCEq]; exact (normLe_ofGaussian_iff c (hCEq ▸ hCPos.le)).mpr (normSq_le_one_add_normSq_sq c)
  obtain ⟨B, hBEq⟩ : ∃ B : Rational, B = C * (boundOf v + 1) := ⟨_, rfl⟩
  have hBNN : 0 ≤ B := by
    rw [hBEq]
    exact Arithmetic.mul_nonneg_direct hCPos.le
      (_root_.add_nonneg ((by decide +kernel : (0 : Rational) ≤ 2).trans (boundOf_ge_two v)) (by decide +kernel))
  obtain ⟨L, hLEq⟩ : ∃ L : Rational, L = expLipConst B := ⟨_, rfl⟩
  have hLPos : 0 < L := by rw [hLEq]; exact expLipConst_pos B
  obtain ⟨δ, hδEq⟩ : ∃ δ : Rational, δ = min 1 (eps / (C * L)) := ⟨_, rfl⟩
  have hδPos : 0 < δ := by
    rw [hδEq]
    exact Basic.lt_min (by decide +kernel)
      (Field.div_pos_direct hEps (Arithmetic.mul_pos_direct hCPos hLPos))
  rcases hApprox δ hδPos with ⟨r, hr0, hr⟩
  have hMulG : c * ⟨r, 0⟩ = ⟨c.re * r, c.im * r⟩ := mul_real_canonical c r
  have hProdDiff : NormLe (ComplexVal.sub
      (ComplexVal.mul (ofGaussian c) v) (ofGaussian ⟨c.re * r, c.im * r⟩)) (C * δ) := by
    have hE : Eqv (ComplexVal.mul (ofGaussian c) (ComplexVal.sub v (ofGaussian ⟨r, 0⟩)))
        (ComplexVal.sub (ComplexVal.mul (ofGaussian c) v) (ofGaussian ⟨c.re * r, c.im * r⟩)) :=
      eqv_trans (ComplexVal.left_distrib_sub _ _ _)
        (sub_congr (eqv_refl _) (by rw [← hMulG]; exact eqv_symm (ofGaussian_mul _ _)))
    exact normLe_of_eqv hE (normLe_mul hcBound hr)
  have h1B : NormLe (ComplexVal.mul (ofGaussian c) v) B :=
    normLe_mono (normLe_mul hcBound (normLe_boundOf v)) (by
      rw [hBEq]
      have hD : C * (boundOf v + 1) - C * boundOf v = C := by ring1
      exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ hCPos.le))
  have h2B : NormLe (ofGaussian ⟨c.re * r, c.im * r⟩) B := by
    have hδLe1 : δ ≤ 1 := by rw [hδEq]; exact Basic.min_le_left _ _
    have hrB : NormLe (ofGaussian ⟨r, 0⟩) (boundOf v + 1) :=
      normLe_mono (normLe_of_eqv (add_sub_cancel_eqv v (ofGaussian ⟨r, 0⟩))
        (normLe_add (normLe_boundOf v) (normLe_sub_symm hr)))
        (Arithmetic.add_le_add_direct (Basic.le_refl _) hδLe1)
    rw [hBEq]
    exact normLe_of_eqv (by rw [← hMulG]; exact eqv_symm (ofGaussian_mul _ _)) (normLe_mul hcBound hrB)
  have hLip : NormLe (ComplexVal.sub (expVal (ComplexVal.mul (ofGaussian c) v))
      (expVal (ofGaussian ⟨c.re * r, c.im * r⟩))) (C * δ * L) := by
    rw [hLEq]; exact expVal_lipschitz hBNN h1B h2B hProdDiff
  have hSum : NormLe (expVal (ComplexVal.mul (ofGaussian c) v)) (1 + C * δ * L) :=
    normLe_of_eqv
      (add_sub_cancel_eqv (expVal (ofGaussian ⟨c.re * r, c.im * r⟩))
        (expVal (ComplexVal.mul (ofGaussian c) v)))
      (normLe_add (hNorm r hr0) hLip)
  refine normLe_mono hSum ?_
  have hErrLe : C * δ * L ≤ eps := by
    have hLe : δ ≤ eps / (C * L) := by rw [hδEq]; exact Basic.min_le_right 1 (eps / (C * L))
    have hM := Arithmetic.mul_le_mul_of_nonneg_right_direct hLe (Arithmetic.mul_pos_direct hCPos hLPos).le
    rw [div_mul_cancel_of_ne eps _ (Arithmetic.mul_pos_direct hCPos hLPos).ne'] at hM
    have hE : δ * (C * L) = C * δ * L := by ring1
    rwa [hE] at hM
  exact Arithmetic.add_le_add_direct (Basic.le_refl 1) hErrLe

private theorem expVal_neg_mul_twoAtanhVal_normLe {x : Rational} (hx0 : 0 ≤ x) (hx1 : x < 1)
    {s : Canonical} (hsRe : 0 ≤ s.re) :
    NormLe (expVal (ComplexVal.mul (ofGaussian (-s)) (twoAtanhVal x hx0 hx1))) 1 := by
  have hSplit : -s = ⟨-s.re, 0⟩ + ⟨0, -s.im⟩ := by
    apply ext
    · change -s.re = -s.re + 0; ring1
    · change -s.im = 0 + -s.im; ring1
  rw [hSplit]
  have hEq : Eqv (expVal (ComplexVal.mul (ofGaussian (⟨-s.re, 0⟩ + ⟨0, -s.im⟩)) (twoAtanhVal x hx0 hx1)))
      (ComplexVal.mul
        (expVal (ComplexVal.mul (ofGaussian ⟨-s.re, 0⟩) (twoAtanhVal x hx0 hx1)))
        (expVal (ComplexVal.mul (ofGaussian ⟨0, -s.im⟩) (twoAtanhVal x hx0 hx1)))) :=
    eqv_trans (expVal_congr (eqv_trans (mul_congr (ofGaussian_add _ _) (eqv_refl _)) (right_distrib _ _ _)))
      (expVal_add _ _)
  apply normLe_of_eqv (eqv_symm hEq)
  have h1 : NormLe (expVal (ComplexVal.mul (ofGaussian ⟨-s.re, 0⟩) (twoAtanhVal x hx0 hx1))) 1 :=
    expVal_mul_real_approx_normLe_one (twoAtanhVal x hx0 hx1) (twoAtanhVal_approx_nonneg_real hx0 hx1)
      ⟨-s.re, 0⟩ (fun r hr0 => by
        have hEq1 : (⟨(-s.re) * r, (0 : Rational) * r⟩ : Canonical) = ⟨-(s.re * r), 0⟩ := by
          apply ext
          · change (-s.re) * r = -(s.re * r); ring1
          · change (0 : Rational) * r = 0; ring1
        rw [hEq1]; exact expVal_real_neg_normLe (Arithmetic.mul_nonneg_direct hsRe hr0))
  have h2 : NormLe (expVal (ComplexVal.mul (ofGaussian ⟨0, -s.im⟩) (twoAtanhVal x hx0 hx1))) 1 :=
    expVal_mul_real_approx_normLe_one (twoAtanhVal x hx0 hx1) (twoAtanhVal_approx_nonneg_real hx0 hx1)
      ⟨0, -s.im⟩ (fun r _ => by
        have hEq1 : (⟨(0 : Rational) * r, (-s.im) * r⟩ : Canonical) = ⟨0, (-s.im) * r⟩ := by
          apply ext
          · change (0 : Rational) * r = 0; ring1
          · rfl
        rw [hEq1]; exact expVal_imag_normLe _)
  have hProd := normLe_mul h1 h2
  rwa [_root_.one_mul] at hProd

/-- Exact Cayley quotient argument `(b - a) / (b + a) ∈ [0, 1)` for `1 ≤ a ≤ b`. -/
public theorem natRatioArg_bounds {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) :
    0 ≤ (((b : Nat) : Rational) - ((a : Nat) : Rational)) /
        (((b : Nat) : Rational) + ((a : Nat) : Rational)) ∧
      (((b : Nat) : Rational) - ((a : Nat) : Rational)) /
        (((b : Nat) : Rational) + ((a : Nat) : Rational)) < 1 := by
  have haPos : (0 : Rational) < ((a : Nat) : Rational) := natCast_pos_direct ha
  have hbPos : (0 : Rational) < ((b : Nat) : Rational) := natCast_pos_direct (Nat.le_trans ha hab)
  have hDenPos : (0 : Rational) < ((b : Nat) : Rational) + ((a : Nat) : Rational) :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct hbPos haPos.le
  refine ⟨Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct (natCast_le_direct hab)) hDenPos.le, ?_⟩
  apply (Field.div_lt_iff_pos hDenPos).mpr
  rw [_root_.one_mul]
  have hD : (((b : Nat) : Rational) + ((a : Nat) : Rational)) -
      (((b : Nat) : Rational) - ((a : Nat) : Rational)) = 2 * ((a : Nat) : Rational) := by ring1
  exact Arithmetic.lt_of_sub_pos_direct (hD.symm ▸ Arithmetic.mul_pos_direct (by decide +kernel) haPos)

/-- Exact logarithm difference identity: for `1 ≤ a ≤ b`,
`log(b) - log(a) ≈ twoAtanhVal ((b - a) / (b + a))`. -/
public theorem logNat_sub_eqv_twoAtanhVal {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) :
    Eqv (ComplexVal.sub (logNat b (Nat.le_trans ha hab)) (logNat a ha))
      (twoAtanhVal
        ((((b : Nat) : Rational) - ((a : Nat) : Rational)) /
          (((b : Nat) : Rational) + ((a : Nat) : Rational)))
        (natRatioArg_bounds ha hab).1 (natRatioArg_bounds ha hab).2) := by
  have hb : 1 ≤ b := Nat.le_trans ha hab
  apply expVal_real_inj
    (eqv_trans (conj_sub _ _) (sub_congr (logNat_isReal b hb) (logNat_isReal a ha)))
    (twoAtanhVal_isReal _ _ _)
  have hExpL : Eqv (expVal (ComplexVal.sub (logNat b hb) (logNat a ha)))
      (ofGaussian ⟨((b : Nat) : Rational) / ((a : Nat) : Rational), 0⟩) := by
    have haPos : (0 : Rational) < ((a : Nat) : Rational) := natCast_pos_direct ha
    have hInvA : Eqv (expVal (ComplexVal.neg (logNat a ha))) (ofGaussian ⟨1 / ((a : Nat) : Rational), 0⟩) := by
      have hM := expVal_neg_mul (logNat a ha)
      have hM2 : Eqv (ComplexVal.mul (ofGaussian ⟨((a : Nat) : Rational), 0⟩)
          (expVal (ComplexVal.neg (logNat a ha)))) ComplexVal.one :=
        eqv_trans (mul_congr (eqv_symm (expVal_logNat a ha)) (eqv_refl _)) hM
      have hCancel : (⟨1 / ((a : Nat) : Rational), 0⟩ : Canonical) * ⟨((a : Nat) : Rational), 0⟩ = 1 := by
        rw [real_mul_real, div_mul_cancel_of_ne 1 _ haPos.ne']; rfl
      apply eqv_trans (eqv_symm (one_mul _))
      change Eqv (ComplexVal.mul (ofGaussian 1) _) _
      rw [← hCancel]
      exact eqv_trans (mul_congr (ofGaussian_mul _ _) (eqv_refl _))
        (eqv_trans (mul_assoc _ _ _) (eqv_trans (mul_congr (eqv_refl _) hM2) (mul_one _)))
    apply eqv_trans (expVal_congr (sub_eqv_add_neg _ _))
    apply eqv_trans (expVal_add _ _)
    apply eqv_trans (mul_congr (expVal_logNat b hb) hInvA)
    apply eqv_trans (eqv_symm (ofGaussian_mul _ _))
    rw [real_mul_real]
    have hE : ((b : Nat) : Rational) * (1 / ((a : Nat) : Rational)) =
        ((b : Nat) : Rational) / ((a : Nat) : Rational) := by
      change ((b : Nat) : Rational) * (1 * _) = ((b : Nat) : Rational) * _; ring1
    rw [hE]; exact eqv_refl _
  apply eqv_trans hExpL (eqv_symm (by
    have h := expVal_twoAtanhVal (natRatioArg_bounds ha hab).1 (natRatioArg_bounds ha hab).2
    have hSimp :
        (1 + (((b : Nat) : Rational) - ((a : Nat) : Rational)) /
          (((b : Nat) : Rational) + ((a : Nat) : Rational))) /
        (1 - (((b : Nat) : Rational) - ((a : Nat) : Rational)) /
          (((b : Nat) : Rational) + ((a : Nat) : Rational))) =
        ((b : Nat) : Rational) / ((a : Nat) : Rational) := by
      set A := ((a : Nat) : Rational)
      set B := ((b : Nat) : Rational)
      have hAPos : 0 < A := natCast_pos_direct ha
      have hBPos : 0 < B := natCast_pos_direct hb
      have hSumPos : 0 < B + A := Arithmetic.add_pos_of_pos_of_nonneg_direct hBPos hAPos.le
      have hNum : 1 + (B - A) / (B + A) = 2 * B / (B + A) := by
        apply mul_right_cancel_of_ne hSumPos.ne'
        rw [_root_.add_mul, _root_.one_mul, div_mul_cancel_of_ne (B - A) (B + A) hSumPos.ne',
          div_mul_cancel_of_ne (2 * B) (B + A) hSumPos.ne']
        ring1
      have hDen : 1 - (B - A) / (B + A) = 2 * A / (B + A) := by
        apply mul_right_cancel_of_ne hSumPos.ne'
        rw [_root_.sub_mul, _root_.one_mul, div_mul_cancel_of_ne (B - A) (B + A) hSumPos.ne',
          div_mul_cancel_of_ne (2 * A) (B + A) hSumPos.ne']
        ring1
      rw [hNum, hDen]
      have hDenPos : 0 < 2 * A / (B + A) :=
        Field.div_pos_direct (Arithmetic.mul_pos_direct (by decide +kernel) hAPos) hSumPos
      apply mul_right_cancel_of_ne hDenPos.ne'
      rw [div_mul_cancel_of_ne (2 * B / (B + A)) _ hDenPos.ne']
      apply mul_right_cancel_of_ne hSumPos.ne'
      rw [div_mul_cancel_of_ne (2 * B) (B + A) hSumPos.ne']
      symm
      calc
        B / A * (2 * A / (B + A)) * (B + A) = B / A * (2 * A / (B + A) * (B + A)) := by ring1
        _ = B / A * (2 * A) := by rw [div_mul_cancel_of_ne (2 * A) (B + A) hSumPos.ne']
        _ = 2 * (B / A * A) := by ring1
        _ = 2 * B := by rw [div_mul_cancel_of_ne B A hAPos.ne']
    rwa [hSimp] at h))

/-- **Base monotonicity of `natPow`**: for `1 ≤ a ≤ b` and `0 ≤ s.re`,
`NormLe (natPow a ha (ofGaussian s)) B → NormLe (natPow b hb (ofGaussian s)) B`. -/
public theorem natPow_normLe_of_base_le {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b)
    {s : Canonical} (hsRe : 0 ≤ s.re) {B : Rational}
    (hB : NormLe (natPow a ha (ofGaussian s)) B) :
    NormLe (natPow b (Nat.le_trans ha hab) (ofGaussian s)) B := by
  have hb : 1 ≤ b := Nat.le_trans ha hab
  let u := twoAtanhVal
    ((((b : Nat) : Rational) - ((a : Nat) : Rational)) /
      (((b : Nat) : Rational) + ((a : Nat) : Rational)))
    (natRatioArg_bounds ha hab).1 (natRatioArg_bounds ha hab).2
  have hLog : Eqv (logNat b hb) (ComplexVal.add (logNat a ha) u) :=
    eqv_trans (eqv_symm (add_sub_cancel_eqv (logNat a ha) (logNat b hb)))
      (add_congr (eqv_refl _) (logNat_sub_eqv_twoAtanhVal ha hab))
  have hPowSplit : Eqv (natPow b hb (ofGaussian s))
      (ComplexVal.mul (natPow a ha (ofGaussian s))
        (expVal (ComplexVal.mul (ofGaussian (-s)) u))) := by
    unfold natPow
    apply eqv_trans (expVal_congr (eqv_trans (mul_congr (eqv_refl _) hLog) (left_distrib _ _ _)))
    apply eqv_trans (expVal_add _ _)
    exact mul_congr (eqv_refl _) (expVal_congr (mul_congr (eqv_symm (ofGaussian_neg s)) (eqv_refl u)))
  have hFac : NormLe (expVal (ComplexVal.mul (ofGaussian (-s)) u)) 1 :=
    expVal_neg_mul_twoAtanhVal_normLe (natRatioArg_bounds ha hab).1 (natRatioArg_bounds ha hab).2 hsRe
  have hProd := normLe_of_eqv (eqv_symm hPowSplit) (normLe_mul hB hFac)
  rwa [_root_.mul_one] at hProd

/-- **Explicit step-difference bound** for Abel summation on `Re(s) > 0`:
if `1 ≤ n`, `2 * (1 + normSq s) ≤ n`, and `NormLe (natPow n hn (ofGaussian ⟨s.re + 1, s.im⟩)) B`, then
`NormLe (sub (natPow n hn (ofGaussian s)) (natPow (n + 1) _ (ofGaussian s))) (4 * (1 + normSq s) * B)`. -/
public theorem natPow_step_diff_normLe {n : Nat} (hn : 1 ≤ n) {s : Canonical} {B : Rational}
    (hN : 2 * (1 + normSq s) ≤ ((n : Nat) : Rational))
    (hB : NormLe (natPow n hn (ofGaussian ⟨s.re + 1, s.im⟩)) B) :
    NormLe (ComplexVal.sub (natPow n hn (ofGaussian s)) (natPow (n + 1) (Nat.succ_pos n) (ofGaussian s)))
      (4 * (1 + normSq s) * B) := by
  have hnPos : (0 : Rational) < ((n : Nat) : Rational) := natCast_pos_direct hn
  have hBsPos : 0 < 1 + normSq s :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) (normSq_nonneg s)
  have hArgEq : (((n + 1 : Nat) : Rational) - ((n : Nat) : Rational)) /
      (((n + 1 : Nat) : Rational) + ((n : Nat) : Rational)) =
      1 / (2 * ((n : Nat) : Rational) + 1) := by
    rw [NatCast.add, Nat.cast_one]
    have h1 : ((n : Nat) : Rational) + 1 - ((n : Nat) : Rational) = 1 := by ring1
    have h2 : ((n : Nat) : Rational) + 1 + ((n : Nat) : Rational) = 2 * ((n : Nat) : Rational) + 1 := by ring1
    rw [h1, h2]
  have hArg0 : 0 ≤ (1 : Rational) / (2 * ((n : Nat) : Rational) + 1) :=
    hArgEq ▸ (natRatioArg_bounds hn (Nat.le_succ n)).1
  have hArg1 : (1 : Rational) / (2 * ((n : Nat) : Rational) + 1) < 1 :=
    hArgEq ▸ (natRatioArg_bounds hn (Nat.le_succ n)).2
  let x : Rational := 1 / (2 * ((n : Nat) : Rational) + 1)
  have h2n1Pos : 0 < 2 * ((n : Nat) : Rational) + 1 :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct
      (Arithmetic.mul_pos_direct (by decide +kernel) hnPos) (by decide +kernel)
  have hxLeHalf : x ≤ 1 / 2 := by
    apply (Field.div_le_iff_pos h2n1Pos).mpr
    have h1n : (1 : Rational) ≤ ((n : Nat) : Rational) := natCast_le_direct hn
    apply Arithmetic.le_of_mul_le_mul_right_direct _ (by decide +kernel : (0 : Rational) < 2)
    have hR : (1 / 2 : Rational) * (2 * ((n : Nat) : Rational) + 1) * 2 = 2 * ((n : Nat) : Rational) + 1 := by
      calc _ = ((1 / 2 : Rational) * 2) * (2 * ((n : Nat) : Rational) + 1) := by ring1
        _ = 1 * (2 * ((n : Nat) : Rational) + 1) := by rw [div_mul_cancel_of_ne 1 2 (by decide +kernel)]
        _ = _ := _root_.one_mul _
    rw [hR]
    have hD : (2 * ((n : Nat) : Rational) + 1) - 1 * 2 = 2 * (((n : Nat) : Rational) - 1) + 1 := by ring1
    exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸
      _root_.add_nonneg (Arithmetic.mul_nonneg_direct (by decide +kernel) (Arithmetic.sub_nonneg_direct h1n))
        (by decide +kernel))
  -- `|twoAtanhVal x| ≤ 2 / n` via `twoAtanhVal_step_bound` at `t = 0`!
  have hAtanhNorm : NormLe (twoAtanhVal x hArg0 hArg1) (2 / ((n : Nat) : Rational)) := by
    have hStep := twoAtanhVal_step_bound (t := 0) (h := x) (x := 1 / 2)
      (Basic.le_refl 0) hArg0 (by rwa [_root_.zero_add]) (by decide +kernel)
    have hZeroSub : Eqv
        (ComplexVal.sub (ComplexVal.sub (twoAtanhVal (0 + x) (_root_.add_nonneg (Basic.le_refl 0) hArg0)
            ((by rwa [_root_.zero_add] : 0 + x ≤ 1 / 2).trans_lt (by decide +kernel)))
          (twoAtanhVal 0 (Basic.le_refl 0) (by decide +kernel)))
          (ofGaussian ⟨2 * x / (1 - 0 ^ 2), 0⟩))
        (ComplexVal.sub (twoAtanhVal x hArg0 hArg1) (ofGaussian ⟨2 * x, 0⟩)) := by
      have h0x : (0 : Rational) + x = x := _root_.zero_add x
      have h2x : 2 * x / (1 - (0 : Rational) ^ 2) = 2 * x := by
        have h1 : (1 : Rational) - 0 ^ 2 = 1 := by decide +kernel
        rw [h1]
        have h := div_mul_cancel_of_ne (2 * x) 1 (by decide +kernel)
        rwa [_root_.mul_one] at h
      exact sub_congr
        (eqv_trans (sub_congr (twoAtanhVal_eq_of_eq _ _ hArg0 hArg1 h0x) twoAtanhVal_zero) (sub_zero_eqv _))
        (by rw [h2x]; exact eqv_refl _)
    have hDiff2x := normLe_of_eqv hZeroSub hStep
    have h2xNorm : NormLe (ofGaussian ⟨2 * x, 0⟩) (2 * x) :=
      (normLe_ofGaussian_iff _ (Arithmetic.mul_nonneg_direct (by decide +kernel) hArg0)).mpr (by rw [normSq_real])
    have hSum := normLe_of_eqv (add_sub_cancel_eqv (ofGaussian ⟨2 * x, 0⟩) (twoAtanhVal x hArg0 hArg1))
      (normLe_add h2xNorm hDiff2x)
    refine normLe_mono hSum ?_
    have hQuad : 2 * x ^ 2 / (1 - (1 / 2 : Rational)) ^ 2 = 8 * x ^ 2 := by
      have h4 : (1 - (1 / 2 : Rational)) ^ 2 = 1 / 4 := by decide +kernel
      rw [h4]
      apply mul_right_cancel_of_ne (by decide +kernel : (1 / 4 : Rational) ≠ 0)
      rw [div_mul_cancel_of_ne _ _ (by decide +kernel)]
      have h84 : (8 : Rational) * (1 / 4 : Rational) = 2 := by decide +kernel
      calc
        2 * x ^ 2 = (8 * (1 / 4 : Rational)) * x ^ 2 := by rw [h84]
        _ = (8 * x ^ 2) * (1 / 4 : Rational) := by ring1
    rw [hQuad]
    -- `(2*(2n+1) + 8) / (2n+1)^2 = (4n + 10) / (4n^2 + 4n + 1) ≤ 2 / n` for all `n ≥ 1`.
    have hClear : 2 * x + 8 * x ^ 2 ≤ 2 / ((n : Nat) : Rational) := by
      unfold x
      have hSq : (1 / (2 * ((n : Nat) : Rational) + 1)) ^ 2 = 1 / (2 * ((n : Nat) : Rational) + 1) ^ 2 := by
        rw [div_pow_rat 1 _ h2n1Pos.ne' 2, _root_.one_pow 2]
      rw [hSq]
      have hDenSqPos : 0 < (2 * ((n : Nat) : Rational) + 1) ^ 2 := Arithmetic.pow_pos_direct h2n1Pos 2
      have hProdPos : 0 < ((n : Nat) : Rational) * (2 * ((n : Nat) : Rational) + 1) ^ 2 :=
        Arithmetic.mul_pos_direct hnPos hDenSqPos
      apply Arithmetic.le_of_mul_le_mul_right_direct _ hProdPos
      set N := ((n : Nat) : Rational)
      have hLHS : (2 * (1 / (2 * N + 1)) + 8 * (1 / (2 * N + 1) ^ 2)) * (N * (2 * N + 1) ^ 2) =
          N * (4 * N + 10) := by
        rw [_root_.add_mul]
        have hT1 : 2 * (1 / (2 * N + 1)) * (N * (2 * N + 1) ^ 2) = 2 * N * (2 * N + 1) := by
          rw [pow_two]
          calc _ = 2 * N * (2 * N + 1) * (1 / (2 * N + 1) * (2 * N + 1)) := by ring1
            _ = 2 * N * (2 * N + 1) * 1 := by rw [div_mul_cancel_of_ne 1 _ h2n1Pos.ne']
            _ = _ := _root_.mul_one _
        have hT2 : 8 * (1 / (2 * N + 1) ^ 2) * (N * (2 * N + 1) ^ 2) = 8 * N := by
          calc _ = 8 * N * (1 / (2 * N + 1) ^ 2 * (2 * N + 1) ^ 2) := by ring1
            _ = 8 * N * 1 := by rw [div_mul_cancel_of_ne 1 _ hDenSqPos.ne']
            _ = _ := _root_.mul_one _
        rw [hT1, hT2]; ring1
      have hRHS : (2 / N) * (N * (2 * N + 1) ^ 2) = 2 * (2 * N + 1) ^ 2 := by
        calc _ = (2 / N * N) * (2 * N + 1) ^ 2 := by ring1
          _ = 2 * (2 * N + 1) ^ 2 := by rw [div_mul_cancel_of_ne 2 N hnPos.ne']
      rw [hLHS, hRHS]
      have h1N : (1 : Rational) ≤ N := natCast_le_direct hn
      have hDiff : 2 * (2 * N + 1) ^ 2 - N * (4 * N + 10) = 2 * N * (2 * (N - 1) + 1) + 2 := by ring1
      exact Arithmetic.le_of_sub_nonneg_direct (hDiff.symm ▸
        _root_.add_nonneg
          (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) hnPos.le)
            (_root_.add_nonneg (Arithmetic.mul_nonneg_direct (by decide +kernel) (Arithmetic.sub_nonneg_direct h1N))
              (by decide +kernel)))
          (by decide +kernel))
    exact hClear
  -- Now `u := -s * (log(n+1) - log(n))` has `NormLe u (2 * (1 + normSq s) / n) ≤ 1 / 2`!
  let u := ComplexVal.mul (ofGaussian (-s)) (twoAtanhVal x hArg0 hArg1)
  have hSBound : NormLe (ofGaussian (-s)) (1 + normSq s) := by
    refine (normLe_ofGaussian_iff (-s) hBsPos.le).mpr ?_
    rw [normSq_neg]; exact normSq_le_one_add_normSq_sq s
  have huNorm : NormLe u (2 * (1 + normSq s) / ((n : Nat) : Rational)) := by
    have hM := normLe_mul hSBound hAtanhNorm
    have hE : (1 + normSq s) * (2 / ((n : Nat) : Rational)) = 2 * (1 + normSq s) / ((n : Nat) : Rational) := by
      change (1 + normSq s) * (2 * _) = (2 * (1 + normSq s)) * _; ring1
    rwa [hE] at hM
  have hr0 : 0 ≤ 2 * (1 + normSq s) / ((n : Nat) : Rational) :=
    Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) hBsPos.le) hnPos.le
  have hrLe1 : 2 * (1 + normSq s) / ((n : Nat) : Rational) ≤ 1 := by
    apply (Field.div_le_iff_pos hnPos).mpr
    rwa [_root_.one_mul]
  have hTay := expVal_taylor_quad hr0 hrLe1 huNorm
  have hOneSubExp : NormLe (ComplexVal.sub ComplexVal.one (expVal u))
      (4 * (1 + normSq s) / ((n : Nat) : Rational)) := by
    have hExpSub1 : NormLe (ComplexVal.sub (expVal u) ComplexVal.one)
        ((2 * (1 + normSq s) / ((n : Nat) : Rational)) ^ 2 +
          2 * (1 + normSq s) / ((n : Nat) : Rational)) := by
      have hSubEq : Eqv (ComplexVal.sub (ComplexVal.add ComplexVal.one u) ComplexVal.one) u := by
        apply eqv_trans (sub_eqv_add_neg _ _)
        apply eqv_trans (add_congr (add_comm _ _) (eqv_refl _))
        apply eqv_trans (add_assoc _ _ _)
        exact eqv_trans (add_congr (eqv_refl u) (add_neg_eqv_zero ComplexVal.one)) (add_zero u)
      exact normLe_sub_trans hTay (normLe_of_eqv (eqv_symm hSubEq) huNorm)
    refine normLe_mono (normLe_sub_symm hExpSub1) ?_
    set r := 2 * (1 + normSq s) / ((n : Nat) : Rational)
    have hrSq : r ^ 2 ≤ r := by
      have hM := Arithmetic.mul_le_mul_of_nonneg_left_direct hrLe1 hr0
      rw [_root_.mul_one, ← pow_two] at hM
      exact hM
    have hA := Arithmetic.add_le_add_direct hrSq (Basic.le_refl r)
    have h2r : r + r = 4 * (1 + normSq s) / ((n : Nat) : Rational) := by
      unfold r
      change (2 * (1 + normSq s)) * _ + (2 * (1 + normSq s)) * _ = (4 * (1 + normSq s)) * _; ring1
    rwa [h2r] at hA
  -- Multiply by `natPow n hn (ofGaussian s)` and fold `1 / n` into `natPow n hn (ofGaussian ⟨s.re + 1, s.im⟩)`!
  have hDiffFactor : Eqv
      (ComplexVal.mul (natPow n hn (ofGaussian s)) (ComplexVal.sub ComplexVal.one (expVal u)))
      (ComplexVal.sub (natPow n hn (ofGaussian s)) (natPow (n + 1) (Nat.succ_pos n) (ofGaussian s))) := by
    apply eqv_trans (ComplexVal.left_distrib_sub _ _ _)
    apply sub_congr (mul_one _)
    have hLog : Eqv (logNat (n + 1) (Nat.succ_pos n)) (ComplexVal.add (logNat n hn) (twoAtanhVal x hArg0 hArg1)) :=
      eqv_trans (eqv_symm (add_sub_cancel_eqv (logNat n hn) (logNat (n + 1) (Nat.succ_pos n))))
        (add_congr (eqv_refl _)
          (eqv_trans (logNat_sub_eqv_twoAtanhVal hn (Nat.le_succ n))
            (twoAtanhVal_eq_of_eq _ _ hArg0 hArg1 hArgEq)))
    apply eqv_symm
    unfold natPow
    apply eqv_trans (expVal_congr (eqv_trans (mul_congr (eqv_refl _) hLog) (left_distrib _ _ _)))
    apply eqv_trans (expVal_add _ _)
    exact mul_congr (eqv_refl _) (expVal_congr (mul_congr (eqv_symm (ofGaussian_neg s)) (eqv_refl _)))
  have hNatShift : Eqv
      (ComplexVal.mul (ofGaussian ⟨1 / ((n : Nat) : Rational), 0⟩) (natPow n hn (ofGaussian s)))
      (natPow n hn (ofGaussian ⟨s.re + 1, s.im⟩)) := by
    have h1 : Eqv (ofGaussian ⟨1 / ((n : Nat) : Rational), 0⟩)
        (natPow n hn (ofGaussian ⟨((1 : Nat) : Rational), 0⟩)) := by
      have h := natPow_ofNat n hn 1
      rw [pow_one] at h; exact eqv_symm h
    have hAdd : (⟨((1 : Nat) : Rational), 0⟩ : Canonical) + s = ⟨s.re + 1, s.im⟩ := by
      apply ext
      · change (1 : Rational) + s.re = s.re + 1; ring1
      · change (0 : Rational) + s.im = s.im; ring1
    apply eqv_trans (mul_congr h1 (eqv_refl _))
    apply eqv_trans (eqv_symm (natPow_add_exp n hn _ _))
    exact natPow_congr n hn (eqv_trans (eqv_symm (ofGaussian_add _ _)) (by rw [hAdd]; exact eqv_refl _))
  -- Rewrite `(4 * (1 + normSq s) / n) * |n^{-s}|` as `4 * (1 + normSq s) * |n^{-(s+1)}|`!
  have hScalEq : Eqv
      (ComplexVal.mul (ComplexVal.mul (ofGaussian ⟨((n : Nat) : Rational), 0⟩)
          (ComplexVal.sub ComplexVal.one (expVal u)))
        (natPow n hn (ofGaussian ⟨s.re + 1, s.im⟩)))
      (ComplexVal.sub (natPow n hn (ofGaussian s)) (natPow (n + 1) (Nat.succ_pos n) (ofGaussian s))) := by
    apply eqv_trans (mul_congr (eqv_refl _) (eqv_symm hNatShift))
    apply eqv_trans (eqv_symm (mul_assoc _ _ _))
    have hSwap : Eqv
        (ComplexVal.mul (ComplexVal.mul (ofGaussian ⟨((n : Nat) : Rational), 0⟩)
            (ComplexVal.sub ComplexVal.one (expVal u)))
          (ofGaussian ⟨1 / ((n : Nat) : Rational), 0⟩))
        (ComplexVal.sub ComplexVal.one (expVal u)) := by
      apply eqv_trans (mul_assoc _ _ _)
      apply eqv_trans (mul_congr (eqv_refl _) (mul_comm _ _))
      apply eqv_trans (eqv_symm (mul_assoc _ _ _))
      have hCancel : (⟨((n : Nat) : Rational), 0⟩ : Canonical) * ⟨1 / ((n : Nat) : Rational), 0⟩ = 1 := by
        rw [real_mul_real]
        have hC : ((n : Nat) : Rational) * (1 / ((n : Nat) : Rational)) = 1 := by
          rw [_root_.mul_comm]; exact div_mul_cancel_of_ne 1 _ hnPos.ne'
        rw [hC]; rfl
      apply eqv_trans (mul_congr (eqv_trans (eqv_symm (ofGaussian_mul _ _)) (by rw [hCancel]; exact eqv_refl _))
        (eqv_refl _))
      exact one_mul _
    exact eqv_trans (mul_congr hSwap (eqv_refl _)) (eqv_trans (mul_comm _ _) hDiffFactor)
  have hNormN : NormLe (ofGaussian ⟨((n : Nat) : Rational), 0⟩) ((n : Nat) : Rational) :=
    (normLe_ofGaussian_iff _ hnPos.le).mpr (by rw [normSq_real])
  have hFirst := normLe_mul hNormN hOneSubExp
  have hFirstSimp : ((n : Nat) : Rational) * (4 * (1 + normSq s) / ((n : Nat) : Rational)) =
      4 * (1 + normSq s) := by
    rw [_root_.mul_comm]; exact div_mul_cancel_of_ne _ _ hnPos.ne'
  rw [hFirstSimp] at hFirst
  exact normLe_of_eqv hScalEq (normLe_mul hFirst hB)

/-- Definitional equation for `logNat` in terms of `twoAtanhVal` and `natLogArg`. -/
public theorem logNat_eq_twoAtanhVal (n : Nat) (hn : 1 ≤ n) :
    logNat n hn = twoAtanhVal (natLogArg n) (natLogArg_bounds hn).1 (natLogArg_bounds hn).2 := by
  rfl

/-- Definitional equation for `natPow` in terms of `expVal` and `logNat`. -/
public theorem natPow_eq_expVal (n : Nat) (hn : 1 ≤ n) (s : ComplexVal) :
    natPow n hn s = expVal (ComplexVal.mul (ComplexVal.neg s) (logNat n hn)) := by
  rfl

end Purelib.NumberTheory.Dirichlet
