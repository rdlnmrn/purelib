module

public import Purelib.Approximation.Gaussian.Name.Coherent.Conjugation
public import Purelib.Approximation.Gaussian.Name.Coherent.Law.Basic

public import Purelib.NumberTheory.Dirichlet.ComplexExp.Range
public import Purelib.Calculus.Analytic.ComplexVal
public import Purelib.Calculus.Analytic.Element
public import Purelib.Calculus.Analytic.RatElement
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.NumberTheory.Dirichlet.RatSeries
import Purelib.Calculus.Analytic.ComplexVal.CCL
import Purelib.Algebra.FiniteSum.Prefix
import Purelib.Algebra.Group.Negation
import Purelib.Algebra.NatCast
import Purelib.Calculus.Analytic.Majorant
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Gaussian.Norm.Power.Square
import Purelib.Data.Gaussian.Norm.SharpTriangle
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! Native CCL complex exponentiation and its sharp analytic addition, norm, Taylor and injectivity laws. -/

namespace Purelib.NumberTheory.Dirichlet

open Purelib.Approximation.Gaussian.Exponential.Progressive
open Purelib.Algebra
open Purelib.Algebra.FiniteSum
open Purelib.Calculus.Analytic
open Purelib.Calculus.Analytic.ComplexVal
open Purelib.Calculus.Analytic.Majorant
open Purelib.Data.Gaussian.Basic (Canonical ext)
open Purelib.Data.Gaussian.Norm.Basic
  (normSq normSq_eq_canonical normSq_nonneg normSq_zero normSq_one normSq_neg normSq_mul)
open Purelib.Data.Gaussian.Norm.SharpTriangle
  (rat_le_of_sq_le_sq rat_le_of_forall_add_pos rat_le_sq_of_forall_add_pos
   normSq_add_le_sq normSq_mul_le_sq normSq_pow_le_sq)
open Purelib.Data.Gaussian.RationalEmbedding (normSq_realPoint)
open Purelib.Data.Gaussian.Norm.Power (normSq_le_one_add_normSq_sq)
open Purelib.Data.Nat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct natCast_le_direct)
open Purelib.Data.Rat.Fraction.Field
  (div_mul_cancel_of_ne mul_right_cancel_of_ne mul_pow_direct two_halves)
open Purelib.Data.Rat.Fraction.Order

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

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

private theorem real_pow (q : Rational) : ∀ k : Nat, (⟨q, 0⟩ : Canonical) ^ k = ⟨q ^ k, 0⟩
  | 0 => rfl
  | k + 1 => by rw [pow_succ, pow_succ, real_pow q k, real_mul_real]

private theorem div_one_rat (a : Rational) : a / 1 = a := by
  have h := div_mul_cancel_of_ne a 1 (by decide +kernel)
  rwa [_root_.mul_one] at h

private theorem normLe_of_mul_eqv_one_and_normGe {x y : ComplexVal} {δ : Rational}
    (hδ : 0 < δ) (hMul : Eqv (ComplexVal.mul x y) ComplexVal.one) (hy : NormGe y δ) :
    NormLe x (1 / δ) := by
  have hInv : Eqv x (ComplexVal.inv y δ hδ hy) := by
    have h1 := eqv_trans (eqv_symm (mul_one x))
      (mul_congr (eqv_refl x) (eqv_symm (mul_inv_eqv_one hδ hy)))
    have h2 := eqv_trans h1 (eqv_symm (mul_assoc x y (ComplexVal.inv y δ hδ hy)))
    exact eqv_trans h2 (eqv_trans (mul_congr hMul (eqv_refl _)) (one_mul _))
  exact normLe_of_eqv (eqv_symm hInv) (normLe_inv hδ hy)

/-- Exact complex conjugation on `ℚ(i)`. -/
@[expose] public def conjG (q : Canonical) : Canonical :=
  ⟨q.re, -q.im⟩

/-- Realness predicate on `ComplexVal`: `conj z ≈ z`. -/
@[expose] public def IsRealVal (z : ComplexVal) : Prop :=
  Eqv (conj z) z

/-- Transport realness along sharp equivalence. -/
public theorem IsRealVal.of_eqv {x y : ComplexVal} (same : Eqv x y) (hy : IsRealVal y) : IsRealVal x :=
  eqv_trans (conj_congr same) (eqv_trans hy (eqv_symm same))

/-- The sharp sum of two real values is real. -/
public theorem IsRealVal.add {x y : ComplexVal} (hx : IsRealVal x) (hy : IsRealVal y) :
    IsRealVal (ComplexVal.add x y) :=
  eqv_trans (conj_add x y) (add_congr hx hy)

/-- The sharp negative of a real value is real. -/
public theorem IsRealVal.neg {x : ComplexVal} (hx : IsRealVal x) : IsRealVal (ComplexVal.neg x) :=
  eqv_trans (conj_neg x) (neg_congr hx)

private theorem conjG_add (p q : Canonical) : conjG (p + q) = conjG p + conjG q := by
  apply ext
  · rfl
  · change -(p.im + q.im) = -p.im + -q.im; ring1

private theorem conjG_mul (p q : Canonical) : conjG (p * q) = conjG p * conjG q := by
  apply ext
  · change p.re * q.re - p.im * q.im = p.re * q.re - (-p.im) * (-q.im); ring1
  · change -(p.re * q.im + p.im * q.re) = p.re * (-q.im) + (-p.im) * q.re; ring1

private theorem conjG_pow (p : Canonical) : ∀ k : Nat, conjG (p ^ k) = (conjG p) ^ k
  | 0 => by
      rw [pow_zero, pow_zero]
      apply ext
      · change (1 : Rational) = 1; rfl
      · change -(0 : Rational) = 0; ring1
  | k + 1 => by rw [pow_succ, pow_succ, conjG_mul, conjG_pow p k]

private theorem normSq_conjG (q : Canonical) : normSq (conjG q) = normSq q := by
  rw [normSq_eq_canonical, normSq_eq_canonical]
  change q.re * q.re + (-q.im) * (-q.im) = q.re * q.re + q.im * q.im
  ring1

private theorem unit_circle_rat_err {η δ B : Rational} (hδPos : 0 < δ)
    (hδLe1 : δ ≤ 1) (hBPos : 0 < B) (hδLeFrac : δ ≤ η / (4 * (2 * B + 1))) :
    δ * B + (B + δ) * δ ≤ η / 4 := by
  have h2B1Pos : 0 < 2 * B + 1 :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct
      (Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 2) hBPos)
      (by decide +kernel : (0 : Rational) ≤ 1)
  have hDenPos : 0 < 4 * (2 * B + 1) :=
    Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 4) h2B1Pos
  have h1 : δ * B + (B + δ) * δ ≤ δ * (2 * B + 1) := by
    have hDiff : δ * (2 * B + 1) - (δ * B + (B + δ) * δ) = δ * (1 - δ) := by ring1
    exact Arithmetic.le_of_sub_nonneg_direct (hDiff.symm ▸
      Arithmetic.mul_nonneg_direct hδPos.le (Arithmetic.sub_nonneg_direct hδLe1))
  have h2 : δ * (2 * B + 1) ≤ η / 4 := by
    have hM := Arithmetic.mul_le_mul_of_nonneg_right_direct hδLeFrac h2B1Pos.le
    have hSimp : η / (4 * (2 * B + 1)) * (2 * B + 1) = η / 4 := by
      have h4Ne : (4 : Rational) ≠ 0 := by decide +kernel
      apply mul_right_cancel_of_ne h4Ne
      rw [div_mul_cancel_of_ne η 4 h4Ne]
      calc
        η / (4 * (2 * B + 1)) * (2 * B + 1) * 4 =
            η / (4 * (2 * B + 1)) * (4 * (2 * B + 1)) := by ring1
        _ = η := div_mul_cancel_of_ne η _ hDenPos.ne'
    rwa [hSimp] at hM
  exact Basic.le_trans _ _ _ h1 h2

private theorem unit_circle_one_add_quarter_le {η : Rational} (hη : 0 < η) :
    1 + η / 4 ≤ (1 + η / 2) ^ 2 := by
  have h2Ne : (2 : Rational) ≠ 0 := by decide +kernel
  have h4Ne : (4 : Rational) ≠ 0 := by decide +kernel
  have hQ : 3 * (η / 4) = η - η / 4 := by
    apply mul_right_cancel_of_ne h4Ne
    calc
      3 * (η / 4) * 4 = 3 * (η / 4 * 4) := by ring1
      _ = 3 * η := by rw [div_mul_cancel_of_ne η 4 h4Ne]
      _ = 4 * η - η := by ring1
      _ = 4 * η - (η / 4 * 4) := by rw [div_mul_cancel_of_ne η 4 h4Ne]
      _ = (η - η / 4) * 4 := by ring1
  have hDiff : (1 + η / 2) ^ 2 - (1 + η / 4) = 3 * (η / 4) + (η / 2) ^ 2 := by
    rw [hQ]
    have hTwo : 2 * (η / 2) = η := by
      rw [_root_.mul_comm]; exact div_mul_cancel_of_ne η 2 h2Ne
    calc
      (1 + η / 2) ^ 2 - (1 + η / 4) = 2 * (η / 2) - η / 4 + (η / 2) ^ 2 := by ring1
      _ = η - η / 4 + (η / 2) ^ 2 := by rw [hTwo]
  exact Arithmetic.le_of_sub_nonneg_direct (hDiff.symm ▸
    add_nonneg (Arithmetic.mul_nonneg_direct (by decide +kernel)
      (Field.div_pos_direct hη (by decide +kernel)).le) (Arithmetic.sq_nonneg_direct (η / 2)))

private theorem mul_conjG_eq_normSq (q : Canonical) :
    q * conjG q = ⟨normSq q, 0⟩ := by
  rw [normSq_eq_canonical]
  apply ext
  · change q.re * q.re - q.im * -q.im = q.re * q.re + q.im * q.im; ring1
  · change q.re * -q.im + q.im * q.re = 0; ring1

private theorem normSq_approx_sub_one_le {z : ComplexVal}
    (hUnit : Eqv (ComplexVal.mul z (conj z)) ComplexVal.one)
    {δ : Rational} (hδPos : 0 < δ) (q : Canonical) (hqEq : q = z.approx δ hδPos) :
    normSq q - 1 ≤ δ * boundOf z + (boundOf z + δ) * δ := by
  have hBPos : 0 < boundOf z := (by decide +kernel : (0 : Rational) < 2).trans_le (boundOf_ge_two z)
  have hU : NormLe (ComplexVal.sub (ofGaussian q) z) δ := by
    rw [hqEq]; exact normLe_approx_sub z δ hδPos
  have hUC : NormLe (ComplexVal.sub (ofGaussian (conjG q)) (conj z)) δ := by
    have hSubEq : Eqv (conj (ComplexVal.sub (ofGaussian q) z))
        (ComplexVal.sub (ofGaussian (conjG q)) (conj z)) :=
      eqv_trans (conj_sub _ _) (sub_congr (conj_ofGaussian _) (eqv_refl _))
    exact normLe_of_eqv hSubEq (normLe_conj hU)
  have hUNorm : NormLe (ofGaussian q) (boundOf z + δ) :=
    normLe_of_eqv (add_sub_cancel_eqv z (ofGaussian q)) (normLe_add (normLe_boundOf z) hU)
  have hZCNorm : NormLe (conj z) (boundOf z) := normLe_conj (normLe_boundOf z)
  have hProdDiff :
      NormLe (ComplexVal.sub (ofGaussian (q * conjG q)) (ComplexVal.mul z (conj z)))
        (δ * boundOf z + (boundOf z + δ) * δ) := by
    have hEq : Eqv
        (ComplexVal.add
          (ComplexVal.mul (ofGaussian q) (ComplexVal.sub (ofGaussian (conjG q)) (conj z)))
          (ComplexVal.mul (ComplexVal.sub (ofGaussian q) z) (conj z)))
        (ComplexVal.sub (ofGaussian (q * conjG q)) (ComplexVal.mul z (conj z))) := by
      apply eqv_trans (add_congr (ComplexVal.left_distrib_sub _ _ _) (ComplexVal.right_distrib_sub _ _ _))
      exact eqv_trans (add_sub_sub _ _ _) (sub_congr (eqv_symm (ofGaussian_mul _ _)) (eqv_refl _))
    have hComm : (boundOf z + δ) * δ + δ * boundOf z = δ * boundOf z + (boundOf z + δ) * δ := by ring1
    exact hComm ▸ normLe_of_eqv hEq (normLe_add (normLe_mul hUNorm hUC) (normLe_mul hU hZCNorm))
  have hOneDiff :
      NormLe (ofGaussian (⟨normSq q - 1, 0⟩ : Canonical))
        (δ * boundOf z + (boundOf z + δ) * δ) := by
    have hS : (⟨normSq q - 1, 0⟩ : Canonical) = ⟨normSq q, 0⟩ - 1 := by
      apply ext
      · change normSq q - 1 = normSq q - 1; rfl
      · change (0 : Rational) = 0 - 0; ring1
    have hSub1 : Eqv (ofGaussian (⟨normSq q - 1, 0⟩ : Canonical))
        (ComplexVal.sub (ofGaussian (⟨normSq q, 0⟩ : Canonical)) ComplexVal.one) := by
      rw [hS]; exact ofGaussian_sub ⟨normSq q, 0⟩ 1
    have hEq : Eqv
        (ComplexVal.sub (ofGaussian (q * conjG q)) (ComplexVal.mul z (conj z)))
        (ofGaussian (⟨normSq q - 1, 0⟩ : Canonical)) := by
      rw [mul_conjG_eq_normSq q]
      exact eqv_trans (sub_congr (eqv_refl _) hUnit) (eqv_symm hSub1)
    exact normLe_of_eqv hEq hProdDiff
  have hBndNonneg : 0 ≤ δ * boundOf z + (boundOf z + δ) * δ :=
    add_nonneg (Arithmetic.mul_nonneg_direct hδPos.le hBPos.le)
      (Arithmetic.mul_nonneg_direct (add_nonneg hBPos.le hδPos.le) hδPos.le)
  have hNormSqLe := (normLe_ofGaussian_iff _ hBndNonneg).mp hOneDiff
  exact rat_le_of_sq_le_sq ((normSq_realPoint _).symm.trans_le hNormSqLe) hBndNonneg

/-- If `Eqv (mul z (conj z)) one`, then `NormLe z 1` (unit circle). -/
public theorem normLe_one_of_mul_conj_one {z : ComplexVal}
    (hUnit : Eqv (ComplexVal.mul z (conj z)) ComplexVal.one) :
    NormLe z 1 := by
  refine ⟨by decide +kernel, fun e he => ?_⟩
  apply rat_le_sq_of_forall_add_pos (add_nonneg (by decide +kernel) he.le)
  intro η hη
  have hBPos : 0 < boundOf z := (by decide +kernel : (0 : Rational) < 2).trans_le (boundOf_ge_two z)
  have h2B1Pos : 0 < 2 * boundOf z + 1 :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct
      (Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 2) hBPos)
      (by decide +kernel : (0 : Rational) ≤ 1)
  have hDenPos : 0 < 4 * (2 * boundOf z + 1) :=
    Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 4) h2B1Pos
  obtain ⟨δ, hδEq⟩ : ∃ δ : Rational,
      δ = min (min (1 / 2 : Rational) (η / 2)) (η / (4 * (2 * boundOf z + 1))) := ⟨_, rfl⟩
  have hδPos : 0 < δ := by
    rw [hδEq]
    exact Basic.lt_min (Basic.lt_min (by decide +kernel) (Field.div_pos_direct hη (by decide +kernel)))
      (Field.div_pos_direct hη hDenPos)
  have hδLe1 : δ ≤ 1 := by
    rw [hδEq]
    exact Basic.le_trans _ _ _ (Basic.le_trans _ _ _ (Basic.min_le_left _ _) (Basic.min_le_left _ _))
      (by decide +kernel)
  have hδLeHalf : δ ≤ η / 2 := by
    rw [hδEq]
    exact Basic.le_trans _ _ _ (Basic.min_le_left _ _) (Basic.min_le_right _ _)
  have hδLeFrac : δ ≤ η / (4 * (2 * boundOf z + 1)) := by
    rw [hδEq]
    exact Basic.min_le_right _ _
  obtain ⟨q, hqEq⟩ : ∃ q : Canonical, q = z.approx δ hδPos := ⟨_, rfl⟩
  have hSubLe := normSq_approx_sub_one_le hUnit hδPos q hqEq
  have hErrLe := unit_circle_rat_err hδPos hδLe1 hBPos hδLeFrac
  have hNormDelta : normSq q ≤ (1 + η / 2) ^ 2 := by
    have h1 : normSq q ≤ 1 + η / 4 := by
      have hA := Arithmetic.add_le_add_right_direct (Basic.le_trans _ _ _ hSubLe hErrLe) 1
      have hL : normSq q - 1 + 1 = normSq q := by ring1
      have hR : η / 4 + 1 = 1 + η / 4 := by ring1
      rwa [hL, hR] at hA
    exact Basic.le_trans _ _ _ h1 (unit_circle_one_add_quarter_le hη)
  have hSplit : z.approx e he = q + (z.approx e he - q) := by ring1
  rw [hSplit]
  have hCau : normSq (z.approx e he - q) ≤ (e + δ) ^ 2 := by
    rw [hqEq]; exact z.cauchy e δ he hδPos
  have hTri := normSq_add_le_sq
    (add_nonneg (by decide +kernel) (Field.div_pos_direct hη (by decide +kernel)).le)
    (add_nonneg he.le hδPos.le) hNormDelta hCau
  have hSumLe : (1 + η / 2) + (e + δ) ≤ 1 + e + η := by
    have hA : η / 2 + δ ≤ η / 2 + η / 2 := Arithmetic.add_le_add_direct (Basic.le_refl _) hδLeHalf
    rw [two_halves η] at hA
    have h1 := Arithmetic.add_le_add_direct (Basic.le_refl (1 + e)) hA
    have hL : 1 + e + (η / 2 + δ) = (1 + η / 2) + (e + δ) := by ring1
    rwa [hL] at h1
  exact Basic.le_trans _ _ _ hTri
    (Arithmetic.pow_le_pow_direct
      (add_nonneg (add_nonneg (by decide +kernel) (Field.div_pos_direct hη (by decide +kernel)).le)
        (add_nonneg he.le hδPos.le)) hSumLe 2)

/-- Evaluate the entire exponential by native CCL range reduction and repeated squaring.

The sharp analytic reading comes from the selected output state at the requested tolerance. -/
public def expVal (z : ComplexVal) : ComplexVal :=
  ofChannel (Range.Coherent.exp z.toChannel.name) 0

/-- Each public approximation is the exact Gaussian reading of the native exponential at the requested tolerance. -/
public theorem expVal_approx (z : ComplexVal) (e : Rational) (positive : 0 < e) :
    (expVal z).approx e positive = (cursorReading (Range.Coherent.exp z.toChannel.name) e positive 0).val := (rfl)

/-- The public CCL evaluator preserves the sharp analytic series on the whole complex plane. -/
public theorem expVal_eqv_series (z : ComplexVal) : Eqv (expVal z) (seriesExp z) :=
  seriesExp_channel_readback z 0

/-- Reading further CCL bits at any output tolerance preserves the public analytic value. -/
public theorem expVal_channel_readback (z : ComplexVal) (bits : Nat) :
    Eqv (ofChannel (Range.Coherent.exp z.toChannel.name) bits) (expVal z) :=
  ofChannel_congr (left := Range.Coherent.exp z.toChannel.name)
    (Purelib.Approximation.Gaussian.Equivalence.NamedEquivalent.refl _) bits 0

/-- Reading the native exponential of an original coherent channel agrees with exponentiating its sharp reading.
The input and output cursors may emit independent numbers of bits. -/
public theorem expVal_ofChannel (input : Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed)
    (bits sourceBits : Nat) :
    Eqv (ofChannel (Range.Coherent.exp input.name) bits) (expVal (ofChannel input sourceBits)) :=
  expVal_channel_readback (ofChannel input sourceBits) bits

/-- Evaluating `expRat R` at `z` on any disk `D(0, ρ)` (`0 ≤ ρ < R`) agrees with `expVal z`. -/
public theorem expVal_eqv_eval (z : ComplexVal) (R ρ : Rational) (hR : 0 < R)
    (hρ0 : 0 ≤ ρ) (hρLt : ρ < R) (hb : NormLe z ρ) :
    Eqv (expVal z)
      (AnalyticElement.eval (expRat R hR).toAnalytic z ρ hρ0
        (by rw [RatAnalyticElement.toAnalytic_radius, expRat_radius]; exact hρLt)
        (by rw [RatAnalyticElement.toAnalytic_center, expRat_center]; exact normLe_sub_zero_of_normLe hb)) :=
  eqv_trans (expVal_eqv_series z) (seriesExp_eqv_eval z R ρ hR hρ0 hρLt hb)

/-- `expVal zero ≈ one`. -/
public theorem expVal_zero : Eqv (expVal ComplexVal.zero) ComplexVal.one :=
  eqv_trans (expVal_eqv_series _) seriesExp_zero

/-- `expVal` respects `Eqv`. -/
public theorem expVal_congr {z1 z2 : ComplexVal} (h : Eqv z1 z2) :
    Eqv (expVal z1) (expVal z2) :=
  eqv_trans (expVal_eqv_series z1) (eqv_trans (seriesExp_congr h) (eqv_symm (expVal_eqv_series z2)))

/-- Explicit Lipschitz bound for `expVal` on the ball `|z₁|, |z₂| ≤ B`. -/
public theorem expVal_lipschitz {z1 z2 : ComplexVal} {B δ : Rational}
    (_hB : 0 ≤ B) (h1 : NormLe z1 B) (h2 : NormLe z2 B)
    (hDiff : NormLe (ComplexVal.sub z1 z2) δ) :
    NormLe (ComplexVal.sub (expVal z1) (expVal z2)) (δ * expLipConst B) :=
  normLe_of_eqv (sub_congr (eqv_symm (expVal_eqv_series z1)) (eqv_symm (expVal_eqv_series z2)))
    (seriesExp_lipschitz h1 h2 hDiff)

/-- **Complex exponential addition law**: `exp(z + w) ≈ exp(z) * exp(w)` for all `z, w : ComplexVal`. -/
public theorem expVal_add (z w : ComplexVal) :
    Eqv (expVal (ComplexVal.add z w)) (ComplexVal.mul (expVal z) (expVal w)) :=
  eqv_trans (expVal_eqv_series _) (eqv_trans (seriesExp_add z w)
    (mul_congr (eqv_symm (expVal_eqv_series z)) (eqv_symm (expVal_eqv_series w))))

/-- Addition law of `expVal` on Gaussian rationals (from `expRat_cauchy_mul_coeff` + `eval_mul`). -/
public theorem expVal_add_ofGaussian (z w : Canonical) :
    Eqv (expVal (ofGaussian (z + w)))
      (ComplexVal.mul (expVal (ofGaussian z)) (expVal (ofGaussian w))) :=
  eqv_trans (expVal_congr (ofGaussian_add z w)) (expVal_add _ _)

/-- `exp(z) * exp(-z) ≈ 1` for every `z : ComplexVal`. -/
public theorem expVal_neg_mul (z : ComplexVal) :
    Eqv (ComplexVal.mul (expVal z) (expVal (ComplexVal.neg z))) ComplexVal.one :=
  eqv_trans (eqv_symm (expVal_add z (ComplexVal.neg z)))
    (eqv_trans (expVal_congr (add_neg_eqv_zero z)) expVal_zero)

/-- Negating an input with known Gaussian exponential gives the exact reciprocal. -/
public theorem expVal_neg_of_exact {z : ComplexVal} {p q : Canonical} (known : Eqv (expVal z) (ofGaussian p))
    (reciprocal : p * q = 1) : Eqv (expVal (ComplexVal.neg z)) (ofGaussian q) := by
  let w := expVal (ComplexVal.neg z)
  have exactOne : Eqv (ComplexVal.mul (expVal z) (ofGaussian q)) ComplexVal.one := by
    apply eqv_trans (mul_congr known (eqv_refl _))
    apply eqv_trans (eqv_symm (ofGaussian_mul p q))
    rw [reciprocal]
    exact eqv_refl _
  exact eqv_trans (eqv_symm (mul_one w)) (eqv_trans (mul_congr (eqv_refl w) (eqv_symm exactOne))
    (eqv_trans (eqv_symm (mul_assoc w (expVal z) (ofGaussian q)))
      (eqv_trans (mul_congr (eqv_trans (mul_comm w _) (expVal_neg_mul z)) (eqv_refl _)) (one_mul _))))

/-- Adding one copy of a sharp value to its natural multiple gives the successor multiple. -/
public theorem add_natCast_mul (z : ComplexVal) (n : Nat) :
    Eqv (ComplexVal.add (ComplexVal.mul (ofGaussian ⟨(n : Rational), 0⟩) z) z)
      (ComplexVal.mul (ofGaussian ⟨((n + 1 : Nat) : Rational), 0⟩) z) := by
  have hCast : (⟨((n + 1 : Nat) : Rational), 0⟩ : Canonical) =
      ⟨((n : Nat) : Rational), 0⟩ + 1 := by
    rw [NatCast.add]; apply ext
    · change ((n : Nat) : Rational) + 1 = ((n : Nat) : Rational) + 1; rfl
    · change (0 : Rational) = 0 + 0; ring1
  rw [hCast]
  exact eqv_trans (add_congr (eqv_refl _) (eqv_symm (one_mul z)))
    (eqv_trans (eqv_symm (right_distrib _ _ z))
      (mul_congr (eqv_symm (ofGaussian_add _ _)) (eqv_refl z)))

/-- Every natural multiple of a real sharp value is real. -/
public theorem IsRealVal.natCast_mul {z : ComplexVal} (hz : IsRealVal z) (n : Nat) :
    IsRealVal (ComplexVal.mul (ofGaussian ⟨(n : Rational), 0⟩) z) := by
  induction n with
  | zero => exact IsRealVal.of_eqv (zero_mul z) (conj_ofGaussian 0)
  | succ n ih => exact IsRealVal.of_eqv (eqv_symm (add_natCast_mul z n)) (ih.add hz)

/-- `exp(z)^n ≈ exp(n * z)` for every `z : ComplexVal` and `n : Nat`. -/
public theorem expVal_pow (z : ComplexVal) :
    ∀ n : Nat, Eqv (ComplexVal.pow (expVal z) n)
      (expVal (ComplexVal.mul (ofGaussian ⟨((n : Nat) : Rational), 0⟩) z))
  | 0 => by
      have h0 : Eqv (ComplexVal.mul (ofGaussian ⟨((0 : Nat) : Rational), 0⟩) z) ComplexVal.zero :=
        zero_mul z
      exact eqv_trans (eqv_symm expVal_zero) (expVal_congr (eqv_symm h0))
  | n + 1 => by
      change Eqv (ComplexVal.mul (ComplexVal.pow (expVal z) n) (expVal z)) _
      apply eqv_trans (mul_congr (expVal_pow z n) (eqv_refl _))
      apply eqv_trans (eqv_symm (expVal_add _ _))
      apply expVal_congr
      exact add_natCast_mul z n

/-- `conj` commutes with `expVal` on Gaussian rationals (`conj(exp(z)) ≈ exp(conj(z))`). -/
public theorem expVal_conj_ofGaussian (q : Canonical) :
    Eqv (conj (expVal (ofGaussian q))) (expVal (ofGaussian (conjG q))) := by
  have hB : 0 ≤ 1 + normSq q := add_nonneg (by decide +kernel) (normSq_nonneg q)
  have hRPos : 0 < 1 + normSq q + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct hB (by decide +kernel)
  have hLt : 1 + normSq q < 1 + normSq q + 1 := by
    have hD : (1 + normSq q + 1) - (1 + normSq q) = 1 := by ring1
    exact Arithmetic.lt_of_sub_pos_direct (hD.symm ▸ (by decide +kernel : (0 : Rational) < 1))
  have hbQ : NormLe (ofGaussian q) (1 + normSq q) :=
    (normLe_ofGaussian_iff q hB).mpr (normSq_le_one_add_normSq_sq q)
  have hbConj : NormLe (ofGaussian (conjG q)) (1 + normSq q) :=
    (normLe_ofGaussian_iff (conjG q) hB).mpr (by rw [normSq_conjG]; exact normSq_le_one_add_normSq_sq q)
  apply eqv_trans (conj_congr (expVal_eqv_eval (ofGaussian q) (1 + normSq q + 1) (1 + normSq q) hRPos hB hLt hbQ))
  apply eqv_trans _ (eqv_symm (expVal_eqv_eval (ofGaussian (conjG q)) (1 + normSq q + 1) (1 + normSq q)
    hRPos hB hLt hbConj))
  apply eqv_of_forall_normLe_sub
  intro eps hEps
  have hHalf : 0 < eps / 2 := Field.div_pos_direct hEps (by decide +kernel)
  let E := (expRat (1 + normSq q + 1) hRPos).toAnalytic
  have hLtE : 1 + normSq q < E.radius := by rw [RatAnalyticElement.toAnalytic_radius, expRat_radius]; exact hLt
  have hCQ : NormLe (ComplexVal.sub (ofGaussian q) (ofGaussian E.center)) (1 + normSq q) := by
    rw [RatAnalyticElement.toAnalytic_center, expRat_center]; exact normLe_sub_zero_of_normLe hbQ
  have hCC : NormLe (ComplexVal.sub (ofGaussian (conjG q)) (ofGaussian E.center)) (1 + normSq q) := by
    rw [RatAnalyticElement.toAnalytic_center, expRat_center]; exact normLe_sub_zero_of_normLe hbConj
  let N := E.evalCutoff (1 + normSq q) (eps / 2)
  have hT1 := AnalyticElement.eval_tail_le_eps E (ofGaussian q) (1 + normSq q) hB hLtE hCQ
    (eps / 2) hHalf N (Nat.le_refl N)
  have hT2 := AnalyticElement.eval_tail_le_eps E (ofGaussian (conjG q)) (1 + normSq q) hB hLtE hCC
    (eps / 2) hHalf N (Nat.le_refl N)
  have hPartEq : Eqv
      (conj (AnalyticElement.partialSum E (ofGaussian q) N))
      (AnalyticElement.partialSum E (ofGaussian (conjG q)) N) := by
    have hP : ∀ (p : Canonical),
        Eqv (AnalyticElement.partialSum E (ofGaussian p) N)
          (ofGaussian (Prefix.sum (fun k => ⟨1 / ((Nat.factorial k : Nat) : Rational), 0⟩ * p ^ k) N)) := by
      intro p
      apply eqv_trans _ (eqv_symm (prefixSum_ofGaussian _ N))
      apply prefixSum_congr_lt; intro k _
      rw [RatAnalyticElement.toAnalytic_coeff, expRat_coeff, RatAnalyticElement.toAnalytic_center, expRat_center]
      exact eqv_trans (mul_congr (eqv_refl _)
        (eqv_trans (pow_congr (sub_zero_eqv _) k) (eqv_symm (ofGaussian_pow p k))))
        (eqv_symm (ofGaussian_mul _ _))
    have hConjSum : ∀ m : Nat,
        conjG (Prefix.sum (fun k => ⟨1 / ((Nat.factorial k : Nat) : Rational), 0⟩ * q ^ k) m) =
          Prefix.sum (fun k => ⟨1 / ((Nat.factorial k : Nat) : Rational), 0⟩ * (conjG q) ^ k) m := by
      intro m; induction m with
      | zero =>
          apply ext
          · change (0 : Rational) = 0; rfl
          · change -(0 : Rational) = 0; ring1
      | succ s ih =>
          rw [Prefix.sum_succ, Prefix.sum_succ, conjG_add, ih, conjG_mul, conjG_pow]
          have hRealC : conjG (⟨1 / ((Nat.factorial s : Nat) : Rational), 0⟩ : Canonical) =
              ⟨1 / ((Nat.factorial s : Nat) : Rational), 0⟩ := by
            apply ext
            · change 1 / ((Nat.factorial s : Nat) : Rational) = 1 / ((Nat.factorial s : Nat) : Rational); rfl
            · change -(0 : Rational) = 0; ring1
          rw [hRealC]
    exact eqv_trans (conj_congr (hP q))
      (eqv_trans (conj_ofGaussian _) (by
        change Eqv (ofGaussian (conjG _)) _
        rw [hConjSum N]
        exact eqv_symm (hP (conjG q))))
  have hT1Conj := normLe_of_eqv (conj_sub _ _) (normLe_conj hT1)
  have hTri := normLe_sub_trans hT1Conj
    (normLe_of_eqv (sub_congr (eqv_symm hPartEq) (eqv_refl _)) (normLe_sub_symm hT2))
  rwa [two_halves eps] at hTri

/-- **Exact unit-circle norm on the imaginary axis**: `NormLe (expVal (ofGaussian ⟨0, y⟩)) 1`
for every rational `y`. -/
public theorem expVal_imag_normLe (y : Rational) :
    NormLe (expVal (ofGaussian ⟨0, y⟩)) 1 := by
  apply normLe_one_of_mul_conj_one
  apply eqv_trans (mul_congr (eqv_refl _) (expVal_conj_ofGaussian ⟨0, y⟩))
  apply eqv_trans (eqv_symm (expVal_add_ofGaussian ⟨0, y⟩ (conjG ⟨0, y⟩)))
  have hZero : (⟨0, y⟩ : Canonical) + conjG ⟨0, y⟩ = 0 := by
    apply ext
    · change (0 : Rational) + 0 = 0; ring1
    · change y + (-y) = 0; ring1
  rw [hZero]
  exact expVal_zero

/-- For every nonnegative rational `x ≥ 0`, `NormGe (expVal (ofGaussian ⟨x, 0⟩)) (1 + x)`. -/
public theorem expVal_real_ge_one_add {x : Rational} (hx : 0 ≤ x) :
    NormGe (expVal (ofGaussian ⟨x, 0⟩)) (1 + x) := by
  have h1x : 0 ≤ 1 + x := add_nonneg (by decide +kernel) hx
  have hRPos : 0 < x + 1 := Arithmetic.add_pos_of_nonneg_of_pos_direct hx (by decide +kernel)
  have hLt : x < x + 1 := by
    have hD : (x + 1) - x = 1 := by ring1
    exact Arithmetic.lt_of_sub_pos_direct (hD.symm ▸ (by decide +kernel : (0 : Rational) < 1))
  have hbX : NormLe (ofGaussian ⟨x, 0⟩) x :=
    (normLe_ofGaussian_iff ⟨x, 0⟩ hx).mpr (normSq_realPoint _).le
  have hEqv := expVal_eqv_eval (ofGaussian ⟨x, 0⟩) (x + 1) x hRPos hx hLt hbX
  apply normGe_of_eqv (eqv_symm hEqv)
  refine ⟨h1x, fun e he heLe => ?_⟩
  let E := (expRat (x + 1) hRPos).toAnalytic
  have hLtE : x < E.radius := by rw [RatAnalyticElement.toAnalytic_radius, expRat_radius]; exact hLt
  have hCX : NormLe (ComplexVal.sub (ofGaussian ⟨x, 0⟩) (ofGaussian E.center)) x := by
    rw [RatAnalyticElement.toAnalytic_center, expRat_center]; exact normLe_sub_zero_of_normLe hbX
  have hPartGe : ∀ N : Nat, 2 ≤ N →
      NormGe (AnalyticElement.partialSum E (ofGaussian ⟨x, 0⟩) N) (1 + x) := by
    intro N hN
    have hPS : Eqv (AnalyticElement.partialSum E (ofGaussian ⟨x, 0⟩) N)
        (ofGaussian ⟨Prefix.coordinateSum (fun k => x ^ k / ((Nat.factorial k : Nat) : Rational)) N, 0⟩) := by
      have hGo : ∀ m : Nat, Eqv (AnalyticElement.partialSum E (ofGaussian ⟨x, 0⟩) m)
          (ofGaussian ⟨Prefix.coordinateSum (fun k => x ^ k / ((Nat.factorial k : Nat) : Rational)) m, 0⟩) := by
        intro m; induction m with
        | zero => exact eqv_refl _
        | succ s ih =>
            change Eqv (ComplexVal.add (AnalyticElement.partialSum E (ofGaussian ⟨x, 0⟩) s) _) _
            rw [Prefix.coordinateSum_succ, ← real_add_real]
            apply eqv_trans (add_congr ih (eqv_refl _))
            apply eqv_trans _ (eqv_symm (ofGaussian_add _ _))
            apply add_congr (eqv_refl _)
            dsimp only [E]
            rw [RatAnalyticElement.toAnalytic_coeff, expRat_coeff, RatAnalyticElement.toAnalytic_center, expRat_center]
            apply eqv_trans (mul_congr (eqv_refl _)
              (eqv_trans (pow_congr (sub_zero_eqv _) s) (eqv_symm (ofGaussian_pow ⟨x, 0⟩ s))))
            rw [real_pow]
            apply eqv_trans (eqv_symm (ofGaussian_mul _ _))
            rw [real_mul_real]
            have hEq : 1 / ((Nat.factorial s : Nat) : Rational) * x ^ s =
                x ^ s / ((Nat.factorial s : Nat) : Rational) := by
              change (1 * _) * x ^ s = x ^ s * _; ring1
            rw [hEq]; exact eqv_refl _
      exact hGo N
    have hValGe : 1 + x ≤ Prefix.coordinateSum (fun k => x ^ k / ((Nat.factorial k : Nat) : Rational)) N := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
      clear hN hPS
      induction d with
      | zero =>
          rw [Nat.add_zero, Prefix.coordinateSum_succ, Prefix.coordinateSum_succ, Prefix.coordinateSum_zero]
          have h0 : x ^ 0 / ((Nat.factorial 0 : Nat) : Rational) = 1 := by
            rw [pow_zero]; change (1 : Rational) / 1 = 1; exact div_one_rat 1
          have h1 : x ^ 1 / ((Nat.factorial 1 : Nat) : Rational) = x := by
            rw [pow_one]; change x / 1 = x; exact div_one_rat x
          rw [h0, h1, _root_.zero_add]
      | succ s ih =>
          rw [← Nat.add_assoc, Prefix.coordinateSum_succ]
          have hT : 0 ≤ x ^ (2 + s) / ((Nat.factorial (2 + s) : Nat) : Rational) :=
            Field.div_nonneg_direct (Arithmetic.pow_nonneg_direct hx (2 + s))
              (natCast_pos_direct (Nat.factorial_pos (2 + s))).le
          have hA := Arithmetic.add_le_add_direct ih hT
          rwa [_root_.add_zero] at hA
    apply normGe_of_eqv (eqv_symm hPS)
    refine (normGe_ofGaussian_iff _ h1x).mpr ?_
    exact (Arithmetic.pow_le_pow_direct h1x hValGe 2).trans_eq (normSq_realPoint _).symm
  by_cases hEqE : e = 1 + x
  · subst hEqE
    have h0 : ((1 + x) - (1 + x)) ^ 2 = 0 := by ring1
    rw [h0]; exact normSq_nonneg _
  · have heLt : e < 1 + x := ⟨heLe, fun h => hEqE (Basic.le_antisymm _ _ heLe h)⟩
    have hPosSub : 0 < (1 + x) - e := Arithmetic.sub_pos_direct heLt
    have hApprox : ∀ δ : Rational, 0 < δ → δ ≤ (1 + x) - e →
        ((1 + x - e) - δ) ^ 2 ≤ normSq ((AnalyticElement.eval E (ofGaussian ⟨x, 0⟩) x hx hLtE hCX).approx e he) := by
      intro δ hδ hδLe
      let N := Nat.max 2 (E.evalCutoff x δ)
      have hTail := AnalyticElement.eval_tail_le_eps E (ofGaussian ⟨x, 0⟩) x hx hLtE hCX δ hδ N
        (Order.le_max_right _ _)
      have hGeN := hPartGe N (Order.le_max_left _ _)
      have hδLe1x : δ ≤ 1 + x := Basic.le_trans _ _ _ hδLe (by
        have hD : (1 + x) - ((1 + x) - e) = e := by ring1
        exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ he.le))
      have hSubGe := normGe_sub_of_ge_le hδLe1x hGeN (normLe_sub_symm hTail)
      have hEqEval : Eqv (ComplexVal.sub (AnalyticElement.partialSum E (ofGaussian ⟨x, 0⟩) N)
            (ComplexVal.sub (AnalyticElement.partialSum E (ofGaussian ⟨x, 0⟩) N)
              (AnalyticElement.eval E (ofGaussian ⟨x, 0⟩) x hx hLtE hCX)))
          (AnalyticElement.eval E (ofGaussian ⟨x, 0⟩) x hx hLtE hCX) :=
        eqv_trans (sub_eqv_add_neg _ _)
          (eqv_trans (add_congr (eqv_refl _) (neg_sub _ _)) (add_sub_cancel_eqv _ _))
      have hGeEval := normGe_of_eqv hEqEval hSubGe
      have heLeSub : e ≤ (1 + x) - δ := by
        have hD : ((1 + x) - δ) - e = ((1 + x) - e) - δ := by ring1
        exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ Arithmetic.sub_nonneg_direct hδLe)
      have hRes := hGeEval.2 e he heLeSub
      have hEq : (1 + x) - δ - e = (1 + x - e) - δ := by ring1
      rwa [hEq] at hRes
    set b := 1 + x - e
    apply rat_le_of_forall_add_pos
    intro η hη
    have hDenPos : 0 < 2 * b + 1 :=
      Arithmetic.add_pos_of_pos_of_nonneg_direct (Arithmetic.mul_pos_direct (by decide +kernel) hPosSub)
        (by decide +kernel)
    set δ := min b (η / (2 * b + 1))
    have hδPos : 0 < δ := Basic.lt_min hPosSub (Field.div_pos_direct hη hDenPos)
    have hδLeB : δ ≤ b := Basic.min_le_left _ _
    have hδLeF : δ ≤ η / (2 * b + 1) := Basic.min_le_right _ _
    have hSq := hApprox δ hδPos hδLeB
    have hMul : δ * (2 * b) ≤ η := by
      have h1 : δ * (2 * b) ≤ δ * (2 * b + 1) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct (by
          have hD : (2 * b + 1) - 2 * b = 1 := by ring1
          exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ (by decide +kernel : (0 : Rational) ≤ 1))) hδPos.le
      have h2 : δ * (2 * b + 1) ≤ η := by
        have hM := Arithmetic.mul_le_mul_of_nonneg_right_direct hδLeF hDenPos.le
        rwa [div_mul_cancel_of_ne η (2 * b + 1) hDenPos.ne'] at hM
      exact Basic.le_trans _ _ _ h1 h2
    have hStep : b ^ 2 ≤ (b - δ) ^ 2 + δ * (2 * b) := by
      have hD : (b - δ) ^ 2 + δ * (2 * b) - b ^ 2 = δ ^ 2 := by ring1
      exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ Arithmetic.sq_nonneg_direct δ)
    exact Basic.le_trans _ _ _ hStep (Arithmetic.add_le_add_direct hSq hMul)

/-- For every nonnegative rational `x ≥ 0`, `NormLe (expVal (ofGaussian ⟨-x, 0⟩)) 1`. -/
public theorem expVal_real_neg_normLe {x : Rational} (hx : 0 ≤ x) :
    NormLe (expVal (ofGaussian ⟨-x, 0⟩)) 1 := by
  have hGe : NormGe (expVal (ofGaussian ⟨x, 0⟩)) 1 :=
    normGe_mono (by decide +kernel) (by
      have hD : (1 + x) - 1 = x := by ring1
      exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ hx)) (expVal_real_ge_one_add hx)
  have hMul : Eqv (ComplexVal.mul (expVal (ofGaussian ⟨-x, 0⟩)) (expVal (ofGaussian ⟨x, 0⟩))) ComplexVal.one := by
    have hNeg : (⟨-x, 0⟩ : Canonical) = -(⟨x, 0⟩ : Canonical) := by
      apply ext
      · change -x = -x; rfl
      · change (0 : Rational) = -0; ring1
    rw [hNeg]
    exact eqv_trans (mul_comm _ _)
      (eqv_trans (mul_congr (eqv_refl _) (expVal_congr (ofGaussian_neg _))) (expVal_neg_mul _))
  have hLe := normLe_of_mul_eqv_one_and_normGe (by decide +kernel : (0 : Rational) < 1) hMul hGe
  rwa [div_one_rat 1] at hLe

/-- Exact monotonicity on the real axis: for any `x ≤ y`, `NormLe (expVal (ofGaussian ⟨x - y, 0⟩)) 1`. -/
public theorem expVal_real_sub_normLe {x y : Rational} (hxy : x ≤ y) :
    NormLe (expVal (ofGaussian ⟨x - y, 0⟩)) 1 := by
  have hEq : x - y = -(y - x) := by ring1
  rw [hEq]
  exact expVal_real_neg_normLe (Arithmetic.sub_nonneg_direct hxy)

private theorem fact_ge_two_pow_exp : ∀ j : Nat, 2 ^ (j + 1) ≤ Nat.factorial (2 + j)
  | 0 => by decide
  | j + 1 => by
      have ih := fact_ge_two_pow_exp j
      have hFact : Nat.factorial (2 + (j + 1)) = (2 + (j + 1)) * Nat.factorial (2 + j) := rfl
      have hPow : 2 ^ (j + 2) = 2 ^ (j + 1) * 2 := rfl
      have hM : 2 ^ (j + 1) * 2 ≤ Nat.factorial (2 + j) * (2 + (j + 1)) :=
        Nat.mul_le_mul ih (by omega0)
      rw [Nat.mul_comm (Nat.factorial (2 + j))] at hM
      exact hM

/-- Exact quadratic Taylor bound for `expVal u`: if `NormLe u r` and `0 ≤ r ≤ 1`, then
`NormLe (sub (expVal u) (add one u)) (r ^ 2)`. -/
public theorem expVal_taylor_quad {u : ComplexVal} {r : Rational} (hr0 : 0 ≤ r) (hr : r ≤ 1)
    (hu : NormLe u r) :
    NormLe (ComplexVal.sub (expVal u) (ComplexVal.add ComplexVal.one u)) (r ^ 2) := by
  have hRLt : r < 2 := hr.trans_lt (by decide +kernel)
  let E := (expRat 2 (by decide +kernel)).toAnalytic
  have hLtE : r < E.radius := by rw [RatAnalyticElement.toAnalytic_radius, expRat_radius]; exact hRLt
  have hCU : NormLe (ComplexVal.sub u (ofGaussian E.center)) r := by
    rw [RatAnalyticElement.toAnalytic_center, expRat_center]; exact normLe_sub_zero_of_normLe hu
  apply normLe_of_eqv (sub_congr (eqv_symm (expVal_eqv_eval u 2 r (by decide +kernel) hr0 hRLt hu)) (eqv_refl _))
  have hBNonneg : 0 ≤ r ^ 2 := Arithmetic.sq_nonneg_direct r
  apply normLe_of_forall_add hBNonneg
  intro eps hEps
  let N := Nat.max 2 (E.evalCutoff r eps)
  have hTail := AnalyticElement.eval_tail_le_eps E u r hr0 hLtE hCU eps hEps N
    (Order.le_max_right _ _)
  have hPart2 : Eqv (AnalyticElement.partialSum E u 2) (ComplexVal.add ComplexVal.one u) := by
    change Eqv (ComplexVal.add (ComplexVal.add ComplexVal.zero
      (ComplexVal.mul (E.coeff 0) (ComplexVal.pow (ComplexVal.sub u (ofGaussian E.center)) 0)))
      (ComplexVal.mul (E.coeff 1) (ComplexVal.pow (ComplexVal.sub u (ofGaussian E.center)) 1))) _
    rw [RatAnalyticElement.toAnalytic_coeff, RatAnalyticElement.toAnalytic_coeff,
      expRat_coeff, expRat_coeff, RatAnalyticElement.toAnalytic_center, expRat_center]
    have h0 : (⟨1 / ((Nat.factorial 0 : Nat) : Rational), 0⟩ : Canonical) = 1 := by decide +kernel
    have h1 : (⟨1 / ((Nat.factorial 1 : Nat) : Rational), 0⟩ : Canonical) = 1 := by decide +kernel
    rw [h0, h1]
    apply eqv_trans (add_congr (zero_add _) (eqv_refl _))
    apply add_congr
    · exact mul_one ComplexVal.one
    · exact eqv_trans (one_mul _) (eqv_trans (one_mul _) (sub_zero_eqv u))
  obtain ⟨d, hd⟩ : ∃ d : Nat, N = 2 + d :=
    Nat.exists_eq_add_of_le (Order.le_max_left 2 (E.evalCutoff r eps))
  have hDiff2 : NormLe (ComplexVal.sub (AnalyticElement.partialSum E u N)
      (AnalyticElement.partialSum E u 2)) (r ^ 2) := by
    rw [hd]
    have hEq := eqv_symm (prefixSum_sub_append
      (fun k => ComplexVal.mul (E.coeff k) (ComplexVal.pow (ComplexVal.sub u (ofGaussian E.center)) k)) 2 d)
    have hSum := normLe_prefixSum
      (fun j => ComplexVal.mul (E.coeff (2 + j)) (ComplexVal.pow (ComplexVal.sub u (ofGaussian E.center)) (2 + j)))
      (fun j => (r ^ 2 / 2) * (1 / 2 : Rational) ^ j) d
      (fun j _ => by
        have hTwoPowPos : (0 : Rational) < ((2 ^ (j + 1) : Nat) : Rational) :=
          natCast_pos_direct (Nat.pow_pos (by decide))
        have hHalfPow : 1 / ((2 ^ (j + 1) : Nat) : Rational) = (1 / 2 : Rational) * (1 / 2 : Rational) ^ j := by
          have hInv : ∀ m : Nat, 1 / ((2 ^ m : Nat) : Rational) = (1 / 2 : Rational) ^ m := by
            intro m; induction m with
            | zero => decide +kernel
            | succ k ih =>
                rw [Nat.pow_succ, NatCast.mul, pow_succ, ← ih]
                have h2kPos : (0 : Rational) < ((2 ^ k : Nat) : Rational) :=
                  natCast_pos_direct (Nat.pow_pos (by decide))
                apply mul_right_cancel_of_ne h2kPos.ne'
                apply mul_right_cancel_of_ne (by decide +kernel : (2 : Rational) ≠ 0)
                calc
                  1 / (((2 ^ k : Nat) : Rational) * ((2 : Nat) : Rational)) *
                      ((2 ^ k : Nat) : Rational) * 2 =
                    1 / (((2 ^ k : Nat) : Rational) * 2) * (((2 ^ k : Nat) : Rational) * 2) := by
                      change 1 / (((2 ^ k : Nat) : Rational) * 2) * _ * _ = _; ring1
                  _ = 1 := div_mul_cancel_of_ne 1 _
                      (Arithmetic.mul_pos_direct h2kPos (by decide +kernel)).ne'
                  _ = (1 / ((2 ^ k : Nat) : Rational) * ((2 ^ k : Nat) : Rational)) *
                        ((1 / 2 : Rational) * 2) := by
                      rw [div_mul_cancel_of_ne 1 _ h2kPos.ne',
                        div_mul_cancel_of_ne 1 2 (by decide +kernel), _root_.one_mul]
                  _ = (1 / ((2 ^ k : Nat) : Rational) * (1 / 2 : Rational)) *
                        ((2 ^ k : Nat) : Rational) * 2 := by ring1
          rw [hInv (j + 1), pow_succ]; ring1
        have hC : NormLe (E.coeff (2 + j)) ((1 / 2 : Rational) * (1 / 2 : Rational) ^ j) := by
          rw [RatAnalyticElement.toAnalytic_coeff, expRat_coeff]
          refine (normLe_ofGaussian_iff _ (Arithmetic.mul_nonneg_direct (by decide +kernel)
            (Arithmetic.pow_nonneg_direct (by decide +kernel) j))).mpr ?_
          refine (normSq_realPoint _).trans_le ?_
          have hLe : 1 / ((Nat.factorial (2 + j) : Nat) : Rational) ≤
              (1 / 2 : Rational) * (1 / 2 : Rational) ^ j := by
            rw [← hHalfPow]
            exact Field.div_le_div_of_nonneg_left_direct (by decide +kernel) hTwoPowPos
              (natCast_le_direct (fact_ge_two_pow_exp j))
          have hNonneg : 0 ≤ 1 / ((Nat.factorial (2 + j) : Nat) : Rational) :=
            Field.div_nonneg_direct (by decide +kernel) (natCast_pos_direct (Nat.factorial_pos (2 + j))).le
          exact Arithmetic.pow_le_pow_direct hNonneg hLe 2
        have hP := normLe_pow hCU (2 + j)
        have hM := normLe_mul hC hP
        rw [pow_add_rat r 2 j] at hM
        have hrj : r ^ j ≤ 1 := by
          have h := Arithmetic.pow_le_pow_direct hr0 hr j
          have hOnePow : ∀ k : Nat, (1 : Rational) ^ k = 1 := fun k => by
            induction k with
            | zero => rfl
            | succ t ih => rw [pow_succ, ih]; ring1
          rwa [hOnePow j] at h
        refine normLe_mono hM ?_
        have hStep := Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.mul_le_mul_of_nonneg_left_direct hrj (Arithmetic.sq_nonneg_direct r))
          (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 1 / 2)
            (Arithmetic.pow_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 1 / 2) j))
        have hR : ((1 / 2 : Rational) * (1 / 2 : Rational) ^ j) * (r ^ 2 * 1) =
            (r ^ 2 / 2) * (1 / 2 : Rational) ^ j := by
          change ((1 * _) * (1 / 2 : Rational) ^ j) * (r ^ 2 * 1) = (r ^ 2 * _) * (1 / 2 : Rational) ^ j
          ring1
        rwa [hR] at hStep)
    have hCoord : Prefix.coordinateSum (fun j => (r ^ 2 / 2) * (1 / 2 : Rational) ^ j) d ≤ r ^ 2 := by
      rw [← Prefix.coordinateSum_scale_left (r ^ 2 / 2) (fun j => (1 / 2 : Rational) ^ j) d]
      have hGeo := geom_tail_sum_le (by decide +kernel : (0 : Rational) ≤ 1 / 2)
        (by decide +kernel : (1 / 2 : Rational) < 1) 0 d
      have hC : Prefix.coordinateSum (fun j => (1 / 2 : Rational) ^ j) d =
          Prefix.coordinateSum (fun j => (1 / 2 : Rational) ^ (0 + j)) d := by
        apply Prefix.coordinateSum_congr; intro j; rw [Nat.zero_add]
      rw [hC]
      have hTwo : ((1 / 2 : Rational) ^ 0) / (1 - 1 / 2 : Rational) = 2 := by decide +kernel
      rw [hTwo] at hGeo
      have hM := Arithmetic.mul_le_mul_of_nonneg_left_direct hGeo
        (Field.div_nonneg_direct (Arithmetic.sq_nonneg_direct r) (by decide +kernel : (0 : Rational) ≤ 2))
      have hCancel : (r ^ 2 / 2) * 2 = r ^ 2 := div_mul_cancel_of_ne (r ^ 2) 2 (by decide +kernel)
      rwa [hCancel] at hM
    exact normLe_of_eqv hEq (normLe_mono hSum hCoord)
  have hTri := normLe_sub_trans hTail
    (normLe_of_eqv (sub_congr (eqv_refl _) hPart2) hDiff2)
  have hComm : eps + r ^ 2 = r ^ 2 + eps := by ring1
  rwa [hComm] at hTri

/-- **Injectivity of `expVal` on real `ComplexVal`s**:
if `IsRealVal u`, `IsRealVal v`, and `expVal u ≈ expVal v`, then `u ≈ v`. -/
public theorem expVal_real_inj {u v : ComplexVal} (hu : IsRealVal u) (hv : IsRealVal v)
    (hEq : Eqv (expVal u) (expVal v)) : Eqv u v := by
  let w := ComplexVal.sub u v
  have hwExp : Eqv (expVal w) ComplexVal.one :=
    eqv_trans (expVal_congr (sub_eqv_add_neg u v))
      (eqv_trans (expVal_add u (ComplexVal.neg v))
        (eqv_trans (mul_congr hEq (eqv_refl _)) (expVal_neg_mul v)))
  have hwExpNeg : Eqv (expVal (ComplexVal.neg w)) ComplexVal.one :=
    eqv_trans (eqv_symm (one_mul _))
      (eqv_trans (mul_congr (eqv_symm hwExp) (eqv_refl _)) (expVal_neg_mul w))
  have hwReal : IsRealVal w :=
    eqv_trans (conj_sub u v) (sub_congr hu hv)
  have hwZero : Eqv w ComplexVal.zero := by
    apply eqv_zero_of_forall_normLe
    intro eps hEps
    let B := boundOf w + 2
    have hBNN : 0 ≤ B := add_nonneg ((by decide +kernel : (0 : Rational) ≤ 2).trans (boundOf_ge_two w))
      (by decide +kernel)
    let L := expLipConst B
    have hLPos : 0 < L := expLipConst_pos B
    obtain ⟨δ, hδEq⟩ : ∃ δ : Rational, δ = min (1 / 2 : Rational) (eps / (4 * (L + 1))) := ⟨_, rfl⟩
    have hδPos : 0 < δ := by
      rw [hδEq]
      exact Basic.lt_min (by decide +kernel)
        (Field.div_pos_direct hEps (Arithmetic.mul_pos_direct (by decide +kernel)
          (Arithmetic.add_pos_of_pos_of_nonneg_direct hLPos (by decide +kernel))))
    have hδLe1 : δ ≤ 1 := by
      rw [hδEq]
      exact Basic.le_trans _ _ _ (Basic.min_le_left _ _) (by decide +kernel)
    let q := w.approx δ hδPos
    have hImSq : q.im ^ 2 ≤ δ ^ 2 := by
      have hC := hwReal δ δ hδPos hδPos
      rw [conj_approx] at hC
      change normSq (conjG q - q) ≤ (δ + δ) ^ 2 at hC
      have hEq1 : conjG q - q = ⟨0, -(2 * q.im)⟩ := by
        apply ext
        · change q.re - q.re = 0; ring1
        · change -q.im - q.im = -(2 * q.im); ring1
      rw [hEq1, normSq_eq_canonical] at hC
      change (0 : Rational) * 0 + -(2 * q.im) * -(2 * q.im) ≤ (δ + δ) ^ 2 at hC
      have hL1 : (0 : Rational) * 0 + -(2 * q.im) * -(2 * q.im) = 4 * q.im ^ 2 := by ring1
      have hR1 : (δ + δ) ^ 2 = 4 * δ ^ 2 := by ring1
      rw [hL1, hR1] at hC
      apply Arithmetic.le_of_mul_le_mul_right_direct _ (by decide +kernel : (0 : Rational) < 4)
      have h1 : q.im ^ 2 * 4 = 4 * q.im ^ 2 := by ring1
      have h2 : δ ^ 2 * 4 = 4 * δ ^ 2 := by ring1
      rwa [h1, h2]
    have hQReDiff : NormLe (ComplexVal.sub (ofGaussian ⟨q.re, 0⟩) w) (2 * δ) := by
      have hImD : NormLe (ComplexVal.sub (ofGaussian ⟨q.re, 0⟩) (ofGaussian q)) δ := by
        refine normLe_of_eqv (ofGaussian_sub _ _) ((normLe_ofGaussian_iff _ hδPos.le).mpr ?_)
        have hS : (⟨q.re, 0⟩ : Canonical) - q = ⟨0, -q.im⟩ := by
          apply ext
          · change q.re - q.re = 0; ring1
          · change 0 - q.im = -q.im; ring1
        rw [hS, normSq_eq_canonical]
        change (0 : Rational) * 0 + (-q.im) * (-q.im) ≤ δ ^ 2
        calc (0 : Rational) * 0 + (-q.im) * (-q.im) = q.im ^ 2 := by ring1
          _ ≤ δ ^ 2 := hImSq
      have hTri := normLe_sub_trans hImD (normLe_approx_sub w δ hδPos)
      have h2 : δ + δ = 2 * δ := by ring1
      rwa [h2] at hTri
    have hW_B : NormLe w B := normLe_mono (normLe_boundOf w) (by
      have hD : B - boundOf w = 2 := by ring1
      exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ (by decide +kernel : (0 : Rational) ≤ 2)))
    have hRe_B : NormLe (ofGaussian ⟨q.re, 0⟩) B :=
      normLe_mono (normLe_of_eqv (add_sub_cancel_eqv w (ofGaussian ⟨q.re, 0⟩))
        (normLe_add (normLe_boundOf w) hQReDiff)) (by
          have hD : B - (boundOf w + 2 * δ) = 2 * (1 - δ) := by ring1
          exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸
            Arithmetic.mul_nonneg_direct (by decide +kernel) (Arithmetic.sub_nonneg_direct hδLe1)))
    have hReAbs : -((2 * δ) * L) ≤ q.re ∧ q.re ≤ (2 * δ) * L := by
      have hBndNN : 0 ≤ (2 * δ) * L :=
        Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) hδPos.le) hLPos.le
      cases Basic.le_total 0 q.re with
      | inl hNN =>
          have hLip1 : NormLe (ComplexVal.sub (expVal (ofGaussian ⟨q.re, 0⟩)) ComplexVal.one) ((2 * δ) * L) :=
            normLe_of_eqv (sub_congr (eqv_refl _) hwExp) (expVal_lipschitz hBNN hRe_B hW_B hQReDiff)
          have hExpLe : NormLe (expVal (ofGaussian ⟨q.re, 0⟩)) (1 + (2 * δ) * L) :=
            normLe_of_eqv (add_sub_cancel_eqv ComplexVal.one (expVal (ofGaussian ⟨q.re, 0⟩)))
              (normLe_add normLe_one hLip1)
          have hIneq := le_of_normGe_normLe (expVal_real_ge_one_add hNN) hExpLe
          have hUpper : q.re ≤ (2 * δ) * L := by
            have hSub := Arithmetic.sub_le_sub_right_direct hIneq 1
            have hL1 : 1 + q.re - 1 = q.re := by ring1
            have hR1 : 1 + (2 * δ) * L - 1 = (2 * δ) * L := by ring1
            rwa [hL1, hR1] at hSub
          have hNeg0 : -((2 * δ) * L) ≤ 0 := by
            have h := Arithmetic.neg_le_neg_direct hBndNN
            have h0 : -(0 : Rational) = 0 := by ring1
            rwa [h0] at h
          exact ⟨Basic.le_trans _ _ _ hNeg0 hNN, hUpper⟩
      | inr hNP =>
          have hNegNN : 0 ≤ -q.re := by
            have hS := Arithmetic.neg_le_neg_direct hNP
            have h0 : -(0 : Rational) = 0 := by ring1
            rwa [h0] at hS
          have hNegEq : Eqv (ofGaussian ⟨-q.re, 0⟩) (ComplexVal.neg (ofGaussian ⟨q.re, 0⟩)) := by
            have hN : (⟨-q.re, 0⟩ : Canonical) = -(⟨q.re, 0⟩ : Canonical) := by
              apply ext
              · change -q.re = -q.re; rfl
              · change (0 : Rational) = -0; ring1
            rw [hN]; exact ofGaussian_neg _
          have hNegDiff : NormLe (ComplexVal.sub (ofGaussian ⟨-q.re, 0⟩) (ComplexVal.neg w)) (2 * δ) := by
            have hE : Eqv (ComplexVal.neg (ComplexVal.sub (ofGaussian ⟨q.re, 0⟩) w))
                (ComplexVal.sub (ofGaussian ⟨-q.re, 0⟩) (ComplexVal.neg w)) :=
              eqv_trans (neg_sub _ _)
                (eqv_trans (sub_eqv_add_neg _ _)
                  (eqv_trans (add_comm _ _)
                    (eqv_trans (add_congr (eqv_symm hNegEq) (eqv_symm (neg_neg_eqv w)))
                      (eqv_symm (sub_eqv_add_neg _ _)))))
            exact normLe_of_eqv hE (normLe_neg hQReDiff)
          have hLip1 : NormLe (ComplexVal.sub (expVal (ofGaussian ⟨-q.re, 0⟩)) ComplexVal.one) ((2 * δ) * L) :=
            normLe_of_eqv (sub_congr (eqv_refl _) hwExpNeg)
              (expVal_lipschitz hBNN (normLe_of_eqv (eqv_symm hNegEq) (normLe_neg hRe_B))
                (normLe_neg hW_B) hNegDiff)
          have hExpLe : NormLe (expVal (ofGaussian ⟨-q.re, 0⟩)) (1 + (2 * δ) * L) :=
            normLe_of_eqv (add_sub_cancel_eqv ComplexVal.one (expVal (ofGaussian ⟨-q.re, 0⟩)))
              (normLe_add normLe_one hLip1)
          have hIneq := le_of_normGe_normLe (expVal_real_ge_one_add hNegNN) hExpLe
          have hNegUpper : -q.re ≤ (2 * δ) * L := by
            have hSub := Arithmetic.sub_le_sub_right_direct hIneq 1
            have hL1 : 1 + -q.re - 1 = -q.re := by ring1
            have hR1 : 1 + (2 * δ) * L - 1 = (2 * δ) * L := by ring1
            rwa [hL1, hR1] at hSub
          have hLower : -((2 * δ) * L) ≤ q.re := by
            have hN := Arithmetic.neg_le_neg_direct hNegUpper
            have hNN2 : -(-q.re) = q.re := by ring1
            rwa [hNN2] at hN
          exact ⟨hLower, Basic.le_trans _ _ _ hNP hBndNN⟩
    have hReNorm : NormLe (ofGaussian ⟨q.re, 0⟩) ((2 * δ) * L) := by
      refine (normLe_ofGaussian_iff _
        (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) hδPos.le) hLPos.le)).mpr ?_
      refine (normSq_realPoint _).trans_le ?_
      have hProd : 0 ≤ ((2 * δ) * L - q.re) * ((2 * δ) * L + q.re) :=
        Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct hReAbs.2) (by
          have hA := Arithmetic.add_le_add_right_direct hReAbs.1 ((2 * δ) * L)
          have hL1 : -((2 * δ) * L) + (2 * δ) * L = 0 := by ring1
          have hR1 : q.re + (2 * δ) * L = (2 * δ) * L + q.re := by ring1
          rwa [hL1, hR1] at hA)
      have hSqD : ((2 * δ) * L) ^ 2 - q.re ^ 2 = ((2 * δ) * L - q.re) * ((2 * δ) * L + q.re) := by ring1
      exact Arithmetic.le_of_sub_nonneg_direct (hSqD.symm ▸ hProd)
    have hWLe : NormLe w ((2 * δ) * L + 2 * δ) :=
      normLe_of_eqv (add_sub_cancel_eqv (ofGaussian ⟨q.re, 0⟩) w)
        (normLe_add hReNorm (normLe_sub_symm hQReDiff))
    refine normLe_mono hWLe ?_
    have hLe : δ ≤ eps / (4 * (L + 1)) := by
      rw [hδEq]; exact Basic.min_le_right (1 / 2 : Rational) (eps / (4 * (L + 1)))
    have hDenPos : 0 < 4 * (L + 1) :=
      Arithmetic.mul_pos_direct (by decide +kernel)
        (Arithmetic.add_pos_of_pos_of_nonneg_direct hLPos (by decide +kernel))
    have hM := Arithmetic.mul_le_mul_of_nonneg_right_direct hLe hDenPos.le
    rw [div_mul_cancel_of_ne eps _ hDenPos.ne'] at hM
    have hStep : (2 * δ) * L + 2 * δ ≤ δ * (4 * (L + 1)) := by
      have hD : δ * (4 * (L + 1)) - ((2 * δ) * L + 2 * δ) = 2 * δ * (L + 1) := by ring1
      exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸
        Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) hδPos.le)
          (Arithmetic.add_pos_of_pos_of_nonneg_direct hLPos (by decide +kernel)).le)
    exact Basic.le_trans _ _ _ hStep hM
  exact eqv_trans (eqv_symm (add_zero u))
    (eqv_trans (add_congr (eqv_refl u) (eqv_symm (eqv_trans (add_comm _ _) (add_neg_eqv_zero v))))
      (eqv_trans (eqv_symm (add_assoc _ _ _))
        (eqv_trans (add_congr (eqv_trans (eqv_symm (sub_eqv_add_neg u v)) hwZero) (eqv_refl v))
          (zero_add v))))

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Law.Basic (BitLaw)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- Two conjugation-fixed CCL channels with equal exponential outputs agree at every requested bit count. -/
public def exp_injective_of_real (a b : CoherentNamed) (ha : NamedEquivalent a.conj.name a.name)
    (hb : NamedEquivalent b.conj.name b.name) (same : NamedEquivalent (Range.Name.named a.name)
      (Range.Name.named b.name)) : BitLaw a b := by
  have fixed (x : CoherentNamed) (h : NamedEquivalent x.conj.name x.name) : IsRealVal (ofChannel x 0) :=
    eqv_trans (eqv_symm (ofChannel_conj x 0 0)) (ofChannel_congr h 0 0)
  have equal := ofChannel_congr (left := Range.Coherent.exp a.name) (right := Range.Coherent.exp b.name) same 0 0
  exact BitLaw.ofEquivalent (equivalent_ofChannel (expVal_real_inj (fixed a ha) (fixed b hb)
    (eqv_trans (eqv_symm (expVal_ofChannel a 0 0)) (eqv_trans equal (expVal_ofChannel b 0 0)))))

end Purelib.NumberTheory.Dirichlet
