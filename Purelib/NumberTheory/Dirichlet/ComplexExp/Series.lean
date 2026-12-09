module

public import Purelib.Calculus.Analytic.ComplexVal
public import Purelib.Calculus.Analytic.Element
public import Purelib.Calculus.Analytic.RatElement
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.NumberTheory.Dirichlet.RatSeries
import Purelib.Data.Gaussian.Basic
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

/-! Analytic exponential series, rational disk evaluations, and the Lipschitz and addition laws. -/

namespace Purelib.NumberTheory.Dirichlet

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

private theorem natCast_rat_nonneg (n : Nat) : (0 : Rational) ≤ ((n : Nat) : Rational) := by
  have h := natCast_le_direct (Nat.zero_le n)
  rwa [Nat.cast_zero] at h

/-- Entire complex exponential `exp(z)` on `ComplexVal`, lifted directly from `RatSeries.expRat`
with zero `CCL` imports. -/
public def seriesExp (z : ComplexVal) : ComplexVal :=
  have hB : 0 ≤ boundOf z := (by decide +kernel : (0 : Rational) ≤ 2).trans (boundOf_ge_two z)
  have hRPos : 0 < boundOf z + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct hB (by decide +kernel)
  have hLt : boundOf z < (expRat (boundOf z + 1) hRPos).toAnalytic.radius := by
    rw [RatAnalyticElement.toAnalytic_radius, expRat_radius]
    have hDiff : (boundOf z + 1) - boundOf z = 1 := by ring1
    exact Arithmetic.lt_of_sub_pos_direct (hDiff.symm ▸ (by decide +kernel : (0 : Rational) < 1))
  have hCenter : NormLe (ComplexVal.sub z (ofGaussian (expRat (boundOf z + 1) hRPos).toAnalytic.center))
      (boundOf z) := by
    rw [RatAnalyticElement.toAnalytic_center, expRat_center]
    exact normLe_sub_zero_of_normLe (normLe_boundOf z)
  AnalyticElement.eval (expRat (boundOf z + 1) hRPos).toAnalytic z (boundOf z) hB hLt hCenter

/-- Evaluating `expRat R` at `z` on any disk `D(0, ρ)` (`0 ≤ ρ < R`) agrees with `seriesExp z`. -/
public theorem seriesExp_eqv_eval (z : ComplexVal) (R ρ : Rational) (hR : 0 < R)
    (hρ0 : 0 ≤ ρ) (hρLt : ρ < R) (hb : NormLe z ρ) :
    Eqv (seriesExp z)
      (AnalyticElement.eval (expRat R hR).toAnalytic z ρ hρ0
        (by rw [RatAnalyticElement.toAnalytic_radius, expRat_radius]; exact hρLt)
        (by rw [RatAnalyticElement.toAnalytic_center, expRat_center]; exact normLe_sub_zero_of_normLe hb)) := by
  have hB : 0 ≤ boundOf z := (by decide +kernel : (0 : Rational) ≤ 2).trans (boundOf_ge_two z)
  have hR1 : 0 < boundOf z + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct hB (by decide +kernel)
  have hCoeff : AnalyticElement.CoeffEqv (expRat (boundOf z + 1) hR1).toAnalytic (expRat R hR).toAnalytic :=
    ⟨by rw [RatAnalyticElement.toAnalytic_center, RatAnalyticElement.toAnalytic_center, expRat_center, expRat_center],
     fun k => by
       rw [RatAnalyticElement.toAnalytic_coeff, RatAnalyticElement.toAnalytic_coeff, expRat_coeff, expRat_coeff]
       exact eqv_refl _⟩
  exact AnalyticElement.eval_congr_coeff hCoeff z hB
    (by
      rw [RatAnalyticElement.toAnalytic_radius, expRat_radius]
      have hDiff : (boundOf z + 1) - boundOf z = 1 := by ring1
      exact Arithmetic.lt_of_sub_pos_direct (hDiff.symm ▸ (by decide +kernel : (0 : Rational) < 1)))
    (by rw [RatAnalyticElement.toAnalytic_center, expRat_center]; exact normLe_sub_zero_of_normLe (normLe_boundOf z))
    hρ0 (by rw [RatAnalyticElement.toAnalytic_radius, expRat_radius]; exact hρLt)
    (by rw [RatAnalyticElement.toAnalytic_center, expRat_center]; exact normLe_sub_zero_of_normLe hb)

/-- `seriesExp zero ≈ one`. -/
public theorem seriesExp_zero : Eqv (seriesExp ComplexVal.zero) ComplexVal.one := by
  have h1 := seriesExp_eqv_eval ComplexVal.zero 1 0 (by decide +kernel) (Basic.le_refl 0)
    (by decide +kernel) normLe_zero
  apply eqv_trans h1
  let E := (expRat 1 (by decide +kernel)).toAnalytic
  have hPt := AnalyticElement.eval_congr_point E
    (by decide +kernel : (0 : Rational) ≤ 0)
    (by dsimp only [E]; rw [RatAnalyticElement.toAnalytic_radius, expRat_radius]; decide +kernel)
    (by
      dsimp only [E]
      rw [RatAnalyticElement.toAnalytic_center, expRat_center]
      exact normLe_sub_zero_of_normLe normLe_zero)
    (by decide +kernel : (0 : Rational) ≤ 0)
    (by dsimp only [E]; rw [RatAnalyticElement.toAnalytic_radius, expRat_radius]; decide +kernel)
    (normLe_of_eqv (eqv_symm (sub_self_eqv_zero _)) normLe_zero)
    (by dsimp only [E]; rw [RatAnalyticElement.toAnalytic_center, expRat_center]; exact eqv_refl _)
  apply eqv_trans hPt
  apply eqv_trans (AnalyticElement.eval_center E)
  dsimp only [E]
  rw [RatAnalyticElement.toAnalytic_coeff, expRat_coeff]
  have h0 : (⟨1 / ((Nat.factorial 0 : Nat) : Rational), 0⟩ : Canonical) = 1 := by decide +kernel
  rw [h0]
  exact eqv_refl _

/-- `seriesExp` respects `Eqv`. -/
public theorem seriesExp_congr {z1 z2 : ComplexVal} (h : Eqv z1 z2) :
    Eqv (seriesExp z1) (seriesExp z2) := by
  have hB : 0 ≤ boundOf z1 := (by decide +kernel : (0 : Rational) ≤ 2).trans (boundOf_ge_two z1)
  have hRPos : 0 < boundOf z1 + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct hB (by decide +kernel)
  have hLt : boundOf z1 < boundOf z1 + 1 := by
    have hDiff : (boundOf z1 + 1) - boundOf z1 = 1 := by ring1
    exact Arithmetic.lt_of_sub_pos_direct (hDiff.symm ▸ (by decide +kernel : (0 : Rational) < 1))
  have hb1 : NormLe z1 (boundOf z1) := normLe_boundOf z1
  have hb2 : NormLe z2 (boundOf z1) := normLe_of_eqv h hb1
  apply eqv_trans (seriesExp_eqv_eval z1 (boundOf z1 + 1) (boundOf z1) hRPos hB hLt hb1)
  apply eqv_trans _ (eqv_symm (seriesExp_eqv_eval z2 (boundOf z1 + 1) (boundOf z1) hRPos hB hLt hb2))
  exact AnalyticElement.eval_congr_point _ hB
    (by rw [RatAnalyticElement.toAnalytic_radius, expRat_radius]; exact hLt)
    (by rw [RatAnalyticElement.toAnalytic_center, expRat_center]; exact normLe_sub_zero_of_normLe hb1)
    hB
    (by rw [RatAnalyticElement.toAnalytic_radius, expRat_radius]; exact hLt)
    (by rw [RatAnalyticElement.toAnalytic_center, expRat_center]; exact normLe_sub_zero_of_normLe hb2) h

/-- Scaled exponential `RatAnalyticElement` `t ↦ exp(c * t)` on `D(0, R)`. -/
private def expScaleRat (c : Canonical) (R : Rational) (hR : 0 < R) : RatAnalyticElement where
  center := 0
  radius := R
  radius_pos := hR
  majorant :=
    let A := R * (1 + normSq c)
    ((ratCeilNat A : Nat) : Rational) ^ (ratCeilNat A)
  majorant_nonneg :=
    let A := R * (1 + normSq c)
    Arithmetic.pow_nonneg_direct (natCast_rat_nonneg (ratCeilNat A)) (ratCeilNat A)
  coeff k := ⟨1 / ((Nat.factorial k : Nat) : Rational), 0⟩ * c ^ k
  coeff_bound k := by
    let A := R * (1 + normSq c)
    have h1NcPos : 0 < 1 + normSq c :=
      Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) (normSq_nonneg c)
    have hAPos : 0 < A := Arithmetic.mul_pos_direct hR h1NcPos
    have hRkPos : 0 < R ^ k := Arithmetic.pow_pos_direct hR k
    have hFactPos : (0 : Rational) < ((Nat.factorial k : Nat) : Rational) :=
      natCast_pos_direct (Nat.factorial_pos k)
    have h1 : normSq (⟨1 / ((Nat.factorial k : Nat) : Rational), 0⟩ : Canonical) ≤
        (1 / ((Nat.factorial k : Nat) : Rational)) ^ 2 := by
      exact (normSq_realPoint _).le
    have h2 : normSq (c ^ k) ≤ ((1 + normSq c) ^ k) ^ 2 :=
      normSq_pow_le_sq (normSq_le_one_add_normSq_sq c) k
    have hProd := normSq_mul_le_sq h1 h2
    have hLe : 1 / ((Nat.factorial k : Nat) : Rational) * (1 + normSq c) ^ k ≤
        ((ratCeilNat A : Nat) : Rational) ^ (ratCeilNat A) / R ^ k := by
      apply (Field.le_div_iff_pos hRkPos).mpr
      have hMulPow : (1 + normSq c) ^ k * R ^ k = A ^ k := by
        rw [← mul_pow_direct]
        have hComm : (1 + normSq c) * R = A := by ring1
        rw [hComm]
      have hEq : 1 / ((Nat.factorial k : Nat) : Rational) * (1 + normSq c) ^ k * R ^ k =
          A ^ k / ((Nat.factorial k : Nat) : Rational) := by
        rw [_root_.mul_assoc, hMulPow]
        generalize A ^ k = ak
        change (1 * _) * ak = ak * _; ring1
      rw [hEq]
      have hAPow : A ^ k ≤ ((ratCeilNat A : Nat) : Rational) ^ k :=
        Arithmetic.pow_le_pow_direct hAPos.le (le_ratCeilNat A) k
      have hStep1 : A ^ k / ((Nat.factorial k : Nat) : Rational) ≤
          ((ratCeilNat A : Nat) : Rational) ^ k / ((Nat.factorial k : Nat) : Rational) :=
        Field.divide_mono hAPow hFactPos
      have hCeilPos : 1 ≤ ratCeilNat A := by unfold ratCeilNat; exact Nat.succ_pos _
      exact Basic.le_trans _ _ _ hStep1 (nat_pow_div_fact_le_peak (ratCeilNat A) hCeilPos k)
    have hNonneg : 0 ≤ 1 / ((Nat.factorial k : Nat) : Rational) * (1 + normSq c) ^ k :=
      Arithmetic.mul_nonneg_direct (Field.div_nonneg_direct (by decide +kernel) hFactPos.le)
        (Arithmetic.pow_nonneg_direct h1NcPos.le k)
    exact Basic.le_trans _ _ _ hProd (Arithmetic.pow_le_pow_direct hNonneg hLe 2)

private theorem expScaleRat_center (c : Canonical) (R : Rational) (hR : 0 < R) :
    (expScaleRat c R hR).center = 0 := by
  unfold expScaleRat; rfl

private theorem expScaleRat_radius (c : Canonical) (R : Rational) (hR : 0 < R) :
    (expScaleRat c R hR).radius = R := by
  unfold expScaleRat; rfl

private theorem expScaleRat_coeff (c : Canonical) (R : Rational) (hR : 0 < R) (k : Nat) :
    (expScaleRat c R hR).coeff k = ⟨1 / ((Nat.factorial k : Nat) : Rational), 0⟩ * c ^ k := by
  unfold expScaleRat; rfl

private theorem expScaleRat_eval_one (c : Canonical) :
    Eqv
      (AnalyticElement.eval (expScaleRat c 2 (by decide +kernel)).toAnalytic (ofGaussian 1) 1
        (by decide +kernel)
        (by rw [RatAnalyticElement.toAnalytic_radius, expScaleRat_radius]; decide +kernel)
        (by
          rw [RatAnalyticElement.toAnalytic_center, expScaleRat_center]
          exact normLe_sub_zero_of_normLe normLe_one))
      (seriesExp (ofGaussian c)) := by
  have hB : 0 ≤ 1 + normSq c := add_nonneg (by decide +kernel) (normSq_nonneg c)
  have hRPos : 0 < 1 + normSq c + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct hB (by decide +kernel)
  have hLt : 1 + normSq c < 1 + normSq c + 1 := by
    have hDiff : (1 + normSq c + 1) - (1 + normSq c) = 1 := by ring1
    exact Arithmetic.lt_of_sub_pos_direct (hDiff.symm ▸ (by decide +kernel : (0 : Rational) < 1))
  have hbC : NormLe (ofGaussian c) (1 + normSq c) :=
    (normLe_ofGaussian_iff c hB).mpr (normSq_le_one_add_normSq_sq c)
  apply eqv_trans _ (eqv_symm (seriesExp_eqv_eval (ofGaussian c) (1 + normSq c + 1) (1 + normSq c)
    hRPos hB hLt hbC))
  apply eqv_of_forall_normLe_sub
  intro eps hEps
  have hHalf : 0 < eps / 2 := Field.div_pos_direct hEps (by decide +kernel)
  let E1 := (expScaleRat c 2 (by decide +kernel)).toAnalytic
  let E2 := (expRat (1 + normSq c + 1) hRPos).toAnalytic
  have hLt1 : (1 : Rational) < E1.radius := by
    dsimp only [E1]; rw [RatAnalyticElement.toAnalytic_radius, expScaleRat_radius]; decide +kernel
  have hC1 : NormLe (ComplexVal.sub (ofGaussian 1) (ofGaussian E1.center)) 1 := by
    dsimp only [E1]; rw [RatAnalyticElement.toAnalytic_center, expScaleRat_center]
    exact normLe_sub_zero_of_normLe normLe_one
  have hLt2 : 1 + normSq c < E2.radius := by
    dsimp only [E2]; rw [RatAnalyticElement.toAnalytic_radius, expRat_radius]; exact hLt
  have hC2 : NormLe (ComplexVal.sub (ofGaussian c) (ofGaussian E2.center)) (1 + normSq c) := by
    dsimp only [E2]; rw [RatAnalyticElement.toAnalytic_center, expRat_center]
    exact normLe_sub_zero_of_normLe hbC
  let N := E1.evalCutoff 1 (eps / 2) + E2.evalCutoff (1 + normSq c) (eps / 2)
  have h1 := AnalyticElement.eval_tail_le_eps E1 (ofGaussian 1) 1 (by decide +kernel) hLt1 hC1
    (eps / 2) hHalf N (Nat.le_add_right _ _)
  have h2 := AnalyticElement.eval_tail_le_eps E2 (ofGaussian c) (1 + normSq c) hB hLt2 hC2
    (eps / 2) hHalf N (Nat.le_add_left _ _)
  have hPartEq : Eqv (AnalyticElement.partialSum E1 (ofGaussian 1) N)
      (AnalyticElement.partialSum E2 (ofGaussian c) N) := by
    apply prefixSum_congr_lt
    intro k _
    have hCenter1 : E1.center = 0 := by dsimp only [E1]; rw [RatAnalyticElement.toAnalytic_center, expScaleRat_center]
    have hCenter2 : E2.center = 0 := by dsimp only [E2]; rw [RatAnalyticElement.toAnalytic_center, expRat_center]
    rw [hCenter1, hCenter2]
    have hPow1 : Eqv (ComplexVal.pow (ComplexVal.sub (ofGaussian 1) (ofGaussian 0)) k) ComplexVal.one :=
      eqv_trans (pow_congr (sub_zero_eqv _) k) (pow_one_base k)
    have hPowC : Eqv (ComplexVal.pow (ComplexVal.sub (ofGaussian c) (ofGaussian 0)) k)
        (ofGaussian (c ^ k)) :=
      eqv_trans (pow_congr (sub_zero_eqv _) k) (eqv_symm (ofGaussian_pow c k))
    have hLHS : Eqv (ComplexVal.mul (E1.coeff k) (ComplexVal.pow (ComplexVal.sub (ofGaussian 1) (ofGaussian 0)) k))
        (ofGaussian (⟨1 / ((Nat.factorial k : Nat) : Rational), 0⟩ * c ^ k)) := by
      apply eqv_trans (mul_congr (eqv_refl _) hPow1)
      apply eqv_trans (mul_one _)
      dsimp only [E1]; rw [RatAnalyticElement.toAnalytic_coeff, expScaleRat_coeff]; exact eqv_refl _
    have hRHS : Eqv (ComplexVal.mul (E2.coeff k) (ComplexVal.pow (ComplexVal.sub (ofGaussian c) (ofGaussian 0)) k))
        (ofGaussian (⟨1 / ((Nat.factorial k : Nat) : Rational), 0⟩ * c ^ k)) := by
      apply eqv_trans (mul_congr (eqv_refl _) hPowC)
      dsimp only [E2]; rw [RatAnalyticElement.toAnalytic_coeff, expRat_coeff]
      exact eqv_symm (ofGaussian_mul _ _)
    exact eqv_trans hLHS (eqv_symm hRHS)
  have hTri := normLe_sub_trans h1
    (normLe_of_eqv (sub_congr (eqv_symm hPartEq) (eqv_refl _)) (normLe_sub_symm h2))
  rwa [two_halves eps] at hTri

/-- Addition law of `seriesExp` on Gaussian rationals (from `expRat_cauchy_mul_coeff` + `eval_mul`). -/
private theorem seriesExp_add_ofGaussian (z w : Canonical) :
    Eqv (seriesExp (ofGaussian (z + w)))
      (ComplexVal.mul (seriesExp (ofGaussian z)) (seriesExp (ofGaussian w))) := by
  let Ez := expScaleRat z 2 (by decide +kernel)
  let Ew := expScaleRat w 2 (by decide +kernel)
  let Ezw := expScaleRat (z + w) 2 (by decide +kernel)
  have hRz : (3 / 2 : Rational) < Ez.radius := by
    dsimp only [Ez]; rw [expScaleRat_radius]; decide +kernel
  have hRw : (3 / 2 : Rational) < Ew.radius := by
    dsimp only [Ew]; rw [expScaleRat_radius]; decide +kernel
  have hCenterZW : Ez.center = Ew.center := by
    dsimp only [Ez, Ew]; rw [expScaleRat_center, expScaleRat_center]
  have hMulCoeff : RatAnalyticElement.CoeffEq
      (Ez.mul Ew hCenterZW (3 / 2 : Rational) (by decide +kernel) hRz hRw)
      Ezw := by
    refine ⟨by
      rw [RatAnalyticElement.mul_center]
      dsimp only [Ez, Ezw]; rw [expScaleRat_center, expScaleRat_center], fun n => ?_⟩
    rw [RatAnalyticElement.mul_coeff]
    have hP : Prefix.sum (fun j => Ez.coeff j * Ew.coeff (n - j)) (n + 1) =
        Prefix.prefixSum (n + 1) (fun j =>
          (⟨1 / ((Nat.factorial j : Nat) : Rational), 0⟩ * z ^ j) *
            (⟨1 / ((Nat.factorial (n - j) : Nat) : Rational), 0⟩ * w ^ (n - j))) := by
      have go : ∀ m : Nat, Prefix.sum (fun j => Ez.coeff j * Ew.coeff (n - j)) m =
          Prefix.prefixSum m (fun j =>
            (⟨1 / ((Nat.factorial j : Nat) : Rational), 0⟩ * z ^ j) *
              (⟨1 / ((Nat.factorial (n - j) : Nat) : Rational), 0⟩ * w ^ (n - j))) := by
        intro m; induction m with
        | zero => rfl
        | succ s ih =>
            rw [Prefix.sum_succ, Prefix.prefixSum_succ_last, ih]
            dsimp only [Ez, Ew]; rw [expScaleRat_coeff, expScaleRat_coeff]
      exact go (n + 1)
    rw [hP]
    dsimp only [Ezw]; rw [expScaleRat_coeff]
    exact expRat_cauchy_mul_coeff z w n
  have hCenterAn : Ez.toAnalytic.center = Ew.toAnalytic.center := by
    rw [RatAnalyticElement.toAnalytic_center, RatAnalyticElement.toAnalytic_center]; exact hCenterZW
  have hAnalCoeff : AnalyticElement.CoeffEqv
      (AnalyticElement.mul Ez.toAnalytic Ew.toAnalytic hCenterAn (3 / 2 : Rational) (by decide +kernel)
        (by rw [RatAnalyticElement.toAnalytic_radius]; exact hRz)
        (by rw [RatAnalyticElement.toAnalytic_radius]; exact hRw))
      Ezw.toAnalytic := by
    refine ⟨by
      rw [AnalyticElement.mul_center, RatAnalyticElement.toAnalytic_center,
        RatAnalyticElement.toAnalytic_center]
      dsimp only [Ez, Ezw]; rw [expScaleRat_center, expScaleRat_center], fun k => ?_⟩
    have hT := (RatAnalyticElement.toAnalytic_mul_coeffEqv Ez Ew hCenterZW (3 / 2 : Rational)
      (by decide +kernel) hRz hRw).2 k
    apply eqv_trans (eqv_symm hT)
    rw [RatAnalyticElement.toAnalytic_coeff, hMulCoeff.2 k, RatAnalyticElement.toAnalytic_coeff]
    exact eqv_refl _
  have hEvalMul := AnalyticElement.eval_mul Ez.toAnalytic Ew.toAnalytic hCenterAn (3 / 2 : Rational)
    (by decide +kernel)
    (by rw [RatAnalyticElement.toAnalytic_radius]; exact hRz)
    (by rw [RatAnalyticElement.toAnalytic_radius]; exact hRw)
    (ofGaussian 1) 1 (by decide +kernel) (by decide +kernel)
    (by
      rw [RatAnalyticElement.toAnalytic_center]
      dsimp only [Ez]; rw [expScaleRat_center]
      exact normLe_sub_zero_of_normLe normLe_one)
  have hCong := AnalyticElement.eval_congr_coeff hAnalCoeff (ofGaussian 1)
    (by decide +kernel : (0 : Rational) ≤ 1)
    (by rw [AnalyticElement.mul_radius]; decide +kernel)
    (by
      rw [AnalyticElement.mul_center, RatAnalyticElement.toAnalytic_center]
      dsimp only [Ez]; rw [expScaleRat_center]
      exact normLe_sub_zero_of_normLe normLe_one)
    (by decide +kernel : (0 : Rational) ≤ 1)
    (by rw [RatAnalyticElement.toAnalytic_radius]; dsimp only [Ezw]; rw [expScaleRat_radius]; decide +kernel)
    (by
      rw [RatAnalyticElement.toAnalytic_center]
      dsimp only [Ezw]; rw [expScaleRat_center]
      exact normLe_sub_zero_of_normLe normLe_one)
  apply eqv_trans (eqv_symm (expScaleRat_eval_one (z + w)))
  apply eqv_trans (eqv_symm hCong)
  apply eqv_trans hEvalMul
  exact mul_congr (expScaleRat_eval_one z) (expScaleRat_eval_one w)

/-- Explicit Lipschitz constant for `seriesExp` on the ball `|z| ≤ B`. -/
public def expLipConst (B : Rational) : Rational :=
  2 * ((ratCeilNat (2 * B + 1) : Nat) : Rational) ^ (ratCeilNat (2 * B + 1))

/-- Defining formula for `expLipConst B`. -/
public theorem expLipConst_eq (B : Rational) :
    expLipConst B = 2 * ((ratCeilNat (2 * B + 1) : Nat) : Rational) ^ (ratCeilNat (2 * B + 1)) := by
  unfold expLipConst; rfl

/-- Positivity of `expLipConst B`. -/
public theorem expLipConst_pos (B : Rational) : 0 < expLipConst B := by
  unfold expLipConst
  have hC1 : 1 ≤ ratCeilNat (2 * B + 1) := by unfold ratCeilNat; exact Nat.succ_pos _
  exact Arithmetic.mul_pos_direct (by decide +kernel) (Arithmetic.pow_pos_direct (natCast_pos_direct hC1) _)

private theorem seriesExp_lipschitz_aux {z1 z2 : ComplexVal} {B δ R M : Rational}
    (hB : 0 ≤ B) (h1 : NormLe z1 B) (h2 : NormLe z2 B)
    (hDiff : NormLe (ComplexVal.sub z1 z2) δ)
    (hREq : R = 2 * B + 1) (hRPos : 0 < R)
    (hMNonneg : 0 ≤ M)
    (hMBnd : ∀ s : Nat, R ^ s / ((Nat.factorial s : Nat) : Rational) ≤ M) :
    NormLe (ComplexVal.sub (seriesExp z1) (seriesExp z2)) (δ * (2 * M)) := by
  have hBLtR : B < R := by
    have hD : R - B = B + 1 := by rw [hREq]; ring1
    exact Arithmetic.lt_of_sub_pos_direct (hD.symm ▸
      Arithmetic.add_pos_of_nonneg_of_pos_direct hB (by decide +kernel))
  have hBRLeHalf : B / R ≤ 1 / 2 := by
    apply (Field.div_le_iff_pos hRPos).mpr
    have h2Ne : (2 : Rational) ≠ 0 := by decide +kernel
    apply Arithmetic.le_of_mul_le_mul_right_direct _ (by decide +kernel : (0 : Rational) < 2)
    have hRHS : (1 / 2 : Rational) * R * 2 = R := by
      calc (1 / 2 : Rational) * R * 2 = ((1 / 2 : Rational) * 2) * R := by ring1
        _ = 1 * R := by rw [div_mul_cancel_of_ne 1 2 h2Ne]
        _ = R := _root_.one_mul _
    rw [hRHS, hREq]
    have hDiff2 : (2 * B + 1) - B * 2 = 1 := by ring1
    exact Arithmetic.le_of_sub_nonneg_direct (hDiff2.symm ▸ (by decide +kernel : (0 : Rational) ≤ 1))
  have hLNonneg : 0 ≤ δ * (2 * M) :=
    Arithmetic.mul_nonneg_direct hDiff.1 (Arithmetic.mul_nonneg_direct (by decide +kernel) hMNonneg)
  let E := (expRat R hRPos).toAnalytic
  have hLtE : B < E.radius := by dsimp only [E]; rw [RatAnalyticElement.toAnalytic_radius, expRat_radius]; exact hBLtR
  have hC1 : NormLe (ComplexVal.sub z1 (ofGaussian E.center)) B := by
    dsimp only [E]; rw [RatAnalyticElement.toAnalytic_center, expRat_center]; exact normLe_sub_zero_of_normLe h1
  have hC2 : NormLe (ComplexVal.sub z2 (ofGaussian E.center)) B := by
    dsimp only [E]; rw [RatAnalyticElement.toAnalytic_center, expRat_center]; exact normLe_sub_zero_of_normLe h2
  apply normLe_of_eqv (sub_congr (eqv_symm (seriesExp_eqv_eval z1 R B hRPos hB hBLtR h1))
    (eqv_symm (seriesExp_eqv_eval z2 R B hRPos hB hBLtR h2)))
  apply normLe_of_forall_add hLNonneg
  intro eps hEps
  have hHalf : 0 < eps / 2 := Field.div_pos_direct hEps (by decide +kernel)
  obtain ⟨N, hNEq⟩ : ∃ N : Nat, N = E.evalCutoff B (eps / 2) := ⟨_, rfl⟩
  have hT1 := AnalyticElement.eval_tail_le_eps E z1 B hB hLtE hC1 (eps / 2) hHalf N (hNEq ▸ Nat.le_refl _)
  have hT2 := AnalyticElement.eval_tail_le_eps E z2 B hB hLtE hC2 (eps / 2) hHalf N (hNEq ▸ Nat.le_refl _)
  have hPowDiff : ∀ k : Nat, NormLe (ComplexVal.sub (ComplexVal.pow z1 k) (ComplexVal.pow z2 k))
      (δ * (((k : Nat) : Rational) * B ^ (k - 1))) := by
    intro k; induction k with
    | zero =>
        have h0 : Eqv (ComplexVal.sub (ComplexVal.pow z1 0) (ComplexVal.pow z2 0)) ComplexVal.zero :=
          sub_self_eqv_zero _
        have hR0 : δ * (((0 : Nat) : Rational) * B ^ (0 - 1)) = 0 := by
          rw [Nat.cast_zero, MulZeroClass.zero_mul, MulZeroClass.mul_zero]
        rw [hR0]; exact normLe_of_eqv (eqv_symm h0) normLe_zero
    | succ s ih =>
        have hSplit : Eqv
            (ComplexVal.add
              (ComplexVal.mul (ComplexVal.sub z1 z2) (ComplexVal.pow z1 s))
              (ComplexVal.mul z2 (ComplexVal.sub (ComplexVal.pow z1 s) (ComplexVal.pow z2 s))))
            (ComplexVal.sub (ComplexVal.pow z1 (s + 1)) (ComplexVal.pow z2 (s + 1))) := by
          have hA := ComplexVal.right_distrib_sub z1 z2 (ComplexVal.pow z1 s)
          have hB' := ComplexVal.left_distrib_sub z2 (ComplexVal.pow z1 s) (ComplexVal.pow z2 s)
          apply eqv_trans (add_congr hA hB')
          apply eqv_trans (add_sub_sub _ _ _)
          exact sub_congr (mul_comm z1 _) (mul_comm z2 _)
        have hN1 := normLe_mul hDiff (normLe_pow h1 s)
        have hN2 := normLe_mul h2 ih
        have hSum := normLe_of_eqv hSplit (normLe_add hN1 hN2)
        cases s with
        | zero =>
            have hE : δ * B ^ 0 + B * (δ * (((0 : Nat) : Rational) * B ^ (0 - 1))) =
                δ * (((1 : Nat) : Rational) * B ^ (1 - 1)) := by
              rw [Nat.cast_zero, MulZeroClass.zero_mul, MulZeroClass.mul_zero, MulZeroClass.mul_zero,
                _root_.add_zero, pow_zero, Nat.cast_one, _root_.one_mul]
            rwa [hE] at hSum
        | succ s' =>
            have hE : δ * B ^ (s' + 1) + B * (δ * (((s' + 1 : Nat) : Rational) * B ^ (s' + 1 - 1))) =
                δ * (((s' + 2 : Nat) : Rational) * B ^ (s' + 2 - 1)) := by
              have hS1 : s' + 1 - 1 = s' := by omega0
              have hS2 : s' + 2 - 1 = s' + 1 := by omega0
              rw [hS1, hS2, NatCast.add]
              have hP : B * B ^ s' = B ^ (s' + 1) := by rw [pow_succ]; ring1
              calc
                δ * B ^ (s' + 1) + B * (δ * (((s' + 1 : Nat) : Rational) * B ^ s')) =
                    δ * B ^ (s' + 1) + δ * (((s' + 1 : Nat) : Rational) * (B * B ^ s')) := by ring1
                _ = δ * B ^ (s' + 1) + δ * (((s' + 1 : Nat) : Rational) * B ^ (s' + 1)) := by rw [hP]
                _ = δ * ((((s' + 1 : Nat) : Rational) + 1) * B ^ (s' + 1)) := by ring1
            rwa [hE] at hSum
  have hPartDiff : NormLe (ComplexVal.sub (AnalyticElement.partialSum E z1 N)
      (AnalyticElement.partialSum E z2 N)) (δ * (2 * M)) := by
    have hSubSum : Eqv
        (prefixSum (fun k => ComplexVal.mul (E.coeff k)
          (ComplexVal.sub (ComplexVal.pow z1 k) (ComplexVal.pow z2 k))) N)
        (ComplexVal.sub (AnalyticElement.partialSum E z1 N) (AnalyticElement.partialSum E z2 N)) := by
      apply eqv_trans _ (prefixSum_sub
        (fun k => ComplexVal.mul (E.coeff k) (ComplexVal.pow (ComplexVal.sub z1 (ofGaussian E.center)) k))
        (fun k => ComplexVal.mul (E.coeff k) (ComplexVal.pow (ComplexVal.sub z2 (ofGaussian E.center)) k)) N)
      apply prefixSum_congr_lt; intro k _
      have hC0 : E.center = 0 := by dsimp only [E]; rw [RatAnalyticElement.toAnalytic_center, expRat_center]
      rw [hC0]
      exact eqv_trans (ComplexVal.left_distrib_sub (E.coeff k) (ComplexVal.pow z1 k) (ComplexVal.pow z2 k))
        (sub_congr (mul_congr (eqv_refl _) (pow_congr (eqv_symm (sub_zero_eqv z1)) k))
          (mul_congr (eqv_refl _) (pow_congr (eqv_symm (sub_zero_eqv z2)) k)))
    have hTermBnd : ∀ k : Nat, NormLe
        (ComplexVal.mul (E.coeff k) (ComplexVal.sub (ComplexVal.pow z1 k) (ComplexVal.pow z2 k)))
        (if k = 0 then 0 else δ * (M * (1 / 2 : Rational) ^ (k - 1))) := by
      intro k
      cases k with
      | zero =>
          have hZ : Eqv (ComplexVal.mul (E.coeff 0) (ComplexVal.sub (ComplexVal.pow z1 0) (ComplexVal.pow z2 0)))
              ComplexVal.zero :=
            eqv_trans (mul_congr (eqv_refl _) (sub_self_eqv_zero _)) (mul_zero _)
          exact normLe_of_eqv (eqv_symm hZ) normLe_zero
      | succ s =>
          have hCoeff : NormLe (E.coeff (s + 1)) (1 / ((Nat.factorial (s + 1) : Nat) : Rational)) := by
            dsimp only [E]; rw [RatAnalyticElement.toAnalytic_coeff, expRat_coeff]
            refine (normLe_ofGaussian_iff _
              (Field.div_nonneg_direct (by decide +kernel) (natCast_pos_direct (Nat.factorial_pos (s + 1))).le)).mpr ?_
            exact (normSq_realPoint _).le
          have hRaw := normLe_mul hCoeff (hPowDiff (s + 1))
          have hSimp : 1 / ((Nat.factorial (s + 1) : Nat) : Rational) *
              (δ * (((s + 1 : Nat) : Rational) * B ^ s)) =
              δ * (B ^ s / ((Nat.factorial s : Nat) : Rational)) := by
            have hFsPos : (0 : Rational) < ((Nat.factorial s : Nat) : Rational) :=
              natCast_pos_direct (Nat.factorial_pos s)
            have hFs1Pos : (0 : Rational) < ((Nat.factorial (s + 1) : Nat) : Rational) :=
              natCast_pos_direct (Nat.factorial_pos (s + 1))
            have hFacCast : ((Nat.factorial (s + 1) : Nat) : Rational) =
                ((s + 1 : Nat) : Rational) * ((Nat.factorial s : Nat) : Rational) := by
              change (((s + 1) * Nat.factorial s : Nat) : Rational) = _; rw [NatCast.mul]
            apply mul_right_cancel_of_ne hFs1Pos.ne'
            calc
              1 / ((Nat.factorial (s + 1) : Nat) : Rational) *
                  (δ * (((s + 1 : Nat) : Rational) * B ^ s)) * ((Nat.factorial (s + 1) : Nat) : Rational) =
                (1 / ((Nat.factorial (s + 1) : Nat) : Rational) * ((Nat.factorial (s + 1) : Nat) : Rational)) *
                  (δ * (((s + 1 : Nat) : Rational) * B ^ s)) := by ring1
              _ = δ * (((s + 1 : Nat) : Rational) * B ^ s) := by
                  rw [div_mul_cancel_of_ne 1 _ hFs1Pos.ne', _root_.one_mul]
              _ = δ * (B ^ s / ((Nat.factorial s : Nat) : Rational) *
                    ((Nat.factorial s : Nat) : Rational)) * ((s + 1 : Nat) : Rational) := by
                  rw [div_mul_cancel_of_ne (B ^ s) _ hFsPos.ne']; ring1
              _ = δ * (B ^ s / ((Nat.factorial s : Nat) : Rational)) *
                    (((s + 1 : Nat) : Rational) * ((Nat.factorial s : Nat) : Rational)) := by ring1
              _ = δ * (B ^ s / ((Nat.factorial s : Nat) : Rational)) *
                    ((Nat.factorial (s + 1) : Nat) : Rational) := by rw [← hFacCast]
          have hLe : B ^ s / ((Nat.factorial s : Nat) : Rational) ≤ M * (1 / 2 : Rational) ^ s := by
            have hRsPos : 0 < R ^ s := Arithmetic.pow_pos_direct hRPos s
            have hEqB : B ^ s / ((Nat.factorial s : Nat) : Rational) =
                (R ^ s / ((Nat.factorial s : Nat) : Rational)) * (B / R) ^ s := by
              rw [div_pow_rat B R hRPos.ne' s]
              apply mul_right_cancel_of_ne hRsPos.ne'
              calc
                B ^ s / ((Nat.factorial s : Nat) : Rational) * R ^ s =
                    B ^ s * (R ^ s / ((Nat.factorial s : Nat) : Rational)) := by
                      change (B ^ s * _) * R ^ s = B ^ s * (R ^ s * _); ring1
                _ = (R ^ s / ((Nat.factorial s : Nat) : Rational)) * (B ^ s / R ^ s * R ^ s) := by
                      rw [div_mul_cancel_of_ne (B ^ s) (R ^ s) hRsPos.ne']; ring1
                _ = (R ^ s / ((Nat.factorial s : Nat) : Rational)) * (B ^ s / R ^ s) * R ^ s := by ring1
            rw [hEqB]
            have h2' : (B / R) ^ s ≤ (1 / 2 : Rational) ^ s :=
              Arithmetic.pow_le_pow_direct (Field.div_nonneg_direct hB hRPos.le) hBRLeHalf s
            exact Arithmetic.mul_le_mul_direct (hMBnd s) h2'
              (Arithmetic.pow_nonneg_direct (Field.div_nonneg_direct hB hRPos.le) s) hMNonneg
          have hSub : s + 1 - 1 = s := by omega0
          have hNe : (s + 1 : Nat) ≠ 0 := by omega0
          change NormLe _ (if s + 1 = 0 then 0 else δ * (M * (1 / 2 : Rational) ^ (s + 1 - 1)))
          rw [ite_eq_right (fun h => absurd h hNe), hSub]
          rw [hSub, hSimp] at hRaw
          exact normLe_mono hRaw (Arithmetic.mul_le_mul_of_nonneg_left_direct hLe hDiff.1)
    have hSumNorm := normLe_prefixSum _ _ N (fun k _ => hTermBnd k)
    have hCoordLe : Prefix.coordinateSum
        (fun k => if k = 0 then (0 : Rational) else δ * (M * (1 / 2 : Rational) ^ (k - 1))) N ≤
        δ * (2 * M) := by
      cases N with
      | zero => exact hLNonneg
      | succ m =>
          have hShift : ∀ n : Nat, Prefix.coordinateSum
              (fun k => if k = 0 then (0 : Rational) else δ * (M * (1 / 2 : Rational) ^ (k - 1))) (n + 1) =
              δ * M * Prefix.coordinateSum (fun j => (1 / 2 : Rational) ^ j) n := by
            intro n; induction n with
            | zero =>
                rw [Prefix.coordinateSum_succ, Prefix.coordinateSum_zero, Prefix.coordinateSum_zero,
                  ite_eq_left rfl, _root_.zero_add, MulZeroClass.mul_zero]
            | succ r ih =>
                rw [Prefix.coordinateSum_succ, ih, Prefix.coordinateSum_succ, _root_.mul_add]
                have hNe : (r + 1 : Nat) ≠ 0 := by omega0
                rw [ite_eq_right (fun h => absurd h hNe)]
                have hSub : r + 1 - 1 = r := by omega0
                rw [hSub]; ring1
          rw [hShift m]
          have hGeo := geom_tail_sum_le (by decide +kernel : (0 : Rational) ≤ 1 / 2)
            (by decide +kernel : (1 / 2 : Rational) < 1) 0 m
          have hGeoSimp : Prefix.coordinateSum (fun j => (1 / 2 : Rational) ^ j) m ≤ 2 := by
            have hC : Prefix.coordinateSum (fun j => (1 / 2 : Rational) ^ j) m =
                Prefix.coordinateSum (fun j => (1 / 2 : Rational) ^ (0 + j)) m := by
              apply Prefix.coordinateSum_congr; intro j; rw [Nat.zero_add]
            rw [hC]
            have hTwo : ((1 / 2 : Rational) ^ 0) / (1 - 1 / 2 : Rational) = 2 := by decide +kernel
            rwa [hTwo] at hGeo
          have hM := Arithmetic.mul_le_mul_of_nonneg_left_direct hGeoSimp
            (Arithmetic.mul_nonneg_direct hDiff.1 hMNonneg)
          have hEq : δ * M * 2 = δ * (2 * M) := by ring1
          rwa [hEq] at hM
    exact normLe_of_eqv hSubSum (normLe_mono hSumNorm hCoordLe)
  have hFinal := normLe_sub_trans hT1 (normLe_sub_trans hPartDiff (normLe_sub_symm hT2))
  have hSum : eps / 2 + (δ * (2 * M) + eps / 2) = δ * (2 * M) + eps := by
    calc eps / 2 + (δ * (2 * M) + eps / 2) = δ * (2 * M) + (eps / 2 + eps / 2) := by ring1
      _ = δ * (2 * M) + eps := by rw [two_halves eps]
  rwa [hSum] at hFinal

/-- Explicit Lipschitz bound for `seriesExp` on the ball `|z₁|, |z₂| ≤ B`. -/
public theorem seriesExp_lipschitz {z1 z2 : ComplexVal} {B δ : Rational}
    (h1 : NormLe z1 B) (h2 : NormLe z2 B)
    (hDiff : NormLe (ComplexVal.sub z1 z2) δ) :
    NormLe (ComplexVal.sub (seriesExp z1) (seriesExp z2)) (δ * expLipConst B) := by
  have hB : 0 ≤ B := h1.1
  have hRPos : 0 < 2 * B + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) hB)
      (by decide +kernel)
  have hMNonneg : 0 ≤ ((ratCeilNat (2 * B + 1) : Nat) : Rational) ^ (ratCeilNat (2 * B + 1)) :=
    Arithmetic.pow_nonneg_direct (natCast_rat_nonneg (ratCeilNat (2 * B + 1))) (ratCeilNat (2 * B + 1))
  have hMBnd : ∀ s : Nat,
      (2 * B + 1) ^ s / ((Nat.factorial s : Nat) : Rational) ≤
        ((ratCeilNat (2 * B + 1) : Nat) : Rational) ^ (ratCeilNat (2 * B + 1)) := by
    intro s
    have hFsPos : (0 : Rational) < ((Nat.factorial s : Nat) : Rational) :=
      natCast_pos_direct (Nat.factorial_pos s)
    have hRPow : (2 * B + 1) ^ s ≤ ((ratCeilNat (2 * B + 1) : Nat) : Rational) ^ s :=
      Arithmetic.pow_le_pow_direct hRPos.le (le_ratCeilNat (2 * B + 1)) s
    have hCeilPos : 1 ≤ ratCeilNat (2 * B + 1) := by unfold ratCeilNat; exact Nat.succ_pos _
    exact Basic.le_trans _ _ _ (Field.divide_mono hRPow hFsPos)
      (nat_pow_div_fact_le_peak (ratCeilNat (2 * B + 1)) hCeilPos s)
  unfold expLipConst
  exact seriesExp_lipschitz_aux hB h1 h2 hDiff rfl hRPos hMNonneg hMBnd

/-- **Complex exponential addition law**: `exp(z + w) ≈ exp(z) * exp(w)` for all `z, w : ComplexVal`. -/
public theorem seriesExp_add (z w : ComplexVal) :
    Eqv (seriesExp (ComplexVal.add z w)) (ComplexVal.mul (seriesExp z) (seriesExp w)) := by
  apply eqv_of_forall_normLe_sub
  intro eps hEps
  have hBz : 0 ≤ boundOf z := (by decide +kernel : (0 : Rational) ≤ 2).trans (boundOf_ge_two z)
  have hBw : 0 ≤ boundOf w := (by decide +kernel : (0 : Rational) ≤ 2).trans (boundOf_ge_two w)
  let B := boundOf z + boundOf w + 2
  have hBNonneg : 0 ≤ B := add_nonneg (add_nonneg hBz hBw) (by decide +kernel)
  let L := expLipConst B
  have hLPos : 0 < L := expLipConst_pos B
  let K := boundOf (seriesExp z) + boundOf (seriesExp w) + L + 1
  have hKPos : 0 < K :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct
      (add_nonneg (add_nonneg
        ((by decide +kernel : (0 : Rational) ≤ 2).trans (boundOf_ge_two _))
        ((by decide +kernel : (0 : Rational) ≤ 2).trans (boundOf_ge_two _))) hLPos.le)
      (by decide +kernel)
  obtain ⟨δ, hδEq⟩ : ∃ δ : Rational, δ = min (1 / 2 : Rational) (eps / (4 * L * K)) := ⟨_, rfl⟩
  have hδPos : 0 < δ := by
    rw [hδEq]
    exact Basic.lt_min (by decide +kernel)
      (Field.div_pos_direct hEps
        (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct (by decide +kernel) hLPos) hKPos))
  have hδLe1 : δ ≤ 1 := by
    rw [hδEq]
    exact Basic.le_trans _ _ _ (Basic.min_le_left _ _) (by decide +kernel)
  let za := z.approx δ hδPos
  let wa := w.approx δ hδPos
  have hDz : NormLe (ComplexVal.sub (ofGaussian za) z) δ := normLe_approx_sub z δ hδPos
  have hDw : NormLe (ComplexVal.sub (ofGaussian wa) w) δ := normLe_approx_sub w δ hδPos
  have hZ1 : NormLe z B := normLe_mono (normLe_boundOf z) (by
    have hD : B - boundOf z = boundOf w + 2 := by ring1
    exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ add_nonneg hBw (by decide +kernel)))
  have hW1 : NormLe w B := normLe_mono (normLe_boundOf w) (by
    have hD : B - boundOf w = boundOf z + 2 := by ring1
    exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ add_nonneg hBz (by decide +kernel)))
  have hZaLe : NormLe (ofGaussian za) (boundOf z + δ) :=
    normLe_of_eqv (add_sub_cancel_eqv z (ofGaussian za)) (normLe_add (normLe_boundOf z) hDz)
  have hWaLe : NormLe (ofGaussian wa) (boundOf w + δ) :=
    normLe_of_eqv (add_sub_cancel_eqv w (ofGaussian wa)) (normLe_add (normLe_boundOf w) hDw)
  have hZaB : NormLe (ofGaussian za) B := normLe_mono hZaLe (by
    have hD : B - (boundOf z + δ) = boundOf w + (2 - δ) := by ring1
    exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ add_nonneg hBw
      (Arithmetic.sub_nonneg_direct (Basic.le_trans _ _ _ hδLe1 (by decide +kernel)))))
  have hWaB : NormLe (ofGaussian wa) B := normLe_mono hWaLe (by
    have hD : B - (boundOf w + δ) = boundOf z + (2 - δ) := by ring1
    exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ add_nonneg hBz
      (Arithmetic.sub_nonneg_direct (Basic.le_trans _ _ _ hδLe1 (by decide +kernel)))))
  have hZW : NormLe (ComplexVal.add z w) B :=
    normLe_mono (normLe_add (normLe_boundOf z) (normLe_boundOf w)) (by
      have hD : B - (boundOf z + boundOf w) = 2 := by ring1
      exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ (by decide +kernel : (0 : Rational) ≤ 2)))
  have hZaWa : NormLe (ofGaussian (za + wa)) B :=
    normLe_mono (normLe_of_eqv (eqv_symm (ofGaussian_add za wa)) (normLe_add hZaLe hWaLe)) (by
      have hD : B - (boundOf z + δ + (boundOf w + δ)) = (1 - δ) + (1 - δ) := by ring1
      exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸
        add_nonneg (Arithmetic.sub_nonneg_direct hδLe1) (Arithmetic.sub_nonneg_direct hδLe1)))
  have hDiffSum : NormLe (ComplexVal.sub (ComplexVal.add z w) (ofGaussian (za + wa))) (2 * δ) := by
    have hE : Eqv (ComplexVal.add (ComplexVal.sub z (ofGaussian za)) (ComplexVal.sub w (ofGaussian wa)))
        (ComplexVal.sub (ComplexVal.add z w) (ofGaussian (za + wa))) := by
      apply eqv_trans (add_congr (sub_eqv_add_neg _ _) (sub_eqv_add_neg _ _))
      have hR : Eqv
          (ComplexVal.add (ComplexVal.add z (ComplexVal.neg (ofGaussian za)))
            (ComplexVal.add w (ComplexVal.neg (ofGaussian wa))))
          (ComplexVal.add (ComplexVal.add z w)
            (ComplexVal.add (ComplexVal.neg (ofGaussian za)) (ComplexVal.neg (ofGaussian wa)))) := by
        apply eqv_trans (add_assoc _ _ _)
        apply eqv_trans _ (eqv_symm (add_assoc _ _ _))
        apply add_congr (eqv_refl _)
        apply eqv_trans (eqv_symm (add_assoc _ _ _))
        apply eqv_trans (add_congr (add_comm _ _) (eqv_refl _))
        exact add_assoc _ _ _
      apply eqv_trans hR
      apply eqv_trans (add_congr (eqv_refl _)
        (eqv_trans (eqv_symm (neg_add _ _)) (neg_congr (eqv_symm (ofGaussian_add za wa)))))
      exact eqv_symm (sub_eqv_add_neg _ _)
    have h2 : δ + δ = 2 * δ := by ring1
    exact h2 ▸ normLe_of_eqv hE (normLe_add (normLe_sub_symm hDz) (normLe_sub_symm hDw))
  have hLipSum := seriesExp_lipschitz hZW hZaWa hDiffSum
  have hLipZ := seriesExp_lipschitz hZaB hZ1 hDz
  have hLipW := seriesExp_lipschitz hWaB hW1 hDw
  have hExpZaBnd : NormLe (seriesExp (ofGaussian za)) (boundOf (seriesExp z) + δ * L) :=
    normLe_of_eqv (add_sub_cancel_eqv (seriesExp z) (seriesExp (ofGaussian za)))
      (normLe_add (normLe_boundOf (seriesExp z)) hLipZ)
  have hProdDiff :
      NormLe (ComplexVal.sub (ComplexVal.mul (seriesExp (ofGaussian za)) (seriesExp (ofGaussian wa)))
          (ComplexVal.mul (seriesExp z) (seriesExp w)))
        ((δ * L) * boundOf (seriesExp w) + (boundOf (seriesExp z) + δ * L) * (δ * L)) := by
    have hEq : Eqv
        (ComplexVal.add
          (ComplexVal.mul (seriesExp (ofGaussian za))
            (ComplexVal.sub (seriesExp (ofGaussian wa)) (seriesExp w)))
          (ComplexVal.mul (ComplexVal.sub (seriesExp (ofGaussian za)) (seriesExp z)) (seriesExp w)))
        (ComplexVal.sub (ComplexVal.mul (seriesExp (ofGaussian za)) (seriesExp (ofGaussian wa)))
          (ComplexVal.mul (seriesExp z) (seriesExp w))) := by
      apply eqv_trans (add_congr (ComplexVal.left_distrib_sub _ _ _) (ComplexVal.right_distrib_sub _ _ _))
      exact add_sub_sub _ _ _
    have hComm : (boundOf (seriesExp z) + δ * L) * (δ * L) + (δ * L) * boundOf (seriesExp w) =
        (δ * L) * boundOf (seriesExp w) + (boundOf (seriesExp z) + δ * L) * (δ * L) := by ring1
    exact hComm ▸ normLe_of_eqv hEq
      (normLe_add (normLe_mul hExpZaBnd hLipW) (normLe_mul hLipZ (normLe_boundOf (seriesExp w))))
  have hAll := normLe_sub_trans hLipSum
    (normLe_of_eqv (sub_congr (eqv_symm (seriesExp_add_ofGaussian za wa)) (eqv_refl _)) hProdDiff)
  refine normLe_mono hAll ?_
  have hSumLe : (2 * δ) * L + ((δ * L) * boundOf (seriesExp w) + (boundOf (seriesExp z) + δ * L) * (δ * L)) ≤
      4 * δ * L * K := by
    have hDiffK : 4 * δ * L * K -
        ((2 * δ) * L + ((δ * L) * boundOf (seriesExp w) + (boundOf (seriesExp z) + δ * L) * (δ * L))) =
        δ * L * (3 * boundOf (seriesExp z) + 3 * boundOf (seriesExp w) + L * (4 - δ) + 2) := by ring1
    exact Arithmetic.le_of_sub_nonneg_direct (hDiffK.symm ▸
      Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct hδPos.le hLPos.le)
        (add_nonneg
          (add_nonneg
            (add_nonneg
              (Arithmetic.mul_nonneg_direct (by decide +kernel)
                ((by decide +kernel : (0 : Rational) ≤ 2).trans (boundOf_ge_two _)))
              (Arithmetic.mul_nonneg_direct (by decide +kernel)
                ((by decide +kernel : (0 : Rational) ≤ 2).trans (boundOf_ge_two _))))
            (Arithmetic.mul_nonneg_direct hLPos.le
              (Arithmetic.sub_nonneg_direct (Basic.le_trans _ _ _ hδLe1 (by decide +kernel)))))
          (by decide +kernel)))
  have hBoundEps : 4 * δ * L * K ≤ eps := by
    have hLe : δ ≤ eps / (4 * L * K) := by
      rw [hδEq]; exact Basic.min_le_right (1 / 2 : Rational) (eps / (4 * L * K))
    have hPos4LK : 0 < 4 * L * K :=
      Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct (by decide +kernel) hLPos) hKPos
    have hM := Arithmetic.mul_le_mul_of_nonneg_right_direct hLe hPos4LK.le
    rw [div_mul_cancel_of_ne eps (4 * L * K) hPos4LK.ne'] at hM
    have hEq : δ * (4 * L * K) = 4 * δ * L * K := by ring1
    rwa [hEq] at hM
  exact Basic.le_trans _ _ _ hSumLe hBoundEps

end Purelib.NumberTheory.Dirichlet
