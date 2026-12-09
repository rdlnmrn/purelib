module

import Purelib.Calculus.Analytic.Majorant
import Purelib.Calculus.Analytic.RatElement
import Purelib.Calculus.Analytic.RatMeromorphic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

/-!
# Regressions for the purely rational analytic/meromorphic tier (zero `ComplexVal` imports)

Verifies Tier 0 (`Majorant`), Tier 1a (`RatAnalyticElement`), and Tier 1b
(`RatMeromorphicElement`) entirely without importing `ComplexVal`: geometric and binomial
majorants, exact `ℚ(i)` partial sums and zero-free/separation certificates, the purely
rational local Identity Theorem, literal `=` formal algebraic identities (`sqrtAt_sq_coeffEq`,
`invLinearAt_mul_linear_coeffEq`, `mul_inv_coeffEq`, `deriv_antideriv_coeffEq`), exact
finite polynomial recentering (`partialSumG_recenterPoly`), and exact `ℚ(i)` meromorphic
residues (`residue_simplePole`, `residue_deriv_eq_zero`, `residue_shiftByFunctionalEq`).
-/

namespace TestPurelib.Calculus.Analytic.RationalTier

open Purelib.Algebra.FiniteSum
open Purelib.Calculus.Analytic
open Purelib.Algebra.FiniteSum
open Purelib.Calculus.Analytic.Majorant
open Purelib.Algebra.FiniteSum
open Purelib.Calculus.Analytic.RatAnalyticElement
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_one)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-- Tier 0: closed-form `geomCutoff` certifies `10 * (1 / 2)^N ≤ 1 / 100`. -/
theorem regression_geomCutoff_spec :
    (10 : Rational) * (1 / 2 : Rational) ^ geomCutoff (1 / 2) 10 (1 / 100) ≤ 1 / 100 :=
  geomCutoff_spec (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Tier 0: exact rational square-root binomial Cauchy convolution at `n = 0, 1, 4`. -/
theorem regression_sqrtBinomCoeff_conv_samples :
    Prefix.prefixSum 1 (fun j => sqrtBinomCoeff j * sqrtBinomCoeff (0 - j)) = 1 ∧
      Prefix.prefixSum 2 (fun j => sqrtBinomCoeff j * sqrtBinomCoeff (1 - j)) = 1 ∧
      Prefix.prefixSum 5 (fun j => sqrtBinomCoeff j * sqrtBinomCoeff (4 - j)) = 0 :=
  ⟨sqrtBinomCoeff_conv 0, sqrtBinomCoeff_conv 1, sqrtBinomCoeff_conv 4⟩

/-- Tier 1a: exact literal `=` square identity `(sqrtAt 1 1 1)² = coordElem 1 (1 / 2)` in `ℚ(i)`. -/
theorem regression_rat_sqrtAt_sq_coeffEq :
    CoeffEq
      (mul (sqrtAt 1 1 1 (by decide +kernel) (by decide +kernel))
        (sqrtAt 1 1 1 (by decide +kernel) (by decide +kernel)) rfl
        (1 / 2) (by decide +kernel)
        (by rw [sqrtAt_radius]; decide +kernel)
        (by rw [sqrtAt_radius]; decide +kernel))
      (coordElem 1 (1 / 2) (by decide +kernel)) :=
  sqrtAt_sq_coeffEq 1 1 (by decide +kernel) 1 (by decide +kernel) (by decide +kernel)
    (1 / 2) (by decide +kernel) (by decide +kernel)

/-- Tier 1a: exact literal `=` inverse-linear identity `(z - 1) * invLinearAt 1 0 1 = 1` in `ℚ(i)`. -/
theorem regression_rat_invLinearAt_coeffEq :
    CoeffEq
      (mul (ofPoly 0 1 (by decide +kernel) [(0 : Canonical) - 1, 1])
        (invLinearAt 1 0 1 (by decide +kernel) (by decide +kernel))
        ((ofPoly_center _ _ _ _).trans (invLinearAt_center _ _ _ _ _).symm)
        (1 / 2) (by decide +kernel)
        (by rw [ofPoly_radius]; decide +kernel)
        (by rw [invLinearAt_radius]; decide +kernel))
      (const 0 (1 / 2) (by decide +kernel) 1 1 (by decide +kernel) (by rw [normSq_one]; decide +kernel)) :=
  invLinearAt_mul_linear_coeffEq 1 0 1 (by decide +kernel) (by decide +kernel)
    (1 / 2) (by decide +kernel) (by decide +kernel)

/-- Tier 1a: exact literal `=` reciprocal identity `E * inv E = 1` for `geometric 0 2`. -/
theorem regression_rat_mul_inv_coeffEq :
    let E := geometric 0 2 (by decide +kernel)
    have hGe : (1 : Rational) ^ 2 ≤ normSq (E.coeff 0) := by
      rw [geometric_coeff]; decide +kernel
    let Einv := inv E 1 (by decide +kernel) hGe
    CoeffEq
      (mul E Einv (inv_center E 1 (by decide +kernel) hGe).symm
        (1 / 2) (by decide +kernel)
        (by rw [geometric_radius]; decide +kernel)
        (by rw [inv_radius, geometric_radius, geometric_majorant]; decide +kernel))
      (const E.center (1 / 2) (by decide +kernel) 1 1 (by decide +kernel)
        (by rw [normSq_one]; decide +kernel)) := by
  intro E hGe Einv
  exact mul_inv_coeffEq E 1 (by decide +kernel) hGe (1 / 2) (by decide +kernel)
    (by rw [inv_radius, geometric_radius, geometric_majorant]; decide +kernel)

/-- Tier 1a: exact finite polynomial recentering `p(z) = 1 + 2z + 3z²` from `0` to `1 + i`
evaluated at `z = 2 - i` agrees literally in `ℚ(i)` without any limits. -/
theorem regression_rat_recenterPoly_exact :
    let coeffs : List Canonical := [1, 2, 3]
    (recenterPoly 0 ⟨1, 1⟩ 5 (by decide +kernel) coeffs).partialSumG ⟨2, -1⟩ coeffs.length =
      (ofPoly 0 5 (by decide +kernel) coeffs).partialSumG ⟨2, -1⟩ coeffs.length :=
  partialSumG_recenterPoly 0 ⟨1, 1⟩ 5 (by decide +kernel) [1, 2, 3] ⟨2, -1⟩

/-- Tier 1a: purely rational zero-free lower-bound certificate on `geometric 0 2` at `z = 1/2`:
since `partialSumG` at `N = 2` is `1 + 1/4 = 5/4` and `tailBound (1/2) 2 = (1/4)^2 / (3/4) = 1/12`,
every partial sum `n ≥ 2` satisfies `(1 : Rational)^2 ≤ normSq (partialSumG E (1/2) n)`. -/
theorem regression_rat_zeroFree_certificate :
    let E := geometric 0 2 (by decide +kernel)
    ∀ n : Nat, 2 ≤ n → (1 : Rational) ^ 2 ≤ normSq (E.partialSumG ⟨1 / 2, 0⟩ n) := by
  intro E
  have hPS2 : E.partialSumG ⟨1 / 2, 0⟩ 2 = ⟨5 / 4, 0⟩ := by
    unfold partialSumG
    rw [Prefix.sum_succ, Prefix.sum_succ, Prefix.sum_zero,
      geometric_coeff, geometric_coeff, geometric_center]
    decide +kernel
  have hT2 : E.tailBound (1 / 2) 2 = 1 / 12 := by
    unfold tailBound
    rw [geometric_majorant, geometric_radius]
    decide +kernel
  exact partialSumG_lowerBound_of_tail E ⟨1 / 2, 0⟩ (ρ := 1 / 2) (δ := 1) (s := 5 / 4)
    (by decide +kernel) (by rw [geometric_radius]; decide +kernel)
    (by rw [geometric_center]; decide +kernel) (by decide +kernel) 2
    (by rw [hT2]; decide +kernel)
    (by rw [hPS2]; decide +kernel)

/-- Tier 1a: purely rational local Identity Theorem at the center (zero `ComplexVal`!). -/
theorem regression_rat_local_identity_real_segment :
    let E := geometric 0 2 (by decide +kernel)
    let Z := sub E E rfl
    Z.AllZero := by
  intro E Z
  apply allZero_of_vanishesOnRealSegment_at_center Z 1 (by decide +kernel)
    (by rw [sub_radius, geometric_radius, Basic.min_eq_left (Basic.le_refl 2)]; decide +kernel)
  intro t _ _ eps hEps
  refine ⟨0, ?_⟩
  intro n _
  have hZero : Z.partialSumG (Z.center + (⟨t, 0⟩ : Canonical)) n = 0 := by
    unfold partialSumG
    induction n with
    | zero => rfl
    | succ k ih =>
        rw [Prefix.sum_succ, ih (Nat.zero_le k), sub_coeff]
        have hC : E.coeff k + -(E.coeff k) = 0 := by ring1
        rw [hC]
        generalize (Z.center + (⟨t, 0⟩ : Canonical) - Z.center) ^ k = p
        ring1
  rw [hZero, Purelib.Data.Gaussian.Norm.Basic.normSq_zero]
  exact Arithmetic.sq_nonneg_direct eps

/-- Tier 1b: exact literal `=` residue of `simplePole` and `deriv` (`= 0`) in `ℚ(i)`. -/
theorem regression_rat_meromorphic_residues :
    let M := RatMeromorphicElement.simplePole 1 2 (by decide +kernel) ⟨3, 4⟩ 5
      (by decide +kernel) (by decide +kernel)
    M.residue = ⟨3, 4⟩ ∧
      (M.deriv 1 (by decide +kernel) (by rw [RatMeromorphicElement.simplePole_radius]; decide +kernel)).residue = 0 :=
  ⟨RatMeromorphicElement.residue_simplePole _ _ _ _ _ _ _,
   RatMeromorphicElement.residue_deriv_eq_zero _ _ _ _⟩

/-- Tier 1b: exact literal `=` `shiftPole` and `trimPole` Laurent preservation in `ℚ(i)`. -/
theorem regression_rat_meromorphic_shift_and_trim :
    let M := RatMeromorphicElement.simplePole 0 2 (by decide +kernel) 3 3
      (by decide +kernel) (by decide +kernel)
    let M1 := M.shiftPole 1
    have hPos : 0 < M1.poleOrder := by
      rw [RatMeromorphicElement.shiftPole_poleOrder]; exact Nat.succ_pos _
    have hZero : M1.regular.coeff 0 = 0 := by
      rw [RatMeromorphicElement.shiftPole_regular, mulPowShift_coeff]; rfl
    RatMeromorphicElement.LaurentEq (M1.trimPole hPos hZero) M := by
  intro M M1 hPos hZero
  exact RatMeromorphicElement.laurentEq_trans
    (RatMeromorphicElement.laurentEq_trimPole M1 hPos hZero)
    (RatMeromorphicElement.laurentEq_shiftPole M 1)

/-- Tier 1b: exact literal `=` arbitrary-order functional-equation residue on a double pole. -/
theorem regression_rat_double_pole_shift_residue :
    let G := RatMeromorphicElement.simplePole 0 2 (by decide +kernel) 1 1
      (by decide +kernel) (by decide +kernel)
    let F := RatMeromorphicElement.simplePole 1 2 (by decide +kernel) 1 1
      (by decide +kernel) (by decide +kernel)
    let S := RatMeromorphicElement.shiftByFunctionalEq 1 G F
      (by
        rw [RatMeromorphicElement.simplePole_center, RatMeromorphicElement.simplePole_center]
        decide +kernel)
      1 (by decide +kernel)
      (by rw [RatMeromorphicElement.simplePole_radius]; decide +kernel)
      (by rw [RatMeromorphicElement.simplePole_radius]; decide +kernel)
    S.residue = 0 := by
  intro G F S
  rw [RatMeromorphicElement.residue_shiftByFunctionalEq (n := 1) _ _ _ _ _ _ _ _
    (by rw [RatMeromorphicElement.simplePole_poleOrder, RatMeromorphicElement.simplePole_poleOrder])]
  rw [Prefix.sum_succ, Prefix.sum_succ, Prefix.sum_zero, Nat.sub_zero, Nat.sub_self,
    RatMeromorphicElement.simplePole_regular, RatMeromorphicElement.simplePole_regular,
    const_coeff_zero, const_coeff_zero, const_coeff_succ (k := 0), const_coeff_succ (k := 0)]
  decide +kernel

end TestPurelib.Calculus.Analytic.RationalTier
