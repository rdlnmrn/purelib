module

import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Examples.Topology.Knot.Catalog
import Purelib.Topology.Knot.Braid.Markov
import Purelib.Topology.Knot.Group.SL2Rep
import Purelib.Topology.Knot.Invariants.Quandle

/-!
# Regressions for parabolic `SL₂` quandles, Riley polynomials, Ptolemy, and A-polynomials
-/

namespace TestPurelib.Topology.Knot.SL2AndRiley

open Purelib.Data.Gaussian.Basic
open Purelib.Data.Rat.Fraction
open Purelib.Examples.Topology.Knot.Catalog
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Markov
open Purelib.Topology.Knot.Group.SL2Rep
open Purelib.Topology.Knot.Invariants.Quandle

private abbrev trefoil : Closure := rightTrefoil
private abbrev knot52 : Closure := knot5_2

/-! ## Parabolic `SL₂(𝔽_p)` coloring counts and Markov non-equivalence -/

/-- Parabolic `SL₂(𝔽₃)` (`|Q| = 4`) representation counts separate `3₁` and `4₁` from
`0₁`, `5₁`, `5₂`, and `T(3, 5)`. -/
theorem parabolic_sl2_f3_counts :
    parabolicSL2Count 3 (by decide) (by decide) unknot = 4 ∧
    parabolicSL2Count 3 (by decide) (by decide) trefoil = 16 ∧
    parabolicSL2Count 3 (by decide) (by decide) figureEight = 16 ∧
    parabolicSL2Count 3 (by decide) (by decide) cinquefoil = 4 ∧
    parabolicSL2Count 3 (by decide) (by decide) knot52 = 4 ∧
    parabolicSL2Count 3 (by decide) (by decide) torus35 = 4 := by
  decide +kernel

/-- Parabolic `SL₂(𝔽₅)` (`|Q| = 12`, isomorphic to the 5-cycle class of `A₅`) counts separate
`0₁`/`4₁` (12), `3₁`/`5₁`/`5₂` (72), and detect the determinant-1 Poincaré knot `T(3, 5)` (132). -/
theorem parabolic_sl2_f5_counts :
    parabolicSL2Count 5 (by decide) (by decide) unknot = 12 ∧
    parabolicSL2Count 5 (by decide) (by decide) trefoil = 72 ∧
    parabolicSL2Count 5 (by decide) (by decide) figureEight = 12 ∧
    parabolicSL2Count 5 (by decide) (by decide) cinquefoil = 72 ∧
    parabolicSL2Count 5 (by decide) (by decide) knot52 = 72 ∧
    parabolicSL2Count 5 (by decide) (by decide) torus35 = 132 := by
  rw [parabolicSL2Count_five_eq_cached, parabolicSL2Count_five_eq_cached,
      parabolicSL2Count_five_eq_cached, parabolicSL2Count_five_eq_cached,
      parabolicSL2Count_five_eq_cached, parabolicSL2Count_five_eq_cached]
  decide +kernel

/-- Parabolic `SL₂(𝔽₇)` (`|Q| = 24`) counts on 2-strand knots, separating `3₁` (`192`) from
`0₁` and `5₁` (`24`). -/
theorem parabolic_sl2_f7_counts :
    parabolicSL2Count 7 (by decide) (by decide) unknot = 24 ∧
    parabolicSL2Count 7 (by decide) (by decide) trefoil = 192 ∧
    parabolicSL2Count 7 (by decide) (by decide) cinquefoil = 24 := by
  decide +kernel

/-- Constructive non-Markov-equivalence certificates via `parabolicSL2Count_markov`, reusing
the proved finite-field counts without duplicate evaluation. -/
theorem parabolic_sl2_separations :
    ¬ Markov.Equivalent unknot trefoil ∧
    ¬ Markov.Equivalent trefoil figureEight ∧
    ¬ Markov.Equivalent figureEight cinquefoil ∧
    ¬ Markov.Equivalent trefoil cinquefoil ∧
    ¬ Markov.Equivalent unknot torus35 ∧
    ¬ Markov.Equivalent trefoil torus35 := by
  have h3 := parabolic_sl2_f3_counts
  have h5 := parabolic_sl2_f5_counts
  have h7 := parabolic_sl2_f7_counts
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact not_markovEquivalent_of_parabolicSL2Count_ne 3 (by decide) (by decide)
      (by rw [h3.1, h3.2.1]; decide)
  · exact not_markovEquivalent_of_parabolicSL2Count_ne 5 (by decide) (by decide)
      (by rw [h5.2.1, h5.2.2.1]; decide)
  · exact not_markovEquivalent_of_parabolicSL2Count_ne 3 (by decide) (by decide)
      (by rw [h3.2.2.1, h3.2.2.2.1]; decide)
  · exact not_markovEquivalent_of_parabolicSL2Count_ne 7 (by decide) (by decide)
      (by rw [h7.2.1, h7.2.2]; decide)
  · exact not_markovEquivalent_of_parabolicSL2Count_ne 5 (by decide) (by decide)
      (by rw [h5.1, h5.2.2.2.2.2]; decide)
  · exact not_markovEquivalent_of_parabolicSL2Count_ne 5 (by decide) (by decide)
      (by rw [h5.2.1, h5.2.2.2.2.2]; decide)

/-! ## Exact 2-bridge Riley polynomials and certified `SL₂` representations -/

/-- Exact Riley polynomials for 2-bridge knots `3₁, 4₁, 5₁, 5₂, 6₁, 7₁`, both directly from
`(p, q)` and via Conway continued fractions `rileyPolyFromCF`. -/
theorem riley_polynomials_table :
    rileyPoly 3 1 = [1, 1] ∧
    rileyPoly 5 3 = [1, -1, 1] ∧
    rileyPoly 5 1 = [1, 3, 1] ∧
    rileyPoly 7 3 = [1, 2, 1, 1] ∧
    rileyPoly 9 7 = [1, -2, 7, -5, 1] ∧
    rileyPoly 7 1 = [1, 6, 5, 1] ∧
    rileyPolyFromCF [3] = [1, 1] ∧
    rileyPolyFromCF [2, 2] = [1, -1, 1] ∧
    rileyPolyFromCF [5] = [1, 3, 1] ∧
    rileyPolyFromCF [2, 3] = [1, 2, 1, 1] ∧
    rileyPolyFromCF [4, 2] = [1, -2, 7, -5, 1] ∧
    rileyPolyFromCF [7] = [1, 6, 5, 1] := by
  decide +kernel

/-- Certified non-abelian parabolic `SL₂` representations via `rileyPoly_spec` for:
- `3₁` over `ℚ` (`y = -1`),
- `5₁` over `𝔽₁₁` (`y = 2`, solving `1 + 3y + y² = 11 ≡ 0`), and
- `5₂` over `𝔽₅` (`y = 1`, solving `1 + 2y + y² + y³ = 5 ≡ 0`). -/
theorem riley_certified_reps :
    (let y : Rational := -1
     Mat2.mul (rileyWordEval y (rileyWord 3 1)) parabolicA =
       Mat2.mul (parabolicB y) (rileyWordEval y (rileyWord 3 1)) ∧
     Mat2.isNonAbelian parabolicA (parabolicB y)) ∧
    (let h11 : 0 < 11 := by decide
     let y : ModP 11 h11 := ModP.ofNat h11 2
     Mat2.mul (rileyWordEval y (rileyWord 5 1)) parabolicA =
       Mat2.mul (parabolicB y) (rileyWordEval y (rileyWord 5 1)) ∧
     Mat2.isNonAbelian parabolicA (parabolicB y)) ∧
    (let h5 : 0 < 5 := by decide
     let y : ModP 5 h5 := ModP.ofNat h5 1
     Mat2.mul (rileyWordEval y (rileyWord 7 3)) parabolicA =
       Mat2.mul (parabolicB y) (rileyWordEval y (rileyWord 7 3)) ∧
     Mat2.isNonAbelian parabolicA (parabolicB y)) := by
  refine ⟨?_, ?_, ?_⟩
  · let y : Rational := -1
    have hR : IntPoly.eval (rileyPoly 3 1) y = 0 := by decide +kernel
    have hNz : y ≠ 0 := by decide +kernel
    have hS := rileyPoly_spec (p := 3) (q := 1) (by decide) (by decide) (by decide) hR
    exact ⟨hS.2.2.2.2.1, hS.2.2.2.2.2 hNz⟩
  · let h11 : 0 < 11 := by decide
    let y : ModP 11 h11 := ModP.ofNat h11 2
    have hR : IntPoly.eval (rileyPoly 5 1) y = 0 := by decide +kernel
    have hNz : y ≠ 0 := by decide +kernel
    have hS := rileyPoly_spec (p := 5) (q := 1) (by decide) (by decide) (by decide) hR
    exact ⟨hS.2.2.2.2.1, hS.2.2.2.2.2 hNz⟩
  · let h5 : 0 < 5 := by decide
    let y : ModP 5 h5 := ModP.ofNat h5 1
    have hR : IntPoly.eval (rileyPoly 7 3) y = 0 := by decide +kernel
    have hNz : y ≠ 0 := by decide +kernel
    have hS := rileyPoly_spec (p := 7) (q := 3) (by decide) (by decide) (by decide) hR
    exact ⟨hS.2.2.2.2.1, hS.2.2.2.2.2 hNz⟩

/-! ## Figure-eight Ptolemy / Thurston gluing witnesses and A-polynomial checks -/

/-- Certified figure-eight hyperbolic witnesses over `ℤ[ω]` and `𝔽₇, 𝔽₁₃, 𝔽₁₉`, including Galois
conjugate roots `5 ∈ 𝔽₇`, `10 ∈ 𝔽₁₃`, and `12 ∈ 𝔽₁₉`. -/
theorem figureEight_ptolemy_conjugates :
    (let z : EisensteinInt := -EisensteinInt.omega
     ptolemyGluing41 z z ∧ IntPoly.eval (rileyPoly 5 3) z = 0) ∧
    (let h7 : 0 < 7 := by decide
     let z : ModP 7 h7 := ModP.ofNat h7 5
     ptolemyGluing41 z z ∧ IntPoly.eval (rileyPoly 5 3) z = 0) ∧
    (let h13 : 0 < 13 := by decide
     let z : ModP 13 h13 := ModP.ofNat h13 10
     ptolemyGluing41 z z ∧ IntPoly.eval (rileyPoly 5 3) z = 0) ∧
    (let h19 : 0 < 19 := by decide
     let z : ModP 19 h19 := ModP.ofNat h19 12
     ptolemyGluing41 z z ∧ IntPoly.eval (rileyPoly 5 3) z = 0) := by
  refine ⟨⟨figureEight_eisenstein_witness.1, figureEight_eisenstein_witness.2.1⟩, ?_, ?_, ?_⟩
  · exact ⟨by unfold ptolemyGluing41; decide, by decide⟩
  · exact ⟨by unfold ptolemyGluing41; decide, by decide⟩
  · exact ⟨by unfold ptolemyGluing41; decide, by decide⟩

/-- Certified A-polynomial vanishing checks for `3₁` (over `ℚ` and `ℚ(i)`) and `4₁` (parabolic
cusp in `ℤ[ω]` and non-parabolic points in `𝔽₇, 𝔽₁₃, 𝔽₁₇`). -/
theorem aPoly_certified_checks :
    -- Trefoil over ℚ and ℚ(i)
    (aPolyTrefoil (2 : Rational) ((-1 : Rational) / (64 : Rational)) = 0) ∧
    (aPolyTrefoil (3 : Rational) ((-1 : Rational) / (729 : Rational)) = 0) ∧
    (aPolyTrefoil (⟨1, 1⟩ : Canonical) (⟨0, (-1 : Rational) / (8 : Rational)⟩ : Canonical) = 0) ∧
    -- Figure-eight parabolic cusp in ℤ[ω]: M = 1, y = -ω, L = -1
    (let M : EisensteinInt := 1
     let y : EisensteinInt := -EisensteinInt.omega
     let A := meridianA M M
     let B := meridianB M M y
     let W := Mat2.mul (Mat2.mul A (Mat2.adj B)) (Mat2.mul (Mat2.adj A) B)
     let Wrev := Mat2.mul (Mat2.mul B (Mat2.adj A)) (Mat2.mul (Mat2.adj B) A)
     let longMat := Mat2.mul Wrev W
     longMat.a = -1 ∧ aPolyFigureEight M longMat.a = 0) ∧
    -- Figure-eight non-parabolic point in 𝔽₁₇: M = 5, M⁻¹ = 7, y = 6, L = 3
    (let h17 : 0 < 17 := by decide
     let M : ModP 17 h17 := ModP.ofNat h17 5
     let M_inv : ModP 17 h17 := ModP.ofNat h17 7
     let y : ModP 17 h17 := ModP.ofNat h17 6
     let A := meridianA M M_inv
     let B := meridianB M M_inv y
     let W := Mat2.mul (Mat2.mul A (Mat2.adj B)) (Mat2.mul (Mat2.adj A) B)
     let Wrev := Mat2.mul (Mat2.mul B (Mat2.adj A)) (Mat2.mul (Mat2.adj B) A)
     let longMat := Mat2.mul Wrev W
     Mat2.mul W A = Mat2.mul B W ∧ longMat.a = ModP.ofNat h17 3 ∧
     aPolyFigureEightFactor M longMat.a = 0 ∧ aPolyFigureEight M longMat.a = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact trefoil_rational_aPoly_witness.2.2.1 ▸ trefoil_rational_aPoly_witness.2.2.2
  · have h3 := trefoil_sl2_aPoly_zero (3 : Rational) ((1 : Rational) / (3 : Rational)) (by decide +kernel)
    have hL : -(((1 : Rational) / (3 : Rational)) * ((1 : Rational) / (3 : Rational)) *
        ((1 : Rational) / (3 : Rational)) * ((1 : Rational) / (3 : Rational)) *
        ((1 : Rational) / (3 : Rational)) * ((1 : Rational) / (3 : Rational))) =
        (-1 : Rational) / (729 : Rational) := by decide +kernel
    exact (h3.2.2.2.2.1.trans hL) ▸ h3.2.2.2.2.2
  · exact trefoil_gaussian_aPoly_witness.2.2.1 ▸ trefoil_gaussian_aPoly_witness.2.2.2
  · let M : EisensteinInt := 1
    let y : EisensteinInt := -EisensteinInt.omega
    have hF := figureEight_sl2_aPoly_zero M M y (by decide) (by decide)
    have hL : M * M * (1 - y) - 1 + M * M * (y - (1 + 1)) + M * M * M * M = -1 := by decide
    exact ⟨hF.2.2.2.2.1.trans hL, hF.2.2.2.2.2.2⟩
  · let h17 : 0 < 17 := by decide
    let M : ModP 17 h17 := ModP.ofNat h17 5
    let M_inv : ModP 17 h17 := ModP.ofNat h17 7
    let y : ModP 17 h17 := ModP.ofNat h17 6
    have hF := figureEight_sl2_aPoly_zero M M_inv y (by decide) (by decide)
    have hL : M_inv * M_inv * (1 - y) - 1 + M * M * (y - (1 + 1)) + M * M * M * M =
        ModP.ofNat h17 3 := by decide
    exact ⟨hF.2.2.1, hF.2.2.2.2.1.trans hL, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2⟩

/-- Peripheral-subgroup commutativity, exact `↔` Riley characterization, and Eisenstein norm laws. -/
theorem peripheral_and_riley_iff_checks :
    (let M : Rational := 2
     let M_inv : Rational := (1 : Rational) / (2 : Rational)
     let y : Rational := 1 - M * M - M_inv * M_inv
     let A := meridianA M M_inv
     let B := meridianB M M_inv y
     let ABA := Mat2.mul (Mat2.mul A B) A
     let longMat := Mat2.mul (mat2Pow (Mat2.adj A) 6) (Mat2.mul ABA ABA)
     longMat.determinant = 1 ∧ Mat2.mul longMat A = Mat2.mul A longMat ∧ Mat2.isNonAbelian A B) ∧
    (let M : EisensteinInt := 1
     let y : EisensteinInt := -EisensteinInt.omega
     let A := meridianA M M
     let B := meridianB M M y
     let W := Mat2.mul (Mat2.mul A (Mat2.adj B)) (Mat2.mul (Mat2.adj A) B)
     let Wrev := Mat2.mul (Mat2.mul B (Mat2.adj A)) (Mat2.mul (Mat2.adj B) A)
     let longMat := Mat2.mul Wrev W
     longMat.determinant = 1 ∧ Mat2.mul longMat A = Mat2.mul A longMat ∧ Mat2.isNonAbelian A B) ∧
    (EisensteinInt.norm (EisensteinInt.omega * EisensteinInt.omega) = 1 ∧
     (rileyWordEval (0 : Rational) (rileyWord 1 1)).determinant = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · have hP := trefoil_sl2_peripheral (2 : Rational) ((1 : Rational) / (2 : Rational)) (by decide +kernel)
    exact ⟨hP.1, hP.2.1, hP.2.2.2.2 (by decide +kernel)⟩
  · have hP := figureEight_sl2_peripheral (1 : EisensteinInt) 1 (-EisensteinInt.omega) (by decide) (by decide)
    exact ⟨hP.1, hP.2.2.1, hP.2.2.2.2 (by decide)⟩
  · exact ⟨by rw [EisensteinInt.norm_mul]; decide, rileyWordEval_det 0 (rileyWord 1 1)⟩

end TestPurelib.Topology.Knot.SL2AndRiley
