module

import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Vector.Basic
import Purelib.Examples.Topology.Chern.MultiBand
import Purelib.Examples.Topology.Chern.QiWuZhang
import Purelib.LinearAlgebra.Gaussian.Norm
import Purelib.LinearAlgebra.Matrix.Determinant.Laplace
import Purelib.LinearAlgebra.Matrix.Hermitian
import Purelib.LinearAlgebra.Matrix.Multiplication
import Purelib.Topology.Chern
import Purelib.Tactic.QuotientFreeOmega

/-!
# Purely rational Combes–Thomas decay and Cayley bulk–boundary regressions

Imports only the transcendental-free public facade `Purelib.Topology.Chern` (zero imports from
`Purelib.Topology.Chern.Analytic`, `Purelib.CCL`, or `exp`/`log`/`sin`/`cos`/`pi`) and verifies:
- purely rational Combes–Thomas resolvent decay (`combesThomas_resolvent_decay`,
  `combesThomas_resolvent_decay_uniform`), Roberts projection decay (`approxProj_geometric_decay`,
  `robertsStep1_approxProj_decay_uniform`), and computable rational strip width
  (`combesThomasStripWidth_tail_le`),
- transcendental-free rational Cayley unitarity (`rationalCayley_mul_plusI`,
  `rationalCayley_unitary_left`, `rationalCayley_unitary_right`, `rationalCayley_det_unit_circle`)
  on QWZ and the coupled 4-band strip Hamiltonian,
- exact unit-circle evaluation of `rationalSuspensionSymbol` at a non-axis rational point
  `(3/5, 4/5) ∈ S¹_ℚ`, and
- end-to-end execution of `multiband_chern_eq_edgeSpectralFlow` and
  `rationalBulkBoundary_strip_cayley_unitary` through `Purelib.Topology.Chern`.
-/

namespace TestPurelib.Topology.Chern.RationalBulkBoundary

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_zero sumFin_congr sumFin_mul_left sumFin_ite_eq)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)
open Purelib.Examples.Topology.Chern.MultiBand
open Purelib.Examples.Topology.Chern.QiWuZhang
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Gaussian.Norm (vector matrix)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace (scalarDeterminant)
open Purelib.LinearAlgebra.Matrix.Hermitian (adjoint)
open Purelib.LinearAlgebra.Matrix.Multiplication
  (mul scaleIdentity scaleIdentity_apply matrixVector matrixVector_apply matrixVector_scaleIdentity)
open Purelib.Topology.Chern.BlochSymbol
open Purelib.Topology.Chern.BulkBoundary.CayleySuspension
open Purelib.Topology.Chern.BulkBoundary.HalfPlaneFlow
open Purelib.Topology.Chern.BulkBoundary.RationalCombesThomas
open Purelib.Topology.Chern.BulkBoundary.StripModel
open Purelib.Topology.Chern.Prepare
open Purelib.Topology.Chern.TorusGrid

/-! ## 1. Purely rational Combes–Thomas resolvent decay and strip width -/

private theorem diagTwo_band :
    IsBlockBanded 4 2 0 (scaleIdentity (⟨2, 0⟩ : Canonical) : SquareMatrix Canonical (4 * 2)) := by
  intro i j hFar
  rw [scaleIdentity_apply]
  have hNe : i ≠ j := by
    intro hEq
    subst hEq
    have hSub : ((siteOf i).val : Int) - ((siteOf i).val : Int) = 0 := by omega0
    rw [hSub] at hFar
    exact Nat.not_lt_zero 0 hFar
  rw [ite_eq_right hNe]

private theorem diagTwo_gap :
    ∀ v : Vec Canonical (4 * 2),
      (4 : Rational) * vector v ≤
        vector (matrixVector (scaleIdentity (⟨2, 0⟩ : Canonical) : SquareMatrix Canonical (4 * 2)) v) := by
  intro v
  have hEq : vector (matrixVector (scaleIdentity (⟨2, 0⟩ : Canonical) : SquareMatrix Canonical (4 * 2)) v) =
      4 * vector v := by
    unfold vector
    rw [← sumFin_mul_left]
    apply sumFin_congr
    intro i
    rw [matrixVector_scaleIdentity, vectorOfFn_apply, Purelib.Data.Gaussian.Norm.Basic.normSq_mul]
    have h2 : normSq (⟨2, 0⟩ : Canonical) = 4 := by decide +kernel
    rw [h2]
  rw [hEq]

private theorem diagTwo_inv :
    mul (scaleIdentity (⟨2, 0⟩ : Canonical) : SquareMatrix Canonical (4 * 2))
      (scaleIdentity (⟨1 / 2, 0⟩ : Canonical)) = scaleIdentity 1 := by
  apply Purelib.LinearAlgebra.Matrix.matrix_ext
  intro i j
  rw [Purelib.LinearAlgebra.Matrix.Multiplication.mul_apply, scaleIdentity_apply]
  have hSum : sumFin
      (fun k : Fin (4 * 2) => scaleIdentity (⟨2, 0⟩ : Canonical) i k *
        scaleIdentity (⟨1 / 2, 0⟩ : Canonical) k j) =
      sumFin
        (fun k : Fin (4 * 2) => if k = i then (⟨2, 0⟩ : Canonical) *
          scaleIdentity (⟨1 / 2, 0⟩ : Canonical) k j else 0) := by
    apply sumFin_congr
    intro k
    rw [scaleIdentity_apply]
    by_cases hk : k = i
    · rw [ite_eq_left hk.symm, ite_eq_left hk]
    · rw [ite_eq_right (fun h => hk h.symm), ite_eq_right hk, zero_mul]
  rw [hSum, sumFin_ite_eq i, scaleIdentity_apply]
  by_cases hij : i = j
  · rw [ite_eq_left hij, ite_eq_left hij]; decide +kernel
  · rw [ite_eq_right hij, ite_eq_right hij, mul_zero]

/-- Purely rational Combes–Thomas decay executed on a 4-site 2-band gapped banded operator
`A = 2 I` (`R = 0`, squared gap `g = 4`, exact inverse `S = (1/2) I`), certifying
`1 < combesThomasAlpha`, off-diagonal decay `r^{2 |x - y|}`, and `approxProj_geometric_decay`. -/
theorem combesThomas_resolvent_and_proj_decay :
    let A : SquareMatrix Canonical (4 * 2) := scaleIdentity ⟨2, 0⟩
    let S : SquareMatrix Canonical (4 * 2) := scaleIdentity ⟨1 / 2, 0⟩
    let α := combesThomasAlpha 4 2 0 4 (matrix A)
    1 < α ∧
    normSq (S (blockIdx 2 ⟨0, by decide⟩ ⟨0, by decide⟩)
      (blockIdx 2 ⟨3, by decide⟩ ⟨1, by decide⟩)) ≤
      (4 / 4) * (α⁻¹) ^ (2 * natDist 0 3) ∧
    normSq (approxProjMat S (blockIdx 2 ⟨0, by decide⟩ ⟨0, by decide⟩)
      (blockIdx 2 ⟨3, by decide⟩ ⟨1, by decide⟩)) ≤
      ((1 + 4 / 4) / 2) * (α⁻¹) ^ (2 * natDist 0 3) := by
  intro A S α
  have ⟨hαGt1, hWPos, hWNeg, hDec⟩ :=
    combesThomas_resolvent_decay (by decide +kernel : (0 : Rational) < 4)
      diagTwo_band diagTwo_gap diagTwo_inv
  refine ⟨hαGt1, hDec ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩, ?_⟩
  exact approxProj_geometric_decay hαGt1.le hWPos hWNeg
    ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩

/-- Purely rational Combes–Thomas strip width tail guarantee at `α = 2`, `R = 1`, `C = 2`, `ε = 1/4`,
and tight `ratNatCeil` verification (`ratNatCeil (1000 / 999) = 2`). -/
theorem combesThomas_stripWidth_check :
    let L := combesThomasStripWidth 2 1 2 (1 / 4)
    2 * ((2⁻¹ : Rational) ^ 2) ^ (L / 2) / (1 - (2⁻¹ : Rational) ^ 2) ≤ 1 / 4 ∧
    ratNatCeil (1000 / 999) = 2 :=
  ⟨combesThomasStripWidth_tail_le (α := 2) (C := 2) (ε := 1 / 4)
    (by decide +kernel) (by decide +kernel) 1 _ (Nat.le_refl _),
   by decide +kernel⟩

/-- **Uniform-in-`L` Combes–Thomas decay and direct Roberts 1-step projection decay:**
executes `combesThomas_resolvent_decay_uniform` and `robertsStep1_approxProj_decay_uniform` on
`A = 2 I` (`R = 0`, block norm `B = 8`, squared gap `g = 4`), confirming that the decay weight
`α = combesThomasAlphaUniform 0 2 4 8 > 1` is **strictly independent of strip width `L`**. -/
theorem uniform_combesThomas_and_robertsStep1_decay :
    let A : SquareMatrix Canonical (4 * 2) := scaleIdentity ⟨2, 0⟩
    let S : SquareMatrix Canonical (4 * 2) := scaleIdentity ⟨1 / 2, 0⟩
    let α := combesThomasAlphaUniform 0 2 4 8
    1 < α ∧
    normSq (S (blockIdx 2 ⟨0, by decide⟩ ⟨0, by decide⟩)
      (blockIdx 2 ⟨3, by decide⟩ ⟨1, by decide⟩)) ≤
      (4 / 4) * (α⁻¹) ^ (2 * natDist 0 3) ∧
    (∃ B1 : Rational,
      normSq (approxProjMat (robertsStepMat A S)
        (blockIdx 2 ⟨0, by decide⟩ ⟨0, by decide⟩)
        (blockIdx 2 ⟨3, by decide⟩ ⟨1, by decide⟩)) ≤
        ((1 + B1) / 2) * (α⁻¹) ^ (2 * natDist 0 3)) := by
  intro A S α
  have hBlock : HasBlockNormBound 4 2 8 A := by
    intro x y
    dsimp only [A]
    by_cases hxy : x = y
    · subst hxy
      have hDiag : sumFin (fun a : Fin 2 =>
            sumFin (fun b : Fin 2 =>
              normSq (scaleIdentity (⟨2, 0⟩ : Canonical) (blockIdx 2 x a) (blockIdx 2 x b)))) = 8 := by
        have hEq : ∀ a b : Fin 2,
            normSq (scaleIdentity (⟨2, 0⟩ : Canonical) (blockIdx 2 x a) (blockIdx 2 x b)) =
              if a = b then (4 : Rational) else 0 := by
          intro a b
          rw [scaleIdentity_apply]
          by_cases hab : a = b
          · subst hab; rw [ite_eq_left rfl, ite_eq_left rfl]; decide +kernel
          · have hNe : blockIdx 2 x a ≠ blockIdx 2 x b := by
              intro hEq
              have hVal : (blockIdx 2 x a).val = (blockIdx 2 x b).val := congrArg Fin.val hEq
              change x.val * 2 + a.val = x.val * 2 + b.val at hVal
              exact hab (Fin.ext (by omega0))
            rw [ite_eq_right hNe, ite_eq_right hab]; decide +kernel
        rw [sumFin_congr (fun a => sumFin_congr (hEq a))]
        decide +kernel
      rw [hDiag]
    · have hOff : sumFin (fun a : Fin 2 =>
            sumFin (fun b : Fin 2 =>
              normSq (scaleIdentity (⟨2, 0⟩ : Canonical) (blockIdx 2 x a) (blockIdx 2 y b)))) = 0 := by
        have hEq : ∀ a b : Fin 2,
            normSq (scaleIdentity (⟨2, 0⟩ : Canonical) (blockIdx 2 x a) (blockIdx 2 y b)) = 0 := by
          intro a b
          rw [scaleIdentity_apply]
          have hNe : blockIdx 2 x a ≠ blockIdx 2 y b := by
            intro hEq
            have hSite := congrArg siteOf hEq
            rw [siteOf_blockIdx (by decide : 0 < 2) x a, siteOf_blockIdx (by decide : 0 < 2) y b] at hSite
            exact hxy hSite
          rw [ite_eq_right hNe]; decide +kernel
        rw [sumFin_congr (fun a => (sumFin_congr (hEq a)).trans sumFin_zero), sumFin_zero]
      rw [hOff]; decide +kernel
  have ⟨hαGt1, _, _, hDec⟩ :=
    combesThomas_resolvent_decay_uniform (by decide +kernel : (0 : Rational) < 4)
      (by decide +kernel : (0 : Rational) ≤ 8) diagTwo_band hBlock diagTwo_gap diagTwo_inv
  have ⟨_, hRob⟩ :=
    robertsStep1_approxProj_decay_uniform (by decide +kernel : (0 : Rational) < 4)
      (by decide +kernel : (0 : Rational) ≤ 8) diagTwo_band hBlock diagTwo_gap diagTwo_inv
  refine ⟨hαGt1, hDec ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩,
    ⟨_, hRob ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩⟩⟩

/-- Hopping ranges, bandedness, and exact `sliceMatrixLaurent_eval` on the genuinely
non-block-diagonal coupled 4-band model (`coupledSymbol`). -/
theorem coupled_strip_banded_and_slice_eval :
    hoppingRange (qwzSymbol 1) = 1 ∧
    hoppingRange (coupledSymbol 1 3 (1 / 2) false) = 1 ∧
    stripMatrix (coupledSymbol 1 3 (1 / 2) false) 4 ⟨0, 1⟩
      (blockIdx 4 ⟨0, by decide⟩ ⟨0, by decide⟩)
      (blockIdx 4 ⟨2, by decide⟩ ⟨3, by decide⟩) = 0 ∧
    (sliceMatrixLaurent (coupledSymbol 1 3 (1 / 2) false) ⟨0, 1⟩).eval ⟨0, -1⟩ =
      (coupledSymbol 1 3 (1 / 2) false).eval ⟨0, -1⟩ ⟨0, 1⟩ :=
  ⟨by decide +kernel, by decide +kernel,
   stripMatrix_banded (coupledSymbol 1 3 (1 / 2) false) 4 ⟨0, 1⟩
     ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide),
   sliceMatrixLaurent_eval (coupledSymbol 1 3 (1 / 2) false) (by decide +kernel) ⟨0, 1⟩⟩

/-! ## 2. Transcendental-free rational Cayley unitary and direct matrix-Laurent suspension -/

private theorem qwz_hopSym (m : Rational) : HopSymmetry (qwzSymbol m) :=
  hopSymmetry_ofHermitianPairs (massMatrix m) (massMatrix_isHermitian m) [(1, 0, hopX), (0, 1, hopY)]

private theorem coupled_hopSym (m₁ m₂ lam : Rational) (shift2 : Bool) :
    HopSymmetry (coupledSymbol m₁ m₂ lam shift2) :=
  hopSymmetry_ofHermitianPairs (coupledConst m₁ m₂ lam) (coupledConst_isHermitian m₁ m₂ lam) _

/-- Exact transcendental-free rational Cayley unitarity (`U* U = I`, `U U* = I`, `normSq(det U) = 1`)
on the genuinely non-block-diagonal coupled 4-band strip Hamiltonian
`stripMatrix (coupledSymbol 1 3 (1/2) false) 2 i`. -/
theorem coupled_strip_rationalCayley_unitary :
    let H := stripMatrix (coupledSymbol 1 3 (1 / 2) false) 2 ⟨0, 1⟩
    let hH := stripMatrix_isHermitian (coupled_hopSym 1 3 (1 / 2) false) 2 (by decide +kernel)
    let U := rationalCayley H hH
    mul U (shiftedPlusI H) = shiftedMinusI H ∧
    mul (adjoint U) U = scaleIdentity 1 ∧
    mul U (adjoint U) = scaleIdentity 1 ∧
    normSq (scalarDeterminant (2 * 4) U) = 1 :=
  ⟨rationalCayley_mul_plusI _ _, rationalCayley_unitary_left _ _,
   rationalCayley_unitary_right _ _, rationalCayley_det_unit_circle _ _⟩

/-- Exact unit-circle evaluation of `rationalSuspensionSymbol` at the non-axis rational
unit-circle point `(3/5, 4/5) ∈ S¹_ℚ`. -/
theorem rationalSuspension_pythagorean_eval :
    let A := massMatrix 1
    let B := massMatrix (-1)
    let z : Canonical := ⟨3 / 5, 4 / 5⟩
    (rationalSuspensionSymbol A B).eval z 0 0 = ⟨-3 / 5, 4 / 5⟩ := by
  dsimp only
  have hUnit : normSq (⟨3 / 5, 4 / 5⟩ : Canonical) = 1 := by decide +kernel
  rw [rationalSuspension_eval_unit (massMatrix 1) (massMatrix (-1)) hUnit 0 0]
  decide +kernel

/-! ## 3. End-to-end bulk–boundary theorem via `Purelib.Topology.Chern` -/

private def qwzEdgeSpinor : Vec Canonical 2 :=
  vectorOfFn fun i => if i.val = 0 then (1 : Canonical) else ⟨0, 1⟩

private def qwzSingleSitePsi : Nat → Vec Canonical 2
  | 0 => qwzEdgeSpinor
  | _ + 1 => vecZero 2

private theorem fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (a : Fin 2) : P a := by
  rcases a with ⟨v, hv⟩
  cases v with
  | zero => exact h0
  | succ v' =>
      cases v' with
      | zero => exact h1
      | succ v'' => exact False.elim (by omega0)

private theorem matrixVector_vecZero {n : Nat} (M : SquareMatrix Canonical n) :
    matrixVector M (vecZero n) = vecZero n := by
  apply vector_ext
  intro i
  rw [matrixVector_apply, vecZero_apply]
  exact (sumFin_congr fun j => by rw [vecZero_apply]; exact mul_zero _).trans sumFin_zero

private theorem vecScale_vecZero_local {n : Nat} (c : Canonical) :
    vecScale c (vecZero n) = vecZero n := by
  apply vector_ext
  intro i
  rw [vecScale_apply, vecZero_apply]
  exact mul_zero c

private theorem halfPlaneAction_eq_zero_of_all_zero {n : Nat} (H : Symbol n) (z₂ : Canonical)
    (ψ : Nat → Vec Canonical n) (x : Nat)
    (hZero : ∀ t ∈ H.terms, 0 ≤ (x : Int) + t.exp1 → ψ ((x : Int) + t.exp1).toNat = vecZero n) :
    halfPlaneAction H z₂ ψ x = vecZero n := by
  have aux : ∀ (ts : List (Term n)),
      (∀ t ∈ ts, 0 ≤ (x : Int) + t.exp1 → ψ ((x : Int) + t.exp1).toNat = vecZero n) →
      halfPlaneActionTerms ts z₂ ψ x = vecZero n := by
    intro ts hts
    induction ts with
    | nil => rfl
    | cons t rest ih =>
        have hTail := ih (fun t' ht' => hts t' (List.mem_cons_of_mem t ht'))
        change (if 0 ≤ (x : Int) + t.exp1 then
            vecAdd (vecScale (unitPow z₂ t.exp2) (matrixVector t.coeff (ψ ((x : Int) + t.exp1).toNat)))
              (halfPlaneActionTerms rest z₂ ψ x)
          else halfPlaneActionTerms rest z₂ ψ x) = vecZero n
        by_cases h : 0 ≤ (x : Int) + t.exp1
        · rw [ite_eq_left h, hTail, hts t List.mem_cons_self h, matrixVector_vecZero,
            vecScale_vecZero_local, vecAdd_zero]
        · rw [ite_eq_right h, hTail]
  exact aux H.terms hZero

private def qwzPlusOneZeroMode : HalfPlaneZeroMode (qwzSymbol 1) (-1) where
  psi := qwzSingleSitePsi
  decayRate := 0
  decayNonneg := by decide +kernel
  decayLtOne := by decide +kernel
  ampBound := 2
  ampNonneg := by decide +kernel
  nontrivial := by decide +kernel
  decay x := by
    cases x with
    | zero => decide +kernel
    | succ k =>
        change vector (vecZero 2) ≤ 2 * (0 : Rational) ^ (k + 1)
        have hL : vector (vecZero 2) = 0 := by decide +kernel
        have hP : (0 : Rational) ^ (k + 1) = 0 := by
          change (0 : Rational) ^ k * 0 = 0
          exact mul_zero _
        rw [hL, hP]
        have hR : (2 : Rational) * 0 = 0 := by decide +kernel
        rw [hR]
  zeroMode x := by
    cases x with
    | zero =>
        apply vector_ext
        exact fin2_cases (by decide +kernel) (by decide +kernel)
    | succ k =>
        cases k with
        | zero =>
            apply vector_ext
            exact fin2_cases (by decide +kernel) (by decide +kernel)
        | succ m =>
            apply halfPlaneAction_eq_zero_of_all_zero
            intro t ht _
            have hRange : t.exp1.natAbs ≤ 1 := hoppingRange_ge (qwzSymbol 1) ht
            have hGe1 : 1 ≤ ((m + 2 : Nat) : Int) + t.exp1 := by
              cases hE : t.exp1 with
              | ofNat d =>
                  change (1 : Int) ≤ ((m + 2 : Nat) : Int) + (d : Int); omega0
              | negSucc d =>
                  rw [hE] at hRange
                  change d + 1 ≤ 1 at hRange
                  omega0
            cases hIdx : ((m + 2 : Nat) : Int) + t.exp1 with
            | negSucc d => rw [hIdx] at hGe1; exact False.elim (by omega0)
            | ofNat d =>
                rw [hIdx] at hGe1
                change (1 : Int) ≤ (d : Int) at hGe1
                cases d with
                | zero => exact False.elim (by omega0)
                | succ _ => rfl

private def qwzPlusOneCrossing : EdgeCrossing (qwzSymbol 1) where
  z₂ := -1
  onCircle := by decide +kernel
  chirality := 1
  chirality_unit := Or.inl rfl
  multiplicity := 1
  mult_pos := by decide
  mode := qwzPlusOneZeroMode

private def qwzPlusOneSplit : StripEdgeSplit (qwzSymbol 1) 4 where
  halfPlane := ⟨[qwzPlusOneCrossing]⟩
  tolerance := 1 / 2
  tolerance_pos := by decide +kernel
  width_certified c hc := by
    cases hc with
    | head => exact ⟨by decide +kernel, by decide +kernel⟩
    | tail _ h => cases h
  rightEdgeFlow := -1
  closed_strip_zero := by decide +kernel

/-- End-to-end rational bulk–boundary theorem (`multiband_chern_eq_edgeSpectralFlow`)
and rational Cayley strip unitarity (`rationalBulkBoundary_strip_cayley_unitary`), proved with
zero transcendental imports. -/
theorem rational_flagship_bulkBoundary :
    (match qwzOutcome1 with
      | .certified cert =>
          ∃ rCert : RationalBulkBoundaryCert (qwzSymbol 1) grid4 1 4,
            rCert.bulk = cert ∧
            rCert.bulk.chernNumber = leftEdgeSpectralFlow rCert.stripSplit ∧
            leftEdgeSpectralFlow rCert.stripSplit = halfPlaneEdgeFlow rCert.stripSplit.halfPlane ∧
            let U := rationalCayley (stripMatrix (qwzSymbol 1) 4 ⟨0, 1⟩)
              (stripMatrix_isHermitian rCert.hopSym 4 (by decide +kernel))
            mul (adjoint U) U = scaleIdentity 1 ∧
            normSq (scalarDeterminant (4 * 2) U) = 1
      | _ => False) := by
  cases hOut : qwzOutcome1 with
  | certified cert =>
      dsimp only
      have hChern : cert.chernNumber = 1 := by
        have hEq := qwz_chern_one
        rw [hOut] at hEq
        exact of_decide_eq_true hEq
      let rCert : RationalBulkBoundaryCert (qwzSymbol 1) grid4 1 4 :=
        { hopSym := qwz_hopSym 1
          bulk := cert
          stripSplit := qwzPlusOneSplit
          bulk_eq_leftEdge := hChern }
      have ⟨h1, h2⟩ := multiband_chern_eq_edgeSpectralFlow rCert
      have ⟨hUL, _, hDet⟩ :=
        rationalBulkBoundary_strip_cayley_unitary rCert (z₂ := ⟨0, 1⟩) (by decide +kernel)
      exact ⟨rCert, rfl, h1, h2, hUL, hDet⟩
  | invalid _ =>
      have hEq := qwz_chern_one
      rw [hOut] at hEq
      exact False.elim ((by decide : false ≠ true) hEq)
  | inconclusive _ =>
      have hEq := qwz_chern_one
      rw [hOut] at hEq
      exact False.elim ((by decide : false ≠ true) hEq)

/-- Left-half dominance on the width-4 QWZ strip and exact interior zero-mode agreement, plus
4-band direct-sum half-plane edge flow additivity (`C = +2`). -/
theorem qwz_strip_left_dominated_and_directSum_flow :
    rightHalfNormSq (truncateStrip 4 qwzPlusOneZeroMode.psi) <
      leftHalfNormSq (truncateStrip 4 qwzPlusOneZeroMode.psi) ∧
    siteSlice (matrixVector (stripMatrix (qwzSymbol 1) 4 (-1))
      (truncateStrip 4 qwzPlusOneZeroMode.psi)) ⟨0, by decide⟩ = vecZero 2 ∧
    halfPlaneEdgeFlow (directSumInventory qwzPlusOneSplit.halfPlane qwzPlusOneSplit.halfPlane) = 2 := by
  refine ⟨stripEdgeSplit_modes_left_dominated qwzPlusOneSplit (c := qwzPlusOneCrossing) List.mem_cons_self,
    (halfPlaneZeroMode_strip_properties qwzPlusOneZeroMode 4).2 ⟨0, by decide⟩ (by decide +kernel), ?_⟩
  rw [halfPlaneEdgeFlow_directSum]
  decide +kernel

end TestPurelib.Topology.Chern.RationalBulkBoundary
