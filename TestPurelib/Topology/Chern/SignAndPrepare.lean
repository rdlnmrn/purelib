module

import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.LinearAlgebra.Gaussian.Norm
import Purelib.LinearAlgebra.Matrix.Arithmetic
import Purelib.LinearAlgebra.Matrix.Basic
import Purelib.LinearAlgebra.Matrix.Hermitian
import Purelib.LinearAlgebra.Matrix.Hermitian.SignIteration.Channel
import Purelib.LinearAlgebra.Matrix.Multiplication
import Purelib.LinearAlgebra.Matrix.Rectangular
import Purelib.Tactic.Ring
import Purelib.Topology.Chern.BlochSymbol
import Purelib.Topology.Chern.Prepare
import Purelib.Topology.Chern.TorusGrid

/-!
# Regressions for Roberts sign iteration, Bloch gap certification, and frame preparation

Verifies quadratic contraction and certified Hermitian rounding in `SignIteration`, positive
certification / gap-closure witnesses / budget-exhaustion returns in `BlochSymbol.certifyGap`,
and `Prepare.prepareFromFrames`, `Prepare.prepare`, `GL_r(ℚ(i))` probe invariance, and
direct-sum additivity.
-/

namespace TestPurelib.Topology.Chern.SignAndPrepare

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg normSq_eq_canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Gaussian.Norm (vector matrix)
open Purelib.LinearAlgebra.Matrix (Rectangular matrixOfFn)
open Purelib.LinearAlgebra.Matrix.Arithmetic (add neg scale)
open Purelib.LinearAlgebra.Matrix.Hermitian (IsHermitian)
open Purelib.LinearAlgebra.Matrix.Hermitian.SignIteration
open Purelib.LinearAlgebra.Matrix.Multiplication (matrixVector matrixVector_apply)
open Purelib.Topology.Chern.BlochSymbol
open Purelib.Topology.Chern.Prepare
open Purelib.Topology.Chern.TorusGrid

/-! ## 1. Roberts rational matrix-sign iteration and certified Hermitian rounding -/

private def mat2 (a b c d : Canonical) : SquareMatrix Canonical 2 :=
  matrixOfFn fun i j =>
    match i.val, j.val with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | _, _ => d

/-- Concrete `2 × 2` Hermitian matrix `diag(2, -1)` with `‖v‖² ≤ ‖H v‖² ≤ 4 ‖v‖²`. -/
private def hTest : SquareMatrix Canonical 2 :=
  mat2 ⟨2, 0⟩ 0 0 ⟨-1, 0⟩

private theorem hTest_isHermitian : IsHermitian hTest := by
  unfold IsHermitian; decide

private theorem sumFin_two {α : Type} [CommRing α] (f : Fin 2 → α) :
    sumFin f = f 0 + f 1 := by
  rw [sumFin_succ, sumFin_succ]
  have h0 : sumFin (fun j : Fin 0 => f j.succ.succ) = 0 := rfl
  rw [h0, add_zero]; rfl

private theorem vector_two (v : Purelib.Data.Vector Canonical 2) :
    vector v = normSq (v 0) + normSq (v 1) := by
  unfold vector
  exact sumFin_two (fun i => normSq (v i))

private theorem hTest_action_formula (v : Purelib.Data.Vector Canonical 2) :
    vector (matrixVector hTest v) = 4 * normSq (v 0) + normSq (v 1) := by
  rw [vector_two]
  have h0 : matrixVector hTest v 0 = ⟨2, 0⟩ * v 0 := by
    rw [matrixVector_apply, sumFin_two]
    have ha : hTest 0 0 = ⟨2, 0⟩ := by decide +kernel
    have hb : hTest 0 1 = 0 := by decide +kernel
    rw [ha, hb]; ring0
  have h1 : matrixVector hTest v 1 = -v 1 := by
    rw [matrixVector_apply, sumFin_two]
    have ha : hTest 1 0 = 0 := by decide +kernel
    have hb : hTest 1 1 = -1 := by decide +kernel
    rw [ha, hb]; ring0
  rw [h0, h1, normSq_eq_canonical, normSq_eq_canonical, normSq_eq_canonical, normSq_eq_canonical]
  generalize v 0 = x
  generalize v 1 = y
  rcases x with ⟨xr, xi⟩
  rcases y with ⟨yr, yi⟩
  unfold Canonical.normSq
  change ((2 * xr - 0 * xi) * (2 * xr - 0 * xi) + (2 * xi + 0 * xr) * (2 * xi + 0 * xr)) +
      ((-yr) * (-yr) + (-yi) * (-yi)) =
    4 * (xr * xr + xi * xi) + (yr * yr + yi * yi)
  ring0

private theorem hTest_lower (v : Purelib.Data.Vector Canonical 2) :
    (1 : Rational) * vector v ≤ vector (matrixVector hTest v) := by
  rw [hTest_action_formula, vector_two]
  have h0 : 0 ≤ normSq (v 0) := normSq_nonneg _
  have hDiff : 4 * normSq (v 0) + normSq (v 1) - 1 * (normSq (v 0) + normSq (v 1)) =
      3 * normSq (v 0) := by ring0
  have hNn : 0 ≤ 3 * normSq (v 0) := mul_nonneg_direct (by decide +kernel) h0
  rw [← hDiff] at hNn
  have hAdd := add_le_add_right_direct hNn (1 * (normSq (v 0) + normSq (v 1)))
  have hL : (0 : Rational) + 1 * (normSq (v 0) + normSq (v 1)) =
      1 * (normSq (v 0) + normSq (v 1)) := by ring0
  have hR : 4 * normSq (v 0) + normSq (v 1) - 1 * (normSq (v 0) + normSq (v 1)) +
      1 * (normSq (v 0) + normSq (v 1)) = 4 * normSq (v 0) + normSq (v 1) := by ring0
  rw [hL, hR] at hAdd; exact hAdd

private theorem hTest_upper (v : Purelib.Data.Vector Canonical 2) :
    vector (matrixVector hTest v) ≤ (4 : Rational) * vector v := by
  rw [hTest_action_formula, vector_two]
  have h1 : 0 ≤ normSq (v 1) := normSq_nonneg _
  have hDiff : 4 * (normSq (v 0) + normSq (v 1)) - (4 * normSq (v 0) + normSq (v 1)) =
      3 * normSq (v 1) := by ring0
  have hNn : 0 ≤ 3 * normSq (v 1) := mul_nonneg_direct (by decide +kernel) h1
  rw [← hDiff] at hNn
  have hAdd := add_le_add_right_direct hNn (4 * normSq (v 0) + normSq (v 1))
  have hL : (0 : Rational) + (4 * normSq (v 0) + normSq (v 1)) =
      4 * normSq (v 0) + normSq (v 1) := by ring0
  have hR : 4 * (normSq (v 0) + normSq (v 1)) - (4 * normSq (v 0) + normSq (v 1)) +
      (4 * normSq (v 0) + normSq (v 1)) = 4 * (normSq (v 0) + normSq (v 1)) := by ring0
  rw [hL, hR] at hAdd; exact hAdd

private def iter0 : CertifiedIterate 2 :=
  iterate hTest hTest_isHermitian (c := 1) (d := 1) (m := 4)
    (by decide +kernel) (by decide +kernel) hTest_lower hTest_upper 0

private def iter1 : CertifiedIterate 2 := iter0.step

/-- Verify Roberts initial bound `a₀ = 3 / 4`, first contraction `a₁ = 9 / 112`,
and exact entries `S₁ = diag(5/4, -1)` → `S₂ = diag(41/40, -1)`. -/
example : iter0.errorBound = 3 / 4 := by decide +kernel
example : iter1.errorBound = 9 / 112 := by decide +kernel
example : iter0.matrix 0 0 = ⟨5 / 4, 0⟩ ∧ iter0.matrix 1 1 = ⟨-1, 0⟩ := by decide +kernel
example : iter1.matrix 0 0 = ⟨41 / 40, 0⟩ ∧ iter1.matrix 1 1 = ⟨-1, 0⟩ := by decide +kernel

/-- Two readings of the same projected entry follow its changing rational iterates. -/
example : (iter0.projectionSource 0 0).sample 0 = ⟨-1 / 8, 0⟩ ∧
    (iter0.projectionSource 0 0).sample 1 = ⟨-1 / 80, 0⟩ := by
  rw [iter0.projectionSource_sample, iter0.projectionSource_sample]
  decide +kernel

/-- The saved matrix supplies different projected readings before and after the next Roberts step. -/
example :
    let it := iter0.projectionIteration 0 0
    let first := it.atDepth 0
    let second := it.seek first 1 (Nat.zero_le 1)
    (it.process.ball first).center = ⟨-1 / 8, 0⟩ ∧ (it.process.ball second).center = ⟨-1 / 80, 0⟩ := by
  decide +kernel

/-- Verify low-height Hermitian rounding preserves Hermiticity and exact error bound. -/
example : IsHermitian (roundHermitian 10 (by decide) iter1.matrix) :=
  roundHermitian_isHermitian 10 (by decide) iter1.matrix

example :
    matrix (add (roundHermitian 10 (by decide) iter1.matrix) (neg iter1.matrix)) <
      1 / 1000 := by
  decide +kernel

/-! ## 2. Bloch symbol bulk-gap certification (certified, gapClosed, inconclusive) -/

private def sigmaX : SquareMatrix Canonical 2 := mat2 0 1 1 0
private def sigmaZ : SquareMatrix Canonical 2 := mat2 1 0 0 (-1)

/-- Gapped `(z₁, z₂)`-dependent 2-band symbol `H(z₁, z₂) = 4 σ_z + (1/32)(z₁ + z₁⁻¹) σ_x`. -/
private def symGapped : Symbol 2 :=
  Symbol.ofHermitianPairs (scale ⟨4, 0⟩ sigmaZ) (by unfold IsHermitian; decide)
    [(1, 0, scale ⟨1 / 32, 0⟩ sigmaX)]

/-- Verify `certifyGap` certifies a positive uniform gap for `symGapped` at depth 0. -/
example :
    (match certifyGap symGapped 0 with
    | .certified g _ _ => decide (0 < g)
    | _ => false) = true := by
  decide +kernel

/-- Gap-closed symbol `H(z₁, z₂) = (-1 + (z₁ + z₁⁻¹)/2) σ_z` vanishing at `z₁ = 1`. -/
private def symGapClosed : Symbol 2 :=
  Symbol.ofHermitianPairs (scale ⟨-1, 0⟩ sigmaZ) (by unfold IsHermitian; decide)
    [(1, 0, scale ⟨1 / 2, 0⟩ sigmaZ)]

/-- Verify `certifyGap` detects the exact rational gap closure at `z₁ = 1` (returning `.gapClosed`). -/
example :
    (match certifyGap symGapClosed 0 with
    | .gapClosed z₁ _ _ _ _ _ _ => decide (z₁ = 1)
    | _ => false) = true := by
  decide +kernel

/-- Narrowly gapped symbol `H(z₁, z₂) = (5/4 + (z₁ + z₁⁻¹)/2) σ_z`:
returns `.inconclusive` at budget `0`. -/
private def symNarrowGap : Symbol 2 :=
  Symbol.ofHermitianPairs (scale ⟨5 / 4, 0⟩ sigmaZ) (by unfold IsHermitian; decide)
    [(1, 0, scale ⟨1 / 2, 0⟩ sigmaZ)]

/-- Verify budget-exhaustion returns typed `.inconclusive 0 ...`. -/
example :
    (match certifyGap symNarrowGap 0 with
    | .inconclusive 0 (_ :: _) _ => true
    | _ => false) = true := by
  decide +kernel

/-! ## 3. `Prepare.prepare`, `prepareFromFrames`, probe invariance, and direct-sum additivity -/

private abbrev grid2 : Grid := ⟨2, 2, by decide, by decide⟩

private def mesh2 : TorusMesh grid2 where
  zX i := match i.val with | 0 => 1 | _ => -1
  zY j := match j.val with | 0 => 1 | _ => -1
  zX_unit := by decide
  zY_unit := by decide

private def probeE2 : Rectangular Canonical 2 1 :=
  Rectangular.ofFn fun i _ => match i.val with | 0 => 0 | _ => 1

/-- End-to-end `Prepare.prepare` on `symGapped` certifies `C = 0` via Roberts sign iteration. -/
example :
    (match certifyGap symGapped 0 with
    | .certified _ hg hU =>
        match prepare symGapped mesh2 (c := 4) (by decide +kernel) hg hU 0 (fun _ _ => probeE2) with
        | .certified cert => decide (cert.chernNumber = 0)
        | _ => false
    | _ => false) = true := by
  decide +kernel

/-- Degenerate zero frame is rejected with typed `.invalid (.degenerateGram ...)`. -/
example :
    (match prepareFromFrames (g := grid2) (n := 2) (r := 1)
        (fun _ _ => Rectangular.ofFn fun _ _ => 0) with
    | .invalid (.degenerateGram _ _) => true
    | _ => false) = true := by
  decide +kernel

/-- Verify `GL_1(ℚ(i))` non-unit gauge invariance and direct-sum additivity on certified frames. -/
private def flatFrames : Fin 2 → Fin 2 → Rectangular Canonical 2 1 :=
  fun _ _ => probeE2

private def gaugedFrames : Fin 2 → Fin 2 → Rectangular Canonical 2 1 :=
  fun i j =>
    let lam : Canonical := match i.val, j.val with
      | 0, 0 => ⟨-2, 0⟩
      | 0, 1 => ⟨1, 3⟩
      | 1, 0 => ⟨2, -1⟩
      | _, _ => ⟨-1, 4⟩
    Rectangular.mul (flatFrames i j) (matrixOfFn fun _ _ => lam)

example :
    (match prepareFromFrames (g := grid2) flatFrames,
           prepareFromFrames (g := grid2) gaugedFrames with
    | .certified c1, .certified c2 => decide (c2.chernNumber = c1.chernNumber ∧ c1.chernNumber = 0)
    | _, _ => false) = true := by
  decide +kernel

example :
    (match prepareFromFrames (g := grid2) flatFrames with
    | .certified c1 =>
        match prepareFromFrames (g := grid2)
            (fun i j => directSumFrame (c1.frames i j) (c1.frames i j)) with
        | .certified cSum => decide (cSum.chernNumber = c1.chernNumber + c1.chernNumber)
        | _ => false
    | _ => false) = true := by
  decide +kernel

end TestPurelib.Topology.Chern.SignAndPrepare
