module

import Purelib.LinearAlgebra.SpectralFlow.Jacobi
import Purelib.Tactic.QuotientFreeOmega
import Purelib.System.IO

/-! Regression tests for discrete Sturm–Liouville / Jacobi spectral and oscillation theory:
general-energy Maslov index, strict interlacing, simplicity, eigenvector sign-change oscillation,
Robin / periodic / antiperiodic boundary conditions, and block Jacobi operators. -/

namespace TestPurelib.LinearAlgebra.SpectralFlow.JacobiOscillation

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn)
open Purelib.LinearAlgebra.Matrix.Multiplication (scaleIdentity)
open Purelib.LinearAlgebra.Matrix.Hermitian (IsHermitian)
open Purelib.LinearAlgebra.SpectralFlow.Branches
open Purelib.LinearAlgebra.SpectralFlow.Maslov (jacobiMatrix jacobiMatrix_hermitian)
open Purelib.LinearAlgebra.SpectralFlow.Jacobi
open Purelib.RootIsolation.Sturm

local instance (priority := high) : BEq Int := ⟨fun a b => @decide _ (Int.decEq a b)⟩
local instance (priority := high) : BEq Ordering :=
  ⟨fun a b => match a, b with | .lt, .lt | .eq, .eq | .gt, .gt => true | _, _ => false⟩

private def assertCheck (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL [JacobiOscillation/{label}]")

/-- 4-site discrete Dirichlet Laplacian `b = 2, c = -1`.
Its four eigenvalues are `2 - 2 cos(kπ/5)` (`≈ 0.382, 1.382, 2.618, 3.618`). -/
private def lapB : Fin 4 → Rational := fun _ => 2
private def lapC : Fin 3 → Rational := fun _ => -1
private theorem lapC_neg : ∀ i : Fin 3, lapC i < 0 := fun _ => by change (-1 : Rational) < 0; decide
private theorem lapC_nz : ∀ i : Fin 3, lapC i ≠ 0 := fun _ => by change (-1 : Rational) ≠ 0; decide

/-- Concrete `2 × 2`-block (`d = 2, m = 2`) block Jacobi operator with diagonal blocks `2 I_2`
and coupling block `-I_2`. -/
private def blockLap : BlockJacobi 2 2 where
  diag := fun _ => scaleIdentity (n := 2) (⟨2, 0⟩ : Canonical)
  diag_herm := fun _ ⟨iv, hi⟩ ⟨jv, hj⟩ => by
    match iv, jv with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 => decide +kernel +revert
    | _ + 2, _ | _, _ + 2 => omega0
  off := fun _ => scaleIdentity (n := 2) (⟨-1, 0⟩ : Canonical)
  offInv := fun _ => scaleIdentity (n := 2) (⟨-1, 0⟩ : Canonical)
  off_mul_inv := fun _ => by
    apply Purelib.LinearAlgebra.Matrix.matrix_ext
    intro ⟨iv, hi⟩ ⟨jv, hj⟩
    match iv, jv with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 => decide +kernel +revert
    | _ + 2, _ | _, _ + 2 => omega0
  inv_mul_off := fun _ => by
    apply Purelib.LinearAlgebra.Matrix.matrix_ext
    intro ⟨iv, hi⟩ ⟨jv, hj⟩
    match iv, jv with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 => decide +kernel +revert
    | _ + 2, _ | _, _ + 2 => omega0

/-- Compile-time theorem anchors exercising the full Jacobi oscillation, BC, and block-Jacobi APIs. -/
private theorem compile_time_anchors : True := by
  have _ := @discrete_morse_maslov_at_energy 4 lapB lapC lapC_nz
  have _ := @jacobi_strict_interlacing 4 lapB lapC lapC_nz
  have _ := @jacobi_eigenvalues_simple 4 lapB lapC lapC_nz
  have _ := @jacobiEigenvector_equation.{0} 4 lapB lapC lapC_nz
  have _ := @sturm_oscillation_theorem 4 lapB lapC lapC_neg
  have _ := @robin_eigenvalue_mono 4 lapB lapC
  have _ := @coupled_dirichlet_interlacing 4 (by decide) lapB lapC
  have _ := @BlockJacobi.blockTransfer_symplectic
  have _ := @BlockJacobi.blockJacobi_cauchy_interlacing 2 2 blockLap
  have _ := @BlockJacobi.blockJacobi_interlacing_one_step 2 2 blockLap
  have _ := @BlockJacobi.blockJacobi_zeroInertia_le 2 2 blockLap
  trivial

/-- Executable regression suite exercising general-energy Maslov counts, Robin/periodic BCs,
and block-Jacobi multiplicity bounds. -/
public def check : IO Unit := do
  -- 1. Discrete Morse–Maslov index across all 4 eigenvalues of 4-site Laplacian:
  -- energies 0, 1, 2, 3, 4 lie strictly between the eigenvalues and give Maslov = 0, 1, 2, 3, 4
  let expected : List (String × Rational × Int) :=
    [("0", 0, 0), ("1", 1, 1), ("2", 2, 2), ("3", 3, 3), ("4", 4, 4)]
  for (lbl, e, m) in expected do
    let maslov := sturmLiouvilleMaslovTotalAt lapB lapC lapC_nz e
    let negIn := negInertiaAt (jacobiMatrix lapB lapC) (jacobiMatrix_hermitian lapB lapC) e
    assertCheck s!"Maslov(E={lbl}) = {m}" (maslov == m)
    assertCheck s!"negInertia(E={lbl}) = {m}" ((negIn : Int) == m)
  -- 2. Robin monotonicity: adding positive boundary potential alpha = 1, beta = 1 strictly raises λ_0
  let dir0 := eigenvalueCuts (jacobiMatrix lapB lapC) (jacobiMatrix_hermitian lapB lapC) ⟨0, by decide⟩
  let robMat := robinJacobiMatrix lapB lapC 1 1
  let rob0 := eigenvalueCuts robMat (jacobiMatrix_hermitian _ _) ⟨0, by decide⟩
  assertCheck "Robin potential raises λ_0" (Cut.compare dir0 rob0 == .lt)
  -- 3. Periodic coupling (w = -1): 4-site discrete ring Laplacian has eigenvalues 0, 2, 2, 4
  let perMat := jacobiCoupledMatrix (by decide : 2 ≤ 4) lapB lapC (⟨-1, 0⟩ : Canonical)
  let hPer := jacobiCoupledMatrix_hermitian (by decide : 2 ≤ 4) lapB lapC (⟨-1, 0⟩ : Canonical)
  let per0 := eigenvalueCuts perMat hPer ⟨0, by decide⟩
  let per1 := eigenvalueCuts perMat hPer ⟨1, by decide⟩
  let per2 := eigenvalueCuts perMat hPer ⟨2, by decide⟩
  let per3 := eigenvalueCuts perMat hPer ⟨3, by decide⟩
  assertCheck "periodic 4-ring λ_0 = 0" (per0.compareRat 0 == .eq)
  assertCheck "periodic 4-ring λ_1 = 2" (per1.compareRat 2 == .eq)
  assertCheck "periodic 4-ring λ_2 = 2" (per2.compareRat 2 == .eq)
  assertCheck "periodic 4-ring λ_3 = 4" (per3.compareRat 4 == .eq)
  -- 4. Block Jacobi (d = 2, m = 2): eigenvalues 1 (mult 2) and 3 (mult 2), matching zeroInertia ≤ d = 2
  let hBlk := blockLap.matrix_hermitian
  assertCheck "blockLap zeroInertia at 1 is 2" (zeroInertiaAt blockLap.matrix hBlk 1 == 2)
  assertCheck "blockLap zeroInertia at 3 is 2" (zeroInertiaAt blockLap.matrix hBlk 3 == 2)
  assertCheck "blockLap negInertia at 2 is 2" (negInertiaAt blockLap.matrix hBlk 2 == 2)
  Purelib.System.IO.println "PASS [JacobiOscillation]: Maslov(E), Robin, periodic 4-ring, block Jacobi"

end TestPurelib.LinearAlgebra.SpectralFlow.JacobiOscillation
