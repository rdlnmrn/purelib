module

import Purelib.LinearAlgebra.SpectralFlow.Branches
import Purelib.Tactic.QuotientFreeOmega
import Purelib.System.IO

/-! Regression tests for purely algebraic Hermitian spectral inequalities:
ordered eigenvalue cuts, Weyl monotonicity and sum inequalities, Cauchy interlacing,
and Courant–Fischer variational bounds on concrete Hermitian matrices. -/

namespace TestPurelib.LinearAlgebra.SpectralFlow.SpectralInequalities

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn)
open Purelib.LinearAlgebra.Matrix.Arithmetic (add)
open Purelib.LinearAlgebra.Matrix.Hermitian (IsHermitian leadingPrincipal leadingPrincipal_hermitian)
open Purelib.LinearAlgebra.SpectralFlow.Branches
open Purelib.RootIsolation.Sturm

local instance (priority := high) : BEq Ordering :=
  ⟨fun a b => match a, b with | .lt, .lt | .eq, .eq | .gt, .gt => true | _, _ => false⟩

private def assertCheck (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL [SpectralInequalities/{label}]")

/-- Real symmetric `3 × 3` tridiagonal matrix `[[2, -1, 0], [-1, 2, -1], [0, -1, 2]]`
with exact eigenvalues `2 - √2, 2, 2 + √2`. -/
private def matA : SquareMatrix Canonical 3 :=
  matrixOfFn fun i j =>
    if i.val == j.val then ⟨2, 0⟩
    else if i.val + 1 == j.val || j.val + 1 == i.val then ⟨-1, 0⟩
    else 0

private theorem matA_herm : IsHermitian matA := by
  intro ⟨iv, hi⟩ ⟨jv, hj⟩
  match iv, jv with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => decide +kernel +revert
  | _ + 3, _ | _, _ + 3 => omega0

/-- Positive semidefinite diagonal perturbation `diag(1, 2, 3)`. -/
private def matB : SquareMatrix Canonical 3 :=
  matrixOfFn fun i j =>
    if i.val == j.val then ⟨(i.val + 1 : Rational), 0⟩ else 0

private theorem matB_herm : IsHermitian matB := by
  intro ⟨iv, hi⟩ ⟨jv, hj⟩
  match iv, jv with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => decide +kernel +revert
  | _ + 3, _ | _, _ + 3 => omega0

/-- Compile-time anchors for Weyl monotonicity, Weyl sum inequalities, Cauchy interlacing,
and Courant–Fischer variational characterizations. -/
private theorem compile_time_anchors : True := by
  have hAB : IsHermitian (add matA matB) := isHermitian_add matA_herm matB_herm
  have _ := @weyl_monotonicity 3 matA (add matA matB) matA_herm hAB
  have _ := @weyl_monotonicity_strict 3 matA (add matA matB) matA_herm hAB
  have _ := @eigenvalueCuts_shift_lt 3 matA matA_herm
  have _ := @weyl_sum_ge 3 matA matB matA_herm matB_herm
  have _ := @weyl_sum_le 3 matA matB matA_herm matB_herm
  have _ := @le_of_isIsometry 3 2
  have _ := @cauchy_interlacing 3 2 matA matA_herm
  have _ := @cauchy_interlacing_one_step 3 matA matA_herm
  have _ := @cauchy_interlacing_leadingPrincipal 3 2 matA matA_herm (by decide)
  have _ := @courantFischer_lt_iff 3 matA matA_herm
  have _ := @courantFischer_ge_iff 3 matA matA_herm
  have _ := @rayleigh_ge_iff_min_eigenvalue_ge 3 (by decide) matA matA_herm
  have _ := @rayleigh_le_iff_max_eigenvalue_le 3 (by decide) matA matA_herm
  have _ := @rayleigh_gt_iff_min_eigenvalue_gt 3 (by decide) matA matA_herm
  have _ := @rayleigh_lt_iff_max_eigenvalue_lt 3 (by decide) matA matA_herm
  trivial

/-- Executable regression suite exercising concrete eigenvalue cuts, interlacing, and Weyl ordering. -/
public def check : IO Unit := do
  -- Eigenvalues of matA are 2 - √2 ≈ 0.586, 2, 2 + √2 ≈ 3.414
  let lamA0 := eigenvalueCuts matA matA_herm ⟨0, by decide⟩
  let lamA1 := eigenvalueCuts matA matA_herm ⟨1, by decide⟩
  let lamA2 := eigenvalueCuts matA matA_herm ⟨2, by decide⟩
  assertCheck "λ_0(A) > 1/2" (lamA0.compareRat (1 / 2) == .gt)
  assertCheck "λ_0(A) < 1" (lamA0.compareRat 1 == .lt)
  assertCheck "λ_1(A) = 2" (lamA1.compareRat 2 == .eq)
  assertCheck "λ_2(A) > 3" (lamA2.compareRat 3 == .gt)
  assertCheck "λ_2(A) < 4" (lamA2.compareRat 4 == .lt)
  -- Leading 2×2 principal submatrix of matA has eigenvalues 1 and 3:
  -- check strict interlacing λ_0(A) < 1 = μ_0 < 2 = λ_1(A) < 3 = μ_1 < λ_2(A)
  let subA := leadingPrincipal matA 2 (by decide)
  let hSubA := leadingPrincipal_hermitian matA_herm (by decide)
  let mu0 := eigenvalueCuts subA hSubA ⟨0, by decide⟩
  let mu1 := eigenvalueCuts subA hSubA ⟨1, by decide⟩
  assertCheck "μ_0 = 1" (mu0.compareRat 1 == .eq)
  assertCheck "μ_1 = 3" (mu1.compareRat 3 == .eq)
  assertCheck "interlacing λ_0(A) < μ_0" (Cut.compare lamA0 mu0 == .lt)
  assertCheck "interlacing μ_0 < λ_1(A)" (Cut.compare mu0 lamA1 == .lt)
  assertCheck "interlacing λ_1(A) < μ_1" (Cut.compare lamA1 mu1 == .lt)
  assertCheck "interlacing μ_1 < λ_2(A)" (Cut.compare mu1 lamA2 == .lt)
  -- Weyl monotonicity: A + B has strictly larger eigenvalues than A (since B = diag(1, 2, 3) ≥ I)
  let hAB : IsHermitian (add matA matB) := isHermitian_add matA_herm matB_herm
  for k in [⟨0, by decide⟩, ⟨1, by decide⟩, (⟨2, by decide⟩ : Fin 3)] do
    let lkA := eigenvalueCuts matA matA_herm k
    let lkAB := eigenvalueCuts (add matA matB) hAB k
    assertCheck s!"Weyl λ_{k.val}(A) < λ_{k.val}(A+B)" (Cut.compare lkA lkAB == .lt)
  Purelib.System.IO.println "PASS [SpectralInequalities]: eigenvalue cuts, Cauchy interlacing, Weyl monotonicity"

end TestPurelib.LinearAlgebra.SpectralFlow.SpectralInequalities
