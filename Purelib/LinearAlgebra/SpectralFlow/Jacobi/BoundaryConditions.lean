module

public import Purelib.LinearAlgebra.SpectralFlow.Maslov.Algebraic.SturmLiouville
public import Purelib.LinearAlgebra.SpectralFlow.Branches.Interlacing
import Purelib.LinearAlgebra.SpectralFlow.Branches.Weyl
import Purelib.LinearAlgebra.SpectralFlow.Maslov.Algebraic.ScalarAtlas
import Purelib.LinearAlgebra.Matrix.Hermitian.QuadraticForm.Diagonal
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! Arbitrary separated and coupled symplectic boundary conditions for discrete Sturm–Liouville /
Jacobi operators: general separated `(u0, u1)` relative Maslov index, diagonal and Robin/Neumann
monotonicity, and periodic / antiperiodic / Floquet coupled interlacing and Weyl bounds. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Jacobi

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order.Arithmetic
open Gaussian.Basic (Canonical conj)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_add sumFin_ite_eq sumFin_zero)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply)
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Symplectic (ScalarShear LagrangianFrame)
open Purelib.LinearAlgebra.SpectralFlow.Algebra
open Purelib.LinearAlgebra.SpectralFlow.Maslov
open Purelib.LinearAlgebra.SpectralFlow.Branches
open Purelib.RootIsolation.Sturm.Cut

/-! ## 1. Arbitrary separated symplectic boundary conditions `(u0, u1)` -/

/-- Exact 1D Lagrangian frame for any nonzero rational boundary vector `u = (x, y)`. -/
def scalarLagrangianFrame (u : Rational × Rational) (nz : u.1 ≠ 0 ∨ u.2 ≠ 0) : LagrangianFrame 1 :=
  let p := (ScalarShear.upper 0).piece u nz 0
  p.frameAt p.start ⟨le_rfl, p.ordered.le⟩

/-- Spatial Maslov atlas for a finite Jacobi operator at energy `E` starting from an arbitrary
nonzero separated left boundary Lagrangian `u0`. -/
def sturmLiouvilleAtlasBC {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational)
    (energy : Rational) (u0 : Rational × Rational) (nz0 : u0.1 ≠ 0 ∨ u0.2 ≠ 0) :
    SymplecticAtlas 1 :=
  let seq := Maslov.Jacobi.spatialSteps energy (Maslov.Jacobi.siteData b c)
  scalarAtlas u0 nz0 0 seq.1 seq.2

/-- Doubled relative spatial Maslov index between arbitrary separated left boundary condition `u0`
and right boundary condition `u1` at rational energy `energy`. -/
def sturmLiouvilleMaslovBCTwice {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational)
    (energy : Rational)
    (u0 : Rational × Rational) (nz0 : u0.1 ≠ 0 ∨ u0.2 ≠ 0)
    (u1 : Rational × Rational) (nz1 : u1.1 ≠ 0 ∨ u1.2 ≠ 0) : Int :=
  atlasMaslovTotalTwiceRel (sturmLiouvilleAtlasBC b c energy u0 nz0) (scalarLagrangianFrame u1 nz1)

/-- Changing the right boundary condition from `u1` to `u2` changes the doubled relative Maslov index
by the exact endpoint Kashiwara–Wall difference. -/
theorem sturmLiouvilleMaslovBCTwice_change_right {n : Nat} (b : Fin n → Rational)
    (c : Fin (n - 1) → Rational) (energy : Rational)
    (u0 : Rational × Rational) (nz0 : u0.1 ≠ 0 ∨ u0.2 ≠ 0)
    (u1 : Rational × Rational) (nz1 : u1.1 ≠ 0 ∨ u1.2 ≠ 0)
    (u2 : Rational × Rational) (nz2 : u2.1 ≠ 0 ∨ u2.2 ≠ 0) :
    let atlas := sturmLiouvilleAtlasBC b c energy u0 nz0
    sturmLiouvilleMaslovBCTwice b c energy u0 nz0 u1 nz1 -
      sturmLiouvilleMaslovBCTwice b c energy u0 nz0 u2 nz2 =
      kashiwaraIndex (scalarLagrangianFrame u1 nz1) (scalarLagrangianFrame u2 nz2) atlas.path.stopFrame -
      kashiwaraIndex (scalarLagrangianFrame u1 nz1) (scalarLagrangianFrame u2 nz2) atlas.path.startFrame :=
  atlasMaslovTotalTwiceRel_change (sturmLiouvilleAtlasBC b c energy u0 nz0)
    (scalarLagrangianFrame u1 nz1) (scalarLagrangianFrame u2 nz2)

private theorem scalarLagrangianFrame_vertical :
    scalarLagrangianFrame (0, 1) (.inr (by decide)) = LagrangianFrame.vertical 1 := by
  let p := (ScalarShear.upper 0).piece (0, 1) (.inr (by decide)) 0
  have hB := p.frameAt_blocks p.start ⟨le_rfl, p.ordered.le⟩
  have hS := (ScalarShear.upper 0).piece_start (0, 1) (.inr (by decide)) 0
  apply LagrangianFrame.eq_of_blocks
  · exact hB.1.trans (hS.1.trans ScalarShear.vertical_coordinates.1.symm)
  · exact hB.2.trans (hS.2.trans ScalarShear.vertical_coordinates.2.symm)

/-- Against the vertical (Dirichlet) right boundary condition `(0, 1)`, the doubled relative Maslov index
starting from any nonzero left boundary condition `u0` equals the exact doubled node variation of
the propagated transfer solution `u0.1 :: propagatedValues energy u0 (siteData b c)`. -/
theorem sturmLiouvilleMaslovBCTwice_vertical_eq_variation {n : Nat} (b : Fin n → Rational)
    (c : Fin (n - 1) → Rational) (hc : ∀ k, c k ≠ 0) (energy : Rational)
    (u0 : Rational × Rational) (nz0 : u0.1 ≠ 0 ∨ u0.2 ≠ 0) :
    sturmLiouvilleMaslovBCTwice b c energy u0 nz0 (0, 1) (.inr (by decide)) =
      (Purelib.Data.Rat.Sign.Variation.variation2
        (u0.1 :: Maslov.Jacobi.propagatedValues energy u0 (Maslov.Jacobi.siteData b c)) : Int) := by
  unfold sturmLiouvilleMaslovBCTwice sturmLiouvilleAtlasBC
  rw [scalarLagrangianFrame_vertical]
  change atlasMaslovTotalTwice (scalarAtlas u0 nz0 0 _ _) = _
  rw [scalarAtlas_totalTwice]
  exact Maslov.Jacobi.spatialSteps_variation_from energy u0 (Maslov.Jacobi.siteData b c)
    (Maslov.Jacobi.siteData_negative b c hc)

/-! ## 2. Diagonal potential and Robin/Neumann boundary monotonicity -/

/-- **Diagonal potential monotonicity:** increasing the diagonal potential pointwise (`∀ i, b i ≤ b' i`)
increases the Jacobi matrix in the Loewner order and raises every ordered eigenvalue cut. -/
theorem jacobi_diagonal_mono {n : Nat} {b b' : Fin n → Rational} (c : Fin (n - 1) → Rational)
    (hb : ∀ i : Fin n, b i ≤ b' i) (k : Fin n) :
    CutLe (eigenvalueCuts (jacobiMatrix b c) (jacobiMatrix_hermitian b c) k)
      (eigenvalueCuts (jacobiMatrix b' c) (jacobiMatrix_hermitian b' c) k) := by
  apply weyl_monotonicity (jacobiMatrix_hermitian b c) (jacobiMatrix_hermitian b' c) _ k
  intro v
  let D := SquareMatrix.Arithmetic.add (jacobiMatrix b' c) (SquareMatrix.Arithmetic.neg (jacobiMatrix b c))
  have hDiag : IsDiagonal D := by
    intro i j hNe
    dsimp only [D]
    rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply]
    have hVal : i.val ≠ j.val := fun e => hNe (Fin.ext e)
    by_cases h1 : i.val + 1 = j.val
    · rw [(jacobiMatrix_edge _ c i j h1).1, (jacobiMatrix_edge _ c i j h1).1]
      apply Gaussian.Basic.ext <;> (change _ + -_ = 0; ring1)
    · by_cases h2 : j.val + 1 = i.val
      · rw [(jacobiMatrix_edge _ c j i h2).2, (jacobiMatrix_edge _ c j i h2).2]
        apply Gaussian.Basic.ext <;> (change _ + -_ = 0; ring1)
      · have hFar : i.val + 1 < j.val ∨ j.val + 1 < i.val := by omega0
        rw [jacobiMatrix_sparse _ c i j hFar, jacobiMatrix_sparse _ c i j hFar]
        apply Gaussian.Basic.ext <;> (change (0 : Rational) + -0 = 0; ring1)
  have hReal : ∀ i : Fin n, (D i i).im = 0 := fun i => by
    dsimp only [D]
    rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
      jacobiMatrix_diagonal, jacobiMatrix_diagonal]
    change (0 : Rational) + -0 = 0; ring1
  have hNonneg : ∀ i : Fin n, 0 ≤ (D i i).re := fun i => by
    dsimp only [D]
    rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
      jacobiMatrix_diagonal, jacobiMatrix_diagonal]
    change 0 ≤ b' i + -b i
    exact (sub_nonneg_direct (hb i)).trans_eq (by ring1)
  exact quadraticForm_diagonal_nonneg hDiag hReal hNonneg v

/-- Boundary-modified Jacobi diagonal incorporating left Robin parameter `γL` at site `0` and
right Robin parameter `γR` at site `n - 1` (Neumann BCs correspond to `γL = c_0`, `γR = c_{n-2}`). -/
@[expose] def robinDiagonal {n : Nat} (b : Fin n → Rational) (γL γR : Rational) (i : Fin n) : Rational :=
  b i + (if i.val = 0 then γL else 0) + (if i.val + 1 = n then γR else 0)

/-- Finite Jacobi matrix with separated Robin boundary parameters `(γL, γR)`. -/
@[expose] def robinJacobiMatrix {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational)
    (γL γR : Rational) : SquareMatrix Canonical n :=
  jacobiMatrix (robinDiagonal b γL γR) c

/-- **Robin boundary monotonicity:** increasing either Robin boundary parameter `γL ≤ γL'` or
`γR ≤ γR'` increases the operator in the Loewner order and hence raises every ordered eigenvalue cut. -/
theorem robin_eigenvalue_mono {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational)
    {γL γL' γR γR' : Rational} (hL : γL ≤ γL') (hR : γR ≤ γR') (k : Fin n) :
    CutLe (eigenvalueCuts (robinJacobiMatrix b c γL γR) (jacobiMatrix_hermitian _ c) k)
      (eigenvalueCuts (robinJacobiMatrix b c γL' γR') (jacobiMatrix_hermitian _ c) k) := by
  apply jacobi_diagonal_mono c _ k
  intro i
  unfold robinDiagonal
  have h1 : (if i.val = 0 then γL else 0) ≤ if i.val = 0 then γL' else 0 := by
    by_cases h0 : i.val = 0
    · rw [ite_eq_left h0, ite_eq_left h0]; exact hL
    · rw [ite_eq_right h0, ite_eq_right h0]
  have h2 : (if i.val + 1 = n then γR else 0) ≤ if i.val + 1 = n then γR' else 0 := by
    by_cases hn : i.val + 1 = n
    · rw [ite_eq_left hn, ite_eq_left hn]; exact hR
    · rw [ite_eq_right hn, ite_eq_right hn]
  exact add_le_add_direct (add_le_add_direct (le_refl (b i)) h1) h2

/-! ## 3. Coupled, periodic, antiperiodic, and Floquet Jacobi boundary conditions -/

/-- Corner coupling perturbation matrix with `corner` at `(0, n - 1)` and `conj corner` at `(n - 1, 0)`
for `n ≥ 2` (covers periodic `corner = ⟨c_per, 0⟩`, antiperiodic `corner = ⟨-c_per, 0⟩`,
and Floquet Gaussian phase couplings `corner = ⟨a, b⟩`). -/
def cornerCouplingMatrix {n : Nat} (_hn : 2 ≤ n) (corner : Canonical) : SquareMatrix Canonical n :=
  matrixOfFn fun i j =>
    if i.val = 0 ∧ j.val + 1 = n then corner
    else if i.val + 1 = n ∧ j.val = 0 then conj corner
    else 0

/-- The corner coupling matrix is Hermitian for any Gaussian coupling `corner`. -/
theorem cornerCouplingMatrix_hermitian {n : Nat} (hn : 2 ≤ n) (corner : Canonical) :
    IsHermitian (cornerCouplingMatrix hn corner) := by
  intro i j
  unfold cornerCouplingMatrix
  rw [matrixOfFn_apply, matrixOfFn_apply]
  by_cases h1 : i.val = 0 ∧ j.val + 1 = n
  · have h2 : ¬ (j.val = 0 ∧ i.val + 1 = n) := by omega0
    rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left ⟨h1.2, h1.1⟩, Gaussian.Basic.conj_conj]
  · by_cases h2 : i.val + 1 = n ∧ j.val = 0
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left ⟨h2.2, h2.1⟩]
    · have h1' : ¬ (j.val = 0 ∧ i.val + 1 = n) := fun h => h2 ⟨h.2, h.1⟩
      have h2' : ¬ (j.val + 1 = n ∧ i.val = 0) := fun h => h1 ⟨h.2, h.1⟩
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1', ite_eq_right h2', Gaussian.Basic.conj_zero]

/-- Exact squared Frobenius norm of the corner coupling matrix: `‖E_corner‖_F² = 2 |corner|²`. -/
theorem cornerCouplingMatrix_norm {n : Nat} (hn : 2 ≤ n) (corner : Canonical) :
    Purelib.LinearAlgebra.Gaussian.Norm.matrix (cornerCouplingMatrix hn corner) =
      2 * Gaussian.Norm.Basic.normSq corner := by
  unfold Purelib.LinearAlgebra.Gaussian.Norm.matrix Purelib.LinearAlgebra.Gaussian.Norm.vector
  let i0 : Fin n := ⟨0, by omega0⟩
  let iLast : Fin n := ⟨n - 1, by omega0⟩
  have hRow0 : sumFin (fun j : Fin n => Gaussian.Norm.Basic.normSq (cornerCouplingMatrix hn corner i0 j)) =
      Gaussian.Norm.Basic.normSq corner := by
    calc
      _ = sumFin (fun j : Fin n => if j = iLast then Gaussian.Norm.Basic.normSq corner else 0) := by
        apply sumFin_congr; intro j
        unfold cornerCouplingMatrix; rw [matrixOfFn_apply]
        by_cases hj : j = iLast
        · subst hj
          have h1 : i0.val = 0 ∧ iLast.val + 1 = n := ⟨rfl, by dsimp only [iLast]; omega0⟩
          rw [ite_eq_left h1, ite_eq_left rfl]
        · have h1 : ¬ (i0.val = 0 ∧ j.val + 1 = n) := fun h => hj (Fin.ext (by dsimp only [iLast]; omega0))
          have h2 : ¬ (i0.val + 1 = n ∧ j.val = 0) := by dsimp only [i0]; omega0
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hj]; rfl
      _ = _ := sumFin_ite_eq iLast _
  have hRowLast : sumFin (fun j : Fin n => Gaussian.Norm.Basic.normSq (cornerCouplingMatrix hn corner iLast j)) =
      Gaussian.Norm.Basic.normSq corner := by
    calc
      _ = sumFin (fun j : Fin n => if j = i0 then Gaussian.Norm.Basic.normSq corner else 0) := by
        apply sumFin_congr; intro j
        unfold cornerCouplingMatrix; rw [matrixOfFn_apply]
        by_cases hj : j = i0
        · subst hj
          have h1 : ¬ (iLast.val = 0 ∧ i0.val + 1 = n) := by dsimp only [iLast]; omega0
          have h2 : iLast.val + 1 = n ∧ i0.val = 0 := ⟨by dsimp only [iLast]; omega0, rfl⟩
          rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left rfl, Gaussian.Norm.Basic.normSq_conj]
        · have h1 : ¬ (iLast.val = 0 ∧ j.val + 1 = n) := by dsimp only [iLast]; omega0
          have h2 : ¬ (iLast.val + 1 = n ∧ j.val = 0) := fun h => hj (Fin.ext (by dsimp only [i0]; exact h.2))
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hj]; rfl
      _ = _ := sumFin_ite_eq i0 _
  have hSplit : ∀ i : Fin n,
      sumFin (fun j : Fin n => Gaussian.Norm.Basic.normSq (cornerCouplingMatrix hn corner i j)) =
      (if i = i0 then Gaussian.Norm.Basic.normSq corner else 0) +
      (if i = iLast then Gaussian.Norm.Basic.normSq corner else 0) := by
    intro i
    by_cases h0 : i = i0
    · subst h0
      have hNe : i0 ≠ iLast := fun e => by have v := congrArg Fin.val e; dsimp only [i0, iLast] at v; omega0
      rw [ite_eq_left rfl, ite_eq_right hNe, add_zero, hRow0]
    · by_cases hL : i = iLast
      · subst hL; rw [ite_eq_right h0, ite_eq_left rfl, zero_add, hRowLast]
      · rw [ite_eq_right h0, ite_eq_right hL, add_zero]
        exact (sumFin_congr (right := fun _ => 0) fun j => by
          unfold cornerCouplingMatrix; rw [matrixOfFn_apply]
          have h1 : ¬ (i.val = 0 ∧ j.val + 1 = n) := fun h => h0 (Fin.ext h.1)
          have h2 : ¬ (i.val + 1 = n ∧ j.val = 0) := fun h => hL (Fin.ext (by dsimp only [iLast]; omega0))
          rw [ite_eq_right h1, ite_eq_right h2]; rfl).trans sumFin_zero
  rw [sumFin_congr hSplit, sumFin_add, sumFin_ite_eq i0 _, sumFin_ite_eq iLast _]
  ring1

/-- Coupled / periodic / antiperiodic / Floquet Jacobi operator:
`J_coupled(corner) = jacobiMatrix b c + cornerCouplingMatrix hn corner`. -/
def jacobiCoupledMatrix {n : Nat} (hn : 2 ≤ n) (b : Fin n → Rational) (c : Fin (n - 1) → Rational)
    (corner : Canonical) : SquareMatrix Canonical n :=
  SquareMatrix.Arithmetic.add (jacobiMatrix b c) (cornerCouplingMatrix hn corner)

/-- Every coupled / periodic / antiperiodic / Floquet Jacobi operator is Hermitian. -/
theorem jacobiCoupledMatrix_hermitian {n : Nat} (hn : 2 ≤ n) (b : Fin n → Rational)
    (c : Fin (n - 1) → Rational) (corner : Canonical) :
    IsHermitian (jacobiCoupledMatrix hn b c corner) :=
  isHermitian_add (jacobiMatrix_hermitian b c) (cornerCouplingMatrix_hermitian hn corner)

/-- The `(n - 1) × (n - 1)` leading principal minor of `jacobiCoupledMatrix` is completely independent
of the corner coupling `corner` and equals `leadingPrincipal (jacobiMatrix b c) (n - 1)`. -/
theorem leadingPrincipal_jacobiCoupledMatrix {n : Nat} (hn : 2 ≤ n) (b : Fin n → Rational)
    (c : Fin (n - 1) → Rational) (corner : Canonical) :
    leadingPrincipal (jacobiCoupledMatrix hn b c corner) (n - 1) (Nat.sub_le n 1) =
      leadingPrincipal (jacobiMatrix b c) (n - 1) (Nat.sub_le n 1) := by
  apply SquareMatrix.matrix_ext
  intro i j
  unfold leadingPrincipal jacobiCoupledMatrix cornerCouplingMatrix
  rw [matrixOfFn_apply, matrixOfFn_apply, SquareMatrix.Arithmetic.add_apply, matrixOfFn_apply]
  have hiLt : (Fin.castLE (Nat.sub_le n 1) i).val + 1 ≠ n := by have := i.isLt; change i.val + 1 ≠ n; omega0
  have hjLt : (Fin.castLE (Nat.sub_le n 1) j).val + 1 ≠ n := by have := j.isLt; change j.val + 1 ≠ n; omega0
  rw [ite_eq_right (fun h => hjLt h.2), ite_eq_right (fun h => hiLt h.1), add_zero]

/-- **Coupled–Dirichlet interlacing theorem (periodic, antiperiodic, and Floquet BCs):**
for ANY corner coupling `corner : Canonical`, the eigenvalues of `J_coupled(corner)` interlace
those of the `(n - 1) × (n - 1)` Dirichlet leading principal submatrix `J_{n-1}`:
`λ_k(J_coupled) ≤ λ_k(J_{n-1}) ≤ λ_{k+1}(J_coupled)` for every `k : Fin (n - 1)`. -/
theorem coupled_dirichlet_interlacing {n : Nat} (hn : 2 ≤ n) (b : Fin n → Rational)
    (c : Fin (n - 1) → Rational) (corner : Canonical) (k : Fin (n - 1)) :
    let JC := jacobiCoupledMatrix hn b c corner
    let hJC := jacobiCoupledMatrix_hermitian hn b c corner
    let JD' := leadingPrincipal (jacobiMatrix b c) (n - 1) (Nat.sub_le n 1)
    let hJD' := leadingPrincipal_hermitian (jacobiMatrix_hermitian b c) (Nat.sub_le n 1)
    CutLe (eigenvalueCuts JC hJC ⟨k.val, by have := k.isLt; omega0⟩) (eigenvalueCuts JD' hJD' k) ∧
    CutLe (eigenvalueCuts JD' hJD' k) (eigenvalueCuts JC hJC ⟨k.val + 1, by have := k.isLt; omega0⟩) := by
  let JC := jacobiCoupledMatrix hn b c corner
  let hJC := jacobiCoupledMatrix_hermitian hn b c corner
  have hInt := cauchy_interlacing_one_step hJC k
  have hSame := eigenvalueCuts_congr (leadingPrincipal_hermitian hJC (Nat.sub_le n 1))
    (leadingPrincipal_hermitian (jacobiMatrix_hermitian b c) (Nat.sub_le n 1))
    (leadingPrincipal_jacobiCoupledMatrix hn b c corner) k
  exact ⟨cutLe_trans hInt.1 (.inr hSame), cutLe_trans (.inr (sameCut_symm hSame)) hInt.2⟩

/-- **Coupled-to-Dirichlet Weyl perturbation bound:**
if `0 ≤ δ` and `2 * normSq corner ≤ δ ^ 2`, then every eigenvalue of `J_coupled(corner)` lies
within `±δ` of the corresponding Dirichlet eigenvalue `λ_k(jacobiMatrix b c)`. -/
theorem coupled_weyl_perturbation_bound {n : Nat} (hn : 2 ≤ n) (b : Fin n → Rational)
    (c : Fin (n - 1) → Rational) (corner : Canonical) {δ : Rational}
    (hδ : 0 ≤ δ) (hCorner : 2 * Gaussian.Norm.Basic.normSq corner ≤ δ ^ 2) (k : Fin n) :
    CutLe (eigenvalueCuts (shiftHermitian (jacobiMatrix b c) δ)
        (isHermitian_shiftHermitian (jacobiMatrix_hermitian b c) δ) k)
      (eigenvalueCuts (jacobiCoupledMatrix hn b c corner) (jacobiCoupledMatrix_hermitian hn b c corner) k) ∧
    CutLe (eigenvalueCuts (jacobiCoupledMatrix hn b c corner) (jacobiCoupledMatrix_hermitian hn b c corner) k)
      (eigenvalueCuts (shiftHermitian (jacobiMatrix b c) (-δ))
        (isHermitian_shiftHermitian (jacobiMatrix_hermitian b c) (-δ)) k) :=
  weyl_frobenius_bound (jacobiMatrix_hermitian b c) (cornerCouplingMatrix_hermitian hn corner)
    hδ ((cornerCouplingMatrix_norm hn corner).symm ▸ hCorner) k

end Purelib.LinearAlgebra.SpectralFlow.Jacobi

end
