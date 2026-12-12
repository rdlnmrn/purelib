module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Algebra.Field.ExplicitField
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Sampling
public import Purelib.Curves.Hyperelliptic.Basic
public import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchPairs
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.BranchArea
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodPrograms
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Square
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Gaussian.Norm
import Purelib.LinearAlgebra.Gaussian.QuadraticForm
import Purelib.LinearAlgebra.Matrix.Basic
import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic
import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Norm
import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Perturbation
import Purelib.LinearAlgebra.Matrix.Multiplication
import Purelib.Polynomial.Geometry.Grid.Walks
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Periods.FastPeriodEquivalence
public import Purelib.Curves.Hyperelliptic.Periods.FastStandardCycles
import Purelib.Integration.Periods.FastTaylorPrimitive
public import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
public import Purelib.Curves.Hyperelliptic.Periods.PeriodTheorem
import Purelib.Roots.SquareRoot.Grid.Walk.Vertex
import Purelib.Tactic.Ring

/-!
# Equivalence between `riemann_period_theorem` and fast Taylor period evaluation

Provides:
1. A purely algebraic sheet-aligned comparison bound between any two approximate
   inverse-root evaluations (`normSq_invRoot_pair_diff_le`), requiring no square roots.
2. Perturbation soundness for `CertifiedOmegaBall`: trivial kernel of every `A_true`
   in the ball, certified entrywise distance `normSq (Ω_true r c - centerOmega r c) < radOmega^2`,
   and certified positivity `epsilon < Im(v^T Ω_true v)` via `DirectPositivityCert`.
3. Exact base-grid cycle walk identity proving `BaseStandardCycles.build base` produces
   the identical `A_i` and `B_i` walks as `PairedPeriodBank` / `PeriodPrograms.Prepared`.
4. Full `NamedEquivalent` transport connecting fast Taylor period matrices to any
   `PeriodTheorem.Result curve` (including `PeriodTheorem.riemann_period_theorem curve`).
-/

namespace Purelib.Curves.Hyperelliptic.Periods.FastTaylorEquivalence

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid
  (BasedBranchBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchPairs (LabelPairs)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.BranchArea (PairedRow PairedRows)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodPrograms (prepare)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_add_le_two)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (zipWith)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply zipWith_apply)
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.Gaussian.QuadraticForm (GaussianMatrix RationalVector imaginaryQuadraticForm)
open Purelib.LinearAlgebra.Matrix (add matrixOfFn matrixOfFn_apply)
open Purelib.LinearAlgebra.Matrix.Multiplication
  (matrixVector matrixVector_apply mul scaleIdentity_mul)
open Purelib.LinearAlgebra.Matrix.Rectangular (ext)
open Purelib.Polynomial.Geometry.Grid.Walks (Walk)
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Periods.FastPeriodEquivalence
  (coherentNamed_equivalent_refinementProgram fastOmega_equivalent_result
   fastOmega_symmetric_of_result)
open Purelib.Curves.Hyperelliptic.Periods.FastStandardCycles
  (BaseStandardCycles CertifiedOmegaBall DirectPositivityCert)
open Purelib.Integration.Periods.FastTaylorPrimitive (natToRatFast natToRatFast_eq_cast)
open Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
  (MatrixEquivalent NamedMatrix ScalarTailSeparationCertificate normalize)
open Purelib.Roots.SquareRoot.Grid.Walk.Vertex (VertexWalk)

/-! ## Part 1: Purely algebraic inverse-root pair comparison (no square roots) -/

/-- Exact polynomial identity linking two approximate inverse roots `h1, h2` of `q`:
`(q * h1 * h2 + 1) * (h1 - h2) = h2 * (q * h1^2 - 1) - h1 * (q * h2^2 - 1)`. -/
public theorem invRoot_pair_identity (q h1 h2 : Canonical) :
    (q * h1 * h2 + 1) * (h1 - h2) =
      h2 * (q * (h1 * h1) - 1) - h1 * (q * (h2 * h2) - 1) := by
  ring1

/-- Purely algebraic sheet-aligned comparison of two approximate inverse roots:
if `normSq (q * h1^2 - 1) ≤ delta1`, `normSq (q * h2^2 - 1) ≤ delta2`, and `1/2 < (q * h1 * h2).re`,
then `normSq (h1 - h2) ≤ (8 / 9) * (normSq h2 * delta1 + normSq h1 * delta2)`. -/
public theorem normSq_invRoot_pair_diff_le {q h1 h2 : Canonical} {delta1 delta2 : Rational}
    (hres1 : normSq (q * (h1 * h1) - 1) ≤ delta1)
    (hres2 : normSq (q * (h2 * h2) - 1) ≤ delta2)
    (hsheet : 1 / 2 < (q * h1 * h2).re) :
    normSq (h1 - h2) ≤ (8 / 9) * (normSq h2 * delta1 + normSq h1 * delta2) := by
  let w := q * h1 * h2
  have hw1Re : (3 / 2 : Rational) < (w + 1).re := by
    simp only [Basic.add_re, Basic.one_re]
    have h := Arithmetic.add_lt_add_right_direct hsheet (1 : Rational)
    have h32 : (1 / 2 : Rational) + 1 = 3 / 2 := by decide
    rwa [h32] at h
  have hw1Norm : (9 / 4 : Rational) < normSq (w + 1) := by
    have hw1RePos : 0 < (w + 1).re := lt_trans (by decide) hw1Re
    have hSq1 : (3 / 2 : Rational) * (3 / 2) < (3 / 2) * (w + 1).re :=
      Arithmetic.mul_lt_mul_of_pos_left_direct (by decide) hw1Re
    have hSq2 : (3 / 2 : Rational) * (w + 1).re < (w + 1).re * (w + 1).re :=
      Arithmetic.mul_lt_mul_of_pos_right_direct hw1Re hw1RePos
    have hSq : (3 / 2 : Rational) * (3 / 2) < (w + 1).re * (w + 1).re := lt_trans hSq1 hSq2
    have h94 : (3 / 2 : Rational) * (3 / 2) = 9 / 4 := by decide
    rw [h94] at hSq
    have hGe : (w + 1).re * (w + 1).re ≤ normSq (w + 1) := by
      rw [Norm.Basic.normSq_eq_canonical]
      have hIm : 0 ≤ (w + 1).im * (w + 1).im := Square.mul_self_nonneg (w + 1).im
      have hAdd := Arithmetic.add_le_add_direct (le_refl ((w + 1).re * (w + 1).re)) hIm
      have hz : (w + 1).re * (w + 1).re + 0 = (w + 1).re * (w + 1).re := by ring1
      rw [hz] at hAdd
      exact hAdd
    exact lt_of_lt_of_le hSq hGe
  have hRHS : normSq (h2 * (q * (h1 * h1) - 1) - h1 * (q * (h2 * h2) - 1)) ≤
      2 * (normSq h2 * delta1 + normSq h1 * delta2) := by
    have hSub : h2 * (q * (h1 * h1) - 1) - h1 * (q * (h2 * h2) - 1) =
        h2 * (q * (h1 * h1) - 1) + -(h1 * (q * (h2 * h2) - 1)) := by ring1
    rw [hSub]
    have hTri := normSq_add_le_two (h2 * (q * (h1 * h1) - 1)) (-(h1 * (q * (h2 * h2) - 1)))
    rw [Norm.Basic.normSq_neg, Norm.Basic.normSq_mul, Norm.Basic.normSq_mul] at hTri
    have hTerm1 : normSq h2 * normSq (q * (h1 * h1) - 1) ≤ normSq h2 * delta1 :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct hres1 (Norm.Basic.normSq_nonneg h2)
    have hTerm2 : normSq h1 * normSq (q * (h2 * h2) - 1) ≤ normSq h1 * delta2 :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct hres2 (Norm.Basic.normSq_nonneg h1)
    exact le_trans hTri
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct hTerm1 hTerm2) (by decide))
  have hLHS : (9 / 4 : Rational) * normSq (h1 - h2) ≤
      2 * (normSq h2 * delta1 + normSq h1 * delta2) := by
    have hProd : normSq (w + 1) * normSq (h1 - h2) =
        normSq (h2 * (q * (h1 * h1) - 1) - h1 * (q * (h2 * h2) - 1)) := by
      rw [← Norm.Basic.normSq_mul, invRoot_pair_identity]
    have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct hw1Norm.le (Norm.Basic.normSq_nonneg (h1 - h2))
    rw [hProd] at h1
    exact le_trans h1 hRHS
  have hScaled := Arithmetic.mul_le_mul_of_nonneg_left_direct hLHS (by decide : (0 : Rational) ≤ 4 / 9)
  have hCancel : (4 / 9 : Rational) * (9 / 4) = 1 := by decide
  have hConst : (4 / 9 : Rational) * 2 = 8 / 9 := by decide
  have hL : (4 / 9 : Rational) * ((9 / 4) * normSq (h1 - h2)) = normSq (h1 - h2) := by
    calc
      (4 / 9 : Rational) * ((9 / 4) * normSq (h1 - h2)) =
          ((4 / 9 : Rational) * (9 / 4)) * normSq (h1 - h2) := by ring1
      _ = 1 * normSq (h1 - h2) := by rw [hCancel]
      _ = normSq (h1 - h2) := by ring1
  have hR : (4 / 9 : Rational) * (2 * (normSq h2 * delta1 + normSq h1 * delta2)) =
      (8 / 9) * (normSq h2 * delta1 + normSq h1 * delta2) := by
    calc
      (4 / 9 : Rational) * (2 * (normSq h2 * delta1 + normSq h1 * delta2)) =
          ((4 / 9 : Rational) * 2) * (normSq h2 * delta1 + normSq h1 * delta2) := by ring1
      _ = (8 / 9) * (normSq h2 * delta1 + normSq h1 * delta2) := by rw [hConst]
  rw [hL, hR] at hScaled
  exact hScaled

/-! ## Part 2: Perturbation soundness for `CertifiedOmegaBall` -/

/-- Sum of a constant rational `c` over `Fin n` equals `(n : Rational) * c`. -/
private theorem sumFin_const_rat : ∀ (n : Nat) (c : Rational),
    sumFin (fun _ : Fin n => c) = (n : Rational) * c
  | 0, c => by
      change (0 : Rational) = (0 : Rational) * c
      ring1
  | n + 1, c => by
      rw [Purelib.Algebra.FiniteSum.Fin.sumFin_succ, sumFin_const_rat n c, Nat.cast_succ]
      ring1

/-- Bound `Norm.vector` of a vector with uniform coordinate quadrance bound `c`. -/
private theorem norm_vector_le_mul {n : Nat} (v : Purelib.Data.Vector Canonical n) (c : Rational)
    (h : ∀ i, normSq (v i) ≤ c) :
    Norm.vector v ≤ (n : Rational) * c := by
  unfold Norm.vector
  exact (sumFin_le h).trans_eq (sumFin_const_rat n c)

/-- Axiom-free natural-cast additivity on `Rational`. -/
private theorem natCast_add_rat (a : Nat) : ∀ b : Nat,
    ((a + b : Nat) : Rational) = (a : Rational) + (b : Rational)
  | 0 => by
      change (a : Rational) = (a : Rational) + 0
      ring1
  | b + 1 => by
      change ((a + b + 1 : Nat) : Rational) = (a : Rational) + ((b + 1 : Nat) : Rational)
      rw [Nat.cast_succ, Nat.cast_succ, natCast_add_rat a b]
      ring1

/-- Axiom-free natural-cast multiplicativity on `Rational`. -/
private theorem natCast_mul_rat : ∀ a b : Nat,
    ((a * b : Nat) : Rational) = (a : Rational) * (b : Rational)
  | 0, b => by
      rw [Nat.zero_mul]
      change (0 : Rational) = (0 : Rational) * (b : Rational)
      ring1
  | a + 1, b => by
      have hNat : (a + 1) * b = a * b + b := Nat.succ_mul a b
      rw [hNat, natCast_add_rat, natCast_mul_rat a b, Nat.cast_succ]
      ring1

/-- Bound `Norm.matrix` of a matrix with uniform entry quadrance bound `c`. -/
private theorem norm_matrix_le_mul {n : Nat} (m : GaussianMatrix n) (c : Rational)
    (h : ∀ r cIdx, normSq (m r cIdx) ≤ c) :
    Norm.matrix m ≤ ((n * n : Nat) : Rational) * c := by
  unfold Norm.matrix
  have hRow : ∀ r : Fin n, Norm.vector (m r) ≤ (n : Rational) * c :=
    fun r => norm_vector_le_mul (m r) c (fun cIdx => h r cIdx)
  calc
    sumFin (fun r => Norm.vector (m r)) ≤ sumFin (fun _ : Fin n => (n : Rational) * c) :=
      sumFin_le hRow
    _ = (n : Rational) * ((n : Rational) * c) := sumFin_const_rat n ((n : Rational) * c)
    _ = ((n * n : Nat) : Rational) * c := by
      rw [natCast_mul_rat]
      ring1

/-- Column `col` of a Gaussian matrix `m` as a finite vector. -/
private def matrixCol {n : Nat} (m : GaussianMatrix n) (col : Fin n) :
    Purelib.Data.Vector Canonical n :=
  vectorOfFn fun row => m row col

/-- Column `col` of `m` has vector norm bounded by `Norm.matrix m`. -/
private theorem norm_matrixCol_le_matrix {n : Nat} (m : GaussianMatrix n) (col : Fin n) :
    Norm.vector (matrixCol m col) ≤ Norm.matrix m := by
  unfold Norm.matrix
  rw [matrixCol, Norm.vector_ofFn]
  exact sumFin_le (fun row => Norm.coordinate_le_vector (m row) col)

/-- Symmetry of squared distance `normSq (x - y) = normSq (y - x)`. -/
private theorem normSq_sub_symm (x y : Canonical) : normSq (x - y) = normSq (y - x) := by
  have h : x - y = -(y - x) := by ring1
  rw [h, Norm.Basic.normSq_neg]

/-- Nonnegativity of `(n : Rational)` for every natural number `n`. -/
private theorem natCast_nonneg (n : Nat) : (0 : Rational) ≤ (n : Rational) :=
  Purelib.Data.Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le n)

/-- Every matrix `aTrue` within entrywise squared error `errSqA` of `centerA` satisfies the
certified lower action bound `(invA.actionMajorant⁻¹ / 4) * Norm.vector v ≤ Norm.vector (aTrue * v)`. -/
public theorem action_lower {n : Nat}
    {centerA centerB : GaussianMatrix n} {errSqA errSqB : Rational}
    (ball : CertifiedOmegaBall centerA centerB errSqA errSqB)
    {aTrue : GaussianMatrix n}
    (hCloseA : ∀ r c, normSq (aTrue r c - centerA r c) ≤ errSqA)
    (v : Purelib.Data.Vector Canonical n) :
    (ball.invA.actionMajorant⁻¹ / 4) * Norm.vector v ≤
      Norm.vector (matrixVector aTrue v) := by
  let errA : GaussianMatrix n := matrixOfFn fun r c => centerA r c - aTrue r c
  have hSame : centerA = add aTrue errA := by
    apply ext
    intro r c
    rw [Purelib.LinearAlgebra.Matrix.add_apply]
    dsimp only [errA]
    rw [matrixOfFn_apply]
    ring1
  have hErrNorm : Norm.matrix errA ≤ ((n * n : Nat) : Rational) * errSqA := by
    apply norm_matrix_le_mul errA errSqA
    intro r c
    dsimp only [errA]
    rw [matrixOfFn_apply, normSq_sub_symm]
    exact hCloseA r c
  have hSmall : 4 * ((n : Rational) * Norm.matrix errA) ≤ ball.invA.actionMajorant⁻¹ := by
    have hNNonneg : (0 : Rational) ≤ (n : Rational) := natCast_nonneg n
    have hStep := Arithmetic.mul_le_mul_of_nonneg_left_direct hErrNorm hNNonneg
    have hStep4 := Arithmetic.mul_le_mul_of_nonneg_left_direct hStep (by decide : (0 : Rational) ≤ 4)
    have hPert := ball.perturbation_small
    rw [natToRatFast_eq_cast, natToRatFast_eq_cast] at hPert
    exact le_trans hStep4 hPert
  exact ball.invA.perturbation_action_lower ball.invA_unit aTrue errA hSame hSmall v

/-- Every matrix `aTrue` inside a `CertifiedOmegaBall` has trivial kernel (`aTrue * v = 0 → v = 0`),
certifying invertibility of `aTrue`. -/
public theorem candidate_kernel_trivial {n : Nat}
    {centerA centerB : GaussianMatrix n} {errSqA errSqB : Rational}
    (ball : CertifiedOmegaBall centerA centerB errSqA errSqB)
    {aTrue : GaussianMatrix n}
    (hCloseA : ∀ r c, normSq (aTrue r c - centerA r c) ≤ errSqA)
    (v : Purelib.Data.Vector Canonical n)
    (hZero : ∀ i, matrixVector aTrue v i = 0) :
    ∀ i, v i = 0 := by
  have hLower := action_lower ball hCloseA v
  have hVecZero : Norm.vector (matrixVector aTrue v) = 0 := by
    unfold Norm.vector
    calc
      sumFin (fun i => normSq (matrixVector aTrue v i)) = sumFin (fun _ : Fin n => (0 : Rational)) :=
        sumFin_congr (fun i => by rw [hZero i, Norm.Basic.normSq_zero])
      _ = (n : Rational) * 0 := sumFin_const_rat n 0
      _ = 0 := by ring1
  rw [hVecZero] at hLower
  have hMajPos : 0 < ball.invA.actionMajorant := ball.invA.actionMajorant_pos
  have hCoeffPos : 0 < ball.invA.actionMajorant⁻¹ / 4 :=
    Field.div_pos_direct (Field.inv_pos_direct hMajPos) (by decide)
  have hNormLe : Norm.vector v ≤ 0 := by
    by_contra hNotLe
    have hPos : 0 < Norm.vector v := lt_of_not_ge hNotLe
    have hProdPos : 0 < (ball.invA.actionMajorant⁻¹ / 4) * Norm.vector v :=
      Arithmetic.mul_pos_direct hCoeffPos hPos
    exact not_lt_of_ge hLower hProdPos
  intro i
  have hCoord : normSq (v i) ≤ 0 := le_trans (Norm.coordinate_le_vector v i) hNormLe
  by_contra hNe
  exact not_lt_of_ge hCoord (Norm.Basic.normSq_pos hNe)

/-- Main perturbation soundness theorem for `CertifiedOmegaBall`:
for EVERY `(aTrue, bTrue, omegaTrue)` satisfying `aTrue * omegaTrue = bTrue` within the certified
`(errSqA, errSqB)` ball around `(centerA, centerB)`, every entry satisfies
`normSq (omegaTrue r c - ball.centerOmega r c) < ball.radOmega ^ 2`. -/
public theorem omega_entry_close {n : Nat}
    {centerA centerB : GaussianMatrix n} {errSqA errSqB : Rational}
    (ball : CertifiedOmegaBall centerA centerB errSqA errSqB)
    {aTrue bTrue omegaTrue : GaussianMatrix n}
    (hCloseA : ∀ r c, normSq (aTrue r c - centerA r c) ≤ errSqA)
    (hCloseB : ∀ r c, normSq (bTrue r c - centerB r c) ≤ errSqB)
    (hEq : mul aTrue omegaTrue = bTrue) :
    ∀ row column, normSq (omegaTrue row column - ball.centerOmega row column) < ball.radOmega ^ 2 := by
  intro row column
  let diffCol : Purelib.Data.Vector Canonical n :=
    vectorOfFn fun r => omegaTrue r column - ball.centerOmega r column
  let errBCol : Purelib.Data.Vector Canonical n :=
    vectorOfFn fun r => bTrue r column - centerB r column
  let errA : GaussianMatrix n := matrixOfFn fun r c => centerA r c - aTrue r c
  let errACol : Purelib.Data.Vector Canonical n :=
    matrixVector errA (matrixCol ball.centerOmega column)
  have hActionEq : ∀ r, matrixVector aTrue diffCol r =
      zipWith (fun x y : Canonical => x + y) errBCol errACol r := by
    intro r
    rw [zipWith_apply]
    dsimp only [errBCol, errACol]
    rw [vectorOfFn_apply, matrixVector_apply, matrixVector_apply]
    have hCenterMul : mul centerA ball.centerOmega = centerB := by
      rw [ball.centerOmega_eq, ← Purelib.LinearAlgebra.Matrix.Multiplication.mul_assoc,
        ball.invA.right_identity, ball.invA_unit,
        scaleIdentity_mul]
      apply ext
      intro r0 c0
      rw [matrixOfFn_apply]
      ring1
    have h1 : sumFin (fun c => aTrue r c * omegaTrue c column) = bTrue r column := by
      have hEntry := congrArg (fun m : GaussianMatrix n => m r column) hEq
      rw [Purelib.LinearAlgebra.Matrix.Multiplication.mul_apply] at hEntry
      exact hEntry
    have h2 : sumFin (fun c => centerA r c * ball.centerOmega c column) = centerB r column := by
      have hEntry := congrArg (fun m : GaussianMatrix n => m r column) hCenterMul
      rw [Purelib.LinearAlgebra.Matrix.Multiplication.mul_apply] at hEntry
      exact hEntry
    have hLHS : sumFin (fun c => aTrue r c * diffCol c) =
        sumFin (fun c => aTrue r c * omegaTrue c column) -
          sumFin (fun c => aTrue r c * ball.centerOmega c column) := by
      rw [← Purelib.Algebra.FiniteSum.Fin.sumFin_sub]
      apply sumFin_congr
      intro c
      dsimp only [diffCol]
      rw [vectorOfFn_apply]
      ring1
    have hRHS : sumFin (fun c => errA r c * matrixCol ball.centerOmega column c) =
        sumFin (fun c => centerA r c * ball.centerOmega c column) -
          sumFin (fun c => aTrue r c * ball.centerOmega c column) := by
      rw [← Purelib.Algebra.FiniteSum.Fin.sumFin_sub]
      apply sumFin_congr
      intro c
      dsimp only [errA, matrixCol]
      rw [matrixOfFn_apply, vectorOfFn_apply]
      ring1
    rw [hLHS, hRHS, h1, h2]
    ring1
  have hActionNorm : Norm.vector (matrixVector aTrue diffCol) ≤
      2 * (Norm.vector errBCol + Norm.vector errACol) := by
    rw [Norm.vector_congr _ _ hActionEq]
    have hAdd := Norm.vector_add_le_parameter 1 (by decide) errBCol errACol
    have hC1 : (1 : Rational) + 1 = 2 := by decide
    have hC2 : (2 : Rational) / 1 = 2 := by decide
    rw [hC1, hC2] at hAdd
    have hEq2 : 2 * Norm.vector errBCol + 2 * Norm.vector errACol =
        2 * (Norm.vector errBCol + Norm.vector errACol) := by ring1
    rwa [hEq2] at hAdd
  have hErrBNorm : Norm.vector errBCol ≤ (n : Rational) * errSqB := by
    apply norm_vector_le_mul errBCol errSqB
    intro r
    dsimp only [errBCol]
    rw [vectorOfFn_apply]
    exact hCloseB r column
  have hErrANorm : Norm.matrix errA ≤ ((n * n : Nat) : Rational) * errSqA := by
    apply norm_matrix_le_mul errA errSqA
    intro r c
    dsimp only [errA]
    rw [matrixOfFn_apply, normSq_sub_symm]
    exact hCloseA r c
  have hErrAColNorm : Norm.vector errACol ≤
      (n : Rational) * (((n * n : Nat) : Rational) * errSqA) * Norm.matrix ball.centerOmega := by
    have hMV := Norm.matrixVector_le errA (matrixCol ball.centerOmega column)
    have hColLe := norm_matrixCol_le_matrix ball.centerOmega column
    have hNNonneg : (0 : Rational) ≤ (n : Rational) := natCast_nonneg n
    have hStep1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hErrANorm hNNonneg
    have hStep2 := Arithmetic.mul_le_mul_of_nonneg_right_direct hStep1
      (Norm.vector_nonnegative (matrixCol ball.centerOmega column))
    have hNonneg := le_trans (Arithmetic.mul_nonneg_direct hNNonneg (Norm.matrix_nonnegative errA)) hStep1
    have hStep3 := Arithmetic.mul_le_mul_of_nonneg_left_direct hColLe hNonneg
    exact le_trans hMV (le_trans hStep2 hStep3)
  have hLower := action_lower ball hCloseA diffCol
  have hMajPos : 0 < ball.invA.actionMajorant := ball.invA.actionMajorant_pos
  have h4MajPos : 0 < 4 * ball.invA.actionMajorant :=
    Arithmetic.mul_pos_direct (by decide) hMajPos
  have hInvCancel : ball.invA.actionMajorant * ball.invA.actionMajorant⁻¹ = 1 :=
    Purelib.Algebra.Field.ExplicitField.mul_inv_cancel ball.invA.actionMajorant (ne_of_gt hMajPos)
  have hCancel4 : (4 * ball.invA.actionMajorant) * (ball.invA.actionMajorant⁻¹ / 4) = 1 := by
    rw [Fraction.Field.div_eq_mul_inv_direct]
    have h44 : (4 : Rational) * (4 : Rational)⁻¹ = 1 := by decide
    calc
      4 * ball.invA.actionMajorant * (ball.invA.actionMajorant⁻¹ * (4 : Rational)⁻¹) =
          (4 * (4 : Rational)⁻¹) * (ball.invA.actionMajorant * ball.invA.actionMajorant⁻¹) := by ring1
      _ = 1 * 1 := by rw [h44, hInvCancel]
      _ = 1 := by ring1
  have hVecBound : Norm.vector diffCol ≤
      8 * ball.invA.actionMajorant *
        ((n : Rational) * errSqB +
          (n : Rational) * (((n * n : Nat) : Rational) * errSqA) * Norm.matrix ball.centerOmega) := by
    have hCombined := le_trans hLower
      (le_trans hActionNorm
        (Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.add_le_add_direct hErrBNorm hErrAColNorm) (by decide)))
    have hScaled := Arithmetic.mul_le_mul_of_nonneg_left_direct hCombined h4MajPos.le
    have hL : (4 * ball.invA.actionMajorant) * ((ball.invA.actionMajorant⁻¹ / 4) * Norm.vector diffCol) =
        Norm.vector diffCol := by
      calc
        (4 * ball.invA.actionMajorant) * ((ball.invA.actionMajorant⁻¹ / 4) * Norm.vector diffCol) =
            ((4 * ball.invA.actionMajorant) * (ball.invA.actionMajorant⁻¹ / 4)) * Norm.vector diffCol := by ring1
        _ = 1 * Norm.vector diffCol := by rw [hCancel4]
        _ = Norm.vector diffCol := by ring1
    have hR : (4 * ball.invA.actionMajorant) *
        (2 * ((n : Rational) * errSqB +
          (n : Rational) * (((n * n : Nat) : Rational) * errSqA) * Norm.matrix ball.centerOmega)) =
        8 * ball.invA.actionMajorant *
          ((n : Rational) * errSqB +
            (n : Rational) * (((n * n : Nat) : Rational) * errSqA) * Norm.matrix ball.centerOmega) := by
      ring1
    rw [hL, hR] at hScaled
    exact hScaled
  have hCoord : normSq (omegaTrue row column - ball.centerOmega row column) ≤ Norm.vector diffCol := by
    have h := Norm.coordinate_le_vector diffCol row
    dsimp only [diffCol] at h
    rwa [vectorOfFn_apply] at h
  have hErrLt := ball.omega_err_bound
  rw [natToRatFast_eq_cast, natToRatFast_eq_cast] at hErrLt
  exact lt_of_le_of_lt (le_trans hCoord hVecBound) hErrLt

/-- Combining `omega_entry_close` with `DirectPositivityCert.positive_of_close`
certifies `posCert.epsilon < Im(v^T Ω_true v)` for every true normalized period matrix `Ω_true`. -/
public theorem omega_imaginaryQuadraticForm_positive {n : Nat}
    {centerA centerB : GaussianMatrix n} {errSqA errSqB : Rational}
    (ball : CertifiedOmegaBall centerA centerB errSqA errSqB)
    {vector : RationalVector n}
    (posCert : DirectPositivityCert ball.centerOmega ball.radOmega vector)
    {aTrue bTrue omegaTrue : GaussianMatrix n}
    (hCloseA : ∀ r c, normSq (aTrue r c - centerA r c) ≤ errSqA)
    (hCloseB : ∀ r c, normSq (bTrue r c - centerB r c) ≤ errSqB)
    (hEq : mul aTrue omegaTrue = bTrue) :
    posCert.epsilon < imaginaryQuadraticForm vector omegaTrue :=
  posCert.positive_of_close (omega_entry_close ball hCloseA hCloseB hEq)

/-! ## Part 3: Exact standard-cycle walk identity (`BaseStandardCycles` = `PeriodPrograms.Prepared`) -/

/-- `LabelPairs.build` depends only on the list of labels, not the shape proof. -/
private theorem labelPairs_build_congr {α : Type} (count : Nat) {l1 l2 : List α}
    (hEq : l1 = l2)
    (h1 : l1.length = 2 * count + 1 ∨ l1.length = 2 * count + 2)
    (h2 : l2.length = 2 * count + 1 ∨ l2.length = 2 * count + 2) :
    (LabelPairs.build count l1 h1).pairs = (LabelPairs.build count l2 h2).pairs ∧
    (LabelPairs.build count l1 h1).ending = (LabelPairs.build count l2 h2).ending := by
  cases hEq
  induction count generalizing l1 with
  | zero =>
      cases l1 with
      | nil =>
          simp only [List.length_nil] at h1
          rcases h1 with h | h <;> cases h
      | cons a rest =>
          cases rest with
          | nil => exact ⟨rfl, rfl⟩
          | cons b tail =>
              cases tail with
              | nil => exact ⟨rfl, rfl⟩
              | cons c cs =>
                  simp only [List.length_cons] at h1
                  rcases h1 with h | h <;> cases h
  | succ k ih =>
      cases l1 with
      | nil =>
          simp only [List.length_nil] at h1
          rcases h1 with h | h <;> cases h
      | cons a rest =>
          cases rest with
          | nil =>
              simp only [List.length_cons, List.length_nil] at h1
              rcases h1 with h | h <;> cases h
          | cons b tail =>
              have hTail := ih (l1 := tail)
                (by
                  simp only [List.length_cons] at h1
                  rcases h1 with h | h
                  · exact Or.inl (Nat.succ.inj (Nat.succ.inj h))
                  · exact Or.inr (Nat.succ.inj (Nat.succ.inj h)))
                (by
                  simp only [List.length_cons] at h2
                  rcases h2 with h | h
                  · exact Or.inl (Nat.succ.inj (Nat.succ.inj h))
                  · exact Or.inr (Nat.succ.inj (Nat.succ.inj h)))
              exact ⟨congrArg ((a, b) :: ·) hTail.1, hTail.2⟩

/-- Transport a grid walk along endpoint coordinate equalities. -/
@[expose] public def castWalk
    {f : Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient : Purelib.Geometry.Rational.Box}
    {grid : Purelib.Polynomial.Geometry.Grid.ClearGrid f ambient}
    {u1 u2 v1 v2 : Canonical} (hu : u1 = u2) (hv : v1 = v2) (w : Walk grid u1 v1) :
    Walk grid u2 v2 := by
  cases hu; cases hv; exact w

/-- `castWalk` commutes with `Walk.append`. -/
private theorem castWalk_append
    {f : Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient : Purelib.Geometry.Rational.Box}
    {grid : Purelib.Polynomial.Geometry.Grid.ClearGrid f ambient}
    {u1 u2 m1 m2 v1 v2 : Canonical}
    (hu : u1 = u2) (hm : m1 = m2) (hv : v1 = v2)
    (w1 : Walk grid u1 m1) (w2 : Walk grid m1 v1) :
    castWalk hu hv (w1.append w2) = (castWalk hu hm w1).append (castWalk hm hv w2) := by
  cases hu; cases hm; cases hv; rfl

/-- `castWalk` preserves `Walk.nil`. -/
private theorem castWalk_nil
    {f : Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient : Purelib.Geometry.Rational.Box}
    (grid : Purelib.Polynomial.Geometry.Grid.ClearGrid f ambient)
    {u1 u2 : Canonical} (hu : u1 = u2) :
    castWalk (grid := grid) hu hu (Walk.nil u1) = Walk.nil u2 := by
  cases hu; rfl

/-- The coordinate of `BasedBranchBank.anchor lifted sheet` equals `(Cuts.Ambient curve).anchor`. -/
public theorem anchor_coord_eq {genus : Nat} {curve : HyperellipticCurve genus}
    {branches : BranchIsolation.Data curve} {higher : 1 < curve.polynomial.natDegree}
    {base : FramedPuncturedGrid curve branches higher}
    (lifted : LiftedPuncturedGrid base) (sheet : Fin 2) :
    lifted.vertices.coordinate (BasedBranchBank.anchor lifted sheet) = (Cuts.Ambient curve).anchor :=
  lifted.vertices.coordinate_index (Cuts.Ambient curve).anchor
    (BasedBranchTours.FramedBranchCellBank.baseMember base.bank) sheet

/-- `castWalk` cancels `Walk.castEndpoints` with symmetric equalities. -/
private theorem castWalk_castEndpoints
    {f : Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient : Purelib.Geometry.Rational.Box}
    {grid : Purelib.Polynomial.Geometry.Grid.ClearGrid f ambient}
    {u1 u2 v1 v2 : Canonical} (hu : u1 = u2) (hv : v1 = v2) (w : Walk grid u2 v2) :
    castWalk hu hv (w.castEndpoints hu.symm hv.symm) = w := by
  cases hu; cases hv; rfl

/-- `castWalk` of a `BasedBranchBank.liftedLoop` equals the base-grid `BasedBranchLoop` walk. -/
private theorem liftedLoop_walk_cast {genus : Nat} {curve : HyperellipticCurve genus}
    {branches : BranchIsolation.Data curve} {higher : 1 < curve.polynomial.natDegree}
    {base : FramedPuncturedGrid curve branches higher}
    {lifted : LiftedPuncturedGrid base}
    (bank : BasedBranchBank lifted) (b : BranchIsolation.Data.Index branches) (sheet : Fin 2) :
    castWalk (anchor_coord_eq lifted sheet) (anchor_coord_eq lifted (BranchCutLifts.otherSheet sheet))
      (bank.liftedLoop b sheet).walk = (bank.rows.get b).reference.walk := by
  dsimp only [BasedBranchBank.liftedLoop, VertexWalk.ofLifted]
  exact castWalk_castEndpoints _ _ _

/-- `castWalk` of `VertexWalk.castVertices` composes the endpoint equalities. -/
private theorem castWalk_castVertices {genus : Nat} {curve : HyperellipticCurve genus}
    {branches : BranchIsolation.Data curve} {higher : 1 < curve.polynomial.natDegree}
    {base : FramedPuncturedGrid curve branches higher}
    {lifted : LiftedPuncturedGrid base}
    {v1 v2 w1 w2 : Fin lifted.vertices.count}
    (p : VertexWalk lifted.vertices lifted.edges v1 v2)
    (he1 : v1 = w1) (he2 : v2 = w2)
    {u1 u2 : Canonical}
    (hu1 : lifted.vertices.coordinate w1 = u1) (hu2 : lifted.vertices.coordinate w2 = u2) :
    castWalk hu1 hu2 (p.castVertices he1 he2).walk =
      castWalk (congrArg lifted.vertices.coordinate he1 |>.trans hu1)
        (congrArg lifted.vertices.coordinate he2 |>.trans hu2) p.walk := by
  cases he1; cases he2; rfl

/-- Walk readback of `PairedRows.build` at any bounded index:
`castWalk` of `row.a.closed.walk` is `loopWalk pair.1 ++ loopWalk pair.2`, and `castWalk` of
`row.corrected.walk` is `(loopWalk pair.1 ++ loopWalk ref) ++ castWalk prior.walk`. -/
private theorem pairedRows_build_walks {genus : Nat} {curve : HyperellipticCurve genus}
    {branches : BranchIsolation.Data curve} {higher : 1 < curve.polynomial.natDegree}
    {base : FramedPuncturedGrid curve branches higher}
    {lifted : LiftedPuncturedGrid base}
    (bank : BasedBranchBank lifted)
    (ref : BranchIsolation.Data.Index branches) (sheet : Fin 2) :
    ∀ (pairs : List (BranchIsolation.Data.Index branches × BranchIsolation.Data.Index branches))
      (prior : VertexWalk lifted.vertices lifted.edges
        (BasedBranchBank.anchor lifted sheet) (BasedBranchBank.anchor lifted sheet))
      (idx : Fin pairs.length),
      let entry := (PairedRows.build bank ref sheet pairs prior).get idx
      let pr := pairs.get idx
      let ha := anchor_coord_eq lifted sheet
      castWalk ha ha entry.row.a.closed.walk =
        ((bank.rows.get pr.1).reference.walk).append ((bank.rows.get pr.2).reference.walk) ∧
      castWalk ha ha entry.row.corrected.walk =
        (((bank.rows.get pr.1).reference.walk).append ((bank.rows.get ref).reference.walk)).append
          (castWalk ha ha entry.prior.walk)
  | [], _, idx => Fin.elim0 idx
  | first :: rest, prior, idx => by
      cases idx using Fin.cases with
      | zero =>
          constructor
          · change castWalk (anchor_coord_eq lifted sheet) (anchor_coord_eq lifted sheet)
                ((bank.liftedLoop first.1 sheet).walk.append
                  ((bank.liftedLoop first.2 (BranchCutLifts.otherSheet sheet)).castVertices rfl _).walk) = _
            rw [castWalk_append (anchor_coord_eq lifted sheet)
                  (anchor_coord_eq lifted (BranchCutLifts.otherSheet sheet))
                  (anchor_coord_eq lifted sheet),
                liftedLoop_walk_cast bank first.1 sheet,
                castWalk_castVertices]
            exact congrArg (((bank.rows.get first.1).reference.walk).append ·)
              (liftedLoop_walk_cast bank first.2 (BranchCutLifts.otherSheet sheet))
          · change castWalk (anchor_coord_eq lifted sheet) (anchor_coord_eq lifted sheet)
                (((bank.liftedLoop first.1 sheet).walk.append
                  ((bank.liftedLoop ref (BranchCutLifts.otherSheet sheet)).castVertices rfl _).walk).append
                  prior.walk) = _
            rw [castWalk_append (anchor_coord_eq lifted sheet) (anchor_coord_eq lifted sheet)
                  (anchor_coord_eq lifted sheet),
                castWalk_append (anchor_coord_eq lifted sheet)
                  (anchor_coord_eq lifted (BranchCutLifts.otherSheet sheet))
                  (anchor_coord_eq lifted sheet),
                liftedLoop_walk_cast bank first.1 sheet,
                castWalk_castVertices,
                liftedLoop_walk_cast bank ref (BranchCutLifts.otherSheet sheet)]
            rfl
      | succ j =>
          exact pairedRows_build_walks bank ref sheet rest
            (prior.append (PairedRow.build bank ref sheet first prior).a.closed) j

/-- Exact walk identity for the prior A-prefix in `PairedRows.build`. -/
private theorem pairedRows_build_prior_walk {genus : Nat} {curve : HyperellipticCurve genus}
    {branches : BranchIsolation.Data curve} {higher : 1 < curve.polynomial.natDegree}
    {base : FramedPuncturedGrid curve branches higher}
    {lifted : LiftedPuncturedGrid base}
    (bank : BasedBranchBank lifted)
    (ref : BranchIsolation.Data.Index branches) (sheet : Fin 2)
    (walkOfPair : BranchIsolation.Data.Index branches × BranchIsolation.Data.Index branches →
      Walk base.bank.grid (Cuts.Ambient curve).anchor (Cuts.Ambient curve).anchor)
    (hWalkOfPair : ∀ pr,
      walkOfPair pr =
        ((bank.rows.get pr.1).reference.walk).append ((bank.rows.get pr.2).reference.walk)) :
    ∀ (pairs : List (BranchIsolation.Data.Index branches × BranchIsolation.Data.Index branches))
      (prior : VertexWalk lifted.vertices lifted.edges
        (BasedBranchBank.anchor lifted sheet) (BasedBranchBank.anchor lifted sheet))
      (idx : Fin pairs.length),
      castWalk (anchor_coord_eq lifted sheet) (anchor_coord_eq lifted sheet)
        ((PairedRows.build bank ref sheet pairs prior).get idx).prior.walk =
        (pairs.take idx.val).foldl (fun acc pr => acc.append (walkOfPair pr))
          (castWalk (anchor_coord_eq lifted sheet) (anchor_coord_eq lifted sheet) prior.walk)
  | [], _, idx => Fin.elim0 idx
  | first :: rest, prior, idx => by
      cases idx using Fin.cases with
      | zero => rfl
      | succ j =>
          have ih := pairedRows_build_prior_walk bank ref sheet walkOfPair hWalkOfPair rest
            (prior.append (PairedRow.build bank ref sheet first prior).a.closed) j
          have hFirstA : castWalk (anchor_coord_eq lifted sheet) (anchor_coord_eq lifted sheet)
              (PairedRow.build bank ref sheet first prior).a.closed.walk = walkOfPair first := by
            have h0 := (pairedRows_build_walks bank ref sheet [first] prior ⟨0, Nat.zero_lt_one⟩).1
            exact h0.trans (hWalkOfPair first).symm
          have hStepWalk : castWalk (anchor_coord_eq lifted sheet) (anchor_coord_eq lifted sheet)
              (prior.append (PairedRow.build bank ref sheet first prior).a.closed).walk =
              (castWalk (anchor_coord_eq lifted sheet) (anchor_coord_eq lifted sheet) prior.walk).append
                (walkOfPair first) := by
            change castWalk (anchor_coord_eq lifted sheet) (anchor_coord_eq lifted sheet)
              (prior.walk.append (PairedRow.build bank ref sheet first prior).a.closed.walk) = _
            rw [castWalk_append (anchor_coord_eq lifted sheet) (anchor_coord_eq lifted sheet)
                  (anchor_coord_eq lifted sheet), hFirstA]
          change castWalk (anchor_coord_eq lifted sheet) (anchor_coord_eq lifted sheet)
              ((PairedRows.build bank ref sheet rest
                (prior.append (PairedRow.build bank ref sheet first prior).a.closed)).get j).prior.walk =
            (rest.take j.val).foldl (fun acc pr => acc.append (walkOfPair pr))
              ((castWalk (anchor_coord_eq lifted sheet) (anchor_coord_eq lifted sheet) prior.walk).append
                (walkOfPair first))
          rw [ih, hStepWalk]

/-- Readback of `(OrderedBranchPairs.Ordered.paired ordered).split` and `.rows`. -/
private theorem ordered_paired_readback {genus : Nat} {curve : HyperellipticCurve genus}
    {branches : BranchIsolation.Data curve} {higher : 1 < curve.polynomial.natDegree}
    {base : FramedPuncturedGrid curve branches higher}
    {lifted : LiftedPuncturedGrid base}
    {bank : BasedBranchBank lifted} {sheet : Fin 2}
    (ordered : BasedBranchBank.Ordered bank sheet) :
    let paired := OrderedBranchPairs.Ordered.paired ordered
    let split := OrderedBranchPairs.Ordered.labelPairs ordered
    paired.split = split ∧
      ∃ hS : paired.split = split,
        hS ▸ paired.rows = PairedRows.build bank split.ending.reference sheet split.pairs
          (VertexWalk.nil lifted.vertices lifted.edges (BasedBranchBank.anchor lifted sheet)) := by
  intro paired split
  dsimp only [paired, OrderedBranchPairs.Ordered.paired]
  cases hLoc : base.faces.locateCell (base.bank.cell split.ending.reference)
      (base.bank.cell_mem split.ending.reference) with
  | regular found =>
      exact (found.face.unassigned split.ending.reference found.cell_eq).elim
  | hole found =>
      exact ⟨rfl, rfl, rfl⟩

/-- Transport `List.get` along list equality and matching length proofs. -/
private theorem list_get_cast_eq {α : Type} {n : Nat} {l1 l2 : List α}
    (hEq : l1 = l2) (h1 : l1.length = n) (h2 : l2.length = n) (i : Fin n) :
    l1.get (Fin.cast h1.symm i) = l2.get (Fin.cast h2.symm i) := by
  cases hEq
  rfl

/-- Exact pair-list and terminal-reference agreement between `BaseStandardCycles.build base` and
`OrderedBranchPairs.Ordered.paired` on ANY `LiftedPuncturedGrid base`. -/
public theorem baseCycles_split_eq_paired {genus : Nat} {curve : HyperellipticCurve genus}
    {branches : BranchIsolation.Data curve} {higher : 1 < curve.polynomial.natDegree}
    {base : FramedPuncturedGrid curve branches higher}
    (lifted : LiftedPuncturedGrid base) (sheet : Fin 2) :
    let bank := BasedBranchBank.build lifted
    let ordered := bank.ordered sheet
    let paired := OrderedBranchPairs.Ordered.paired ordered
    let fastCycles := BaseStandardCycles.build base
    fastCycles.split.pairs = paired.split.pairs ∧
      fastCycles.referenceBranch = paired.split.ending.reference := by
  intro bank ordered paired fastCycles
  have hLabels : fastCycles.labels = ordered.prepared.labels :=
    BaseStandardCycles.labels_eq_ordered lifted sheet
  rcases BaseStandardCycles.build_split_eq base with ⟨hShape1, hFastSplit⟩
  have hPairedSplit : paired.split = OrderedBranchPairs.Ordered.labelPairs ordered :=
    (ordered_paired_readback ordered).1
  dsimp only [BaseStandardCycles.referenceBranch]
  rw [hFastSplit, hPairedSplit]
  dsimp only [OrderedBranchPairs.Ordered.labelPairs]
  exact ⟨(labelPairs_build_congr genus hLabels hShape1 _).1,
    congrArg OrderedBranchPairs.PairEnding.reference (labelPairs_build_congr genus hLabels hShape1 _).2⟩

/-- Readback of `(BasedBranchBank.build lifted).rows.get b` against `BaseStandardCycles.build base`. -/
private theorem bank_loopWalk_eq_fast {genus : Nat} {curve : HyperellipticCurve genus}
    {branches : BranchIsolation.Data curve} {higher : 1 < curve.polynomial.natDegree}
    {base : FramedPuncturedGrid curve branches higher}
    (lifted : LiftedPuncturedGrid base) (b : BranchIsolation.Data.Index branches) :
    ((BasedBranchBank.build lifted).rows.get b).reference.walk =
      (BaseStandardCycles.build base).loopWalk b := by
  rw [BaseStandardCycles.build_loopWalk]
  dsimp only [BasedBranchBank.build]
  rw [Purelib.Data.Vector.DependentVector.ofFn_get]

/-- Helper: transport `paired_row_walks` across `paired.split = split` and `paired.rows = build ...`. -/
private theorem paired_row_walks_of_readback {genus : Nat} {curve : HyperellipticCurve genus}
    {branches : BranchIsolation.Data curve} {higher : 1 < curve.polynomial.natDegree}
    {base : FramedPuncturedGrid curve branches higher}
    {lifted : LiftedPuncturedGrid base}
    {bank : BasedBranchBank lifted} {sheet : Fin 2}
    {ordered : BasedBranchBank.Ordered bank sheet}
    (paired : OrderedBranchPairs.Ordered.Paired ordered)
    (split : LabelPairs genus ordered.prepared.labels)
    (hS : paired.split = split)
    (hRows : hS ▸ paired.rows = PairedRows.build bank split.ending.reference sheet split.pairs
      (VertexWalk.nil lifted.vertices lifted.edges (BasedBranchBank.anchor lifted sheet)))
    (index : Fin genus) :
    let pr := paired.split.pairs.get (Fin.cast paired.split.count_eq.symm index)
    let ha := anchor_coord_eq lifted sheet
    castWalk ha ha (paired.row index).row.a.closed.walk =
      ((bank.rows.get pr.1).reference.walk).append ((bank.rows.get pr.2).reference.walk) ∧
    castWalk ha ha (paired.row index).row.corrected.walk =
      (((bank.rows.get pr.1).reference.walk).append
        ((bank.rows.get paired.split.ending.reference).reference.walk)).append
        (castWalk ha ha (paired.row index).prior.walk) ∧
    castWalk ha ha (paired.row index).prior.walk =
      (paired.split.pairs.take index.val).foldl
        (fun acc p => acc.append
          (((bank.rows.get p.1).reference.walk).append ((bank.rows.get p.2).reference.walk)))
        (Walk.nil (Cuts.Ambient curve).anchor) := by
  cases paired with
  | mk pSplit pRows pEnding pRef pRefEq =>
      dsimp only at hS hRows
      cases hS
      dsimp only at hRows
      cases hRows
      dsimp only [OrderedBranchPairs.Ordered.Paired.row]
      let idx := Fin.cast split.count_eq.symm index
      have hW := pairedRows_build_walks bank split.ending.reference sheet split.pairs
        (VertexWalk.nil lifted.vertices lifted.edges (BasedBranchBank.anchor lifted sheet)) idx
      have hP := pairedRows_build_prior_walk bank split.ending.reference sheet
        (fun p => ((bank.rows.get p.1).reference.walk).append ((bank.rows.get p.2).reference.walk))
        (fun _ => rfl) split.pairs
        (VertexWalk.nil lifted.vertices lifted.edges (BasedBranchBank.anchor lifted sheet)) idx
      dsimp only [VertexWalk.nil] at hP
      rw [castWalk_nil base.bank.grid (anchor_coord_eq lifted sheet)] at hP
      exact ⟨hW.1, hW.2, hP⟩

/-- Readback of `(paired.row index).row.a.closed.walk` and `.corrected.walk` from `PairedRows.build`. -/
private theorem paired_row_walks {genus : Nat} {curve : HyperellipticCurve genus}
    {branches : BranchIsolation.Data curve} {higher : 1 < curve.polynomial.natDegree}
    {base : FramedPuncturedGrid curve branches higher}
    {lifted : LiftedPuncturedGrid base}
    {bank : BasedBranchBank lifted} {sheet : Fin 2}
    (ordered : BasedBranchBank.Ordered bank sheet) (index : Fin genus) :
    let paired := OrderedBranchPairs.Ordered.paired ordered
    let pr := paired.split.pairs.get (Fin.cast paired.split.count_eq.symm index)
    let ha := anchor_coord_eq lifted sheet
    castWalk ha ha (paired.row index).row.a.closed.walk =
      ((bank.rows.get pr.1).reference.walk).append ((bank.rows.get pr.2).reference.walk) ∧
    castWalk ha ha (paired.row index).row.corrected.walk =
      (((bank.rows.get pr.1).reference.walk).append
        ((bank.rows.get paired.split.ending.reference).reference.walk)).append
        (castWalk ha ha (paired.row index).prior.walk) ∧
    castWalk ha ha (paired.row index).prior.walk =
      (paired.split.pairs.take index.val).foldl
        (fun acc p => acc.append
          (((bank.rows.get p.1).reference.walk).append ((bank.rows.get p.2).reference.walk)))
        (Walk.nil (Cuts.Ambient curve).anchor) := by
  rcases ordered_paired_readback ordered with ⟨_, hS, hRows⟩
  exact paired_row_walks_of_readback (OrderedBranchPairs.Ordered.paired ordered)
    (OrderedBranchPairs.Ordered.labelPairs ordered) hS hRows index

/-- Exact A-cycle base-grid walk identity: for EVERY `index : Fin genus`,
`(prepared.aWalk index).closed.walk` (transported along `anchor_coord_eq`) is identically equal to
`(BaseStandardCycles.build base).aWalk index`. -/
public theorem aWalk_eq_prepared {genus : Nat} {curve : HyperellipticCurve genus}
    {branches : BranchIsolation.Data curve} {higher : 1 < curve.polynomial.natDegree}
    {base : FramedPuncturedGrid curve branches higher}
    (lifted : LiftedPuncturedGrid base) (sheet : Fin 2) (index : Fin genus) :
    let bank := BasedBranchBank.build lifted
    let ordered := bank.ordered sheet
    let paired := OrderedBranchPairs.Ordered.paired ordered
    let prepared := prepare paired
    castWalk (anchor_coord_eq lifted sheet) (anchor_coord_eq lifted sheet)
      (prepared.aWalk index).closed.walk = (BaseStandardCycles.build base).aWalk index := by
  intro bank ordered paired prepared
  have hPairEq := baseCycles_split_eq_paired lifted sheet
  let fastCycles := BaseStandardCycles.build base
  have hRowA : (prepared.aWalk index).closed.walk = (paired.row index).row.a.closed.walk :=
    (prepared.row index).prepared.a.walk_eq
  rw [hRowA]
  have hW := (paired_row_walks ordered index).1
  have hGetPair : paired.split.pairs.get (Fin.cast paired.split.count_eq.symm index) =
      fastCycles.pairAt index :=
    list_get_cast_eq hPairEq.1.symm paired.split.count_eq fastCycles.split.count_eq index
  rw [hW, hGetPair, bank_loopWalk_eq_fast lifted, bank_loopWalk_eq_fast lifted]
  rfl

/-- Axiom-free `List.foldl` over `take (k + 1)`. -/
private theorem foldl_take_succ {α β : Type} (f : β → α → β) :
    ∀ (l : List α) (k : Nat) (hk : k < l.length) (init : β),
      (l.take (k + 1)).foldl f init = f ((l.take k).foldl f init) (l.get ⟨k, hk⟩)
  | [], _, hk, _ => (Nat.not_lt_zero _ hk).elim
  | _ :: _, 0, _, _ => rfl
  | a :: as, k + 1, hk, init =>
      foldl_take_succ f as k (Nat.lt_of_succ_lt_succ hk) (f init a)

/-- Helper: `priorAWalk` equals folding `aWalk` over `pairs.take k`. -/
private theorem priorAWalk_eq_foldl {genus : Nat} {curve : HyperellipticCurve genus}
    {branches : BranchIsolation.Data curve} {higher : 1 < curve.polynomial.natDegree}
    {base : FramedPuncturedGrid curve branches higher}
    (fastCycles : BaseStandardCycles base) :
    ∀ (k : Nat) (hk : k ≤ genus),
      fastCycles.priorAWalk k hk =
        (fastCycles.split.pairs.take k).foldl
          (fun acc pr => acc.append ((fastCycles.loopWalk pr.1).append (fastCycles.loopWalk pr.2)))
          (Walk.nil (Cuts.Ambient curve).anchor)
  | 0, _ => rfl
  | k + 1, hk => by
      have ih := priorAWalk_eq_foldl fastCycles k (Nat.le_of_succ_le hk)
      have hLt : k < fastCycles.split.pairs.length := by
        rw [fastCycles.split.count_eq]
        exact hk
      rw [BaseStandardCycles.priorAWalk, ih,
        foldl_take_succ _ fastCycles.split.pairs k hLt (Walk.nil (Cuts.Ambient curve).anchor)]
      rfl

/-- Congruence for `List.foldl` without `funext`. -/
private theorem list_foldl_congr {α β : Type} (f g : β → α → β)
    (hfg : ∀ b a, f b a = g b a) : ∀ (l : List α) (init : β), l.foldl f init = l.foldl g init
  | [], _ => rfl
  | a :: as, init => by
      change as.foldl f (f init a) = as.foldl g (g init a)
      rw [hfg init a]
      exact list_foldl_congr f g hfg as (g init a)

/-- Exact B-cycle base-grid walk identity: for EVERY `index : Fin genus`,
`(prepared.bWalk index).closed.walk` (transported along `anchor_coord_eq`) is identically equal to
`(BaseStandardCycles.build base).bWalk index`. -/
public theorem bWalk_eq_prepared {genus : Nat} {curve : HyperellipticCurve genus}
    {branches : BranchIsolation.Data curve} {higher : 1 < curve.polynomial.natDegree}
    {base : FramedPuncturedGrid curve branches higher}
    (lifted : LiftedPuncturedGrid base) (sheet : Fin 2) (index : Fin genus) :
    let bank := BasedBranchBank.build lifted
    let ordered := bank.ordered sheet
    let paired := OrderedBranchPairs.Ordered.paired ordered
    let prepared := prepare paired
    castWalk (anchor_coord_eq lifted sheet) (anchor_coord_eq lifted sheet)
      (prepared.bWalk index).closed.walk = (BaseStandardCycles.build base).bWalk index := by
  intro bank ordered paired prepared
  have hPairEq := baseCycles_split_eq_paired lifted sheet
  let fastCycles := BaseStandardCycles.build base
  have hRowB : (prepared.bWalk index).closed.walk = (paired.row index).row.corrected.walk :=
    (prepared.row index).prepared.b_walk_eq
  rw [hRowB]
  have hWalks := paired_row_walks ordered index
  have hGetPair : paired.split.pairs.get (Fin.cast paired.split.count_eq.symm index) =
      fastCycles.pairAt index :=
    list_get_cast_eq hPairEq.1.symm paired.split.count_eq fastCycles.split.count_eq index
  rw [hWalks.2.1, hWalks.2.2, hGetPair, ← hPairEq.2, ← hPairEq.1]
  have hFoldEq := list_foldl_congr
    (fun acc (p : BranchIsolation.Data.Index branches × BranchIsolation.Data.Index branches) =>
      acc.append (((bank.rows.get p.1).reference.walk).append ((bank.rows.get p.2).reference.walk)))
    (fun acc p => acc.append ((fastCycles.loopWalk p.1).append (fastCycles.loopWalk p.2)))
    (fun acc p => by rw [bank_loopWalk_eq_fast lifted p.1, bank_loopWalk_eq_fast lifted p.2])
    (fastCycles.split.pairs.take index.val)
    (Walk.nil (Cuts.Ambient curve).anchor)
  rw [hFoldEq, bank_loopWalk_eq_fast lifted, bank_loopWalk_eq_fast lifted,
    ← priorAWalk_eq_foldl fastCycles index.val (Nat.le_of_lt index.isLt)]
  rfl

/-! ## Part 4: Full equivalence package to `PeriodTheorem.Result` and `riemann_period_theorem` -/

/-- Complete equivalence certificate tying fast period matrices `(fastA, fastB)` and their
invertibility witness `fastInv` to any `PeriodTheorem.Result curve` (preserving the exact cycles
and period ownership). -/
public structure FastPeriodEquivalenceCert {genus : Nat}
    {curve : HyperellipticCurve genus} (result : PeriodTheorem.Result curve) where
  /-- Fast coherent A-period matrix. -/
  fastA : NamedMatrix genus
  /-- Fast coherent B-period matrix. -/
  fastB : NamedMatrix genus
  /-- Fast invertibility witness for `fastA`. -/
  fastInv : ScalarTailSeparationCertificate fastA
  /-- Entrywise operational equivalence `fastA ≈ result.periodData.aMatrix`. -/
  a_equiv : MatrixEquivalent fastA result.periodData.aMatrix
  /-- Entrywise operational equivalence `fastB ≈ result.periodData.bMatrix`. -/
  b_equiv : MatrixEquivalent fastB result.periodData.bMatrix

constructive_injectivity FastPeriodEquivalenceCert

namespace FastPeriodEquivalenceCert

variable {genus : Nat} {curve : HyperellipticCurve genus} {result : PeriodTheorem.Result curve}

/-- The fast normalized period matrix `Ω_fast = normalize fastA fastB fastInv`. -/
@[expose] public def fastOmega (cert : FastPeriodEquivalenceCert result) : NamedMatrix genus :=
  normalize cert.fastA cert.fastB cert.fastInv.toScaledInverseCertificate

/-- Entrywise operational equivalence `cert.fastOmega ≈ result.omega`. -/
public def omega_equiv (cert : FastPeriodEquivalenceCert result) :
    MatrixEquivalent cert.fastOmega result.omega :=
  fastOmega_equivalent_result result cert.fastA cert.fastB cert.a_equiv cert.b_equiv cert.fastInv

/-- Symmetry of `cert.fastOmega` transported from `result.omega_symmetric`. -/
public def omega_symmetric (cert : FastPeriodEquivalenceCert result) (row column : Fin genus) :
    NamedEquivalent (cert.fastOmega row column).name (cert.fastOmega column row).name :=
  fastOmega_symmetric_of_result result cert.fastA cert.fastB cert.a_equiv cert.b_equiv cert.fastInv
    row column

end FastPeriodEquivalenceCert

/-- Build a `FastPeriodEquivalenceCert` for any `PeriodTheorem.Result curve` from entrywise
tail-closeness witnesses against `result.periodData.{aProgram, bProgram}`. -/
public def fastPeriods_equivalent_periodTheorem {genus : Nat}
    {curve : HyperellipticCurve genus}
    (result : PeriodTheorem.Result curve)
    (fastA fastB : NamedMatrix genus)
    (fastInv : ScalarTailSeparationCertificate fastA)
    (hTailA : ∀ (k i : Fin genus) (leftStart rightStart : Nat) (target : Rational), 0 < target →
      { indices : Nat × Nat //
        leftStart ≤ indices.1 ∧ rightStart ≤ indices.2 ∧
        ∀ (m n : Nat), indices.1 ≤ m → indices.2 ≤ n →
          normSq ((Name.Sampling.approximation (fastA k i).name).sample m -
            ((result.periodData.aProgram k i).integral.model n).integralSample) < target })
    (hTailB : ∀ (k i : Fin genus) (leftStart rightStart : Nat) (target : Rational), 0 < target →
      { indices : Nat × Nat //
        leftStart ≤ indices.1 ∧ rightStart ≤ indices.2 ∧
        ∀ (m n : Nat), indices.1 ≤ m → indices.2 ≤ n →
          normSq ((Name.Sampling.approximation (fastB k i).name).sample m -
            ((result.periodData.bProgram k i).integral.model n).integralSample) < target }) :
    FastPeriodEquivalenceCert result where
  fastA := fastA
  fastB := fastB
  fastInv := fastInv
  a_equiv := fun k i => by
    rw [PeriodMatrix.PeriodData.aMatrix_apply]
    exact coherentNamed_equivalent_refinementProgram (fastA k i) (result.periodData.aProgram k i).integral
      (hTailA k i)
  b_equiv := fun k i => by
    rw [PeriodMatrix.PeriodData.bMatrix_apply]
    exact coherentNamed_equivalent_refinementProgram (fastB k i) (result.periodData.bProgram k i).integral
      (hTailB k i)

end Purelib.Curves.Hyperelliptic.Periods.FastTaylorEquivalence
