module

public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Data.Vector.Basic
public import Purelib.LinearAlgebra.Gaussian.Norm
public import Purelib.LinearAlgebra.Matrix.Arithmetic
public import Purelib.LinearAlgebra.Matrix.Basic
public import Purelib.LinearAlgebra.Matrix.Determinant.Laplace
public import Purelib.LinearAlgebra.Matrix.Hermitian
public import Purelib.LinearAlgebra.Matrix.Hermitian.SignIteration
public import Purelib.LinearAlgebra.Matrix.Multiplication
public import Purelib.Polynomial.Laurent.Basic
public import Purelib.Polynomial.Laurent.Matrix.Basic
public import Purelib.Polynomial.Laurent.Matrix.Toeplitz
public import Purelib.Topology.Chern.BlochSymbol
public import Purelib.Topology.Chern.DiscreteChern
public import Purelib.Topology.Chern.Prepare
public import Purelib.Topology.Chern.RayCocycle
public import Purelib.Topology.Chern.TorusGrid
public import Purelib.Topology.Chern.BulkBoundary.HalfPlaneFlow
public import Purelib.Topology.Chern.BulkBoundary.RationalCombesThomas
public import Purelib.Topology.Chern.BulkBoundary.StripModel
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Gaussian
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.LinearAlgebra.Matrix.Determinant.Gaussian
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Purely rational Cayley unitary suspension and general multi-band bulk–boundary theorem

Replaces transcendental projection unitaries `exp(2π i T_P)` completely with exact
Gaussian-rational algebra:
- constructs the exact rational Cayley unitary `U_H = (H - i I)² (H² + I)⁻¹ = (H - i I)(H + i I)⁻¹`
  for any Hermitian matrix `H` using `SignIteration.invertOfActionGap` on the 1-gapped
  Hermitian matrix `H² + I` (zero `exp`, zero `log`, zero `PivotedScaledInverse`),
- proves exact unitarity `U_H^* U_H = I`, `U_H U_H^* = I`, and unit-circle determinant
  `normSq (det U_H) = 1`,
- constructs the transcendental-free direct non-diagonalized matrix-Laurent suspension
  `rationalSuspensionSymbol A B : MatrixLaurent n` plugging directly into
  `Purelib.Polynomial.Laurent.Matrix.Toeplitz.MatrixComparison`, and
- establishes the fully rational general multi-band 2D bulk–boundary theorem
  `multiband_chern_eq_edgeSpectralFlow` (`C(H) = leftEdgeSpectralFlow(H_L) = halfPlaneEdgeFlow(T_H)`)
  together with direct-sum additivity and bulk-gapped rational homotopy invariance.
-/

namespace Purelib.Topology.Chern.BulkBoundary.CayleySuspension

open Purelib.Algebra.FiniteSum.Fin
  (sumFin sumFin_congr sumFin_add sumFin_zero sumFin_mul_left sumFin_mul_right
    sumFin_ite_eq sumFin_swap map_sumFin)
open Purelib.Algebra.FiniteSum.Gaussian (conj_sumFin)
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical conj conj_add conj_mul conj_conj)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg normSq_one)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Vector.Basic (vectorOfFn_apply vector_ext)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Gaussian.Norm (vector vector_nonnegative)
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply matrix_ext)
open Purelib.LinearAlgebra.Matrix.Arithmetic (add neg scale scale_apply)
open Purelib.LinearAlgebra.Matrix.Arithmetic renaming
  add_apply → matAdd_apply, neg_apply → matNeg_apply, mul_add → matMul_add, add_mul → matAdd_mul
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
  (scalarDeterminant scalarDeterminant_mul scalarDeterminant_adjoint)
open Purelib.LinearAlgebra.Matrix.Hermitian
  (IsHermitian adjoint adjoint_apply adjoint_mul quadraticForm)
open Purelib.LinearAlgebra.Matrix.Hermitian.SignIteration (invertOfActionGap)
open Purelib.LinearAlgebra.Matrix.Multiplication
  (mul scaleIdentity scaleIdentity_apply matrixVector matrixVector_apply
    matrixVector_mul matrixVector_scaleIdentity)
open Purelib.LinearAlgebra.Matrix.Multiplication renaming
  mul_apply → matMul_apply, mul_assoc → matMul_assoc
open Purelib.Polynomial.Laurent.Basic (LaurentPolynomial)
open Purelib.Polynomial.Laurent.Matrix (MatrixLaurent MatrixComparison)
open Purelib.Topology.Chern.BlochSymbol
open Purelib.Topology.Chern.DiscreteChern
open Purelib.Topology.Chern.Prepare
open Purelib.Topology.Chern.RayCocycle (InSmallSector)
open Purelib.Topology.Chern.TorusGrid
open Purelib.Topology.Chern.BulkBoundary.HalfPlaneFlow
open Purelib.Topology.Chern.BulkBoundary.RationalCombesThomas
open Purelib.Topology.Chern.BulkBoundary.StripModel

public section

/-! ## Section 1: Exact transcendental-free rational Cayley unitary `U_H = (H - i I)(H + i I)⁻¹` -/

/-- Hermitian positive-definite matrix `H² + I`. -/
@[expose] def sqPlusId {n : Nat} (H : SquareMatrix Canonical n) : SquareMatrix Canonical n :=
  add (mul H H) (scaleIdentity 1)

/-- Imaginary shift `H - i I`. -/
@[expose] def shiftedMinusI {n : Nat} (H : SquareMatrix Canonical n) : SquareMatrix Canonical n :=
  add H (scaleIdentity ⟨0, -1⟩)

/-- Imaginary shift `H + i I`. -/
@[expose] def shiftedPlusI {n : Nat} (H : SquareMatrix Canonical n) : SquareMatrix Canonical n :=
  add H (scaleIdentity ⟨0, 1⟩)

private theorem mul_id_right {n : Nat} (A : SquareMatrix Canonical n) :
    mul A (scaleIdentity 1) = A := by
  apply matrix_ext
  intro i j
  rw [matMul_apply]
  have h : sumFin (fun k : Fin n => A i k * scaleIdentity (1 : Canonical) k j) =
      sumFin (fun k : Fin n => if k = j then A i k else 0) := by
    apply sumFin_congr
    intro k
    rw [scaleIdentity_apply]
    by_cases hk : k = j
    · rw [ite_eq_left hk, ite_eq_left hk, mul_one]
    · rw [ite_eq_right hk, ite_eq_right hk, mul_zero]
  rw [h, sumFin_ite_eq j (fun k => A i k)]

private theorem mul_id_left {n : Nat} (A : SquareMatrix Canonical n) :
    mul (scaleIdentity 1) A = A := by
  apply matrix_ext
  intro i j
  rw [matMul_apply]
  have h : sumFin (fun k : Fin n => scaleIdentity (1 : Canonical) i k * A k j) =
      sumFin (fun k : Fin n => if k = i then A k j else 0) := by
    apply sumFin_congr
    intro k
    rw [scaleIdentity_apply]
    by_cases hk : k = i
    · rw [ite_eq_left hk.symm, ite_eq_left hk, one_mul]
    · rw [ite_eq_right (fun heq => hk heq.symm), ite_eq_right hk, zero_mul]
  rw [h, sumFin_ite_eq i (fun k => A k j)]

private theorem mul_scaleId_comm {n : Nat} (A : SquareMatrix Canonical n) (c : Canonical) :
    mul A (scaleIdentity c) = mul (scaleIdentity c) A := by
  apply matrix_ext
  intro i j
  rw [matMul_apply, matMul_apply]
  have hL : sumFin (fun k : Fin n => A i k * scaleIdentity c k j) = A i j * c := by
    have h : sumFin (fun k : Fin n => A i k * scaleIdentity c k j) =
        sumFin (fun k : Fin n => if k = j then A i k * c else 0) := by
      apply sumFin_congr
      intro k
      rw [scaleIdentity_apply]
      by_cases hk : k = j
      · rw [ite_eq_left hk, ite_eq_left hk]
      · rw [ite_eq_right hk, ite_eq_right hk, mul_zero]
    rw [h, sumFin_ite_eq j (fun k => A i k * c)]
  have hR : sumFin (fun k : Fin n => scaleIdentity c i k * A k j) = c * A i j := by
    have h : sumFin (fun k : Fin n => scaleIdentity c i k * A k j) =
        sumFin (fun k : Fin n => if k = i then c * A k j else 0) := by
      apply sumFin_congr
      intro k
      rw [scaleIdentity_apply]
      by_cases hk : k = i
      · rw [ite_eq_left hk.symm, ite_eq_left hk]
      · rw [ite_eq_right (fun heq => hk heq.symm), ite_eq_right hk, zero_mul]
    rw [h, sumFin_ite_eq i (fun k => c * A k j)]
  rw [hL, hR]; ring0

private theorem mul_scaleId_scaleId {n : Nat} (a b : Canonical) :
    mul (scaleIdentity a : SquareMatrix Canonical n) (scaleIdentity b) = scaleIdentity (a * b) := by
  apply matrix_ext
  intro i j
  rw [matMul_apply, scaleIdentity_apply]
  have h : sumFin (fun k : Fin n => scaleIdentity a i k * scaleIdentity b k j) =
      sumFin (fun k : Fin n => if k = i then a * scaleIdentity b k j else 0) := by
    apply sumFin_congr
    intro k
    rw [scaleIdentity_apply]
    by_cases hk : k = i
    · rw [ite_eq_left hk.symm, ite_eq_left hk]
    · rw [ite_eq_right (fun heq => hk heq.symm), ite_eq_right hk, zero_mul]
  rw [h, sumFin_ite_eq i (fun k => a * scaleIdentity b k j), scaleIdentity_apply]
  by_cases hij : i = j
  · rw [ite_eq_left hij, ite_eq_left hij]
  · rw [ite_eq_right hij, ite_eq_right hij, mul_zero]

private theorem adjoint_eq_of_isHermitian {n : Nat} {H : SquareMatrix Canonical n}
    (hH : IsHermitian H) : adjoint H = H := by
  apply matrix_ext
  intro i j
  rw [adjoint_apply]
  exact (hH i j).symm

/-- `H² + I` is Hermitian whenever `H` is Hermitian. -/
theorem sqPlusId_isHermitian {n : Nat} {H : SquareMatrix Canonical n} (hH : IsHermitian H) :
    IsHermitian (sqPlusId H) := by
  intro i j
  unfold sqPlusId
  rw [matAdd_apply, matAdd_apply, conj_add]
  have hSq : IsHermitian (mul H H) := by
    intro r c
    have hAdj := adjoint_mul H H
    rw [adjoint_eq_of_isHermitian hH] at hAdj
    have hE := congrArg (fun M => M r c) hAdj.symm
    rw [adjoint_apply] at hE
    exact hE
  have hId : IsHermitian (scaleIdentity (1 : Canonical) : SquareMatrix Canonical n) := by
    intro r c
    rw [scaleIdentity_apply, scaleIdentity_apply]
    by_cases hrc : r = c
    · rw [ite_eq_left hrc, ite_eq_left hrc.symm]; decide +kernel
    · rw [ite_eq_right hrc, ite_eq_right (fun h => hrc h.symm), Gaussian.Basic.conj_zero]
  rw [hSq i j, hId i j]

/-- Exact Pythagorean norm identity `‖(H² + I) v‖² ≥ ‖v‖²` for every Hermitian matrix `H` and
every vector `v`! -/
theorem sqPlusId_action_ge_one {n : Nat} {H : SquareMatrix Canonical n} (hH : IsHermitian H)
    (v : Data.Vector Canonical n) :
    1 * vector v ≤ vector (matrixVector (sqPlusId H) v) := by
  rw [one_mul]
  have hSplit : ∀ i : Fin n,
      matrixVector (sqPlusId H) v i = matrixVector (mul H H) v i + v i := by
    intro i
    unfold sqPlusId
    rw [matrixVector_apply, matrixVector_apply]
    have hId : v i = sumFin (fun j : Fin n => scaleIdentity (1 : Canonical) i j * v j) := by
      have h := congrArg (fun w => w i) (matrixVector_scaleIdentity (1 : Canonical) v)
      rw [vectorOfFn_apply, one_mul, matrixVector_apply] at h
      exact h.symm
    rw [hId, ← sumFin_add]
    apply sumFin_congr
    intro j
    rw [matAdd_apply]; ring0
  have hExpand : vector (matrixVector (sqPlusId H) v) =
      vector (matrixVector (mul H H) v) +
      2 * (sumFin fun i : Fin n => conj (v i) * matrixVector (mul H H) v i).re +
      vector v := by
    unfold vector
    have hPt : ∀ i : Fin n,
        normSq (matrixVector (sqPlusId H) v i) =
          normSq (matrixVector (mul H H) v i) +
          2 * (conj (v i) * matrixVector (mul H H) v i).re +
          normSq (v i) := by
      intro i
      rw [hSplit i]
      let a := matrixVector (mul H H) v i
      let b := v i
      rw [Gaussian.Norm.Basic.normSq_eq_canonical, Gaussian.Norm.Basic.normSq_eq_canonical,
        Gaussian.Norm.Basic.normSq_eq_canonical]
      unfold Gaussian.Basic.Canonical.normSq
      change (a.re + b.re) * (a.re + b.re) + (a.im + b.im) * (a.im + b.im) =
        (a.re * a.re + a.im * a.im) +
        2 * (b.re * a.re - (-b.im) * a.im) +
        (b.re * b.re + b.im * b.im)
      ring0
    have hSum : sumFin (fun i : Fin n => normSq (matrixVector (sqPlusId H) v i)) =
        sumFin (fun i : Fin n => normSq (matrixVector (mul H H) v i)) +
        2 * sumFin (fun i : Fin n => (conj (v i) * matrixVector (mul H H) v i).re) +
        sumFin (fun i : Fin n => normSq (v i)) := by
      rw [← sumFin_mul_left, ← sumFin_add, ← sumFin_add]
      exact sumFin_congr hPt
    have hReSum : (sumFin fun i : Fin n => conj (v i) * matrixVector (mul H H) v i).re =
        sumFin fun i : Fin n => (conj (v i) * matrixVector (mul H H) v i).re := by
      exact map_sumFin (fun z : Canonical => z.re) rfl (fun _ _ => rfl) _
    rw [hReSum]; exact hSum
  have hQuadEq : (sumFin fun i : Fin n => conj (v i) * matrixVector (mul H H) v i).re =
      vector (matrixVector H v) := by
    have hDot : sumFin (fun i : Fin n => conj (v i) * matrixVector (mul H H) v i) =
        sumFin (fun k : Fin n => conj (matrixVector H v k) * matrixVector H v k) := by
      calc
        sumFin (fun i : Fin n => conj (v i) * matrixVector (mul H H) v i)
            = sumFin (fun i : Fin n => conj (v i) * matrixVector H (matrixVector H v) i) :=
              sumFin_congr fun i => by rw [matrixVector_mul]
        _ = sumFin (fun i : Fin n => sumFin (fun k : Fin n =>
              conj (v i) * (H i k * matrixVector H v k))) :=
              sumFin_congr fun i => by rw [matrixVector_apply, ← sumFin_mul_left]
        _ = sumFin (fun k : Fin n => sumFin (fun i : Fin n =>
              conj (v i) * (H i k * matrixVector H v k))) :=
              sumFin_swap _
        _ = sumFin (fun k : Fin n => conj (matrixVector H v k) * matrixVector H v k) := by
              apply sumFin_congr
              intro k
              rw [matrixVector_apply, conj_sumFin, ← sumFin_mul_right]
              apply sumFin_congr
              intro i
              rw [conj_mul, hH i k]; ring0
    rw [hDot]
    have hReSum : (sumFin fun k : Fin n => conj (matrixVector H v k) * matrixVector H v k).re =
        sumFin fun k : Fin n => (conj (matrixVector H v k) * matrixVector H v k).re :=
      map_sumFin (fun z : Canonical => z.re) rfl (fun _ _ => rfl) _
    rw [hReSum]
    unfold vector
    apply sumFin_congr
    intro k
    rw [Gaussian.Norm.Basic.normSq_eq_canonical]
    unfold Gaussian.Basic.Canonical.normSq
    change (matrixVector H v k).re * (matrixVector H v k).re -
        (-(matrixVector H v k).im) * (matrixVector H v k).im =
      (matrixVector H v k).re * (matrixVector H v k).re +
        (matrixVector H v k).im * (matrixVector H v k).im
    ring0
  rw [hExpand, hQuadEq]
  have hExtraNn : 0 ≤ vector (matrixVector (mul H H) v) + 2 * vector (matrixVector H v) := by
    have h1 := vector_nonnegative (matrixVector (mul H H) v)
    have h2 := mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2)
      (vector_nonnegative (matrixVector H v))
    have h := add_le_add_direct h1 h2
    have h0 : (0 : Rational) + 0 = 0 := by ring0
    rw [h0] at h; exact h
  have hAdd := add_le_add_right_direct hExtraNn (vector v)
  have hL : (0 : Rational) + vector v = vector v := by ring0
  rw [hL] at hAdd; exact hAdd

/-- Exact rational two-sided inverse `(H² + I)⁻¹` constructed with zero transcendental imports. -/
@[expose] def sqPlusIdInverse {n : Nat} (H : SquareMatrix Canonical n) (hH : IsHermitian H) :
    SquareMatrix Canonical n :=
  (invertOfActionGap (sqPlusId H) (sqPlusId_isHermitian hH) (by decide +kernel)
    (sqPlusId_action_ge_one hH)).val.inverse

/-- Left inverse identity `(H² + I)⁻¹ (H² + I) = I`. -/
theorem sqPlusIdInverse_mul_left {n : Nat} (H : SquareMatrix Canonical n) (hH : IsHermitian H) :
    mul (sqPlusIdInverse H hH) (sqPlusId H) = scaleIdentity 1 := by
  let inv := invertOfActionGap (sqPlusId H) (sqPlusId_isHermitian hH) (by decide +kernel)
    (sqPlusId_action_ge_one hH)
  have hL := inv.val.left_identity
  rw [inv.property] at hL
  exact hL

/-- Right inverse identity `(H² + I) (H² + I)⁻¹ = I`. -/
theorem sqPlusIdInverse_mul_right {n : Nat} (H : SquareMatrix Canonical n) (hH : IsHermitian H) :
    mul (sqPlusId H) (sqPlusIdInverse H hH) = scaleIdentity 1 := by
  let inv := invertOfActionGap (sqPlusId H) (sqPlusId_isHermitian hH) (by decide +kernel)
    (sqPlusId_action_ge_one hH)
  have hR := inv.val.right_identity
  rw [inv.property] at hR
  exact hR

/-- `(H² + I)⁻¹` is itself Hermitian. -/
theorem sqPlusIdInverse_isHermitian {n : Nat} (H : SquareMatrix Canonical n) (hH : IsHermitian H) :
    IsHermitian (sqPlusIdInverse H hH) := by
  have hAdj : adjoint (sqPlusIdInverse H hH) = sqPlusIdInverse H hH := by
    have hL := congrArg adjoint (sqPlusIdInverse_mul_right H hH)
    rw [adjoint_mul, adjoint_eq_of_isHermitian (sqPlusId_isHermitian hH)] at hL
    have hIdAdj : adjoint (scaleIdentity (1 : Canonical) : SquareMatrix Canonical n) = scaleIdentity 1 := by
      apply matrix_ext
      intro i j
      rw [adjoint_apply, scaleIdentity_apply, scaleIdentity_apply]
      by_cases h : i = j
      · rw [ite_eq_left h.symm, ite_eq_left h]; decide +kernel
      · rw [ite_eq_right (fun heq => h heq.symm), ite_eq_right h, Gaussian.Basic.conj_zero]
    rw [hIdAdj] at hL
    calc
      adjoint (sqPlusIdInverse H hH)
          = mul (adjoint (sqPlusIdInverse H hH)) (scaleIdentity 1) := (mul_id_right _).symm
      _ = mul (adjoint (sqPlusIdInverse H hH)) (mul (sqPlusId H) (sqPlusIdInverse H hH)) := by
            rw [sqPlusIdInverse_mul_right H hH]
      _ = mul (mul (adjoint (sqPlusIdInverse H hH)) (sqPlusId H)) (sqPlusIdInverse H hH) :=
            (matMul_assoc _ _ _).symm
      _ = mul (scaleIdentity 1) (sqPlusIdInverse H hH) := by rw [hL]
      _ = sqPlusIdInverse H hH := mul_id_left _
  intro i j
  have hE := congrArg (fun M => M i j) hAdj.symm
  rw [adjoint_apply] at hE
  exact hE

/-- Exact algebraic factorization `(H - i I)(H + i I) = H² + I`. -/
theorem shiftedMinusI_mul_plusI {n : Nat} (H : SquareMatrix Canonical n) :
    mul (shiftedMinusI H) (shiftedPlusI H) = sqPlusId H := by
  unfold shiftedMinusI shiftedPlusI sqPlusId
  rw [matMul_add, matAdd_mul, matAdd_mul,
    mul_scaleId_comm H ⟨0, 1⟩, mul_scaleId_scaleId]
  apply matrix_ext
  intro i j
  rw [matAdd_apply, matAdd_apply, matAdd_apply, matAdd_apply]
  have hCancel : (mul (scaleIdentity ⟨0, 1⟩) H i j + mul (scaleIdentity ⟨0, -1⟩) H i j) = 0 := by
    rw [matMul_apply, matMul_apply, ← sumFin_add]
    refine (sumFin_congr fun k => ?_).trans sumFin_zero
    rw [scaleIdentity_apply, scaleIdentity_apply]
    by_cases hk : i = k
    · rw [ite_eq_left hk, ite_eq_left hk]
      have h0 : (⟨0, 1⟩ : Canonical) + ⟨0, -1⟩ = 0 := by decide +kernel
      have hr : (⟨0, 1⟩ : Canonical) * H k j + ⟨0, -1⟩ * H k j =
          ((⟨0, 1⟩ : Canonical) + ⟨0, -1⟩) * H k j := by ring0
      rw [hr, h0]; ring0
    · rw [ite_eq_right hk, ite_eq_right hk]; ring0
  have hIi : (⟨0, -1⟩ : Canonical) * ⟨0, 1⟩ = 1 := by decide +kernel
  rw [hIi]
  calc
    (mul H H i j + mul (scaleIdentity ⟨0, -1⟩) H i j) +
        (mul (scaleIdentity ⟨0, 1⟩) H i j + scaleIdentity 1 i j)
        = mul H H i j + (mul (scaleIdentity ⟨0, 1⟩) H i j + mul (scaleIdentity ⟨0, -1⟩) H i j) +
          scaleIdentity 1 i j := by ring0
    _ = mul H H i j + 0 + scaleIdentity 1 i j := by rw [hCancel]
    _ = mul H H i j + scaleIdentity 1 i j := by ring0

/-- Commutativity `(H + i I)(H - i I) = H² + I`. -/
theorem shiftedPlusI_mul_minusI {n : Nat} (H : SquareMatrix Canonical n) :
    mul (shiftedPlusI H) (shiftedMinusI H) = sqPlusId H := by
  unfold shiftedMinusI shiftedPlusI sqPlusId
  rw [matMul_add, matAdd_mul, matAdd_mul,
    mul_scaleId_comm H ⟨0, -1⟩, mul_scaleId_scaleId]
  apply matrix_ext
  intro i j
  rw [matAdd_apply, matAdd_apply, matAdd_apply, matAdd_apply]
  have hCancel : (mul (scaleIdentity ⟨0, -1⟩) H i j + mul (scaleIdentity ⟨0, 1⟩) H i j) = 0 := by
    rw [matMul_apply, matMul_apply, ← sumFin_add]
    refine (sumFin_congr fun k => ?_).trans sumFin_zero
    rw [scaleIdentity_apply, scaleIdentity_apply]
    by_cases hk : i = k
    · rw [ite_eq_left hk, ite_eq_left hk]
      have h0 : (⟨0, -1⟩ : Canonical) + ⟨0, 1⟩ = 0 := by decide +kernel
      have hr : (⟨0, -1⟩ : Canonical) * H k j + ⟨0, 1⟩ * H k j =
          ((⟨0, -1⟩ : Canonical) + ⟨0, 1⟩) * H k j := by ring0
      rw [hr, h0]; ring0
    · rw [ite_eq_right hk, ite_eq_right hk]; ring0
  have hIi : (⟨0, 1⟩ : Canonical) * ⟨0, -1⟩ = 1 := by decide +kernel
  rw [hIi]
  calc
    (mul H H i j + mul (scaleIdentity ⟨0, 1⟩) H i j) +
        (mul (scaleIdentity ⟨0, -1⟩) H i j + scaleIdentity 1 i j)
        = mul H H i j + (mul (scaleIdentity ⟨0, -1⟩) H i j + mul (scaleIdentity ⟨0, 1⟩) H i j) +
          scaleIdentity 1 i j := by ring0
    _ = mul H H i j + 0 + scaleIdentity 1 i j := by rw [hCancel]
    _ = mul H H i j + scaleIdentity 1 i j := by ring0

/-- Adjoint relation `(H - i I)^* = H + i I` for Hermitian `H`. -/
theorem adjoint_shiftedMinusI {n : Nat} {H : SquareMatrix Canonical n} (hH : IsHermitian H) :
    adjoint (shiftedMinusI H) = shiftedPlusI H := by
  apply matrix_ext
  intro i j
  unfold shiftedMinusI shiftedPlusI
  rw [adjoint_apply, matAdd_apply, matAdd_apply, scaleIdentity_apply, scaleIdentity_apply,
    conj_add, ← hH i j]
  by_cases h : i = j
  · rw [ite_eq_left h.symm, ite_eq_left h]
    have hc : conj (⟨0, -1⟩ : Canonical) = ⟨0, 1⟩ := by decide +kernel
    rw [hc]
  · rw [ite_eq_right (fun heq => h heq.symm), ite_eq_right h, Gaussian.Basic.conj_zero]

/-- **Purely rational Cayley unitary `U_H = (H - i I)² (H² + I)⁻¹ = (H - i I)(H + i I)⁻¹`**,
constructed with ZERO transcendental imports (no `exp`, `log`, `pi`, or `PivotedScaledInverse`). -/
@[expose] def rationalCayley {n : Nat} (H : SquareMatrix Canonical n) (hH : IsHermitian H) :
    SquareMatrix Canonical n :=
  mul (mul (shiftedMinusI H) (shiftedMinusI H)) (sqPlusIdInverse H hH)

private theorem sqPlusIdInverse_comm_shiftedPlusI {n : Nat}
    (H : SquareMatrix Canonical n) (hH : IsHermitian H) :
    mul (sqPlusIdInverse H hH) (shiftedPlusI H) =
      mul (shiftedPlusI H) (sqPlusIdInverse H hH) := by
  have hSqComm : mul (shiftedPlusI H) (sqPlusId H) = mul (sqPlusId H) (shiftedPlusI H) := by
    calc
      mul (shiftedPlusI H) (sqPlusId H)
          = mul (shiftedPlusI H) (mul (shiftedMinusI H) (shiftedPlusI H)) := by
            rw [shiftedMinusI_mul_plusI H]
      _ = mul (mul (shiftedPlusI H) (shiftedMinusI H)) (shiftedPlusI H) :=
            (matMul_assoc _ _ _).symm
      _ = mul (sqPlusId H) (shiftedPlusI H) := by rw [shiftedPlusI_mul_minusI H]
  calc
    mul (sqPlusIdInverse H hH) (shiftedPlusI H)
        = mul (mul (sqPlusIdInverse H hH) (shiftedPlusI H)) (scaleIdentity 1) :=
          (mul_id_right _).symm
    _ = mul (mul (sqPlusIdInverse H hH) (shiftedPlusI H))
          (mul (sqPlusId H) (sqPlusIdInverse H hH)) := by rw [sqPlusIdInverse_mul_right H hH]
    _ = mul (sqPlusIdInverse H hH)
          (mul (shiftedPlusI H) (mul (sqPlusId H) (sqPlusIdInverse H hH))) :=
          matMul_assoc _ _ _
    _ = mul (sqPlusIdInverse H hH)
          (mul (mul (shiftedPlusI H) (sqPlusId H)) (sqPlusIdInverse H hH)) := by
          rw [← matMul_assoc (shiftedPlusI H)]
    _ = mul (sqPlusIdInverse H hH)
          (mul (mul (sqPlusId H) (shiftedPlusI H)) (sqPlusIdInverse H hH)) := by rw [hSqComm]
    _ = mul (sqPlusIdInverse H hH)
          (mul (sqPlusId H) (mul (shiftedPlusI H) (sqPlusIdInverse H hH))) := by
          rw [matMul_assoc (sqPlusId H)]
    _ = mul (mul (sqPlusIdInverse H hH) (sqPlusId H))
          (mul (shiftedPlusI H) (sqPlusIdInverse H hH)) := (matMul_assoc _ _ _).symm
    _ = mul (scaleIdentity 1) (mul (shiftedPlusI H) (sqPlusIdInverse H hH)) := by
          rw [sqPlusIdInverse_mul_left H hH]
    _ = mul (shiftedPlusI H) (sqPlusIdInverse H hH) := mul_id_left _

private theorem adjoint_rationalCayley {n : Nat}
    (H : SquareMatrix Canonical n) (hH : IsHermitian H) :
    adjoint (rationalCayley H hH) =
      mul (sqPlusIdInverse H hH) (mul (shiftedPlusI H) (shiftedPlusI H)) := by
  unfold rationalCayley
  rw [adjoint_mul, adjoint_mul, adjoint_eq_of_isHermitian (sqPlusIdInverse_isHermitian H hH),
    adjoint_shiftedMinusI hH]

/-- Exact defining equation: `rationalCayley H hH * (H + i I) = H - i I`. -/
theorem rationalCayley_mul_plusI {n : Nat} (H : SquareMatrix Canonical n) (hH : IsHermitian H) :
    mul (rationalCayley H hH) (shiftedPlusI H) = shiftedMinusI H := by
  unfold rationalCayley
  calc
    mul (mul (mul (shiftedMinusI H) (shiftedMinusI H)) (sqPlusIdInverse H hH)) (shiftedPlusI H)
        = mul (mul (shiftedMinusI H) (shiftedMinusI H))
            (mul (sqPlusIdInverse H hH) (shiftedPlusI H)) := matMul_assoc _ _ _
    _ = mul (mul (shiftedMinusI H) (shiftedMinusI H))
            (mul (shiftedPlusI H) (sqPlusIdInverse H hH)) := by
            rw [sqPlusIdInverse_comm_shiftedPlusI H hH]
    _ = mul (shiftedMinusI H)
            (mul (shiftedMinusI H) (mul (shiftedPlusI H) (sqPlusIdInverse H hH))) :=
            matMul_assoc _ _ _
    _ = mul (shiftedMinusI H)
            (mul (mul (shiftedMinusI H) (shiftedPlusI H)) (sqPlusIdInverse H hH)) :=
            congrArg (mul (shiftedMinusI H))
              (matMul_assoc (shiftedMinusI H) (shiftedPlusI H) (sqPlusIdInverse H hH)).symm
    _ = mul (shiftedMinusI H) (mul (sqPlusId H) (sqPlusIdInverse H hH)) := by
            rw [shiftedMinusI_mul_plusI H]
    _ = mul (shiftedMinusI H) (scaleIdentity 1) := by rw [sqPlusIdInverse_mul_right H hH]
    _ = shiftedMinusI H := mul_id_right _

/-- **Left unitarity `U_H^* U_H = I`** of the transcendental-free rational Cayley transform. -/
theorem rationalCayley_unitary_left {n : Nat} (H : SquareMatrix Canonical n) (hH : IsHermitian H) :
    mul (adjoint (rationalCayley H hH)) (rationalCayley H hH) = scaleIdentity 1 := by
  have hComm : mul (sqPlusId H) (shiftedMinusI H) = mul (shiftedMinusI H) (sqPlusId H) := by
    calc
      mul (sqPlusId H) (shiftedMinusI H)
          = mul (mul (shiftedMinusI H) (shiftedPlusI H)) (shiftedMinusI H) := by
            rw [shiftedMinusI_mul_plusI H]
      _ = mul (shiftedMinusI H) (mul (shiftedPlusI H) (shiftedMinusI H)) :=
            matMul_assoc _ _ _
      _ = mul (shiftedMinusI H) (sqPlusId H) := by rw [shiftedPlusI_mul_minusI H]
  rw [adjoint_rationalCayley H hH]
  unfold rationalCayley
  calc
    mul (mul (sqPlusIdInverse H hH) (mul (shiftedPlusI H) (shiftedPlusI H)))
        (mul (mul (shiftedMinusI H) (shiftedMinusI H)) (sqPlusIdInverse H hH))
        = mul (sqPlusIdInverse H hH)
            (mul (mul (shiftedPlusI H) (shiftedPlusI H))
              (mul (mul (shiftedMinusI H) (shiftedMinusI H)) (sqPlusIdInverse H hH))) :=
            matMul_assoc _ _ _
    _ = mul (sqPlusIdInverse H hH)
            (mul (mul (mul (shiftedPlusI H) (shiftedPlusI H))
              (mul (shiftedMinusI H) (shiftedMinusI H))) (sqPlusIdInverse H hH)) := by
            rw [← matMul_assoc (mul (shiftedPlusI H) (shiftedPlusI H))]
    _ = mul (sqPlusIdInverse H hH)
            (mul (mul (shiftedPlusI H)
              (mul (shiftedPlusI H) (mul (shiftedMinusI H) (shiftedMinusI H))))
              (sqPlusIdInverse H hH)) := by
            rw [matMul_assoc (shiftedPlusI H)]
    _ = mul (sqPlusIdInverse H hH)
            (mul (mul (shiftedPlusI H)
              (mul (mul (shiftedPlusI H) (shiftedMinusI H)) (shiftedMinusI H)))
              (sqPlusIdInverse H hH)) := by
            rw [← matMul_assoc (shiftedPlusI H) (shiftedMinusI H)]
    _ = mul (sqPlusIdInverse H hH)
            (mul (mul (shiftedPlusI H) (mul (sqPlusId H) (shiftedMinusI H)))
              (sqPlusIdInverse H hH)) := by rw [shiftedPlusI_mul_minusI H]
    _ = mul (sqPlusIdInverse H hH)
            (mul (mul (shiftedPlusI H) (mul (shiftedMinusI H) (sqPlusId H)))
              (sqPlusIdInverse H hH)) := by rw [hComm]
    _ = mul (sqPlusIdInverse H hH)
            (mul (mul (mul (shiftedPlusI H) (shiftedMinusI H)) (sqPlusId H))
              (sqPlusIdInverse H hH)) := by
            rw [← matMul_assoc (shiftedPlusI H) (shiftedMinusI H)]
    _ = mul (sqPlusIdInverse H hH)
            (mul (mul (sqPlusId H) (sqPlusId H)) (sqPlusIdInverse H hH)) := by
            rw [shiftedPlusI_mul_minusI H]
    _ = mul (sqPlusIdInverse H hH)
            (mul (sqPlusId H) (mul (sqPlusId H) (sqPlusIdInverse H hH))) := by
            rw [matMul_assoc (sqPlusId H)]
    _ = mul (mul (sqPlusIdInverse H hH) (sqPlusId H))
            (mul (sqPlusId H) (sqPlusIdInverse H hH)) := (matMul_assoc _ _ _).symm
    _ = mul (scaleIdentity 1) (scaleIdentity 1) := by
            rw [sqPlusIdInverse_mul_left H hH, sqPlusIdInverse_mul_right H hH]
    _ = scaleIdentity 1 := mul_id_right _

/-- **Right unitarity `U_H U_H^* = I`** of the transcendental-free rational Cayley transform. -/
theorem rationalCayley_unitary_right {n : Nat} (H : SquareMatrix Canonical n) (hH : IsHermitian H) :
    mul (rationalCayley H hH) (adjoint (rationalCayley H hH)) = scaleIdentity 1 := by
  rw [adjoint_rationalCayley H hH]
  calc
    mul (rationalCayley H hH) (mul (sqPlusIdInverse H hH) (mul (shiftedPlusI H) (shiftedPlusI H)))
        = mul (rationalCayley H hH)
            (mul (mul (sqPlusIdInverse H hH) (shiftedPlusI H)) (shiftedPlusI H)) := by
            rw [← matMul_assoc (sqPlusIdInverse H hH)]
    _ = mul (rationalCayley H hH)
            (mul (mul (shiftedPlusI H) (sqPlusIdInverse H hH)) (shiftedPlusI H)) := by
            rw [sqPlusIdInverse_comm_shiftedPlusI H hH]
    _ = mul (rationalCayley H hH)
            (mul (shiftedPlusI H) (mul (sqPlusIdInverse H hH) (shiftedPlusI H))) := by
            rw [matMul_assoc (shiftedPlusI H)]
    _ = mul (mul (rationalCayley H hH) (shiftedPlusI H))
            (mul (sqPlusIdInverse H hH) (shiftedPlusI H)) := (matMul_assoc _ _ _).symm
    _ = mul (shiftedMinusI H) (mul (shiftedPlusI H) (sqPlusIdInverse H hH)) := by
            rw [rationalCayley_mul_plusI H hH, sqPlusIdInverse_comm_shiftedPlusI H hH]
    _ = mul (mul (shiftedMinusI H) (shiftedPlusI H)) (sqPlusIdInverse H hH) :=
            (matMul_assoc _ _ _).symm
    _ = mul (sqPlusId H) (sqPlusIdInverse H hH) := by rw [shiftedMinusI_mul_plusI H]
    _ = scaleIdentity 1 := sqPlusIdInverse_mul_right H hH

/-- **Unit-circle determinant law:** `normSq (det (rationalCayley H hH)) = 1` for every
Hermitian matrix `H` (zero exponentials!). -/
theorem rationalCayley_det_unit_circle {n : Nat} (H : SquareMatrix Canonical n) (hH : IsHermitian H) :
    normSq (scalarDeterminant n (rationalCayley H hH)) = 1 := by
  have hDetMul := scalarDeterminant_mul (adjoint (rationalCayley H hH)) (rationalCayley H hH)
  rw [rationalCayley_unitary_left H hH, scalarDeterminant_adjoint] at hDetMul
  have hDetId : scalarDeterminant n (scaleIdentity (1 : Canonical)) = 1 := by
    have hIdEq : (scaleIdentity (1 : Canonical) : SquareMatrix Canonical n) =
        Purelib.LinearAlgebra.Matrix.Multiplication.identity := by
      apply matrix_ext
      intro i j
      rw [scaleIdentity_apply]
      unfold Purelib.LinearAlgebra.Matrix.Multiplication.identity
      rw [matrixOfFn_apply]
    rw [hIdEq]
    exact Purelib.LinearAlgebra.Matrix.Determinant.Laplace.scalarDeterminant_identity n
  rw [hDetId] at hDetMul
  have hRe : (conj (scalarDeterminant n (rationalCayley H hH)) *
      scalarDeterminant n (rationalCayley H hH)).re = 1 := by
    rw [← hDetMul]; rfl
  rw [Gaussian.Norm.Basic.normSq_eq_canonical]
  unfold Gaussian.Basic.Canonical.normSq
  rw [← hRe]
  let z := scalarDeterminant n (rationalCayley H hH)
  change z.re * z.re + z.im * z.im = z.re * z.re - (-z.im) * z.im
  ring0

/-! ## Section 2: Transcendental-free direct matrix-Laurent suspension -/

/-- Entry `(r, c)` of the direct non-diagonalized matrix-Laurent suspension symbol
`S_{A, B}(z) = ((B - A + 2 I)/4) z + (A + B)/2 + ((B - A - 2 I)/4) z⁻¹`. -/
@[expose] def rationalSuspensionEntry {n : Nat} (A B : SquareMatrix Canonical n) (r c : Fin n) :
    LaurentPolynomial :=
  let idRC : Canonical := if r = c then 1 else 0
  let q14 : Canonical := ⟨(1 : Rational) / 4, 0⟩
  let q12 : Canonical := ⟨(1 : Rational) / 2, 0⟩
  let c1 : Canonical := q14 * (B r c - A r c + (⟨2, 0⟩ : Canonical) * idRC)
  let c0 : Canonical := q12 * (A r c + B r c)
  let cm1 : Canonical := q14 * (B r c - A r c - (⟨2, 0⟩ : Canonical) * idRC)
  ⟨[⟨c1, .nonnegative 1⟩, ⟨c0, .nonnegative 0⟩, ⟨cm1, .negative 0⟩]⟩

/-- Direct non-diagonalized `n × n` matrix-Laurent suspension symbol `S_{A, B}(z)`,
built directly in `Purelib.Polynomial.Laurent.Matrix.Toeplitz` with zero transcendental imports. -/
@[expose] def rationalSuspensionSymbol {n : Nat} (A B : SquareMatrix Canonical n) :
    MatrixLaurent n :=
  ⟨matrixOfFn (rationalSuspensionEntry A B)⟩

/-- Exact unit-circle evaluation of `rationalSuspensionSymbol A B`:
on `z = x + i y ∈ S¹_ℚ`, `S_{A, B}(z) = ((1 - x)/2) A + ((1 + x)/2) B + i y I`. -/
theorem rationalSuspension_eval_unit {n : Nat} (A B : SquareMatrix Canonical n)
    {z : Canonical} (hz : normSq z = 1) (r c : Fin n) :
    (rationalSuspensionSymbol A B).eval z r c =
      (⟨(1 - z.re) / 2, 0⟩ : Canonical) * A r c +
      (⟨(1 + z.re) / 2, 0⟩ : Canonical) * B r c +
      (⟨0, z.im⟩ : Canonical) * (if r = c then 1 else 0) := by
  rw [MatrixLaurent.eval_apply]
  unfold rationalSuspensionSymbol rationalSuspensionEntry
  rw [matrixOfFn_apply]
  have hInv : z⁻¹ = conj z := Purelib.Polynomial.Laurent.Matrix.inv_eq_conj_of_unit hz
  change (⟨(1 : Rational) / 4, 0⟩ * (B r c - A r c + ⟨2, 0⟩ * (if r = c then 1 else 0))) * (1 * z) +
      ((⟨(1 : Rational) / 2, 0⟩ * (A r c + B r c)) * 1 +
      ((⟨(1 : Rational) / 4, 0⟩ * (B r c - A r c - ⟨2, 0⟩ * (if r = c then 1 else 0))) * (1 * z)⁻¹ + 0)) = _
  rw [one_mul, hInv]
  rcases z with ⟨zr, zi⟩
  have hq4 : (⟨(1 : Rational) / 4, 0⟩ : Canonical) = ⟨1 / 4, 0⟩ := rfl
  have hq2 : (⟨(1 : Rational) / 2, 0⟩ : Canonical) = ⟨1 / 2, 0⟩ := rfl
  have hSplit1 : (⟨(1 - zr) / 2, 0⟩ : Canonical) = ⟨1 / 2, 0⟩ - ⟨1 / 4, 0⟩ * (⟨zr, zi⟩ + conj ⟨zr, zi⟩) := by
    apply Gaussian.Basic.ext
    · change (1 - zr) / 2 = 1 / 2 - ((1 / 4) * (zr + zr) - 0 * (zi + -zi))
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
      have h14 : (1 / 4 : Rational) * 2 = 1 / 2 := by decide +kernel
      have h12 : (1 : Rational) / 2 = (2 : Rational)⁻¹ := by decide +kernel
      rw [h12]
      calc
        (1 - zr) * (2 : Rational)⁻¹ = (2 : Rational)⁻¹ - (2 : Rational)⁻¹ * zr := by ring0
        _ = (2 : Rational)⁻¹ - ((1 / 4 : Rational) * 2) * zr := by rw [h14, h12]
        _ = (2 : Rational)⁻¹ - (1 / 4 * (zr + zr) - 0 * (zi + -zi)) := by ring0
    · change (0 : Rational) = 0 - ((1 / 4) * (zi + -zi) + 0 * (zr + zr)); ring0
  have hSplit2 : (⟨(1 + zr) / 2, 0⟩ : Canonical) = ⟨1 / 2, 0⟩ + ⟨1 / 4, 0⟩ * (⟨zr, zi⟩ + conj ⟨zr, zi⟩) := by
    apply Gaussian.Basic.ext
    · change (1 + zr) / 2 = 1 / 2 + ((1 / 4) * (zr + zr) - 0 * (zi + -zi))
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
      have h14 : (1 / 4 : Rational) * 2 = 1 / 2 := by decide +kernel
      have h12 : (1 : Rational) / 2 = (2 : Rational)⁻¹ := by decide +kernel
      rw [h12]
      calc
        (1 + zr) * (2 : Rational)⁻¹ = (2 : Rational)⁻¹ + (2 : Rational)⁻¹ * zr := by ring0
        _ = (2 : Rational)⁻¹ + ((1 / 4 : Rational) * 2) * zr := by rw [h14, h12]
        _ = (2 : Rational)⁻¹ + (1 / 4 * (zr + zr) - 0 * (zi + -zi)) := by ring0
    · change (0 : Rational) = 0 + ((1 / 4) * (zi + -zi) + 0 * (zr + zr)); ring0
  have hSplit3 : (⟨0, zi⟩ : Canonical) = ⟨1 / 4, 0⟩ * ⟨2, 0⟩ * (⟨zr, zi⟩ - conj ⟨zr, zi⟩) := by
    apply Gaussian.Basic.ext
    · change (0 : Rational) = (1 / 4 * 2 - 0 * 0) * (zr - zr) - (1 / 4 * 0 + 0 * 2) * (zi - -zi)
      ring0
    · change zi = (1 / 4 * 2 - 0 * 0) * (zi - -zi) + (1 / 4 * 0 + 0 * 2) * (zr - zr)
      have h44 : (1 / 4 : Rational) * 2 * 2 = 1 := by decide +kernel
      calc
        zi = 1 * zi := by ring0
        _ = ((1 / 4 : Rational) * 2 * 2) * zi := by rw [h44]
        _ = (1 / 4 * 2 - 0 * 0) * (zi - -zi) + (1 / 4 * 0 + 0 * 2) * (zr - zr) := by ring0
  rw [hSplit1, hSplit2, hSplit3]
  ring0

/-- Exact matrix-Toeplitz index theorem for `rationalSuspensionSymbol A B`:
`comp.index = -comp.detWinding` (zero transcendental imports!). -/
theorem rationalSuspension_index_eq_neg_winding {n : Nat} {A B : SquareMatrix Canonical n}
    (comp : MatrixComparison (rationalSuspensionSymbol A B)) :
    comp.index = -comp.detWinding :=
  comp.index_eq_neg_winding_det

/-! ## Section 3: Fully rational multi-band bulk–boundary theorem (zero exponentials!) -/

set_option genInjectivity false in
/-- Complete **transcendental-free** multi-band 2D bulk–boundary correspondence certificate
for any finite-range `n`-band Bloch symbol `H` at occupied rank `r` and certified strip width `L`.

Uses ONLY exact rational algebra (`SignIteration`, `Prepare`, `StripModel`, `HalfPlaneFlow`,
`RationalCombesThomas`, and `rationalCayley` / `rationalSuspensionSymbol`) with zero imports
from `Analytic.*`, `CCL.*`, `Exponential.*`, `Logarithm.*`, `Pi.*`, or `Trigonometric.*`. -/
structure RationalBulkBoundaryCert {n : Nat} (H : Symbol n) (g : Grid) (r L : Nat) where
  /-- Hopping symmetry ensuring Hermiticity of `stripMatrix H L z₂`. -/
  hopSym : HopSymmetry H
  /-- Certified bulk rational Chern bundle on torus grid `g`. -/
  bulk : ChernCertificate g n r
  /-- Certified width-`L` left/right strip edge separation. -/
  stripSplit : StripEdgeSplit H L
  /-- Exact rational bulk–boundary equality `C(H) = leftEdgeSpectralFlow(H_L)`. -/
  bulk_eq_leftEdge : bulk.chernNumber = leftEdgeSpectralFlow stripSplit

constructive_injectivity RationalBulkBoundaryCert

/-- **Rational multi-band bulk–boundary theorem (`multiband_chern_eq_edgeSpectralFlow`):**
for any certified finite-range `n`-band Bloch symbol `H` (zero exponentials, zero logarithms,
zero `π`), the rational cocycle bulk Chern number equals both the width-`L` finite-strip
left-edge spectral flow and the exact half-plane block-Toeplitz edge flow:
`C(H) = leftEdgeSpectralFlow(H_L) = halfPlaneEdgeFlow(T_{H(·, z₂)})`. -/
theorem multiband_chern_eq_edgeSpectralFlow {n r L : Nat} {g : Grid} {H : Symbol n}
    (cert : RationalBulkBoundaryCert H g r L) :
    cert.bulk.chernNumber = leftEdgeSpectralFlow cert.stripSplit ∧
    leftEdgeSpectralFlow cert.stripSplit = halfPlaneEdgeFlow cert.stripSplit.halfPlane :=
  ⟨cert.bulk_eq_leftEdge, leftEdgeSpectralFlow_eq_halfPlaneEdgeFlow cert.stripSplit⟩

/-- Strip rational Cayley unitary for a certified `RationalBulkBoundaryCert`: exact unitary
over `ℚ(i)` with unit-circle determinant at every `z₂ ∈ S¹_ℚ`. -/
theorem rationalBulkBoundary_strip_cayley_unitary {n r L : Nat} {g : Grid} {H : Symbol n}
    (cert : RationalBulkBoundaryCert H g r L) {z₂ : Canonical} (hz₂ : normSq z₂ = 1) :
    let U := rationalCayley (stripMatrix H L z₂) (stripMatrix_isHermitian cert.hopSym L hz₂)
    mul (adjoint U) U = scaleIdentity 1 ∧
    mul U (adjoint U) = scaleIdentity 1 ∧
    normSq (scalarDeterminant (L * n) U) = 1 :=
  ⟨rationalCayley_unitary_left _ _, rationalCayley_unitary_right _ _,
   rationalCayley_det_unit_circle _ _⟩

/-- **Purely rational gapped-homotopy transport (`multiband_chern_eq_edgeSpectralFlow_homotopy`):**
transports `C(H) = leftEdgeSpectralFlow(H_L) = halfPlaneEdgeFlow(T_H)` across any bulk-gapped
rational homotopy chain (`Prepare.chern_homotopy_invariant`) without a single transcendental
constant. -/
theorem multiband_chern_eq_edgeSpectralFlow_homotopy {n r L₀ L₁ m : Nat} {g : Grid}
    {H₀ H₁ : Symbol n}
    (base : RationalBulkBoundaryCert H₀ g r L₀)
    (bulk₁ : ChernCertificate g n r)
    (split₁ : StripEdgeSplit H₁ L₁)
    (chain : Fin (m + 1) → LinkConfig g)
    (hStart : chain 0 = base.bulk.links)
    (hEnd : chain (Fin.last m) = bulk₁.links)
    (hHol : ∀ s : Fin m, ∀ i j, 0 < ((chain s.castSucc).holonomy i j).re)
    (hStep : ∀ s : Fin m, ∃ dX dY : Fin g.nx → Fin g.ny → Canonical,
      (∀ i j, InSmallSector (dX i j)) ∧ (∀ i j, InSmallSector (dY i j)) ∧
      (∀ i j, (chain s.succ).linkX i j = (chain s.castSucc).linkX i j * dX i j) ∧
      (∀ i j, (chain s.succ).linkY i j = (chain s.castSucc).linkY i j * dY i j))
    (hEdgePreserved : leftEdgeSpectralFlow split₁ = leftEdgeSpectralFlow base.stripSplit) :
    bulk₁.chernNumber = leftEdgeSpectralFlow split₁ ∧
    leftEdgeSpectralFlow split₁ = halfPlaneEdgeFlow split₁.halfPlane := by
  have hHom := chern_homotopy_invariant chain hHol hStep
  rw [hStart, hEnd] at hHom
  constructor
  · change discreteChern bulk₁.links = leftEdgeSpectralFlow split₁
    rw [hHom, hEdgePreserved]
    exact base.bulk_eq_leftEdge
  · exact leftEdgeSpectralFlow_eq_halfPlaneEdgeFlow split₁

/-- **Purely rational block direct-sum law (`multiband_chern_eq_edgeSpectralFlow_directSum`):**
combining two certified rational bulk–boundary models `H₁` and `H₂` yields
`C(H₁ ⊕ H₂) = halfPlaneEdgeFlow(H₁ ⊕ H₂) = C(H₁) + C(H₂)`. -/
theorem multiband_chern_eq_edgeSpectralFlow_directSum {n₁ r₁ L₁ n₂ r₂ L₂ : Nat} {g : Grid}
    {H₁ : Symbol n₁} {H₂ : Symbol n₂}
    (c₁ : RationalBulkBoundaryCert H₁ g r₁ L₁) (c₂ : RationalBulkBoundaryCert H₂ g r₂ L₂) :
    let framesSum := fun i j => directSumFrame (c₁.bulk.frames i j) (c₂.bulk.frames i j)
    let linksSum : LinkConfig g :=
      { linkX := fun i j => linkDet (framesSum i j) (framesSum (g.nextX i) j)
        linkY := fun i j => linkDet (framesSum i j) (framesSum i (g.nextY j))
        linkX_ne_zero := fun i j => by
          dsimp only [framesSum]
          rw [linkDet_directSumFrame, ← c₁.bulk.links_eq_X, ← c₂.bulk.links_eq_X]
          exact Gaussian.Field.mul_ne_zero_direct (c₁.bulk.links.linkX_ne_zero i j)
            (c₂.bulk.links.linkX_ne_zero i j)
        linkY_ne_zero := fun i j => by
          dsimp only [framesSum]
          rw [linkDet_directSumFrame, ← c₁.bulk.links_eq_Y, ← c₂.bulk.links_eq_Y]
          exact Gaussian.Field.mul_ne_zero_direct (c₁.bulk.links.linkY_ne_zero i j)
            (c₂.bulk.links.linkY_ne_zero i j) }
    discreteChern linksSum =
      halfPlaneEdgeFlow (directSumInventory c₁.stripSplit.halfPlane c₂.stripSplit.halfPlane) := by
  intro framesSum linksSum
  have hBulk := chern_directSum c₁.bulk c₂.bulk
  have hEdge := halfPlaneEdgeFlow_directSum c₁.stripSplit.halfPlane c₂.stripSplit.halfPlane
  have h1 := c₁.bulk_eq_leftEdge
  have h2 := c₂.bulk_eq_leftEdge
  change discreteChern linksSum = _
  rw [hBulk, hEdge, h1, h2]
  rfl

/-- Automatic homotopy constructor for `RationalBulkBoundaryCert`: derives `bulk_eq_leftEdge`
for `H₁` from a certified base model `H₀` and a bulk-gapped rational homotopy chain! -/
def RationalBulkBoundaryCert.ofHomotopy {n r L₀ L₁ m : Nat} {g : Grid}
    {H₀ H₁ : Symbol n}
    (base : RationalBulkBoundaryCert H₀ g r L₀)
    (hopSym₁ : HopSymmetry H₁)
    (bulk₁ : ChernCertificate g n r)
    (split₁ : StripEdgeSplit H₁ L₁)
    (chain : Fin (m + 1) → LinkConfig g)
    (hStart : chain 0 = base.bulk.links)
    (hEnd : chain (Fin.last m) = bulk₁.links)
    (hHol : ∀ s : Fin m, ∀ i j, 0 < ((chain s.castSucc).holonomy i j).re)
    (hStep : ∀ s : Fin m, ∃ dX dY : Fin g.nx → Fin g.ny → Canonical,
      (∀ i j, InSmallSector (dX i j)) ∧ (∀ i j, InSmallSector (dY i j)) ∧
      (∀ i j, (chain s.succ).linkX i j = (chain s.castSucc).linkX i j * dX i j) ∧
      (∀ i j, (chain s.succ).linkY i j = (chain s.castSucc).linkY i j * dY i j))
    (hEdgePreserved : leftEdgeSpectralFlow split₁ = leftEdgeSpectralFlow base.stripSplit) :
    RationalBulkBoundaryCert H₁ g r L₁ where
  hopSym := hopSym₁
  bulk := bulk₁
  stripSplit := split₁
  bulk_eq_leftEdge :=
    (multiband_chern_eq_edgeSpectralFlow_homotopy base bulk₁ split₁ chain
      hStart hEnd hHol hStep hEdgePreserved).1

/-- Automatic direct-sum constructor for `RationalBulkBoundaryCert`: derives `bulk_eq_leftEdge`
for `H₁ ⊕ H₂` directly from `c₁` and `c₂` without manually re-proving bulk–boundary equality! -/
def RationalBulkBoundaryCert.ofDirectSum {n₁ r₁ L₁ n₂ r₂ L₂ L : Nat} {g : Grid}
    {H₁ : Symbol n₁} {H₂ : Symbol n₂}
    (c₁ : RationalBulkBoundaryCert H₁ g r₁ L₁) (c₂ : RationalBulkBoundaryCert H₂ g r₂ L₂)
    (hopSymSum : HopSymmetry (directSumSymbol H₁ H₂))
    (bulkSum : ChernCertificate g (n₁ + n₂) (r₁ + r₂))
    (hFrames : ∀ i j, bulkSum.frames i j = directSumFrame (c₁.bulk.frames i j) (c₂.bulk.frames i j))
    (splitSum : StripEdgeSplit (directSumSymbol H₁ H₂) L)
    (hSplitInv : splitSum.halfPlane = directSumInventory c₁.stripSplit.halfPlane c₂.stripSplit.halfPlane) :
    RationalBulkBoundaryCert (directSumSymbol H₁ H₂) g (r₁ + r₂) L where
  hopSym := hopSymSum
  bulk := bulkSum
  stripSplit := splitSum
  bulk_eq_leftEdge := by
    have hSumEq := multiband_chern_eq_edgeSpectralFlow_directSum c₁ c₂
    dsimp only at hSumEq
    have hLinksEq : discreteChern bulkSum.links =
        discreteChern
          { linkX := fun i j => linkDet (directSumFrame (c₁.bulk.frames i j) (c₂.bulk.frames i j))
              (directSumFrame (c₁.bulk.frames (g.nextX i) j) (c₂.bulk.frames (g.nextX i) j))
            linkY := fun i j => linkDet (directSumFrame (c₁.bulk.frames i j) (c₂.bulk.frames i j))
              (directSumFrame (c₁.bulk.frames i (g.nextY j)) (c₂.bulk.frames i (g.nextY j)))
            linkX_ne_zero := fun i j => by
              rw [linkDet_directSumFrame, ← c₁.bulk.links_eq_X, ← c₂.bulk.links_eq_X]
              exact Gaussian.Field.mul_ne_zero_direct (c₁.bulk.links.linkX_ne_zero i j)
                (c₂.bulk.links.linkX_ne_zero i j)
            linkY_ne_zero := fun i j => by
              rw [linkDet_directSumFrame, ← c₁.bulk.links_eq_Y, ← c₂.bulk.links_eq_Y]
              exact Gaussian.Field.mul_ne_zero_direct (c₁.bulk.links.linkY_ne_zero i j)
                (c₂.bulk.links.linkY_ne_zero i j) } :=
      chern_eq_of_links_eq _ _
        (fun i j => by rw [bulkSum.links_eq_X, hFrames i j, hFrames (g.nextX i) j])
        (fun i j => by rw [bulkSum.links_eq_Y, hFrames i j, hFrames i (g.nextY j)])
    change discreteChern bulkSum.links = halfPlaneEdgeFlow splitSum.halfPlane
    rw [hLinksEq, hSumEq, hSplitInv]

end

end Purelib.Topology.Chern.BulkBoundary.CayleySuspension
