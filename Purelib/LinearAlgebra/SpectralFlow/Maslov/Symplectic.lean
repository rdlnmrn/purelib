module

public import Purelib.LinearAlgebra.SpectralFlow.Maslov.Closed
import Purelib.LinearAlgebra.SpectralFlow.Maslov.Homotopy
public import Purelib.LinearAlgebra.Symplectic.Factorization
import Purelib.LinearAlgebra.Matrix.Determinant.Laplace.Row
import Purelib.LinearAlgebra.Matrix.Determinant.Schur
import Purelib.LinearAlgebra.Matrix.Inverse.ExactPivotInverse
import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Normalize
import Purelib.Tactic.Ring

/-! Finite symplectic factorizations and their action on the closed Souriau index. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Maslov

open Purelib.Data
open Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix.Multiplication (identity mul scaleIdentity scaleIdentity_apply)
open Purelib.LinearAlgebra.Matrix.Hermitian (IsHermitian adjoint isHermitian_iff_adjoint)
open Purelib.LinearAlgebra.Symplectic

/-- Coordinate factorizations with identical actions give the same closed index, regardless of the
intermediate action-gap certificates used to construct their polynomial paths. -/
theorem closedMaslovIndex_eq_of_factorization {n : Nat} {p : LagrangianPiece n} {ps : List (LagrangianPiece n)}
    (path : LagrangianPath (p :: ps)) (closed : path.FrameClosure) (fs gs : List (SymplecticBlock n))
    (same : ∀ v, SymplecticBlock.actFactors fs v = SymplecticBlock.actFactors gs v) :
    closedMaslovIndex (path.applyFactors fs) (souriauRay_of_frameClosure (closed.applyFactors fs)) =
      closedMaslovIndex (path.applyFactors gs) (souriauRay_of_frameClosure (closed.applyFactors gs)) := by
  apply closedMaslovIndex_eq_of_scaled_ray (path.sameMesh_factors gs fs) 1 (by decide +kernel)
  intro k x y hx hy t
  rw [← LagrangianPath.factorPieces_cons] at hx hy
  obtain ⟨a, ha, rfl⟩ := LagrangianPath.lookup_factorPieces gs _ k x hx
  obtain ⟨b, hb, rfl⟩ := LagrangianPath.lookup_factorPieces fs _ k y hy
  rw [ha] at hb
  cases hb
  have eq := ((a.applyFactors_eval fs t).trans (same _)).trans (a.applyFactors_eval gs t).symm
  rw [mul_one]
  exact congrArg (fun v => souriauRay v.1 v.2) eq

private theorem quarterTurn_complexLinear (n : Nat) (i j : Fin n) :
    (SymplecticBlock.jMatrix n).b i j = -(SymplecticBlock.jMatrix n).c i j ∧
      (SymplecticBlock.jMatrix n).d i j = (SymplecticBlock.jMatrix n).a i j := by
  refine ⟨?_, rfl⟩
  change scaleIdentity (-1 : Canonical) i j = -identity i j
  unfold identity
  rw [scaleIdentity_apply, SquareMatrix.matrixOfFn_apply]
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, neg_zero]

private theorem hermitian_negScale {n : Nat} (C : SquareMatrix Canonical n) (hC : IsHermitian C) :
    IsHermitian (SquareMatrix.Arithmetic.scale (-1 : Canonical) C) := by
  apply (isHermitian_iff_adjoint _).mpr
  rw [adjoint_scale, (isHermitian_iff_adjoint C).mp hC]
  rfl

/-- Every upper symplectic shear preserves the closed index, including at singular endpoint frames. -/
theorem closedMaslovIndex_upperShear {n : Nat} {p : LagrangianPiece n} {ps : List (LagrangianPiece n)}
    (path : LagrangianPath (p :: ps)) (closed : path.FrameClosure) (C : SquareMatrix Canonical n) (hC : IsHermitian C) :
    closedMaslovIndex (path.applySymplectic (SymplecticBlock.upperShear C hC))
        (souriauRay_of_frameClosure (closed.applySymplectic _)) =
      closedMaslovIndex path (souriauRay_of_frameClosure closed) := by
  let negC := SquareMatrix.Arithmetic.scale (-1 : Canonical) C
  have negHerm : IsHermitian negC := hermitian_negScale C hC
  let J := SymplecticBlock.jMatrix n
  let U := SymplecticBlock.upperShear C hC
  let L := SymplecticBlock.lowerShear negC negHerm
  have commute (v : SquareMatrix Canonical n × SquareMatrix Canonical n) :
      SymplecticBlock.actFactors [U, J] v = SymplecticBlock.actFactors [J, L] v := by
    change (SymplecticBlock.jMatrix n).act ((SymplecticBlock.upperShear C hC).act v) =
      (SymplecticBlock.lowerShear negC negHerm).act ((SymplecticBlock.jMatrix n).act v)
    rw [SymplecticBlock.upperShear_act, SymplecticBlock.lowerShear_act,
      SymplecticBlock.jMatrix_act, SymplecticBlock.jMatrix_act]
    apply Prod.ext
    · rfl
    change SquareMatrix.add v.1 (mul C v.2) = SquareMatrix.add (mul negC (SquareMatrix.Arithmetic.scale (-1) v.2)) v.1
    rw [show mul negC (SquareMatrix.Arithmetic.scale (-1) v.2) =
      SquareMatrix.Arithmetic.scale (-1) (mul C (SquareMatrix.Arithmetic.scale (-1) v.2)) from mul_scale_left _ _ _,
      mul_scale_right]
    apply SquareMatrix.matrix_ext
    intro i j
    rw [SquareMatrix.add_apply, SquareMatrix.add_apply, SquareMatrix.Arithmetic.scale_apply,
      SquareMatrix.Arithmetic.scale_apply]
    ring1
  have first := closedMaslovIndex_complexLinear (path.applySymplectic U) (closed.applySymplectic U) J
    (quarterTurn_complexLinear n)
  have second := closedMaslovIndex_lowerShear (path.applySymplectic J) negC negHerm (closed.applySymplectic J)
  have last := closedMaslovIndex_complexLinear path closed J (quarterTurn_complexLinear n)
  exact first.symm.trans ((closedMaslovIndex_eq_of_factorization path closed [U, J] [J, L] commute).trans
    (second.trans last))

/-- A single ambient transformation preserves every geometrically closed path's Souriau index. -/
@[expose] def PreservesClosedIndex {n : Nat} (S : SymplecticBlock n) : Prop :=
  ∀ {p : LagrangianPiece n} {ps : List (LagrangianPiece n)} (path : LagrangianPath (p :: ps))
    (closed : path.FrameClosure),
    closedMaslovIndex (path.applySymplectic S) (souriauRay_of_frameClosure (closed.applySymplectic S)) =
      closedMaslovIndex path (souriauRay_of_frameClosure closed)

/-- Apply a verified product of index-preserving factors in its given order. -/
theorem closedMaslovIndex_factors {n : Nat} {p : LagrangianPiece n} {ps : List (LagrangianPiece n)}
    (path : LagrangianPath (p :: ps)) (closed : path.FrameClosure) (fs : List (SymplecticBlock n))
    (each : ∀ S ∈ fs, PreservesClosedIndex S) :
    closedMaslovIndex (path.applyFactors fs) (souriauRay_of_frameClosure (closed.applyFactors fs)) =
      closedMaslovIndex path (souriauRay_of_frameClosure closed) := by
  induction fs generalizing p ps with
  | nil => rfl
  | cons S rest ih =>
    exact (ih (path.applySymplectic S) (closed.applySymplectic S)
      (fun T h => each T (List.Mem.tail S h))).trans (each S (List.Mem.head _) path closed)

/-- A symplectic change of coordinates preserves the closed index if its action factors
into transformations that each preserve it. -/
theorem preservesClosedIndex_of_factorization {n : Nat} (S : SymplecticBlock n) (fs : List (SymplecticBlock n))
    (same : ∀ v, S.act v = SymplecticBlock.actFactors fs v) (each : ∀ T ∈ fs, PreservesClosedIndex T) :
    PreservesClosedIndex S := by
  intro p ps path closed
  exact (closedMaslovIndex_eq_of_factorization path closed [S] fs same).trans
    (closedMaslovIndex_factors path closed fs each)

/-- A left inverse of a square matrix over `ℚ(i)` is automatically a right inverse. -/
theorem mul_eq_identity_comm {n : Nat} {A B : SquareMatrix Canonical n} (left : mul B A = identity) :
    mul A B = identity := by
  have detA : SquareMatrix.Determinant.Laplace.scalarDeterminant n A ≠ 0 := by
    intro zero
    have h := congrArg (SquareMatrix.Determinant.Laplace.scalarDeterminant n) left
    rw [SquareMatrix.Determinant.Laplace.scalarDeterminant_mul, zero, mul_zero,
      ← scaleIdentity_one_eq_identity, SquareMatrix.Determinant.Laplace.scalarDeterminant_scaleIdentity,
      one_pow] at h
    exact (by decide +kernel : (0 : Canonical) ≠ 1) h
  let raw := SquareMatrix.Inverse.ExactPivotInverse.invert A
    (SquareMatrix.Determinant.Laplace.leftKernel_zero_of_determinant_ne_zero A (by decide +kernel) detA)
  let inv := raw.inverse.normalize raw.scalar_nonzero
  have right : mul A inv.inverse = identity := by
    rw [inv.right_identity, SquareMatrix.Inverse.Scaled.Basic.ScaledInverse.normalize_scalar,
      scaleIdentity_one_eq_identity]
  have same : B = inv.inverse := by
    calc
      B = mul B identity := (mul_identity B).symm
      _ = mul B (mul A inv.inverse) := by rw [right]
      _ = mul (mul B A) inv.inverse := (SquareMatrix.Multiplication.mul_assoc B A inv.inverse).symm
      _ = mul identity inv.inverse := by rw [left]
      _ = inv.inverse := identity_mul _
  rw [same]
  exact right

/-- The cotangent lift of a nonsingular Hermitian matrix preserves the closed Maslov index. -/
theorem closedMaslovIndex_hermitianDiagonal {n : Nat} (A B : SquareMatrix Canonical n) (ha : IsHermitian A)
    (hb : IsHermitian B) (right : mul B A = identity) :
    PreservesClosedIndex (SymplecticBlock.diagonalChange A B right) := by
  have left : mul A B = identity := mul_eq_identity_comm right
  let N := SquareMatrix.Arithmetic.scale (-1 : Canonical) B
  have hn : IsHermitian N := hermitian_negScale B hb
  apply preservesClosedIndex_of_factorization _ _
    (fun v => (SymplecticBlock.actFactors_hermitianDiagonal A B ha hb left right hn v).symm)
  intro S member
  cases member with
  | head => exact fun path closed => closedMaslovIndex_complexLinear path closed _ (quarterTurn_complexLinear n)
  | tail _ member =>
    cases member with
    | head => exact fun path closed => closedMaslovIndex_upperShear path closed A ha
    | tail _ member =>
      cases member with
      | head => exact fun path closed => closedMaslovIndex_lowerShear path N hn closed
      | tail _ member =>
        cases member with
        | head => exact fun path closed => closedMaslovIndex_upperShear path closed A ha
        | tail _ member => cases member

/-- Once cotangent lifts of invertible matrices preserve the closed index, the same holds for
every symplectic transformation. The finite pivot search also covers singular horizontal blocks. -/
theorem preservesClosedIndex_of_diagonalChanges {n : Nat}
    (diagonals : ∀ (A B : SquareMatrix Canonical n) (left : mul B A = identity),
      PreservesClosedIndex (SymplecticBlock.diagonalChange A B left)) (S : SymplecticBlock n) :
    PreservesClosedIndex S := by
  obtain ⟨H, hH, P, left, right⟩ := S.exists_upperShearAfter_pivot
  let U := SymplecticBlock.upperShear H hH
  let T := S.upperShearAfter H hH
  have pair := T.pivotShears_hermitian P left right
  have pivoted : PreservesClosedIndex T := by
    apply preservesClosedIndex_of_factorization _ _ (fun v => (T.actFactors_pivot P left right v).symm)
    intro F member
    cases member with
    | head => exact fun path closed => closedMaslovIndex_upperShear path closed _ pair.2
    | tail _ member =>
      cases member with
      | head => exact diagonals T.a P left
      | tail _ member =>
        cases member with
        | head => exact fun path closed => closedMaslovIndex_lowerShear path _ pair.1 closed
        | tail _ member => cases member
  intro p ps path closed
  have shift := closedMaslovIndex_upperShear (path.applySymplectic S) (closed.applySymplectic S) H hH
  have combine := closedMaslovIndex_eq_of_factorization path closed [S, U] [T]
    (fun v => (S.upperShearAfter_act H hH v).symm)
  exact shift.symm.trans (combine.trans (pivoted path closed))

end Purelib.LinearAlgebra.SpectralFlow.Maslov
