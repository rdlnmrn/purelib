module

public import Purelib.LinearAlgebra.SpectralFlow.Maslov.Algebraic.Inventory
import Purelib.Data.List.Map
import Purelib.Data.Rat.Interval.Bisection

/-! Algebraic crossing inventories relative to a displayed Lagrangian frame. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Maslov

open Purelib.LinearAlgebra.Symplectic
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace (scalarDeterminant)
open Purelib.Data.Rat.Fraction (Rational)

variable {n : Nat} {p : LagrangianPiece n} {tail : List (LagrangianPiece n)}
  (path : LagrangianPath (p :: tail)) (ref : LagrangianFrame n)
  (nz : CrossingDeterminantsNonzero ((p :: tail).map (LagrangianPiece.applySymplectic ref.referenceToVertical)))

/-- Crossing inventory in the coordinates carrying the original reference frame to the vertical frame. -/
@[expose] def maslovChainInventoryRel : MaslovChainInventory (path.applySymplectic ref.referenceToVertical) :=
  maslovChainInventory (path.applySymplectic ref.referenceToVertical) nz

/-- Signed flow relative to the displayed reference, including singular internal joins. -/
@[expose] def maslovAlgebraicTotalRel : Int := (maslovChainInventoryRel path ref nz).jumps

/-- In a regular transported chart the relative crossing determinant detects horizontal singularity. -/
theorem crossing_rel_iff (piece : LagrangianPiece n) (t : Rational)
    (regular : scalarDeterminant n ((piece.applySymplectic ref.referenceToVertical).evalY t) ≠ 0) :
    (Algebraic.detPoly (crossingFormPiece (piece.applySymplectic ref.referenceToVertical))).eval t = 0 ↔
      scalarDeterminant n ((piece.applySymplectic ref.referenceToVertical).evalX t) = 0 :=
  crossingForm_det_zero_iff _ t regular

/-- Transporting by the vertical reference preserves nonvanishing of crossing determinants. -/
theorem CrossingDeterminantsNonzero.verticalRef {n : Nat} {pieces : List (LagrangianPiece n)}
    (valid : CrossingDeterminantsNonzero pieces) :
    CrossingDeterminantsNonzero
      (pieces.map (LagrangianPiece.applySymplectic (LagrangianFrame.vertical n).referenceToVertical)) := by
  let S := (LagrangianFrame.vertical n).referenceToVertical
  intro r mem
  obtain ⟨q, hq, rfl⟩ := Purelib.Data.List.Map.mem_map.mp mem
  obtain ⟨u, hu, read⟩ := (maslovPieceInventory q (valid q hq)).enter_regular_on_interval
  let span : Purelib.Data.Rat.Interval.Bounds := ⟨q.start, u, hu.le⟩
  let t := Purelib.Data.Rat.Interval.Bisection.midpoint span
  have regQ : (Algebraic.detPoly (crossingFormPiece q)).eval t ≠ 0 :=
    (read t (Purelib.Data.Rat.Interval.Bisection.lower_lt_midpoint span hu)
      (Purelib.Data.Rat.Interval.Bisection.midpoint_lt_upper span hu)).1
  have sameEval : (crossingFormPiece (q.applySymplectic S)).eval t = (crossingFormPiece q).eval t := by
    dsimp only [S]
    rw [LagrangianFrame.referenceToVertical_vertical, crossingFormPiece_eval, crossingFormPiece_eval,
      (q.applySymplectic_id_eval t).1, (q.applySymplectic_id_eval t).2]
  have regS : (Algebraic.detPoly (crossingFormPiece (q.applySymplectic S))).eval t ≠ 0 := by
    intro zero
    apply regQ
    exact (Algebraic.detPoly_zero_iff _ (crossingFormPiece_hermitian q) t).2
      (sameEval ▸ (Algebraic.detPoly_zero_iff _ (crossingFormPiece_hermitian _) t).1 zero)
  exact Purelib.Polynomial.Dense.Basic.DensePolynomial.isZero_false_of_eval_ne regS

/-- With the standard vertical reference the relative and original algebraic totals coincide,
including when the outer endpoints are singular. -/
theorem maslovAlgebraicTotalRel_vertical (valid : CrossingDeterminantsNonzero (p :: tail)) :
    maslovAlgebraicTotalRel path (LagrangianFrame.vertical n) valid.verticalRef = maslovAlgebraicTotal path valid := by
  let transformed := valid.verticalRef
  let S := (LagrangianFrame.vertical n).referenceToVertical
  have value (q : LagrangianPiece n) (t : Rational) :
      (crossingFormPiece (q.applySymplectic S)).eval t = (crossingFormPiece q).eval t := by
    dsimp only [S]
    rw [LagrangianFrame.referenceToVertical_vertical, crossingFormPiece_eval, crossingFormPiece_eval,
      (q.applySymplectic_id_eval t).1, (q.applySymplectic_id_eval t).2]
  apply Algebraic.chainMatrixTotal_congr (crossingFormChain (path.applySymplectic S))
    (crossingFormChain path) transformed.onChain valid.onChain
  · rfl
  · rw [crossingFormChain_lastPiece, crossingFormChain_lastPiece, LagrangianPath.applySymplectic_lastPiece]
    rfl
  · exact value p
  · intro t
    rw [crossingFormChain_lastPiece, crossingFormChain_lastPiece, LagrangianPath.applySymplectic_lastPiece]
    exact value _ t

end Purelib.LinearAlgebra.SpectralFlow.Maslov
