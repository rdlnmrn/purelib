module

public import Purelib.Topology.Surface.Cut.ClosedCycles.Primitive.Rows
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Alternating.Handle.UnitPairing
import Purelib.LinearAlgebra.Alternating.NormalForm.Evaluation
import Purelib.LinearAlgebra.Vector.Unit
import Purelib.Topology.Surface.Sewing.CutCycleChains
import Purelib.Topology.Surface.Word.Pairing
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Gaussian.Basic
import Purelib.Tactic.Ring

/-! # Signed primitive increments of the original normalized handle cycles -/

public section

namespace Purelib.Topology.Surface.Cut.BoundaryWord.ClosedCutWord.Normalization.Cycles

open Purelib
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.LinearAlgebra.Alternating
open Purelib.LinearAlgebra.Vector
open Purelib.Topology.Polygon.Stokes (OrientedEdge PrimitivePoint)
open Purelib.Topology.Surface.Sewing.CutCycleChains (CutCycleChain)
open Purelib.Topology.Surface.Word

variable {source target : Nat} {labels : Fin source → Fin target} {edges : List (OrientedEdge source)}
  {retained : ClosedCutWord labels edges} {normal : retained.Normalization} {anchor : Fin source}
  {primitive : Fin source → PrimitivePoint}

/-- The two paired row readings are the signed transverse normal-form coordinates of the same pivot. -/
private theorem pairedRows_at_handle (cycles : normal.Cycles anchor) (sample : cycles.PrimitiveSample primitive)
    (pivot : Handle.Basic.PivotIndices retained.word.alphabet.count) (member : pivot ∈ normal.2.pivots) :
    cycles.pairedRowValue sample pivot.1 = sample.normalArea.points pivot.2 ∧
    cycles.pairedRowValue sample pivot.2 = PrimitivePoint.zero.sub (sample.normalArea.points pivot.1) := by
  let algebraic := normal.2.normal
  let left := vectorOfFn fun index => (sample.wordArea.values index).left
  let right := vectorOfFn fun index => (sample.wordArea.values index).right
  have point (i : Fin retained.word.alphabet.count) :
      sample.normalArea.points i =
        ⟨algebraic.reduction.dualForward left i, algebraic.reduction.dualForward right i⟩ := by
    rw [sample.normalArea.points_eq, vectorOfFn_apply, sample.normalArea.left_eq, sample.normalArea.right_eq]
  have evaluate (i : Fin retained.word.alphabet.count) :
      cycles.pairedRowValue sample i =
        ⟨Handle.Pairing.handlePairing normal.2.pivots (Unit.unitVector i) (algebraic.reduction.dualForward left),
          Handle.Pairing.handlePairing normal.2.pivots (Unit.unitVector i)
            (algebraic.reduction.dualForward right)⟩ := by
    have coefficients : cycles.2.val i = algebraic.reduction.cycleRows i :=
      congrArg (fun weights => weights i) cycles.2.property
    rw [cycles.pairedRowValue_eq, Pairing.linear_rows, coefficients]
    exact congrArg₂ PrimitivePoint.mk (algebraic.cycleRow_pairing i left) (algebraic.cycleRow_pairing i right)
  have leftRead := Handle.UnitPairing.handlePairing_unit_handle _ algebraic.disjoint pivot member
    (algebraic.reduction.dualForward left)
  have rightRead := Handle.UnitPairing.handlePairing_unit_handle _ algebraic.disjoint pivot member
    (algebraic.reduction.dualForward right)
  constructor
  · exact (evaluate pivot.1).trans ((congrArg₂ PrimitivePoint.mk leftRead.1 rightRead.1).trans (point _).symm)
  · rw [evaluate, leftRead.2, rightRead.2, point]
    change PrimitivePoint.mk _ _ = PrimitivePoint.mk (0 - _) (0 - _)
    rw [Data.Gaussian.Basic.zero_sub, Data.Gaussian.Basic.zero_sub]

/-- The two oriented handle chains read the retained normal-form coordinates with signed row errors.

The first chain uses the negated second pivot row and subtracts its
weighted compatibility error. The second chain uses the first pivot row
and adds its weighted error. All increments use the same primitive sample.
-/
theorem handle_increment_eq (cycles : normal.Cycles anchor) (sample : cycles.PrimitiveSample primitive)
    (index : Fin normal.2.pivots.length) :
    let pivot := normal.2.pivots[index.val]'index.isLt
    ((cycles.handle index).1.increment primitive =
      (sample.normalArea.points pivot.1).sub (cycles.rowError sample pivot.2)) ∧
    ((cycles.handle index).2.increment primitive =
      (sample.normalArea.points pivot.2).add (cycles.rowError sample pivot.1)) := by
  let pivot := normal.2.pivots[index.val]'index.isLt
  change ((cycles.handle index).1.increment primitive =
    (sample.normalArea.points pivot.1).sub (cycles.rowError sample pivot.2)) ∧
    ((cycles.handle index).2.increment primitive =
      (sample.normalArea.points pivot.2).add (cycles.rowError sample pivot.1))
  have member : pivot ∈ normal.2.pivots := List.getElem_mem index.isLt
  have rows := pairedRows_at_handle cycles sample pivot member
  have reading := cycles.handle_eq index
  change cycles.handle index = ((cycles.row pivot.2).negate, cycles.row pivot.1) at reading
  rw [reading]
  constructor
  · rw [CutCycleChain.increment_negate, cycles.row_increment_decomposition, rows.2]
    change PrimitivePoint.mk (0 - ((0 - _) + _)) (0 - ((0 - _) + _)) = PrimitivePoint.mk _ _
    congr 1 <;> ring1
  · rw [cycles.row_increment_decomposition, rows.1]

end Purelib.Topology.Surface.Cut.BoundaryWord.ClosedCutWord.Normalization.Cycles

end
