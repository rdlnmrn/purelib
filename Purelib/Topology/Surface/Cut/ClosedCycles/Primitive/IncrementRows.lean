module

public import Purelib.Topology.Surface.Cut.ClosedCycles.Primitive
public import Purelib.Topology.Surface.Word.Pairing
public import Purelib.Topology.Surface.Boundary.HandleAreaBounds
import Purelib.Topology.Surface.Cut.ClosedCycles.Primitive.Rows
import Purelib.Topology.Surface.Sewing.CutCycleChains
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Vector.Basic

/-! # Cached signed handle increments of the original closed cut -/

public section

namespace Purelib.Topology.Surface.Cut.BoundaryWord.ClosedCutWord.Normalization.Cycles

open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.LinearAlgebra.Alternating.Handle.Basic (PivotIndices)
open Purelib.Topology.Polygon.Stokes (OrientedEdge PrimitivePoint)
open Purelib.Topology.Surface.Boundary.HandleAreaBounds (sampledHandleArea)
open Purelib.Topology.Surface.Sewing.CutCycleChains (CutCycleChain)
open Purelib.Topology.Surface.Word

variable {source target : Nat} {labels : Fin source → Fin target} {edges : List (OrientedEdge source)}
  {retained : ClosedCutWord labels edges} {normal : retained.Normalization} {anchor : Fin source}
  {primitive : Fin source → PrimitivePoint} {cycles : normal.Cycles anchor}

/-- Cached increments of the original weighted chord rows.

Each row evaluates the same primitive sample's chord jumps with the
same retained integral coefficients as the original normalized chain.
-/
abbrev IncrementRows (cycles : normal.Cycles anchor) (sample : cycles.PrimitiveSample primitive) :=
  {values : Data.Vector PrimitivePoint retained.word.alphabet.count //
    ∀ row, values row = Pairing.linear (cycles.2.val row) sample.chords.jumps}

/-- Evaluate every original weighted chord row once against the supplied cached jumps. -/
def sampleIncrementRows (cycles : normal.Cycles anchor) (sample : cycles.PrimitiveSample primitive) :
    cycles.IncrementRows sample :=
  ⟨vectorOfFn (fun row => Pairing.linear (cycles.2.val row) sample.chords.jumps), vectorOfFn_apply _⟩

namespace IncrementRows

variable {sample : cycles.PrimitiveSample primitive}

/-- The first handle increment reads the negated second pivot row. -/
abbrev first (rows : cycles.IncrementRows sample) (pivot : PivotIndices retained.word.alphabet.count) :
    PrimitivePoint :=
  PrimitivePoint.zero.sub (rows.val pivot.2)

/-- The second handle increment reads the first pivot row. -/
abbrev last (rows : cycles.IncrementRows sample) (pivot : PivotIndices retained.word.alphabet.count) :
    PrimitivePoint :=
  rows.val pivot.1

/-- The cached pair reads both actual oriented chains of the original saved pivot occurrence. -/
theorem handle_eq (rows : cycles.IncrementRows sample) (index : Fin normal.2.pivots.length) :
    let pivot := normal.2.pivots[index.val]'index.isLt
    (cycles.handle index).1.increment primitive = rows.first pivot ∧
      (cycles.handle index).2.increment primitive = rows.last pivot := by
  let pivot := normal.2.pivots[index.val]'index.isLt
  change (cycles.handle index).1.increment primitive = rows.first pivot ∧
    (cycles.handle index).2.increment primitive = rows.last pivot
  have read := cycles.handle_eq index
  change cycles.handle index = ((cycles.row pivot.2).negate, cycles.row pivot.1) at read
  rw [read]
  constructor
  · change (cycles.row pivot.2).negate.increment primitive = PrimitivePoint.zero.sub (rows.val pivot.2)
    rw [CutCycleChain.increment_negate, cycles.row_increment_eq sample, rows.property]
  · change (cycles.row pivot.1).increment primitive = rows.val pivot.1
    rw [cycles.row_increment_eq sample, rows.property]

/-- Evaluate the Gaussian area of the cached signed increments in the original pivot order. -/
def area (normal : retained.Normalization) {cycles : normal.Cycles anchor}
    {sample : cycles.PrimitiveSample primitive} (rows : cycles.IncrementRows sample) :
    Data.Gaussian.Basic.Canonical :=
  sampledHandleArea normal.2.pivots rows.first rows.last

/-- The handle area uses the original pivot list and the two signed cached readings. -/
theorem area_eq (rows : cycles.IncrementRows sample) :
    rows.area normal = sampledHandleArea normal.2.pivots rows.first rows.last := (rfl)

end IncrementRows
end Purelib.Topology.Surface.Cut.BoundaryWord.ClosedCutWord.Normalization.Cycles

end
