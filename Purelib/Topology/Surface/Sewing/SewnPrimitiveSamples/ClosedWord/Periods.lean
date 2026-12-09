module

public import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.ClosedWord
public import Purelib.Topology.Surface.Cut.ClosedCycles.Primitive.IncrementRows
import Purelib.Integration.Energy.Polygon
import Purelib.Topology.Surface.Sewing.CutCycleChains
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Topology.Surface.Word.Pairing
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Vector.Basic

/-! # Signed period readings at one retained closed-cut primitive sample -/

namespace Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.CachedSample

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Topology.Polygon.Stokes (OrientedTriangle PrimitivePoint)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing.CutCycleChains (CutCycleChain)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewingTree (SewnPatch)
open Purelib.Topology.Surface.Word.Pairing (linear)

variable {vertexCount faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
  {patch : SewnPatch faces} {localValues : Fin faceCount → PrimitiveValues 3}

/-- The scalar increment of a signed chain uses its original cut occurrences and the same sampled scalar primitive.

The energy sample's right reading is the original sewn value. Taking
the right component after the path telescope keeps the distinct cut-bank
endpoints and every original signed coefficient.
-/
public theorem cycleIncrement_right (sample : CachedSample patch localValues)
    (chain : CutCycleChain patch.cut.vertexLabels
      (patch.cut.boundary.map (VertexSewing.OrientedEdge.map patch.cut.vertexLabels))) :
    (chain.increment sample.energyValues).right =
      sumFin (fun index =>
        let cycle := chain.cycles index
        (chain.weights index : Canonical) *
          (sample.sewn.values cycle.finish - sample.sewn.values cycle.start)) := by
  unfold CutCycleChain.increment linear
  apply sumFin_congr
  intro index
  let cycle := chain.cycles index
  have read := congrArg PrimitivePoint.right (cycle.increment_eq sample.energyValues)
  have first := congrArg PrimitivePoint.right (sample.energyValues_eq cycle.start)
  have last := congrArg PrimitivePoint.right (sample.energyValues_eq cycle.finish)
  have scalar : (cycle.increment sample.energyValues).right =
      sample.sewn.values cycle.finish - sample.sewn.values cycle.start :=
    read.trans (congrArg₂ (· - ·) last first)
  exact congrArg ((chain.weights index : Canonical) * ·) scalar

/-- Read both scalar periods in the original pivot order from supplied cached increment rows.

Each entry uses the negative second pivot row and the first pivot row.
The cache certificate identifies these with the actual two signed chains,
including the original cut-bank primitive values of this observation.
-/
public def closedCutPeriodsOfRows (sample : CachedSample patch localValues)
    (prepared : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor)
    {reading : prepared.2.2.PrimitiveSample sample.energyValues}
    (rows : prepared.2.2.IncrementRows reading) :
    {periods : Purelib.Data.Vector (Canonical × Canonical) prepared.2.1.2.pivots.length //
      ∀ index, periods index =
        (((prepared.2.2.handle index).1.increment sample.energyValues).right,
          ((prepared.2.2.handle index).2.increment sample.energyValues).right)} := by
  let atPivot := fun index : Fin prepared.2.1.2.pivots.length =>
    let pivot := prepared.2.1.2.pivots[index.val]'index.isLt
    ((rows.first pivot).right, (rows.last pivot).right)
  refine ⟨vectorOfFn atPivot, ?_⟩
  intro index
  have read := rows.handle_eq index
  exact (vectorOfFn_apply atPivot index).trans
    (Prod.ext (congrArg PrimitivePoint.right read.1.symm) (congrArg PrimitivePoint.right read.2.symm))

/-- Prepare both scalar period banks from one already observed sewn primitive.

The original closed cut, chord geometry and primitive reading are shared.
All pivot rows read the same finite increment cache.
-/
public def sampleClosedCutPeriods (sample : CachedSample patch localValues)
    (prepared : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor) :
    {periods : Purelib.Data.Vector (Canonical × Canonical) prepared.2.1.2.pivots.length //
      ∀ index, periods index =
        (((prepared.2.2.handle index).1.increment sample.energyValues).right,
          ((prepared.2.2.handle index).2.increment sample.energyValues).right)} :=
  let reading := sample.closedCutSample prepared
  let rows := prepared.2.2.sampleIncrementRows reading
  sample.closedCutPeriodsOfRows prepared rows

end Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.CachedSample
