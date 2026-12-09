module

public import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples
public import Purelib.Topology.Surface.Cut.ClosedCycles.Primitive
import Purelib.Topology.Surface.Sewing.PrimitiveSewing
import Purelib.Topology.Surface.Sewing.SewingTree
import Purelib.Topology.Polygon.Stokes

/-! # The closed cut's normalized primitive readings on the same sewn sample -/

public section

namespace Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.CachedSample

open Purelib.Topology.Polygon.Stokes (OrientedTriangle)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewingTree (SewnPatch)

variable {vertexCount faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
  {patch : SewnPatch faces} {localValues : Fin faceCount → PrimitiveValues 3}

/-- Sample the original paired word and cycles using the cached sewn energy points.

The original word-area constructor supplies the signed steps and one
generator-value bank. Both numerical readings use those same values.
-/
def closedCutSample (sample : CachedSample patch localValues)
    (prepared : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor) :
    prepared.2.2.PrimitiveSample sample.energyValues :=
  let area := sample.wordSample prepared.1.word
  prepared.2.2.samplePrimitive prepared.2.1 area

/-- The cycle sample keeps the exact original word-area reading of the sewn energy values. -/
theorem closedCutSample_wordArea (sample : CachedSample patch localValues)
    (prepared : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor) :
    (sample.closedCutSample prepared).wordArea = sample.wordSample prepared.1.word := by
  unfold closedCutSample
  exact prepared.2.2.samplePrimitive_wordArea prepared.2.1 _

end Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.CachedSample

end
