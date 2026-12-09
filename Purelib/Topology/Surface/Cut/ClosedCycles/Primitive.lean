module

public import Purelib.Topology.Surface.Cut.ClosedCycles
public import Purelib.Topology.Surface.Boundary.NormalFormArea
import Purelib.Topology.Surface.Sewing.ChordCycleBank

/-! # Primitive readings on the original normalized cycles of a closed cut -/

public section

namespace Purelib.Topology.Surface.Cut.BoundaryWord.ClosedCutWord.Normalization.Cycles

open Purelib.Topology.Polygon.Stokes (OrientedEdge PrimitivePoint)
open Purelib.Topology.Surface.Boundary (NormalFormArea)
open Purelib.Topology.Surface.Cut.WordArea
open Purelib.Topology.Surface.Sewing (ChordCycleBank)

variable {source target : Nat} {labels : Fin source → Fin target} {edges : List (OrientedEdge source)}
  {retained : ClosedCutWord labels edges} {normal : retained.Normalization} {anchor : Fin source}
  {primitive : Fin source → PrimitivePoint}

/-- One closed cut-word reading, together with its cached chord jumps and transformed area.

The word and the original chord paths are shared by the sample. The
chord and handle evaluations read the same retained generator values.
-/
abbrev PrimitiveSample (cycles : normal.Cycles anchor) (primitive : Fin source → PrimitivePoint) :=
  (wordArea : CutBoundaryWord.AreaSample retained.word primitive (primitive anchor)) ×
    ChordCycleBank.Sample cycles.1.val normal.1 primitive wordArea.values ×
    NormalFormArea normal.2.normal wordArea.values

/-- Cache the chord jumps and normal-form area from the supplied original word-area sample. -/
def samplePrimitive (normal : retained.Normalization) (cycles : normal.Cycles anchor)
    (area : CutBoundaryWord.AreaSample retained.word primitive (primitive anchor)) :
    cycles.PrimitiveSample primitive :=
  let chords := cycles.1.val.sample normal.1 primitive area.values
  let handles := NormalFormArea.build normal.2.normal area.values
  ⟨area, chords, handles⟩

namespace PrimitiveSample

variable {cycles : normal.Cycles anchor}

/-- Read the same retained area sample of the original ordered cut word. -/
abbrev wordArea (sample : cycles.PrimitiveSample primitive) := sample.1

/-- Read the sampled jumps and errors of the exact saved chord geometry. -/
abbrev chords (sample : cycles.PrimitiveSample primitive) := sample.2.1

/-- Read the transformed primitive coordinates and their retained handle area. -/
abbrev normalArea (sample : cycles.PrimitiveSample primitive) := sample.2.2

end PrimitiveSample
/-- The primitive sample keeps the supplied ordered word-area sample exactly. -/
theorem samplePrimitive_wordArea (normal : retained.Normalization) (cycles : normal.Cycles anchor)
    (area : CutBoundaryWord.AreaSample retained.word primitive (primitive anchor)) :
    (cycles.samplePrimitive normal area).wordArea = area := (rfl)

end Purelib.Topology.Surface.Cut.BoundaryWord.ClosedCutWord.Normalization.Cycles

end
