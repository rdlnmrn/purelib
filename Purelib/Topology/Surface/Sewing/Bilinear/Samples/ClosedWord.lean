module

public import Purelib.Topology.Surface.Sewing.Bilinear.Samples
public import Purelib.Topology.Surface.Boundary.NormalFormArea.ClosedCut

/-! # Paired sewing area on the same saved closed word and handle coordinates -/

namespace Purelib.Topology.Surface.Sewing.Bilinear.Samples

open Purelib.Topology.Polygon.Stokes (OrientedTriangle)
open Purelib.Topology.Surface.Boundary (NormalFormArea)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Cut.WordArea
open Purelib.Topology.Surface.Sewing

variable {vertexCount faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
  {patch : SewingTree.SewnPatch faces}
  {leftLocal rightLocal : Fin faceCount → PrimitiveSewing.PrimitiveValues 3}
  {left : SewnPrimitiveSamples.CachedSample patch leftLocal}
  {right : SewnPrimitiveSamples.CachedSample patch rightLocal}

/-- The retained paired sewing area equals twice its saved handle area and the original closed correction.

Both scalars are from the same cached sewn pair. The handle evaluation
uses the exact same ordered cut word and its original generator increments.
-/
public theorem boundary_eq_closed_handles (sample : Samples left right)
    {retained : ClosedCutWord patch.cut.vertexLabels patch.cut.boundary}
    (normal : retained.Normalization)
    (area : CutBoundaryWord.AreaSample retained.word sample.values (sample.values patch.cut.anchor))
    (evaluated : NormalFormArea normal.2.normal area.values) :
    sample.boundaryArea = 2 * evaluated.area + area.closedCorrection :=
  sample.boundaryArea_eq.trans (area.closedCut_handleArea_eq normal evaluated patch.cut.closed)

end Purelib.Topology.Surface.Sewing.Bilinear.Samples
