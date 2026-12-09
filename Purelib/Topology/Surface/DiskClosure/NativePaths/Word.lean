module

public import Purelib.Topology.Surface.DiskClosure.NativePaths
public import Purelib.Topology.Surface.Cut.BoundaryWord
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.List.Map

/-! # The original signed cut word reads its same retained native occurrences -/

public section

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure.NativePath

open Purelib.Data.List
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Cut.BoundaryWord
open Purelib.Topology.Surface.Sewing

variable {original sourceCount count : Nat} {source : Triangulation original sourceCount}
  {words : Fin count → List (OrientedEdge original)}
  {closed : DiskClosure source words}
  {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
  {polygon : SewingConnected.SewingForest.SinglePolygon forest}

/-- Read a signed cut-word occurrence from the same saved native boundary path.

The alphabet supplies its original bounded cut occurrence. The native
edge is read from the already materialized path at that same ordinal.
The exact two list readbacks identify its directed projection.
-/
def wordSource (path : NativePath closed polygon polygon.patch.cut.boundary)
    (word : CutBoundaryWord polygon.patch.cut.vertexLabels polygon.patch.cut.boundary)
    (ordinal : Fin word.alphabet.entries.length) :
    let entry := word.alphabet.entries.get ordinal
    {native : closed.2.val.NativeSource //
      closed.2.val.projectNative (fun row => (closed.1.get row).2.val) native =
        VertexSewing.OrientedEdge.map polygon.patch.cut.vertexLabels entry.edge} := by
  let native := path.2.val
  let cut := polygon.patch.cut
  let entries := word.alphabet.entries
  let project := closed.2.val.projectNative (fun row => (closed.1.get row).2.val)
  let edgeMap := VertexSewing.OrientedEdge.map cut.vertexLabels
  let cutEdge := CutWordEntry.edge (labels := cut.vertexLabels) (generators := word.alphabet.generators)
  have entriesLength : entries.length = cut.boundary.length :=
    (Map.length_map cutEdge entries).symm.trans (congrArg List.length word.alphabet.edges_eq)
  have nativeLength : native.length = cut.boundary.length :=
    (Map.length_map project native).symm.trans
      ((congrArg List.length path.2.property.2).trans (Map.length_map edgeMap cut.boundary))
  have boundedCut : ordinal.val < cut.boundary.length := ordinal.isLt.trans_eq entriesLength
  let position : Fin native.length := ⟨ordinal.val, boundedCut.trans_eq nativeLength.symm⟩
  have nativeBound : ordinal.val < (native.map project).length :=
    position.isLt.trans_eq (Map.length_map project native).symm
  have letterBound : ordinal.val < (entries.map cutEdge).length :=
    ordinal.isLt.trans_eq (Map.length_map cutEdge entries).symm
  have wordBound : ordinal.val < (cut.boundary.map edgeMap).length :=
    boundedCut.trans_eq (Map.length_map edgeMap cut.boundary).symm
  have exactEdge : cut.boundary[ordinal.val]'boundedCut = (entries.get ordinal).edge :=
    (getElem_congr word.alphabet.edges_eq rfl letterBound).symm.trans
      (Map.getElem_map cutEdge entries ordinal.val ordinal.isLt letterBound)
  have nativeEdge := Map.getElem_map project native ordinal.val position.isLt nativeBound
  have listed : (native.map project)[ordinal.val]'nativeBound =
      (cut.boundary.map edgeMap)[ordinal.val]'wordBound :=
    getElem_congr path.2.property.2 rfl nativeBound
  have originalEdge := Map.getElem_map edgeMap cut.boundary ordinal.val boundedCut wordBound
  exact ⟨native.get position, nativeEdge.symm.trans
    (listed.trans (originalEdge.trans (congrArg edgeMap exactEdge)))⟩

/-- The selected native edge has the actual retained cut letter's signed generator projection. -/
theorem wordSource_signed (path : NativePath closed polygon polygon.patch.cut.boundary)
    (word : CutBoundaryWord polygon.patch.cut.vertexLabels polygon.patch.cut.boundary)
    (ordinal : Fin word.alphabet.entries.length) :
    let entry := word.alphabet.entries.get ordinal
    let edge := VertexSewing.OrientedEdge.map polygon.patch.cut.vertexLabels
      (word.alphabet.generators entry.letter.index)
    closed.2.val.projectNative (fun row => (closed.1.get row).2.val) (path.wordSource word ordinal).val =
      if entry.letter.reversed then edge.reverse else edge :=
  (path.wordSource word ordinal).property.trans (word.alphabet.entries.get ordinal).projected_eq

end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure.NativePath

end
