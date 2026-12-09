module

public import Purelib.Curves.Superelliptic.Branches.Attachment.Frame.ChildEdge
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Partition
import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.Occurrences.Children
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.List.Map
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Topology.Surface.Sewing.SewingProjection
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # Complete signed source coverage of the actual capped residual boundary -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors (Occurrence)
open Exteriors.Sewing.Vertices.Meshes (Incidence)
open Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {saved : realized.Collars start requested} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}
  {oldSides : realized.SidePreparation} {oldAssembly : Incidence realized.meshes}
  {oldBoundary : oldAssembly.BoundaryPreparation oldSides.sides}

/-- Each actual capped boundary edge comes from an original source row, dyadic child, and fine incoming sheet.

The signed edge is recovered without searching for a replacement host.
The saved residual reordering exposes its fine position, and the original
ordered refinement decodes that position into its exact parent and child.
-/
theorem residual_occurrence (attached : FrameAttachment fineRealized caps)
    (coarseSources : oldBoundary.FrameSources domains.val.frame domains.val.exterior)
    (edge : OrientedEdge (fineRealized.vertices.count + caps.counts.total))
    (member : edge ∈ attached.1.val.family.attachment.indexed.triangulation.boundary) :
    ∃ source : Fin coarseSources.positions.length, ∃ child : Fin (2 ^ fine.1), ∃ sheet : Fin sheets,
      VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total)
        (fineRealized.identified.occurrenceEdge
          (attached.2.2.get (FrameSources.refinementSource coarseSources attached.2.1 source child)) sheet) = edge := by
  let boundary := attached.1.val.boundary
  let positions := attached.2.1.positions
  let vertex : Fin fineRealized.vertices.count → Fin (fineRealized.vertices.count + caps.counts.total) :=
    Fin.castAdd caps.counts.total
  have native := (SewingProjection.EdgeReordering.mem_iff attached.reordering edge).mp member
  obtain ⟨before, present, mapped⟩ := Purelib.Data.List.Map.mem_map.mp native
  obtain ⟨position, sheet, same⟩ := (boundary.mem_frameSourceEdges positions before).mp present
  let coords := FrameSources.refinementCoordinates coarseSources attached.2.1 position
  have decoded := FrameSources.refinementSource_coordinates coarseSources attached.2.1 position
  have occurrence := (congrArg attached.2.2.get decoded).trans (attached.2.2.get_eq position)
  have recovered := (congrArg (fun owner => fineRealized.identified.occurrenceEdge owner sheet) occurrence).trans same
  exact ⟨coords.1, coords.2, sheet,
    (congrArg (VertexSewing.OrientedEdge.map vertex) recovered).trans mapped⟩

/-- Every actual capped boundary edge is an identified child at its original coarse incoming sheet.

Invert the scalar prefix on the exact fine position recovered by
`residual_occurrence`. The named original child edge keeps the same signed
occurrence in the same attached vertex bank.
-/
theorem residual_childEdge (attached : FrameAttachment fineRealized caps)
    {coarseSources : oldBoundary.FrameSources domains.val.frame domains.val.exterior}
    (coarseOccurrences : coarseSources.SourceOccurrences)
    (edge : OrientedEdge (fineRealized.vertices.count + caps.counts.total))
    (member : edge ∈ attached.1.val.family.attachment.indexed.triangulation.boundary) :
    ∃ source : Fin coarseSources.positions.length, ∃ child : Fin (2 ^ fine.1), ∃ sheet : Fin sheets,
      attached.childEdge coarseOccurrences source child sheet = edge := by
  obtain ⟨source, child, fineSheet, recovered⟩ := attached.residual_occurrence coarseSources edge member
  let action := (coarseOccurrences.get source).childSheetTransport fine.2.val child
  exact ⟨source, child, action.backward fineSheet,
    (attached.childEdge_backward coarseOccurrences source child fineSheet).trans recovered⟩

/-- Read a covered child at the initial index of the supplied incoming action.

Each action belongs to one original signed source and supplies its incoming
coarse label. Inverting that action keeps the named identified edge fixed.
-/
private theorem childEdge_backward_incoming (attached : FrameAttachment fineRealized caps)
    {coarseSources : oldBoundary.FrameSources domains.val.frame domains.val.exterior}
    (coarseOccurrences : coarseSources.SourceOccurrences)
    (source : Fin coarseSources.positions.length) (child : Fin (2 ^ fine.1))
    (action : Purelib.Data.Fin.Bijection sheets sheets) (coarseSheet : Fin sheets) :
    attached.childEdge coarseOccurrences source child (action.forward (action.backward coarseSheet)) =
      attached.childEdge coarseOccurrences source child coarseSheet :=
  congrArg (attached.childEdge coarseOccurrences source child) (action.forward_backward coarseSheet)

/-- Every actual residual edge is the identified child of a supplied original incoming action. -/
theorem residual_childEdge_incoming (attached : FrameAttachment fineRealized caps)
    {coarseSources : oldBoundary.FrameSources domains.val.frame domains.val.exterior}
    (coarseOccurrences : coarseSources.SourceOccurrences)
    (incoming : Fin coarseSources.positions.length → Purelib.Data.Fin.Bijection sheets sheets)
    (edge : OrientedEdge (fineRealized.vertices.count + caps.counts.total))
    (member : edge ∈ attached.1.val.family.attachment.indexed.triangulation.boundary) :
    ∃ source : Fin coarseSources.positions.length, ∃ child : Fin (2 ^ fine.1), ∃ sheet : Fin sheets,
      attached.childEdge coarseOccurrences source child ((incoming source).forward sheet) = edge := by
  obtain ⟨source, child, fineSheet, recovered⟩ := attached.residual_occurrence coarseSources edge member
  let fineAction := (coarseOccurrences.get source).childSheetTransport fine.2.val child
  let coarseSheet := fineAction.backward fineSheet
  let action := incoming source
  have coarseRead := (attached.childEdge_backward coarseOccurrences source child fineSheet).trans recovered
  have incomingRead := attached.childEdge_backward_incoming coarseOccurrences source child action coarseSheet
  exact ⟨source, child, action.backward coarseSheet, incomingRead.trans coarseRead⟩

/-- Every actual residual edge is the specified child of its original coarse signed lift.

The inverse of the original fine prefix determines the coarse incoming
sheet at that source. Any retained subdivision at that sheet reads the
same edge in the attachment's original vertex bank.
-/
theorem residual_subdivision (attached : FrameAttachment fineRealized caps)
    {coarseSources : oldBoundary.FrameSources domains.val.frame domains.val.exterior}
    (coarseOccurrences : coarseSources.SourceOccurrences)
    (edge : OrientedEdge (fineRealized.vertices.count + caps.counts.total))
    (member : edge ∈ attached.1.val.family.attachment.indexed.triangulation.boundary) :
    ∃ source : Fin coarseSources.positions.length, ∃ child : Fin (2 ^ fine.1), ∃ sheet : Fin sheets,
      ∀ {intervals : List Subdivision.ParameterEdge}
        (word : Occurrence.Subdivision fineRealized.sewn.1 (coarseOccurrences.get source) fine.1 sheet intervals),
        let index := Fin.cast word.edges_length.symm child
        VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total)
          (VertexSewing.OrientedEdge.map (fineRealized.identified.cellMap (coarseOccurrences.get source).face)
            (word.edges[index.val]'index.isLt)) = edge := by
  obtain ⟨source, child, fineSheet, recovered⟩ := attached.residual_occurrence coarseSources edge member
  let action := (coarseOccurrences.get source).childSheetTransport fine.2.val child
  let coarseSheet := action.backward fineSheet
  refine ⟨source, child, coarseSheet, ?_⟩
  intro intervals word
  let index := Fin.cast word.edges_length.symm child
  let position := FrameSources.refinementSource coarseSources attached.2.1 source child
  have incoming : word.incoming index = fineSheet :=
    (word.incoming_child_eq child).trans (action.forward_backward fineSheet)
  have identified := congrArg (fineRealized.identified.occurrenceEdge (attached.2.2.get position)) incoming
  have original := FrameSources.subdivision_child_edge (fineIdentified := fineRealized.identified)
    coarseOccurrences attached.2.2 source word child
  exact (congrArg (VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total))
    (original.symm.trans identified)).trans recovered

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
