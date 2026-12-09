module

public import Purelib.Curves.Superelliptic.Branches.Attachment.Frame.Refinement
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.Refinement.Children
import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.Occurrences.Children
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # Identified signed children of an attached cap frame -/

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
  {oldSources : oldBoundary.FrameSources domains.val.frame domains.val.exterior}

/-- The identified capped edge at an original source, dyadic child and coarse incoming sheet.

The signed fine position comes from the retained subdivision of the perimeter.
The original prefix transport supplies the fine incoming label at that position.
-/
def childEdge (attached : FrameAttachment fineRealized caps)
    (oldOccurrences : oldSources.SourceOccurrences) (source : Fin oldSources.positions.length)
    (child : Fin (2 ^ fine.1)) (sheet : Fin sheets) :
    OrientedEdge (fineRealized.vertices.count + caps.counts.total) :=
  let position := FrameSources.refinementSource oldSources attached.2.1 source child
  let actual := attached.2.2.get position
  let label := ((oldOccurrences.get source).childSheetTransport fine.2.val child).forward sheet
  VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total)
    (fineRealized.identified.occurrenceEdge actual label)

/-- A retained subdivision reads the identified capped edge at its original coarse sheet.

The selected word is supplied at its existing finite indices. The proof only
transports the signed edge and the scalar incoming sheet at that child.
-/
theorem subdivision_child_eq (attached : FrameAttachment fineRealized caps)
    (oldOccurrences : oldSources.SourceOccurrences) (source : Fin oldSources.positions.length)
    {sheet : Fin sheets} {intervals : List Subdivision.ParameterEdge}
    (word : Occurrence.Subdivision fineRealized.sewn.1 (oldOccurrences.get source) fine.1 sheet intervals)
    (child : Fin (2 ^ fine.1)) :
    let index := Fin.cast word.edges_length.symm child
    VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total)
      (VertexSewing.OrientedEdge.map (fineRealized.identified.cellMap (oldOccurrences.get source).face)
        (word.edges.get index)) = attached.childEdge oldOccurrences source child sheet := by
  let index := Fin.cast word.edges_length.symm child
  let position := FrameSources.refinementSource oldSources attached.2.1 source child
  let occurrence := attached.2.2.get position
  have original := FrameSources.subdivision_child_edge (fineIdentified := fineRealized.identified)
    oldOccurrences attached.2.2 source word child
  have incoming := word.incoming_child_eq child
  have identified := congrArg (fineRealized.identified.occurrenceEdge occurrence) incoming
  exact congrArg (VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total))
    (original.symm.trans identified)

/-- Inverting the original coarse-to-fine prefix reads the edge at the supplied fine sheet. -/
theorem childEdge_backward (attached : FrameAttachment fineRealized caps)
    (oldOccurrences : oldSources.SourceOccurrences) (source : Fin oldSources.positions.length)
    (child : Fin (2 ^ fine.1)) (sheet : Fin sheets) :
    let action := (oldOccurrences.get source).childSheetTransport fine.2.val child
    attached.childEdge oldOccurrences source child (action.backward sheet) =
      VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total)
        (fineRealized.identified.occurrenceEdge
          (attached.2.2.get (FrameSources.refinementSource oldSources attached.2.1 source child)) sheet) := by
  let action := (oldOccurrences.get source).childSheetTransport fine.2.val child
  let occurrence := attached.2.2.get (FrameSources.refinementSource oldSources attached.2.1 source child)
  let read (label : Fin sheets) :=
    VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total)
      (fineRealized.identified.occurrenceEdge occurrence label)
  exact congrArg read (action.forward_backward sheet)

/-- The original coarse child reads the actual fine occurrence at the original propagated label. -/
theorem childEdge_occurrence (attached : FrameAttachment fineRealized caps)
    (oldOccurrences : oldSources.SourceOccurrences) (source : Fin oldSources.positions.length)
    (child : Fin (2 ^ fine.1)) (sheet : Fin sheets) :
    let position := FrameSources.refinementSource oldSources attached.2.1 source child
    let label := ((oldOccurrences.get source).childSheetTransport fine.2.val child).forward sheet
    attached.childEdge oldOccurrences source child sheet =
      VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total)
        (fineRealized.identified.occurrenceEdge (attached.2.2.get position) label) :=
  (rfl)

/-- The identified edge is fixed by the original scalar source position.

Both bounded indices name rows in the same retained coarse occurrence
table. Their equal natural values identify the same child in the capped
attachment, at the supplied original coarse sheet.
-/
theorem childEdge_position (attached : FrameAttachment fineRealized caps)
    (oldOccurrences : oldSources.SourceOccurrences) (child : Fin (2 ^ fine.1)) (sheet : Fin sheets)
    (first last : Fin oldSources.positions.length) (same : first.val = last.val) :
    attached.childEdge oldOccurrences first child sheet =
      attached.childEdge oldOccurrences last child sheet :=
  congrArg (fun position => attached.childEdge oldOccurrences position child sheet) (Fin.ext same)

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
