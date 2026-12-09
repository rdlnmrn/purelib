module

public import Purelib.Curves.Superelliptic.Branches.Attachment
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
import Purelib.Curves.Superelliptic.Branches.Grid.Frame
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Partition
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Topology.Surface.Sewing.SewingProjection
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # The original fine frame remains after attaching the branch caps -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}

/-- The actual cap attachment and its same fine ordered frame source cache.

The assembly, signed sides and residual boundary come from a single
fine realization. The source word and its preloaded occurrences belong
to that exact boundary after the original vertex inclusion.
-/
@[expose] def FrameAttachment
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    (caps : Caps saved fine fineRealized) : Type _ :=
  (attached : {value : AttachmentPreparation fineRealized caps //
    value.family.attachment.indexed.triangulation.boundary =
      value.boundary.frameEdges.map (VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total))}) ×
  (sources : attached.val.boundary.FrameSources domains.val.frame domains.val.exterior) ×
    sources.SourceOccurrences

/-- Prepare the actual fine branch attachment and its original signed residual frame once.

The original cap attachment produces the actual finer incidence and its
boundary. The existing frame source and occurrence constructors consume
that same boundary and the original chart framing.
-/
def prepareFrameAttachment
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    (caps : Caps saved fine fineRealized) : FrameAttachment fineRealized caps :=
  let attached := prepareAttachment fineRealized caps
  let boundary := attached.boundary
  let sources := boundary.prepareFrameSources domains.val.frame domains.val.exterior rfl domains.val.puncture_interior
  ⟨⟨attached, prepareAttachment_boundary fineRealized caps⟩, sources, sources.prepareOccurrences⟩

namespace FrameAttachment

variable {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}

/-- The actual attached boundary reorders to every original fine source and sheet in native block order.

The exact residual boundary identity and original frame source
reordering retain every signed occurrence and its same common vertex
inclusion.
-/
theorem reordering (attached : FrameAttachment fineRealized caps) :
    let boundary := attached.1.val.boundary
    let native := boundary.frameSourceEdges attached.2.1.positions
    Stokes.EdgeReordering attached.1.val.family.attachment.indexed.triangulation.boundary
      (native.map (VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total))) := by
  let vertex : Fin fineRealized.vertices.count → Fin (fineRealized.vertices.count + caps.counts.total) :=
    Fin.castAdd caps.counts.total
  let native := attached.1.val.boundary.frameSourceEdges attached.2.1.positions
  let proof := VertexSewing.EdgeReordering.map vertex attached.2.1.reordering
  exact Eq.mpr (congrArg (fun word => Stokes.EdgeReordering word (native.map (VertexSewing.OrientedEdge.map vertex)))
    attached.1.property) proof

/-- Every saved fine source and sheet reads its actual directed edge on the attached residual frame. -/
theorem occurrence_mem (attached : FrameAttachment fineRealized caps)
    (source : Fin attached.2.1.positions.length) (sheet : Fin sheets) :
    VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total)
      (fineRealized.identified.occurrenceEdge (attached.2.2.get source) sheet) ∈
        attached.1.val.family.attachment.indexed.triangulation.boundary := by
  let boundary := attached.1.val.boundary
  let positions := attached.2.1.positions
  let edge := fun (index : Fin positions.length) (label : Fin sheets) =>
    fineRealized.identified.occurrenceEdge (boundary.origins.get (positions[index.val]'index.isLt)).occurrence label
  let block := fun index : Fin positions.length => List.ofFn (edge index)
  have same : edge source sheet =
      fineRealized.identified.occurrenceEdge (attached.2.2.get source) sheet :=
    congrArg (fun occurrence => fineRealized.identified.occurrenceEdge occurrence sheet)
      (attached.2.2.get_eq source).symm
  have native : fineRealized.identified.occurrenceEdge (attached.2.2.get source) sheet ∈
      boundary.frameSourceEdges positions :=
    mem_flatten_of_mem (OfFn.Basic.mem_ofFn.mpr ⟨source, (rfl : block source = block source)⟩)
      (OfFn.Basic.mem_ofFn.mpr ⟨sheet, same⟩)
  let vertex : Fin fineRealized.vertices.count → Fin (fineRealized.vertices.count + caps.counts.total) :=
    Fin.castAdd caps.counts.total
  let map := VertexSewing.OrientedEdge.map vertex
  exact (SewingProjection.EdgeReordering.mem_iff attached.reordering _).mpr
    (Map.mem_map_of_mem (f := map) native)

end FrameAttachment

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
