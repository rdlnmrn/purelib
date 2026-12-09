module

public import Purelib.Curves.Superelliptic.Branches.Attachment
public import Purelib.Topology.Mesh.CornerWalks
import Purelib.Curves.Superelliptic.Branches.Caps.Vertices
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.VertexIncidence.Ambient
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Partition
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily
import Purelib.Topology.Mesh.CornerWalks.Map
import Purelib.Topology.Mesh.DualWalks.Map
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.Reverse
import Purelib.Data.Rat.Fraction

/-! # Fixed-vertex crossings of the original ordinary-to-cap side -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Mesh
open CornerWalks
open Purelib.Topology.Mesh.DualWalks (DualWalk)
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon.Collar.SeparatedBalancedPreparation (PreparedCapAt)

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}

/-- The original cap row index embeds a native face through the saved family size readback. -/
public abbrev rowFaceIndex (attached : AttachmentPreparation fineRealized caps)
    (row : Fin caps.counts.count) (face : Fin (rowTriangles fineRealized caps row).length) :=
  let family := attached.family
  FamilyPreparation.capIndex attached.assembly.count caps.counts.count family row
    (Fin.cast (family.size_eq row).symm face)

/-- The same retained cap face reads at its actual complete attachment index. -/
public theorem row_face_read (attached : AttachmentPreparation fineRealized caps)
    (row : Fin caps.counts.count) (face : Fin (rowTriangles fineRealized caps row).length) :
    attached.family.attachment.indexed.triangulation.faces (rowFaceIndex attached row face) =
      (rowIndexed fineRealized caps row).triangulation.faces face := by
  let family := attached.family
  let packed := Fin.cast (family.size_eq row).symm face
  let indexed := rowIndexed fineRealized caps row
  have restore : Fin.cast (family.size_eq row) packed = face := Fin.ext rfl
  exact (family.attachment.indexed.triangulation_faces (rowFaceIndex attached row face)).trans
    ((FamilyPreparation.cap_face attached.assembly.count caps.counts.count family
      (rowIndexed fineRealized caps) row packed).trans
      ((congrArg indexed.faces restore).trans (indexed.triangulation_faces face).symm))

/-- A displayed vertex starts the corresponding directed side of the very same triangle. -/
public theorem start_of_contains {size : Nat} (triangle : OrientedTriangle size) (vertex : Fin size)
    (contains : CornerWalks.OrientedTriangle.ContainsVertex triangle vertex) :
    ∃ side : Fin 3, (triangle.edge side).start = vertex := by
  rcases contains with first | second | third
  · exact ⟨0, first.symm⟩
  · exact ⟨1, second.symm⟩
  · exact ⟨2, third.symm⟩

/-- An old-label corner of the original cap has a same-vertex walk from a retained ordinary face.

The saved cap corner lies on its actual finer inward hole word. That
word's two original opposite sides supply the crossing, and the cap's
retained star connects the crossing to the supplied native cap face.
All steps remain in the original attachment face table.
-/
public theorem shared_vertex_path (attached : AttachmentPreparation fineRealized caps)
    (row : Fin caps.counts.count) (face : Fin (rowTriangles fineRealized caps row).length)
    (ambient : Fin fineRealized.vertices.count)
    (present : CornerWalks.OrientedTriangle.ContainsVertex
      ((rowIndexed fineRealized caps row).triangulation.faces face) (Fin.castAdd caps.counts.total ambient)) :
    ∃ host : Fin attached.assembly.count,
      CornerWalks.OrientedTriangle.ContainsVertex (attached.assembly.triangulation.faces host) ambient ∧
      Nonempty {walk : DualWalk attached.family.attachment.indexed.triangulation.faces
        (FamilyPreparation.sourceIndex attached.assembly.count caps.counts.count attached.family host)
        (FamilyPreparation.capIndex attached.assembly.count caps.counts.count attached.family row
          (Fin.cast (attached.family.size_eq row).symm face)) //
        DualWalk.AtVertex (Fin.castAdd caps.counts.total ambient) walk} := by
  let family := attached.family
  let target := family.attachment.indexed.triangulation.faces
  let hole := Fin.cast caps.counts.count_eq row
  let geometry := (saved.2.2.get hole).geometry
  let cap := caps.get hole
  let indexed := rowIndexed fineRealized caps row
  let boundary := caps.boundaries.get hole
  let includeVertex : Fin fineRealized.vertices.count → Fin (fineRealized.vertices.count + caps.counts.total) :=
    Fin.castAdd caps.counts.total
  let fixed := includeVertex ambient
  obtain ⟨side, start⟩ := start_of_contains (indexed.triangulation.faces face) fixed present
  obtain ⟨rim, rimMember, atRim⟩ :=
    PreparedCapAt.shared_face_corner_on_holeBoundary
      (path := geometry.retainedPath) (polygon := geometry.polygon)
      (collar := geometry.collar) cap boundary face side ambient start
  let mapped := VertexSewing.OrientedEdge.map includeVertex rim
  have inHoleWords : rim ∈ caps.boundaries.indexedEdges fineRealized.identified :=
    Purelib.Data.List.mem_flatten_of_mem (OfFn.Basic.mem_ofFn.mpr ⟨hole, rfl⟩) rimMember
  have inOrdinary : rim ∈ attached.assembly.triangulation.boundary :=
    (EdgeReordering.mem_iff (attached.boundary.boundary_reordering caps.boundaries) rim).mpr
      (Membership.mem_append.mpr (.inl inHoleWords))
  obtain ⟨host, hostSide, hostRead⟩ := attached.assembly.triangulation.boundary_edge_occurs rim inOrdinary
  have hostMember : rim ∈ (attached.assembly.triangulation.faces host).boundary :=
    (OrientedTriangle.boundary_mem_iff _ _).mpr ⟨hostSide, hostRead⟩
  have opposite := PreparedCapAt.boundary_reordering
    (path := geometry.retainedPath) (polygon := geometry.polygon)
    (collar := geometry.collar) cap boundary
  have inCap : mapped.reverse ∈ indexed.triangulation.boundary :=
    (EdgeReordering.mem_iff opposite mapped.reverse).mpr
      (Map.mem_map_of_mem ((Reverse.mem_reverse _).mpr (Map.mem_map_of_mem rimMember)))
  obtain ⟨rimFace, rimSide, rimRead⟩ := indexed.triangulation.boundary_edge_occurs mapped.reverse inCap
  have capMember : mapped.reverse ∈ (indexed.triangulation.faces rimFace).boundary :=
    (OrientedTriangle.boundary_mem_iff _ _).mpr ⟨rimSide, rimRead⟩
  have fixedAt : fixed = mapped.start ∨ fixed = mapped.finish :=
    atRim.elim (fun start => .inl (congrArg includeVertex start.symm))
      (fun finish => .inr (congrArg includeVertex finish.symm))
  have rimFaceAt := CornerWalks.OrientedTriangle.edge_contains capMember fixedAt.symm
  obtain ⟨capPaths⟩ := caps.vertex_connection hole
  let localWalk := capPaths fixed rimFace face rimFaceAt present
  have capReads (index : Fin (rowTriangles fineRealized caps row).length) :
      target (rowFaceIndex attached row index) =
        VertexSewing.OrientedTriangle.map id (indexed.triangulation.faces index) :=
    (row_face_read attached row index).trans (by rfl)
  let path := localWalk.val.map target id (rowFaceIndex attached row) capReads
  have pathAt := localWalk.property.map target id (rowFaceIndex attached row) capReads
  let source := FamilyPreparation.sourceIndex attached.assembly.count caps.counts.count family host
  have sourceRead : target source =
      VertexSewing.OrientedTriangle.map includeVertex (attached.assembly.triangulation.faces host) :=
    (family.attachment.indexed.triangulation_faces source).trans
      (FamilyPreparation.source_face attached.assembly.count caps.counts.count family
        (rowIndexed fineRealized caps) host)
  have sourceBoundary := (congrArg OrientedTriangle.boundary sourceRead).trans
    (VertexSewing.OrientedTriangle.boundary_map includeVertex (attached.assembly.triangulation.faces host))
  have first : mapped ∈ (target source).boundary :=
    Eq.mpr (congrArg (fun edges => mapped ∈ edges) sourceBoundary) (Map.mem_map_of_mem hostMember)
  have next : mapped.reverse ∈ (target (rowFaceIndex attached row rimFace)).boundary :=
    Eq.mpr (congrArg (fun triangle => mapped.reverse ∈ triangle.boundary) (row_face_read attached row rimFace))
      capMember
  exact ⟨host, CornerWalks.OrientedTriangle.edge_contains hostMember
    (atRim.elim (fun start => .inl start.symm) (fun finish => .inr finish.symm)),
    ⟨⟨.cons mapped first next path, fixedAt, pathAt⟩⟩⟩

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
