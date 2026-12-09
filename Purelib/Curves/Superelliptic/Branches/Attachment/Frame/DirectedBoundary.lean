module

public import Purelib.Curves.Superelliptic.Branches.Attachment.Frame
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Partition
import Purelib.Topology.Mesh.EdgeCancellation.Boundary
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.Pairwise
import Purelib.Data.Rat.Fraction

/-! # Opposite direction of the same retained finite capped frame -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Mesh (EdgeCancellation)
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment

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

/-- A surviving original capped-frame direction excludes its reverse in the same finite face bank.

The residual frame is the ordered inclusion of the original reduced
ordinary frame edges. Its original nonloop endpoints and reduced
directions carry into the capped bank. The original incidence and
directed uniqueness discharge the reverse test there.
-/
public theorem frame_reverse_absent (attached : FrameAttachment fineRealized caps)
    (unique : (triangleEdgeOccurrences attached.1.val.family.attachment.indexed.triangulation.faces).Nodup) :
    ∀ edge ∈ attached.1.val.family.attachment.indexed.triangulation.boundary,
      edge.reverse ∉ triangleEdgeOccurrences attached.1.val.family.attachment.indexed.triangulation.faces := by
  let source := attached.1.val.family.attachment.indexed.triangulation
  let assembly := attached.1.val.assembly
  let boundary := attached.1.val.boundary
  let vertex : Fin fineRealized.vertices.count → Fin (fineRealized.vertices.count + caps.counts.total) :=
    Fin.castAdd caps.counts.total
  let map := VertexSewing.OrientedEdge.map vertex
  have injective : Function.Injective vertex := fun _ _ same =>
    Fin.ext (congrArg (fun label : Fin (fineRealized.vertices.count + caps.counts.total) => label.val) same)
  have reducedNative : (boundary.frameEdges.map map).Pairwise (fun first last => first ≠ last.reverse) :=
    Pairwise.pairwise_map.mpr (boundary.frameEdges_noReversePair.imp (fun different same =>
      different (VertexSewing.OrientedEdge.map_injective vertex injective
        (same.trans (VertexSewing.OrientedEdge.map_reverse vertex _).symm))))
  have reduced : source.boundary.Pairwise (fun first last => first ≠ last.reverse) :=
    Eq.mpr (congrArg (fun edges => edges.Pairwise (fun first last => first ≠ last.reverse)) attached.1.property)
      reducedNative
  let savedIncidence : EdgeCancellation (triangleEdgeOccurrences source.faces) :=
    ⟨source.boundary, source.internalEdges, source.incidence,
      fun edge member => (EdgeReordering.mem_iff source.incidence edge).mpr
        (Membership.mem_append.mpr (.inl member)), reduced⟩
  intro edge member
  have listed := Eq.mp (congrArg (fun edges => edge ∈ edges) attached.1.property) member
  obtain ⟨native, nativeMember, read⟩ := Map.mem_map.mp listed
  have ordinary : native ∈ assembly.triangulation.boundary :=
    (EdgeReordering.mem_iff (boundary.boundary_reordering caps.boundaries) native).mpr
      (Membership.mem_append.mpr (.inr nativeMember))
  have original := assembly.combined_boundary_nonloop native ((assembly.boundary_mem_iff native).mp ordinary).1
  have nonloop : edge.start ≠ edge.finish := fun same =>
    original (injective ((congrArg OrientedEdge.start read).trans
      (same.trans (congrArg OrientedEdge.finish read).symm)))
  exact ((savedIncidence.boundary_mem_iff unique edge nonloop).mp member).2

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
