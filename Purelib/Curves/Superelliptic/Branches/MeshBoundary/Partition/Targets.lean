module

public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Partition
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Topology.Polygon.Stokes
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices

/-! # Target vertex uniqueness of the retained inward hole word -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

open Purelib.Data
open Purelib.Data.List
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank (signedMatching)
open Purelib.Topology.Polygon

variable {chosenDepth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}

/-- The original incoming sheets of a fixed inward occurrence have distinct target labels. -/
private theorem finish_injective {sewing : exteriors.Sewing} {vertices : VertexBank refined}
    (identified : sewing.Vertices vertices) (occurrence : exteriors.Occurrence) :
    Function.Injective (fun sheet => (identified.occurrenceEdge occurrence sheet).finish) := by
  intro first last same
  have native := identified.cell_injective occurrence.face same
  have labels := congrArg (refined.mesh occurrence.face).vertices.sheet native
  exact (signedMatching occurrence.entry.1 occurrence.entry.2).forward_injective
    ((occurrence.entry.1.indexedEdge_sheets occurrence.entry.2 first).2.symm.trans
      (labels.trans (occurrence.entry.1.indexedEdge_sheets occurrence.entry.2 last).2))

/-- The actual complete inward position-by-sheet word has distinct target vertices.

The original closed dyadic word identifies different base occurrences by
their target coordinate. At one position the retained signed matching
distinguishes the original target labels of all incoming sheets.
-/
public theorem indexedEdges_targets_nodup (boundary : exteriors.HoleBoundary neighbors hole)
    {sewing : exteriors.Sewing} {vertices : VertexBank refined} (identified : sewing.Vertices vertices) :
    ((boundary.indexedEdges identified).map Stokes.OrientedEdge.finish).Nodup := by
  let edge (position : Fin boundary.keys.length) (sheet : Fin degree.value) :=
    identified.occurrenceEdge (boundary.occurrence position) sheet
  let targets (position : Fin boundary.keys.length) :=
    List.ofFn (fun sheet : Fin degree.value => (edge position sheet).finish)
  have read : (boundary.indexedEdges identified).map Stokes.OrientedEdge.finish = (List.ofFn targets).flatten := by
    change ((List.ofFn (fun position => List.ofFn (edge position))).flatten).map
      Stokes.OrientedEdge.finish = _
    rewrite [Flatten.map_flatten, OfFn.Basic.map_ofFn]
    apply congrArg List.flatten
    exact OfFn.Basic.ofFn_congr (fun _ => OfFn.Basic.map_ofFn)
  apply Eq.mpr (congrArg (fun list => list.Nodup) read)
  apply OfFn.Nodup.nodup_flatten_ofFn
  · intro position
    exact OfFn.Nodup.nodup_ofFn_of_injective (finish_injective identified (boundary.occurrence position))
  · intro first last different left leftMember right rightMember same
    obtain ⟨firstSheet, before⟩ := OfFn.Basic.mem_ofFn.mp leftMember
    obtain ⟨lastSheet, after⟩ := OfFn.Basic.mem_ofFn.mp rightMember
    have both := before.trans (same.trans after.symm)
    have firstRead := congrArg Prod.snd (identified.occurrenceEdge_coordinates (boundary.occurrence first) firstSheet)
    have lastRead := congrArg Prod.snd (identified.occurrenceEdge_coordinates (boundary.occurrence last) lastSheet)
    exact different (boundary.target_index_eq first last
      (firstRead.symm.trans ((congrArg vertices.coordinate both).trans lastRead)))

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
