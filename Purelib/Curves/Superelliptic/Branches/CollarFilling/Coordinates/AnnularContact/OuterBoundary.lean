module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions.Indices
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.DirectedSides
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.LabelInjectivity
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.NativeBoundary
import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement.Edges.Outer
import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement.Sewing
import Purelib.Topology.Mesh.EdgeCancellation.Boundary
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.Permutation

/-! # Outer sides in the original cap's retained incidence -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Topology.Mesh.IndexedQuadrilaterals
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh (EdgeCancellation)
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)
open PuncturedFaces

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {fineSewing : fineExteriors.Sewing}
  {fineVertices : CellMeshes.Refinement.VertexBank fine}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

variable {cycle : lifted.Cycle base} {start : Nat}
  {square : Purelib.Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
  {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
  {polygon : ParameterPath.Polygon path} {directions : polygon.CornerDirections}
  {collar : ParameterPath.Polygon.Collar polygon directions}
  {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
  {blockSize_eq : collar.count = blockSizes block.val}

namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

/-- The positive first side of an original fan is an actual cap boundary occurrence. -/
public theorem annular_outer_mem
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (row : Fin collar.count) (fan : Fin (cap.interior + 1)) :
    (cap.indexed.triangulation.faces (cap.annularIndex row fan.castSucc)).edge 0 ∈
      cap.indexed.triangulation.boundary := by
  let rows := cap.subdivisionTail.fillingTail.rows
  let position := cap.annularIndex row fan.castSucc
  let read (triangle : Stokes.OrientedTriangle (refinedVertexCount collar.count cap.interior)) :=
    triangle.edge 0
  let mapped := VertexSewing.OrientedEdge.map cap.labels
  let encoded := Fin.Family.encode collar.count (fun _ => cap.interior + 2) ⟨row, fan.castSucc⟩
  let raw := (rows.mesh.faces encoded).edge 0
  let outer := refinedOuterBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) cap.interior
  have native := congrArg read (rows.mesh_encoded_face row fan.castSucc)
  have original := CyclicOuterRefinement.row_fan_edge_mem rows row fan
  have member : raw ∈ outer := Eq.mpr (congrArg (fun edge => edge ∈ outer) native) original
  have retained : mapped raw ∈ cap.indexed.triangulation.boundary :=
    (cap.native_boundary_reordering.mem_iff (mapped raw)).mpr (Map.mem_map_of_mem member)
  have faceRead := (cap.indexed.triangulation_faces position).trans
    (cap.indexed_annular_face row fan.castSucc)
  have equal : (cap.indexed.triangulation.faces position).edge 0 = mapped raw :=
    congrArg (fun triangle => triangle.edge 0) faceRead
  exact Eq.mpr (congrArg (fun edge => edge ∈ cap.indexed.triangulation.boundary) equal) retained

/-- No original cap face contains the reverse of one of its positive outer boundary sides.

The retained labels preserve the absence of a reverse in the native
outer word. Directed occurrence uniqueness also excludes the opposite
direction from the retained internal pairs.
-/
public theorem boundary_reverse_absent
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (boundary : fineExteriors.HoleBoundary neighbors hole)
    (edge : Stokes.OrientedEdge (fineVertices.count + blockTotal))
    (member : edge ∈ cap.indexed.triangulation.boundary) :
    edge.reverse ∉ Stokes.triangleEdgeOccurrences cap.indexed.triangulation.faces := by
  let mesh := cap.indexed.triangulation
  let order := cap.native_boundary_reordering
  let label := VertexSewing.OrientedEdge.map cap.labels
  let positive := polygon.joinedReadings_pos.trans_eq collar.count_eq.symm
  have large : 3 ≤ collar.count :=
    ((show 3 ≤ 4 by decide).trans polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm
  have reduced (reversed : edge.reverse ∈ mesh.boundary) : False := by
    obtain ⟨first, firstMem, firstRead⟩ := Map.mem_map.mp ((order.mem_iff edge).mp member)
    obtain ⟨last, lastMem, lastRead⟩ := Map.mem_map.mp ((order.mem_iff edge.reverse).mp reversed)
    have same : label last = label first.reverse :=
      lastRead.trans ((congrArg Stokes.OrientedEdge.reverse firstRead).symm.trans
        (VertexSewing.OrientedEdge.map_reverse cap.labels first).symm)
    have reverse := VertexSewing.OrientedEdge.map_injective cap.labels (cap.labels_injective boundary) same
    have original := CyclicOuterRefinement.physical_reverse_absent (positive := positive)
      (interior := cap.interior) large first (Membership.mem_append.mpr (.inl firstMem))
    exact original (Membership.mem_append.mpr (.inl (reverse ▸ lastMem)))
  intro reversed
  have retained := (mesh.incidence.mem_iff edge.reverse).mp reversed
  cases Membership.mem_append.mp retained with
  | inl member => exact reduced member
  | inr internal =>
    have original := EdgeCancellation.paired_reverse_mem mesh.internalEdges edge.reverse internal
    have present := Eq.mp (congrArg (fun side => side ∈ Stokes.pairedEdgeOccurrences mesh.internalEdges)
      edge.reverse_reverse) original
    have unique := mesh.incidence.nodup (cap.edgeOccurrences_nodup boundary)
    exact (Permutation.nodup_append_parts unique).2.2 edge member edge present rfl

/-- A positive exterior fan side cannot pair with another original side of the same cap. -/
public theorem annular_outer_ne_reverse
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (boundary : fineExteriors.HoleBoundary neighbors hole)
    (row : Fin collar.count) (fan : Fin (cap.interior + 1))
    (other : Fin cap.triangles.length) (otherSide : Fin 3) :
    (cap.indexed.faces other).edge otherSide ≠
      ((cap.indexed.faces (cap.annularIndex row fan.castSucc)).edge 0).reverse := by
  let indexed := cap.indexed
  let mesh := indexed.triangulation
  let face := cap.annularIndex row fan.castSucc
  let edge := (mesh.faces face).edge 0
  have boundaryMember : edge ∈ mesh.boundary := cap.annular_outer_mem row fan
  have absent := cap.boundary_reverse_absent boundary edge boundaryMember
  intro opposite
  have firstRead := congrArg (fun triangle => triangle.edge 0) (indexed.triangulation_faces face)
  have otherRead := congrArg (fun triangle => triangle.edge otherSide) (indexed.triangulation_faces other)
  have pair : (mesh.faces other).edge otherSide = edge.reverse :=
    otherRead.trans (opposite.trans (congrArg Stokes.OrientedEdge.reverse firstRead).symm)
  exact absent ((Stokes.triangleEdgeOccurrences_mem_iff mesh.faces edge.reverse).mpr ⟨other, otherSide, pair⟩)

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
