module

import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.DirectedSides
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.Faces
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.RootIsolation.Power.Mesh.Exterior
import Purelib.Topology.Mesh.EdgeCancellation.Boundary
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Topology.Surface.Sewing.SewingProjection

/-! # The actual cell exteriors traversed by ordinary cross-cell seams -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Topology.Mesh
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing

variable {chosenDepth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence

variable {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes}

/-- A directed side with its opposite on a different ordinary cell lies on its own retained exterior.

An internal pair in the first cell would locate the opposite side in
that same original block. Global directed-side uniqueness then
identifies it with the supplied opposing occurrence.
-/
public theorem exterior_mem_of_opposite (assembly : Incidence meshes) (coordinates : Refinement.Coordinates refined)
    (first last : Fin assembly.count) (firstSide lastSide : Fin 3)
    (distinct : (assembly.decode first).1 ≠ (assembly.decode last).1)
    (opposite : (assembly.triangulation.faces last).edge lastSide =
      ((assembly.triangulation.faces first).edge firstSide).reverse) :
    (assembly.triangulation.faces first).edge firstSide ∈ (meshes.exteriorCell (assembly.decode first).1).boundary := by
  let cell := (assembly.decode first).1
  let block := meshes.exteriorCell cell
  let edge := (assembly.triangulation.faces first).edge firstSide
  have original := (meshes.exteriorCell_faces cell (assembly.localIndex first)).trans (assembly.faces_eq first).symm
  have member : edge ∈ Stokes.triangleEdgeOccurrences block.faces :=
    (Stokes.triangleEdgeOccurrences_mem_iff _ _).mpr
      ⟨assembly.localIndex first, firstSide, congrArg (fun triangle => triangle.edge firstSide) original⟩
  have classified := (SewingProjection.EdgeReordering.mem_iff block.incidence edge).mp member
  rcases Membership.mem_append.mp classified with exterior | internal
  · exact exterior
  have reverseMember : edge.reverse ∈ Stokes.triangleEdgeOccurrences block.faces :=
    (SewingProjection.EdgeReordering.mem_iff block.incidence edge.reverse).mpr
      (Membership.mem_append.mpr (.inr (EdgeCancellation.paired_reverse_mem block.internalEdges edge internal)))
  obtain ⟨inside, side, read⟩ := (Stokes.triangleEdgeOccurrences_mem_iff _ _).mp reverseMember
  let actual := assembly.encode cell inside
  have sameFace := (assembly.faces_encode cell inside).trans (meshes.exteriorCell_faces cell inside).symm
  have sameEdge := (congrArg (fun triangle => triangle.edge side) sameFace).trans (read.trans opposite.symm)
  have same := (assembly.face_edge_injective coordinates actual last side lastSide sameEdge).1
  have actualCell : (assembly.decode actual).1 = cell := by
    change (assembly.decode (assembly.encode cell inside)).1 = cell
    rw [assembly.decode_encode cell inside]
  exact (distinct (actualCell.symm.trans (congrArg (fun index => (assembly.decode index).1) same))).elim

/-- A member of a mapped cell exterior comes from a signed occurrence and an original incoming sheet. -/
public theorem exterior_origin (cell : Fin faces.regulars.length) (edge : OrientedEdge vertices.count)
    (member : edge ∈ (meshes.exteriorCell cell).boundary) :
    ∃ (occurrence : exteriors.Occurrence) (sheet : Fin degree.value),
      occurrence.face = cell ∧ identified.occurrenceEdge occurrence sheet = edge := by
  have mapped := (meshes.exteriorCell_boundary cell) ▸ member
  obtain ⟨before, found, read⟩ := Map.mem_map.mp mapped
  let origin := (exteriors.get cell).origin before found
  exact ⟨Exteriors.Occurrence.ofIndex exteriors cell origin.1, origin.2.val, rfl,
    (congrArg (VertexSewing.OrientedEdge.map (identified.cellMap cell)) origin.2.property).trans read⟩

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
