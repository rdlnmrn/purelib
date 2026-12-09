module

import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.InternalLeafVertex
public import Purelib.Topology.Mesh.CornerWalks
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.LeafContacts
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions.VertexStar
public import Purelib.RootIsolation.Power.MeshCoords.LeafContacts.Rows
import Purelib.Data.List.Membership

/-! # Lift a geometric corner adjacency through its original paid ordinary seam -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence

open Purelib.Data
open Purelib.Data.List
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Power.Frame.Preparation.Region.Budget
open Power.Frame.Preparation.Region.Budget.Mesh.Coordinates
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.DualWalks
open CornerWalks
open Purelib.Geometry.Rational.Box.Gaussian

variable {chosenDepth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes}

/-- A retained side bank recognizes its own exact opposite occurrences. -/
private theorem retained_pair {depth : Nat} (geometry : SideDecomposition depth)
    (same : geometry = decomposeSides depth) (box : Box) (proper : box.Proper)
    (first last : SideOccurrence geometry.width)
    (opposite : SideOpposite depth box box geometry.width_eq (first, last)) :
    (first, last) ∈ geometry.pairs ∨ (last, first) ∈ geometry.pairs := by
  cases same
  exact decomposeSides_opposite_mem depth box proper first last opposite

/-- The actual retained same-cell seam lifts a geometric corner crossing at a fixed original label.

The exact opposite leaf sides identify their original pair in the saved
contact bank. Its original endpoint and matching data produce the same
labelled crossing, in the direction of the supplied bounded leaf indices.
-/
public theorem cell_leaf_vertex_crossing (assembly : Incidence meshes) (coordinates : Refinement.Coordinates refined)
    (contacts : coordinates.InternalContacts) (cell : Fin faces.regulars.length)
    (vertex : Fin (refined.mesh cell).vertices.count)
    (first last : Fin (contacts.get cell).geometry.width)
    (geometric : SideCrossing ((contacts.get cell).geometryBox first) ((contacts.get cell).geometryBox last)
      ((refined.mesh cell).vertices.coordinate vertex)) :
    let saved := contacts.get cell
    let native (face : FaceIndex (coordinates.get cell)) :=
      assembly.encode cell (Mesh.Coordinates.encode (refined.mesh cell) (coordinates.get cell) face)
    let fixed := identified.cellMap cell vertex
    ∃ firstFace lastFace : FaceIndex (coordinates.get cell),
      firstFace.1 = saved.geometryRow first ∧ lastFace.1 = saved.geometryRow last ∧
      CornerWalks.OrientedTriangle.ContainsVertex (assembly.triangulation.faces (native firstFace)) fixed ∧
      CornerWalks.OrientedTriangle.ContainsVertex (assembly.triangulation.faces (native lastFace)) fixed ∧
      Nonempty {walk : DualWalk assembly.triangulation.faces (native firstFace) (native lastFace) //
        DualWalk.AtVertex fixed walk} := by
  let saved := contacts.get cell
  let coordinate := coordinates.get cell
  let point := (refined.mesh cell).vertices.coordinate vertex
  let fixed := identified.cellMap cell vertex
  let native (face : FaceIndex coordinate) :=
    assembly.encode cell (Mesh.Coordinates.encode (refined.mesh cell) coordinate face)
  let Present (face : FaceIndex coordinate) :=
    CornerWalks.OrientedTriangle.ContainsVertex (assembly.triangulation.faces (native face)) fixed
  let Path (first last : FaceIndex coordinate) :=
    {walk : DualWalk assembly.triangulation.faces (native first) (native last) // DualWalk.AtVertex fixed walk}
  let Crosses (first last : Fin saved.geometry.width) :=
    ∃ firstFace lastFace : FaceIndex coordinate,
      firstFace.1 = saved.geometryRow first ∧ lastFace.1 = saved.geometryRow last ∧
      Present firstFace ∧ Present lastFace ∧ Nonempty (Path firstFace lastFace)
  have positive (pair : SideOccurrence saved.geometry.width × SideOccurrence saved.geometry.width)
      (selected : pair ∈ saved.geometry.pairs)
      (corner : point = Corners.sideStart (saved.geometryBox pair.1.1) pair.1.2 ∨
        point = Corners.sideFinish (saved.geometryBox pair.1.1) pair.1.2) :
      Crosses pair.1.1 pair.2.1 := by
    obtain ⟨value, bound, read⟩ := Membership.getElem_of_mem selected
    let index : Fin saved.geometry.pairs.length := ⟨value, bound⟩
    let retained := (saved.get index).2
    let key := Mesh.EdgeBank.signedKey retained.seam.first.1 retained.seam.first.2.val
    let sides (pair : SideOccurrence saved.geometry.width × SideOccurrence saved.geometry.width) :=
      (Corners.sideStart (saved.geometryBox pair.1.1) pair.1.2,
        Corners.sideFinish (saved.geometryBox pair.1.1) pair.1.2)
    have keyRead : key = sides pair :=
      (saved.first_signed_key index).trans (congrArg sides read)
    have onSide : point = key.1 ∨ point = key.2 :=
      Eq.mpr (congrArg (fun ends => point = ends.1 ∨ point = ends.2) keyRead) corner
    obtain ⟨sheet, firstAt, lastAt, path⟩ :=
      assembly.internal_leaf_vertex_path coordinates cell retained vertex onSide
    have positions := saved.positions_rows index sheet
    exact ⟨retained.firstPosition sheet, retained.lastPosition sheet,
      positions.1.trans (congrArg (fun pair => saved.geometryRow pair.1.1) read),
      positions.2.trans (congrArg (fun pair => saved.geometryRow pair.2.1) read),
      firstAt, lastAt, path⟩
  obtain ⟨firstSide, lastSide, start, finish, atPoint⟩ := geometric
  let firstEdge : SideOccurrence saved.geometry.width := (first, firstSide)
  let lastEdge : SideOccurrence saved.geometry.width := (last, lastSide)
  let box := (faces.regularAt cell).cell.box
  have opposite : SideOpposite _ box box saved.geometry.width_eq (firstEdge, lastEdge) := ⟨start, finish⟩
  rcases retained_pair saved.geometry saved.1.property box (faces.regularAt cell).cell.box_proper
    firstEdge lastEdge opposite with forward | reverse
  · exact positive (firstEdge, lastEdge) forward atPoint
  · have other : point = Corners.sideStart (saved.geometryBox last) lastSide ∨
        point = Corners.sideFinish (saved.geometryBox last) lastSide :=
      atPoint.elim (fun equal => .inr (equal.trans start)) (fun equal => .inl (equal.trans finish))
    obtain ⟨lastFace, firstFace, lastRow, firstRow, lastAt, firstAt, ⟨walk⟩⟩ :=
      positive (lastEdge, firstEdge) reverse other
    exact ⟨firstFace, lastFace, firstRow, lastRow, firstAt, lastAt,
      ⟨⟨walk.val.reverse, walk.property.reverse⟩⟩⟩

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
