module

public import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.Counts
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation
public import Purelib.Topology.Surface.Triangulation.Euler
import Purelib.Data.List.Deduplicate
import Purelib.Data.List.Flatten.Index
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.Topology.Surface.Triangulation.Euler.Cells

/-! # The original base triangulation of the retained ordinary fine leaves -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Topology.Mesh (CoordinateTriangulation)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

variable {chosenDepth sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}

namespace PuncturedFaces.CellMeshes.Refinement

/-- Read the actual original leaf boxes in their retained regular-cell and leaf order. -/
def baseLeafBoxes (refined : Refinement cells chosenDepth) : List Box :=
  (List.ofFn (fun face : Fin faces.regulars.length => face)).flatMap fun face =>
    (refined.mesh face).leaves.map fun leaf => leaf.1.val

/-- The base word is the concatenation of the same original ordered regular-cell leaf blocks. -/
theorem baseLeafBoxes_eq (refined : Refinement cells chosenDepth) :
    refined.baseLeafBoxes = (List.ofFn (fun face : Fin faces.regulars.length => face)).flatMap fun face =>
      (refined.mesh face).leaves.map fun leaf => leaf.1.val := by
  unfold baseLeafBoxes
  rfl

/-- Each actual cell leaf block has the same retained width. -/
private theorem baseLeaf_width (refined : Refinement cells chosenDepth)
    (cell : Fin faces.regulars.length) :
    ((refined.mesh cell).leaves.map fun leaf => leaf.1.val).length = 4 ^ chosenDepth :=
  (Map.length_map _ _).trans ((refined.mesh cell).leafCount.trans (congrArg (4 ^ ·) (refined.depth_eq cell)))

/-- The base leaf position of the same retained cell and its own bounded leaf. -/
def baseLeafIndex (refined : Refinement cells chosenDepth)
    (cell : Fin faces.regulars.length) (leaf : Fin (refined.mesh cell).leaves.length) :
    Fin refined.baseLeafBoxes.length :=
  let cells := List.ofFn fun index : Fin faces.regulars.length => index
  let row : Fin cells.length := ⟨cell.val,
    Nat.lt_of_lt_of_eq cell.isLt OfFn.Basic.length_ofFn.symm⟩
  let column : Fin (4 ^ chosenDepth) := ⟨leaf.val,
    Nat.lt_of_lt_of_eq leaf.isLt ((Map.length_map _ _).symm.trans (baseLeaf_width refined cell))⟩
  ⟨row.val * 4 ^ chosenDepth + column.val,
    Flatten.flatMap_index_lt cells _ _ (fun index _ => baseLeaf_width refined index) row column⟩

/-- The base leaf position is the original cell ordinal times its width plus the original leaf ordinal. -/
theorem baseLeafIndex_val (refined : Refinement cells chosenDepth)
    (cell : Fin faces.regulars.length) (leaf : Fin (refined.mesh cell).leaves.length) :
    (refined.baseLeafIndex cell leaf).val = cell.val * 4 ^ chosenDepth + leaf.val := by
  unfold baseLeafIndex
  rfl

/-- The indexed base word reads the original box at the same retained cell and leaf positions. -/
theorem baseLeafBoxes_get (refined : Refinement cells chosenDepth)
    (cell : Fin faces.regulars.length) (leaf : Fin (refined.mesh cell).leaves.length) :
    refined.baseLeafBoxes.get (refined.baseLeafIndex cell leaf) = ((refined.mesh cell).leaves.get leaf).1.val := by
  let cells := List.ofFn fun index : Fin faces.regulars.length => index
  let boxes := fun index => (refined.mesh index).leaves.map fun leaf => leaf.1.val
  have rowBound : cell.val < cells.length := Nat.lt_of_lt_of_eq cell.isLt OfFn.Basic.length_ofFn.symm
  have columnBound : leaf.val < 4 ^ chosenDepth :=
    Nat.lt_of_lt_of_eq leaf.isLt ((Map.length_map _ _).symm.trans (baseLeaf_width refined cell))
  have combinedBound : cell.val * 4 ^ chosenDepth + leaf.val < (cells.flatMap boxes).length :=
    (refined.baseLeafIndex cell leaf).isLt
  have read := Flatten.getElem_flatMap_uniform cells boxes _ (fun index _ => baseLeaf_width refined index)
    cell.val rowBound leaf.val columnBound combinedBound
  change (cells.flatMap boxes)[cell.val * 4 ^ chosenDepth + leaf.val]'combinedBound = _
  exact read.trans (by
    rewrite [OfFn.Basic.getElem_ofFn _ cell rowBound]
    exact Map.getElem_map _ _ leaf.val leaf.isLt _)

/-- Every displayed base leaf belongs to a retained regular cell, with its actual bounded leaf occurrence. -/
theorem baseLeafBoxes_mem (refined : Refinement cells chosenDepth) {box : Box}
    (member : box ∈ refined.baseLeafBoxes) :
    ∃ (cell : Fin faces.regulars.length) (leaf : Fin (refined.mesh cell).leaves.length),
      ((refined.mesh cell).leaves.get leaf).1.val = box := by
  obtain ⟨cell, _, included⟩ := Flatten.mem_flatMap.mp member
  obtain ⟨leaf, present, same⟩ := Map.mem_map.mp included
  let leaves := (refined.mesh cell).leaves
  have found : leaf ∈ List.ofFn (fun position : Fin leaves.length => leaves.get position) :=
    (OfFn.Basic.ofFn_getElem leaves).symm ▸ present
  obtain ⟨position, read⟩ := OfFn.Basic.mem_ofFn.mp found
  exact ⟨cell, position, (congrArg (fun value => value.1.val) read).trans same⟩

/-- Each bounded original regular-cell leaf appears in the same indexed base word. -/
theorem baseLeafBox_mem (refined : Refinement cells chosenDepth)
    (cell : Fin faces.regulars.length) (leaf : Fin (refined.mesh cell).leaves.length) :
    ((refined.mesh cell).leaves.get leaf).1.val ∈ refined.baseLeafBoxes :=
  Flatten.mem_flatMap.mpr ⟨cell, OfFn.Basic.mem_ofFn.mpr ⟨cell, rfl⟩,
    Map.mem_map.mpr ⟨_, List.getElem_mem leaf.isLt, rfl⟩⟩

/-- The two oriented base halves of each original retained box, in the same occurrence order. -/
abbrev baseTriangles (refined : Refinement cells chosenDepth) : List CoordinateTriangle :=
  PreparedBoxTriangulation.boxTriangles refined.baseLeafBoxes

/-- The triangle list realizes the original base face census. -/
theorem baseTriangles_length (refined : Refinement cells chosenDepth) :
    refined.baseTriangles.length = refined.baseFaceCount := by
  have total : refined.baseLeafBoxes.length = faces.regulars.length * 4 ^ chosenDepth := by
    unfold baseLeafBoxes
    rw [Flatten.flatMap_length_of_constant _ _ (4 ^ chosenDepth) (fun face _ => baseLeaf_width refined face),
      OfFn.Basic.length_ofFn]
  exact (PreparedBoxTriangulation.boxTriangles_length _).trans ((congrArg (2 * ·) total).trans
    ((Nat.mul_comm _ _).trans ((Nat.mul_assoc _ _ _).trans refined.baseFaceCount_eq.symm)))

/-- The four corners belong to the original retained complete base-coordinate bank. -/
private theorem baseLeaf_corners (refined : Refinement cells chosenDepth) {box : Box}
    (member : box ∈ refined.baseLeafBoxes) :
    Corners.lowerLeft box ∈ refined.baseCoordinates ∧ Corners.lowerRight box ∈ refined.baseCoordinates ∧
      Corners.upperRight box ∈ refined.baseCoordinates ∧ Corners.upperLeft box ∈ refined.baseCoordinates := by
  obtain ⟨cell, position, same⟩ := refined.baseLeafBoxes_mem member
  let mesh := refined.mesh cell
  let leaf := mesh.leaves.get position
  have corners := Power.Frame.Preparation.Region.Budget.corners_mem _ leaf.1.property
  have lowerLeft := (refined.mem_baseCoordinates_iff _).mpr ⟨cell, mesh.vertices.member corners.1⟩
  have lowerRight := (refined.mem_baseCoordinates_iff _).mpr ⟨cell, mesh.vertices.member corners.2.1⟩
  have upperRight := (refined.mem_baseCoordinates_iff _).mpr ⟨cell, mesh.vertices.member corners.2.2.1⟩
  have upperLeft := (refined.mem_baseCoordinates_iff _).mpr ⟨cell, mesh.vertices.member corners.2.2.2⟩
  exact same ▸ ⟨lowerLeft, lowerRight, upperRight, upperLeft⟩

/-- The exact base triangle at any retained face position uses its original three coordinate-bank members. -/
private theorem baseTriangle_corners (refined : Refinement cells chosenDepth)
    (face : Fin refined.baseTriangles.length) :
    (refined.baseTriangles.get face).first ∈ refined.baseCoordinates ∧
      (refined.baseTriangles.get face).second ∈ refined.baseCoordinates ∧
      (refined.baseTriangles.get face).third ∈ refined.baseCoordinates := by
  let boxes := refined.baseLeafBoxes
  let box := boxes.get (PreparedBoxTriangulation.boxIndex boxes face)
  have corners := baseLeaf_corners refined (show box ∈ boxes from List.getElem_mem _)
  have read := PreparedBoxTriangulation.boxTriangles_get boxes face
  change refined.baseTriangles.get face = _ at read
  rewrite [read]
  by_cases lower : face.val % 2 = 0
  · rewrite [ite_eq_left lower]
    exact ⟨corners.1, corners.2.1, corners.2.2.1⟩
  · rewrite [ite_eq_right lower]
    exact ⟨corners.1, corners.2.2.1, corners.2.2.2⟩

/-- Both original oriented halves of each input box occur in the rectangle face word. -/
private theorem halves_mem {box : Box} :
    ∀ {boxes : List Box}, box ∈ boxes →
      PreparedBoxTriangulation.lowerTriangle box ∈ PreparedBoxTriangulation.boxTriangles boxes ∧
      PreparedBoxTriangulation.upperTriangle box ∈ PreparedBoxTriangulation.boxTriangles boxes
  | [], absent => (List.not_mem_nil absent).elim
  | first :: rest, member => by
    rcases Membership.mem_cons.mp member with equal | remaining
    · subst first
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
    · have retained := halves_mem remaining
      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ retained.1),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ retained.2)⟩

/-- The base vertex census is exactly the corner support of its retained actual triangle word. -/
theorem mem_baseCoordinates_iff_triangleVertices (refined : Refinement cells chosenDepth)
    (point : Gaussian.Basic.Canonical) :
    point ∈ refined.baseCoordinates ↔ point ∈ CoordinateTriangulation.triangleVertices refined.baseTriangles := by
  constructor
  · intro present
    obtain ⟨cell, member⟩ := (refined.mem_baseCoordinates_iff point).mp present
    let mesh := refined.mesh cell
    have raw : point ∈ _ := (Deduplicate.mem_deduplicateCandidates point _).mp
      (mesh.vertices.coordinates_eq ▸ member)
    obtain ⟨box, boxMem, corner⟩ := Flatten.mem_flatMap.mp raw
    have boxes : mesh.leaves.map (fun leaf => leaf.1.val) = _ :=
      (congrArg (List.map fun leaf => leaf.1.val) mesh.leaves_eq).trans
        (mesh.vertices.faces_boxes mesh.atLeastTwo)
    have inBase : box ∈ refined.baseLeafBoxes :=
      Flatten.mem_flatMap.mpr ⟨cell, OfFn.Basic.mem_ofFn.mpr ⟨cell, rfl⟩, boxes.symm ▸ boxMem⟩
    have halves := halves_mem inBase
    have lower := CoordinateTriangulation.triangleVertices_mem halves.1
    have upper := CoordinateTriangulation.triangleVertices_mem halves.2
    rcases Membership.mem_cons.mp corner with same | corner
    · exact same.symm ▸ lower.1
    rcases Membership.mem_cons.mp corner with same | corner
    · exact same.symm ▸ lower.2.1
    rcases Membership.mem_cons.mp corner with same | corner
    · exact same.symm ▸ lower.2.2
    rcases Membership.mem_cons.mp corner with same | absent
    · exact same.symm ▸ upper.2.2
    · exact (List.not_mem_nil absent).elim
  · intro present
    obtain ⟨face, first | second | third⟩ :=
      CoordinateTriangulation.triangleVertices_cases refined.baseTriangles point present
    · exact first.symm ▸ (baseTriangle_corners refined face).1
    · exact second.symm ▸ (baseTriangle_corners refined face).2.1
    · exact third.symm ▸ (baseTriangle_corners refined face).2.2

/-- Index the original ordinary base triangles by the same retained duplicate-free coordinate word.

The two halves of every retained leaf retain their orientation and order.
The supplied exact vertex bank and those same indexed faces feed the
existing finite incidence constructor once.
-/
def baseTriangulation (refined : Refinement cells chosenDepth) :
    CoordinateTriangulation refined.baseTriangles :=
  let indexed := CoordinateTriangulation.indexedFacesOfVertices refined.baseTriangles
    refined.baseCoordinates (baseTriangle_corners refined)
  let reading := CoordinateTriangulation.indexedFacesOfVertices_coordinates refined.baseTriangles
    refined.baseCoordinates (baseTriangle_corners refined)
  CoordinateTriangulation.ofFaces refined.baseTriangles refined.baseCoordinates indexed
    (fun face => (reading face).1) (fun face => (reading face).2.1) (fun face => (reading face).2.2)

/-- The actual base triangulation's computed boundary has no reverse pair. -/
theorem baseTriangulation_boundary_reduced (refined : Refinement cells chosenDepth) :
    refined.baseTriangulation.triangulation.boundary.Pairwise (fun first last => first ≠ last.reverse) := by
  unfold baseTriangulation
  exact CoordinateTriangulation.ofFaces_noReversePair _ _ _ _ _ _

/-- The actual base triangulation retains the exact previously counted original coordinate word. -/
theorem baseTriangulation_vertices (refined : Refinement cells chosenDepth) :
    refined.baseTriangulation.vertices = refined.baseCoordinates :=
  (CoordinateTriangulation.ofFaces_caches _ _ _ _ _ _).1

/-- The actual base indexed face reads the same lower or upper oriented triangle of its retained leaf. -/
theorem baseTriangulation_face (refined : Refinement cells chosenDepth)
    (face : Fin refined.baseTriangles.length) :
    let mesh := refined.baseTriangulation
    let indexed := mesh.triangulation.faces face
    let box := refined.baseLeafBoxes.get (PreparedBoxTriangulation.boxIndex refined.baseLeafBoxes face)
    let expected : CoordinateTriangle := if face.val % 2 = 0 then PreparedBoxTriangulation.lowerTriangle box
      else PreparedBoxTriangulation.upperTriangle box
    mesh.coordinate indexed.first = expected.first ∧ mesh.coordinate indexed.second = expected.second ∧
      mesh.coordinate indexed.third = expected.third := by
  intro mesh indexed box expected
  have corners := mesh.face_coordinates face
  have read : refined.baseTriangles.get face = expected :=
    PreparedBoxTriangulation.boxTriangles_get refined.baseLeafBoxes face
  exact ⟨corners.1.trans (congrArg CoordinateTriangle.first read),
    corners.2.1.trans (congrArg CoordinateTriangle.second read),
    corners.2.2.trans (congrArg CoordinateTriangle.third read)⟩

/-- The base Euler characteristic reads its exact vertex and face censuses and its computed residual boundary. -/
theorem twice_baseEulerCharacteristic (refined : Refinement cells chosenDepth) :
    let mesh := refined.baseTriangulation
    2 * mesh.triangulation.eulerCharacteristic =
      2 * (refined.baseCoordinates.length : Int) - (mesh.triangulation.boundary.length : Int) -
        (refined.baseFaceCount : Int) := by
  intro mesh
  have value := mesh.triangulation.twice_eulerCharacteristic
  exact value.trans (congrArg (fun pair : Nat × Nat =>
    2 * (pair.1 : Int) - (mesh.triangulation.boundary.length : Int) - (pair.2 : Int))
    (congrArg₂ Prod.mk (congrArg List.length refined.baseTriangulation_vertices)
      refined.baseTriangles_length))

end PuncturedFaces.CellMeshes.Refinement
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
