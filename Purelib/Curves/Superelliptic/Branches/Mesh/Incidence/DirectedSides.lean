module

public import Purelib.Curves.Superelliptic.Branches.MeshCoords.Faces
public import Purelib.RootIsolation.Power.MeshCoords.Sides
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.Hosts
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation.DirectedSides
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Faces.DirectedSides
import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.List.Map
import Purelib.Data.List.Pairwise
import Purelib.Geometry.Rational.Box.Separation
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Topology.Polygon.Stokes.Occurrences

/-! # Original owners of directed face sides in ordinary lifted incidence -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.List
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceEdge)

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

/-- On one original ordinary leaf, equal assembled directed edges identify the same sheet, half and side.

The common vertex map is injective on the actual original cell. The
same retained local face decoder and its sheet transports therefore
recover the original lifted triangle and directed side occurrence.
-/
public theorem leaf_edge_injective (assembly : Incidence meshes) (coordinates : Refinement.Coordinates refined)
    (cell : Fin faces.regulars.length) (leaf : Fin (coordinates.get cell).count)
    (firstSheet lastSheet : Fin degree.value) (firstHalf lastHalf : Fin 2) (firstSide lastSide : Fin 3) :
    let index := fun (sheet : Fin degree.value) (half : Fin 2) =>
      assembly.encode cell (Mesh.Coordinates.encode (refined.mesh cell) (coordinates.get cell) ⟨leaf, sheet, half⟩)
    (assembly.triangulation.faces (index firstSheet firstHalf)).edge firstSide =
      (assembly.triangulation.faces (index lastSheet lastHalf)).edge lastSide →
    firstSheet = lastSheet ∧ firstHalf = lastHalf ∧ firstSide = lastSide := by
  intro index same
  let mesh := refined.mesh cell
  let localCoordinates := coordinates.get cell
  let native := fun (sheet : Fin degree.value) (half : Fin 2) =>
    Mesh.Coordinates.encode mesh localCoordinates ⟨leaf, sheet, half⟩
  let owner := (Mesh.Coordinates.leaf mesh localCoordinates leaf).2
  let readEdge (side : Fin 3) (triangle : Stokes.OrientedTriangle mesh.vertices.count) := triangle.edge side
  have firstRead := assembly.edge_encode cell (native firstSheet firstHalf) firstSide
  have lastRead := assembly.edge_encode cell (native lastSheet lastHalf) lastSide
  have equal := VertexSewing.OrientedEdge.map_injective (identified.cellMap cell) (identified.cell_injective cell)
    (firstRead.symm.trans (same.trans lastRead))
  have firstOwner := congrArg (readEdge firstSide)
    (Mesh.Coordinates.face_encode mesh localCoordinates ⟨leaf, firstSheet, firstHalf⟩)
  have lastOwner := congrArg (readEdge lastSide)
    (Mesh.Coordinates.face_encode mesh localCoordinates ⟨leaf, lastSheet, lastHalf⟩)
  exact owner.quadrilateralAt_edge_injective mesh.vertices firstSheet lastSheet firstHalf lastHalf firstSide lastSide
    (firstOwner.symm.trans (equal.trans lastOwner))

/-- The exact ordered endpoint coordinates of an encoded lifted face side. -/
public theorem leaf_edge_coordinates (assembly : Incidence meshes) (coordinates : Refinement.Coordinates refined)
    (cell : Fin faces.regulars.length) (leaf : Fin (coordinates.get cell).count)
    (sheet : Fin degree.value) (half : Fin 2) (side : Fin 3) :
    let mesh := refined.mesh cell
    let localCoordinates := coordinates.get cell
    let index := assembly.encode cell (Mesh.Coordinates.encode mesh localCoordinates ⟨leaf, sheet, half⟩)
    let original := assembly.triangulation.faces index
    let box := (Mesh.Coordinates.leaf mesh localCoordinates leaf).1.val
    (vertices.coordinate (original.edge side).start, vertices.coordinate (original.edge side).finish) =
      PreparedBoxTriangulation.directedSide box half side := by
  let mesh := refined.mesh cell
  let localCoordinates := coordinates.get cell
  let native := Mesh.Coordinates.encode mesh localCoordinates ⟨leaf, sheet, half⟩
  let original := (mesh.triangulation.faces native).edge side
  let owner := (Mesh.Coordinates.leaf mesh localCoordinates leaf).2
  let read (edge : Stokes.OrientedEdge vertices.count) :=
    (vertices.coordinate edge.start, vertices.coordinate edge.finish)
  let localRead (triangle : Stokes.OrientedTriangle mesh.vertices.count) :=
    (mesh.vertices.coordinate (triangle.edge side).start, mesh.vertices.coordinate (triangle.edge side).finish)
  have mapped : read (VertexSewing.OrientedEdge.map (identified.cellMap cell) original) =
      localRead (mesh.triangulation.faces native) :=
    Prod.ext (identified.cellMap_coordinate cell original.start).symm
      (identified.cellMap_coordinate cell original.finish).symm
  have face := congrArg localRead (Mesh.Coordinates.face_encode mesh localCoordinates ⟨leaf, sheet, half⟩)
  exact (congrArg read (assembly.edge_encode cell native side)).trans
    (mapped.trans (face.trans (owner.quadrilateralAt_edge_coordinates mesh.vertices sheet half side)))

/-- Distinct actual leaf slots of a retained cell have interior-separated boxes. -/
private theorem leaf_slots_separated (coordinates : Refinement.Coordinates refined)
    (cell : Fin faces.regulars.length) (first last : Fin (coordinates.get cell).count)
    (different : first ≠ last) :
    let mesh := refined.mesh cell
    let localCoordinates := coordinates.get cell
    (Mesh.Coordinates.leaf mesh localCoordinates first).1.val.InteriorSeparated
      (Mesh.Coordinates.leaf mesh localCoordinates last).1.val := by
  let mesh := refined.mesh cell
  let localCoordinates := coordinates.get cell
  let boxOf := fun leaf : Faces.Leaf mesh.vertices => leaf.1.val
  let boxes := mesh.leaves.map boxOf
  have boxesRead := (congrArg (List.map boxOf) mesh.leaves_eq).trans (mesh.vertices.faces_boxes mesh.atLeastTwo)
  have separated : boxes.Pairwise Box.InteriorSeparated :=
    Eq.mpr (congrArg (fun word => word.Pairwise Box.InteriorSeparated) boxesRead)
      (PreparedBoxPartitions.cells_interiorSeparated _ _)
  have bound (index : Fin localCoordinates.count) : index.val < mesh.leaves.length :=
    Nat.lt_of_lt_of_eq index.isLt localCoordinates.count_eq
  have lengthRead : boxes.length = mesh.leaves.length := Map.length_map _ _
  let left : Fin boxes.length := ⟨first.val, Nat.lt_of_lt_of_eq (bound first) lengthRead.symm⟩
  let right : Fin boxes.length := ⟨last.val, Nat.lt_of_lt_of_eq (bound last) lengthRead.symm⟩
  have readFirst : boxes.get left = (Mesh.Coordinates.leaf mesh localCoordinates first).1.val :=
    Map.getElem_map _ _ first.val (bound first) left.isLt
  have readLast : boxes.get right = (Mesh.Coordinates.leaf mesh localCoordinates last).1.val :=
    Map.getElem_map _ _ last.val (bound last) right.isLt
  have original : (boxes.get left).InteriorSeparated (boxes.get right) := by
    rcases Nat.lt_trichotomy first.val last.val with before | equal | after
    · exact List.Pairwise.pairwise_get_of_val_lt separated left right before
    · exact (different (Fin.ext equal)).elim
    · exact Box.interiorSeparated_symm (List.Pairwise.pairwise_get_of_val_lt separated right left after)
  exact Eq.mp (congrArg₂ Box.InteriorSeparated readFirst readLast) original

/-- The planar directed side identifies its original regular cell, leaf, half and side.

Distinct original rectangles are interior-separated, and the two halves of
a proper rectangle have distinct directed sides. The equality keeps the
finite positions in the actual retained coordinate banks.
-/
public theorem leaf_side_coordinates_injective (coordinates : Refinement.Coordinates refined)
    (firstCell lastCell : Fin faces.regulars.length)
    (firstLeaf : Fin (coordinates.get firstCell).count) (lastLeaf : Fin (coordinates.get lastCell).count)
    (firstHalf lastHalf : Fin 2) (firstSide lastSide : Fin 3) :
    let left := (Mesh.Coordinates.leaf (refined.mesh firstCell) (coordinates.get firstCell) firstLeaf).1.val
    let right := (Mesh.Coordinates.leaf (refined.mesh lastCell) (coordinates.get lastCell) lastLeaf).1.val
    PreparedBoxTriangulation.directedSide left firstHalf firstSide =
      PreparedBoxTriangulation.directedSide right lastHalf lastSide →
    firstCell = lastCell ∧ firstLeaf.val = lastLeaf.val ∧ firstHalf = lastHalf ∧ firstSide = lastSide := by
  intro left right same
  have firstProper := PreparedBoxPartitions.cells_proper _ (faces.regularAt firstCell).cell.box_proper
    (Mesh.Coordinates.leaf (refined.mesh firstCell) (coordinates.get firstCell) firstLeaf).1.property
  have lastProper := PreparedBoxPartitions.cells_proper _ (faces.regularAt lastCell).cell.box_proper
    (Mesh.Coordinates.leaf (refined.mesh lastCell) (coordinates.get lastCell) lastLeaf).1.property
  have sameCell : firstCell = lastCell := by
    by_cases cell : firstCell = lastCell
    · exact cell
    · have separated := (faces.regularAt_separated firstCell lastCell cell).of_refines
        (PreparedBoxPartitions.cells_refine _ _
          (Mesh.Coordinates.leaf (refined.mesh firstCell) (coordinates.get firstCell) firstLeaf).1.property)
        (PreparedBoxPartitions.cells_refine _ _
          (Mesh.Coordinates.leaf (refined.mesh lastCell) (coordinates.get lastCell) lastLeaf).1.property)
      exact (PreparedBoxTriangulation.directedSide_disjoint firstProper lastProper separated
        firstHalf lastHalf firstSide lastSide same).elim
  subst lastCell
  have sameLeaf : firstLeaf = lastLeaf := by
    by_cases leaf : firstLeaf = lastLeaf
    · exact leaf
    · exact (PreparedBoxTriangulation.directedSide_disjoint firstProper lastProper
        (leaf_slots_separated coordinates firstCell firstLeaf lastLeaf leaf)
        firstHalf lastHalf firstSide lastSide same).elim
  subst lastLeaf
  exact ⟨rfl, rfl, PreparedBoxTriangulation.directedSide_injective left firstProper
    firstHalf lastHalf firstSide lastSide same⟩

/-- Opposite directed edges on distinct leaves of one cell read genuine native perimeter sides.

The retained leaf boxes are interior-separated. Their exact ordered
coordinate readbacks exclude a diagonal and recover its original
four-side position in the chosen leaf.
-/
public theorem opposite_leaf_perimeter (assembly : Incidence meshes) (coordinates : Refinement.Coordinates refined)
    (cell : Fin faces.regulars.length) (firstLeaf lastLeaf : Fin (coordinates.get cell).count)
    (distinct : firstLeaf ≠ lastLeaf)
    (firstSheet lastSheet : Fin degree.value) (firstHalf lastHalf : Fin 2) (firstSide lastSide : Fin 3) :
    let first := assembly.encode cell
      (Mesh.Coordinates.encode (refined.mesh cell) (coordinates.get cell) ⟨firstLeaf, firstSheet, firstHalf⟩)
    let last := assembly.encode cell
      (Mesh.Coordinates.encode (refined.mesh cell) (coordinates.get cell) ⟨lastLeaf, lastSheet, lastHalf⟩)
    (assembly.triangulation.faces first).edge firstSide =
      ((assembly.triangulation.faces last).edge lastSide).reverse →
    ∃ side : Fin 4, Mesh.Coordinates.sideHalf side = firstHalf ∧
      (Mesh.Coordinates.sideCorners side false).1 = firstSide := by
  intro first last opposite
  let key (edge : Stokes.OrientedEdge vertices.count) :=
    (vertices.coordinate edge.start, vertices.coordinate edge.finish)
  let leaf := (Mesh.Coordinates.leaf (refined.mesh cell) (coordinates.get cell) firstLeaf).1
  have proper := PreparedBoxPartitions.cells_proper _ (faces.regularAt cell).cell.box_proper leaf.property
  have separated := leaf_slots_separated coordinates cell firstLeaf lastLeaf distinct
  have before := leaf_edge_coordinates assembly coordinates cell firstLeaf firstSheet firstHalf firstSide
  have after := leaf_edge_coordinates assembly coordinates cell lastLeaf lastSheet lastHalf lastSide
  have keys := before.symm.trans ((congrArg key opposite).trans (congrArg Prod.swap after))
  have perimeter := PreparedBoxTriangulation.directedSide_boundary_of_opposite proper separated firstHalf lastHalf
    firstSide lastSide keys
  rcases PreparedBoxTriangulation.directedSide_perimeter_positions _ proper firstHalf firstSide perimeter with
    ⟨half, side | side⟩ | ⟨half, side | side⟩
  · exact ⟨0, half.symm, side.symm⟩
  · exact ⟨1, half.symm, side.symm⟩
  · exact ⟨2, half.symm, side.symm⟩
  · exact ⟨3, half.symm, side.symm⟩

/-- Interior-separated original leaves have disjoint directed sides in the same ordinary assembly. -/
private theorem leaf_edges_disjoint (assembly : Incidence meshes) (coordinates : Refinement.Coordinates refined)
    (firstCell lastCell : Fin faces.regulars.length)
    (firstLeaf : Fin (coordinates.get firstCell).count) (lastLeaf : Fin (coordinates.get lastCell).count)
    (firstSheet lastSheet : Fin degree.value) (firstHalf lastHalf : Fin 2) (firstSide lastSide : Fin 3)
    (separated : Box.InteriorSeparated
      (Mesh.Coordinates.leaf (refined.mesh firstCell) (coordinates.get firstCell) firstLeaf).1.val
      (Mesh.Coordinates.leaf (refined.mesh lastCell) (coordinates.get lastCell) lastLeaf).1.val) :
    let first := assembly.encode firstCell
      (Mesh.Coordinates.encode (refined.mesh firstCell) (coordinates.get firstCell) ⟨firstLeaf, firstSheet, firstHalf⟩)
    let last := assembly.encode lastCell
      (Mesh.Coordinates.encode (refined.mesh lastCell) (coordinates.get lastCell) ⟨lastLeaf, lastSheet, lastHalf⟩)
    (assembly.triangulation.faces first).edge firstSide = (assembly.triangulation.faces last).edge lastSide →
    False := by
  intro first last same
  let read (edge : Stokes.OrientedEdge vertices.count) :=
    (vertices.coordinate edge.start, vertices.coordinate edge.finish)
  let left := (Mesh.Coordinates.leaf (refined.mesh firstCell) (coordinates.get firstCell) firstLeaf).1
  let right := (Mesh.Coordinates.leaf (refined.mesh lastCell) (coordinates.get lastCell) lastLeaf).1
  have firstProper := PreparedBoxPartitions.cells_proper _ (faces.regularAt firstCell).cell.box_proper left.property
  have lastProper := PreparedBoxPartitions.cells_proper _ (faces.regularAt lastCell).cell.box_proper right.property
  have firstRead := leaf_edge_coordinates assembly coordinates firstCell firstLeaf firstSheet firstHalf firstSide
  have lastRead := leaf_edge_coordinates assembly coordinates lastCell lastLeaf lastSheet lastHalf lastSide
  exact PreparedBoxTriangulation.directedSide_disjoint firstProper lastProper separated firstHalf lastHalf
    firstSide lastSide (firstRead.symm.trans ((congrArg read same).trans lastRead))

/-- Equal directed edges determine their original ordinary encoded face and side. -/
private theorem encoded_edge_injective (assembly : Incidence meshes) (coordinates : Refinement.Coordinates refined)
    (firstCell lastCell : Fin faces.regulars.length)
    (firstLeaf : Fin (coordinates.get firstCell).count) (lastLeaf : Fin (coordinates.get lastCell).count)
    (firstSheet lastSheet : Fin degree.value) (firstHalf lastHalf : Fin 2) (firstSide lastSide : Fin 3) :
    let first := assembly.encode firstCell
      (Mesh.Coordinates.encode (refined.mesh firstCell) (coordinates.get firstCell) ⟨firstLeaf, firstSheet, firstHalf⟩)
    let last := assembly.encode lastCell
      (Mesh.Coordinates.encode (refined.mesh lastCell) (coordinates.get lastCell) ⟨lastLeaf, lastSheet, lastHalf⟩)
    (assembly.triangulation.faces first).edge firstSide = (assembly.triangulation.faces last).edge lastSide →
    first = last ∧ firstSide = lastSide := by
  intro first last same
  by_cases sameCell : firstCell = lastCell
  · subst lastCell
    by_cases sameLeaf : firstLeaf = lastLeaf
    · subst lastLeaf
      obtain ⟨sheet, half, side⟩ := assembly.leaf_edge_injective coordinates firstCell firstLeaf
        firstSheet lastSheet firstHalf lastHalf firstSide lastSide same
      cases sheet
      cases half
      exact ⟨rfl, side⟩
    · exact (leaf_edges_disjoint assembly coordinates firstCell firstCell firstLeaf lastLeaf
        firstSheet lastSheet firstHalf lastHalf firstSide lastSide
        (leaf_slots_separated coordinates firstCell firstLeaf lastLeaf sameLeaf) same).elim
  · let left := (Mesh.Coordinates.leaf (refined.mesh firstCell) (coordinates.get firstCell) firstLeaf).1
    let right := (Mesh.Coordinates.leaf (refined.mesh lastCell) (coordinates.get lastCell) lastLeaf).1
    have separated := (faces.regularAt_separated firstCell lastCell sameCell).of_refines
      (PreparedBoxPartitions.cells_refine _ _ left.property) (PreparedBoxPartitions.cells_refine _ _ right.property)
    exact (leaf_edges_disjoint assembly coordinates firstCell lastCell firstLeaf lastLeaf
      firstSheet lastSheet firstHalf lastHalf firstSide lastSide separated same).elim

/-- Equal directed sides of the ordinary assembly recover the exact original face and side.

The original cell and leaf owners are identified by the ordered base edge
and separation of the retained boxes. Inside one leaf the common lifted
vertex recovers the exact original sheet, half and side.
-/
public theorem face_edge_injective (assembly : Incidence meshes) (coordinates : Refinement.Coordinates refined)
    (first last : Fin assembly.count) (firstSide lastSide : Fin 3)
    (same : (assembly.triangulation.faces first).edge firstSide =
      (assembly.triangulation.faces last).edge lastSide) :
    first = last ∧ firstSide = lastSide := by
  let left : SourceEdge assembly.count := ⟨first, firstSide, cyclicSuccessor (by decide) firstSide⟩
  let right : SourceEdge assembly.count := ⟨last, lastSide, cyclicSuccessor (by decide) lastSide⟩
  let leftPosition := Refinement.Coordinates.sourcePosition refined coordinates assembly left
  let rightPosition := Refinement.Coordinates.sourcePosition refined coordinates assembly right
  have leftRead := Refinement.Coordinates.sourcePosition_index refined coordinates assembly left
  have rightRead := Refinement.Coordinates.sourcePosition_index refined coordinates assembly right
  let edge (side : Fin 3) (index : Fin assembly.count) := (assembly.triangulation.faces index).edge side
  have result := encoded_edge_injective assembly coordinates leftPosition.1 rightPosition.1
    leftPosition.2.1 rightPosition.2.1 leftPosition.2.2.1 rightPosition.2.2.1
    leftPosition.2.2.2 rightPosition.2.2.2 firstSide lastSide
    ((congrArg (edge firstSide) leftRead).trans (same.trans (congrArg (edge lastSide) rightRead).symm))
  exact ⟨leftRead.symm.trans (result.1.trans rightRead), result.2⟩

/-- The complete ordinary incidence has no repeated directed triangle-side occurrence. -/
public theorem edgeOccurrences_nodup (assembly : Incidence meshes) (coordinates : Refinement.Coordinates refined) :
    (Stokes.triangleEdgeOccurrences assembly.triangulation.faces).Nodup :=
  Stokes.triangleEdgeOccurrences_nodup assembly.triangulation.faces
    (fun first firstSide last lastSide => assembly.face_edge_injective coordinates first last firstSide lastSide)

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
