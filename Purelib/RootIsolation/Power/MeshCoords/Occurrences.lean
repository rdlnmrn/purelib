module

public import Purelib.RootIsolation.Power.MeshCoords
import Purelib.RootIsolation.Power.Mesh
import Purelib.RootIsolation.Power.Mesh.Boundary
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Faces
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.RootIsolation.Power.Frame.Move
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rectangle.Partition.RectangularEdgeUniqueness
import Purelib.Topology.Mesh.IndexedQuadrilaterals.Basic
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Fin.Two
import Purelib.Data.List.Map
import Purelib.Data.List.Pairwise

/-! Literal triangle-edge occurrences in a retained lifted rectangular mesh. -/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open RectangularEdgeUniqueness
open RectangularEdgeUniqueness.IndexedQuadrilateral (RectangleCoordinates)
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Topology.Mesh.IndexedQuadrilaterals (IndexedQuadrilateral)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree}

/-- Translate the two native triangle boundaries to the six existing directed rectangle edges. -/
private def edgeKind (half : Fin 2) (side : Fin 3) : RectangleEdge.Kind :=
  match half.val, side.val with
  | 0, 0 => .bottom
  | 0, 1 => .right
  | 0, _ => .downDiagonal
  | _, 0 => .upDiagonal
  | _, 1 => .top
  | _, _ => .left

/-- Recover the native triangle half and side of each directed rectangle edge. -/
private def edgePosition : RectangleEdge.Kind → Fin 2 × Fin 3
  | .bottom => (0, 0)
  | .right => (0, 1)
  | .downDiagonal => (0, 2)
  | .upDiagonal => (1, 0)
  | .top => (1, 1)
  | .left => (1, 2)

/-- Both readings of the same native directed side preserve its bounded position and vertex labels. -/
private theorem edgeKind_read {count : Nat} (quad : IndexedQuadrilateral count)
    (half : Fin 2) (side : Fin 3) :
    (quad.face half).edge side = quad.edge (edgeKind half side) ∧
      edgePosition (edgeKind half side) = (half, side) := by
  rcases Fin.Two.finTwo_cases half with rfl | rfl
  all_goals
    match side with
    | ⟨0, _⟩ => exact ⟨rfl, rfl⟩
    | ⟨1, _⟩ => exact ⟨rfl, rfl⟩
    | ⟨2, _⟩ => exact ⟨rfl, rfl⟩
    | ⟨value + 3, bound⟩ => exact (Nat.not_lt_of_ge (Nat.le_add_left 3 value) bound).elim

/-- A saved leaf quadrilateral reads the original four coordinates of that same proper leaf. -/
private theorem rectangleCoordinates (mesh : Mesh budget) (leaf : Faces.Leaf mesh.vertices)
    (sheet : Fin degree.value) :
    RectangleCoordinates (leaf.2.quadrilateralAt sheet) mesh.vertices.coordinate leaf.1.val := by
  have original := mesh.vertices.quadrilateral_coordinates leaf.2.corners sheet
  exact Eq.mpr (congrArg (fun quad => RectangleCoordinates quad mesh.vertices.coordinate leaf.1.val)
    (leaf.2.quadrilateralAt_eq sheet)) ⟨original.1, original.2.1, original.2.2.1, original.2.2.2⟩

/-- Earlier and later bounded leaf rows retain the subdivision's original interior separation. -/
private theorem leaf_separated (mesh : Mesh budget) (coordinates : Coordinates mesh)
    (first last : Fin coordinates.count) (before : first.val < last.val) :
    (coordinates.leaf mesh first).1.val.InteriorSeparated (coordinates.leaf mesh last).1.val := by
  let boxOf := fun leaf : Faces.Leaf mesh.vertices => leaf.1.val
  let retained := mesh.leaves.map boxOf
  have boxes : retained = PreparedBoxPartitions.cells budget.depth cell.box :=
    (congrArg (List.map boxOf) mesh.leaves_eq).trans (mesh.vertices.faces_boxes mesh.atLeastTwo)
  have apart : retained.Pairwise Box.InteriorSeparated :=
    boxes.symm ▸ PreparedBoxPartitions.cells_interiorSeparated budget.depth cell.box
  let firstBound := first.isLt.trans_eq coordinates.count_eq
  let lastBound := last.isLt.trans_eq coordinates.count_eq
  let lengthRead := (Map.length_map boxOf mesh.leaves).symm
  let firstIndex : Fin retained.length := ⟨first.val, firstBound.trans_eq lengthRead⟩
  let lastIndex : Fin retained.length := ⟨last.val, lastBound.trans_eq lengthRead⟩
  have firstRead := Map.getElem_map boxOf mesh.leaves first.val firstBound firstIndex.isLt
  have lastRead := Map.getElem_map boxOf mesh.leaves last.val lastBound lastIndex.isLt
  exact (congrArg₂ Box.InteriorSeparated firstRead lastRead).mp
    (Pairwise.pairwise_get_of_val_lt apart firstIndex lastIndex before)

/-- The indexed start of a fixed native directed edge retains the original lower-left sheet. -/
private theorem edge_start_injective (mesh : Mesh budget) (leaf : Faces.Leaf mesh.vertices)
    (kind : RectangleEdge.Kind) :
    Function.Injective (fun sheet : Fin degree.value => ((leaf.2.quadrilateralAt sheet).edge kind).start) := by
  intro first last same
  let vertices := mesh.vertices
  let corners := leaf.2.corners
  have read (sheet : Fin degree.value) := congrArg
    (fun quad : IndexedQuadrilateral vertices.count => (quad.edge kind).start) (leaf.2.quadrilateralAt_eq sheet)
  have original := (read first).symm.trans (same.trans (read last))
  have recover (point : Gaussian.Basic.Canonical) (member : point ∈ vertices.coordinates)
      (label : Fin degree.value → Fin degree.value) (recoverSheet : label first = label last → first = last)
      (equal : vertices.index point member (label first) = vertices.index point member (label last)) :
      first = last := recoverSheet ((vertices.sheet_index point member (label first)).symm.trans
        ((congrArg vertices.sheet equal).trans (vertices.sheet_index point member (label last))))
  cases kind with
  | bottom => exact recover _ _ (fun sheet => sheet) (fun equal => equal) original
  | right =>
      exact recover _ _ corners.bottom.targetIndex (fun equal => corners.bottom.targetIndex_injective equal) original
  | downDiagonal | top =>
      exact recover _ _ (fun sheet => corners.right.targetIndex (corners.bottom.targetIndex sheet))
        (fun equal => corners.bottom.targetIndex_injective (corners.right.targetIndex_injective equal)) original
  | upDiagonal => exact recover _ _ (fun sheet => sheet) (fun equal => equal) original
  | left =>
      exact recover _ _ (fun sheet => corners.top.targetIndex
        (corners.right.targetIndex (corners.bottom.targetIndex sheet)))
        (fun equal => corners.bottom.targetIndex_injective
          (corners.right.targetIndex_injective (corners.top.targetIndex_injective equal))) original

/-- A literal indexed edge fixes the original leaf, sheet, half and directed side.

The subdivision excludes equal same-direction occurrences in different
leaves. Within one leaf the edge kind fixes the half and side, and its
actual indexed start recovers the original sheet through the saved moves.
-/
private theorem nativeEdge_injective (mesh : Mesh budget) (coordinates : Coordinates mesh) :
    Function.Injective (fun position : FaceIndex coordinates × Fin 3 =>
      (((coordinates.leaf mesh position.1.1).2.quadrilateralAt position.1.2.1).face position.1.2.2).edge
        position.2) := by
  rintro ⟨⟨firstRow, firstSheet, firstHalf⟩, firstSide⟩ ⟨⟨lastRow, lastSheet, lastHalf⟩, lastSide⟩ same
  let firstLeaf := coordinates.leaf mesh firstRow
  let lastLeaf := coordinates.leaf mesh lastRow
  let firstQuad := firstLeaf.2.quadrilateralAt firstSheet
  let lastQuad := lastLeaf.2.quadrilateralAt lastSheet
  let firstKind := edgeKind firstHalf firstSide
  let lastKind := edgeKind lastHalf lastSide
  have firstRead := edgeKind_read firstQuad firstHalf firstSide
  have lastRead := edgeKind_read lastQuad lastHalf lastSide
  have literal : firstQuad.edge firstKind = lastQuad.edge lastKind :=
    firstRead.1.symm.trans (same.trans lastRead.1)
  have firstProper := PreparedBoxPartitions.cells_proper budget.depth cell.box_proper firstLeaf.1.property
  have lastProper := PreparedBoxPartitions.cells_proper budget.depth cell.box_proper lastLeaf.1.property
  have base := (rectangleCoordinates mesh firstLeaf firstSheet).edge_coordinates firstKind
  have other := (rectangleCoordinates mesh lastLeaf lastSheet).edge_coordinates lastKind
  have ends := base.symm.trans ((congrArg (fun edge : OrientedEdge mesh.vertices.count =>
    (mesh.vertices.coordinate edge.start, mesh.vertices.coordinate edge.finish)) literal).trans other)
  have kinds : firstKind = lastKind := RectangleEdge.kind_eq_of_coordinates firstProper lastProper ends
  have rows : firstRow = lastRow := by
    rcases Nat.lt_trichotomy firstRow.val lastRow.val with before | equal | after
    · exact (RectangleEdge.separated_coordinates_ne firstProper lastProper
        (leaf_separated mesh coordinates firstRow lastRow before) firstKind lastKind ends).elim
    · exact Fin.ext equal
    · exact (RectangleEdge.separated_coordinates_ne lastProper firstProper
        (leaf_separated mesh coordinates lastRow firstRow after) lastKind firstKind ends.symm).elim
  have indices := firstRead.2.symm.trans ((congrArg edgePosition kinds).trans lastRead.2)
  have halves := congrArg Prod.fst indices
  have sides := congrArg Prod.snd indices
  subst lastRow
  have sameKind : firstQuad.edge firstKind = lastQuad.edge firstKind :=
    literal.trans (congrArg lastQuad.edge kinds.symm)
  have sheets : firstSheet = lastSheet :=
    edge_start_injective mesh firstLeaf firstKind (congrArg OrientedEdge.start sameKind)
  exact congrArg₂ Prod.mk (congrArg₂ Prod.mk (Eq.refl firstRow) (congrArg₂ Prod.mk sheets halves)) sides

/-- The actual directed index in the original triangle table is unique for a literal indexed edge. -/
public theorem triangleEdge_injective (mesh : Mesh budget) (coordinates : Coordinates mesh) :
    Function.Injective (fun position : Fin mesh.triangles.length × Fin 3 =>
      (mesh.triangulation.faces position.1).edge position.2) := by
  rintro ⟨first, firstSide⟩ ⟨last, lastSide⟩ same
  let firstPosition := decode mesh coordinates first
  let lastPosition := decode mesh coordinates last
  have firstRead := congrArg (fun triangle => triangle.edge firstSide) (face_decode mesh coordinates first)
  have lastRead := congrArg (fun triangle => triangle.edge lastSide) (face_decode mesh coordinates last)
  have native : (firstPosition, firstSide) = (lastPosition, lastSide) :=
    nativeEdge_injective mesh coordinates (firstRead.symm.trans (same.trans lastRead))
  have index := (encode_decode mesh coordinates first).symm.trans
    ((congrArg (encode mesh coordinates) (congrArg Prod.fst native)).trans (encode_decode mesh coordinates last))
  exact congrArg₂ Prod.mk index (congrArg Prod.snd native)

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates
