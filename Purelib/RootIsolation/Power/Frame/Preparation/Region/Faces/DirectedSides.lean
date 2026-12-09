module

public import Purelib.RootIsolation.Power.Mesh.Boundary
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation.DirectedSides
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Topology.Polygon.Stokes
import Purelib.Geometry.Rational.Box.Gaussian.Corners

-- The finite slot proofs reduce the opaque IndexedQuadrilateral.faceCorner table.
import Purelib.Topology.Mesh.IndexedQuadrilaterals

/-! # Directed face owners on one retained lifted leaf

The four original corner coordinates distinguish its two oriented triangle
halves and their side positions. At any fixed corner, the original corner
transports distinguish all saved sheet choices.
-/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget

open Purelib
open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.IndexedQuadrilaterals
open Purelib.Topology.Polygon.Stokes

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial ambient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box} {budget : Budget cell clearance degree}
  {leaf : Box} {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}

/-- The four original corners select their bounded positions in a proper box. -/
public theorem leafCorner_injective (proper : leaf.Proper) :
    Function.Injective (Box.Gaussian.Corners.sideStart leaf) := by
  intro first
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible)))) first
  all_goals
    intro last
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible)))) last
  all_goals
    intro same
    first
    | rfl
    | exact False.elim ((ne_of_lt proper.1) (congrArg Canonical.re same))
    | exact False.elim ((ne_of_lt proper.1) (congrArg Canonical.re same).symm)
    | exact False.elim ((ne_of_lt proper.2) (congrArg Canonical.im same))
    | exact False.elim ((ne_of_lt proper.2) (congrArg Canonical.im same).symm)

/-- A directed triangle side is the same two ordered corner slots of the original quadrilateral. -/
private theorem edge_corners {count : Nat} (quad : IndexedQuadrilateral count) (half : Fin 2) :
    ∀ side : Fin 3, (quad.face half).edge side =
      ⟨quad.corner (IndexedQuadrilateral.faceCorner half side),
        quad.corner (IndexedQuadrilateral.faceCorner half (cyclicSuccessor (by decide) side))⟩ := by
  refine Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible)) half
  all_goals
    intro side
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun impossible => nomatch impossible))) side

/-- The two ordered corners of a half-side determine its original half and side numbers. -/
private theorem sideSlots_injective :
    ∀ (firstHalf lastHalf : Fin 2) (firstSide lastSide : Fin 3),
      IndexedQuadrilateral.faceCorner firstHalf firstSide = IndexedQuadrilateral.faceCorner lastHalf lastSide →
      IndexedQuadrilateral.faceCorner firstHalf (cyclicSuccessor (by decide) firstSide) =
        IndexedQuadrilateral.faceCorner lastHalf (cyclicSuccessor (by decide) lastSide) →
      firstHalf = lastHalf ∧ firstSide = lastSide := by
  decide

/-- Reversing the original triangle side's corner slots selects the two sides of the same diagonal. -/
private theorem oppositeSlots :
    ∀ (firstHalf lastHalf : Fin 2) (firstSide lastSide : Fin 3),
      IndexedQuadrilateral.faceCorner firstHalf firstSide =
        IndexedQuadrilateral.faceCorner lastHalf (cyclicSuccessor (by decide) lastSide) →
      IndexedQuadrilateral.faceCorner firstHalf (cyclicSuccessor (by decide) firstSide) =
        IndexedQuadrilateral.faceCorner lastHalf lastSide →
      (firstHalf = 0 ∧ firstSide = 2 ∧ lastHalf = 1 ∧ lastSide = 0) ∨
        (firstHalf = 1 ∧ firstSide = 0 ∧ lastHalf = 0 ∧ lastSide = 2) := by
  decide

/-- The original lifted quadrilateral corner reads its same base coordinate. -/
public theorem liftedCorner_coordinate (vertices : Vertices budget) (corners : Budget.Corners budget leaf member)
    (sheet : Fin degree.value) (slot : Fin 4) :
    vertices.coordinate ((vertices.quadrilateral corners sheet).corner slot) =
      Box.Gaussian.Corners.sideStart leaf slot := by
  have points := vertices.quadrilateral_coordinates corners sheet
  exact Fin.cases points.1 (Fin.cases points.2.1 (Fin.cases points.2.2.1 (Fin.cases points.2.2.2
    (fun impossible => nomatch impossible)))) slot

/-- An actual indexed corner fixes its original incoming sheet in the retained quadrilateral. -/
public theorem liftedCorner_sheet (vertices : Vertices budget) (corners : Budget.Corners budget leaf member)
    (slot : Fin 4) : Function.Injective (fun sheet => (vertices.quadrilateral corners sheet).corner slot) := by
  let included := budget.corners_mem member
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible)))) slot
  · intro first last same
    have read (sheet : Fin degree.value) :
        vertices.sheet ((vertices.quadrilateral corners sheet).corner 0) = sheet :=
      vertices.sheet_index (Box.Gaussian.Corners.lowerLeft leaf) (vertices.member included.1) sheet
    exact (read first).symm.trans ((congrArg vertices.sheet same).trans (read last))
  · intro first last same
    have read (sheet : Fin degree.value) :
        vertices.sheet ((vertices.quadrilateral corners sheet).corner 1) = corners.bottom.targetIndex sheet :=
      vertices.sheet_index (Box.Gaussian.Corners.lowerRight leaf) (vertices.member included.2.1) _
    exact corners.bottom.targetIndex_injective
      ((read first).symm.trans ((congrArg vertices.sheet same).trans (read last)))
  · intro first last same
    have read (sheet : Fin degree.value) :
        vertices.sheet ((vertices.quadrilateral corners sheet).corner 2) =
          corners.right.targetIndex (corners.bottom.targetIndex sheet) :=
      vertices.sheet_index (Box.Gaussian.Corners.upperRight leaf) (vertices.member included.2.2.1) _
    exact corners.bottom.targetIndex_injective (corners.right.targetIndex_injective
      ((read first).symm.trans ((congrArg vertices.sheet same).trans (read last))))
  · intro first last same
    have read (sheet : Fin degree.value) :
        vertices.sheet ((vertices.quadrilateral corners sheet).corner 3) =
          corners.top.targetIndex (corners.right.targetIndex (corners.bottom.targetIndex sheet)) :=
      vertices.sheet_index (Box.Gaussian.Corners.upperLeft leaf) (vertices.member included.2.2.2) _
    exact corners.bottom.targetIndex_injective (corners.right.targetIndex_injective
      (corners.top.targetIndex_injective
        ((read first).symm.trans ((congrArg vertices.sheet same).trans (read last)))))

namespace Faces

/-- Equal directed sides on one retained leaf determine the same sheet, half and side.

The exact base corner coordinates determine the half and corner slots.
The saved moving-root bijections then recover the original incoming sheet
from the common first indexed vertex at that same slot.
-/
public theorem quadrilateralAt_edge_injective (vertices : Vertices budget) (faces : Faces vertices leaf member)
    (firstSheet lastSheet : Fin degree.value) (firstHalf lastHalf : Fin 2) (firstSide lastSide : Fin 3)
    (same : ((faces.quadrilateralAt firstSheet).face firstHalf).edge firstSide =
      ((faces.quadrilateralAt lastSheet).face lastHalf).edge lastSide) :
    firstSheet = lastSheet ∧ firstHalf = lastHalf ∧ firstSide = lastSide := by
  let first := vertices.quadrilateral faces.corners firstSheet
  let last := vertices.quadrilateral faces.corners lastSheet
  let firstSlot := IndexedQuadrilateral.faceCorner firstHalf firstSide
  let lastSlot := IndexedQuadrilateral.faceCorner lastHalf lastSide
  let firstNext := IndexedQuadrilateral.faceCorner firstHalf (cyclicSuccessor (by decide) firstSide)
  let lastNext := IndexedQuadrilateral.faceCorner lastHalf (cyclicSuccessor (by decide) lastSide)
  let readFirst (quad : IndexedQuadrilateral vertices.count) := (quad.face firstHalf).edge firstSide
  let readLast (quad : IndexedQuadrilateral vertices.count) := (quad.face lastHalf).edge lastSide
  have original : (first.face firstHalf).edge firstSide = (last.face lastHalf).edge lastSide :=
    (congrArg readFirst (faces.quadrilateralAt_eq firstSheet)).symm.trans
      (same.trans (congrArg readLast (faces.quadrilateralAt_eq lastSheet)))
  have ordered := (edge_corners first firstHalf firstSide).symm.trans
    (original.trans (edge_corners last lastHalf lastSide))
  have start : first.corner firstSlot = last.corner lastSlot := congrArg OrientedEdge.start ordered
  have finish : first.corner firstNext = last.corner lastNext := congrArg OrientedEdge.finish ordered
  have proper := PreparedBoxPartitions.cells_proper budget.depth cell.box_proper member
  have identified {firstSlot lastSlot : Fin 4}
      (equal : first.corner firstSlot = last.corner lastSlot) : firstSlot = lastSlot :=
    leafCorner_injective proper
      ((liftedCorner_coordinate vertices faces.corners firstSheet firstSlot).symm.trans
        ((congrArg vertices.coordinate equal).trans
          (liftedCorner_coordinate vertices faces.corners lastSheet lastSlot)))
  have sameSlot := identified start
  have shape := sideSlots_injective firstHalf lastHalf firstSide lastSide sameSlot (identified finish)
  have sheet := liftedCorner_sheet vertices faces.corners firstSlot
    (start.trans (congrArg last.corner sameSlot.symm))
  exact ⟨sheet, shape.1, shape.2⟩

/-- Opposite sides on one saved leaf are the two diagonal directions on its same original sheet.

The four original corner coordinates recover the reversed corner slots,
and the saved corner transport recovers the common incoming sheet.
-/
public theorem quadrilateralAt_opposite_diagonal (vertices : Vertices budget) (faces : Faces vertices leaf member)
    (firstSheet lastSheet : Fin degree.value) (firstHalf lastHalf : Fin 2) (firstSide lastSide : Fin 3)
    (opposite : ((faces.quadrilateralAt firstSheet).face firstHalf).edge firstSide =
      (((faces.quadrilateralAt lastSheet).face lastHalf).edge lastSide).reverse) :
    firstSheet = lastSheet ∧
      ((firstHalf = 0 ∧ firstSide = 2 ∧ lastHalf = 1 ∧ lastSide = 0) ∨
        (firstHalf = 1 ∧ firstSide = 0 ∧ lastHalf = 0 ∧ lastSide = 2)) := by
  let first := vertices.quadrilateral faces.corners firstSheet
  let last := vertices.quadrilateral faces.corners lastSheet
  let firstSlot := IndexedQuadrilateral.faceCorner firstHalf firstSide
  let lastSlot := IndexedQuadrilateral.faceCorner lastHalf lastSide
  let firstNext := IndexedQuadrilateral.faceCorner firstHalf (cyclicSuccessor (by decide) firstSide)
  let lastNext := IndexedQuadrilateral.faceCorner lastHalf (cyclicSuccessor (by decide) lastSide)
  let readFirst (quad : IndexedQuadrilateral vertices.count) := (quad.face firstHalf).edge firstSide
  let readLast (quad : IndexedQuadrilateral vertices.count) := ((quad.face lastHalf).edge lastSide).reverse
  have original : (first.face firstHalf).edge firstSide = ((last.face lastHalf).edge lastSide).reverse :=
    (congrArg readFirst (faces.quadrilateralAt_eq firstSheet)).symm.trans
      (opposite.trans (congrArg readLast (faces.quadrilateralAt_eq lastSheet)))
  have ordered := (edge_corners first firstHalf firstSide).symm.trans
    (original.trans (congrArg OrientedEdge.reverse (edge_corners last lastHalf lastSide)))
  have start : first.corner firstSlot = last.corner lastNext := congrArg OrientedEdge.start ordered
  have finish : first.corner firstNext = last.corner lastSlot := congrArg OrientedEdge.finish ordered
  have proper := PreparedBoxPartitions.cells_proper budget.depth cell.box_proper member
  have cornerSlot_eq {left right : Fin 4} (equal : first.corner left = last.corner right) : left = right :=
    leafCorner_injective proper
      ((liftedCorner_coordinate vertices faces.corners firstSheet left).symm.trans
        ((congrArg vertices.coordinate equal).trans
          (liftedCorner_coordinate vertices faces.corners lastSheet right)))
  have matchingStart := cornerSlot_eq start
  have shape := oppositeSlots firstHalf lastHalf firstSide lastSide matchingStart (cornerSlot_eq finish)
  have sheet := liftedCorner_sheet vertices faces.corners firstSlot
    (start.trans (congrArg last.corner matchingStart.symm))
  exact ⟨sheet, shape⟩

/-- The original lifted directed side has the same two ordered coordinates as its original base half. -/
public theorem quadrilateralAt_edge_coordinates (vertices : Vertices budget) (faces : Faces vertices leaf member)
    (sheet : Fin degree.value) (half : Fin 2) (side : Fin 3) :
    let edge := ((faces.quadrilateralAt sheet).face half).edge side
    (vertices.coordinate edge.start, vertices.coordinate edge.finish) =
      PreparedBoxTriangulation.directedSide leaf half side := by
  let quad := vertices.quadrilateral faces.corners sheet
  let read (edge : OrientedEdge vertices.count) :=
    (vertices.coordinate edge.start, vertices.coordinate edge.finish)
  have original := congrArg (fun quad : IndexedQuadrilateral vertices.count => (quad.face half).edge side)
    (faces.quadrilateralAt_eq sheet)
  have coordinates := congrArg read (original.trans (edge_corners quad half side))
  exact coordinates.trans (Prod.ext
    (liftedCorner_coordinate vertices faces.corners sheet (IndexedQuadrilateral.faceCorner half side))
    (liftedCorner_coordinate vertices faces.corners sheet
      (IndexedQuadrilateral.faceCorner half (cyclicSuccessor (by decide) side))))

end Faces

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
