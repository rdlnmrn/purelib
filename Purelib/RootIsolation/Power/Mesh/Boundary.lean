module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Frame.Preparation.Circuit
public import Purelib.RootIsolation.Power.Mesh
import Purelib.Data.Fin.Bijection.Sum
public import Purelib.Polynomial.Geometry.Grid.CellBoundary.Subdivision
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Flatten
import Purelib.Tactic.Ring
import Purelib.Data.Gaussian.Norm.Bounds

/-!
# Sheet sums of actual lifted leaf boundaries

Finite reindexing uses the original local transports' retained bijections.
Primitive values remain indexed by the same lifted vertices. Opposite
moves therefore cancel their complete sheet sums without identifying
different sheets or choosing new root owners.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget

open Purelib
open Purelib.Data
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.Data.List
open Purelib.RootIsolation
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Mesh
open Purelib.Algebra.FiniteSum.Fin

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree}

/-- Concatenated original edge lists have the sum of their separate retained primitive areas. -/
private theorem edgeListArea_flatMap {count : Nat} {Entry : Type u}
    (primitive : Fin count → PrimitivePoint) (edges : Entry → List (OrientedEdge count)) :
    ∀ entries : List Entry,
      edgeListArea primitive (entries.flatMap edges) =
        CellBoundary.sumValues (fun entry => edgeListArea primitive (edges entry)) entries
  | [] => rfl
  | entry :: entries => by
      rewrite [Flatten.flatMap_cons, edgeListArea_append]
      exact congrArg (fun remaining => edgeListArea primitive (edges entry) + remaining)
        (edgeListArea_flatMap primitive edges entries)

namespace Vertices

/-- Actual moves on the same retained endpoint fibres classify each original source label identically. -/
theorem move_targetIndex_eq (vertices : Vertices budget) (atLeastTwo : 2 ≤ degree.value)
    {first last : Gaussian.Basic.Canonical} {firstInside : cell.box.Contains first}
    {lastInside : cell.box.Contains last} {firstMember : first ∈ vertices.coordinates}
    {lastMember : last ∈ vertices.coordinates}
    (left right : Move (vertices.fibre first firstInside firstMember).frame
      (vertices.fibre last lastInside lastMember).frame) (sheet : Fin degree.value) :
    left.targetIndex sheet = right.targetIndex sheet := by
  let firstFibre := vertices.fibre first firstInside firstMember
  let lastFibre := vertices.fibre last lastInside lastMember
  let reverse := Move.ofFrames atLeastTwo lastFibre.frame firstFibre.frame lastFibre.separated (fun index => by
    rewrite [lastFibre.bound index, Gaussian.Norm.Bounds.normSq_sub_symm]
    have paid := left.small (⟨0, degree.positive⟩ : Fin degree.value)
    rewrite [firstFibre.bound] at paid
    exact paid)
  exact Preparation.Budget.FibreAt.targetIndex_eq firstFibre lastFibre atLeastTwo left right reverse sheet

/-- Sum the primitive edge areas of every actual sheet lift of one retained local move. -/
@[expose] def edgeSum (vertices : Vertices budget) (primitive : Fin vertices.count → PrimitivePoint)
    {first last : Gaussian.Basic.Canonical} {firstInside : cell.box.Contains first}
    {lastInside : cell.box.Contains last} {firstMember : first ∈ vertices.coordinates}
    {lastMember : last ∈ vertices.coordinates}
    (move : Move (vertices.fibre first firstInside firstMember).frame
      (vertices.fibre last lastInside lastMember).frame) : Gaussian.Basic.Canonical :=
  sumFin fun sheet : Fin degree.value =>
    let edge := vertices.indexedMove move sheet
    edgeArea (primitive edge.start) (primitive edge.finish)

/-- Actual moves between the same cached fibres have equal complete primitive sheet sums. -/
theorem edgeSum_eq (vertices : Vertices budget) (atLeastTwo : 2 ≤ degree.value)
    (primitive : Fin vertices.count → PrimitivePoint) {first last : Gaussian.Basic.Canonical}
    {firstInside : cell.box.Contains first} {lastInside : cell.box.Contains last}
    {firstMember : first ∈ vertices.coordinates} {lastMember : last ∈ vertices.coordinates}
    (left right : Move (vertices.fibre first firstInside firstMember).frame
      (vertices.fibre last lastInside lastMember).frame) :
    vertices.edgeSum primitive left = vertices.edgeSum primitive right := by
  apply sumFin_congr
  intro sheet
  dsimp only [indexedMove]
  rewrite [vertices.move_targetIndex_eq atLeastTwo left right sheet]
  rfl

/-- Opposite actual cached-fibre moves have opposite complete sheet sums for arbitrary lifted primitive values. -/
theorem edgeSum_opposite (vertices : Vertices budget) (atLeastTwo : 2 ≤ degree.value)
    (primitive : Fin vertices.count → PrimitivePoint) {first last : Gaussian.Basic.Canonical}
    {firstInside : cell.box.Contains first} {lastInside : cell.box.Contains last}
    {firstMember : first ∈ vertices.coordinates} {lastMember : last ∈ vertices.coordinates}
    (forward : Move (vertices.fibre first firstInside firstMember).frame
      (vertices.fibre last lastInside lastMember).frame)
    (backward : Move (vertices.fibre last lastInside lastMember).frame
      (vertices.fibre first firstInside firstMember).frame) :
    vertices.edgeSum primitive backward = -vertices.edgeSum primitive forward := by
  let backwardArea := fun sheet : Fin degree.value =>
    let edge := vertices.indexedMove backward sheet
    edgeArea (primitive edge.start) (primitive edge.finish)
  calc
    _ = sumFin (fun sheet => backwardArea (forward.targetIndex sheet)) :=
      (forward.matching.sum_forward backwardArea).symm
    _ = sumFin (fun sheet => -(let edge := vertices.indexedMove forward sheet
        edgeArea (primitive edge.start) (primitive edge.finish))) := by
      apply sumFin_congr
      intro sheet
      dsimp only [backwardArea]
      rewrite [vertices.indexedMove_opposite atLeastTwo forward backward sheet]
      exact edgeArea_reverse _ _
    _ = _ := sumFin_neg _

/-- Equal shared endpoint coordinates identify opposite complete sheet sums of actual neighbouring moves. -/
theorem edgeSum_opposite_of_points (vertices : Vertices budget) (atLeastTwo : 2 ≤ degree.value)
    (primitive : Fin vertices.count → PrimitivePoint)
    {first last reverseFirst reverseLast : Gaussian.Basic.Canonical}
    {firstInside : cell.box.Contains first} {lastInside : cell.box.Contains last}
    {reverseFirstInside : cell.box.Contains reverseFirst} {reverseLastInside : cell.box.Contains reverseLast}
    {firstMember : first ∈ vertices.coordinates} {lastMember : last ∈ vertices.coordinates}
    {reverseFirstMember : reverseFirst ∈ vertices.coordinates} {reverseLastMember : reverseLast ∈ vertices.coordinates}
    (forward : Move (vertices.fibre first firstInside firstMember).frame
      (vertices.fibre last lastInside lastMember).frame)
    (backward : Move (vertices.fibre reverseFirst reverseFirstInside reverseFirstMember).frame
      (vertices.fibre reverseLast reverseLastInside reverseLastMember).frame)
    (start_eq : reverseFirst = last) (finish_eq : reverseLast = first) :
    vertices.edgeSum primitive backward = -vertices.edgeSum primitive forward := by
  subst reverseFirst
  subst reverseLast
  exact vertices.edgeSum_opposite atLeastTwo primitive forward backward

end Vertices

namespace Faces

variable {vertices : Vertices budget} {leaf : Box}
  {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}

/-- Read an original sheet's same materialized quadrilateral with its bound supplied by the retained length law. -/
@[expose] def quadrilateralAt (faces : Faces vertices leaf member) (sheet : Fin degree.value) :=
  faces.quadrilaterals[sheet.val]'(faces.length.symm ▸ sheet.isLt)

/-- The cached quadrilateral read retains the same original leaf circuit and supplied sheet label. -/
theorem quadrilateralAt_eq (faces : Faces vertices leaf member) (sheet : Fin degree.value) :
    faces.quadrilateralAt sheet = vertices.quadrilateral faces.corners sheet := faces.getElem sheet _

/-- Sum the complete retained leaf boundary family for arbitrary values on the same lifted vertex bank. -/
@[expose] def boundarySum (faces : Faces vertices leaf member) (primitive : Fin vertices.count → PrimitivePoint) :
    Gaussian.Basic.Canonical :=
  sumFin fun sheet : Fin degree.value => edgeListArea primitive (faces.quadrilateralAt sheet).boundary

/-- Sum all actual bottom-side lifts using the same retained corner transport and vertex bank. -/
@[expose] def bottomSum (faces : Faces vertices leaf member) (primitive : Fin vertices.count → PrimitivePoint) :
    Gaussian.Basic.Canonical :=
  let included := budget.corners_mem member
  sumFin fun sheet : Fin degree.value =>
    edgeArea (primitive (vertices.index (Box.Gaussian.Corners.lowerLeft leaf) (vertices.member included.1) sheet))
      (primitive (vertices.index (Box.Gaussian.Corners.lowerRight leaf) (vertices.member included.2.1)
        (faces.corners.bottom.targetIndex sheet)))

/-- Sum all actual right-side lifts from their original retained lower-right sheet labels. -/
@[expose] def rightSum (faces : Faces vertices leaf member) (primitive : Fin vertices.count → PrimitivePoint) :
    Gaussian.Basic.Canonical :=
  let included := budget.corners_mem member
  sumFin fun sheet : Fin degree.value =>
    edgeArea (primitive (vertices.index (Box.Gaussian.Corners.lowerRight leaf) (vertices.member included.2.1) sheet))
      (primitive (vertices.index (Box.Gaussian.Corners.upperRight leaf) (vertices.member included.2.2.1)
        (faces.corners.right.targetIndex sheet)))

/-- Sum all counterclockwise top-side lifts from their original retained upper-right labels. -/
@[expose] def topSum (faces : Faces vertices leaf member) (primitive : Fin vertices.count → PrimitivePoint) :
    Gaussian.Basic.Canonical :=
  let included := budget.corners_mem member
  sumFin fun sheet : Fin degree.value =>
    edgeArea (primitive (vertices.index (Box.Gaussian.Corners.upperRight leaf) (vertices.member included.2.2.1) sheet))
      (primitive (vertices.index (Box.Gaussian.Corners.upperLeft leaf) (vertices.member included.2.2.2)
        (faces.corners.top.targetIndex sheet)))

/-- Sum all actual left-side lifts returning to the same retained lower-left corner fibres. -/
@[expose] def leftSum (faces : Faces vertices leaf member) (primitive : Fin vertices.count → PrimitivePoint) :
    Gaussian.Basic.Canonical :=
  let included := budget.corners_mem member
  sumFin fun sheet : Fin degree.value =>
    edgeArea (primitive (vertices.index (Box.Gaussian.Corners.upperLeft leaf) (vertices.member included.2.2.2) sheet))
      (primitive (vertices.index (Box.Gaussian.Corners.lowerLeft leaf) (vertices.member included.1)
        (faces.corners.left.targetIndex sheet)))

/-- The stored complete leaf boundary sum is the sum of the same actual four side families.

Each intermediate source label is reindexed by the original cached move's
finite bijection. The original closing theorem identifies the final
endpoint, so arbitrary sheet-dependent primitive values remain attached
to the same lifted vertices throughout the equality.
-/
theorem boundarySum_eq_sides (faces : Faces vertices leaf member)
    (primitive : Fin vertices.count → PrimitivePoint) :
    faces.boundarySum primitive = faces.bottomSum primitive + faces.rightSum primitive +
      faces.topSum primitive + faces.leftSum primitive := by
  let included := budget.corners_mem member
  let bottom := fun sheet : Fin degree.value =>
    edgeArea (primitive (vertices.index (Box.Gaussian.Corners.lowerLeft leaf) (vertices.member included.1) sheet))
      (primitive (vertices.index (Box.Gaussian.Corners.lowerRight leaf) (vertices.member included.2.1)
        (faces.corners.bottom.targetIndex sheet)))
  let right := fun sheet : Fin degree.value =>
    edgeArea (primitive (vertices.index (Box.Gaussian.Corners.lowerRight leaf) (vertices.member included.2.1) sheet))
      (primitive (vertices.index (Box.Gaussian.Corners.upperRight leaf) (vertices.member included.2.2.1)
        (faces.corners.right.targetIndex sheet)))
  let top := fun sheet : Fin degree.value =>
    edgeArea (primitive (vertices.index (Box.Gaussian.Corners.upperRight leaf) (vertices.member included.2.2.1) sheet))
      (primitive (vertices.index (Box.Gaussian.Corners.upperLeft leaf) (vertices.member included.2.2.2)
        (faces.corners.top.targetIndex sheet)))
  let left := fun sheet : Fin degree.value =>
    edgeArea (primitive (vertices.index (Box.Gaussian.Corners.upperLeft leaf) (vertices.member included.2.2.2) sheet))
      (primitive (vertices.index (Box.Gaussian.Corners.lowerLeft leaf) (vertices.member included.1)
        (faces.corners.left.targetIndex sheet)))
  have rightReindex : sumFin (fun sheet => right (faces.corners.bottom.targetIndex sheet)) = sumFin right :=
    faces.corners.bottom.matching.sum_forward right
  have topReindex : sumFin (fun sheet => top
      (faces.corners.right.targetIndex (faces.corners.bottom.targetIndex sheet))) = sumFin top :=
    (faces.corners.bottom.matching.sum_forward
      (fun sheet => top (faces.corners.right.targetIndex sheet))).trans (faces.corners.right.matching.sum_forward top)
  have leftReindex : sumFin (fun sheet => left (faces.corners.top.targetIndex
      (faces.corners.right.targetIndex (faces.corners.bottom.targetIndex sheet)))) = sumFin left :=
    (faces.corners.bottom.matching.sum_forward
    (fun sheet => left (faces.corners.top.targetIndex (faces.corners.right.targetIndex sheet)))).trans
      ((faces.corners.right.matching.sum_forward (fun sheet => left (faces.corners.top.targetIndex sheet))).trans
        (faces.corners.top.matching.sum_forward left))
  calc
    _ = sumFin (fun sheet => bottom sheet + (right (faces.corners.bottom.targetIndex sheet) +
        (top (faces.corners.right.targetIndex (faces.corners.bottom.targetIndex sheet)) +
          left (faces.corners.top.targetIndex
            (faces.corners.right.targetIndex (faces.corners.bottom.targetIndex sheet)))))) := by
      apply sumFin_congr
      intro sheet
      rewrite [faces.quadrilateralAt_eq]
      dsimp only [IndexedQuadrilaterals.IndexedQuadrilateral.boundary, Vertices.quadrilateral, edgeListArea,
        bottom, right, top, left]
      rewrite [faces.corners.closed sheet]
      ring0
    _ = _ := by
      rewrite [sumFin_add, sumFin_add, sumFin_add, rightReindex, topReindex, leftReindex]
      change sumFin bottom + (sumFin right + (sumFin top + sumFin left)) =
        ((sumFin bottom + sumFin right) + sumFin top) + sumFin left
      ring0

/-- The retained bottom-side family equals the actual local move on the same shared corner fibres. -/
theorem bottomSum_eq_actual (faces : Faces vertices leaf member)
    (primitive : Fin vertices.count → PrimitivePoint) :
    faces.bottomSum primitive = vertices.edgeSum primitive
      (firstInside := budget.leaf_contains member (Box.Gaussian.Corners.lowerLeft_inside leaf))
      (lastInside := budget.leaf_contains member (Box.Gaussian.Corners.lowerRight_inside leaf))
      (firstMember := vertices.member (budget.corners_mem member).1)
      (lastMember := vertices.member (budget.corners_mem member).2.1)
      (vertices.corners faces.atLeastTwo member).bottom := by
  apply sumFin_congr
  intro sheet
  dsimp only [Vertices.indexedMove]
  rewrite [faces.corners_eq]
  rfl

/-- The retained right-side family equals the actual shared-corner local move. -/
theorem rightSum_eq_actual (faces : Faces vertices leaf member)
    (primitive : Fin vertices.count → PrimitivePoint) :
    faces.rightSum primitive = vertices.edgeSum primitive
      (firstInside := budget.leaf_contains member (Box.Gaussian.Corners.lowerRight_inside leaf))
      (lastInside := budget.leaf_contains member (Box.Gaussian.Corners.upperRight_inside leaf))
      (firstMember := vertices.member (budget.corners_mem member).2.1)
      (lastMember := vertices.member (budget.corners_mem member).2.2.1)
      (vertices.corners faces.atLeastTwo member).right := by
  apply sumFin_congr
  intro sheet
  dsimp only [Vertices.indexedMove]
  rewrite [faces.corners_eq]
  rfl

/-- The retained top-side family uses the same actual counterclockwise shared-corner move. -/
theorem topSum_eq_actual (faces : Faces vertices leaf member)
    (primitive : Fin vertices.count → PrimitivePoint) :
    faces.topSum primitive = vertices.edgeSum primitive
      (firstInside := budget.leaf_contains member (Box.Gaussian.Corners.upperRight_inside leaf))
      (lastInside := budget.leaf_contains member (Box.Gaussian.Corners.upperLeft_inside leaf))
      (firstMember := vertices.member (budget.corners_mem member).2.2.1)
      (lastMember := vertices.member (budget.corners_mem member).2.2.2)
      (vertices.corners faces.atLeastTwo member).top := by
  apply sumFin_congr
  intro sheet
  dsimp only [Vertices.indexedMove]
  rewrite [faces.corners_eq]
  rfl

/-- The retained left-side family uses the actual move back to the same shared starting fibres. -/
theorem leftSum_eq_actual (faces : Faces vertices leaf member)
    (primitive : Fin vertices.count → PrimitivePoint) :
    faces.leftSum primitive = vertices.edgeSum primitive
      (firstInside := budget.leaf_contains member (Box.Gaussian.Corners.upperLeft_inside leaf))
      (lastInside := budget.leaf_contains member (Box.Gaussian.Corners.lowerLeft_inside leaf))
      (firstMember := vertices.member (budget.corners_mem member).2.2.2)
      (lastMember := vertices.member (budget.corners_mem member).1)
      (vertices.corners faces.atLeastTwo member).left := by
  apply sumFin_congr
  intro sheet
  dsimp only [Vertices.indexedMove]
  rewrite [faces.corners_eq]
  rfl

/-- Actual vertically shared leaf sides have opposite complete sums for arbitrary lifted primitive values. -/
theorem top_bottom_sums {lowerLeaf upperLeaf : Box}
    {lowerMember : lowerLeaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    {upperMember : upperLeaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (lower : Faces vertices lowerLeaf lowerMember) (upper : Faces vertices upperLeaf upperMember)
    (primitive : Fin vertices.count → PrimitivePoint)
    (left_eq : Box.Gaussian.Corners.lowerLeft upperLeaf = Box.Gaussian.Corners.upperLeft lowerLeaf)
    (right_eq : Box.Gaussian.Corners.lowerRight upperLeaf = Box.Gaussian.Corners.upperRight lowerLeaf) :
    upper.bottomSum primitive = -lower.topSum primitive := by
  rewrite [upper.bottomSum_eq_actual, lower.topSum_eq_actual]
  exact vertices.edgeSum_opposite_of_points lower.atLeastTwo primitive
    (firstInside := budget.leaf_contains lowerMember (Box.Gaussian.Corners.upperRight_inside lowerLeaf))
    (lastInside := budget.leaf_contains lowerMember (Box.Gaussian.Corners.upperLeft_inside lowerLeaf))
    (reverseFirstInside := budget.leaf_contains upperMember (Box.Gaussian.Corners.lowerLeft_inside upperLeaf))
    (reverseLastInside := budget.leaf_contains upperMember (Box.Gaussian.Corners.lowerRight_inside upperLeaf))
    (firstMember := vertices.member (budget.corners_mem lowerMember).2.2.1)
    (lastMember := vertices.member (budget.corners_mem lowerMember).2.2.2)
    (reverseFirstMember := vertices.member (budget.corners_mem upperMember).1)
    (reverseLastMember := vertices.member (budget.corners_mem upperMember).2.1)
    (vertices.corners lower.atLeastTwo lowerMember).top (vertices.corners upper.atLeastTwo upperMember).bottom
    left_eq right_eq

/-- Actual horizontally shared leaf sides have opposite complete sums on the same original lifted vertices. -/
theorem right_left_sums {leftLeaf rightLeaf : Box}
    {leftMember : leftLeaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    {rightMember : rightLeaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (left : Faces vertices leftLeaf leftMember) (right : Faces vertices rightLeaf rightMember)
    (primitive : Fin vertices.count → PrimitivePoint)
    (lower_eq : Box.Gaussian.Corners.lowerLeft rightLeaf = Box.Gaussian.Corners.lowerRight leftLeaf)
    (upper_eq : Box.Gaussian.Corners.upperLeft rightLeaf = Box.Gaussian.Corners.upperRight leftLeaf) :
    right.leftSum primitive = -left.rightSum primitive := by
  rewrite [right.leftSum_eq_actual, left.rightSum_eq_actual]
  exact vertices.edgeSum_opposite_of_points left.atLeastTwo primitive
    (firstInside := budget.leaf_contains leftMember (Box.Gaussian.Corners.lowerRight_inside leftLeaf))
    (lastInside := budget.leaf_contains leftMember (Box.Gaussian.Corners.upperRight_inside leftLeaf))
    (reverseFirstInside := budget.leaf_contains rightMember (Box.Gaussian.Corners.upperLeft_inside rightLeaf))
    (reverseLastInside := budget.leaf_contains rightMember (Box.Gaussian.Corners.lowerLeft_inside rightLeaf))
    (firstMember := vertices.member (budget.corners_mem leftMember).2.1)
    (lastMember := vertices.member (budget.corners_mem leftMember).2.2.1)
    (reverseFirstMember := vertices.member (budget.corners_mem rightMember).2.2.2)
    (reverseLastMember := vertices.member (budget.corners_mem rightMember).1)
    (vertices.corners left.atLeastTwo leftMember).right (vertices.corners right.atLeastTwo rightMember).left
    upper_eq lower_eq

/-- The two retained triangles of each original sheet face have exactly its materialized boundary sum. -/
theorem triangleBoundaries_eq_boundarySum (faces : Faces vertices leaf member)
    (primitive : Fin vertices.count → PrimitivePoint) :
    CellBoundary.sumValues (fun triangle => edgeListArea primitive triangle.boundary) faces.triangles =
      faces.boundarySum primitive := by
  let area := fun quad : IndexedQuadrilaterals.IndexedQuadrilateral vertices.count =>
    edgeListArea primitive quad.boundary
  have generated : faces.quadrilaterals =
      (List.ofFn fun sheet : Fin degree.value => sheet).map (vertices.quadrilateral faces.corners) :=
    faces.quadrilaterals_eq.trans
      (OfFn.Basic.map_ofFn (function := fun sheet : Fin degree.value => sheet)
        (transform := vertices.quadrilateral faces.corners)).symm
  calc
    _ = CellBoundary.sumValues
        (fun quad => CellBoundary.sumValues (fun triangle => edgeListArea primitive triangle.boundary) quad.triangles)
        faces.quadrilaterals := CellBoundary.sumValues_flatMap _ _ _
    _ = CellBoundary.sumValues area faces.quadrilaterals := by
      apply CellBoundary.sumValues_congr
      intro quad _
      calc
        _ = edgeListArea primitive (quad.triangles.flatMap OrientedTriangle.boundary) :=
          (edgeListArea_flatMap primitive OrientedTriangle.boundary quad.triangles).symm
        _ = edgeListArea primitive (quad.boundary ++ pairedEdgeOccurrences [quad.diagonal]) :=
          edgeListArea_reordering primitive quad.incidence
        _ = area quad := by
          rewrite [edgeListArea_append, pairedEdgeOccurrences_area_zero]
          exact Gaussian.Basic.add_zero _
    _ = CellBoundary.sumValues area
        ((List.ofFn fun sheet : Fin degree.value => sheet).map (vertices.quadrilateral faces.corners)) :=
      congrArg (CellBoundary.sumValues area) generated
    _ = sumFin (fun sheet : Fin degree.value => area (vertices.quadrilateral faces.corners sheet)) :=
      (CellBoundary.sumValues_map _ _ _).trans (CellBoundary.sumValues_ofFn _)
    _ = faces.boundarySum primitive := by
      apply sumFin_congr
      intro sheet
      exact congrArg area (faces.quadrilateralAt_eq sheet).symm

end Faces

namespace Mesh

/-- The actual remaining mesh boundary equals the complete sum of its same retained lifted leaf boundaries.

The original triangle table is read at its retained bounded indices.
Finite incidence cancels its internal edges, and each original stored
quadrilateral cancels only its own diagonal. Every leaf and sheet boundary
therefore retains the same primitive values and original transport labels.
-/
theorem boundary_eq_leaf_sums (mesh : Mesh budget) (primitive : Fin mesh.vertices.count → PrimitivePoint) :
    edgeListArea primitive mesh.triangulation.boundary =
      CellBoundary.sumValues (fun leaf => leaf.2.boundarySum primitive) mesh.leaves := by
  have sameFaces : List.ofFn mesh.triangulation.faces = mesh.triangles :=
    (OfFn.Basic.ofFn_congr mesh.faces_eq).trans (OfFn.Basic.ofFn_getElem mesh.triangles)
  calc
    _ = triangleWedgeSum primitive mesh.triangulation.faces := (mesh.wedge_eq_boundary primitive).symm
    _ = edgeListArea primitive (triangleEdgeOccurrences mesh.triangulation.faces) :=
      triangleWedgeSum_eq_edgeListArea primitive mesh.triangulation.faces
    _ = edgeListArea primitive (mesh.triangles.flatMap OrientedTriangle.boundary) :=
      congrArg (fun faces => edgeListArea primitive (faces.flatMap OrientedTriangle.boundary)) sameFaces
    _ = CellBoundary.sumValues (fun triangle => edgeListArea primitive triangle.boundary) mesh.triangles :=
      edgeListArea_flatMap primitive OrientedTriangle.boundary mesh.triangles
    _ = CellBoundary.sumValues (fun leaf =>
        CellBoundary.sumValues (fun triangle => edgeListArea primitive triangle.boundary) leaf.2.triangles)
        mesh.leaves := by
      rewrite [mesh.triangles_eq]
      exact CellBoundary.sumValues_flatMap _ _ _
    _ = _ := CellBoundary.sumValues_congr _ _ _ (fun leaf _ => leaf.2.triangleBoundaries_eq_boundarySum primitive)

end Mesh

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
