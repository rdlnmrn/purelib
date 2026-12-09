module

public import Purelib.RootIsolation.Power.Frame.Preparation.Region.Faces
public import Purelib.Geometry.Rational.Box.Gaussian.Corners.Area
import Purelib.Data.Vector.Basic
import Purelib.Data.List.Flatten
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Topology.Polygon.Stokes.EdgeReordering
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Retained oriented meshes of cleared-cell power-root leaves

The materialized leaf circuits and sheet faces use one shared fibre bank.
Their two-triangle subdivisions keep the original coordinate geometry.
The existing finite incidence algorithm pairs literal reversed indexed
edges and certifies Stokes for arbitrary values on the lifted vertices.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Mesh.IndexedQuadrilaterals
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea coordinateTriangleArea_distinct)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree}

namespace Vertices

/-- The actual coordinate area of an indexed triangle on the retained lifted vertex bank. -/
@[expose] def triangleArea (vertices : Vertices budget) (triangle : OrientedTriangle vertices.count) :
    Fraction.Rational :=
  coordinateTriangleArea (vertices.coordinate triangle.first)
    (vertices.coordinate triangle.second) (vertices.coordinate triangle.third)

/-- Positive coordinate area excludes every loop in the same indexed triangle's actual three-edge boundary. -/
theorem triangleArea_nonloop (vertices : Vertices budget) (triangle : OrientedTriangle vertices.count)
    (positive : 0 < vertices.triangleArea triangle) (edge : OrientedEdge vertices.count)
    (included : edge ∈ triangle.boundary) : edge.start ≠ edge.finish := by
  have nonzero : vertices.triangleArea triangle ≠ 0 := by
    intro zero
    rewrite [zero] at positive
    exact positive.2 (Fraction.Order.Basic.le_refl 0)
  have distinct := coordinateTriangleArea_distinct
    (vertices.coordinate triangle.first) (vertices.coordinate triangle.second) (vertices.coordinate triangle.third)
    nonzero
  rcases Membership.mem_cons.mp included with same | remaining
  · subst edge
    intro equal
    exact distinct.1 (congrArg vertices.coordinate equal)
  · rcases Membership.mem_cons.mp remaining with same | remaining
    · subst edge
      intro equal
      exact distinct.2.1 (congrArg vertices.coordinate equal)
    · rcases Membership.mem_cons.mp remaining with same | remaining
      · subst edge
        intro equal
        exact distinct.2.2 (congrArg vertices.coordinate equal)
      · exact (List.not_mem_nil remaining).elim

/-- The lower triangle of a retained leaf lift has half the same original leaf's content. -/
theorem firstTriangle_area (vertices : Vertices budget) {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (corners : Corners budget leaf member) (sheet : Fin degree.value) :
    vertices.triangleArea (vertices.quadrilateral corners sheet).firstTriangle = Box.Content.boxContent leaf / 2 := by
  have coordinates := vertices.quadrilateral_coordinates corners sheet
  dsimp only [triangleArea, IndexedQuadrilateral.firstTriangle]
  rewrite [coordinates.1, coordinates.2.1, coordinates.2.2.1]
  exact Box.Gaussian.Corners.lower_area leaf

/-- The upper triangle of that same retained lift has the other half of the original leaf's content. -/
theorem secondTriangle_area (vertices : Vertices budget) {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (corners : Corners budget leaf member) (sheet : Fin degree.value) :
    vertices.triangleArea (vertices.quadrilateral corners sheet).secondTriangle = Box.Content.boxContent leaf / 2 := by
  have coordinates := vertices.quadrilateral_coordinates corners sheet
  dsimp only [triangleArea, IndexedQuadrilateral.secondTriangle]
  rewrite [coordinates.1, coordinates.2.2.1, coordinates.2.2.2]
  exact Box.Gaussian.Corners.upper_area leaf

/-- Vertically adjoining actual leaf lifts have literal opposite indexed edges on their shared side.

The upper leaf starts at the lower leaf's transported upper-left label.
Both side moves read the same cached endpoint fibres. Their actual
two-move return law therefore identifies the upper bottom side with the
reverse of the lower top side, without a supplied sheet agreement.
-/
theorem top_bottom_opposite (vertices : Vertices budget) (atLeastTwo : 2 ≤ degree.value)
    {lowerLeaf upperLeaf : Box}
    (lowerMember : lowerLeaf ∈ PreparedBoxPartitions.cells budget.depth cell.box)
    (upperMember : upperLeaf ∈ PreparedBoxPartitions.cells budget.depth cell.box)
    (left_eq : Box.Gaussian.Corners.lowerLeft upperLeaf = Box.Gaussian.Corners.upperLeft lowerLeaf)
    (right_eq : Box.Gaussian.Corners.lowerRight upperLeaf = Box.Gaussian.Corners.upperRight lowerLeaf)
    (sheet : Fin degree.value) :
    let lowerCircuit := vertices.corners atLeastTwo lowerMember
    let upperCircuit := vertices.corners atLeastTwo upperMember
    let lowerQuad := vertices.quadrilateral lowerCircuit sheet
    let upperQuad := vertices.quadrilateral upperCircuit
      (lowerCircuit.top.targetIndex (lowerCircuit.right.targetIndex (lowerCircuit.bottom.targetIndex sheet)))
    (⟨upperQuad.first, upperQuad.second⟩ : OrientedEdge vertices.count) =
      (⟨lowerQuad.third, lowerQuad.fourth⟩ : OrientedEdge vertices.count).reverse := by
  let lowerCircuit := vertices.corners atLeastTwo lowerMember
  let upperCircuit := vertices.corners atLeastTwo upperMember
  let lowerIncluded := budget.corners_mem lowerMember
  let upperIncluded := budget.corners_mem upperMember
  exact vertices.indexedMove_opposite_of_points atLeastTwo
    (firstInside := budget.leaf_contains lowerMember (Box.Gaussian.Corners.upperRight_inside lowerLeaf))
    (lastInside := budget.leaf_contains lowerMember (Box.Gaussian.Corners.upperLeft_inside lowerLeaf))
    (reverseFirstInside := budget.leaf_contains upperMember (Box.Gaussian.Corners.lowerLeft_inside upperLeaf))
    (reverseLastInside := budget.leaf_contains upperMember (Box.Gaussian.Corners.lowerRight_inside upperLeaf))
    (firstMember := vertices.member lowerIncluded.2.2.1) (lastMember := vertices.member lowerIncluded.2.2.2)
    (reverseFirstMember := vertices.member upperIncluded.1) (reverseLastMember := vertices.member upperIncluded.2.1)
    lowerCircuit.top upperCircuit.bottom left_eq right_eq
    (lowerCircuit.right.targetIndex (lowerCircuit.bottom.targetIndex sheet))

/-- Horizontally adjoining actual leaf lifts have literal opposite indexed edges on their shared side.

The right leaf starts with the left leaf's transported lower-right label.
The right circuit closes on that same label. Injectivity of its left move
therefore identifies its upper-left label with the left circuit's actual
right-side transport, preserving both original shared corner fibres.
-/
theorem right_left_opposite (vertices : Vertices budget) (atLeastTwo : 2 ≤ degree.value)
    {leftLeaf rightLeaf : Box}
    (leftMember : leftLeaf ∈ PreparedBoxPartitions.cells budget.depth cell.box)
    (rightMember : rightLeaf ∈ PreparedBoxPartitions.cells budget.depth cell.box)
    (lower_eq : Box.Gaussian.Corners.lowerLeft rightLeaf = Box.Gaussian.Corners.lowerRight leftLeaf)
    (upper_eq : Box.Gaussian.Corners.upperLeft rightLeaf = Box.Gaussian.Corners.upperRight leftLeaf)
    (sheet : Fin degree.value) :
    let leftCircuit := vertices.corners atLeastTwo leftMember
    let rightCircuit := vertices.corners atLeastTwo rightMember
    let leftQuad := vertices.quadrilateral leftCircuit sheet
    let rightQuad := vertices.quadrilateral rightCircuit (leftCircuit.bottom.targetIndex sheet)
    (⟨rightQuad.fourth, rightQuad.first⟩ : OrientedEdge vertices.count) =
      (⟨leftQuad.second, leftQuad.third⟩ : OrientedEdge vertices.count).reverse := by
  let leftCircuit := vertices.corners atLeastTwo leftMember
  let rightCircuit := vertices.corners atLeastTwo rightMember
  let leftIncluded := budget.corners_mem leftMember
  let rightIncluded := budget.corners_mem rightMember
  let source := leftCircuit.bottom.targetIndex sheet
  let target := leftCircuit.right.targetIndex source
  have opposite := vertices.indexedMove_opposite_of_points atLeastTwo
    (firstInside := budget.leaf_contains leftMember (Box.Gaussian.Corners.lowerRight_inside leftLeaf))
    (lastInside := budget.leaf_contains leftMember (Box.Gaussian.Corners.upperRight_inside leftLeaf))
    (reverseFirstInside := budget.leaf_contains rightMember (Box.Gaussian.Corners.upperLeft_inside rightLeaf))
    (reverseLastInside := budget.leaf_contains rightMember (Box.Gaussian.Corners.lowerLeft_inside rightLeaf))
    (firstMember := vertices.member leftIncluded.2.1) (lastMember := vertices.member leftIncluded.2.2.1)
    (reverseFirstMember := vertices.member rightIncluded.2.2.2) (reverseLastMember := vertices.member rightIncluded.1)
    leftCircuit.right rightCircuit.left upper_eq lower_eq source
  have returned := congrArg (fun edge => vertices.sheet edge.finish) opposite
  change vertices.sheet (vertices.index (Box.Gaussian.Corners.lowerLeft rightLeaf)
      (vertices.member rightIncluded.1) (rightCircuit.left.targetIndex target)) =
    vertices.sheet (vertices.index (Box.Gaussian.Corners.lowerRight leftLeaf)
      (vertices.member leftIncluded.2.1) source) at returned
  rewrite [vertices.sheet_index, vertices.sheet_index] at returned
  have sameLabel := rightCircuit.left.targetIndex_injective ((rightCircuit.closed source).trans returned.symm)
  apply Topology.Mesh.EdgeCancellation.edge_eq_of_endpoints
  · exact (congrArg (vertices.index (Box.Gaussian.Corners.upperLeft rightLeaf)
      (vertices.member rightIncluded.2.2.2)) sameLabel).trans
      (vertices.index_same _ _ upper_eq target)
  · exact vertices.index_same _ _ lower_eq source

end Vertices

namespace Faces

variable {vertices : Vertices budget} {leaf : Box}
  {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}

/-- One retained original leaf, its exact subdivision membership and its materialized lifted face family. -/
abbrev Leaf (vertices : Vertices budget) :=
  (leaf : {leaf : Box // leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}) ×
    Faces vertices leaf.val leaf.property

/-- The two actual triangles of every retained sheet quadrilateral, in original sheet order. -/
@[expose] def triangles (faces : Faces vertices leaf member) : List (OrientedTriangle vertices.count) :=
  faces.quadrilaterals.flatMap IndexedQuadrilateral.triangles

/-- A retained leaf contributes exactly two indexed triangles for each original sheet. -/
theorem triangles_length (faces : Faces vertices leaf member) : faces.triangles.length = 2 * degree.value := by
  rewrite [triangles, Flatten.flatMap_length_of_constant _ _ 2 (fun _ _ => rfl), faces.length]
  exact Nat.mul_comm _ _

/-- Every original triangle occurrence above a retained leaf has exactly half that leaf's coordinate area. -/
theorem triangle_area (faces : Faces vertices leaf member) {triangle : OrientedTriangle vertices.count}
    (included : triangle ∈ faces.triangles) : vertices.triangleArea triangle = Box.Content.boxContent leaf / 2 := by
  rcases Flatten.mem_flatMap.mp included with ⟨quad, quadMember, triangleMember⟩
  rewrite [faces.quadrilaterals_eq] at quadMember
  rcases OfFn.Basic.mem_ofFn.mp quadMember with ⟨sheet, equal⟩
  subst quad
  rcases Membership.mem_cons.mp triangleMember with same | remaining
  · rewrite [same]
    exact vertices.firstTriangle_area faces.corners sheet
  · rcases Membership.mem_cons.mp remaining with same | remaining
    · rewrite [same]
      exact vertices.secondTriangle_area faces.corners sheet
    · exact (List.not_mem_nil remaining).elim

/-- Every retained lifted leaf triangle has strictly positive orientation on its original base rectangle. -/
theorem triangle_positive (faces : Faces vertices leaf member) {triangle : OrientedTriangle vertices.count}
    (included : triangle ∈ faces.triangles) : 0 < vertices.triangleArea triangle :=
  (faces.triangle_area included).symm ▸ Fraction.Order.Field.div_pos_direct
    (Box.Content.boxContent_pos_of_proper (PreparedBoxPartitions.cells_proper budget.depth cell.box_proper member))
    (by decide)

end Faces

set_option genInjectivity false in
/-- A complete lifted ordinary-cell mesh retaining its original fibre bank, leaf circuits, triangles and incidence.

Every original computed leaf keeps its materialized circuit and sheet
quadrilaterals. The retained triangle spine is their exact subdivision,
and the incidence certificate uses that same stored spine. No geometric
closing or successful cancellation witness is supplied by the caller.
-/
structure Mesh (budget : Budget cell clearance degree) : Type 1 where
  /-- The shared distinct-coordinate bank of original prepared fibres. -/
  vertices : Vertices budget
  /-- The degree bound used by the original fibre and move constructors. -/
  atLeastTwo : 2 ≤ degree.value
  /-- All original computed leaves with their actual cached lifted faces. -/
  leaves : List (Faces.Leaf vertices)
  /-- The retained leaf bank is the same complete original construction. -/
  leaves_eq : leaves = vertices.faces atLeastTwo
  /-- The complete materialized triangle spine in original leaf and sheet order. -/
  triangles : List (OrientedTriangle vertices.count)
  /-- The stored triangle spine is the subdivision of those same retained leaf faces. -/
  triangles_eq : triangles = leaves.flatMap (fun leaf => leaf.2.triangles)
  /-- The retained finite incidence decomposition of the actual indexed triangles. -/
  triangulation : Triangulation vertices.count triangles.length
  /-- Incidence uses the same original stored triangle at every bounded position. -/
  faces_eq : ∀ index, triangulation.faces index = triangles[index.val]'index.isLt
  /-- The computed remaining boundary has no literal reversed pair at distinct positions. -/
  boundary_noReversePair : triangulation.boundary.Pairwise (fun first last => first ≠ last.reverse)

constructive_injectivity Mesh

namespace Mesh

/-- Materialize shared original fibres, closed leaf faces and indexed triangles once, then certify their incidence. -/
def ofBudget (budget : Budget cell clearance degree) (atLeastTwo : 2 ≤ degree.value)
    (vertices : Vertices budget := Vertices.ofBudget budget atLeastTwo) : Mesh budget :=
  let leaves := vertices.faces atLeastTwo
  let triangles := leaves.flatMap (fun leaf => leaf.2.triangles)
  let faces := Vector.Basic.vectorOfFn (fun index : Fin triangles.length => triangles[index.val]'index.isLt)
  ⟨vertices, atLeastTwo, leaves, rfl, triangles, rfl, Topology.Mesh.EdgeCancellation.triangulateFaces faces,
    (fun index => Vector.Basic.vectorOfFn_apply _ index),
    Topology.Mesh.EdgeCancellation.triangulateFaces_noReversePair faces⟩

/-- The mesh constructor stores the same supplied vertex bank without rebuilding any original or prepared fibre. -/
theorem ofBudget_vertices (budget : Budget cell clearance degree) (atLeastTwo : 2 ≤ degree.value)
    (vertices : Vertices budget) : (ofBudget budget atLeastTwo vertices).vertices = vertices := by rfl

/-- Refine the actual retained lifted mesh to a requested floor while reusing all original vertex fibres.

The root-preparation budget is retained. The refined vertex bank preserves
its original cached fibres and constructs only missing coordinates; its
same new leaf circuits and triangle spine supply the new incidence.
-/
def withDepthFloor (mesh : Mesh budget) (floor : Nat) : Mesh (budget.withDepthFloor floor) :=
  let vertices := mesh.vertices.withDepthFloor floor mesh.atLeastTwo
  ofBudget (budget.withDepthFloor floor) mesh.atLeastTwo vertices

/-- The refined mesh stores the same cache-preserving refined vertex bank. -/
theorem withDepthFloor_vertices (mesh : Mesh budget) (floor : Nat) :
    (mesh.withDepthFloor floor).vertices = mesh.vertices.withDepthFloor floor mesh.atLeastTwo := by rfl

/-- Every original mesh coordinate remains present in its actual retained refinement. -/
theorem withDepthFloor_member (mesh : Mesh budget) (floor : Nat) {point : Gaussian.Basic.Canonical}
    (member : point ∈ mesh.vertices.coordinates) : point ∈ (mesh.withDepthFloor floor).vertices.coordinates := by
  rewrite [mesh.withDepthFloor_vertices]
  exact mesh.vertices.withDepthFloor_member floor mesh.atLeastTwo member

/-- The actual refined mesh reads the same original complete and prepared fibre at each retained old coordinate. -/
theorem withDepthFloor_cachedAt (mesh : Mesh budget) (floor : Nat) (point : Gaussian.Basic.Canonical)
    (member : point ∈ mesh.vertices.coordinates) :
    (mesh.withDepthFloor floor).vertices.cachedAt point (mesh.withDepthFloor_member floor member) =
      mesh.vertices.cachedAt point member := by
  change (mesh.vertices.withDepthFloor floor mesh.atLeastTwo).cachedAt point _ = mesh.vertices.cachedAt point member
  exact mesh.vertices.withDepthFloor_cachedAt floor mesh.atLeastTwo point member

section

variable {otherAmbient : Box} {otherCell : Geometry.Grid.ClearGrid.Cell polynomial otherAmbient}
  {otherClearance : Clearance.Box.Region.RegionClearance polynomial otherCell.box}
  {otherBudget : Budget otherCell otherClearance degree}

/-- The two actual original-mesh refinements at their same retained common depth.

Both input meshes remain parameters. The exact view retains the two
computed meshes, their original construction identities and equality of
their cached target depths; each target budget retains its own original
cell, root-preparation cache and certified leaf payment.
-/
@[expose] def CommonRefinement (first : Mesh budget) (last : Mesh otherBudget) : Type 1 :=
  Subtype.{2} fun refined : Mesh (budget.withDepthFloor (max budget.depth otherBudget.depth)) ×
      Mesh (otherBudget.withDepthFloor (max budget.depth otherBudget.depth)) =>
    refined.1 = first.withDepthFloor (max budget.depth otherBudget.depth) ∧
      refined.2 = last.withDepthFloor (max budget.depth otherBudget.depth) ∧
        (budget.withDepthFloor (max budget.depth otherBudget.depth)).depth =
          (otherBudget.withDepthFloor (max budget.depth otherBudget.depth)).depth

namespace CommonRefinement

variable {firstMesh : Mesh budget} {lastMesh : Mesh otherBudget}

/-- Read the same stored refinement of the original first mesh. -/
@[expose] def first (refined : CommonRefinement firstMesh lastMesh) :
    Mesh (budget.withDepthFloor (max budget.depth otherBudget.depth)) := refined.val.1

/-- Read the same stored refinement of the original second mesh. -/
@[expose] def last (refined : CommonRefinement firstMesh lastMesh) :
    Mesh (otherBudget.withDepthFloor (max budget.depth otherBudget.depth)) := refined.val.2

/-- The stored first mesh is the actual cache-preserving refinement of its same original input. -/
theorem first_eq (refined : CommonRefinement firstMesh lastMesh) :
    refined.first = firstMesh.withDepthFloor (max budget.depth otherBudget.depth) := refined.property.1

/-- The stored second mesh is the actual cache-preserving refinement of its same original input. -/
theorem last_eq (refined : CommonRefinement firstMesh lastMesh) :
    refined.last = lastMesh.withDepthFloor (max budget.depth otherBudget.depth) := refined.property.2.1

/-- Both actual refined budgets have the same retained dyadic depth. -/
theorem depth_eq (refined : CommonRefinement firstMesh lastMesh) :
    (budget.withDepthFloor (max budget.depth otherBudget.depth)).depth =
      (otherBudget.withDepthFloor (max budget.depth otherBudget.depth)).depth := refined.property.2.2

/-- The same first refined mesh retains every original first-bank coordinate. -/
theorem first_member (refined : CommonRefinement firstMesh lastMesh) {point : Gaussian.Basic.Canonical}
    (member : point ∈ firstMesh.vertices.coordinates) : point ∈ refined.first.vertices.coordinates := by
  rewrite [refined.first_eq]
  exact firstMesh.withDepthFloor_member _ member

/-- The same second refined mesh retains every original second-bank coordinate. -/
theorem last_member (refined : CommonRefinement firstMesh lastMesh) {point : Gaussian.Basic.Canonical}
    (member : point ∈ lastMesh.vertices.coordinates) : point ∈ refined.last.vertices.coordinates := by
  rewrite [refined.last_eq]
  exact lastMesh.withDepthFloor_member _ member

/-- Lookup in the stored first refinement returns the same original complete and prepared fibre payload. -/
theorem first_cachedAt (refined : CommonRefinement firstMesh lastMesh) (point : Gaussian.Basic.Canonical)
    (member : point ∈ firstMesh.vertices.coordinates) :
    refined.first.vertices.cachedAt point (refined.first_member member) = firstMesh.vertices.cachedAt point member :=
  (Vertices.cachedAt_congr (congrArg Mesh.vertices refined.first_eq) point
    (refined.first_member member) (firstMesh.withDepthFloor_member _ member)).trans
      (firstMesh.withDepthFloor_cachedAt _ point member)

/-- Lookup in the stored second refinement returns the same original complete and prepared fibre payload. -/
theorem last_cachedAt (refined : CommonRefinement firstMesh lastMesh) (point : Gaussian.Basic.Canonical)
    (member : point ∈ lastMesh.vertices.coordinates) :
    refined.last.vertices.cachedAt point (refined.last_member member) = lastMesh.vertices.cachedAt point member :=
  (Vertices.cachedAt_congr (congrArg Mesh.vertices refined.last_eq) point
    (refined.last_member member) (lastMesh.withDepthFloor_member _ member)).trans
      (lastMesh.withDepthFloor_cachedAt _ point member)

end CommonRefinement

/-- Construct both original lifted meshes' actual refinements at the maximum of their retained depths.

Each original root-preparation cache and vertex fibre is reused. Missing
coordinates alone construct new fibres, and both stored refined meshes
retain their complete new leaf circuits, triangle incidence and common
depth certificate. No successful refinement or cache witness is supplied.
-/
def commonRefinement (first : Mesh budget) (last : Mesh otherBudget) : CommonRefinement first last := by
  let floor := max budget.depth otherBudget.depth
  have firstOrder : budget.depth ≤ floor := by
    dsimp only [floor]
    rewrite [Nat.Order.max_eq_natMax]
    exact Nat.Order.le_max_left _ _
  have lastOrder : otherBudget.depth ≤ floor := by
    dsimp only [floor]
    rewrite [Nat.Order.max_eq_natMax]
    exact Nat.Order.le_max_right _ _
  let firstRefined := first.withDepthFloor floor
  let lastRefined := last.withDepthFloor floor
  exact ⟨⟨firstRefined, lastRefined⟩, rfl, rfl,
    (budget.withDepthFloor_depth_of_le floor firstOrder).trans
      (otherBudget.withDepthFloor_depth_of_le floor lastOrder).symm⟩

end

/-- The complete retained cell mesh contains every original computed leaf once. -/
theorem leafCount (mesh : Mesh budget) : mesh.leaves.length = 4 ^ budget.depth :=
  (congrArg List.length mesh.leaves_eq).trans (mesh.vertices.faces_length mesh.atLeastTwo)

/-- Each original computed leaf contributes two positively oriented triangles per original sheet label. -/
theorem triangleCount (mesh : Mesh budget) : mesh.triangles.length = 4 ^ budget.depth * (2 * degree.value) := by
  rewrite [mesh.triangles_eq, Flatten.flatMap_length_of_constant _ _ (2 * degree.value)
    (fun leaf _ => leaf.2.triangles_length), mesh.leafCount]
  rfl

/-- Every actual retained triangle of the complete mesh has positive coordinate orientation. -/
theorem triangle_positive (mesh : Mesh budget) (index : Fin mesh.triangles.length) :
    0 < mesh.vertices.triangleArea (mesh.triangulation.faces index) := by
  rewrite [mesh.faces_eq index]
  let triangle := mesh.triangles[index.val]'index.isLt
  have included : triangle ∈ mesh.triangles := List.getElem_mem index.isLt
  have retained : triangle ∈ mesh.leaves.flatMap (fun leaf => leaf.2.triangles) :=
    (congrArg (fun triangles => triangle ∈ triangles) mesh.triangles_eq).mp included
  rcases Flatten.mem_flatMap.mp retained with ⟨leaf, _, triangleMember⟩
  exact leaf.2.triangle_positive triangleMember

/-- Every remaining mesh boundary occurrence has distinct original indexed endpoints.

The retained incidence certificate sends each boundary occurrence back to
an actual stored triangle edge. Positive coordinate area of that original
triangle excludes a loop without an additional boundary-subset assumption.
-/
theorem boundary_nonloop (mesh : Mesh budget) (edge : OrientedEdge mesh.vertices.count)
    (included : edge ∈ mesh.triangulation.boundary) : edge.start ≠ edge.finish := by
  have occurrence := (EdgeReordering.mem_iff mesh.triangulation.incidence edge).mpr
    (Membership.mem_append.mpr (.inl included))
  rcases Flatten.mem_flatMap.mp occurrence with ⟨triangle, triangleMember, side⟩
  rcases OfFn.Basic.mem_ofFn.mp triangleMember with ⟨index, same⟩
  subst triangle
  exact mesh.vertices.triangleArea_nonloop (mesh.triangulation.faces index) (mesh.triangle_positive index) edge side

/-- Finite Stokes holds for arbitrary primitive values on the same retained lifted vertex bank. -/
theorem wedge_eq_boundary (mesh : Mesh budget) (primitive : Fin mesh.vertices.count → PrimitivePoint) :
    triangleWedgeSum primitive mesh.triangulation.faces = edgeListArea primitive mesh.triangulation.boundary :=
  mesh.triangulation.wedgeSum_eq_boundaryArea primitive

end Mesh

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
