module

public import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
public import Purelib.Topology.Mesh.IndexedQuadrilaterals
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.Data.List.Attach
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Indexed lifted faces of computed cleared-cell leaves

Each leaf retains one circuit on the shared cached corner fibres. Its
successive transported labels determine the four indexed vertices on each
sheet. The circuit's closing law identifies the final side with the same
original starting vertex.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget

open Purelib
open Purelib.Data
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Topology.Mesh.IndexedQuadrilaterals

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree}

namespace Vertices

/-- Read one sheet's indexed quadrilateral from the leaf's same stored counterclockwise transports. -/
@[expose] def quadrilateral (vertices : Vertices budget) {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (corners : Corners budget leaf member) (sheet : Fin degree.value) : IndexedQuadrilateral vertices.count :=
  let included := budget.corners_mem member
  ⟨vertices.index (Box.Gaussian.Corners.lowerLeft leaf) (vertices.member included.1) sheet,
    vertices.index (Box.Gaussian.Corners.lowerRight leaf) (vertices.member included.2.1)
      (corners.bottom.targetIndex sheet),
    vertices.index (Box.Gaussian.Corners.upperRight leaf) (vertices.member included.2.2.1)
      (corners.right.targetIndex (corners.bottom.targetIndex sheet)),
    vertices.index (Box.Gaussian.Corners.upperLeft leaf) (vertices.member included.2.2.2)
      (corners.top.targetIndex (corners.right.targetIndex (corners.bottom.targetIndex sheet)))⟩

/-- All four lifted face vertices read back the same original leaf corners in their counterclockwise order. -/
theorem quadrilateral_coordinates (vertices : Vertices budget) {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (corners : Corners budget leaf member) (sheet : Fin degree.value) :
    vertices.coordinate (vertices.quadrilateral corners sheet).first = Box.Gaussian.Corners.lowerLeft leaf ∧
      vertices.coordinate (vertices.quadrilateral corners sheet).second = Box.Gaussian.Corners.lowerRight leaf ∧
      vertices.coordinate (vertices.quadrilateral corners sheet).third = Box.Gaussian.Corners.upperRight leaf ∧
      vertices.coordinate (vertices.quadrilateral corners sheet).fourth = Box.Gaussian.Corners.upperLeft leaf := by
  dsimp only [quadrilateral]
  exact ⟨vertices.coordinate_index _ _ _, vertices.coordinate_index _ _ _,
    vertices.coordinate_index _ _ _, vertices.coordinate_index _ _ _⟩

/-- The four actual indexed local moves of a shared-bank leaf, in their counterclockwise order. -/
@[expose] def leafBoundary (vertices : Vertices budget) (atLeastTwo : 2 ≤ degree.value) {leaf : Box}
    (member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box) (sheet : Fin degree.value) :
    List (Topology.Polygon.Stokes.OrientedEdge vertices.count) :=
  let included := budget.corners_mem member
  let corners := vertices.corners atLeastTwo member
  let lowerLeftInside := budget.leaf_contains member (Box.Gaussian.Corners.lowerLeft_inside leaf)
  let lowerRightInside := budget.leaf_contains member (Box.Gaussian.Corners.lowerRight_inside leaf)
  let upperRightInside := budget.leaf_contains member (Box.Gaussian.Corners.upperRight_inside leaf)
  let upperLeftInside := budget.leaf_contains member (Box.Gaussian.Corners.upperLeft_inside leaf)
  [vertices.indexedMove (firstInside := lowerLeftInside) (lastInside := lowerRightInside)
      (firstMember := vertices.member included.1) (lastMember := vertices.member included.2.1)
      corners.bottom sheet,
    vertices.indexedMove (firstInside := lowerRightInside) (lastInside := upperRightInside)
      (firstMember := vertices.member included.2.1) (lastMember := vertices.member included.2.2.1)
      corners.right (corners.bottom.targetIndex sheet),
    vertices.indexedMove (firstInside := upperRightInside) (lastInside := upperLeftInside)
      (firstMember := vertices.member included.2.2.1) (lastMember := vertices.member included.2.2.2)
      corners.top (corners.right.targetIndex (corners.bottom.targetIndex sheet)),
    vertices.indexedMove (firstInside := upperLeftInside) (lastInside := lowerLeftInside)
      (firstMember := vertices.member included.2.2.2) (lastMember := vertices.member included.1)
      corners.left (corners.top.targetIndex (corners.right.targetIndex (corners.bottom.targetIndex sheet)))]

/-- The indexed quadrilateral's four sides are exactly the retained actual local moves on the shared bank.

The equality tying the stored circuit to the shared bank preserves its
original endpoint frames. Actual circuit closure proves that the last
transport returns to the same indexed starting vertex.
-/
theorem quadrilateral_boundary (vertices : Vertices budget) (atLeastTwo : 2 ≤ degree.value) {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (corners : Corners budget leaf member) (same : corners = vertices.corners atLeastTwo member)
    (sheet : Fin degree.value) :
    (vertices.quadrilateral corners sheet).boundary = vertices.leafBoundary atLeastTwo member sheet := by
  have closed := corners.closed sheet
  subst corners
  let quad := vertices.quadrilateral (vertices.corners atLeastTwo member) sheet
  let start := fun finalSheet => vertices.index (Box.Gaussian.Corners.lowerLeft leaf)
    (vertices.member (budget.corners_mem member).1) finalSheet
  let boundary : Fin degree.value → List (Topology.Polygon.Stokes.OrientedEdge vertices.count) := fun finalSheet =>
    [⟨quad.first, quad.second⟩, ⟨quad.second, quad.third⟩,
      ⟨quad.third, quad.fourth⟩, ⟨quad.fourth, start finalSheet⟩]
  exact congrArg boundary closed.symm

end Vertices

set_option genInjectivity false in
/-- A computed leaf's same cached corner circuit and complete materialized family of indexed lifted quadrilaterals.

The original shared vertex bank, leaf and subdivision membership remain
indices. Every sheet's quadrilateral reads the same stored transports;
the complete finite sheet enumeration is retained with its defining law.
-/
structure Faces (vertices : Vertices budget) (leaf : Box)
    (member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box) : Type 1 where
  /-- The actual stored counterclockwise corner circuit. -/
  corners : Corners budget leaf member
  /-- The degree bound used by the original local transport constructor. -/
  atLeastTwo : 2 ≤ degree.value
  /-- The circuit uses the same shared cached corner fibres and actual moves. -/
  corners_eq : corners = vertices.corners atLeastTwo member
  /-- The materialized indexed quadrilateral for every original sheet label in order. -/
  quadrilaterals : List (IndexedQuadrilateral vertices.count)
  /-- The retained face family is the exact enumeration using the same stored circuit. -/
  quadrilaterals_eq : quadrilaterals = List.ofFn (vertices.quadrilateral corners)

constructive_injectivity Faces

namespace Faces

variable {vertices : Vertices budget} {leaf : Box}
  {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}

/-- Construct one actual leaf circuit once, then retain every sheet's indexed face from those same transports. -/
def ofLeaf (vertices : Vertices budget) (atLeastTwo : 2 ≤ degree.value)
    (member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box) : Faces vertices leaf member :=
  let corners := vertices.corners atLeastTwo member
  let quadrilaterals := List.ofFn (vertices.quadrilateral corners)
  ⟨corners, atLeastTwo, rfl, quadrilaterals, rfl⟩

/-- The materialized lifted leaf has exactly one indexed quadrilateral per original sheet label. -/
theorem length (faces : Faces vertices leaf member) : faces.quadrilaterals.length = degree.value := by
  rewrite [faces.quadrilaterals_eq]
  exact Data.List.OfFn.Basic.length_ofFn

/-- Each indexed read returns its same retained sheet quadrilateral built from the stored corner circuit. -/
theorem getElem (faces : Faces vertices leaf member) (sheet : Fin degree.value)
    (bound : sheet.val < faces.quadrilaterals.length) :
    faces.quadrilaterals[sheet.val]'bound = vertices.quadrilateral faces.corners sheet := by
  exact (getElem_congr faces.quadrilaterals_eq (Eq.refl sheet.val) bound).trans
    (Data.List.OfFn.Basic.getElem_ofFn _ sheet _)

/-- Every retained sheet face has the same exact four-side boundary as the original cached leaf transports. -/
theorem boundary (faces : Faces vertices leaf member) (sheet : Fin degree.value)
    (bound : sheet.val < faces.quadrilaterals.length) :
    (faces.quadrilaterals[sheet.val]'bound).boundary =
      vertices.leafBoundary faces.atLeastTwo member sheet :=
  (congrArg IndexedQuadrilateral.boundary (faces.getElem sheet bound)).trans
    (vertices.quadrilateral_boundary faces.atLeastTwo faces.corners faces.corners_eq sheet)

end Faces

namespace Vertices

/-- Materialize all computed leaves and sheets using the same shared vertex bank.

Each original leaf retains its exact subdivision membership and one
cached corner circuit. Its complete sheet family is produced before
returning the bank, so later queries can read the same materialized faces.
-/
def faces (vertices : Vertices budget) (atLeastTwo : 2 ≤ degree.value) :
    List ((leaf : {leaf : Box // leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}) ×
      Faces vertices leaf.val leaf.property) :=
  (PreparedBoxPartitions.cells budget.depth cell.box).attach.map fun leaf =>
    ⟨leaf, Faces.ofLeaf vertices atLeastTwo leaf.property⟩

/-- The retained complete leaf-face bank has exactly the original computed subdivision's leaf count. -/
theorem faces_length (vertices : Vertices budget) (atLeastTwo : 2 ≤ degree.value) :
    (vertices.faces atLeastTwo).length = 4 ^ budget.depth := by
  unfold faces
  rewrite [Data.List.Map.length_map]
  have lengths := congrArg List.length
    (Data.List.attach_map_subtype_val (PreparedBoxPartitions.cells budget.depth cell.box))
  rewrite [Data.List.Map.length_map] at lengths
  exact lengths.trans (PreparedBoxPartitions.cells_length budget.depth cell.box)

/-- The retained leaf-face bank reads exactly the same original computed rectangle spine. -/
theorem faces_boxes (vertices : Vertices budget) (atLeastTwo : 2 ≤ degree.value) :
    (vertices.faces atLeastTwo).map (fun leaf => leaf.1.val) =
      PreparedBoxPartitions.cells budget.depth cell.box := by
  unfold faces
  rewrite [Data.List.Map.map_map]
  exact Data.List.attach_map_subtype_val _

end Vertices

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
