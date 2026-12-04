module

public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.ContainedBoundaryArea
public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.SideFlux
import Purelib.Data.List.Permutation
import Purelib.Data.List.Map
import Purelib.Topology.Polygon.Stokes.Relabeling
import Purelib.Tactic.Ring

/-! # Strict interior divergence of supplied boundary banks

Endpoint conservation localizes to the unique side supporting a strict interior
point. The four banks remain the supplied original occurrence lists.
-/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Planar

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Topology.Mesh (CoordinateTriangulation)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Topology.Polygon

private theorem support_of_endpoints {box : Box} {face : CoordinateTriangle}
    (boundary : Fin 4) (sides : List (IndexedSide (boxLineSequence box face).leaves))
    (onSide : ∀ e ∈ sides.map (edge cornerIndex),
      sideDistance box boundary (boundaryCoordinates box face e.start) = 0 ∧
      sideDistance box boundary (boundaryCoordinates box face e.finish) = 0) :
    ∀ side ∈ sides, sideSupport side boundary := by
  intro side member
  have h := onSide (edge cornerIndex side) (Map.mem_map.mpr ⟨side, member, rfl⟩)
  have coords := edge_coordinates cornerIndex _ cornerIndex_coordinates side
  constructor
  · exact (congrArg (sideDistance box boundary) (congrArg Prod.fst coords)).symm.trans h.1
  · exact (congrArg (sideDistance box boundary) (congrArg Prod.snd coords)).symm.trans h.2

private theorem endpointSum_other_zero {box : Box} {face : CoordinateTriangle}
    (boundary : Fin 4) (point : Canonical) (notOn : sideDistance box boundary point ≠ 0)
    (sides : List (IndexedSide (boxLineSequence box face).leaves))
    (supported : ∀ side ∈ sides, sideSupport side boundary) :
    endpointSum (coordinateIndicator (boxLineSequence box face).leaves point)
      (sides.map (edge cornerIndex)) = 0 := by
  induction sides with
  | nil => rfl
  | cons side rest ih =>
    have support := supported side (List.Mem.head _)
    have coords := edge_coordinates cornerIndex _ cornerIndex_coordinates side
    have first : CoordinateTriangulation.vertexAt
        (CoordinateTriangulation.triangleVertices (boxLineSequence box face).leaves)
        (edge cornerIndex side).start ≠ point := by
      intro equal
      apply notOn
      exact (congrArg (sideDistance box boundary) equal).symm.trans
        ((congrArg (sideDistance box boundary) (congrArg Prod.fst coords)).trans support.1)
    have last : CoordinateTriangulation.vertexAt
        (CoordinateTriangulation.triangleVertices (boxLineSequence box face).leaves)
        (edge cornerIndex side).finish ≠ point := by
      intro equal
      apply notOn
      exact (congrArg (sideDistance box boundary) equal).symm.trans
        ((congrArg (sideDistance box boundary) (congrArg Prod.snd coords)).trans support.2)
    have tail := ih (fun s member => supported s (List.Mem.tail side member))
    change (if _ = point then 1 else 0) - (if _ = point then 1 else 0) +
      endpointSum (coordinateIndicator (boxLineSequence box face).leaves point)
        (rest.map (edge cornerIndex)) = 0
    rw [ite_eq_right last, ite_eq_right first, tail]
    ring1

private theorem BoundaryBanks.bottom_support {box : Box} {face : CoordinateTriangle}
    {work : FilteredIncidence box face} (banks : BoundaryBanks work) :
    ∀ side ∈ banks.bottom, sideSupport side 0 := by
  apply support_of_endpoints 0 banks.bottom
  intro e member
  have h := banks.bottom_on e member
  constructor
  · rw [sideDistance_bottom, h.1]; ring1
  · rw [sideDistance_bottom, h.2]; ring1

private theorem BoundaryBanks.right_support {box : Box} {face : CoordinateTriangle}
    {work : FilteredIncidence box face} (banks : BoundaryBanks work) :
    ∀ side ∈ banks.right, sideSupport side 1 := by
  apply support_of_endpoints 1 banks.right
  intro e member
  have h := banks.right_on e member
  constructor
  · rw [sideDistance_right, h.1]; ring1
  · rw [sideDistance_right, h.2]; ring1

private theorem BoundaryBanks.top_support {box : Box} {face : CoordinateTriangle}
    {work : FilteredIncidence box face} (banks : BoundaryBanks work) :
    ∀ side ∈ banks.top, sideSupport side 2 := by
  apply support_of_endpoints 2 banks.top
  intro e member
  have h := banks.top_on e member
  constructor
  · rw [sideDistance_top, h.1]; ring1
  · rw [sideDistance_top, h.2]; ring1

private theorem BoundaryBanks.left_support {box : Box} {face : CoordinateTriangle}
    {work : FilteredIncidence box face} (banks : BoundaryBanks work) :
    ∀ side ∈ banks.left, sideSupport side 3 := by
  apply support_of_endpoints 3 banks.left
  intro e member
  have h := banks.left_on e member
  constructor
  · rw [sideDistance_left, h.1]; ring1
  · rw [sideDistance_left, h.2]; ring1

/-- The supplied bottom occurrence bank has zero scalar divergence at strict interior points.

The complete original boundary and exposed occurrence partition supplies the
endpoint conservation; other side banks cannot meet this strict interior point.
-/
theorem BoundaryBanks.bottom_scalar_divergence_zero {box : Box} {face : CoordinateTriangle}
    {work : FilteredIncidence box face} (banks : BoundaryBanks work) (proper : box.Proper)
    (point : Canonical) (inside : SideInterior box 0 point) :
    IntervalFlux.divergence (occurrenceScalarBank 0 banks.bottom) (sideScalar 0 point) = 0 := by
  let reading := coordinateIndicator (boxLineSequence box face).leaves point
  have zero := work.boundary_exposed_endpoint_zero reading
  have reorder := Stokes.EdgeReordering.ofPermutation (Permutation.map (edge cornerIndex) banks.partition)
  rw [endpointSum_perm reading reorder, Map.map_append, Map.map_append, Map.map_append,
    endpointSum_append, endpointSum_append, endpointSum_append] at zero
  have rightZero := endpointSum_other_zero 1 point
    (inside.unique_support proper 1 (by decide)) banks.right banks.right_support
  change endpointSum reading (banks.right.map (edge cornerIndex)) = 0 at rightZero
  have topZero := endpointSum_other_zero 2 point
    (inside.unique_support proper 2 (by decide)) banks.top banks.top_support
  change endpointSum reading (banks.top.map (edge cornerIndex)) = 0 at topZero
  have leftZero := endpointSum_other_zero 3 point
    (inside.unique_support proper 3 (by decide)) banks.left banks.left_support
  change endpointSum reading (banks.left.map (edge cornerIndex)) = 0 at leftZero
  have selected : endpointSum reading (banks.bottom.map (edge cornerIndex)) = 0 := by
    rw [rightZero, topZero, leftZero] at zero
    calc
      _ = _ := by ring1
      _ = 0 := zero
  have result := occurrenceScalarBank_divergence 0 point inside.1 banks.bottom banks.bottom_support
  change IntervalFlux.divergence (occurrenceScalarBank 0 banks.bottom) (sideScalar 0 point) =
    - endpointSum reading (banks.bottom.map (edge cornerIndex)) at result
  rw [selected] at result
  calc
    _ = -0 := result
    _ = 0 := by ring1

/-- The supplied right occurrence bank has zero scalar divergence at strict interior points.

The complete original boundary and exposed occurrence partition supplies the
endpoint conservation; other side banks cannot meet this strict interior point.
-/
theorem BoundaryBanks.right_scalar_divergence_zero {box : Box} {face : CoordinateTriangle}
    {work : FilteredIncidence box face} (banks : BoundaryBanks work) (proper : box.Proper)
    (point : Canonical) (inside : SideInterior box 1 point) :
    IntervalFlux.divergence (occurrenceScalarBank 1 banks.right) (sideScalar 1 point) = 0 := by
  let reading := coordinateIndicator (boxLineSequence box face).leaves point
  have zero := work.boundary_exposed_endpoint_zero reading
  have reorder := Stokes.EdgeReordering.ofPermutation (Permutation.map (edge cornerIndex) banks.partition)
  rw [endpointSum_perm reading reorder, Map.map_append, Map.map_append, Map.map_append,
    endpointSum_append, endpointSum_append, endpointSum_append] at zero
  have bottomZero := endpointSum_other_zero 0 point
    (inside.unique_support proper 0 (by decide)) banks.bottom banks.bottom_support
  change endpointSum reading (banks.bottom.map (edge cornerIndex)) = 0 at bottomZero
  have topZero := endpointSum_other_zero 2 point
    (inside.unique_support proper 2 (by decide)) banks.top banks.top_support
  change endpointSum reading (banks.top.map (edge cornerIndex)) = 0 at topZero
  have leftZero := endpointSum_other_zero 3 point
    (inside.unique_support proper 3 (by decide)) banks.left banks.left_support
  change endpointSum reading (banks.left.map (edge cornerIndex)) = 0 at leftZero
  have selected : endpointSum reading (banks.right.map (edge cornerIndex)) = 0 := by
    rw [bottomZero, topZero, leftZero] at zero
    calc
      _ = _ := by ring1
      _ = 0 := zero
  have result := occurrenceScalarBank_divergence 1 point inside.1 banks.right banks.right_support
  change IntervalFlux.divergence (occurrenceScalarBank 1 banks.right) (sideScalar 1 point) =
    - endpointSum reading (banks.right.map (edge cornerIndex)) at result
  rw [selected] at result
  calc
    _ = -0 := result
    _ = 0 := by ring1

/-- The supplied top occurrence bank has zero scalar divergence at strict interior points.

The complete original boundary and exposed occurrence partition supplies the
endpoint conservation; other side banks cannot meet this strict interior point.
-/
theorem BoundaryBanks.top_scalar_divergence_zero {box : Box} {face : CoordinateTriangle}
    {work : FilteredIncidence box face} (banks : BoundaryBanks work) (proper : box.Proper)
    (point : Canonical) (inside : SideInterior box 2 point) :
    IntervalFlux.divergence (occurrenceScalarBank 2 banks.top) (sideScalar 2 point) = 0 := by
  let reading := coordinateIndicator (boxLineSequence box face).leaves point
  have zero := work.boundary_exposed_endpoint_zero reading
  have reorder := Stokes.EdgeReordering.ofPermutation (Permutation.map (edge cornerIndex) banks.partition)
  rw [endpointSum_perm reading reorder, Map.map_append, Map.map_append, Map.map_append,
    endpointSum_append, endpointSum_append, endpointSum_append] at zero
  have bottomZero := endpointSum_other_zero 0 point
    (inside.unique_support proper 0 (by decide)) banks.bottom banks.bottom_support
  change endpointSum reading (banks.bottom.map (edge cornerIndex)) = 0 at bottomZero
  have rightZero := endpointSum_other_zero 1 point
    (inside.unique_support proper 1 (by decide)) banks.right banks.right_support
  change endpointSum reading (banks.right.map (edge cornerIndex)) = 0 at rightZero
  have leftZero := endpointSum_other_zero 3 point
    (inside.unique_support proper 3 (by decide)) banks.left banks.left_support
  change endpointSum reading (banks.left.map (edge cornerIndex)) = 0 at leftZero
  have selected : endpointSum reading (banks.top.map (edge cornerIndex)) = 0 := by
    rw [bottomZero, rightZero, leftZero] at zero
    calc
      _ = _ := by ring1
      _ = 0 := zero
  have result := occurrenceScalarBank_divergence 2 point inside.1 banks.top banks.top_support
  change IntervalFlux.divergence (occurrenceScalarBank 2 banks.top) (sideScalar 2 point) =
    - endpointSum reading (banks.top.map (edge cornerIndex)) at result
  rw [selected] at result
  calc
    _ = -0 := result
    _ = 0 := by ring1

/-- The supplied left occurrence bank has zero scalar divergence at strict interior points.

The complete original boundary and exposed occurrence partition supplies the
endpoint conservation; other side banks cannot meet this strict interior point.
-/
theorem BoundaryBanks.left_scalar_divergence_zero {box : Box} {face : CoordinateTriangle}
    {work : FilteredIncidence box face} (banks : BoundaryBanks work) (proper : box.Proper)
    (point : Canonical) (inside : SideInterior box 3 point) :
    IntervalFlux.divergence (occurrenceScalarBank 3 banks.left) (sideScalar 3 point) = 0 := by
  let reading := coordinateIndicator (boxLineSequence box face).leaves point
  have zero := work.boundary_exposed_endpoint_zero reading
  have reorder := Stokes.EdgeReordering.ofPermutation (Permutation.map (edge cornerIndex) banks.partition)
  rw [endpointSum_perm reading reorder, Map.map_append, Map.map_append, Map.map_append,
    endpointSum_append, endpointSum_append, endpointSum_append] at zero
  have bottomZero := endpointSum_other_zero 0 point
    (inside.unique_support proper 0 (by decide)) banks.bottom banks.bottom_support
  change endpointSum reading (banks.bottom.map (edge cornerIndex)) = 0 at bottomZero
  have rightZero := endpointSum_other_zero 1 point
    (inside.unique_support proper 1 (by decide)) banks.right banks.right_support
  change endpointSum reading (banks.right.map (edge cornerIndex)) = 0 at rightZero
  have topZero := endpointSum_other_zero 2 point
    (inside.unique_support proper 2 (by decide)) banks.top banks.top_support
  change endpointSum reading (banks.top.map (edge cornerIndex)) = 0 at topZero
  have selected : endpointSum reading (banks.left.map (edge cornerIndex)) = 0 := by
    rw [bottomZero, rightZero, topZero] at zero
    calc
      _ = _ := by ring1
      _ = 0 := zero
  have result := occurrenceScalarBank_divergence 3 point inside.1 banks.left banks.left_support
  change IntervalFlux.divergence (occurrenceScalarBank 3 banks.left) (sideScalar 3 point) =
    - endpointSum reading (banks.left.map (edge cornerIndex)) at result
  rw [selected] at result
  calc
    _ = -0 := result
    _ = 0 := by ring1

end Purelib.Geometry.Triangles.ClippedTriangle.Planar

end
