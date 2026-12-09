module

import Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation.Location
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform.Partition

/-! # Exact original dyadic triangle selection, including split boundaries -/

namespace TestPurelib.Geometry.DyadicTriangleLocation

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Polygons.SignedArea.CoordinateFan (coordinate)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rectangle.Partition
open PreparedBoxTriangulation
open PreparedBoxPartitions (cells)
open Purelib.Geometry.Triangles
open Crossing.Chain (point)
open LiesOnTriangle (Weights)

/-- The original square is proper in both retained coordinates. -/
private theorem unitProper : Box.unit.Proper := ⟨by decide, by decide⟩

/-- One strict source tag of the upper triangle in the original first dyadic leaf. -/
private def interiorTag : Point Rational := ⟨1 / 8, 3 / 8⟩

/-- The actual bounded upper index of the first leaf in the unchanged ordered bank. -/
private def interiorIndex : Fin (boxTriangles (cells 1 Box.unit)).length := ⟨1, by decide⟩

/-- Strict positive weights identify the actual first accepted index of the interior tag. -/
private theorem interior_owner :
    (locateInside 1 Box.unit unitProper interiorTag (by decide)).index = interiorIndex := by
  let face := (boxTriangles (cells 1 Box.unit)).get interiorIndex
  let w : Weights interiorTag (point face.first) (point face.second) (point face.third) :=
    ⟨⟨1 / 4, by decide⟩, ⟨1 / 4, by decide⟩, ⟨1 / 2, by decide⟩, by decide, by decide⟩
  exact (strict_member_eq_location unitProper _ interiorIndex w ⟨by decide, by decide, by decide⟩).symm

/-- The first retained lower triangle of the dyadic square. -/
private def boundaryIndex : Fin (boxTriangles (cells 1 Box.unit)).length := ⟨0, by decide⟩

/-- Any query contained at the actual first index keeps that index through the checked finite selection. -/
private theorem first_owner {query : Point Rational} (inside : Box.unit.Contains (coordinate query))
    (member : let face := (boxTriangles (cells 1 Box.unit)).get boundaryIndex
      LiesOnTriangle query (point face.first) (point face.second) (point face.third)) :
    (locateInside 1 Box.unit unitProper query inside).index = boundaryIndex := by
  let selected := locateInside 1 Box.unit unitProper query inside
  apply Fin.ext
  rcases Nat.eq_zero_or_pos selected.index.val with zero | later
  · exact zero
  · exact (selected.earlier boundaryIndex later member).elim

/-- The shared vertex of all four original leaves is assigned to their first closed triangle. -/
private theorem four_leaf_vertex_owner :
    (locateInside 1 Box.unit unitProper ⟨1 / 2, 1 / 2⟩ (by decide)).index = boundaryIndex := by
  apply first_owner
  exact Weights.contains ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide⟩

/-- The original shared diagonal of the first leaf keeps its earlier lower triangle. -/
private theorem shared_diagonal_owner :
    (locateInside 1 Box.unit unitProper ⟨1 / 4, 1 / 4⟩ (by decide)).index = boundaryIndex := by
  apply first_owner
  exact Weights.contains ⟨⟨1 / 2, by decide⟩, ⟨0, by decide⟩, ⟨1 / 2, by decide⟩, by decide, by decide⟩

/-- An outside tag is excluded from all original triangle occurrences. -/
private theorem no_outside_index (index : Fin (boxTriangles (cells 1 Box.unit)).length) :
    let face := (boxTriangles (cells 1 Box.unit)).get index
    ¬ LiesOnTriangle ⟨5 / 4, 1 / 2⟩ (point face.first) (point face.second) (point face.third) :=
  absent_of_outside 1 Box.unit unitProper (by decide) index

open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)

/-- Retain the original tagged observation in vertical-then-horizontal traversal order. -/
private def observation := (Mesh.uniform Box.unit 1).observe (fun _ => (0 : Rational))

/-- Read the cached sample boxes in their original order. -/
private def observedLeaves : List Box := observation.samples.map Mesh.Sample.box

/-- The observed leaves supply the same dyadic coverage without changing their order. -/
private theorem observedPerm : List.Perm observedLeaves (cells 1 Box.unit) :=
  observation.uniform_boxes_perm

/-- A strict lower-triangle tag of the original bottom-right sample. -/
private def bottomRight : Point Rational := ⟨7 / 8, 1 / 8⟩

/-- The lower triangle of the third original tagged sample has retained index four. -/
private def taggedIndex : Fin (boxTriangles observedLeaves).length := ⟨4, by decide⟩

/-- The same bottom-right tag is the lower triangle of the second partition leaf. -/
private def partitionIndex : Fin (boxTriangles (cells 1 Box.unit)).length := ⟨2, by decide⟩

/-- The actual observation-order selector retains source index four for the same geometric query.

The numeric weights are checked against the triangle at the original
sample index, without changing the observation or its ordered leaf list.
-/
private theorem tagged_order_owner :
    (locateInsideOn 1 Box.unit unitProper observedLeaves observedPerm bottomRight (by decide)).index =
      taggedIndex := by
  let face := (boxTriangles observedLeaves).get taggedIndex
  let weights : Weights bottomRight (point face.first) (point face.second) (point face.third) :=
    ⟨⟨1 / 4, by decide⟩, ⟨1 / 2, by decide⟩, ⟨1 / 4, by decide⟩, by decide, by decide⟩
  exact (strict_member_eq_location_on unitProper observedPerm _ taggedIndex weights
    ⟨by decide, by decide, by decide⟩).symm

/-- The canonical partition selector retains its own different original index for the same query. -/
private theorem partition_order_owner :
    (locateInside 1 Box.unit unitProper bottomRight (by decide)).index = partitionIndex := by
  let face := (boxTriangles (cells 1 Box.unit)).get partitionIndex
  let weights : Weights bottomRight (point face.first) (point face.second) (point face.third) :=
    ⟨⟨1 / 4, by decide⟩, ⟨1 / 2, by decide⟩, ⟨1 / 4, by decide⟩, by decide, by decide⟩
  exact (strict_member_eq_location unitProper _ partitionIndex weights ⟨by decide, by decide, by decide⟩).symm

end TestPurelib.Geometry.DyadicTriangleLocation
