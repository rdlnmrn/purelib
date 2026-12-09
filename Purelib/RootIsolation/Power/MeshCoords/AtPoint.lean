module

public import Purelib.RootIsolation.Power.MeshCoords
public import Purelib.Geometry.Rational.Box.Gaussian.Corners.TriangleCoordinates
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions

/-! # Exact inverse queries at contained points of a retained leaf -/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions (cells_proper)
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Topology.Mesh.IndexedQuadrilaterals (IndexedQuadrilateral)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial ambient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget}

namespace Faces

/-- The actual two stored sheet faces read their original lower-left-diagonal clock parameterization. -/
public theorem point_eq_box_clocks {box : Box} {vertices : Vertices budget}
    {member : box ∈ Geometry.Rectangle.Partition.PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces vertices box member) (sheet : Fin degree.value)
    (half : Fin 2) (outer inner : Fraction.Rational) :
    point vertices faces sheet half outer inner = Box.Gaussian.Corners.trianglePoint box half outer inner := by
  let quad := faces.quadrilateralAt sheet
  have read := faces.quadrilateralAt_eq sheet
  let first (value : IndexedQuadrilateral vertices.count) := vertices.coordinate value.first
  let second (value : IndexedQuadrilateral vertices.count) := vertices.coordinate value.second
  let third (value : IndexedQuadrilateral vertices.count) := vertices.coordinate value.third
  let fourth (value : IndexedQuadrilateral vertices.count) := vertices.coordinate value.fourth
  have corner := vertices.quadrilateral_coordinates faces.corners sheet
  have a := (congrArg first read).trans corner.1
  have b := (congrArg second read).trans corner.2.1
  have c := (congrArg third read).trans corner.2.2.1
  have d := (congrArg fourth read).trans corner.2.2.2
  have halves : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases halves half with rfl | rfl
  · change Affine.Triangle.point (first quad) (second quad) (third quad) outer inner =
      Affine.Triangle.point _ _ _ outer inner
    rw [a, b, c]
  · change Affine.Triangle.point (first quad) (third quad) (fourth quad) outer inner =
      Affine.Triangle.point _ _ _ outer inner
    rw [a, c, d]

end Faces

namespace Mesh.Coordinates

set_option genInjectivity false in
/-- The original indexed whole-face query and both of its unit clocks at a point in the actual leaf. -/
public structure PointQuery (coordinates : Coordinates mesh)
    (row : Fin coordinates.count) (sheet : Fin degree.value) (point : Canonical) : Type 1 where
  /-- The selected triangle half within the leaf quadrilateral. -/
  half : Fin 2
  /-- The outer affine clock inside the unit interval. -/
  outer : {clock : Fraction.Rational // 0 ≤ clock ∧ clock ≤ 1}
  /-- The inner affine clock inside the unit interval. -/
  inner : {clock : Fraction.Rational // 0 ≤ clock ∧ clock ≤ 1}
  /-- The retained face query at those clocks and its input-point equality. -/
  query : {query : QueryAt budget mesh coordinates (row, sheet, half)
    outer.val inner.val outer.property inner.property // query.input.sample 0 = point}

/-- Prepare one actual point query on the supplied leaf's original sheet.

The retained cell's two actual triangles determine the half and both
clocks. The original inverse bank prepares the full query once at
those clocks, so all later samples use the same cached coordinate.
-/
public def preparePointQuery (coordinates : Coordinates mesh)
    (row : Fin coordinates.count) (sheet : Fin degree.value) (point : Canonical)
    (inside : (coordinates.leaf mesh row).1.val.Contains point) : PointQuery coordinates row sheet point := by
  let leaf := coordinates.leaf mesh row
  have proper := cells_proper budget.depth cell.box_proper leaf.1.property
  let selected := Box.Gaussian.Corners.triangleClocks leaf.1.val proper point inside
  let inner : {clock : Fraction.Rational // 0 ≤ clock ∧ clock ≤ 1} := ⟨selected.2.2.val, selected.2.2.property.1⟩
  let query := prepareAt budget mesh coordinates (row, sheet, selected.1) selected.2.1.val
    inner.val selected.2.1.property inner.property
  exact ⟨selected.1, selected.2.1, inner, ⟨query, (query.input_sample 0).trans
    ((Faces.point_eq_box_clocks leaf.2 sheet selected.1 selected.2.1.val inner.val).trans
      selected.2.2.property.2)⟩⟩

end Mesh.Coordinates

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
