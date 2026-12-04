module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.UniformParentTags

/-! # Original uniform parent tags on unequal physical grids -/

namespace TestPurelib.Geometry.SphereSectorUniformParentTags

open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged
open Purelib.Integration.Box.Common
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)

/-- A nonconstant source distinguishes original retained readings. -/
private def source (point : Canonical) : Rational := point.re + 2 * point.im

/-- Physical depth one, tagged at each original grid square's upper corner. -/
private def tagged : PhysicalGrid.Tagged 0 1 :=
  ⟨PhysicalGrid.Reading.build 0 1,
    fun index => ⟨Grid.upper index.1, Grid.upper index.2⟩,
    fun index => ⟨(PhysicalGrid.corner_contains (by decide) index).2.1, le_rfl,
      (PhysicalGrid.corner_contains (by decide) index).2.2.2, le_rfl⟩⟩

/-- The last common child meets the upper boundaries of both unequal grids. -/
private def boundary : Entry (Grid.productPartition 1) tagged.reading.grid.productPartition :=
  (entries (Grid.productPartition 1) tagged.reading.grid.productPartition)[3]'(by decide +kernel)

/-- The tag is the exact tag of the original parent tree occurrence. -/
example : (PhysicalGrid.uniformParentTags 0 source).forEntry boundary =
    (PhysicalGrid.parentSample (parentDepth := 0) tagged source boundary).tag.point :=
  PhysicalGrid.uniformParentTags_forEntry (parentDepth := 0) tagged source boundary

/-- The selected occurrence is actually in the original uniform tree. -/
example : PhysicalGrid.parentSample (parentDepth := 0) tagged source boundary ∈
    (Mesh.uniform Box.unit 0).samples source :=
  PhysicalGrid.parentSample_mem (parentDepth := 0) tagged source boundary

/-- The original sample box and cached weight both use the entry's parent. -/
example : (PhysicalGrid.parentSample (parentDepth := 0) tagged source boundary).box = boundary.leftParent ∧
    (PhysicalGrid.parentSample (parentDepth := 0) tagged source boundary).weight =
      Box.Content.boxContent boundary.leftParent :=
  ⟨PhysicalGrid.parentSample_box (parentDepth := 0) tagged source boundary,
    PhysicalGrid.uniformParentTags_weight (parentDepth := 0) tagged source boundary⟩

/-- Its cached value and parent-weighted contribution retain the same source. -/
example : (PhysicalGrid.parentSample (parentDepth := 0) tagged source boundary).value =
      source ((PhysicalGrid.uniformParentTags 0 source).forEntry boundary) ∧
    (PhysicalGrid.parentSample (parentDepth := 0) tagged source boundary).weighted =
      Box.Content.boxContent boundary.leftParent *
        source ((PhysicalGrid.uniformParentTags 0 source).forEntry boundary) :=
  ⟨PhysicalGrid.uniformParentTags_value (parentDepth := 0) tagged source boundary,
    PhysicalGrid.uniformParentTags_sample_weighted (parentDepth := 0) tagged source boundary⟩

/-- Child weighting retains that exact cached value and the child's own content. -/
example : (PhysicalGrid.uniformParentTags 0 source).weighted source boundary =
    Box.Content.boxContent boundary.box *
      (PhysicalGrid.parentSample (parentDepth := 0) tagged source boundary).value :=
  PhysicalGrid.uniformParentTags_weighted (parentDepth := 0) tagged source boundary

/-- The last child of a finer parent partition retains its upper-right parent. -/
private def fineBoundary : Entry (Grid.productPartition 4) tagged.reading.grid.productPartition :=
  (entries (Grid.productPartition 4) tagged.reading.grid.productPartition)[15]'(by decide +kernel)

/-- The fine boundary occurrence selects the exact original depth-two sample. -/
example : (PhysicalGrid.uniformParentTags 2 source).forEntry fineBoundary =
    (Mesh.gridSample Box.unit 2 ⟨3, by decide⟩ ⟨3, by decide⟩ source).tag.point := by
  exact PhysicalGrid.uniformParentTags_forEntry (parentDepth := 2) tagged source fineBoundary

/-- The original fine sample retains its value at the selected common-entry tag. -/
example : (PhysicalGrid.parentSample (parentDepth := 2) tagged source fineBoundary).value =
    source ((PhysicalGrid.uniformParentTags 2 source).forEntry fineBoundary) :=
  PhysicalGrid.uniformParentTags_value (parentDepth := 2) tagged source fineBoundary

/-- An indexed tag on the upper boundary comes from the depth-two tree. -/
example : (PhysicalGrid.uniformParentTags 2 source).tag 3 3 =
    (Mesh.gridSample Box.unit 2 ⟨3, by decide⟩ ⟨3, by decide⟩ source).tag.point := by
  rfl

/-- The complete depth-two original tree reading uses the indexed parent tags. -/
example : ((Grid.squares (2 ^ 2)).map (fun index => Grid.area (2 ^ 2) *
      source ((PhysicalGrid.uniformParentTags 2 source).tag index.1.val index.2.val))).sum =
      (Mesh.uniform Box.unit 2).reading source ∧
    (PhysicalGrid.uniformParentTags 2 source).forEntry fineBoundary =
      (PhysicalGrid.parentSample (parentDepth := 2) tagged source fineBoundary).tag.point :=
  ⟨PhysicalGrid.uniformParentTags_grid_reading 2 source,
    PhysicalGrid.uniformParentTags_forEntry (parentDepth := 2) tagged source fineBoundary⟩

/-- The source used in the unequal-depth comparison is nonconstant. -/
example : source 0 ≠ source 1 := by decide +kernel

/-- The original depth-two tree and depth-one physical grid use their retained cache payments. -/
example :
    let parentGrid := Grid.BoundaryGrid.build 4 (by decide);
    let bound := (2000 * (1 / ((2 ^ 2 : Nat) : Rational)) + 4 * parentGrid.circleArea) +
      (2000 * (1 / ((2 ^ 1 : Nat) : Rational)) + 4 * tagged.reading.grid.circleArea);
    -bound ≤ (Mesh.uniform Box.unit 2).reading (PhysicalGrid.signedReading 0) - tagged.value ∧
      (Mesh.uniform Box.unit 2).reading (PhysicalGrid.signedReading 0) - tagged.value ≤ bound :=
  PhysicalGrid.uniformReading_physicalGrid_bound (parentDepth := 2) tagged
    (Grid.BoundaryGrid.build 4 (by decide))

end TestPurelib.Geometry.SphereSectorUniformParentTags
