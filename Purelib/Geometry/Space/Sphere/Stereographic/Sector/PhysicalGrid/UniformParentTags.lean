module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.PartitionComparison
import Purelib.Data.List.OfFn.Blocks
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Flatten
import Purelib.Data.Fin.Product.Code

/-! # Parent tags from the original uniform tree samples -/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Integration.Box.Common
open Purelib.Data.List
open Purelib.Data.Fin (block)
open Purelib.Data.Fin.Product

/-- Select original uniform-tree tags at valid indices of the dyadic partition.

Indices outside either coordinate partition return zero; the containment proof
uses the original sample's box and tag for every actual interval reading. -/
@[expose] def uniformParentTags (depth : Nat) (source : Canonical → Rational) :
    ParentTags (Grid.productPartition (2 ^ depth)) where
  tag i j := if hi : i < 2 ^ depth then
      if hj : j < 2 ^ depth then
        (Mesh.gridSample Box.unit depth ⟨i, hi⟩ ⟨j, hj⟩ source).tag.point
      else 0
    else 0
  inside i j x y hx hy := by
    have positive : 0 < 2 ^ depth := Nat.pow_pos (by decide)
    have hi := Purelib.Data.List.index_lt_length_of_getElem?
      (Grid.coordinatePartition (2 ^ depth)).intervals i x hx
    have hj := Purelib.Data.List.index_lt_length_of_getElem?
      (Grid.coordinatePartition (2 ^ depth)).intervals j y hy
    rw [Grid.coordinatePartition_length positive] at hi hj
    have xe : x = Grid.coordinateInterval (⟨i, hi⟩ : Fin (2 ^ depth)) :=
      Option.some.inj (hx.symm.trans (Grid.coordinatePartition_read positive ⟨i, hi⟩))
    have ye : y = Grid.coordinateInterval (⟨j, hj⟩ : Fin (2 ^ depth)) :=
      Option.some.inj (hy.symm.trans (Grid.coordinatePartition_read positive ⟨j, hj⟩))
    let sample := Mesh.gridSample Box.unit depth ⟨i, hi⟩ ⟨j, hj⟩ source
    have endpoints := Mesh.gridSample_unit_grid depth ⟨i, hi⟩ ⟨j, hj⟩ source
    have box : sample.box = parentBox (Grid.productPartition (2 ^ depth)) i j x y hx hy := by
      apply Box.ext
      · exact endpoints.1.trans (congrArg (·.start) xe).symm
      · exact endpoints.2.1.trans (congrArg (·.finish) xe).symm
      · exact endpoints.2.2.1.trans (congrArg (·.start) ye).symm
      · exact endpoints.2.2.2.trans (congrArg (·.finish) ye).symm
    change (parentBox _ i j x y hx hy).Contains (if hi : i < 2 ^ depth then
      if hj : j < 2 ^ depth then
        (Mesh.gridSample Box.unit depth ⟨i, hi⟩ ⟨j, hj⟩ source).tag.point else 0 else 0)
    rw [dite_eq_left hi, dite_eq_left hj, ← box]
    exact sample.tag.inside

/-- Each common entry selects the tag of its exact original parent sample. -/
theorem uniformParentTags_forEntry {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth) (source : Canonical → Rational)
    (entry : Entry (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition) :
    (uniformParentTags parentDepth source).forEntry entry = (parentSample tagged source entry).tag.point := by
  have hi := (Grid.leftIndex (Nat.pow_pos (by decide)) entry).1.isLt
  have hj := (Grid.leftIndex (Nat.pow_pos (by decide)) entry).2.isLt
  change entry.horizontal.val.leftOwner.index < 2 ^ parentDepth at hi
  change entry.vertical.val.leftOwner.index < 2 ^ parentDepth at hj
  change (if hi : entry.horizontal.val.leftOwner.index < 2 ^ parentDepth then
    if hj : entry.vertical.val.leftOwner.index < 2 ^ parentDepth then
      (Mesh.gridSample Box.unit parentDepth ⟨_, hi⟩ ⟨_, hj⟩ source).tag.point else 0 else 0) = _
  rw [dite_eq_left hi, dite_eq_left hj]
  rfl

/-- The selected sample retains its cached source value at the selected parent tag. -/
theorem uniformParentTags_value {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth) (source : Canonical → Rational)
    (entry : Entry (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition) :
    (parentSample tagged source entry).value = source ((uniformParentTags parentDepth source).forEntry entry) := by
  rw [uniformParentTags_forEntry]
  exact (parentSample tagged source entry).value_eq

/-- The selected sample retains the content of the exact original parent box. -/
theorem uniformParentTags_weight {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth) (source : Canonical → Rational)
    (entry : Entry (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition) :
    (parentSample tagged source entry).weight = Box.Content.boxContent entry.leftParent := by
  rw [(parentSample tagged source entry).weight_eq, parentSample_box]

/-- A child contribution uses the same source reading as the original sample.

The child content is generally different from the parent weight; the original
sample multiplies value by weight in the opposite order to `ParentTags.weighted`. -/
theorem uniformParentTags_weighted {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth) (source : Canonical → Rational)
    (entry : Entry (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition) :
    (uniformParentTags parentDepth source).weighted source entry =
      Box.Content.boxContent entry.box * (parentSample tagged source entry).value := by
  rw [ParentTags.weighted, uniformParentTags_value]

/-- The original sample's weighted reading uses its cached value and parent weight. -/
theorem uniformParentTags_sample_weighted {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth) (source : Canonical → Rational)
    (entry : Entry (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition) :
    (parentSample tagged source entry).weighted =
      Box.Content.boxContent entry.leftParent * source ((uniformParentTags parentDepth source).forEntry entry) := by
  rw [Mesh.Sample.weighted, uniformParentTags_value, uniformParentTags_weight]
  exact Purelib.Data.Rat.Fraction.Field.mul_comm _ _

/-- An indexed original sample has the area of its Cartesian grid square. -/
theorem uniformParentTags_sample_area (depth : Nat) (source : Canonical → Rational)
    (index : Grid.Index (2 ^ depth)) :
    (Mesh.gridSample Box.unit depth index.1 index.2 source).weight = Grid.area (2 ^ depth) := by
  let sample := Mesh.gridSample Box.unit depth index.1 index.2 source
  have endpoints := Mesh.gridSample_unit_grid depth index.1 index.2 source
  rw [sample.weight_eq]
  change (sample.box.xUpper - sample.box.xLower) *
    (sample.box.yUpper - sample.box.yLower) = _
  rw [endpoints.1, endpoints.2.1, endpoints.2.2.1, endpoints.2.2.2]
  exact Grid.area_eq_widths index

/-- The indexed Cartesian sum is the original uniform-tree reading.

Each summand uses the original sample's cached source value and content. The
row-major enumeration preserves every occurrence of the original tree. -/
theorem uniformParentTags_grid_reading (depth : Nat) (source : Canonical → Rational) :
    ((Grid.squares (2 ^ depth)).map (fun index => Grid.area (2 ^ depth) *
      source ((uniformParentTags depth source).tag index.1.val index.2.val))).sum =
      (Mesh.uniform Box.unit depth).reading source := by
  let n := 2 ^ depth
  have positive : 0 < n := Nat.pow_pos (by decide)
  let contribution : Grid.Index n → Rational := fun index =>
    Grid.area n * source ((uniformParentTags depth source).tag index.1.val index.2.val)
  let selected : Fin (n * n) → Rational := fun index =>
    (Mesh.gridSample Box.unit depth (Code.first positive index) (Code.second positive index) source).weighted
  have point (index : Grid.Index n) : contribution index =
      (Mesh.gridSample Box.unit depth index.1 index.2 source).weighted := by
    change Grid.area n * source (if hi : index.1.val < n then
      if hj : index.2.val < n then
        (Mesh.gridSample Box.unit depth ⟨index.1.val, hi⟩ ⟨index.2.val, hj⟩ source).tag.point
      else 0 else 0) = _
    rw [dite_eq_left index.1.isLt, dite_eq_left index.2.isLt]
    rw [Mesh.Sample.weighted, (Mesh.gridSample Box.unit depth index.1 index.2 source).value_eq,
      uniformParentTags_sample_area]
    exact Purelib.Data.Rat.Fraction.Field.mul_comm _ _
  have table : (Grid.squares n).map contribution = List.ofFn selected := by
    rw [OfFn.Basic.ofFn_blocks]
    change ((List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => (i, j)).flatten).map contribution = _
    rw [Flatten.map_flatten, OfFn.Basic.map_ofFn]
    apply congrArg List.flatten
    apply OfFn.Basic.ofFn_congr
    intro i
    change (List.ofFn fun j : Fin n => (i, j)).map contribution = _
    rw [OfFn.Basic.map_ofFn]
    apply OfFn.Basic.ofFn_congr
    intro j
    have code : block i j = Code.encode i j :=
      Fin.ext (congrArg (fun value => value + j.val) (Nat.mul_comm i.val n))
    change contribution (i, j) = (Mesh.gridSample Box.unit depth
      (Code.first positive (block i j)) (Code.second positive (block i j)) source).weighted
    rw [code, Code.first_encode, Code.second_encode]
    exact point (i, j)
  change ((Grid.squares n).map contribution).sum = _
  rw [table]
  have mapped := OfFn.Basic.map_ofFn (function := fun index : Fin (n * n) =>
    Mesh.gridSample Box.unit depth (Code.first positive index) (Code.second positive index) source)
    (transform := Mesh.Sample.weighted)
  change (Mesh.gridSamples depth source).map Mesh.Sample.weighted = List.ofFn selected at mapped
  rw [← mapped]
  exact Mesh.gridSamples_weighted_sum depth source

/-- The indexed parent-grid reading is the original uniform-tree reading. -/
theorem uniformParentTags_parentGridReading (depth : Nat) (source : Canonical → Rational) :
    parentGridReading (uniformParentTags depth source) source =
      (Mesh.uniform Box.unit depth).reading source :=
  uniformParentTags_grid_reading depth source

/-- Compare the original uniform-tree reading with the retained physical-grid reading.

The two original circle caches and mesh widths pay the signed difference.
The uniform tree retains its original sample values and weights.
-/
theorem uniformReading_physicalGrid_bound {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth) (parentGrid : Grid.BoundaryGrid (2 ^ parentDepth)) :
    let bound := (2000 * (1 / ((2 ^ parentDepth : Nat) : Rational)) + 4 * parentGrid.circleArea) +
      (2000 * (1 / ((2 ^ depth : Nat) : Rational)) + 4 * tagged.reading.grid.circleArea);
    -bound ≤ (Mesh.uniform Box.unit parentDepth).reading (signedReading quarter) - tagged.value ∧
      (Mesh.uniform Box.unit parentDepth).reading (signedReading quarter) - tagged.value ≤ bound := by
  have compared := parentGridReading_physicalGrid_bound tagged parentGrid
    (uniformParentTags parentDepth (signedReading quarter))
  rw [uniformParentTags_parentGridReading] at compared
  exact compared

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

end
