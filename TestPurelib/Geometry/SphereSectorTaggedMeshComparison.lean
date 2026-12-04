module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.TaggedMeshComparison
import Purelib.Geometry.Rational.Box.Sample

/-! # Original nested cut-tree and physical-grid overlap bounds -/

namespace TestPurelib.Geometry.SphereSectorTaggedMeshComparison

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.GridOverlap
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

/-- Every leaf retains its original box and anchor. -/
def leaf (box : Box) : Mesh box := .leaf ⟨box.anchor, box.contains_anchor⟩

/-- The two children of a vertical third carry unequal horizontal cuts. -/
def nested : Mesh Box.unit :=
  .vertical (1 / 3) (by constructor <;> decide)
    (.horizontal (2 / 5) (by constructor <;> decide) (leaf _) (leaf _))
    (.horizontal (2 / 3) (by constructor <;> decide) (leaf _) (leaf _))

/-- The whole original tree satisfies this finite squared-diagonal allowance. -/
theorem nested_fine : nested.Fine ((2 : Rational) ^ 2) := by
  change (_ ∧ _) ∧ (_ ∧ _)
  constructor <;> constructor <;> (change _ ≤ _; decide)

/-- A simple source retains a reading at every original leaf tag. -/
def source (point : Canonical) : Rational := point.re + point.im

/-- The original first leaf and first physical square retain their occurrence indices. -/
def firstIndex : Index (nested.observe source) (Grid.productPartition 2) :=
  (⟨0, by change 0 < 4; decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩)

/-- The original first leaf has both width bounds derived from the tree certificate. -/
example :
    ((nested.observe source).samples.get firstIndex.1).box.widthX ≤ 2 ∧
      ((nested.observe source).samples.get firstIndex.1).box.widthY ≤ 2 :=
  mesh_sample_widths _ (by decide) nested_fine firstIndex.1

/-- The first nested leaf and first grid square have an actual nonseparated overlap. -/
theorem first_overlap :
    ¬ (GridOverlap.sample firstIndex).box.Separated (targetBox firstIndex) := by decide

/-- The actual overlap point belongs to both the original leaf and physical square. -/
example (quarter : Quadrant) (tagged : Tagged quarter 1) :
    let index := firstIndex
    let point := Box.overlapPoint (GridOverlap.sample index).box (targetBox index)
    (GridOverlap.sample index).box.Contains point ∧
      Grid.Contains (meshGridIndex tagged (nested.observe source) index)
        (⟨point.re, point.im⟩ : Purelib.Geometry.Plane.Point Rational) :=
  mesh_overlap_inside tagged _ firstIndex first_overlap

/-- A grid-edge cut keeps both original neighboring closed boxes. -/
def edgeMesh : Mesh Box.unit :=
  .vertical (1 / 2) (by constructor <;> decide) (leaf _) (leaf _)

/-- The first leaf and second grid column touch at the original vertical edge. -/
def edgeIndex : Index (edgeMesh.observe source) (Grid.productPartition 2) :=
  (⟨0, by change 0 < 2; decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩)

example : content edgeIndex = 0 := by decide

/-- The zero-content edge contact remains a nonseparated closed overlap. -/
theorem edge_overlap :
    ¬ (GridOverlap.sample edgeIndex).box.Separated (targetBox edgeIndex) := by decide

/-- The retained edge point belongs to the original leaf and its physical square. -/
example (quarter : Quadrant) (tagged : Tagged quarter 1) :
    let point := Box.overlapPoint (GridOverlap.sample edgeIndex).box (targetBox edgeIndex)
    (GridOverlap.sample edgeIndex).box.Contains point ∧
      Grid.Contains (meshGridIndex tagged (edgeMesh.observe source) edgeIndex)
        (⟨point.re, point.im⟩ : Purelib.Geometry.Plane.Point Rational) :=
  mesh_overlap_inside tagged _ edgeIndex edge_overlap

/-- The unit cover meets each actual leaf of the original nested tree. -/
theorem nested_unit_cover (quarter : Quadrant)
    (index : Fin (nested.observe (signedReading quarter)).samples.length) :
    Mesh.meetsCover ((nested.observe (signedReading quarter)).samples.get index).box [Box.unit] = true := by
  let box := ((nested.observe (signedReading quarter)).samples.get index).box
  have inside := sample_refines_unit (nested.observe (signedReading quarter)) index
  have overlap : ¬box.Separated Box.unit := by
    intro separated
    rcases separated with left | right | lower | upper
    · exact (not_lt_of_ge (inside.1.trans box.x_valid)) left
    · exact (not_lt_of_ge (box.x_valid.trans inside.2.1)) right
    · exact (not_lt_of_ge (inside.2.2.1.trans box.y_valid)) lower
    · exact (not_lt_of_ge (box.y_valid.trans inside.2.2.2)) upper
  change (!(decide (box.Separated Box.unit)) || false) = true
  rw [decide_eq_false overlap]
  rfl

/-- The actual unequal nested tree obeys the original physical-grid comparison. -/
example (quarter : Quadrant) (tagged : Tagged quarter 1) :
    let observation := nested.observe (signedReading quarter)
    let bound := (2000 * (2 : Rational) + 4 * ((observation.boundarySamples [Box.unit]).map Mesh.Sample.weight).sum) +
      (2000 * (1 / ((2 ^ 1 : Nat) : Rational)) + 4 * tagged.reading.grid.circleArea);
    -bound ≤ observation.total - tagged.value ∧ observation.total - tagged.value ≤ bound := by
  apply meshObservation_physicalGrid_bound tagged (nested.observe (signedReading quarter)) [Box.unit] 2
    (by decide) nested_fine
  · intro index _ _ _ _
    exact nested_unit_cover quarter index.1
  · intro index _ _ _ _
    exact nested_unit_cover quarter index.1

end TestPurelib.Geometry.SphereSectorTaggedMeshComparison
