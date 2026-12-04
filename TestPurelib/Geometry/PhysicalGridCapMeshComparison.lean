module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.CapMeshComparison

/-! Arbitrary original cap observations retain the actual indexed overlap payment. -/

namespace TestPurelib.Geometry.PhysicalGridCapMeshComparison

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.GridOverlap

example {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (capReading quarter))
    (circleCover : List Box) {margin : Rational} (nonnegative : 0 ≤ margin) (fine : mesh.Fine (margin ^ 2))
    (index : Index observation tagged.reading.grid.productPartition)
    (forward : ¬ (GridOverlap.sample index).box.Separated (targetBox index) →
      let point := Box.overlapPoint (GridOverlap.sample index).box (targetBox index)
      Contains quarter (Quadrant.rotate quarter
        (⟨(GridOverlap.sample index).tag.point.re, (GridOverlap.sample index).tag.point.im⟩ : Point Rational)) →
      ¬ Contains quarter (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)) →
      Mesh.meetsCover (GridOverlap.sample index).box circleCover = true)
    (reverse : ¬ (GridOverlap.sample index).box.Separated (targetBox index) →
      let point := Box.overlapPoint (GridOverlap.sample index).box (targetBox index)
      ¬ Contains quarter (Quadrant.rotate quarter
        (⟨(GridOverlap.sample index).tag.point.re, (GridOverlap.sample index).tag.point.im⟩ : Point Rational)) →
      Contains quarter (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)) →
      Mesh.meetsCover (GridOverlap.sample index).box circleCover = true) :
    -capMeshOverlapPayment tagged observation circleCover margin index ≤
        capMeshOverlapDifference tagged observation index ∧
      capMeshOverlapDifference tagged observation index ≤
        capMeshOverlapPayment tagged observation circleCover margin index :=
  capMesh_overlap_paid tagged observation circleCover nonnegative fine index forward reverse

example {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (capReading quarter))
    (index : Index observation tagged.reading.grid.productPartition) :
    let cell := Cell.build quarter (meshGridIndex tagged observation index)
    (tagged.reading.capCell cell).upper - (tagged.reading.capCell cell).lower ≤
      (tagged.reading.childPayment cell.index + tagged.reading.meshRadius) +
        (if ChordCrossing cell.index then 4 else 0) :=
  capMesh_grid_oscillation_paid tagged observation index

example {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (capReading quarter))
    (index : Index observation tagged.reading.grid.productPartition)
    (crossing : BoxChordCrossing (GridOverlap.sample index).box) :
    Mesh.meetsCover (GridOverlap.sample index).box tagged.reading.chordCover = true :=
  tagged.reading.sample_meets_chordCover observation index.1 crossing

/-- The unit box meets every actual observation leaf, independent of its source. -/
theorem unit_cover {quarter : Quadrant} {mesh : Mesh Box.unit}
    (observation : Mesh.Observation mesh (capReading quarter))
    (index : Fin observation.samples.length) :
    Mesh.meetsCover (observation.samples.get index).box [Box.unit] = true := by
  let box := (observation.samples.get index).box
  have inside := sample_refines_unit observation index
  have overlap : ¬ box.Separated Box.unit := by
    intro separated
    rcases separated with left | right | lower | upper
    · exact (not_lt_of_ge (inside.1.trans box.x_valid)) left
    · exact (not_lt_of_ge (box.x_valid.trans inside.2.1)) right
    · exact (not_lt_of_ge (inside.2.2.1.trans box.y_valid)) lower
    · exact (not_lt_of_ge (box.y_valid.trans inside.2.2.2)) upper
  change (!(decide (box.Separated Box.unit)) || false) = true
  rw [decide_eq_false overlap]
  rfl

example {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (capReading quarter))
    {margin : Rational} (nonnegative : 0 ≤ margin) (fine : mesh.Fine (margin ^ 2))
    (index : Index observation tagged.reading.grid.productPartition) :
    -capMeshOverlapPayment tagged observation [Box.unit] margin index ≤
        capMeshOverlapDifference tagged observation index ∧
      capMeshOverlapDifference tagged observation index ≤
        capMeshOverlapPayment tagged observation [Box.unit] margin index := by
  apply capMesh_overlap_paid tagged observation [Box.unit] nonnegative fine index
  · intro _ _ _ _
    exact unit_cover observation index.1
  · intro _ _ _ _
    exact unit_cover observation index.1

end TestPurelib.Geometry.PhysicalGridCapMeshComparison
