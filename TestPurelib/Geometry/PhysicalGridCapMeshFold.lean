module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.CapMeshFold

/-! Arbitrary original cap observations retain both ordered comparison totals. -/

namespace TestPurelib.Geometry.PhysicalGridCapMeshFold

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.GridOverlap
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

example {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (capReading quarter)) :
    ((indices observation tagged.reading.grid.productPartition).map
      (capMeshOverlapDifference tagged observation)).sum = observation.total - tagged.reading.capTagTotal :=
  capMeshOverlapDifference_sum tagged observation

example {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (capReading quarter))
    (cover : List Box) (margin : Rational) (nonnegative : 0 ≤ margin) (fine : mesh.Fine (margin ^ 2))
    (forward : ∀ index : Index observation tagged.reading.grid.productPartition,
      ¬ (GridOverlap.sample index).box.Separated (targetBox index) →
      let point := Box.overlapPoint (GridOverlap.sample index).box (targetBox index)
      Contains quarter (Quadrant.rotate quarter
        (⟨(GridOverlap.sample index).tag.point.re, (GridOverlap.sample index).tag.point.im⟩ : Point Rational)) →
      ¬ Contains quarter (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)) →
      Mesh.meetsCover (GridOverlap.sample index).box cover = true)
    (reverse : ∀ index : Index observation tagged.reading.grid.productPartition,
      ¬ (GridOverlap.sample index).box.Separated (targetBox index) →
      let point := Box.overlapPoint (GridOverlap.sample index).box (targetBox index)
      ¬ Contains quarter (Quadrant.rotate quarter
        (⟨(GridOverlap.sample index).tag.point.re, (GridOverlap.sample index).tag.point.im⟩ : Point Rational)) →
      Contains quarter (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)) →
      Mesh.meetsCover (GridOverlap.sample index).box cover = true) :
    let payment := ((indices observation tagged.reading.grid.productPartition).map
      (capMeshOverlapPayment tagged observation cover margin)).sum;
    -payment ≤ observation.total - tagged.reading.capTagTotal ∧
      observation.total - tagged.reading.capTagTotal ≤ payment :=
  capMeshObservation_payment_bound tagged observation cover margin nonnegative fine forward reverse

example {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (capReading quarter))
    (cover : List Box) (margin : Rational) (nonnegative : 0 ≤ margin) (fine : mesh.Fine (margin ^ 2))
    (forward : ∀ index : Index observation tagged.reading.grid.productPartition,
      ¬ (GridOverlap.sample index).box.Separated (targetBox index) →
      let point := Box.overlapPoint (GridOverlap.sample index).box (targetBox index)
      Contains quarter (Quadrant.rotate quarter
        (⟨(GridOverlap.sample index).tag.point.re, (GridOverlap.sample index).tag.point.im⟩ : Point Rational)) →
      ¬ Contains quarter (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)) →
      Mesh.meetsCover (GridOverlap.sample index).box cover = true)
    (reverse : ∀ index : Index observation tagged.reading.grid.productPartition,
      ¬ (GridOverlap.sample index).box.Separated (targetBox index) →
      let point := Box.overlapPoint (GridOverlap.sample index).box (targetBox index)
      ¬ Contains quarter (Quadrant.rotate quarter
        (⟨(GridOverlap.sample index).tag.point.re, (GridOverlap.sample index).tag.point.im⟩ : Point Rational)) →
      Contains quarter (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)) →
      Mesh.meetsCover (GridOverlap.sample index).box cover = true) :
    let bound := (2000 * margin + 4 * ((observation.boundarySamples cover).map Mesh.Sample.weight).sum +
        4 * ((observation.boundarySamples tagged.reading.chordCover).map Mesh.Sample.weight).sum) +
      ((4000 * (1 / ((2 ^ depth : Nat) : Rational)) + 4 * tagged.reading.grid.circleArea) +
        4 * Grid.chordArea (2 ^ depth));
    -bound ≤ observation.total - tagged.reading.capTagTotal ∧
      observation.total - tagged.reading.capTagTotal ≤ bound :=
  capMeshObservation_quantitative_bound tagged observation cover margin nonnegative fine forward reverse

example {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (capReading quarter)) :
    ((indices observation tagged.reading.grid.productPartition).map (fun index =>
      content index * ((tagged.reading.capCell (Cell.build quarter (meshGridIndex tagged observation index))).upper -
        (tagged.reading.capCell (Cell.build quarter (meshGridIndex tagged observation index))).lower))).sum ≤
      coordinateSum ((Grid.squares (2 ^ depth)).map (fun index =>
        (tagged.reading.childPayment index + tagged.reading.meshRadius) +
          (if ChordCrossing index then 4 else 0))) * Grid.area (2 ^ depth) :=
  capMeshTargetOscillation_payment_le tagged observation

end TestPurelib.Geometry.PhysicalGridCapMeshFold
