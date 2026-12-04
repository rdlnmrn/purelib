module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.PieceComparison
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.TaggedMeshComparison

/-!
# Cap sources on original mesh overlaps

The closed chord test is applied to the original mesh leaf and grid square.
These local laws retain the two input owners and make no global cover claim.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.GridOverlap

/-- The closed box has endpoint sums on both sides of the chord. -/
@[expose] def BoxChordCrossing (box : Box) : Prop :=
  box.xLower + box.yLower ≤ 1 ∧ 1 ≤ box.xUpper + box.yUpper

/-- Two points in a box either meet its closed chord exception or use the same cap branch.

On the lower side both original cap readings vanish. On the upper side both
are the original signed sector readings. Equality at the chord is retained in
the exception, including for a collapsed box.
-/
theorem capReading_box_classification (quarter : Quadrant) (box : Box)
    (first last : Canonical) (firstInside : box.Contains first) (lastInside : box.Contains last) :
    BoxChordCrossing box ∨
      (capReading quarter first = 0 ∧ capReading quarter last = 0) ∨
      (capReading quarter first = signedReading quarter first ∧
        capReading quarter last = signedReading quarter last) := by
  have firstBounds : box.xLower + box.yLower ≤ first.re + first.im ∧
      first.re + first.im ≤ box.xUpper + box.yUpper :=
    ⟨Arithmetic.add_le_add_direct firstInside.1 firstInside.2.2.1,
      Arithmetic.add_le_add_direct firstInside.2.1 firstInside.2.2.2⟩
  have lastBounds : box.xLower + box.yLower ≤ last.re + last.im ∧
      last.re + last.im ≤ box.xUpper + box.yUpper :=
    ⟨Arithmetic.add_le_add_direct lastInside.1 lastInside.2.2.1,
      Arithmetic.add_le_add_direct lastInside.2.1 lastInside.2.2.2⟩
  by_cases below : box.xUpper + box.yUpper < 1
  · exact Or.inr (Or.inl ⟨capReading_of_below quarter first (firstBounds.2.trans_lt below),
      capReading_of_below quarter last (lastBounds.2.trans_lt below)⟩)
  · by_cases above : 1 < box.xLower + box.yLower
    · exact Or.inr (Or.inr ⟨capReading_of_side quarter first (above.le.trans firstBounds.1),
        capReading_of_side quarter last (above.le.trans lastBounds.1)⟩)
    · exact Or.inl ⟨le_of_not_gt above, le_of_not_gt below⟩

/-- The original square's closed chord test is exactly its retained chord occurrence. -/
theorem squareBox_chord_iff {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth)
    (index : Grid.Index (2 ^ depth)) :
    BoxChordCrossing (reading.squareBox index) ↔ index ∈ Grid.chordSquares (2 ^ depth) := by
  exact (Grid.chordCrossing_iff_endpoints reading.grid.positive index).symm.trans
    (Grid.mem_chordSquares index).symm

/-- The actual nonseparated mesh occurrence supplies a cap enclosure and two chord classifications.

The first classification concerns the original sample tag and overlap point in
its leaf; the second concerns that overlap point and the original lower-corner
piece tag in the indexed grid square. Both points in the grid square are bounded
by the original cap cell. No positive-content assumption is used.
-/
theorem mesh_overlap_cap_classification {quarter : Quadrant} {depth : Nat}
    (tagged : Tagged quarter depth) {mesh : Mesh Box.unit}
    (observation : Mesh.Observation mesh (capReading quarter))
    (index : Index observation tagged.reading.grid.productPartition)
    (overlap : ¬ (GridOverlap.sample index).box.Separated (targetBox index)) :
    let point := Box.overlapPoint (GridOverlap.sample index).box (targetBox index)
    let cell := Cell.build quarter (meshGridIndex tagged observation index)
    (BoxChordCrossing (GridOverlap.sample index).box ∨
      (capReading quarter (GridOverlap.sample index).tag.point = 0 ∧ capReading quarter point = 0) ∨
      (capReading quarter (GridOverlap.sample index).tag.point =
          signedReading quarter (GridOverlap.sample index).tag.point ∧
        capReading quarter point = signedReading quarter point)) ∧
    ((meshGridIndex tagged observation index ∈ Grid.chordSquares (2 ^ depth)) ∨
      (capReading quarter point = 0 ∧ capReading quarter (tagged.reading.pieceTag cell) = 0) ∨
      (capReading quarter point = signedReading quarter point ∧
        capReading quarter (tagged.reading.pieceTag cell) = signedReading quarter (tagged.reading.pieceTag cell))) ∧
    (tagged.reading.capCell cell).lower ≤ capReading quarter point ∧
      capReading quarter point ≤ (tagged.reading.capCell cell).upper ∧
      (tagged.reading.capCell cell).lower ≤ capReading quarter (tagged.reading.pieceTag cell) ∧
      capReading quarter (tagged.reading.pieceTag cell) ≤ (tagged.reading.capCell cell).upper := by
  let point := Box.overlapPoint (GridOverlap.sample index).box (targetBox index)
  let cell := Cell.build quarter (meshGridIndex tagged observation index)
  have inside := mesh_overlap_inside tagged observation index overlap
  have gridInside : (tagged.reading.squareBox cell.index).Contains point :=
    (tagged.reading.squareBox_contains cell.index point).mpr inside.2
  have tagInside : (tagged.reading.squareBox cell.index).Contains (tagged.reading.pieceTag cell) := by
    rw [tagged.reading.pieceTag_eq]
    exact (tagged.reading.squareBox_contains cell.index _).mpr
      (corner_contains tagged.reading.grid.positive cell.index)
  have leaf := capReading_box_classification quarter (GridOverlap.sample index).box
    (GridOverlap.sample index).tag.point point
    (GridOverlap.sample index).tag.inside inside.1
  have grid := capReading_box_classification quarter (tagged.reading.squareBox cell.index)
    point (tagged.reading.pieceTag cell) gridInside tagInside
  have classified := grid.elim (fun crossing => Or.inl ((squareBox_chord_iff tagged.reading cell.index).mp crossing))
    (fun same => Or.inr same)
  have pointBound := tagged.reading.capCell_source cell point gridInside
  have tagBound := tagged.reading.capCell_tag cell
  exact ⟨leaf, classified, pointBound.1, pointBound.2, tagBound.1, tagBound.2⟩

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

end
