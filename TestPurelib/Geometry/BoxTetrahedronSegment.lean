module

import Purelib.Geometry.Space.Box.Partition.Segment
import Purelib.Geometry.Space.Box.Partition.Tetrahedra.Triangle
meta import Purelib.Geometry.Space.Box.Partition.Segment
meta import Purelib.Geometry.Space.Box.Partition.Tetrahedra.Triangle
meta import Purelib.Data.Rat.Fraction
meta import Purelib.Data.Rat.Fraction.Field

/-! # Exact tetrahedron clips and the original order along a rational segment -/

namespace TestPurelib.Geometry.BoxTetrahedronSegment

open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)

/-- The unit domain used for all three original spatial coordinates and clocks. -/
private def unitInterval : Interval := ⟨0, 1, by decide⟩

/-- The proper unit cube. -/
private def cube : Box := ⟨fun _ => ⟨0, 1, by decide⟩⟩

/-- The first endpoint lies on the upper face with the first coordinate one. -/
private def first (axis : Fin 3) : Rational := if axis.val = 1 then 0 else 1

/-- The second endpoint lies on the upper face with the second coordinate one. -/
private def last (axis : Fin 3) : Rational := if axis.val = 0 then 0 else 1

/-- Read the exact retained interval endpoints of the original tetrahedron's clip. -/
private def ends (cell : Fin 6) : Option (Rational × Rational) :=
  match cube.clipTetrahedron cell first last unitInterval with
  | .empty _ => none
  | .bounded interval _ => some (interval.lower, interval.upper)

#guard ends 0 == some (1 / 2, 1)
#guard ends 1 == some (1, 1)
#guard ends 2 == some (0, 1 / 2)
#guard ends 3 == some (0, 0)
#guard ends 4 == none
#guard ends 5 == none

/-- The segment joins two certified cube points through its two actual tetrahedral pieces. -/
private def split : Box.Partition.SegmentSplit (.leaf cube) first last unitInterval :=
  Box.Partition.splitSegment (.leaf cube) (by
    change ∀ _axis : Fin 3, (0 : Rational) < 1
    decide +kernel) first last (by
    change ∀ axis : Fin 3, 0 ≤ first axis ∧ first axis ≤ 1
    decide +kernel) (by
    change ∀ axis : Fin 3, 0 ≤ last axis ∧ last axis ≤ 1
    decide +kernel) unitInterval (by decide +kernel) (by decide +kernel)

/-- The finite split retains the original ordered index and clock endpoints at every piece. -/
private def scheduled : List (Nat × Rational × Rational) :=
  List.ofFn fun index =>
    let piece := split.pieces.get index
    let clock := split.clocks.intervals.get index
    (piece.cell.val, clock.lower, clock.upper)

#guard scheduled == [(2, 0, 1 / 2), (0, 1 / 2, 1)]

open Purelib.Geometry.Space.Box.Partition.Tetrahedra

/-- The proper box admits the original tetrahedron locator at all contained points. -/
private theorem cubeProper : cube.Proper := by
  change ∀ _axis : Fin 3, (0 : Rational) < 1
  decide +kernel

/-- The triangle is contained in the diagonal plane of the original cube subdivision. -/
private def diagonalCorners (corner axis : Fin 3) : Rational :=
  if axis = 2 then
    if corner = 2 then 3 / 4 else 1 / 2
  else if corner = 1 then 1 / 4 else 0

/-- One original partition splits the cube in the middle of its first coordinate. -/
private def halfCube : Box.Partition cube :=
  let cut : Box.Cut cube := ⟨0, 1 / 2, by decide +kernel, by decide +kernel⟩
  .split cut (.leaf cut.below) (.leaf cut.above)

/-- Every original diagonal corner belongs to the original cube. -/
private theorem diagonalInside : ∀ corner, cube.Contains (diagonalCorners corner) := by
  change ∀ corner axis, 0 ≤ diagonalCorners corner axis ∧ diagonalCorners corner axis ≤ 1
  decide +kernel

/-- The same triangle keeps both original occurrences and its exact weight across a barycenter tie. -/
private def diagonalRead : Option (Nat × Nat × Rational × Rational) :=
  let shared := (Box.Partition.leaf cube).common halfCube
  match (shared.inspectTriangle cubeProper cubeProper diagonalCorners diagonalInside).2 with
  | .located firstLocation lastLocation =>
    let weights := fun _ : Fin 3 => (1 / 3 : Rational)
    let first := firstLocation.atWeights cubeProper weights (by decide +kernel) (by decide +kernel)
    let last := lastLocation.atWeights cubeProper weights (by decide +kernel) (by decide +kernel)
    some (firstLocation.cell.val, lastLocation.cell.val, first.val.barycentric.weight 2, last.val.barycentric.weight 2)
  | _ => none

#guard diagonalRead == some (0, 2, 0, 1 / 12)

/-- Move one original corner across the retained first-coordinate cut. -/
private def spanningCorners (corner axis : Fin 3) : Rational :=
  if corner = 1 ∧ axis = 0 then 3 / 4 else diagonalCorners corner axis

/-- The spanning triangle remains in the whole cube. -/
private theorem spanningInside : ∀ corner, cube.Contains (spanningCorners corner) := by
  change ∀ corner axis, 0 ≤ spanningCorners corner axis ∧ spanningCorners corner axis ≤ 1
  decide +kernel

/-- Report the common leaf and the actual corner and coordinate that leave it. -/
private def spanningFailure : Option (Nat × Nat × Nat) :=
  let shared := (Box.Partition.leaf cube).common halfCube
  let inspected := shared.inspectTriangle cubeProper cubeProper spanningCorners spanningInside
  match inspected.2 with
  | .outside corner axis _ => some (inspected.1.val.val, corner.val, axis.val)
  | _ => none

#guard spanningFailure == some (0, 1, 0)

end TestPurelib.Geometry.BoxTetrahedronSegment
