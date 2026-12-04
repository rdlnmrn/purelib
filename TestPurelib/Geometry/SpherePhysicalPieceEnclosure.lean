module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.PieceEnclosure
meta import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.PieceEnclosure
meta import Purelib.Data.Rat.Fraction

/-! Ordinary-import consumers of original physical piece source ranges. -/

namespace TestPurelib.Geometry.SpherePhysicalPieceEnclosure

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector

/-- Both closed-piece sources have a finite range on every original square. -/
example {quarter : Quadrant} {depth : Nat} (reading : PhysicalGrid.Reading quarter depth)
    (cell : PhysicalGrid.Cell quarter (2 ^ depth)) (point : Canonical) :
    (reading.pieceWideCell cell).lower ≤ PhysicalGrid.triangleReading quarter point ∧
      PhysicalGrid.triangleReading quarter point ≤ (reading.pieceWideCell cell).upper ∧
      (reading.pieceWideCell cell).lower ≤ PhysicalGrid.capReading quarter point ∧
      PhysicalGrid.capReading quarter point ≤ (reading.pieceWideCell cell).upper :=
  ⟨(reading.pieceWideCell_triangle cell point).1, (reading.pieceWideCell_triangle cell point).2,
    (reading.pieceWideCell_cap cell point).1, (reading.pieceWideCell_cap cell point).2⟩

/-- Both source cells enclose every rational point in the supplied original square. -/
example {quarter : Quadrant} {depth : Nat} (reading : PhysicalGrid.Reading quarter depth)
    (cell : PhysicalGrid.Cell quarter (2 ^ depth)) (point : Canonical)
    (inside : (reading.squareBox cell.index).Contains point) :
    (reading.triangleCell cell).lower ≤ PhysicalGrid.triangleReading quarter point ∧
      PhysicalGrid.triangleReading quarter point ≤ (reading.triangleCell cell).upper ∧
      (reading.capCell cell).lower ≤ PhysicalGrid.capReading quarter point ∧
      PhysicalGrid.capReading quarter point ≤ (reading.capCell cell).upper :=
  ⟨(reading.triangleCell_source cell point inside).1, (reading.triangleCell_source cell point inside).2,
    (reading.capCell_source cell point inside).1, (reading.capCell_source cell point inside).2⟩

/-- The shared chord is included in both masked sources, in every quadrant. -/
example (quarter : Quadrant) (point : Canonical) (chord : point.re + point.im = 1) :
    PhysicalGrid.triangleReading quarter point = PhysicalGrid.signedReading quarter point ∧
      PhysicalGrid.capReading quarter point = PhysicalGrid.signedReading quarter point :=
  ⟨PhysicalGrid.triangleReading_of_side quarter point (le_of_eq chord),
    PhysicalGrid.capReading_of_side quarter point (le_of_eq chord.symm)⟩

/-- The depth-two endpoint test includes corner tangencies and excludes strict sides. -/
example : ¬ PhysicalGrid.ChordCrossing ((0, 0) : Grid.Index 4) ∧
    PhysicalGrid.ChordCrossing ((0, 3) : Grid.Index 4) ∧
    ¬ PhysicalGrid.ChordCrossing ((3, 3) : Grid.Index 4) := by decide

/-- Each crossing test constructs an actual original-square chord point. -/
example {quarter : Quadrant} {depth : Nat} (reading : PhysicalGrid.Reading quarter depth)
    (cell : PhysicalGrid.Cell quarter (2 ^ depth)) (crossing : PhysicalGrid.ChordCrossing cell.index) :
    ∃ point : Canonical, (reading.squareBox cell.index).Contains point ∧ point.re + point.im = 1 :=
  reading.chordCrossing_point cell crossing

/-- A point box of zero content still consumes both source-valid bounds at its point. -/
example {quarter : Quadrant} {depth : Nat} (reading : PhysicalGrid.Reading quarter depth)
    (cell : PhysicalGrid.Cell quarter (2 ^ depth)) (point : Canonical)
    (inside : (reading.squareBox cell.index).Contains point) :
    let collapsed : Purelib.Geometry.Rational.Box :=
      ⟨point.re, point.re, point.im, point.im, le_rfl, le_rfl⟩
    collapsed.Contains point ∧
      (reading.triangleCell cell).lower ≤ PhysicalGrid.triangleReading quarter point ∧
      PhysicalGrid.capReading quarter point ≤ (reading.capCell cell).upper :=
  ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, (reading.triangleCell_source cell point inside).1,
    (reading.capCell_source cell point inside).2⟩

/-- The original axis endpoint belongs to both closed masks in every quadrant. -/
example (quarter : Quadrant) :
    PhysicalGrid.triangleReading quarter ⟨1, 0⟩ = PhysicalGrid.signedReading quarter ⟨1, 0⟩ ∧
      PhysicalGrid.capReading quarter ⟨1, 0⟩ = PhysicalGrid.signedReading quarter ⟨1, 0⟩ := by
  constructor
  · apply PhysicalGrid.triangleReading_of_side
    decide
  · apply PhysicalGrid.capReading_of_side
    decide

/-- A concrete original grid supplies strict-side and chord-corner cells. -/
private def exampleReading : PhysicalGrid.Reading 0 2 := PhysicalGrid.Reading.build 0 2

/-- info: (true, true, true, true, true, true, true, true) -/
#guard_msgs in
#eval ((exampleReading.triangleCell (PhysicalGrid.Cell.build 0 (0, 0))).lower == (-504 : Rational),
  (exampleReading.capCell (PhysicalGrid.Cell.build 0 (0, 0))).lower == (0 : Rational),
  (exampleReading.triangleCell (PhysicalGrid.Cell.build 0 (3, 3))).upper == (0 : Rational),
  (exampleReading.capCell (PhysicalGrid.Cell.build 0 (3, 3))).upper == (500 : Rational),
  (exampleReading.triangleCell (PhysicalGrid.Cell.build 0 (0, 3))).lower == (-4 : Rational),
  (exampleReading.capCell (PhysicalGrid.Cell.build 0 (0, 3))).lower == (-4 : Rational),
  decide (((3, 2) : Grid.Index 4) ∈ exampleReading.grid.circleCells),
  (exampleReading.capCell (PhysicalGrid.Cell.build 0 (3, 2))).lower == (-4 : Rational))

end TestPurelib.Geometry.SpherePhysicalPieceEnclosure
