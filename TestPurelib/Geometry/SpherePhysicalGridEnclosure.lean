module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.Enclosure
meta import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.Enclosure
meta import Purelib.Data.Rat.Fraction

/-! Ordinary-import clients of source-valid original physical grid enclosures. -/

namespace TestPurelib.Geometry.SpherePhysicalGridEnclosure

open Purelib.Data.Rat.Fraction
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector

/-- The supplied reading's cell encloses every rational point in its original square. -/
example {quarter : Quadrant} {depth : Nat} (reading : PhysicalGrid.Reading quarter depth)
    (cell : PhysicalGrid.Cell quarter (2 ^ depth)) (point : Canonical)
    (inside : (reading.squareBox cell.index).Contains point) :
    (reading.boxCell cell).lower ≤ PhysicalGrid.signedReading quarter point ∧
      PhysicalGrid.signedReading quarter point ≤ (reading.boxCell cell).upper :=
  reading.boxCell_source cell point inside

/-- Common children retain compatible source ranges from two original grids. -/
example {quarter : Quadrant} {leftDepth rightDepth : Nat}
    (left : PhysicalGrid.Reading quarter leftDepth) (right : PhysicalGrid.Reading quarter rightDepth)
    (entry : Purelib.Integration.Box.Common.Entry (Grid.productPartition (2 ^ leftDepth))
      (Grid.productPartition (2 ^ rightDepth))) :
    let leftCell := PhysicalGrid.Cell.build quarter (Grid.leftIndex left.grid.positive entry)
    let rightCell := PhysicalGrid.Cell.build quarter (Grid.rightIndex right.grid.positive entry)
    (left.boxCell leftCell).lower ≤ (right.boxCell rightCell).upper ∧
      (right.boxCell rightCell).lower ≤ (left.boxCell leftCell).upper :=
  left.commonCell_ranges right entry

/-- Independently retained grids enclose a common finite source range. -/
example {quarter : Quadrant} {leftDepth rightDepth : Nat}
    (left : PhysicalGrid.Reading quarter leftDepth) (right : PhysicalGrid.Reading quarter rightDepth) :
    left.boxBound.lower ≤ right.boxBound.upper ∧ right.boxBound.lower ≤ left.boxBound.upper :=
  left.boxBounds_overlap right

/-- The finite aggregate retains the exact supplied reading value. -/
example {quarter : Quadrant} {depth : Nat} (reading : PhysicalGrid.Reading quarter depth) :
    reading.boxBound.Contains reading.value := reading.value_mem_boxBound

/-- Depth two includes both a circle candidate and a distinct non-circle square. -/
private def exampleReading : PhysicalGrid.Reading 0 2 := PhysicalGrid.Reading.build 0 2

/-- info: (true, true, true, true, true, true) -/
#guard_msgs in
#eval (decide (((3, 1) : Grid.Index 4) ∈ exampleReading.grid.circleCells),
  decide (((0, 0) : Grid.Index 4) ∉ exampleReading.grid.circleCells),
  (exampleReading.boxCell (PhysicalGrid.Cell.build 0 (3, 1))).lower == (-4 : Rational),
  (exampleReading.boxCell (PhysicalGrid.Cell.build 0 (3, 1))).upper == (0 : Rational),
  (exampleReading.boxCell (PhysicalGrid.Cell.build 0 (0, 0))).lower == (-504 : Rational),
  (exampleReading.boxCell (PhysicalGrid.Cell.build 0 (0, 0))).upper == (496 : Rational))

/-- The original circle-area payment and dyadic bound apply to any supplied reading. -/
example {quarter : Quadrant} {depth : Nat} (reading : PhysicalGrid.Reading quarter depth) :
    reading.boxBound.width ≤ 4000 * (1 / ((2 ^ depth : Nat) : Rational)) + 4 * reading.grid.circleArea ∧
      reading.boxBound.width ≤ 4016 / ((2 ^ depth : Nat) : Rational) :=
  ⟨reading.boxBound_width_area_le, reading.boxBound_width_le⟩

/-- Every positive request constructs a finite enclosure beyond the supplied floor. -/
example (quarter : Quadrant) (request : Rational) (positive : 0 < request) (floor : Nat)
    (supplied : Option ((depth : Nat) × PhysicalGrid.Reading quarter depth)) :
    let prepared := PhysicalGrid.requestedEnclosure quarter request positive floor supplied
    floor ≤ prepared.depth ∧ prepared.reading.boxBound.width < request :=
  ⟨(PhysicalGrid.requestedEnclosure quarter request positive floor supplied).floor_le,
    (PhysicalGrid.requestedEnclosure quarter request positive floor supplied).width_lt⟩

/-- An already-paid original reading is retained as the exact dependent pair. -/
example {quarter : Quadrant} {request : Rational} (positive : 0 < request) {floor depth : Nat}
    (reading : PhysicalGrid.Reading quarter depth) (floorLe : floor ≤ depth)
    (width : reading.boxBound.width < request) :
    (PhysicalGrid.requestedEnclosure quarter request positive floor (some ⟨depth, reading⟩)).saved =
      ⟨depth, reading⟩ := PhysicalGrid.requestedEnclosure_saved positive reading floorLe width

/-- A concrete positive request paid by the retained nonzero-depth reading. -/
private theorem exampleRequestPositive : (0 : Rational) < 2016 := by
  rw [show (2016 : Rational) = Cast.fromInt 2016 from
    Cast.natCast_eq_fromInt 2016]
  decide

/-- The original dyadic bound proves the concrete reading pays that request. -/
private theorem exampleWidth : exampleReading.boxBound.width < 2016 := by
  apply exampleReading.boxBound_width_le.trans_lt
  change (4016 : Rational) / 4 < 2016
  rw [show (4016 : Rational) = Cast.fromInt 4016 from
    Cast.natCast_eq_fromInt 4016,
    show (2016 : Rational) = Cast.fromInt 2016 from
      Cast.natCast_eq_fromInt 2016]
  decide

/-- The supplied depth-two reading is retained rather than constructed anew. -/
example : (PhysicalGrid.requestedEnclosure 0 2016 exampleRequestPositive 1
    (some ⟨2, exampleReading⟩)).saved = ⟨2, exampleReading⟩ :=
  PhysicalGrid.requestedEnclosure_saved exampleRequestPositive exampleReading (by decide) exampleWidth

/-- A supplied original remains available even if the requested floor exceeds its depth. -/
example : (PhysicalGrid.requestedEnclosure 0 2016 exampleRequestPositive 3
    (some ⟨2, exampleReading⟩)).supplied = some ⟨2, exampleReading⟩ :=
  PhysicalGrid.requestedEnclosure_supplied 0 2016 exampleRequestPositive 3 (some ⟨2, exampleReading⟩)

end TestPurelib.Geometry.SpherePhysicalGridEnclosure
