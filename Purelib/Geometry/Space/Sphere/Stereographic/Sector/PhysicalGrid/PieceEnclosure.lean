module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.Enclosure
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap

import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Original physical triangle and cap sources

The two sources restrict the original signed sector reading at the same rotated
rational point. Their closed chord belongs to both pieces.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Integration.Box.Cell (BoxIntegrationCell boxIntegralBound)

/-- The original square meets the axis chord according to its endpoint sums. -/
@[expose] def ChordCrossing {n : Nat} (index : Grid.Index n) : Prop :=
  Grid.lower index.1 + Grid.lower index.2 ≤ 1 ∧
    1 ≤ Grid.upper index.1 + Grid.upper index.2

/-- Decide the original square's two chord endpoint comparisons. -/
instance chordCrossingDecidable {n : Nat} (index : Grid.Index n) : Decidable (ChordCrossing index) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The signed sector source restricted to the original closed triangle. -/
@[expose] def triangleReading (quarter : Quadrant) (point : Canonical) : Rational :=
  if decide (Triangle.Contains quarter (Quadrant.rotate quarter ⟨point.re, point.im⟩)) then
    signedReading quarter point else 0

/-- The signed sector source restricted to the original closed cap. -/
@[expose] def capReading (quarter : Quadrant) (point : Canonical) : Rational :=
  if decide (Cap.Contains quarter (Quadrant.rotate quarter ⟨point.re, point.im⟩)) then
    signedReading quarter point else 0

/-- The triangle source retains the signed sector's global finite range. -/
theorem triangleReading_range (quarter : Quadrant) (point : Canonical) :
    -4 ≤ triangleReading quarter point ∧ triangleReading quarter point ≤ 0 := by
  unfold triangleReading
  split
  · exact signedReading_range quarter point
  · exact ⟨by decide, le_rfl⟩

/-- The cap source retains the signed sector's global finite range. -/
theorem capReading_range (quarter : Quadrant) (point : Canonical) :
    -4 ≤ capReading quarter point ∧ capReading quarter point ≤ 0 := by
  unfold capReading
  split
  · exact signedReading_range quarter point
  · exact ⟨by decide, le_rfl⟩

/-- A globally valid finite source range on the exact original square. -/
@[expose] def Reading.pieceWideCell {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) (cell : Cell quarter (2 ^ depth)) : BoxIntegrationCell :=
  ⟨reading.squareBox cell.index, -4, 0, by decide⟩

/-- The triangle's actual source belongs to the original square's broad range. -/
theorem Reading.pieceWideCell_triangle {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) (cell : Cell quarter (2 ^ depth)) (point : Canonical) :
    (reading.pieceWideCell cell).lower ≤ triangleReading quarter point ∧
      triangleReading quarter point ≤ (reading.pieceWideCell cell).upper :=
  triangleReading_range quarter point

/-- The cap's actual source belongs to the original square's broad range. -/
theorem Reading.pieceWideCell_cap {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) (cell : Cell quarter (2 ^ depth)) (point : Canonical) :
    (reading.pieceWideCell cell).lower ≤ capReading quarter point ∧
      capReading quarter point ≤ (reading.pieceWideCell cell).upper :=
  capReading_range quarter point

/-- The original square bounds every point's coordinate sum between its endpoint sums. -/
theorem Reading.squareBox_sum {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth)
    (cell : Cell quarter (2 ^ depth)) (point : Canonical)
    (inside : (reading.squareBox cell.index).Contains point) :
    Grid.lower cell.index.1 + Grid.lower cell.index.2 ≤ point.re + point.im ∧
      point.re + point.im ≤ Grid.upper cell.index.1 + Grid.upper cell.index.2 := by
  have inside' := (reading.squareBox_contains cell.index point).mp inside
  exact ⟨Arithmetic.add_le_add_direct inside'.1 inside'.2.2.1,
    Arithmetic.add_le_add_direct inside'.2.1 inside'.2.2.2⟩

/-- On the triangle side, the triangle mask equals the original sector source. -/
theorem triangleReading_of_side (quarter : Quadrant) (point : Canonical)
    (side : point.re + point.im ≤ 1) : triangleReading quarter point = signedReading quarter point := by
  let rotated := Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)
  by_cases sector : Contains quarter rotated
  · have triangle : Triangle.Contains quarter rotated := by
      refine ⟨sector, ?_⟩
      change (Quadrant.unrotate quarter (Quadrant.rotate quarter
        (⟨point.re, point.im⟩ : Point Rational))).x +
          (Quadrant.unrotate quarter (Quadrant.rotate quarter
        (⟨point.re, point.im⟩ : Point Rational))).y ≤ 1
      rw [Quadrant.unrotate_rotate]
      exact side
    unfold triangleReading
    exact ite_eq_left (decide_eq_true triangle)
  · have zero : signedReading quarter point = 0 := by
      unfold signedReading
      exact ite_eq_right (fun selected => sector (of_decide_eq_true selected))
    unfold triangleReading
    rw [zero]
    split <;> rfl

/-- Beyond the chord, the cap mask equals the original sector source. -/
theorem capReading_of_side (quarter : Quadrant) (point : Canonical)
    (side : 1 ≤ point.re + point.im) : capReading quarter point = signedReading quarter point := by
  let rotated := Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)
  by_cases sector : Contains quarter rotated
  · have cap : Cap.Contains quarter rotated := by
      refine ⟨sector, ?_⟩
      change 1 ≤ (Quadrant.unrotate quarter (Quadrant.rotate quarter
        (⟨point.re, point.im⟩ : Point Rational))).x +
          (Quadrant.unrotate quarter (Quadrant.rotate quarter
        (⟨point.re, point.im⟩ : Point Rational))).y
      rw [Quadrant.unrotate_rotate]
      exact side
    unfold capReading
    exact ite_eq_left (decide_eq_true cap)
  · have zero : signedReading quarter point = 0 := by
      unfold signedReading
      exact ite_eq_right (fun selected => sector (of_decide_eq_true selected))
    unfold capReading
    rw [zero]
    split <;> rfl

/-- Strictly beyond the chord the original triangle mask vanishes. -/
theorem triangleReading_of_above (quarter : Quadrant) (point : Canonical)
    (side : 1 < point.re + point.im) : triangleReading quarter point = 0 := by
  have outside : ¬ Triangle.Contains quarter (Quadrant.rotate quarter ⟨point.re, point.im⟩) := by
    intro inside
    have bound := inside.2
    rw [Quadrant.unrotate_rotate] at bound
    exact (not_le_of_gt side) bound
  unfold triangleReading
  rw [decide_eq_false outside]
  rfl

/-- Strictly before the chord the original cap mask vanishes. -/
theorem capReading_of_below (quarter : Quadrant) (point : Canonical)
    (side : point.re + point.im < 1) : capReading quarter point = 0 := by
  have outside : ¬ Cap.Contains quarter (Quadrant.rotate quarter ⟨point.re, point.im⟩) := by
    intro inside
    have bound := inside.2
    rw [Quadrant.unrotate_rotate] at bound
    exact (not_le_of_gt side) bound
  unfold capReading
  rw [decide_eq_false outside]
  rfl

/-- The zero source range on the same original square. -/
@[expose] def Reading.pieceZeroCell {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) (cell : Cell quarter (2 ^ depth)) : BoxIntegrationCell :=
  ⟨reading.squareBox cell.index, 0, 0, le_rfl⟩

/-- Triangle source ranges reuse the sector away from the chord and retain broad crossing bounds. -/
@[expose] def Reading.triangleCell {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) (cell : Cell quarter (2 ^ depth)) : BoxIntegrationCell :=
  if Grid.upper cell.index.1 + Grid.upper cell.index.2 < 1 then reading.boxCell cell
  else if 1 < Grid.lower cell.index.1 + Grid.lower cell.index.2 then reading.pieceZeroCell cell
  else reading.pieceWideCell cell

/-- Cap source ranges reuse the sector away from the chord and retain broad crossing bounds. -/
@[expose] def Reading.capCell {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) (cell : Cell quarter (2 ^ depth)) : BoxIntegrationCell :=
  if Grid.upper cell.index.1 + Grid.upper cell.index.2 < 1 then reading.pieceZeroCell cell
  else if 1 < Grid.lower cell.index.1 + Grid.lower cell.index.2 then reading.boxCell cell
  else reading.pieceWideCell cell

/-- The triangle source range retains the exact original square box. -/
theorem Reading.triangleCell_box {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) (cell : Cell quarter (2 ^ depth)) :
    (reading.triangleCell cell).box = reading.squareBox cell.index := by
  unfold Reading.triangleCell
  split
  · exact reading.boxCell_box cell
  · split <;> rfl

/-- The cap source range retains the exact original square box. -/
theorem Reading.capCell_box {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) (cell : Cell quarter (2 ^ depth)) :
    (reading.capCell cell).box = reading.squareBox cell.index := by
  unfold Reading.capCell
  split
  · rfl
  · split
    · exact reading.boxCell_box cell
    · rfl

/-- The triangle cell contains the actual source at every rational point in its original square. -/
theorem Reading.triangleCell_source {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) (cell : Cell quarter (2 ^ depth)) (point : Canonical)
    (inside : (reading.squareBox cell.index).Contains point) :
    (reading.triangleCell cell).lower ≤ triangleReading quarter point ∧
      triangleReading quarter point ≤ (reading.triangleCell cell).upper := by
  have bounds := reading.squareBox_sum cell point inside
  unfold Reading.triangleCell
  split
  next below =>
    have side := bounds.2.trans_lt below
    rw [triangleReading_of_side quarter point side.le]
    exact reading.boxCell_source cell point inside
  next notBelow =>
    split
    next above =>
      have side := above.trans_le bounds.1
      rw [triangleReading_of_above quarter point side]
      exact ⟨le_rfl, le_rfl⟩
    next notAbove => exact triangleReading_range quarter point

/-- The cap cell contains the actual source at every rational point in its original square. -/
theorem Reading.capCell_source {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) (cell : Cell quarter (2 ^ depth)) (point : Canonical)
    (inside : (reading.squareBox cell.index).Contains point) :
    (reading.capCell cell).lower ≤ capReading quarter point ∧
      capReading quarter point ≤ (reading.capCell cell).upper := by
  have bounds := reading.squareBox_sum cell point inside
  unfold Reading.capCell
  split
  next below =>
    have side := bounds.2.trans_lt below
    rw [capReading_of_below quarter point side]
    exact ⟨le_rfl, le_rfl⟩
  next notBelow =>
    split
    next above =>
      have side := above.trans_le bounds.1
      rw [capReading_of_side quarter point side.le]
      exact reading.boxCell_source cell point inside
    next notAbove => exact capReading_range quarter point

/-- The triangle enclosure retains the supplied reading's ordered original cells. -/
@[expose] def Reading.triangleCells {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) : List BoxIntegrationCell := reading.cells.map reading.triangleCell

/-- The cap enclosure retains the supplied reading's ordered original cells. -/
@[expose] def Reading.capCells {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) : List BoxIntegrationCell := reading.cells.map reading.capCell

/-- The finite triangle bound sums the original ordered source-cell ranges. -/
@[expose] def Reading.triangleBound {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) := boxIntegralBound reading.triangleCells

/-- The finite cap bound sums the original ordered source-cell ranges. -/
@[expose] def Reading.capBound {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) := boxIntegralBound reading.capCells

/-- Every original square containing a point of the chord satisfies the inclusive crossing test. -/
theorem Reading.chordCrossing_of_point {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) (cell : Cell quarter (2 ^ depth)) (point : Canonical)
    (inside : (reading.squareBox cell.index).Contains point) (chord : point.re + point.im = 1) :
    ChordCrossing cell.index := by
  have bounds := reading.squareBox_sum cell point inside
  exact ⟨bounds.1.trans (le_of_eq chord), (le_of_eq chord.symm).trans bounds.2⟩

/-- Each inclusive endpoint crossing has a rational point in the original square on the chord.

The witness uses an original square corner coordinate and the complementary
coordinate on the chord, with both endpoint equalities retained. -/
theorem Reading.chordCrossing_point {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) (cell : Cell quarter (2 ^ depth))
    (crossing : ChordCrossing cell.index) :
    ∃ point : Canonical, (reading.squareBox cell.index).Contains point ∧ point.re + point.im = 1 := by
  let a := Grid.lower cell.index.1
  let b := Grid.upper cell.index.1
  let c := Grid.lower cell.index.2
  let d := Grid.upper cell.index.2
  have low : a + c ≤ 1 := crossing.1
  have high : 1 ≤ b + d := crossing.2
  have xvalid : a ≤ b := (reading.squareBox cell.index).x_valid
  have yvalid : c ≤ d := (reading.squareBox cell.index).y_valid
  by_cases side : b + c ≤ 1
  · have lower : c ≤ 1 - b := by
      have bound := Arithmetic.add_le_add_right_direct side (-b)
      calc
        c = (b + c) + -b := by ring1
        _ ≤ 1 + -b := bound
        _ = 1 - b := by ring1
    have upper : 1 - b ≤ d := by
      have bound := Arithmetic.add_le_add_right_direct high (-b)
      calc
        1 - b = 1 + -b := by ring1
        _ ≤ (b + d) + -b := bound
        _ = d := by ring1
    refine ⟨⟨b, 1 - b⟩, ⟨xvalid, le_rfl, lower, upper⟩, ?_⟩
    dsimp
    ring1
  · have lower : a ≤ 1 - c := by
      have bound := Arithmetic.add_le_add_right_direct low (-c)
      calc
        a = (a + c) + -c := by ring1
        _ ≤ 1 + -c := bound
        _ = 1 - c := by ring1
    have upper : 1 - c ≤ b := by
      have reverse : 1 ≤ b + c :=
        (Arithmetic.lt_of_not_ge_direct side).le
      have bound := Arithmetic.add_le_add_right_direct reverse (-c)
      calc
        1 - c = 1 + -c := by ring1
        _ ≤ (b + c) + -c := bound
        _ = b := by ring1
    refine ⟨⟨1 - c, c⟩, ⟨lower, upper, le_rfl, yvalid⟩, ?_⟩
    dsimp
    ring1

/-- Chord-crossing triangle cells retain the broad finite range on the original square. -/
theorem Reading.triangleCell_crossing {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) (cell : Cell quarter (2 ^ depth))
    (crossing : ChordCrossing cell.index) : reading.triangleCell cell = reading.pieceWideCell cell := by
  unfold Reading.triangleCell
  rw [ite_eq_right (not_lt_of_ge crossing.2), ite_eq_right (not_lt_of_ge crossing.1)]

/-- Chord-crossing cap cells retain the broad finite range on the original square. -/
theorem Reading.capCell_crossing {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) (cell : Cell quarter (2 ^ depth))
    (crossing : ChordCrossing cell.index) : reading.capCell cell = reading.pieceWideCell cell := by
  unfold Reading.capCell
  rw [ite_eq_right (not_lt_of_ge crossing.2), ite_eq_right (not_lt_of_ge crossing.1)]

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid
