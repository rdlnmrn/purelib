module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.PieceEnclosure
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid.Chord

import Purelib.Data.List.Filter
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Original physical-grid piece readings

The two closed masks use the original reading's ordered cells and lower-corner
tags. Their common chord contributes once more than the original sector.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Quadrant)

/-- The original lower-corner tag, retained through the supplied reading's tag constructor. -/
@[expose] def Reading.pieceTag {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) (cell : Cell quarter (2 ^ depth)) : Canonical :=
  let tag := (reading.tagAt cell.index (corner cell.index)
    (corner_contains reading.grid.positive cell.index)).tag cell.index
  ⟨tag.x, tag.y⟩

/-- The retained tag is the original lower corner of the same cell. -/
theorem Reading.pieceTag_eq {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) (cell : Cell quarter (2 ^ depth)) :
    reading.pieceTag cell = ⟨(corner cell.index).x, (corner cell.index).y⟩ := by
  change (⟨(if cell.index = cell.index then corner cell.index else corner cell.index).x,
    (if cell.index = cell.index then corner cell.index else corner cell.index).y⟩ : Canonical) = _
  rw [ite_eq_left rfl]

/-- The signed contribution at the closed chord, or zero away from it. -/
@[expose] def chordReading (quarter : Quadrant) (point : Canonical) : Rational :=
  if point.re + point.im = 1 then signedReading quarter point else 0

/-- The two closed masks have exactly one extra signed source on their common chord. -/
theorem pieceReading_sum (quarter : Quadrant) (point : Canonical) :
    triangleReading quarter point + capReading quarter point =
      signedReading quarter point + chordReading quarter point := by
  rcases lt_trichotomy (point.re + point.im) 1 with below | equal | above
  · rw [triangleReading_of_side quarter point below.le, capReading_of_below quarter point below]
    unfold chordReading
    rw [ite_eq_right (ne_of_lt below)]
  · rw [triangleReading_of_side quarter point (le_of_eq equal),
      capReading_of_side quarter point (le_of_eq equal.symm)]
    unfold chordReading
    rw [ite_eq_left equal]
  · rw [triangleReading_of_above quarter point above, capReading_of_side quarter point above.le]
    unfold chordReading
    rw [ite_eq_right (ne_of_gt above)]
    ring1

/-- The original triangle tag contributions, in the reading's retained cell order. -/
@[expose] def Reading.triangleTagTotal {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) : Rational :=
  reading.cells.foldr (fun cell total => triangleReading quarter (reading.pieceTag cell) + total) 0 *
    Grid.area (2 ^ depth)

/-- The original cap tag contributions, in the reading's retained cell order. -/
@[expose] def Reading.capTagTotal {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) : Rational :=
  reading.cells.foldr (fun cell total => capReading quarter (reading.pieceTag cell) + total) 0 *
    Grid.area (2 ^ depth)

/-- The signed common-chord contributions, in the reading's retained cell order. -/
@[expose] def Reading.chordTagTotal {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) : Rational :=
  reading.cells.foldr (fun cell total => chordReading quarter (reading.pieceTag cell) + total) 0 *
    Grid.area (2 ^ depth)

/-- Pointwise paired sums give equal weighted folds in the original list order. -/
private theorem pairedFolds {Entry : Type} (entries : List Entry)
    (first second third fourth : Entry → Rational) (weight : Rational)
    (pointwise : ∀ entry, first entry + second entry = third entry + fourth entry) :
    entries.foldr (fun entry total => first entry + total) 0 * weight +
      entries.foldr (fun entry total => second entry + total) 0 * weight =
    entries.foldr (fun entry total => third entry + total) 0 * weight +
      entries.foldr (fun entry total => fourth entry + total) 0 * weight := by
  have unweighted : ∀ values : List Entry,
      values.foldr (fun entry total => first entry + total) 0 +
        values.foldr (fun entry total => second entry + total) 0 =
      values.foldr (fun entry total => third entry + total) 0 +
        values.foldr (fun entry total => fourth entry + total) 0 := by
    intro values
    induction values with
    | nil => rfl
    | cons head tail ih =>
      change (first head + _) + (second head + _) = (third head + _) + (fourth head + _)
      calc
        _ = (first head + second head) +
            (tail.foldr (fun entry total => first entry + total) 0 +
              tail.foldr (fun entry total => second entry + total) 0) := by ring1
        _ = (third head + fourth head) +
            (tail.foldr (fun entry total => third entry + total) 0 +
              tail.foldr (fun entry total => fourth entry + total) 0) := by rw [pointwise, ih]
        _ = _ := by ring1
  calc
    _ = (_ + _) * weight := by ring1
    _ = (_ + _) * weight := congrArg (fun value : Rational => value * weight) (unweighted entries)
    _ = _ := by ring1

/-- The two original masked totals equal the sector value plus their signed chord overlap. -/
theorem Reading.pieceTagTotal_sum {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) :
    reading.triangleTagTotal + reading.capTagTotal = reading.value + reading.chordTagTotal := by
  let first (cell : Cell quarter (2 ^ depth)) := triangleReading quarter (reading.pieceTag cell)
  let second (cell : Cell quarter (2 ^ depth)) := capReading quarter (reading.pieceTag cell)
  let fourth (cell : Cell quarter (2 ^ depth)) := chordReading quarter (reading.pieceTag cell)
  have pointwise (cell : Cell quarter (2 ^ depth)) :
      first cell + second cell = cell.contribution + fourth cell := by
    have tagged : signedReading quarter (reading.pieceTag cell) = cell.contribution := by
      rw [reading.pieceTag_eq, cell.contribution_eq_build]
      rfl
    change triangleReading quarter (reading.pieceTag cell) + capReading quarter (reading.pieceTag cell) = _
    exact (pieceReading_sum quarter (reading.pieceTag cell)).trans
      (congrArg (fun value : Rational => value + fourth cell) tagged)
  have weighted := pairedFolds reading.cells first second Cell.contribution fourth (Grid.area (2 ^ depth)) pointwise
  exact weighted.trans (congrArg (fun value : Rational => value + reading.chordTagTotal) reading.value_eq.symm)

/-- The common-chord source is nonpositive and has the original signed range. -/
theorem chordReading_range (quarter : Quadrant) (point : Canonical) :
    -4 ≤ chordReading quarter point ∧ chordReading quarter point ≤ 0 := by
  unfold chordReading
  split
  · exact signedReading_range quarter point
  · exact ⟨by decide, le_rfl⟩

/-- A nonzero chord tag can occur only on an inclusive original crossing square. -/
theorem Reading.chordReading_zero_of_not_crossing {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) (index : Grid.Index (2 ^ depth))
    (outside : ¬ Grid.ChordCrossing index) :
    chordReading quarter (reading.pieceTag (Cell.build quarter index)) = 0 := by
  rw [reading.pieceTag_eq]
  unfold chordReading
  apply ite_eq_right
  intro chord
  apply outside
  exact Grid.chordCrossing_of_point reading.grid.positive index (corner index)
    (corner_contains reading.grid.positive index) chord

/-- Ordered chord tags are bounded by the count of inclusive crossing squares. -/
private theorem Reading.chord_sum_range {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) (indices : List (Grid.Index (2 ^ depth))) :
    ((indices.filter (fun index => decide (Grid.ChordCrossing index))).length : Rational) * (-4) ≤
      coordinateSum (indices.map (fun index => chordReading quarter (reading.pieceTag (Cell.build quarter index)))) ∧
    coordinateSum (indices.map (fun index =>
      chordReading quarter (reading.pieceTag (Cell.build quarter index)))) ≤ 0 := by
  have castSucc (count : Nat) : ((count + 1 : Nat) : Rational) = (count : Rational) + 1 := by
    rw [Fraction.Cast.natCast_add_direct]
    rfl
  induction indices with
  | nil =>
      change (0 : Rational) * (-4) ≤ 0 ∧ (0 : Rational) ≤ 0
      constructor
      · have zero : (0 : Rational) * (-4) = 0 := by ring1
        rw [zero]
      · exact le_rfl
  | cons index tail ih =>
      cases selected : decide (Grid.ChordCrossing index) with
      | false =>
          have outside : ¬ Grid.ChordCrossing index := of_decide_eq_false selected
          have zero := reading.chordReading_zero_of_not_crossing index outside
          change ((List.filter _ (index :: tail)).length : Rational) * (-4) ≤
            chordReading quarter (reading.pieceTag (Cell.build quarter index)) + _ ∧
            chordReading quarter (reading.pieceTag (Cell.build quarter index)) + _ ≤ 0
          rw [Purelib.Data.List.Filter.filter_cons, selected, zero]
          constructor
          · have identity : (0 : Rational) + coordinateSum (tail.map (fun index =>
                chordReading quarter (reading.pieceTag (Cell.build quarter index)))) =
                coordinateSum (tail.map (fun index =>
                  chordReading quarter (reading.pieceTag (Cell.build quarter index)))) := by ring1
            rw [identity]
            exact ih.1
          · have identity : (0 : Rational) + coordinateSum (tail.map (fun index =>
                chordReading quarter (reading.pieceTag (Cell.build quarter index)))) =
                coordinateSum (tail.map (fun index =>
                  chordReading quarter (reading.pieceTag (Cell.build quarter index)))) := by ring1
            rw [identity]
            exact ih.2
      | true =>
          change ((List.filter _ (index :: tail)).length : Rational) * (-4) ≤
            chordReading quarter (reading.pieceTag (Cell.build quarter index)) + _ ∧
            chordReading quarter (reading.pieceTag (Cell.build quarter index)) + _ ≤ 0
          rw [Purelib.Data.List.Filter.filter_cons, selected]
          change (((tail.filter (fun index => decide (Grid.ChordCrossing index))).length + 1 : Nat) : Rational) *
            (-4) ≤ _ ∧ _ ≤ 0
          rw [castSucc]
          constructor
          · have step := Arithmetic.add_le_add_direct
              (chordReading_range quarter (reading.pieceTag (Cell.build quarter index))).1 ih.1
            have identity : ((-4 : Rational) +
                ((tail.filter (fun index => decide (Grid.ChordCrossing index))).length : Rational) * (-4)) =
                (((tail.filter (fun index => decide (Grid.ChordCrossing index))).length : Rational) + 1) * (-4) := by
              ring1
            exact identity.symm.trans_le step
          · have step := Arithmetic.add_le_add_direct
              (chordReading_range quarter (reading.pieceTag (Cell.build quarter index))).2 ih.2
            have identity : (0 : Rational) + 0 = 0 := by ring1
            exact step.trans_eq identity

/-- The signed chord overlap is paid by the original inclusive crossing-square content. -/
theorem Reading.chordTagTotal_range {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) :
    -(4 * Grid.chordArea (2 ^ depth)) ≤ reading.chordTagTotal ∧ reading.chordTagTotal ≤ 0 := by
  have mesh : (0 : Rational) ≤ 1 / ((2 ^ depth : Nat) : Rational) :=
    (Field.div_pos_direct (by decide) (Fraction.Cast.Order.natCast_pos_direct reading.grid.positive)).le
  have area : (0 : Rational) ≤ Grid.area (2 ^ depth) := Arithmetic.mul_nonneg_direct mesh mesh
  have bounds := reading.chord_sum_range (Grid.squares (2 ^ depth))
  have lower := Arithmetic.mul_le_mul_of_nonneg_right_direct bounds.1 area
  have upper := Arithmetic.mul_le_mul_of_nonneg_right_direct bounds.2 area
  have fold (indices : List (Grid.Index (2 ^ depth))) :
      (indices.map (Cell.build quarter)).foldr
          (fun cell total => chordReading quarter (reading.pieceTag cell) + total) 0 =
        coordinateSum (indices.map (fun index =>
          chordReading quarter (reading.pieceTag (Cell.build quarter index)))) := by
    induction indices with
    | nil => rfl
    | cons index tail ih =>
        change _ + _ = _ + _
        exact congrArg (chordReading quarter (reading.pieceTag (Cell.build quarter index)) + ·) ih
  unfold Reading.chordTagTotal
  rw [reading.cells_eq, reading.grid.cells_eq, fold]
  constructor
  · have identity : -(4 * Grid.chordArea (2 ^ depth)) =
        (((Grid.squares (2 ^ depth)).filter (fun index => decide (Grid.ChordCrossing index))).length : Rational) *
          (-4) * Grid.area (2 ^ depth) := by
        unfold Grid.chordArea Grid.chordSquares
        ring1
    exact identity.trans_le lower
  · have identity : (0 : Rational) * Grid.area (2 ^ depth) = 0 := by ring1
    exact upper.trans_eq identity

/-- The original masked sum differs from its sector reading by at most twelve mesh widths. -/
theorem Reading.pieceTagTotal_range {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) :
    -((12 : Rational) / ((2 ^ depth : Nat) : Rational)) ≤
        reading.triangleTagTotal + reading.capTagTotal - reading.value ∧
      reading.triangleTagTotal + reading.capTagTotal - reading.value ≤ 0 := by
  have range := reading.chordTagTotal_range
  have payment := Arithmetic.mul_le_mul_of_nonneg_left_direct (Grid.chordArea_dyadic depth)
    (show (0 : Rational) ≤ 4 by decide)
  have lower : -((12 : Rational) / ((2 ^ depth : Nat) : Rational)) ≤
      -(4 * Grid.chordArea (2 ^ depth)) := by
    have neg := Arithmetic.neg_le_neg_direct payment
    have identity : -(4 * ((3 : Rational) / ((2 ^ depth : Nat) : Rational))) =
        -((12 : Rational) / ((2 ^ depth : Nat) : Rational)) := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      ring1
    exact identity.symm.trans_le neg
  have identity : reading.triangleTagTotal + reading.capTagTotal - reading.value = reading.chordTagTotal := by
    rw [reading.pieceTagTotal_sum]
    ring1
  rw [identity]
  exact ⟨lower.trans range.1, range.2⟩

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid
