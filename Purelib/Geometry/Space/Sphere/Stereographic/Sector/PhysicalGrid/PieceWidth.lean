module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.PieceEnclosure
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid.Chord

import Purelib.Algebra.NatCast
import Purelib.Data.List.Filter
import Purelib.Data.Rat.Dyadic.PowerCeiling
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Widths of the original physical piece enclosures

The piece cells retain the original square, sector reading and circle cache.
Chord candidates include both endpoints of the closed chord.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Quadrant)

/-- The integer and rational endpoint tests identify the same closed chord candidates. -/
theorem chordCrossing_iff_grid {n : Nat} (positive : 0 < n) (index : Grid.Index n) :
    ChordCrossing index ↔ Grid.ChordCrossing index :=
  (Grid.chordCrossing_iff_endpoints positive index).symm

/-- The original sector cell has nonnegative oscillation. -/
theorem Reading.boxCell_oscillation_nonneg {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) (cell : Cell quarter (2 ^ depth)) :
    0 ≤ (reading.boxCell cell).upper - (reading.boxCell cell).lower :=
  Arithmetic.sub_nonneg_direct (reading.boxCell cell).range_valid

/-- Both piece oscillations are paid by the same sector cell and inclusive chord indicator.

A strict-side cell has either the original sector range or the zero range;
a chord candidate has the original broad range of width four. -/
theorem Reading.pieceCell_oscillation_le {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) (cell : Cell quarter (2 ^ depth)) :
    let payment : Rational := if ChordCrossing cell.index then 4 else 0
    (reading.triangleCell cell).upper - (reading.triangleCell cell).lower ≤
      (reading.boxCell cell).upper - (reading.boxCell cell).lower + payment ∧
    (reading.capCell cell).upper - (reading.capCell cell).lower ≤
      (reading.boxCell cell).upper - (reading.boxCell cell).lower + payment := by
  let oscillation := (reading.boxCell cell).upper - (reading.boxCell cell).lower
  have nonnegative : 0 ≤ oscillation := reading.boxCell_oscillation_nonneg cell
  by_cases below : Grid.upper cell.index.1 + Grid.upper cell.index.2 < 1
  · have notCrossing : ¬ ChordCrossing cell.index := fun crossing =>
      (not_lt_of_ge crossing.2) below
    unfold Reading.triangleCell Reading.capCell
    rw [ite_eq_left below, ite_eq_left below, ite_eq_right notCrossing]
    change oscillation ≤ oscillation + 0 ∧ 0 - 0 ≤ oscillation + 0
    have zero : oscillation + 0 = oscillation := by ring1
    rw [zero]
    exact ⟨le_rfl, (show (0 : Rational) - 0 = 0 by ring1).le.trans nonnegative⟩
  · by_cases above : 1 < Grid.lower cell.index.1 + Grid.lower cell.index.2
    · have notCrossing : ¬ ChordCrossing cell.index := fun crossing =>
        (not_lt_of_ge crossing.1) above
      unfold Reading.triangleCell Reading.capCell
      rw [ite_eq_right below, ite_eq_left above, ite_eq_right below, ite_eq_left above, ite_eq_right notCrossing]
      change 0 - 0 ≤ oscillation + 0 ∧ oscillation ≤ oscillation + 0
      have zero : oscillation + 0 = oscillation := by ring1
      rw [zero]
      exact ⟨(show (0 : Rational) - 0 = 0 by ring1).le.trans nonnegative, le_rfl⟩
    · have crossing : ChordCrossing cell.index :=
        ⟨Arithmetic.le_of_not_gt_direct above, Arithmetic.le_of_not_gt_direct below⟩
      rw [reading.triangleCell_crossing cell crossing, reading.capCell_crossing cell crossing,
        ite_eq_left crossing]
      change (0 : Rational) - (-4) ≤ oscillation + 4 ∧ 0 - (-4) ≤ oscillation + 4
      have bound := Arithmetic.add_le_add_right_direct nonnegative 4
      have zero : (0 : Rational) + 4 = 0 - (-4) := by ring1
      rw [zero] at bound
      exact ⟨bound, bound⟩

open Purelib.Integration.Box.Cell (BoxIntegrationCell boxIntegrationCells boxIntegralBound_width)
open Purelib.Geometry.Rational (Box)

/-- Compare an ordered list of original piece cells with the same sector cells and chord candidates. -/
private theorem Reading.pieceCells_oscillation_le {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) (piece : Cell quarter (2 ^ depth) → BoxIntegrationCell)
    (box : ∀ cell, (piece cell).box = reading.squareBox cell.index)
    (bound : ∀ cell, (piece cell).upper - (piece cell).lower ≤
      (reading.boxCell cell).upper - (reading.boxCell cell).lower +
        (if ChordCrossing cell.index then 4 else 0))
    (indices : List (Grid.Index (2 ^ depth))) :
    Purelib.Integration.integralOscillation
        (boxIntegrationCells ((indices.map (Cell.build quarter)).map piece)) ≤
      Purelib.Integration.integralOscillation
        (boxIntegrationCells ((indices.map (Cell.build quarter)).map reading.boxCell)) +
      4 * (((indices.filter fun index => decide (Grid.ChordCrossing index)).length : Nat) : Rational) *
        Grid.area (2 ^ depth) := by
  have area : (0 : Rational) ≤ Grid.area (2 ^ depth) := by
    have mesh : (0 : Rational) ≤ 1 / ((2 ^ depth : Nat) : Rational) :=
      (Field.div_pos_direct (by decide)
        (Purelib.Data.Rat.Fraction.Cast.Order.natCast_pos_direct reading.grid.positive)).le
    exact Arithmetic.mul_nonneg_direct mesh mesh
  induction indices with
  | nil =>
      change (0 : Rational) ≤ 0 + 4 * 0 * Grid.area (2 ^ depth)
      have zero : (0 : Rational) + 4 * 0 * Grid.area (2 ^ depth) = 0 := by ring1
      rw [zero]
  | cons index tail ih =>
      let cell := Cell.build quarter index
      have pieceContent : Box.Content.boxContent (piece cell).box = Grid.area (2 ^ depth) := by
        rw [box cell, reading.squareBox_content]
      have sectorContent : Box.Content.boxContent (reading.boxCell cell).box = Grid.area (2 ^ depth) := by
        rw [reading.boxCell_box, reading.squareBox_content]
      have weighted := Arithmetic.mul_le_mul_of_nonneg_left_direct (bound cell) area
      change Box.Content.boxContent (piece cell).box * ((piece cell).upper - (piece cell).lower) +
          Purelib.Integration.integralOscillation
            (boxIntegrationCells ((tail.map (Cell.build quarter)).map piece)) ≤
        (Box.Content.boxContent (reading.boxCell cell).box *
          ((reading.boxCell cell).upper - (reading.boxCell cell).lower) +
          Purelib.Integration.integralOscillation
            (boxIntegrationCells ((tail.map (Cell.build quarter)).map reading.boxCell))) + _
      rw [pieceContent, sectorContent]
      have step := Arithmetic.add_le_add_direct weighted ih
      by_cases crossing : Grid.ChordCrossing index
      · have physical : ChordCrossing index :=
          (chordCrossing_iff_grid reading.grid.positive index).mpr crossing
        change ChordCrossing cell.index at physical
        rw [ite_eq_left physical] at step
        rw [Purelib.Data.List.Filter.filter_cons_of_pos
          (predicate := fun i : Grid.Index (2 ^ depth) => decide (Grid.ChordCrossing i))
          (head := index) (tail := tail) (decide_eq_true crossing), List.length_cons,
          Purelib.Data.Rat.Fraction.Cast.natCast_add_direct]
        have equal : Grid.area (2 ^ depth) *
              ((reading.boxCell cell).upper - (reading.boxCell cell).lower + 4) +
            (Purelib.Integration.integralOscillation
              (boxIntegrationCells ((tail.map (Cell.build quarter)).map reading.boxCell)) +
              4 * (((tail.filter fun index => decide (Grid.ChordCrossing index)).length : Nat) : Rational) *
                Grid.area (2 ^ depth)) =
            (Grid.area (2 ^ depth) * ((reading.boxCell cell).upper - (reading.boxCell cell).lower) +
              Purelib.Integration.integralOscillation
                (boxIntegrationCells ((tail.map (Cell.build quarter)).map reading.boxCell))) +
            4 * ((((tail.filter fun index => decide (Grid.ChordCrossing index)).length : Nat) : Rational) + 1) *
              Grid.area (2 ^ depth) := by ring1
        exact step.trans_eq equal
      · have physical : ¬ ChordCrossing index := fun test =>
          crossing ((chordCrossing_iff_grid reading.grid.positive index).mp test)
        change ¬ ChordCrossing cell.index at physical
        rw [ite_eq_right physical] at step
        rw [Purelib.Data.List.Filter.filter_cons_of_neg
          (predicate := fun i : Grid.Index (2 ^ depth) => decide (Grid.ChordCrossing i))
          (head := index) (tail := tail) (fun h => crossing (of_decide_eq_true h))]
        have equal : Grid.area (2 ^ depth) *
              ((reading.boxCell cell).upper - (reading.boxCell cell).lower + 0) +
            (Purelib.Integration.integralOscillation
              (boxIntegrationCells ((tail.map (Cell.build quarter)).map reading.boxCell)) +
              4 * (((tail.filter fun index => decide (Grid.ChordCrossing index)).length : Nat) : Rational) *
                Grid.area (2 ^ depth)) =
            (Grid.area (2 ^ depth) * ((reading.boxCell cell).upper - (reading.boxCell cell).lower) +
              Purelib.Integration.integralOscillation
                (boxIntegrationCells ((tail.map (Cell.build quarter)).map reading.boxCell))) +
            4 * (((tail.filter fun index => decide (Grid.ChordCrossing index)).length : Nat) : Rational) *
              Grid.area (2 ^ depth) := by ring1
        exact step.trans_eq equal

/-- The two original piece widths are bounded by the sector width plus the actual chord content. -/
theorem Reading.pieceBounds_width_area_le {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) :
    reading.triangleBound.width ≤ reading.boxBound.width + 4 * Grid.chordArea (2 ^ depth) ∧
    reading.capBound.width ≤ reading.boxBound.width + 4 * Grid.chordArea (2 ^ depth) := by
  have source : reading.cells = (Grid.squares (2 ^ depth)).map (Cell.build quarter) := by
    rw [reading.cells_eq, reading.grid.cells_eq]
  have triangle := reading.pieceCells_oscillation_le reading.triangleCell reading.triangleCell_box
    (fun cell => (reading.pieceCell_oscillation_le cell).1) (Grid.squares (2 ^ depth))
  have cap := reading.pieceCells_oscillation_le reading.capCell reading.capCell_box
    (fun cell => (reading.pieceCell_oscillation_le cell).2) (Grid.squares (2 ^ depth))
  have chord : 4 * Grid.chordArea (2 ^ depth) =
      4 * (((Grid.chordSquares (2 ^ depth)).length : Nat) : Rational) * Grid.area (2 ^ depth) := by
    unfold Grid.chordArea
    ring1
  constructor
  · change (Purelib.Integration.Box.Cell.boxIntegralBound reading.triangleCells).width ≤
      (Purelib.Integration.Box.Cell.boxIntegralBound reading.boxCells).width + 4 * Grid.chordArea (2 ^ depth)
    rw [boxIntegralBound_width, boxIntegralBound_width, chord]
    change Purelib.Integration.integralOscillation
        (boxIntegrationCells (reading.cells.map reading.triangleCell)) ≤
      Purelib.Integration.integralOscillation (boxIntegrationCells (reading.cells.map reading.boxCell)) + _
    rw [source]
    exact triangle
  · change (Purelib.Integration.Box.Cell.boxIntegralBound reading.capCells).width ≤
      (Purelib.Integration.Box.Cell.boxIntegralBound reading.boxCells).width + 4 * Grid.chordArea (2 ^ depth)
    rw [boxIntegralBound_width, boxIntegralBound_width, chord]
    change Purelib.Integration.integralOscillation
        (boxIntegrationCells (reading.cells.map reading.capCell)) ≤
      Purelib.Integration.integralOscillation (boxIntegrationCells (reading.cells.map reading.boxCell)) + _
    rw [source]
    exact cap

/-- Both original piece widths decrease at the explicit dyadic rate `4028 / 2^depth`. -/
theorem Reading.pieceBounds_width_le {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) :
    reading.triangleBound.width ≤ 4028 / ((2 ^ depth : Nat) : Rational) ∧
    reading.capBound.width ≤ 4028 / ((2 ^ depth : Nat) : Rational) := by
  have chord := Arithmetic.mul_le_mul_of_nonneg_left_direct (Grid.chordArea_dyadic depth)
    (show (0 : Rational) ≤ 4 by decide)
  have total := Arithmetic.add_le_add_direct reading.boxBound_width_le chord
  have equal : 4016 / ((2 ^ depth : Nat) : Rational) +
      4 * (3 / ((2 ^ depth : Nat) : Rational)) = 4028 / ((2 ^ depth : Nat) : Rational) := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  exact ⟨reading.pieceBounds_width_area_le.1.trans (total.trans_eq equal),
    reading.pieceBounds_width_area_le.2.trans (total.trans_eq equal)⟩

/-- The explicit piece-width coefficient is positive. -/
theorem pieceWidthCoefficient_pos : (0 : Rational) < 4028 := by
  rw [show (4028 : Rational) = Fraction.Cast.fromInt 4028 from Fraction.Cast.natCast_eq_fromInt 4028]
  decide

/-- A finite depth above the floor that pays half the positive piece-width request. -/
@[expose] def pieceWidthDepth (request : Rational) (positive : 0 < request) (floor : Nat) : Nat :=
  let half := request / 2
  let threshold := Fraction.Cast.fromInt 4028 / half
  let coefficientPositive : 0 < Fraction.Cast.fromInt 4028 := by decide +kernel
  let thresholdPositive : 0 < threshold := Field.div_pos_direct coefficientPositive
    (Field.div_pos_direct positive (by decide))
  floor + (Dyadic.PowerCeiling.powerCeiling threshold thresholdPositive).exponent

/-- The selected piece depth retains the caller's chronological floor. -/
theorem pieceWidthDepth_floor (request : Rational) (positive : 0 < request) (floor : Nat) :
    floor ≤ pieceWidthDepth request positive floor := Nat.le_add_right _ _

/-- Every original reading at the selected depth pays both independent piece widths. -/
theorem pieceWidthDepth_paid {quarter : Quadrant} (request : Rational) (positive : 0 < request)
    (floor : Nat) (reading : Reading quarter (pieceWidthDepth request positive floor)) :
    reading.triangleBound.width < request ∧ reading.capBound.width < request := by
  let half := request / 2
  have halfPositive : (0 : Rational) < half := Field.div_pos_direct positive (by decide)
  let threshold := Fraction.Cast.fromInt 4028 / half
  have coefficientPositive : 0 < Fraction.Cast.fromInt 4028 := by decide +kernel
  have thresholdPositive : (0 : Rational) < threshold := Field.div_pos_direct coefficientPositive halfPositive
  let ceiling := Dyadic.PowerCeiling.powerCeiling threshold thresholdPositive
  let depth := pieceWidthDepth request positive floor
  have depthOrder : ceiling.exponent ≤ depth := Nat.le_add_left _ _
  have castPower : Dyadic.Basic.power ceiling.exponent = ((2 ^ ceiling.exponent : Nat) : Rational) := by
    change (2 : Rational) ^ ceiling.exponent = ((2 ^ ceiling.exponent : Nat) : Rational)
    exact (Purelib.Algebra.NatCast.pow 2 ceiling.exponent).symm
  have thresholdLe : threshold ≤ ((2 ^ ceiling.exponent : Nat) : Rational) := by
    have bound := ceiling.holds
    rw [castPower] at bound
    exact bound
  have powerOrder : ((2 ^ ceiling.exponent : Nat) : Rational) ≤ ((2 ^ depth : Nat) : Rational) :=
    Fraction.Cast.Order.natCast_le_direct (Nat.pow_le_pow_right (by decide) depthOrder)
  have depthPositive : (0 : Rational) < ((2 ^ depth : Nat) : Rational) :=
    Fraction.Cast.Order.natCast_pos_direct (Nat.pow_pos (by decide))
  have crossed : Fraction.Cast.fromInt 4028 ≤ ((2 ^ depth : Nat) : Rational) * half :=
    (Field.div_le_iff_pos halfPositive).mp (thresholdLe.trans powerOrder)
  have normalizedPaid : Fraction.Cast.fromInt 4028 / ((2 ^ depth : Nat) : Rational) ≤ half :=
    (Field.div_le_iff_pos depthPositive).mpr (crossed.trans_eq (Fraction.Field.mul_comm _ _))
  have coefficient : (4028 : Rational) = Fraction.Cast.fromInt 4028 :=
    (Nat.cast_ofNat (R := Rational) (n := 4028)).symm.trans (Fraction.Cast.natCast_eq_fromInt 4028)
  have paid := (congrArg (fun scale : Rational => scale / ((2 ^ depth : Nat) : Rational))
    coefficient).trans_le normalizedPaid
  exact ⟨(reading.pieceBounds_width_le.1.trans paid).trans_lt (Field.half_lt_self positive),
    (reading.pieceBounds_width_le.2.trans paid).trans_lt (Field.half_lt_self positive)⟩

set_option genInjectivity false in
/-- A paid pair of piece enclosures retaining one original physical reading. -/
structure RequestedPieces (quarter : Quadrant) (request : Rational) (floor : Nat) where
  /-- The retained grid depth. -/ depth : Nat
  /-- The original physical reading, including its ordered cells and circle cache. -/
  reading : Reading quarter depth
  /-- The supplied reading, retained even when a fresh one is needed. -/
  supplied : Option ((depth : Nat) × Reading quarter depth)
  /-- The retained depth meets the floor. -/ floor_le : floor ≤ depth
  /-- The triangle enclosure width is strictly paid. -/ triangle_paid : reading.triangleBound.width < request
  /-- The cap enclosure width is strictly paid. -/ cap_paid : reading.capBound.width < request

/-- Read back the exact original reading selected for the piece enclosures. -/
@[expose] def RequestedPieces.saved {quarter : Quadrant} {request : Rational} {floor : Nat}
    (prepared : RequestedPieces quarter request floor) : (depth : Nat) × Reading quarter depth :=
  ⟨prepared.depth, prepared.reading⟩

/-- Build a fresh original reading at a finite paid depth. -/
@[expose] def freshRequestedPieces (quarter : Quadrant) (request : Rational) (positive : 0 < request)
    (floor : Nat) (supplied : Option ((depth : Nat) × Reading quarter depth)) :
    RequestedPieces quarter request floor :=
  let depth := pieceWidthDepth request positive floor
  let reading := Reading.build quarter depth
  ⟨depth, reading, supplied, pieceWidthDepth_floor request positive floor,
    (pieceWidthDepth_paid request positive floor reading).1,
    (pieceWidthDepth_paid request positive floor reading).2⟩

/-- Reuse a supplied original reading when its floor and both piece widths are already paid. -/
@[expose] def requestedPieces (quarter : Quadrant) (request : Rational) (positive : 0 < request)
    (floor : Nat) (supplied : Option ((depth : Nat) × Reading quarter depth)) :
    RequestedPieces quarter request floor :=
  match supplied with
  | none => freshRequestedPieces quarter request positive floor none
  | some ⟨depth, reading⟩ =>
      if valid : floor ≤ depth ∧ reading.triangleBound.width < request ∧ reading.capBound.width < request then
        ⟨depth, reading, some ⟨depth, reading⟩, valid.1, valid.2.1, valid.2.2⟩
      else freshRequestedPieces quarter request positive floor (some ⟨depth, reading⟩)

/-- The supplied reading remains recorded even if a fresh depth is required. -/
theorem requestedPieces_supplied (quarter : Quadrant) (request : Rational) (positive : 0 < request)
    (floor : Nat) (supplied : Option ((depth : Nat) × Reading quarter depth)) :
    (requestedPieces quarter request positive floor supplied).supplied = supplied := by
  cases supplied with
  | none => rfl
  | some original =>
      cases original with
      | mk depth reading =>
          unfold requestedPieces
          dsimp only
          split <;> rfl

/-- A supplied reading already paying both widths and the floor is reused exactly. -/
theorem requestedPieces_saved {quarter : Quadrant} {request : Rational} (positive : 0 < request)
    {floor depth : Nat} (reading : Reading quarter depth) (floorLe : floor ≤ depth)
    (triangle : reading.triangleBound.width < request) (cap : reading.capBound.width < request) :
    (requestedPieces quarter request positive floor (some ⟨depth, reading⟩)).saved = ⟨depth, reading⟩ := by
  unfold requestedPieces
  dsimp only
  rw [dite_eq_left ⟨floorLe, triangle, cap⟩]
  rfl

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid
