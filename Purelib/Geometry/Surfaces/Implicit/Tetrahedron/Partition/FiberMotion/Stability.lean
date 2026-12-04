module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.FiberMotion
public import Purelib.Geometry.Space.Box.Partition.Segment
-- Read the original local motion's actual choices and stored weights.
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.FiberMotion.Stability.Cell
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant
import Purelib.Geometry.Space.Tetrahedron.Fiber.Edge
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Fin
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Membership
import Purelib.Data.Rat.List.Maximum
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Polynomial.Geometry.Grid.AxisWalks.Distance
import Purelib.Tactic.Ring

/-! # Coordinate variation of the original ambient motions throughout the whole checked partition -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume

open Purelib.Algebra.FiniteSum.Fin (sumFin_congr)
open Purelib.Data.Fin (divNat modNat divNat_mkDivMod modNat_mkDivMod)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.List.Membership (getElem_of_mem)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open List.Maximum (nonnegativeMaximum le_nonnegativeMaximum_of_mem nonnegativeMaximum_nonneg)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.Geometry.Space.Tetrahedron renaming Fiber → TetraFiber
open Purelib.Geometry.Space.Box.Partition
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (Location CheckedFaces locate)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open TetrahedronInspection (Inspection)

variable {box : Box} {partition : box.Partition} {equation : Sparse Rational 3}
  {first last : Fin 3 → Rational} {interval : ClockCell} {domain : Interval}

set_option genInjectivity false in
/-- The retained spatial slowdown and finite-depth slack of one resolved original cell. -/
private structure CellRates {child : Box} {index : Fin 6} (inspection : Inspection equation child index)
    (vertexCap valueCap : Rational) where
  /-- Weight variation coefficient for both finite motion directions. -/
  weight : Rational
  /-- Finite depth coefficient for both finite motion directions. -/
  depth : Rational
  /-- An unmixed point is fixed, so the original affine value cap must fit the weight coefficient. -/
  value_le : valueCap ≤ weight
  /-- The finite slack is nonnegative. -/
  depth_nonneg : 0 ≤ depth
  /-- A mixed point reads the exact rates of the same original admitted inspection. -/
  of_crossing : ∀ {point : Barycentric} (crossing : inspection.CrossingAt point),
    weight = crossing.weightMotionRate vertexCap valueCap ∧ depth = crossing.depthMotionRate valueCap

/-- Compute the exact two rates from the retained original inspection and scalar caps. -/
private def cellRates {child : Box} {index : Fin 6} (inspection : Inspection equation child index)
    (ready : inspection.Resolved) (vertexCap valueCap : Rational)
    (vertexNonnegative : 0 ≤ vertexCap) (valueNonnegative : 0 ≤ valueCap) :
    CellRates inspection vertexCap valueCap := by
  cases inspection with
  | gridZero _ _ _ => exact ready.elim
  | oneSide _ _ _ _ _ =>
    exact ⟨valueCap, 0, Basic.le_refl _, Basic.le_refl _, fun crossing => nomatch crossing.original⟩
  | mixed readings attempt =>
    let fiber := TetraFiber.ofEdge attempt.first.val attempt.last.val attempt.first.property attempt.last.property
    have positive : (0 : Rational) < 1 / 2 := by decide +kernel
    have below : (1 / 2 : Rational) < 1 := by decide +kernel
    let point := fiber.atTime (1 / 2) positive.le below.le
    let saved : (Inspection.mixed readings attempt).CrossingAt point :=
      ⟨attempt, rfl, ready, fiber.atTime_mixed positive below⟩
    have additional := Field.div_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2) valueNonnegative)
      saved.stabilityFloor_pos.le
    have lower := (show valueCap = valueCap + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) additional)
    exact ⟨saved.weightMotionRate vertexCap valueCap, saved.depthMotionRate valueCap,
      lower.trans (saved.weightMotionRate_wall_le vertexNonnegative valueNonnegative),
      saved.depthMotionRate_nonneg valueNonnegative, fun crossing =>
        ⟨saved.weightMotionRate_eq crossing vertexCap valueCap, saved.depthMotionRate_eq crossing valueCap⟩⟩

/-- Read the cell's rates with the actual retained original vertex and coordinate caps. -/
private def cellCoordinateRates (volume : SectionVolume equation partition) (ready : ∀ leaf, volume.LeafResolved leaf)
    (leaf : Fin partition.leaves.length) (index : Fin 6) (axis : Fin 3) :
    CellRates ((volume.get leaf).get index) (volume.vertexMagnitude leaf index)
      (((partition.leaves.get leaf).axis axis).magnitude) :=
  cellRates ((volume.get leaf).get index) (ready leaf index) (volume.vertexMagnitude leaf index)
    (((partition.leaves.get leaf).axis axis).magnitude)
    (volume.vertexMagnitude_nonneg leaf index) (((partition.leaves.get leaf).axis axis).magnitude_nonneg)

/-- Absolute indexed weight distance is symmetric. -/
private theorem weightDistance_comm (first last : Barycentric) :
    first.weightDistance last = last.weightDistance first :=
  (first.weightDistance_eq last).trans ((sumFin_congr (fun slot =>
    Bounds.Abs.abs_sub_comm_direct (first.weight slot) (last.weight slot))).trans
    (last.weightDistance_eq first).symm)

/-- The actual motions have one weight-linear estimate inside the original cell, including its unmixed faces. -/
private theorem cell_motion_gap (volume : SectionVolume equation partition) (backward : Bool)
    (ready : ∀ leaf, volume.LeafResolved leaf) (leaf : Fin partition.leaves.length) (index : Fin 6)
    (p q : Barycentric)
    (pRead : p.position ((partition.leaves.get leaf).tetrahedronVertices index) = ⟨first 0, first 1, first 2⟩)
    (qRead : q.position ((partition.leaves.get leaf).tetrahedronVertices index) = ⟨last 0, last 1, last 2⟩)
    (depth : Nat) (axis : Fin 3) :
    let rates := volume.cellCoordinateRates ready leaf index axis
    let left : Location partition first := ⟨leaf, ⟨index, p, pRead⟩⟩
    let right : Location partition last := ⟨leaf, ⟨index, q, qRead⟩⟩
    Fraction.abs ((locationMotion backward volume ready left depth).1 axis -
      (locationMotion backward volume ready right depth).1 axis) ≤
      p.weightDistance q * rates.weight + (1 / 2 : Rational) ^ depth * rates.depth := by
  let child := partition.leaves.get leaf
  let inspection := (volume.get leaf).get index
  let vertexCap := volume.vertexMagnitude leaf index
  let valueCap := (child.axis axis).magnitude
  let rates := volume.cellCoordinateRates ready leaf index axis
  let left : Location partition first := ⟨leaf, ⟨index, p, pRead⟩⟩
  let right : Location partition last := ⟨leaf, ⟨index, q, qRead⟩⟩
  let values := child.tetrahedronCoordinate index axis
  have valueBound (slot : Fin 4) : Fraction.abs (values slot) ≤ valueCap :=
    (child.axis axis).abs_le_magnitude (child.tetrahedronCoordinate_contains index axis slot)
  have vertexBound := volume.abs_value_le_vertexMagnitude leaf index
  have vertexNonnegative := volume.vertexMagnitude_nonneg leaf index
  have valueNonnegative := (child.axis axis).magnitude_nonneg
  have doDepth : 0 ≤ (1 / 2 : Rational) ^ depth * rates.depth :=
    Arithmetic.mul_nonneg_direct (Arithmetic.pow_nonneg_direct (by decide +kernel) _) rates.depth_nonneg
  have plain : p.weightDistance q * rates.weight ≤
      p.weightDistance q * rates.weight + (1 / 2 : Rational) ^ depth * rates.depth :=
    (show _ = p.weightDistance q * rates.weight + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) doDepth)
  have leftRead : p.affine values = first axis := left.2.readback_coordinate axis
  have rightRead : q.affine values = last axis := right.2.readback_coordinate axis
  change Fraction.abs ((locationMotion backward volume ready left depth).1 axis -
      (locationMotion backward volume ready right depth).1 axis) ≤ _
  unfold locationMotion
  dsimp only
  by_cases pm : p.Mixed inspection.readings.label
  · let saved := crossingAtMixed inspection (ready leaf index) p pm
    have paid := rates.of_crossing saved
    rw [dite_eq_left pm]
    by_cases qm : q.Mixed inspection.readings.label
    · let next := crossingAtMixed inspection (ready leaf index) q qm
      have compared := saved.affine_motion_weight_gap next values depth vertexNonnegative valueNonnegative
        vertexBound valueBound
      rw [dite_eq_left qm]
      cases backward
      · exact compared.1.trans_eq (by
          rw [paid.1, paid.2])
      · exact compared.2.trans_eq (by
          rw [paid.1, paid.2])
    · rw [dite_eq_right qm]
      dsimp only
      rw [← rightRead]
      have compared := saved.affine_motion_unmixed_gap q qm values depth vertexNonnegative valueNonnegative valueBound
      cases backward
      · exact (compared.1.trans_eq (congrArg (fun rate => p.weightDistance q * rate) paid.1.symm)).trans plain
      · exact (compared.2.trans_eq (congrArg (fun rate => p.weightDistance q * rate) paid.1.symm)).trans plain
  · rw [dite_eq_right pm]
    dsimp only
    rw [← leftRead]
    by_cases qm : q.Mixed inspection.readings.label
    · let saved := crossingAtMixed inspection (ready leaf index) q qm
      have paid := rates.of_crossing saved
      have compared := saved.affine_motion_unmixed_gap p pm values depth vertexNonnegative valueNonnegative valueBound
      rw [dite_eq_left qm, Bounds.Abs.abs_sub_comm_direct]
      have rate : q.weightDistance p * saved.weightMotionRate vertexCap valueCap = p.weightDistance q * rates.weight :=
        (congrArg (fun distance => distance * saved.weightMotionRate vertexCap valueCap)
          (weightDistance_comm q p)).trans (congrArg (fun factor => p.weightDistance q * factor) paid.1.symm)
      cases backward
      · exact (compared.1.trans_eq rate).trans plain
      · exact (compared.2.trans_eq rate).trans plain
    · rw [dite_eq_right qm]
      dsimp only
      rw [← rightRead]
      have still := p.affine_distance q values valueCap valueBound
      exact (still.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct rates.value_le
        (p.weightDistance_nonnegative q))).trans plain

/-- The original coordinate gap pays the weighted variation of this retained cell. -/
private def cellSpatialRate (volume : SectionVolume equation partition) (ready : ∀ leaf, volume.LeafResolved leaf)
    (cell : Tetrahedra.Index partition) (axis : Fin 3) : Rational :=
  let leaf := divNat cell
  let index := modNat cell
  let rates := volume.cellCoordinateRates ready leaf index axis
  ((partition.leaves.get leaf).tetrahedronWeightSlopeRate index) * rates.weight

/-- The maximum exact original cell rate per unit Cartesian input displacement. -/
public def motionSpatialRate (volume : SectionVolume equation partition) (ready : ∀ leaf, volume.LeafResolved leaf)
    (axis : Fin 3) : Rational :=
  nonnegativeMaximum (List.ofFn fun cell => volume.cellSpatialRate ready cell axis)

/-- The common spatial rate is nonnegative. -/
public theorem motionSpatialRate_nonneg (volume : SectionVolume equation partition)
    (ready : ∀ leaf, volume.LeafResolved leaf) (axis : Fin 3) : 0 ≤ volume.motionSpatialRate ready axis :=
  nonnegativeMaximum_nonneg _

/-- The maximum exact original finite-depth allowance per traversed tetrahedral interval. -/
private def localMotionDepthRate (volume : SectionVolume equation partition)
    (ready : ∀ leaf, volume.LeafResolved leaf) (axis : Fin 3) : Rational :=
  nonnegativeMaximum (List.ofFn fun cell : Tetrahedra.Index partition =>
    (volume.cellCoordinateRates ready (divNat cell) (modNat cell) axis).depth)

/-- The whole-segment dyadic allowance covers every possible piece of the original finite walk. -/
public def motionDepthRate (volume : SectionVolume equation partition) (ready : ∀ leaf, volume.LeafResolved leaf)
    (axis : Fin 3) : Rational :=
  ((2 * (partition.leaves.length * 6) + 1 : Nat) : Rational) * volume.localMotionDepthRate ready axis

/-- The whole-segment depth rate is nonnegative. -/
public theorem motionDepthRate_nonneg (volume : SectionVolume equation partition)
    (ready : ∀ leaf, volume.LeafResolved leaf) (axis : Fin 3) : 0 ≤ volume.motionDepthRate ready axis :=
  Arithmetic.mul_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)) (nonnegativeMaximum_nonneg _)

/-- On the actual retained segment piece all tetrahedral weight differences are affine in the same clock. -/
private theorem piece_motion_gap (volume : SectionVolume equation partition) (backward : Bool)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper)
    (piece : SegmentPiece partition first last interval) (gap : Rational) (nonnegative : 0 ≤ gap)
    (close : ∀ axis, Fraction.abs (last axis - first axis) ≤ gap) (depth : Nat) (axis : Fin 3) :
    let left := piece.location proper interval.lower (Basic.le_refl _) interval.ordered.le
    let right := piece.location proper interval.upper interval.ordered.le (Basic.le_refl _)
    Fraction.abs ((locationMotion backward volume ready left depth).1 axis -
      (locationMotion backward volume ready right depth).1 axis) ≤
      (interval.upper - interval.lower) * (volume.motionSpatialRate ready axis * gap) +
        (1 / 2 : Rational) ^ depth * volume.localMotionDepthRate ready axis := by
  let leaf := divNat piece.cell
  let index := modNat piece.cell
  let left := piece.location proper interval.lower (Basic.le_refl _) interval.ordered.le
  let right := piece.location proper interval.upper interval.ordered.le (Basic.le_refl _)
  let rates := volume.cellCoordinateRates ready leaf index axis
  let child := partition.leaves.get leaf
  let width := interval.upper - interval.lower
  have compared := cell_motion_gap volume backward ready leaf index
    left.2.barycentric right.2.barycentric left.2.readback right.2.readback depth axis
  have timed : left.2.barycentric.weightDistance right.2.barycentric = width * piece.weightSlopeSum := by
    have earlier : interval.lower - interval.upper ≤ 0 :=
      (Arithmetic.sub_le_sub_right_direct interval.ordered.le interval.upper).trans_eq (sub_self _)
    change (piece.locate proper interval.lower (Basic.le_refl _) interval.ordered.le).val.barycentric.weightDistance
      (piece.locate proper interval.upper interval.ordered.le (Basic.le_refl _)).val.barycentric = _
    rw [piece.weightDistance_eq, Bounds.Abs.abs_of_nonpositive earlier]
    exact congrArg (fun clock => clock * piece.weightSlopeSum) (by change -(interval.lower - interval.upper) = _; ring1)
  have slope := piece.weightSlopeSum_le proper gap close
  have locRate : child.tetrahedronWeightSlopeRate index * rates.weight ≤ volume.motionSpatialRate ready axis :=
    le_nonnegativeMaximum_of_mem (mem_ofFn.mpr ⟨piece.cell, rfl⟩)
  have depthRate : rates.depth ≤ volume.localMotionDepthRate ready axis :=
    le_nonnegativeMaximum_of_mem (mem_ofFn.mpr ⟨piece.cell, rfl⟩)
  have weightNonnegative : 0 ≤ rates.weight := (child.axis axis).magnitude_nonneg.trans rates.value_le
  have widthNonnegative : 0 ≤ width := Arithmetic.sub_nonneg_direct interval.ordered.le
  have paidWeight :
      left.2.barycentric.weightDistance right.2.barycentric * rates.weight ≤
        width * (volume.motionSpatialRate ready axis * gap) := by
    rw [timed]
    calc
      _ ≤ (width * (child.tetrahedronWeightSlopeRate index * gap)) * rates.weight :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct
          (Arithmetic.mul_le_mul_of_nonneg_left_direct slope widthNonnegative) weightNonnegative
      _ = width * ((child.tetrahedronWeightSlopeRate index * rates.weight) * gap) := by ring1
      _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.mul_le_mul_of_nonneg_right_direct locRate nonnegative) widthNonnegative
  change Fraction.abs ((locationMotion backward volume ready left depth).1 axis -
    (locationMotion backward volume ready right depth).1 axis) ≤ _
  exact compared.trans (Arithmetic.add_le_add_direct paidWeight
    (Arithmetic.mul_le_mul_of_nonneg_left_direct depthRate (Arithmetic.pow_nonneg_direct (by decide +kernel) _)))

/-- The original finite split pays a whole motion comparison through all its checked joins. -/
private theorem segment_motion_gap (volume : SectionVolume equation partition) (backward : Bool)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (faces : CheckedFaces partition)
    (split : SegmentSplit partition first last domain)
    (start : box.Contains first) (finish : box.Contains last) (within : 0 ≤ domain.lower ∧ domain.upper ≤ 1)
    (left : Location partition (Box.segmentPoint first last domain.lower))
    (right : Location partition (Box.segmentPoint first last domain.upper))
    (gap : Rational) (nonnegative : 0 ≤ gap) (close : ∀ axis, Fraction.abs (last axis - first axis) ≤ gap)
    (depth : Nat) (axis : Fin 3) :
    Fraction.abs ((locationMotion backward volume ready left depth).1 axis -
      (locationMotion backward volume ready right depth).1 axis) ≤
      domain.width * (volume.motionSpatialRate ready axis * gap) +
        (1 / 2 : Rational) ^ depth * volume.motionDepthRate ready axis := by
  let bounds : Interval.Bounds := ⟨domain.lower, domain.upper, domain.valid⟩
  let located (time : Rational) (inside : bounds.Contains time) :=
    locate partition proper (Box.segmentPoint first last time)
      (box.segmentPoint_contains start finish (within.1.trans inside.1) (inside.2.trans within.2))
  let observation := fun time inside => (locationMotion backward volume ready (located time inside) depth).1 axis
  let rate := volume.motionSpatialRate ready axis * gap
  let error := (1 / 2 : Rational) ^ depth * volume.localMotionDepthRate ready axis
  have paid (interval : ClockCell) (member : interval ∈ split.clocks.intervals)
      (lower : bounds.Contains interval.lower) (upper : bounds.Contains interval.upper) :
      Fraction.abs (observation interval.lower lower - observation interval.upper upper) ≤
        (interval.upper - interval.lower) * rate + error := by
    obtain ⟨index, inList, original⟩ := getElem_of_mem member
    let occurrence : Fin split.clocks.intervals.length := ⟨index, inList⟩
    change split.clocks.intervals.get occurrence = interval at original
    cases original
    let stored := split.clocks.intervals.get occurrence
    let piece := split.pieces.get occurrence
    let firstPiece := piece.location proper stored.lower (Basic.le_refl _) stored.ordered.le
    let lastPiece := piece.location proper stored.upper stored.ordered.le (Basic.le_refl _)
    have firstEq := locationMotion_eq backward volume ready proper faces (located stored.lower lower)
      firstPiece depth axis
    have lastEq := locationMotion_eq backward volume ready proper faces (located stored.upper upper)
      lastPiece depth axis
    change Fraction.abs ((locationMotion backward volume ready (located stored.lower lower) depth).1 axis -
      (locationMotion backward volume ready (located stored.upper upper) depth).1 axis) ≤ _
    rw [firstEq, lastEq]
    exact piece_motion_gap volume backward ready proper piece gap nonnegative close depth axis
  let firstInside : bounds.Contains domain.lower := ⟨Basic.le_refl _, domain.valid⟩
  let lastInside : bounds.Contains domain.upper := ⟨domain.valid, Basic.le_refl _⟩
  have traveled := split.clocks.walk.observation_distance observation rate error paid firstInside lastInside
  have firstEq := locationMotion_eq backward volume ready proper faces (located domain.lower firstInside)
    left depth axis
  have lastEq := locationMotion_eq backward volume ready proper faces (located domain.upper lastInside)
    right depth axis
  change Fraction.abs ((locationMotion backward volume ready (located domain.lower firstInside) depth).1 axis -
    (locationMotion backward volume ready (located domain.upper lastInside) depth).1 axis) ≤ _ at traveled
  rw [firstEq, lastEq] at traveled
  have errorNonnegative : 0 ≤ error := Arithmetic.mul_nonneg_direct
    (Arithmetic.pow_nonneg_direct (by decide +kernel) _) (nonnegativeMaximum_nonneg _)
  have count := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Fraction.Cast.Order.natCast_le_direct split.walk_length_le) errorNonnegative
  exact traveled.trans ((Arithmetic.add_le_add_direct (Basic.le_refl _) count).trans_eq (by
    unfold motionDepthRate rate error
    change (domain.upper - domain.lower) * _ + _ = (domain.upper - domain.lower) * _ + _
    ring1))

/-- The original motion reads exactly the same coordinate after a pointwise retagging of its location. -/
private theorem locationMotion_retag (volume : SectionVolume equation partition) (backward : Bool)
    (ready : ∀ leaf, volume.LeafResolved leaf) (location : Location partition first)
    (same : ∀ axis, first axis = last axis) (depth : Nat) (axis : Fin 3) :
    (locationMotion backward volume ready location depth).1 axis =
      (locationMotion backward volume ready (location.ofEqualCoordinates same) depth).1 axis := by
  unfold locationMotion
  dsimp only [Tetrahedra.Location.ofEqualCoordinates]
  by_cases mixed : location.2.barycentric.Mixed (volume.inspectionAt location).readings.label
  · rw [dite_eq_left mixed, dite_eq_left mixed]
  · rw [dite_eq_right mixed, dite_eq_right mixed]
    exact same axis

/-- Apply the finite whole-segment comparison to any two rational inputs of the public original motions. -/
private theorem point_motion_gap (volume : SectionVolume equation partition) (backward : Bool)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (faces : CheckedFaces partition)
    (start : box.Contains first) (finish : box.Contains last)
    (gap : Rational) (nonnegative : 0 ≤ gap) (close : ∀ axis, Fraction.abs (last axis - first axis) ≤ gap)
    (depth : Nat) (axis : Fin 3) :
    Fraction.abs ((locationMotion backward volume ready (locate partition proper first start) depth).1 axis -
      (locationMotion backward volume ready (locate partition proper last finish) depth).1 axis) ≤
      volume.motionSpatialRate ready axis * gap + (1 / 2 : Rational) ^ depth * volume.motionDepthRate ready axis := by
  let domain : Interval := ⟨0, 1, by decide +kernel⟩
  have within : 0 ≤ domain.lower ∧ domain.upper ≤ 1 := ⟨Basic.le_refl _, Basic.le_refl _⟩
  let split := partition.splitSegment proper first last start finish domain (by decide +kernel) within
  let left := locate partition proper first start
  let right := locate partition proper last finish
  have firstSame (axis : Fin 3) : first axis = Box.segmentPoint first last domain.lower axis := by
    change first axis = first axis + (last axis - first axis) * 0
    ring1
  have lastSame (axis : Fin 3) : last axis = Box.segmentPoint first last domain.upper axis := by
    change last axis = first axis + (last axis - first axis) * 1
    ring1
  have compared := segment_motion_gap volume backward ready proper faces split start finish within
    (left.ofEqualCoordinates firstSame) (right.ofEqualCoordinates lastSame) gap nonnegative close depth axis
  rw [← locationMotion_retag volume backward ready left firstSame depth axis,
    ← locationMotion_retag volume backward ready right lastSame depth axis] at compared
  exact compared.trans_eq (by
    change (1 - 0 : Rational) * _ + _ = _
    ring1)

/-- The sampled forward ambient map varies linearly in Cartesian distance, plus its finite-depth dyadic allowance. -/
public theorem movePoint_spatial_gap (volume : SectionVolume equation partition)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (faces : CheckedFaces partition)
    (start : box.Contains first) (finish : box.Contains last)
    (gap : Rational) (nonnegative : 0 ≤ gap) (close : ∀ axis, Fraction.abs (last axis - first axis) ≤ gap)
    (depth : Nat) (axis : Fin 3) :
    Fraction.abs ((volume.movePoint ready proper first start depth).val axis -
      (volume.movePoint ready proper last finish depth).val axis) ≤
      volume.motionSpatialRate ready axis * gap + (1 / 2 : Rational) ^ depth * volume.motionDepthRate ready axis :=
  point_motion_gap volume false ready proper faces start finish gap nonnegative close depth axis

/-- The sampled inverse ambient map obeys the same Cartesian and finite-depth allowances. -/
public theorem unmovePoint_spatial_gap (volume : SectionVolume equation partition)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (faces : CheckedFaces partition)
    (start : box.Contains first) (finish : box.Contains last)
    (gap : Rational) (nonnegative : 0 ≤ gap) (close : ∀ axis, Fraction.abs (last axis - first axis) ≤ gap)
    (depth : Nat) (axis : Fin 3) :
    Fraction.abs ((volume.unmovePoint ready proper first start depth).val axis -
      (volume.unmovePoint ready proper last finish depth).val axis) ≤
      volume.motionSpatialRate ready axis * gap + (1 / 2 : Rational) ^ depth * volume.motionDepthRate ready axis :=
  point_motion_gap volume true ready proper faces start finish gap nonnegative close depth axis

end Purelib.Geometry.Surfaces.Implicit.SectionVolume
