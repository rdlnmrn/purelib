module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.TriangleProjectionRadial
import Purelib.Geometry.Space.Box.Partition.Segment
import Purelib.Data.Fin.Check
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Space.Tetrahedron.Fiber.Edge
import Purelib.Geometry.Space.Tetrahedron.Fiber.Section.Coordinates
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.SegmentZero.Monotone
import Purelib.Polynomial.Geometry.Grid.AxisWalks
import Purelib.Tactic.Ring

/-! # Uniqueness on positive rays through a checked sampled section -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume.RadialCenter

open Purelib.Data.Fin (Check divNat modNat divNat_mkDivMod modNat_mkDivMod)
open Purelib.Data.List.Membership (getElem_of_mem)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions renaming Interval → ClockCell
open Purelib.Geometry.Space
open Purelib.Geometry.Space.Box.Partition
open Tetrahedra (CheckedFaces Index Location)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Geometry.Grid.AxisWalks (IncreasingWalk)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {partition : box.Partition} {equation : Sparse Rational 3}
  {volume : SectionVolume equation partition} {center : Vector3 Rational}

/-- Every original tetrahedron carrying a sampled zero has strictly negative extension at the common centre. -/
public def Admitted (volume : SectionVolume equation partition) (center : Vector3 Rational) : Prop :=
  ∀ {point : Fin 3 → Rational} (place : Location partition point), volume.affineValue place = 0 →
    volume.affineExtension place.1 place.2.index (spatialCoordinate center) < 0

/-- A tetrahedron passes if its vertices have a strict common sign or its affine extension admits the centre. -/
public def Cell (volume : SectionVolume equation partition) (center : Vector3 Rational)
    (cell : Index partition) : Prop :=
  let values := ((volume.get (divNat cell)).get (modNat cell)).readings.value
  (∀ vertex, 0 < values vertex) ∨ (∀ vertex, values vertex < 0) ∨
    volume.affineExtension (divNat cell) (modNat cell) (spatialCoordinate center) < 0

/-- Test the original finite indexed tetrahedra and retain a failing occurrence with its refutation. -/
public def inspect (volume : SectionVolume equation partition) (center : Vector3 Rational) :
    Check (Cell volume center) := by
  letI : DecidablePred (Cell volume center) := fun cell => by
    unfold Cell
    infer_instance
  exact Check.check _

/-- The checked alternatives imply a negative centre reading whenever a sampled zero is actually present. -/
public theorem admitted (checked : ∀ cell, Cell volume center cell) : Admitted volume center := by
  intro point place zero
  let cell := Fin.mkDivMod place.1 place.2.index
  have result := checked cell
  unfold Cell at result
  dsimp only at result
  rw [show divNat cell = place.1 from divNat_mkDivMod _ _,
    show modNat cell = place.2.index from modNat_mkDivMod _ _] at result
  let values := ((volume.get place.1).get place.2.index).readings.value
  rcases result with positive | negative | below
  · have signed := place.2.barycentric.affine_positive_of_all values positive
    exact (signed.ne' zero).elim
  · have signed := place.2.barycentric.affine_negative_of_all values negative
    exact (signed.ne zero).elim
  · exact below

/-- A refused original occurrence contains an actual sampled zero and has nonnegative centre extension.

If a sampled vertex is already zero, use its original vertex weights.
Otherwise the two original sign checks give a strictly sign-changing
edge and its exact affine zero.
-/
public theorem not_admitted_of_refused {cell : Index partition} (refused : ¬ Cell volume center cell) :
    ¬ Admitted volume center := by
  let leaf := divNat cell
  let index := modNat cell
  let child := partition.leaves.get leaf
  let values := ((volume.get leaf).get index).readings.value
  have nonnegative : ¬ volume.affineExtension leaf index (spatialCoordinate center) < 0 :=
    fun below => refused (.inr (.inr below))
  intro ready
  have impossible (weights : Tetrahedron.Barycentric) (zero : weights.affine values = 0) : False := by
    let point := weights.position (child.tetrahedronVertices index)
    have reads : point = ⟨spatialCoordinate point 0, spatialCoordinate point 1, spatialCoordinate point 2⟩ := by
      cases point
      rfl
    let place : Location partition (spatialCoordinate point) := ⟨leaf, ⟨index, weights, reads⟩⟩
    exact nonnegative (ready place zero)
  match Check.check (fun vertex => 0 < values vertex) with
  | .valid positive => exact refused (.inl positive)
  | .invalid low notPositive =>
    match Check.check (fun vertex => values vertex < 0) with
    | .valid negative => exact refused (.inr (.inl negative))
    | .invalid high notNegative =>
      if atLow : values low = 0 then
        exact impossible (.vertex low) ((Tetrahedron.Barycentric.vertex_affine low values).trans atLow)
      else if atHigh : values high = 0 then
        exact impossible (.vertex high) ((Tetrahedron.Barycentric.vertex_affine high values).trans atHigh)
      else
        let labels := fun vertex => decide (0 < values vertex)
        have negative : values low < 0 := ⟨Arithmetic.le_of_not_gt_direct notPositive,
          fun inverse => atLow (Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct notPositive) inverse)⟩
        have positive : 0 < values high := ⟨Arithmetic.le_of_not_gt_direct notNegative,
          fun inverse => atHigh (Basic.le_antisymm _ _ inverse (Arithmetic.le_of_not_gt_direct notNegative))⟩
        have lo : labels low = false := decide_eq_false notPositive
        have hi : labels high = true := decide_eq_true positive
        exact impossible (Tetrahedron.Fiber.affineEdgePoint low high lo hi values negative positive)
          (Tetrahedron.Fiber.affineEdgePoint_eval low high lo hi values negative positive)

/-- The finite cell checks characterize the centre condition on actual original sampled zeros. -/
public theorem all_cells_iff : (∀ cell, Cell volume center cell) ↔ Admitted volume center := by
  refine ⟨admitted, fun ready => ?_⟩
  match inspect volume center with
  | .valid all => exact all
  | .invalid _ refused => exact (not_admitted_of_refused refused ready).elim

/-- A retained tetrahedral location belongs to its original enclosing box. -/
private theorem location_inside {point : Fin 3 → Rational} (place : Location partition point) : box.Contains point := by
  let child := partition.leaves.get place.1
  let weight := place.2.barycentric
  let coord (axis : Fin 3) := weight.affine (child.tetrahedronCoordinate place.2.index axis)
  have physical : (⟨coord 0, coord 1, coord 2⟩ : Vector3 Rational) = ⟨point 0, point 1, point 2⟩ :=
    (child.tetrahedron_position_eq place.2.index weight).symm.trans place.2.readback
  have reads (axis : Fin 3) : coord axis = point axis := by
    have same := congrArg (fun v : Vector3 Rational => spatialCoordinate v axis) physical
    simpa only [spatialCoordinate_assembled] using same
  apply (partition.leaf_refines (List.getElem_mem place.1.isLt)).contains
  intro axis
  exact reads axis ▸ child.tetrahedron_contains place.2.index weight axis

/-- Start and finish parameters of a normalized segment stay on the same original ray. -/
private theorem raySegment (center direction : Fin 3 → Rational) (near far time : Rational) (axis : Fin 3) :
    Box.segmentPoint (pointOnLine center direction near) (pointOnLine center direction far) time axis =
      pointOnLine center direction (near + (far - near) * time) axis := by
  unfold Box.segmentPoint pointOnLine
  ring1

/-- A nonnegative affine reading at a positive clock becomes positive at any larger clock in this piece.

A slope that is not positive could end nonpositive only by producing
an exact zero between the displayed clocks. The centre test for such a
zero would force the original earlier reading to be negative.
-/
private theorem advance {constant slope near far : Rational}
    (nearPositive : 0 < near) (ordered : near < far) (nonnegative : 0 ≤ constant + near * slope)
    (belowAtZero : ∀ clock, near ≤ clock → clock ≤ far → constant + clock * slope = 0 → constant < 0) :
    0 < constant + far * slope := by
  by_cases rises : 0 < slope
  · exact nonnegative.trans_lt (Arithmetic.add_lt_add_left_direct
      (Arithmetic.mul_lt_mul_of_pos_right_direct ordered rises) constant)
  · have slopeNonpositive : slope ≤ 0 := Arithmetic.le_of_not_gt_direct rises
    have nearNonpositive := Arithmetic.mul_le_mul_of_nonneg_left_direct slopeNonpositive nearPositive.le
    rw [mul_zero] at nearNonpositive
    have belowStart : constant + near * slope ≤ constant :=
      (Arithmetic.add_le_add_direct (Basic.le_refl _) nearNonpositive).trans_eq (add_zero _)
    have centerNonnegative : 0 ≤ constant := nonnegative.trans belowStart
    have noZero (clock : Rational) (lower : near ≤ clock) (upper : clock ≤ far) :
        constant + clock * slope ≠ 0 := fun zero => (belowAtZero clock lower upper zero).2 centerNonnegative
    apply Arithmetic.lt_of_not_ge_direct
    intro lastNonpositive
    by_cases flat : slope = 0
    · have exactly : constant = 0 := Basic.le_antisymm _ _ (by simpa only [flat, mul_zero, add_zero]
        using lastNonpositive) centerNonnegative
      exact noZero near (Basic.le_refl _) ordered.le (by rw [flat, exactly, mul_zero, add_zero])
    · have falling : slope < 0 := ⟨slopeNonpositive, fun other => flat (Basic.le_antisymm _ _ slopeNonpositive other)⟩
      let divisor := -slope
      have positive : 0 < divisor := by simpa only [neg_zero] using Arithmetic.neg_lt_neg_direct falling
      let root := constant / divisor
      have lower : near ≤ root := (Field.le_div_iff_pos positive).mpr (by
        have moved := Arithmetic.add_le_add_right_direct nonnegative (near * divisor)
        have collapse : constant + near * slope + near * divisor = constant := by unfold divisor; ring1
        simpa only [zero_add, collapse] using moved)
      have upper : root ≤ far := (Field.div_le_iff_pos positive).mpr (by
        have moved := Arithmetic.add_le_add_right_direct lastNonpositive (far * divisor)
        have collapse : constant + far * slope + far * divisor = constant := by unfold divisor; ring1
        simpa only [zero_add, collapse] using moved)
      have zero : constant + root * slope = 0 := by
        have clears := Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne constant divisor positive.ne'
        change root * divisor = constant at clears
        rw [← clears]
        unfold divisor
        ring1
      exact noZero root lower upper zero

/-- An actual segment piece has the original sampled affine level along the original ray. -/
private theorem pieceValue_ray (volume : SectionVolume equation partition) (proper : box.Proper)
    (origin direction : Fin 3 → Rational) (near far : Rational) {interval : ClockCell}
    (piece : SegmentPiece partition (pointOnLine origin direction near) (pointOnLine origin direction far) interval)
    (time : Rational) (lower : interval.lower ≤ time) (upper : time ≤ interval.upper) :
    volume.affineValue (piece.location proper time lower upper) =
      volume.affineExtension (divNat piece.cell) (modNat piece.cell) origin + (near + (far - near) * time) *
        volume.affineDirectionalSlope (divNat piece.cell) (modNat piece.cell) direction := by
  let place := piece.location proper time lower upper
  let clock := near + (far - near) * time
  let onRay := place.ofEqualCoordinates (raySegment origin direction near far time)
  have same : volume.affineValue place = volume.affineValue onRay := rfl
  rw [same]
  have observed : volume.affineExtension (divNat piece.cell) (modNat piece.cell)
      (pointOnLine origin direction clock) = volume.affineValue onRay :=
    volume.affineExtension_eq_value proper (divNat piece.cell) onRay.2
  rw [← observed]
  have changeOnLine := volume.affineExtension_direction (divNat piece.cell) (modNat piece.cell)
    origin direction clock
  have changeBack := congrArg (fun value =>
    volume.affineExtension (divNat piece.cell) (modNat piece.cell) origin + value) changeOnLine
  calc
    _ = volume.affineExtension (divNat piece.cell) (modNat piece.cell) origin +
      (volume.affineExtension (divNat piece.cell) (modNat piece.cell) (pointOnLine origin direction clock) -
        volume.affineExtension (divNat piece.cell) (modNat piece.cell) origin) := by ring1
    _ = _ := changeBack

/-- Strict sign obtained on one interval persists along the remaining actual clock walk. -/
private theorem walk_positive {intervals : List ClockCell} {domain : Interval}
    (observe : (time : Rational) → domain.Contains time → Rational)
    (pay : ∀ interval ∈ intervals, ∀ (lower : domain.Contains interval.lower) (upper : domain.Contains interval.upper),
      0 ≤ observe interval.lower lower → 0 < observe interval.upper upper) :
    {left right : Rational} → (walk : IncreasingWalk intervals left right) →
    (start : domain.Contains left) → (finish : domain.Contains right) →
    0 ≤ observe left start → (left < right ∨ 0 < observe left start) → 0 < observe right finish
  | _, _, .nil _, _, _, _, .inl impossible => (impossible.2 (Basic.le_refl _)).elim
  | _, _, .nil _, _, _, _, .inr positive => positive
  | _, _, .cons interval member tail, start, finish, nonnegative, _ =>
    let middle : domain.Contains interval.upper := ⟨start.1.trans interval.ordered.le, tail.ordered.trans finish.2⟩
    let positive := pay interval member start middle nonnegative
    walk_positive observe pay tail middle finish positive.le (.inr positive)

/-- Two ordered distinct positive clocks on the same ray cannot both be sampled zeros. -/
private theorem orderedZeros_impossible (proper : box.Proper) (faces : CheckedFaces partition)
    (ready : Admitted volume center) (direction : Fin 3 → Rational) {near far : Rational}
    (positive : 0 < near) (ordered : near < far)
    (first : Location partition (pointOnLine (spatialCoordinate center) direction near))
    (last : Location partition (pointOnLine (spatialCoordinate center) direction far))
    (firstZero : volume.affineValue first = 0) (lastZero : volume.affineValue last = 0) : False := by
  let origin := spatialCoordinate center
  let start := pointOnLine origin direction near
  let finish := pointOnLine origin direction far
  let domain : Interval := ⟨0, 1, by decide +kernel⟩
  have within : 0 ≤ domain.lower ∧ domain.upper ≤ 1 := ⟨Basic.le_refl _, Basic.le_refl _⟩
  have width : domain.lower < domain.upper := by decide +kernel
  let split := partition.splitSegment proper start finish (location_inside first) (location_inside last)
    domain width within
  let observe (time : Rational) (inside : domain.Contains time) :=
    volume.affineValue (split.locateClock proper time inside)
  let clock (time : Rational) := near + (far - near) * time
  have delta : 0 < far - near := Arithmetic.sub_pos_direct ordered
  have clockPositive (time : Rational) (nonnegative : 0 ≤ time) : 0 < clock time := by
    exact Arithmetic.add_pos_of_pos_of_nonneg_direct positive
      (Arithmetic.mul_nonneg_direct delta.le nonnegative)
  have clockOrdered {first last : Rational} (less : first < last) : clock first < clock last := by
    apply Arithmetic.add_lt_add_left_direct
    exact Arithmetic.mul_lt_mul_of_pos_left_direct delta less
  have paid (interval : ClockCell) (member : interval ∈ split.clocks.intervals)
      (lower : domain.Contains interval.lower) (upper : domain.Contains interval.upper)
      (nonnegative : 0 ≤ observe interval.lower lower) : 0 < observe interval.upper upper := by
    obtain ⟨index, bounded, original⟩ := getElem_of_mem member
    let occurrence : Fin split.clocks.intervals.length := ⟨index, bounded⟩
    change split.clocks.intervals.get occurrence = interval at original
    cases original
    let interval := split.clocks.intervals.get occurrence
    let piece := split.pieces.get occurrence
    let constant := volume.affineExtension (divNat piece.cell) (modNat piece.cell) origin
    let slope := volume.affineDirectionalSlope (divNat piece.cell) (modNat piece.cell) direction
    let lowerPlace := piece.location proper interval.lower (Basic.le_refl _) interval.ordered.le
    let upperPlace := piece.location proper interval.upper interval.ordered.le (Basic.le_refl _)
    have lowerRead : observe interval.lower lower = constant + clock interval.lower * slope :=
      (volume.affineValue_agrees faces proper _ lowerPlace).trans
        (pieceValue_ray volume proper origin direction near far piece _ _ _)
    have upperRead : observe interval.upper upper = constant + clock interval.upper * slope :=
      (volume.affineValue_agrees faces proper _ upperPlace).trans
        (pieceValue_ray volume proper origin direction near far piece _ _ _)
    rw [lowerRead] at nonnegative
    rw [upperRead]
    apply advance (clockPositive _ lower.1) (clockOrdered interval.ordered) nonnegative
    intro rayClock earlier later zero
    let time := (rayClock - near) / (far - near)
    have lowerMul := Arithmetic.sub_le_sub_right_direct earlier near
    have upperMul := Arithmetic.sub_le_sub_right_direct later near
    have lowerInside : interval.lower ≤ time := (Field.le_div_iff_pos delta).mpr (by
      exact (show interval.lower * (far - near) = clock interval.lower - near by unfold clock; ring1).trans_le lowerMul)
    have upperInside : time ≤ interval.upper := (Field.div_le_iff_pos delta).mpr (by
      exact upperMul.trans_eq (show clock interval.upper - near = interval.upper * (far - near) by unfold clock; ring1))
    have readsClock : clock time = rayClock := by
      unfold clock time
      rw [mul_comm (far - near), Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ delta.ne']
      ring1
    let place := piece.location proper time lowerInside upperInside
    have placeZero : volume.affineValue place = 0 := by
      rw [pieceValue_ray volume proper origin direction near far piece time lowerInside upperInside]
      change constant + clock time * slope = 0
      exact readsClock.symm ▸ zero
    exact ready place placeZero
  have atStart : domain.Contains domain.lower := ⟨Basic.le_refl _, width.le⟩
  have atFinish : domain.Contains domain.upper := ⟨width.le, Basic.le_refl _⟩
  let firstPlace : Location partition (Box.segmentPoint start finish domain.lower) :=
    first.ofEqualCoordinates (fun axis => by dsimp only [domain, Box.segmentPoint, start]; ring1)
  let lastPlace : Location partition (Box.segmentPoint start finish domain.upper) :=
    last.ofEqualCoordinates (fun axis => by dsimp only [domain, Box.segmentPoint, finish]; ring1)
  have startZero : observe domain.lower atStart = 0 :=
    (volume.affineValue_agrees faces proper _ firstPlace).trans firstZero
  have finishZero : observe domain.upper atFinish = 0 :=
    (volume.affineValue_agrees faces proper _ lastPlace).trans lastZero
  have nonnegative : 0 ≤ observe domain.lower atStart := startZero.symm ▸ Basic.le_refl 0
  have reached := walk_positive observe paid split.clocks.walk atStart atFinish nonnegative (.inl width)
  exact reached.ne' finishZero

/-- Any two positive sampled-zero placements on one original ray have the same exact clock.

The proof splits the segment between the two actual target placements.
The centre need not be in either of their owning tetrahedra or in the
ambient box. Checked original intersections identify adjacent readings.
-/
public theorem clock_eq (proper : box.Proper) (faces : CheckedFaces partition)
    (ready : Admitted volume center) (direction : Fin 3 → Rational) {first last : Rational}
    (firstPositive : 0 < first) (lastPositive : 0 < last)
    (before : Location partition (pointOnLine (spatialCoordinate center) direction first))
    (after : Location partition (pointOnLine (spatialCoordinate center) direction last))
    (beforeZero : volume.affineValue before = 0) (afterZero : volume.affineValue after = 0) : first = last := by
  rcases Basic.le_total first last with forward | backward
  · by_cases eq : first = last
    · exact eq
    · have strict : first < last := ⟨forward, fun inverse => eq (Basic.le_antisymm _ _ forward inverse)⟩
      exact (orderedZeros_impossible proper faces ready direction firstPositive strict before after beforeZero
        afterZero).elim
  · by_cases eq : first = last
    · exact eq
    · have strict : last < first := ⟨backward, fun inverse => eq (Basic.le_antisymm _ _ inverse backward)⟩
      exact (orderedZeros_impossible proper faces ready direction lastPositive strict after before afterZero
        beforeZero).elim

end Purelib.Geometry.Surfaces.Implicit.SectionVolume.RadialCenter

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume.RadialCorner

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (CheckedFaces Location)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {partition : box.Partition} {equation : Sparse Rational 3}
  {volume : SectionVolume equation partition} {center : Vector3 Rational}

/-- Original occurrences of the same source point have identical accepted target coordinates.

The two retained target tetrahedra can be different. Global centre
admission identifies the two exact positive clocks on the common ray.
-/
public theorem agrees (proper : box.Proper) (faces : CheckedFaces partition)
    (ready : RadialCenter.Admitted volume center)
    {firstLeaf lastLeaf : Fin partition.leaves.length} {firstIndex lastIndex : Fin 6}
    {firstCell : RadialCell volume center firstLeaf firstIndex} {lastCell : RadialCell volume center lastLeaf lastIndex}
    {first last : Fin 3 → Rational} (before : RadialCorner firstCell first) (after : RadialCorner lastCell last)
    (same : ∀ axis, first axis = last axis) (axis : Fin 3) : before.point axis = after.point axis := by
  let direction := radialDirection center first
  let firstPlace : Location partition before.point := ⟨firstLeaf, before.target⟩
  let lastPlace : Location partition after.point := ⟨lastLeaf, after.target⟩
  let aligned : Location partition (pointOnLine (spatialCoordinate center) direction after.step.val) :=
    lastPlace.ofEqualCoordinates (fun coordinate => by
      unfold point direction pointOnLine radialDirection
      rw [same coordinate])
  have clock := RadialCenter.clock_eq proper faces ready direction before.step_pos after.step_pos
    firstPlace aligned before.zero after.zero
  rw [point, point, pointOnLine, pointOnLine, radialDirection, radialDirection, clock, same axis]

end Purelib.Geometry.Surfaces.Implicit.SectionVolume.RadialCorner
