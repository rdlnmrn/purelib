module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.Collar
import Purelib.Data.Fin
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.List.Maximum
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.Clearance
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.Clock.Stability
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.SharedFace
import Purelib.Polynomial.Geometry.Grid.AxisWalks.Distance
import Purelib.Tactic.Ring

/-! # Root samples on the finite collar of the original affine section -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume

open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.List.Membership (getElem_of_mem)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.Rat
open Bounds.Abs (abs_of_nonpositive)
open Fraction (Rational)
open Fraction.Order
open List.Maximum (nonnegativeMaximum le_nonnegativeMaximum_of_mem nonnegativeMaximum_nonneg)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions renaming Interval → ClockCell
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.Polynomial.Multivariate (Sparse)
open TetrahedronInspection
open MixedAttempt.Admitted (sampleEndpointRate sampleDepthRate)

variable {box : Box} {partition : box.Partition} {equation : Sparse Rational 3}
  {first last : Fin 3 → Rational} {cell : ClockCell} {domain : Interval}

/-- A mixed original cell's two root-sample coefficients, including its selected mass floor. -/
private def cellLiftRates {child : Box} {index : Fin 6}
    (inspection : Inspection equation child index) (residual velocity : Rational) (axis : Fin 3) :
    Rational × Rational :=
  match inspection with
  | .mixed _ attempt => ((2 * velocity / attempt.affineMassFloor residual) * sampleEndpointRate attempt axis,
      sampleDepthRate attempt axis)
  | .gridZero _ _ _ | .oneSide _ _ _ _ _ => (0, 0)

/-- The greatest checked cell contribution to the root-sample gap rate at half the affine clearance. -/
public def liftGapRate (volume : SectionVolume equation partition) (clearance : volume.Clearance)
    (axis : Fin 3) : Rational :=
  nonnegativeMaximum (List.ofFn fun cell : Tetrahedra.Index partition =>
    let child := partition.leaves.get (divNat cell)
    let index := modNat cell
    (cellLiftRates ((volume.get (divNat cell)).get index) (clearance.margin / 2)
      (child.tetrahedronWeightSlopeRate index) axis).1)

/-- The finite gap rate is nonnegative. -/
public theorem liftGapRate_nonneg (volume : SectionVolume equation partition) (clearance : volume.Clearance)
    (axis : Fin 3) : 0 ≤ volume.liftGapRate clearance axis :=
  nonnegativeMaximum_nonneg _

/-- The largest finite-depth error coefficient of a single original cell. -/
private def localDepthRate (volume : SectionVolume equation partition) (axis : Fin 3) : Rational :=
  nonnegativeMaximum (List.ofFn fun cell : Tetrahedra.Index partition =>
    (cellLiftRates ((volume.get (divNat cell)).get (modNat cell)) 0 0 axis).2)

/-- The uniform original clip count pays the sum of bracket errors at a common depth. -/
public def liftDepthRate (volume : SectionVolume equation partition) (axis : Fin 3) : Rational :=
  ((2 * (partition.leaves.length * 6) + 1 : Nat) : Rational) * volume.localDepthRate axis

/-- The full finite-depth error coefficient is nonnegative. -/
public theorem liftDepthRate_nonneg (volume : SectionVolume equation partition) (axis : Fin 3) :
    0 ≤ volume.liftDepthRate axis :=
  Arithmetic.mul_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _))
    (nonnegativeMaximum_nonneg _)

/-- Two checked crossings of one original inspection compare their lower root samples. -/
private theorem sameCellSampleDistance {child : Box} {index : Fin 6} {inspection : Inspection equation child index}
    {left right : Barycentric} (before : inspection.CrossingAt left) (after : inspection.CrossingAt right)
    (floor : Rational) (positive : 0 < floor) (firstMass : floor ≤ left.mass inspection.readings.label false)
    (lastMass : floor ≤ left.mass inspection.readings.label true) (depth : Nat) (axis : Fin 3) :
    let values := child.tetrahedronCoordinate index axis
    Fraction.abs ((before.admitted.lowerSample left before.mixed depth).affine values -
      (after.admitted.lowerSample right after.mixed depth).affine values) ≤
      (2 * left.weightDistance right / floor) * sampleEndpointRate before.attempt axis +
        (1 / 2 : Rational) ^ depth * sampleDepthRate before.attempt axis := by
  let first := before.attempt
  let last := after.attempt
  have same : first = last := before.attempt_eq after
  let moved (first last : MixedAttempt inspection.readings) (same : first = last)
      (leftReady : first.Admitted) (rightReady : last.Admitted) :
      let values := child.tetrahedronCoordinate index axis
      Fraction.abs ((leftReady.lowerSample left before.mixed depth).affine values -
        (rightReady.lowerSample right after.mixed depth).affine values) ≤
        (2 * left.weightDistance right / floor) * sampleEndpointRate first axis +
          (1 / 2 : Rational) ^ depth * sampleDepthRate first axis := by
    cases same
    exact leftReady.lowerSample_distance left right before.mixed after.mixed
      floor positive firstMass lastMass depth axis
  exact moved first last same before.admitted after.admitted

/-- The root samples of an original collar piece have the checked local gap and finite-depth bound. -/
private theorem pieceSampleDistance (volume : SectionVolume equation partition)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (clearance : volume.Clearance)
    (piece : SegmentPiece partition first last cell)
    (bounded : ∀ time, ∀ lower : cell.lower ≤ time, ∀ upper : time ≤ cell.upper,
      Fraction.abs (volume.affineValue (piece.location proper time lower upper)) ≤ clearance.margin / 2)
    (gap : Rational) (gapNonneg : 0 ≤ gap) (close : ∀ axis, Fraction.abs (last axis - first axis) ≤ gap)
    (depth : Nat) (axis : Fin 3) :
    let leftBound := (bounded cell.lower (Basic.le_refl _) cell.ordered.le).trans_lt
      (Field.half_lt_self clearance.positive)
    let rightBound := (bounded cell.upper cell.ordered.le (Basic.le_refl _)).trans_lt
      (Field.half_lt_self clearance.positive)
    let left := volume.affineFiber ready clearance (piece.location proper cell.lower (Basic.le_refl _)
      cell.ordered.le) leftBound
    let right := volume.affineFiber ready clearance (piece.location proper cell.upper cell.ordered.le
      (Basic.le_refl _)) rightBound
    Fraction.abs (left.lowerSample depth axis - right.lowerSample depth axis) ≤
      (cell.upper - cell.lower) * (volume.liftGapRate clearance axis * gap) +
        (1 / 2 : Rational) ^ depth * volume.localDepthRate axis := by
  dsimp only
  let leaf := divNat piece.cell
  let index := modNat piece.cell
  let child := partition.leaves.get leaf
  let inspection := (volume.get leaf).get index
  let residual := clearance.margin / 2
  let lower := piece.location proper cell.lower (Basic.le_refl _) cell.ordered.le
  let upper := piece.location proper cell.upper cell.ordered.le (Basic.le_refl _)
  let left := volume.affineFiber ready clearance lower
    ((bounded cell.lower (Basic.le_refl _) cell.ordered.le).trans_lt (Field.half_lt_self clearance.positive))
  let right := volume.affineFiber ready clearance upper
    ((bounded cell.upper cell.ordered.le (Basic.le_refl _)).trans_lt (Field.half_lt_self clearance.positive))
  let point := lower.2.barycentric
  let final := upper.2.barycentric
  let before : inspection.CrossingAt point := left.crossing
  let after : inspection.CrossingAt final := right.crossing
  let attempt := before.attempt
  let floor := attempt.affineMassFloor residual
  let width := cell.upper - cell.lower
  let dyadic := (1 / 2 : Rational) ^ depth
  have widthNonneg : 0 ≤ width := Arithmetic.sub_nonneg_direct cell.ordered.le
  have dyadicNonneg : 0 ≤ dyadic := Arithmetic.pow_nonneg_direct (by decide +kernel) _
  have marginEq : inspection.clearance = min (-attempt.firstRange.range.upper) attempt.lastRange.range.lower :=
    (congrArg Inspection.clearance before.original).trans (Inspection.clearance_mixed inspection.readings attempt)
  have localMargin := (clearance.le_cell leaf index).trans_eq marginEq
  have positive : 0 < floor := attempt.affineMassFloor_pos before.admitted
    ((Field.half_lt_self clearance.positive).trans_le localMargin)
  have mass := attempt.affineMassFloor_le before.admitted point before.mixed residual
    (bounded cell.lower (Basic.le_refl _) cell.ordered.le)
  have sameCell := sameCellSampleDistance before after floor positive mass.1 mass.2 depth axis
  dsimp only at sameCell
  have weight : point.weightDistance final = width * piece.weightSlopeSum := by
    have ordered : cell.lower ≤ cell.upper := cell.ordered.le
    have nonpositive := Arithmetic.sub_le_sub_right_direct ordered cell.upper
    rw [sub_self] at nonpositive
    change (piece.locate proper cell.lower (Basic.le_refl _) cell.ordered.le).val.barycentric.weightDistance
      (piece.locate proper cell.upper cell.ordered.le (Basic.le_refl _)).val.barycentric = _
    rw [piece.weightDistance_eq, abs_of_nonpositive nonpositive]
    exact congrArg (fun clock => clock * piece.weightSlopeSum) (by change -(cell.lower - cell.upper) = _; ring1)
  let velocity := child.tetrahedronWeightSlopeRate index
  let endpointRate := sampleEndpointRate attempt axis
  have endpointNonneg : 0 ≤ endpointRate := before.admitted.sampleEndpointRate_nonneg axis
  have gapEq : (cellLiftRates inspection residual velocity axis).1 = (2 * velocity / floor) * endpointRate :=
    congrArg (fun inspected => (cellLiftRates inspected residual velocity axis).1) before.original
  have depthEq : (cellLiftRates inspection 0 0 axis).2 = sampleDepthRate attempt axis :=
    congrArg (fun inspected => (cellLiftRates inspected 0 0 axis).2) before.original
  have gapCap : (2 * velocity / floor) * endpointRate ≤ volume.liftGapRate clearance axis := gapEq.symm.trans_le
    (le_nonnegativeMaximum_of_mem (mem_ofFn.mpr ⟨piece.cell, rfl⟩))
  have depthCap : sampleDepthRate attempt axis ≤ volume.localDepthRate axis := depthEq.symm.trans_le
    (le_nonnegativeMaximum_of_mem (mem_ofFn.mpr ⟨piece.cell, rfl⟩))
  have movement :
      (2 * point.weightDistance final / floor) * endpointRate ≤
        width * (volume.liftGapRate clearance axis * gap) := by
    rw [weight]
    have slope := piece.weightSlopeSum_le proper gap close
    have weightBound := Arithmetic.mul_le_mul_of_nonneg_left_direct slope widthNonneg
    calc
      _ ≤ (2 * (width * (velocity * gap)) / floor) * endpointRate :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct
          (Field.divide_mono (Arithmetic.mul_le_mul_of_nonneg_left_direct weightBound (by decide +kernel)) positive)
          endpointNonneg
      _ = width * (((2 * velocity / floor) * endpointRate) * gap) := by
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1
      _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.mul_le_mul_of_nonneg_right_direct gapCap gapNonneg) widthNonneg
  have allowance := Arithmetic.add_le_add_direct movement
    (Arithmetic.mul_le_mul_of_nonneg_left_direct depthCap dyadicNonneg)
  change Fraction.abs (left.lowerSample depth axis - right.lowerSample depth axis) ≤ _
  rw [left.lowerSample_eq, right.lowerSample_eq]
  exact sameCell.trans allowance

/-- Finite root samples agree with a global Lipschitz bound along the exact affine collar.

The original clipped segment identifies every intermediate tetrahedron.
Each closed piece is paid by the same half-clearance, and the retained
common faces identify the root samples at its joints. The remaining
dyadic error accounts for the finite number of original pieces.
-/
public theorem segment_liftDistance (volume : SectionVolume equation partition)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (clearance : volume.Clearance)
    (faces : Tetrahedra.CheckedFaces partition) (split : SegmentSplit partition first last domain)
    (start : box.Contains first) (finish : box.Contains last) (within : 0 ≤ domain.lower ∧ domain.upper ≤ 1)
    (bounded : ∀ time, domain.Contains time →
      ∀ location : Tetrahedra.Location partition (Box.segmentPoint first last time),
        Fraction.abs (volume.affineValue location) ≤ clearance.margin / 2)
    (left : FiberLocation volume (Box.segmentPoint first last domain.lower))
    (right : FiberLocation volume (Box.segmentPoint first last domain.upper))
    (gap : Rational) (gapNonneg : 0 ≤ gap) (close : ∀ axis, Fraction.abs (last axis - first axis) ≤ gap)
    (depth : Nat) (axis : Fin 3) :
    Fraction.abs (left.lowerSample depth axis - right.lowerSample depth axis) ≤
      domain.width * (volume.liftGapRate clearance axis * gap) +
        (1 / 2 : Rational) ^ depth * volume.liftDepthRate axis := by
  let bounds : Interval.Bounds := ⟨domain.lower, domain.upper, domain.valid⟩
  let locate (time : Rational) (inside : bounds.Contains time) :=
    let found := Tetrahedra.locate partition proper (Box.segmentPoint first last time)
      (box.segmentPoint_contains start finish (within.1.trans inside.1) (inside.2.trans within.2))
    volume.affineFiber ready clearance found
      ((bounded time inside found).trans_lt (Field.half_lt_self clearance.positive))
  let observation := fun time inside => (locate time inside).lowerSample depth axis
  let rate := volume.liftGapRate clearance axis * gap
  let error := (1 / 2 : Rational) ^ depth * volume.localDepthRate axis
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
    have small (time : Rational) (after : stored.lower ≤ time) (before : time ≤ stored.upper) :
        Fraction.abs (volume.affineValue (piece.location proper time after before)) ≤ clearance.margin / 2 :=
      bounded time ⟨lower.1.trans after, before.trans upper.2⟩ _
    have margin := Field.half_lt_self clearance.positive
    let left := volume.affineFiber ready clearance
      (piece.location proper stored.lower (Basic.le_refl _) stored.ordered.le)
      ((small _ (Basic.le_refl _) stored.ordered.le).trans_lt margin)
    let right := volume.affineFiber ready clearance
      (piece.location proper stored.upper stored.ordered.le (Basic.le_refl _))
      ((small _ stored.ordered.le (Basic.le_refl _)).trans_lt margin)
    have firstEq := FiberLocation.sharedLowerSample faces proper (locate stored.lower lower) left depth axis
    have lastEq := FiberLocation.sharedLowerSample faces proper (locate stored.upper upper) right depth axis
    change Fraction.abs ((locate stored.lower lower).lowerSample depth axis -
      (locate stored.upper upper).lowerSample depth axis) ≤ _
    rw [firstEq, lastEq]
    exact volume.pieceSampleDistance ready proper clearance piece small gap gapNonneg close depth axis
  let firstInside : bounds.Contains domain.lower := ⟨Basic.le_refl _, domain.valid⟩
  let lastInside : bounds.Contains domain.upper := ⟨domain.valid, Basic.le_refl _⟩
  have traveled := split.clocks.walk.observation_distance observation rate error paid firstInside lastInside
  have firstEq := FiberLocation.sharedLowerSample faces proper left (locate domain.lower firstInside) depth axis
  have lastEq := FiberLocation.sharedLowerSample faces proper right (locate domain.upper lastInside) depth axis
  have nonnegative : 0 ≤ error := Arithmetic.mul_nonneg_direct
    (Arithmetic.pow_nonneg_direct (by decide +kernel) _) (nonnegativeMaximum_nonneg _)
  have count := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Fraction.Cast.Order.natCast_le_direct split.walk_length_le) nonnegative
  rw [firstEq, lastEq]
  exact traveled.trans ((Arithmetic.add_le_add_direct (Basic.le_refl _) count).trans_eq (by
    change domain.width * rate + ((2 * (partition.leaves.length * 6) + 1 : Nat) : Rational) * error = _
    unfold liftDepthRate
    dsimp only [rate, error]
    ring1))

end Purelib.Geometry.Surfaces.Implicit.SectionVolume
