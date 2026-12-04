module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Segment
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.List.Maximum
import Purelib.Polynomial.Geometry.Grid.AxisWalks
import Purelib.Tactic.Ring

/-!
# Projection bounds along an ordered segment subdivision

Each adjacent retained interval uses its actual original cell's rate.
The common projected coordinate agrees at the original shared endpoints,
and the exact clock lengths telescope through the retained walk.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume

open Purelib.Data.List.Membership (getElem_of_mem)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.Rat
open Bounds.Abs (abs_add_le_direct abs_of_nonnegative abs_of_nonpositive)
open Fraction (Rational)
open Fraction.Order
open List.Maximum (nonnegativeMaximum nonnegativeMaximum_le le_nonnegativeMaximum_of_mem)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions renaming Interval → ClockCell
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (SegmentSplit)
open Purelib.Polynomial.Geometry.Grid.AxisWalks (IncreasingWalk)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {partition : box.Partition} {equation : Sparse Rational 3}
  {first last : Fin 3 → Rational} {domain : Interval}

/-- Take the maximum of the actual retained pieces' computed projection rates. -/
public def segmentProjectionRate (volume : SectionVolume equation partition)
    (split : SegmentSplit partition first last domain) (residual : Rational) (axis : Fin 3) : Rational :=
  nonnegativeMaximum (List.ofFn fun index =>
    volume.pieceProjectionRate (split.pieces.get index) residual axis)

/-- Each retained piece's rate is bounded by the maximum on that same ordered split. -/
public theorem pieceProjectionRate_le_segment (volume : SectionVolume equation partition)
    (split : SegmentSplit partition first last domain) (index : Fin split.clocks.intervals.length)
    (residual : Rational) (axis : Fin 3) :
    volume.pieceProjectionRate (split.pieces.get index) residual axis ≤
      volume.segmentProjectionRate split residual axis :=
  le_nonnegativeMaximum_of_mem (mem_ofFn.mpr ⟨index, rfl⟩)

/-- The common original projection rate pays the retained segment's actual piece-rate maximum.

The endpoint readbacks use one common coordinate gap. The same half-clearance
budget applies to every selected piece.
-/
public theorem segmentProjectionRate_le_gapRate_mul (volume : SectionVolume equation partition)
    (resolved : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (clearance : volume.Clearance)
    (split : SegmentSplit partition first last domain) (residual : Rational)
    (halfPaid : residual ≤ clearance.margin / 2)
    (gap : Rational) (gapNonnegative : 0 ≤ gap) (close : ∀ axis, Fraction.abs (last axis - first axis) ≤ gap)
    (axis : Fin 3) :
    volume.segmentProjectionRate split residual axis ≤ volume.projectionGapRate clearance axis * gap := by
  unfold segmentProjectionRate
  apply nonnegativeMaximum_le _
    (Arithmetic.mul_nonneg_direct (volume.projectionGapRate_nonneg clearance axis) gapNonnegative)
  intro rate member
  obtain ⟨index, rfl⟩ := mem_ofFn.mp member
  exact volume.pieceProjectionRate_le_gapRate_mul resolved proper clearance (split.pieces.get index)
    residual halfPaid gap gapNonnegative close axis

/-- A common rate for the original adjacent pieces bounds the endpoint difference of their walk. -/
private theorem walk_distance {intervals : List ClockCell}
    (observation : (time : Rational) → domain.Contains time → Rational) (rate : Rational)
    (paid : ∀ interval ∈ intervals,
      ∀ (lower : domain.Contains interval.lower) (upper : domain.Contains interval.upper),
        Fraction.abs (observation interval.lower lower - observation interval.upper upper) ≤
          (interval.upper - interval.lower) * rate) :
    {start finish : Rational} → IncreasingWalk intervals start finish →
      (startInside : domain.Contains start) → (finishInside : domain.Contains finish) →
        Fraction.abs (observation start startInside - observation finish finishInside) ≤
          (finish - start) * rate
  | _, _, .nil time, startInside, finishInside => by
    have zero : observation time startInside - observation time finishInside = 0 :=
      sub_self _
    rw [zero, abs_of_nonnegative (Basic.le_refl (0 : Rational)), sub_self, zero_mul]
  | _, finish, .cons interval member tail, startInside, finishInside => by
    have middleInside : domain.Contains interval.upper :=
      ⟨startInside.1.trans interval.ordered.le, tail.ordered.trans finishInside.2⟩
    let startRead := observation interval.lower startInside
    let middleRead := observation interval.upper middleInside
    let finishRead := observation finish finishInside
    have split : startRead - finishRead = (startRead - middleRead) + (middleRead - finishRead) := by ring1
    change Fraction.abs (startRead - finishRead) ≤ _
    rw [split]
    calc
      _ ≤ Fraction.abs (startRead - middleRead) + Fraction.abs (middleRead - finishRead) :=
        abs_add_le_direct _ _
      _ ≤ (interval.upper - interval.lower) * rate + (finish - interval.upper) * rate :=
        Arithmetic.add_le_add_direct (paid interval member startInside middleInside)
          (walk_distance observation rate paid tail middleInside finishInside)
      _ = _ := by change _ = (finish - interval.lower) * rate; ring1

/-- Bound the global projection difference along the entire retained rational segment split.

All points on the requested clock range must meet the same residual
allowance below the partition clearance. The two displayed endpoint
locations may be any admitted representations of their original spatial
points. The partition's pair check identifies their coordinate readings
with the same local projections used in the finite walk.
-/
public theorem segment_projectedCoordinate_distance (volume : SectionVolume equation partition)
    (resolved : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (clearance : volume.Clearance)
    (faces : Box.Partition.Tetrahedra.CheckedFaces partition)
    (split : SegmentSplit partition first last domain)
    (start : box.Contains first) (finish : box.Contains last)
    (within : 0 ≤ domain.lower ∧ domain.upper ≤ 1)
    (residual : Rational) (small : residual < clearance.margin)
    (bounded : ∀ time, domain.Contains time →
      Fraction.abs (equation.eval (Box.segmentPoint first last time)) ≤ residual)
    (left : FiberLocation volume (Box.segmentPoint first last domain.lower))
    (right : FiberLocation volume (Box.segmentPoint first last domain.upper))
    (axis : Fin 3) :
    Fraction.abs (left.projectedCoordinate axis - right.projectedCoordinate axis) ≤
      domain.width * volume.segmentProjectionRate split residual axis := by
  let locate (time : Rational) (inside : domain.Contains time) :=
    volume.locateNear resolved proper clearance (Box.segmentPoint first last time)
      (box.segmentPoint_contains start finish (within.1.trans inside.1) (inside.2.trans within.2))
      ((bounded time inside).trans_lt small)
  let projected := fun time inside => (locate time inside).projectedCoordinate axis
  have paid (interval : ClockCell) (member : interval ∈ split.clocks.intervals)
      (lower : domain.Contains interval.lower) (upper : domain.Contains interval.upper) :
      Fraction.abs (projected interval.lower lower - projected interval.upper upper) ≤
        (interval.upper - interval.lower) * volume.segmentProjectionRate split residual axis := by
    obtain ⟨index, bound, original⟩ := getElem_of_mem member
    let occurrence : Fin split.clocks.intervals.length := ⟨index, bound⟩
    change split.clocks.intervals.get occurrence = interval at original
    cases original
    let stored := split.clocks.intervals.get occurrence
    let piece := split.pieces.get occurrence
    let firstResidual := bounded stored.lower lower
    let lastResidual := bounded stored.upper upper
    let beginPiece := (volume.locateOnPiece resolved proper clearance piece stored.lower
      (Basic.le_refl _) stored.ordered.le (firstResidual.trans_lt small)).val
    let endPiece := (volume.locateOnPiece resolved proper clearance piece stored.upper
      stored.ordered.le (Basic.le_refl _) (lastResidual.trans_lt small)).val
    have firstAgreement : projected stored.lower lower = beginPiece.projectedCoordinate axis :=
      FiberLocation.sharedProjectedCoordinate faces proper (locate stored.lower lower) beginPiece axis
    have lastAgreement : projected stored.upper upper = endPiece.projectedCoordinate axis :=
      FiberLocation.sharedProjectedCoordinate faces proper (locate stored.upper upper) endPiece axis
    have localDistance := volume.locateOnPiece_projectedCoordinate_distance resolved proper clearance
      piece residual small stored.lower stored.upper (Basic.le_refl _) stored.ordered.le stored.ordered.le
      (Basic.le_refl _) firstResidual lastResidual axis
    have nonpositive : stored.lower - stored.upper ≤ 0 := by
      have ordered : stored.lower ≤ stored.upper := stored.ordered.le
      have difference := Arithmetic.sub_le_sub_right_direct ordered stored.upper
      rw [sub_self] at difference
      exact difference
    have distance : Fraction.abs (stored.lower - stored.upper) = stored.upper - stored.lower :=
      (abs_of_nonpositive nonpositive).trans (by ring1)
    rw [firstAgreement, lastAgreement]
    exact localDistance.trans
      ((congrArg (fun gap => gap * volume.pieceProjectionRate piece residual axis) distance).trans_le
        (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (volume.pieceProjectionRate_le_segment split occurrence residual axis)
        (Arithmetic.sub_nonneg_direct stored.ordered.le)))
  let firstInside : domain.Contains domain.lower := ⟨Basic.le_refl _, domain.valid⟩
  let lastInside : domain.Contains domain.upper := ⟨domain.valid, Basic.le_refl _⟩
  have firstAgreement := FiberLocation.sharedProjectedCoordinate faces proper left
    (locate domain.lower firstInside) axis
  have lastAgreement := FiberLocation.sharedProjectedCoordinate faces proper right
    (locate domain.upper lastInside) axis
  rw [firstAgreement, lastAgreement]
  exact walk_distance projected (volume.segmentProjectionRate split residual axis) paid
    split.clocks.walk firstInside lastInside

end Purelib.Geometry.Surfaces.Implicit.SectionVolume
