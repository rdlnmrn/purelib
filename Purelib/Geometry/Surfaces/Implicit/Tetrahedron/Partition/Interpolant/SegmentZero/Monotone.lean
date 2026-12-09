module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.SegmentZero
public import Purelib.Data.Fin.Check
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
public import Purelib.Data.Rat.List.Minimum
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.FaceValueRange
import Purelib.Polynomial.Geometry.Grid.AxisWalks
import Purelib.Tactic.Ring

/-! # Monotone comparison on a retained sampled affine segment -/

namespace Purelib.Geometry.Space.Box.Partition.SegmentSplit

open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)

variable {box : Box} {partition : box.Partition} {first last : Fin 3 → Rational} {domain : Interval}

/-- Locate an in-range clock in an original piece of the retained segment split. -/
public def locateClock (split : SegmentSplit partition first last domain) (proper : box.Proper)
    (clock : Rational) (inside : domain.Contains clock) :
    Tetrahedra.Location partition (Box.segmentPoint first last clock) :=
  let selected := split.clocks.locate clock inside
  let occurrence := split.clocks.indexOf selected.interval selected.member
  let index := Fin.cast split.clocks.count_eq occurrence.val
  have original : split.clocks.intervals.get index = selected.interval := occurrence.property
  (split.pieces.get index).location proper clock
    ((congrArg (fun entry => entry.lower) original).symm ▸ selected.inside.1)
    ((congrArg (fun entry => entry.upper) original).symm ▸ selected.inside.2)

end Purelib.Geometry.Space.Box.Partition.SegmentSplit

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume

open Purelib.Data.Fin (Check)
open Purelib.Data.List.Membership (getElem_of_mem)
open Purelib.Data.List.OfFn.Basic (getElem_ofFn length_ofFn)
open Purelib.Data.Rat
open Bounds.Abs (abs_mul_direct abs_of_nonnegative abs_pos_direct abs_sub_comm_direct)
open Fraction (Rational)
open Fraction.Order
open List.Minimum (positiveMinimum positiveMinimum_le_of_mem positiveMinimum_pos)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions renaming Interval → ClockCell
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition
open Purelib.Polynomial.Geometry.Grid.AxisWalks (IncreasingWalk)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {partition : box.Partition} {equation : Sparse Rational 3}
  {first last : Fin 3 → Rational} {domain : Interval} {interval : ClockCell}
  {volume : SectionVolume equation partition}
  {split : SegmentSplit partition first last domain} {proper : box.Proper}

/-- The exact affine clock slope in one original sampled segment piece. -/
public def pieceClockSlope (volume : SectionVolume equation partition)
    (piece : SegmentPiece partition first last interval) (proper : box.Proper) : Rational :=
  let left := volume.affineValue (piece.location proper interval.lower (Basic.le_refl _) interval.ordered.le)
  let right := volume.affineValue (piece.location proper interval.upper interval.ordered.le (Basic.le_refl _))
  (right - left) / (interval.upper - interval.lower)

/-- The stored clock slope reads the exact two endpoint values of the original piece. -/
public theorem pieceClockSlope_read (volume : SectionVolume equation partition)
    (piece : SegmentPiece partition first last interval) (proper : box.Proper) :
    volume.pieceClockSlope piece proper =
      (volume.affineValue (piece.location proper interval.upper interval.ordered.le (Basic.le_refl _)) -
        volume.affineValue (piece.location proper interval.lower (Basic.le_refl _) interval.ordered.le)) /
          (interval.upper - interval.lower) := (rfl)

set_option genInjectivity false in
/-- The exact clock slopes of all pieces of one original segment split.

The retained table evaluates the sampled piece endpoints from the
original section cache. Each index reads its original slope and remains
available if the positive-slope test rejects that occurrence.
-/
public structure SegmentSlopes (volume : SectionVolume equation partition)
    (split : SegmentSplit partition first last domain) (proper : box.Proper) where
  /-- The computed slopes at the original bounded positions. -/
  values : List Rational
  /-- The table has one entry for each original interval. -/
  length_eq : values.length = split.clocks.intervals.length
  /-- The common lower slope computed from that same retained table. -/
  floor : Rational
  /-- The common slope uses exactly the stored original slopes. -/
  floor_eq : floor = positiveMinimum values
  /-- Each cached entry reads the slope of exactly its original piece. -/
  original : ∀ index : Fin split.clocks.intervals.length,
    values.get (Fin.cast length_eq.symm index) = volume.pieceClockSlope (split.pieces.get index) proper

namespace SegmentSlopes

/-- Read the cached slope at the supplied original piece occurrence. -/
public def get (saved : SegmentSlopes volume split proper) (index : Fin split.clocks.intervals.length) : Rational :=
  saved.values.get (Fin.cast saved.length_eq.symm index)

/-- The selected stored entry reads its original affine clock slope. -/
public theorem get_eq_pieceClockSlope (saved : SegmentSlopes volume split proper)
    (index : Fin split.clocks.intervals.length) :
    saved.get index = volume.pieceClockSlope (split.pieces.get index) proper :=
  saved.original index

/-- Compute each original signed affine slope once and keep its original occurrence. -/
public def build (volume : SectionVolume equation partition)
    (split : SegmentSplit partition first last domain) (proper : box.Proper) :
    SegmentSlopes volume split proper := by
  let slopes (index : Fin split.clocks.intervals.length) :=
    volume.pieceClockSlope (split.pieces.get index) proper
  let values := List.ofFn slopes
  let length_eq : values.length = split.clocks.intervals.length := length_ofFn (function := slopes)
  refine ⟨values, length_eq, positiveMinimum values, rfl, fun index => ?_⟩
  change (List.ofFn slopes).get (Fin.cast length_eq.symm index) = slopes index
  exact getElem_ofFn slopes index (Fin.cast length_eq.symm index).isLt

/-- Check positive affine slope on all actual pieces, retaining the first failing original occurrence. -/
public def inspect (saved : SegmentSlopes volume split proper) :
    Check (fun index => 0 < saved.get index) :=
  Check.check _

/-- The common floor is positive when every actual piece passed the check. -/
public theorem floor_pos (saved : SegmentSlopes volume split proper)
    (checked : ∀ index, 0 < saved.get index) : 0 < saved.floor := by
  rw [saved.floor_eq]
  apply positiveMinimum_pos
  intro value member
  obtain ⟨index, bounded, original⟩ := getElem_of_mem member
  let occurrence : Fin split.clocks.intervals.length := Fin.cast saved.length_eq ⟨index, bounded⟩
  have observed : saved.get occurrence = value := original
  exact (observed ▸ checked occurrence)

/-- The common floor is bounded above by the exact slope of every original piece. -/
public theorem floor_le (saved : SegmentSlopes volume split proper) (index : Fin split.clocks.intervals.length) :
    saved.floor ≤ volume.pieceClockSlope (split.pieces.get index) proper := by
  rw [saved.floor_eq]
  exact (positiveMinimum_le_of_mem (List.getElem_mem (Fin.cast saved.length_eq.symm index).isLt)).trans_eq
    (saved.original index)

end SegmentSlopes

/-- The piece reading has the same value at equal clock presentations. -/
private theorem samePieceClock (volume : SectionVolume equation partition)
    (piece : SegmentPiece partition first last interval) (proper : box.Proper)
    {left right : Rational} (same : left = right)
    (inLeft : interval.lower ≤ left ∧ left ≤ interval.upper)
    (inRight : interval.lower ≤ right ∧ right ≤ interval.upper) :
    volume.affineValue (piece.location proper left inLeft.1 inLeft.2) =
      volume.affineValue (piece.location proper right inRight.1 inRight.2) := by
  cases same
  rfl

/-- The exact affine piece displacement is its original signed slope times the clock difference. -/
private theorem piece_displacement_eq (volume : SectionVolume equation partition)
    (piece : SegmentPiece partition first last interval) (proper : box.Proper)
    (left right : Rational)
    (inLeft : interval.lower ≤ left ∧ left ≤ interval.upper)
    (inRight : interval.lower ≤ right ∧ right ≤ interval.upper) :
    volume.affineValue (piece.location proper right inRight.1 inRight.2) -
      volume.affineValue (piece.location proper left inLeft.1 inLeft.2) =
        (right - left) * volume.pieceClockSlope piece proper := by
  let width := interval.upper - interval.lower
  let initial := volume.affineValue (piece.location proper interval.lower (Basic.le_refl _) interval.ordered.le)
  let final := volume.affineValue (piece.location proper interval.upper interval.ordered.le (Basic.le_refl _))
  have widthPos : 0 < width := Arithmetic.sub_pos_direct interval.ordered
  have read (time : Rational) (inside : interval.lower ≤ time ∧ time ≤ interval.upper) :
      volume.affineValue (piece.location proper time inside.1 inside.2) =
        initial + (final - initial) * ((time - interval.lower) / width) := by
    let unit := (time - interval.lower) / width
    let recomposed := interval.lower + width * unit
    have reconstruct : recomposed = time := by
      change interval.lower + width * ((time - interval.lower) / width) = time
      rw [mul_comm width, Fraction.Field.div_mul_cancel_of_ne _ _ widthPos.ne']
      ring1
    have contained : interval.lower ≤ recomposed ∧ recomposed ≤ interval.upper := reconstruct.symm ▸ inside
    exact (volume.samePieceClock piece proper reconstruct contained inside).symm.trans
      (volume.pieceValue_affine piece proper unit contained.1 contained.2)
  rw [read right inRight, read left inLeft]
  change (initial + (final - initial) * ((right - interval.lower) / width)) -
      (initial + (final - initial) * ((left - interval.lower) / width)) =
      (right - left) * ((final - initial) / width)
  rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
    Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- A lower slope on each walk piece controls any two ordered clocks of that walk. -/
private theorem walk_displacement_ge {intervals : List ClockCell}
    (observe : (clock : Rational) → domain.Contains clock → Rational) (rate : Rational)
    (paid : ∀ interval ∈ intervals, ∀ (left right : Rational),
      (inLeft : domain.Contains left) → (inRight : domain.Contains right) →
      interval.lower ≤ left → left ≤ right → right ≤ interval.upper →
        (right - left) * rate ≤ observe right inRight - observe left inLeft) :
    {start finish : Rational} → (walk : IncreasingWalk intervals start finish) →
    {left right : Rational} → (inLeft : domain.Contains left) → (inRight : domain.Contains right) →
    start ≤ left → left ≤ right → right ≤ finish →
      (right - left) * rate ≤ observe right inRight - observe left inLeft
  | _, _, .nil time, left, right, inLeft, inRight, start, ordered, finish => by
    have equal := Basic.le_antisymm left right ordered (finish.trans start)
    cases equal
    rw [sub_self, Fraction.Field.zero_mul_direct, sub_self]
  | _, _, .cons interval member tail, left, right, inLeft, inRight, start, ordered, finish => by
    if here : right ≤ interval.upper then
      exact paid interval member left right inLeft inRight start ordered here
    else if outside : interval.upper ≤ left then
      exact walk_displacement_ge observe rate paid tail inLeft inRight outside ordered finish
    else
      have before := (Arithmetic.lt_of_not_ge_direct outside).le
      have after := (Arithmetic.lt_of_not_ge_direct here).le
      let middleIn : domain.Contains interval.upper := ⟨inLeft.1.trans before, after.trans inRight.2⟩
      have leading := paid interval member left interval.upper inLeft middleIn start before (Basic.le_refl _)
      have trailing := walk_displacement_ge observe rate paid tail middleIn inRight (Basic.le_refl _) after finish
      calc
        _ = (interval.upper - left) * rate + (right - interval.upper) * rate := by ring1
        _ ≤ (observe interval.upper middleIn - observe left inLeft) +
            (observe right inRight - observe interval.upper middleIn) :=
          Arithmetic.add_le_add_direct leading trailing
        _ = _ := by ring1
termination_by structural _ _ walk _ _ _ _ _ _ _ => walk

namespace SegmentSlopes

/-- The checked per-piece slopes control any subinterval of this actual retained split.

Both endpoints may use any original locations at those physical
points. The complete retained walk and checked shared faces transfer
the signed bound through all crossed pieces, including partial ones.
-/
public theorem displacement_ge (saved : SegmentSlopes volume split proper)
    (faces : Tetrahedra.CheckedFaces partition)
    {left right : Rational} (inLeft : domain.Contains left) (inRight : domain.Contains right)
    (ordered : left ≤ right)
    (source : Tetrahedra.Location partition (Box.segmentPoint first last left))
    (target : Tetrahedra.Location partition (Box.segmentPoint first last right)) :
    (right - left) * saved.floor ≤ volume.affineValue target - volume.affineValue source := by
  let observe (clock : Rational) (inside : domain.Contains clock) :=
    volume.affineValue (split.locateClock proper clock inside)
  have paid (interval : ClockCell) (member : interval ∈ split.clocks.intervals)
      (p q : Rational) (pIn : domain.Contains p) (qIn : domain.Contains q)
      (first : interval.lower ≤ p) (order : p ≤ q) (last : q ≤ interval.upper) :
      (q - p) * saved.floor ≤ observe q qIn - observe p pIn := by
    obtain ⟨value, bounded, original⟩ := getElem_of_mem member
    let index : Fin split.clocks.intervals.length := ⟨value, bounded⟩
    change split.clocks.intervals.get index = interval at original
    cases original
    let piece := split.pieces.get index
    let pHere := piece.location proper p first (order.trans last)
    let qHere := piece.location proper q (first.trans order) last
    have pEq := volume.affineValue_agrees faces proper (split.locateClock proper p pIn) pHere
    have qEq := volume.affineValue_agrees faces proper (split.locateClock proper q qIn) qHere
    change _ ≤ volume.affineValue (split.locateClock proper q qIn) -
      volume.affineValue (split.locateClock proper p pIn)
    rw [qEq, pEq, volume.piece_displacement_eq piece proper p q ⟨first, order.trans last⟩ ⟨first.trans order, last⟩]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct (saved.floor_le index)
      (Arithmetic.sub_nonneg_direct order)
  have walked := walk_displacement_ge observe saved.floor paid split.clocks.walk
    inLeft inRight inLeft.1 ordered inRight.2
  exact walked.trans_eq (congrArg₂ (· - ·)
    (volume.affineValue_agrees faces proper (split.locateClock proper right inRight) target)
    (volume.affineValue_agrees faces proper (split.locateClock proper left inLeft) source))

/-- The absolute affine displacement pays the clock separation in either order. -/
public theorem abs_displacement_ge (saved : SegmentSlopes volume split proper)
    (faces : Tetrahedra.CheckedFaces partition)
    {left right : Rational} (inLeft : domain.Contains left) (inRight : domain.Contains right)
    (source : Tetrahedra.Location partition (Box.segmentPoint first last left))
    (target : Tetrahedra.Location partition (Box.segmentPoint first last right)) :
    Fraction.abs (right - left) * saved.floor ≤
      Fraction.abs (volume.affineValue target - volume.affineValue source) := by
  rcases Basic.le_total left right with forward | backward
  · rw [abs_of_nonnegative (Arithmetic.sub_nonneg_direct forward)]
    exact (saved.displacement_ge faces inLeft inRight forward source target).trans (Basic.le_max_left _ _)
  · rw [abs_sub_comm_direct right left, abs_of_nonnegative (Arithmetic.sub_nonneg_direct backward),
      abs_sub_comm_direct (volume.affineValue target) (volume.affineValue source)]
    exact (saved.displacement_ge faces inRight inLeft backward target source).trans (Basic.le_max_left _ _)

end SegmentSlopes

namespace SegmentZero

/-- The selected root lies in the full retained split domain as well as its own piece. -/
public theorem clock_in_domain (root : SegmentZero volume split proper) : domain.Contains root.clock := by
  have outer := split.clocks.interval_bounds (List.getElem_mem root.occurrence.isLt)
  exact ⟨outer.1.trans root.inside.1, root.inside.2.trans outer.2⟩

/-- A positive original slope table makes the selected zero the only interpolant zero on the retained line. -/
public theorem unique (root : SegmentZero volume split proper) (saved : SegmentSlopes volume split proper)
    (faces : Tetrahedra.CheckedFaces partition) (checked : ∀ index, 0 < saved.get index)
    {clock : Rational} (inside : domain.Contains clock)
    (other : Tetrahedra.Location partition (Box.segmentPoint first last clock))
    (zero : volume.affineValue other = 0) : clock = root.clock := by
  have distance := saved.abs_displacement_ge faces inside root.clock_in_domain other root.location
  rw [root.zero, zero, sub_self, abs_of_nonnegative (Basic.le_refl 0)] at distance
  by_cases same : clock = root.clock
  · exact same
  · have unequal : root.clock - clock ≠ 0 := by
      intro zero
      apply same
      exact ((show root.clock = (root.clock - clock) + clock by ring1).trans
        (congrArg (fun value => value + clock) zero)).trans (by ring1) |>.symm
    exact ((Arithmetic.mul_pos_direct (abs_pos_direct unequal) (saved.floor_pos checked)).2 distance).elim

variable {other : box.Partition} {next : SectionVolume equation other}
  {nextSplit : SegmentSplit other first last domain}

set_option genInjectivity false in
/-- The discrepancy between two exact sampled roots on the same retained physical line.

The second mesh locates the first root's physical point using its own
original split. The actual two leaf residuals bound the equation
disagreement there. Its positive affine slope converts the allowance
to a clock distance between the two retained roots.
-/
public structure Comparison (left : SegmentZero volume split proper)
    (right : SegmentZero next nextSplit proper) (slopes : SegmentSlopes next nextSplit proper) where
  /-- The exact physical point of the first root located in the second mesh. -/
  targetAtSource : Tetrahedra.Location other (Box.segmentPoint first last left.clock)
  /-- The sum of the quadratic allowances of the two actual leaves at that point. -/
  allowance : Rational
  /-- The two residual allowances use the original leaf indices of the two readbacks. -/
  allowance_eq : allowance = FaceValueRange.remainderBound equation (partition.leaves.get left.location.1) +
    FaceValueRange.remainderBound equation (other.leaves.get targetAtSource.1)
  /-- The clock-distance allowance computed with the target's checked slope table. -/
  clockBound : Rational
  /-- The retained allowance is converted by the actual common positive slope floor. -/
  clockBound_eq : clockBound = allowance / slopes.floor
  /-- The exact sampled roots differ in clock by at most the retained bound. -/
  clockDistance_le : Fraction.abs (right.clock - left.clock) ≤ clockBound

/-- Compare two checked sampled roots with the original leaf allowances and the target's positive slope. -/
public def compare (left : SegmentZero volume split proper) (right : SegmentZero next nextSplit proper)
    (slopes : SegmentSlopes next nextSplit proper) (faces : Tetrahedra.CheckedFaces other)
    (checked : ∀ index, 0 < slopes.get index) : Comparison left right slopes := by
  let allied := nextSplit.locateClock proper left.clock left.clock_in_domain
  let allowance := FaceValueRange.remainderBound equation (partition.leaves.get left.location.1) +
    FaceValueRange.remainderBound equation (other.leaves.get allied.1)
  let bound := allowance / slopes.floor
  refine ⟨allied, allowance, rfl, bound, rfl, ?_⟩
  apply (Field.le_div_iff_pos (slopes.floor_pos checked)).mpr
  have growth := slopes.abs_displacement_ge faces left.clock_in_domain right.clock_in_domain allied right.location
  have residual := volume.abs_affineValue_sub_affineValue_le next left.location allied
  rw [right.zero] at growth
  rw [left.zero] at residual
  exact growth.trans residual

/-- Transport a clock-distance allowance to any of the three original coordinates of the line. -/
public theorem Comparison.coordinateDistance_le {left : SegmentZero volume split proper}
    {right : SegmentZero next nextSplit proper} {slopes : SegmentSlopes next nextSplit proper}
    (saved : Comparison left right slopes) (axis : Fin 3) :
    Fraction.abs (Box.segmentPoint first last right.clock axis - Box.segmentPoint first last left.clock axis) ≤
      Fraction.abs (last axis - first axis) * saved.clockBound := by
  have displacement :
      Box.segmentPoint first last right.clock axis - Box.segmentPoint first last left.clock axis =
        (last axis - first axis) * (right.clock - left.clock) := by
    unfold Box.segmentPoint
    ring1
  rw [displacement, abs_mul_direct]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct saved.clockDistance_le (Arithmetic.abs_nonneg_direct _)

end SegmentZero

end Purelib.Geometry.Surfaces.Implicit.SectionVolume
