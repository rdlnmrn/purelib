module

public import Purelib.Geometry.Space.Box.Partition.Segment.Common
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.Homotopy.Clock
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.SegmentZero.Monotone
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Polynomial.Geometry.Grid.AxisWalks
import Purelib.Tactic.Ring

/-! # Monotone affine blends on the actual common refinement of an original segment -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy

open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Bounds.Abs (abs_mul_direct abs_of_nonnegative abs_sub_comm_direct)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions renaming Interval → ClockCell
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (SegmentSplit)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (CheckedFaces Location)
open Purelib.Polynomial.Geometry.Grid.AxisWalks (IncreasingWalk)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {initial terminal : box.Partition} {equation : Sparse Rational 3}
  {first last : Fin 3 → Rational} {domain : Interval} {proper : box.Proper}
  {start : SegmentSplit initial first last domain} {finish : SegmentSplit terminal first last domain}
  {source : SectionVolume equation initial} {target : SectionVolume equation terminal}

/-- Read the original point on both retained walks at one spatial clock, then blend their two sampled values. -/
public def segmentValue (source : SectionVolume equation initial) (target : SectionVolume equation terminal)
    (start : SegmentSplit initial first last domain) (finish : SegmentSplit terminal first last domain)
    (proper : box.Proper) (time clock : Rational) (inside : domain.Contains clock) : Rational :=
  value (source.affineValue (start.locateClock proper clock inside))
    (target.affineValue (finish.locateClock proper clock inside)) time

/-- Read the exact original pair of affine samples used at the common point. -/
public theorem segmentValue_eq (source : SectionVolume equation initial) (target : SectionVolume equation terminal)
    (start : SegmentSplit initial first last domain) (finish : SegmentSplit terminal first last domain)
    (proper : box.Proper) (time clock : Rational) (inside : domain.Contains clock) :
    segmentValue source target start finish proper time clock inside =
      value (source.affineValue (start.locateClock proper clock inside))
        (target.affineValue (finish.locateClock proper clock inside)) time := (rfl)

/-- A lower bound common to both original walks controls the blend at every intermediate time.

Each displacement uses the original split and the checked faces of its own
partition. The blend holds the common bound with no identification of the
two independent containing cells.
-/
public theorem segmentValue_displacement_ge (sourceSlopes : SegmentSlopes source start proper)
    (targetSlopes : SegmentSlopes target finish proper)
    (sourceFaces : CheckedFaces initial) (targetFaces : CheckedFaces terminal)
    {time lower upper : Rational} (insideTime : 0 ≤ time ∧ time ≤ 1)
    (insideLower : domain.Contains lower) (insideUpper : domain.Contains upper) (ordered : lower ≤ upper) :
    (upper - lower) * min sourceSlopes.floor targetSlopes.floor ≤
      segmentValue source target start finish proper time upper insideUpper -
        segmentValue source target start finish proper time lower insideLower := by
  let fromSource := source.affineValue (start.locateClock proper lower insideLower)
  let toSource := source.affineValue (start.locateClock proper upper insideUpper)
  let fromTarget := target.affineValue (finish.locateClock proper lower insideLower)
  let toTarget := target.affineValue (finish.locateClock proper upper insideUpper)
  let bound := (upper - lower) * min sourceSlopes.floor targetSlopes.floor
  have width := Arithmetic.sub_nonneg_direct ordered
  have initialGap : bound ≤ toSource - fromSource :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.min_le_left _ _) width).trans
      (sourceSlopes.displacement_ge sourceFaces insideLower insideUpper ordered
        (start.locateClock proper lower insideLower) (start.locateClock proper upper insideUpper))
  have terminalGap : bound ≤ toTarget - fromTarget :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.min_le_right _ _) width).trans
      (targetSlopes.displacement_ge targetFaces insideLower insideUpper ordered
        (finish.locateClock proper lower insideLower) (finish.locateClock proper upper insideUpper))
  change bound ≤ value toSource toTarget time - value fromSource fromTarget time
  calc
    bound = (1 - time) * bound + time * bound := by ring1
    _ ≤ (1 - time) * (toSource - fromSource) + time * (toTarget - fromTarget) :=
      Arithmetic.add_le_add_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct initialGap (Arithmetic.sub_nonneg_direct insideTime.2))
        (Arithmetic.mul_le_mul_of_nonneg_left_direct terminalGap insideTime.1)
    _ = _ := by
      unfold value
      ring1

/-- The absolute blend displacement pays the spatial clock difference in either order. -/
public theorem segmentValue_abs_displacement_ge (sourceSlopes : SegmentSlopes source start proper)
    (targetSlopes : SegmentSlopes target finish proper)
    (sourceFaces : CheckedFaces initial) (targetFaces : CheckedFaces terminal)
    {time lower upper : Rational} (insideTime : 0 ≤ time ∧ time ≤ 1)
    (insideLower : domain.Contains lower) (insideUpper : domain.Contains upper) :
    ratAbs (upper - lower) * min sourceSlopes.floor targetSlopes.floor ≤
      ratAbs (segmentValue source target start finish proper time upper insideUpper -
        segmentValue source target start finish proper time lower insideLower) := by
  let observe := segmentValue source target start finish proper time
  change _ ≤ ratAbs (observe upper insideUpper - observe lower insideLower)
  rcases Basic.le_total lower upper with forward | backward
  · rw [abs_of_nonnegative (Arithmetic.sub_nonneg_direct forward)]
    exact (segmentValue_displacement_ge sourceSlopes targetSlopes sourceFaces targetFaces
      insideTime insideLower insideUpper forward).trans (Basic.le_max_left _ _)
  · rw [abs_sub_comm_direct upper lower, abs_of_nonnegative (Arithmetic.sub_nonneg_direct backward),
      abs_sub_comm_direct (observe upper insideUpper) (observe lower insideLower)]
    exact (segmentValue_displacement_ge sourceSlopes targetSlopes sourceFaces targetFaces
      insideTime insideUpper insideLower backward).trans (Basic.le_max_left _ _)

/-- Strict original slopes in both walks make every intermediate blend strictly increasing on the same ray. -/
public theorem segmentValue_lt (sourceSlopes : SegmentSlopes source start proper)
    (targetSlopes : SegmentSlopes target finish proper)
    (sourceFaces : CheckedFaces initial) (targetFaces : CheckedFaces terminal)
    (sourcePositive : ∀ occurrence, 0 < sourceSlopes.get occurrence)
    (targetPositive : ∀ occurrence, 0 < targetSlopes.get occurrence)
    {time lower upper : Rational} (insideTime : 0 ≤ time ∧ time ≤ 1)
    (insideLower : domain.Contains lower) (insideUpper : domain.Contains upper) (ordered : lower < upper) :
    segmentValue source target start finish proper time lower insideLower <
      segmentValue source target start finish proper time upper insideUpper :=
  Arithmetic.lt_of_sub_pos_direct
    ((Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct ordered)
      (Basic.lt_min (sourceSlopes.floor_pos sourcePositive) (targetSlopes.floor_pos targetPositive))).trans_le
        (segmentValue_displacement_ge sourceSlopes targetSlopes sourceFaces targetFaces
          insideTime insideLower insideUpper ordered.le))

/-- The common interval bounds transport an actual piece clock to the whole original segment. -/
public theorem clockInDomain (shared : SegmentSplit.Common start finish) (index : Fin shared.clocks.intervals.length)
    {clock : Rational} (inside : (shared.clocks.intervals.get index).lower ≤ clock ∧
      clock ≤ (shared.clocks.intervals.get index).upper) : domain.Contains clock :=
  let bounds := shared.clocks.interval_bounds (List.getElem_mem index.isLt)
  ⟨bounds.1.trans inside.1, inside.2.trans bounds.2⟩

/-- At any clock of a common piece, the two original restricted tetrahedra give the same blend reading. -/
private theorem segmentValue_atPiece (shared : SegmentSplit.Common start finish)
    (sourceFaces : CheckedFaces initial) (targetFaces : CheckedFaces terminal)
    (index : Fin shared.clocks.intervals.length) (time clock : Rational)
    (inside : (shared.clocks.intervals.get index).lower ≤ clock ∧
      clock ≤ (shared.clocks.intervals.get index).upper) :
    segmentValue source target start finish proper time clock (clockInDomain shared index inside) =
      value (source.affineValue ((shared.initialPieces.get index).piece.location proper clock inside.1 inside.2))
        (target.affineValue ((shared.terminalPieces.get index).piece.location proper clock inside.1 inside.2))
        time := by
  unfold segmentValue
  rw [source.affineValue_agrees sourceFaces proper _ ((shared.initialPieces.get index).piece.location
      proper clock inside.1 inside.2),
    target.affineValue_agrees targetFaces proper _ ((shared.terminalPieces.get index).piece.location
      proper clock inside.1 inside.2)]

/-- On every shared interval the spatial clock interpolates the original two blended endpoint readings. -/
private theorem segmentValue_affine (shared : SegmentSplit.Common start finish)
    (sourceFaces : CheckedFaces initial) (targetFaces : CheckedFaces terminal)
    (index : Fin shared.clocks.intervals.length) (time unit : Rational) :
    let interval := shared.clocks.intervals.get index
    let clock := interval.lower + (interval.upper - interval.lower) * unit
    ∀ (inside : interval.lower ≤ clock ∧ clock ≤ interval.upper),
      segmentValue source target start finish proper time clock (clockInDomain shared index inside) =
        value
          (segmentValue source target start finish proper time interval.lower
            (clockInDomain shared index ⟨Basic.le_refl _, interval.ordered.le⟩))
          (segmentValue source target start finish proper time interval.upper
            (clockInDomain shared index ⟨interval.ordered.le, Basic.le_refl _⟩))
          unit := by
  dsimp only
  intro inside
  let interval := shared.clocks.intervals.get index
  have here := segmentValue_atPiece (source := source) (target := target) (proper := proper)
    shared sourceFaces targetFaces
    index time (interval.lower + (interval.upper - interval.lower) * unit) inside
  have lower := segmentValue_atPiece (source := source) (target := target) (proper := proper)
    shared sourceFaces targetFaces
    index time interval.lower ⟨Basic.le_refl _, interval.ordered.le⟩
  have upper := segmentValue_atPiece (source := source) (target := target) (proper := proper)
    shared sourceFaces targetFaces
    index time interval.upper ⟨interval.ordered.le, Basic.le_refl _⟩
  rw [here, lower, upper, source.pieceValue_affine (shared.initialPieces.get index).piece proper unit inside.1 inside.2,
    target.pieceValue_affine (shared.terminalPieces.get index).piece proper unit inside.1 inside.2]
  unfold value
  ring1

set_option genInjectivity false in
/-- One original common interval where the cached blend readings bracket zero. -/
private structure Bracket {cuts : List Rational} (clocks : AxisPartition domain.lower domain.upper cuts)
    (observe : (clock : Rational) → domain.Contains clock → Rational) where
  /-- The original occurrence in the common clock inventory. -/
  index : Fin clocks.intervals.length
  /-- The original retained negative lower reading. -/
  lowerValue : Rational
  /-- The original retained nonnegative upper reading. -/
  upperValue : Rational
  /-- The exact lower sample comes from the selected common interval. -/
  lower_eq : lowerValue = observe (clocks.intervals.get index).lower
    ⟨(clocks.interval_bounds (List.getElem_mem index.isLt)).1,
      (clocks.intervals.get index).ordered.le.trans (clocks.interval_bounds (List.getElem_mem index.isLt)).2⟩
  /-- The exact upper sample comes from the same selected interval. -/
  upper_eq : upperValue = observe (clocks.intervals.get index).upper
    ⟨(clocks.interval_bounds (List.getElem_mem index.isLt)).1.trans (clocks.intervals.get index).ordered.le,
      (clocks.interval_bounds (List.getElem_mem index.isLt)).2⟩
  /-- The retained lower observation is negative. -/
  negative : lowerValue < 0
  /-- The retained upper observation is nonnegative. -/
  nonnegative : 0 ≤ upperValue

/-- The observer gives the same reading at equal clocks with independent domain certificates. -/
private theorem observation_congr (observe : (clock : Rational) → domain.Contains clock → Rational)
    {first last : Rational} (same : first = last) (inFirst : domain.Contains first) (inLast : domain.Contains last) :
    observe first inFirst = observe last inLast := by
  cases same
  rfl

/-- Scan original common intervals, carrying the previous observation into the next one. -/
private def scanBracket {cuts : List Rational} (clocks : AxisPartition domain.lower domain.upper cuts)
    (observe : (clock : Rational) → domain.Contains clock → Rational) :
    {lower upper : Rational} → (walk : IncreasingWalk clocks.intervals lower upper) →
      (insideLower : domain.Contains lower) → (insideUpper : domain.Contains upper) →
      (lowerValue : Rational) → lowerValue = observe lower insideLower →
      lowerValue < 0 → 0 ≤ observe upper insideUpper → Bracket clocks observe
  | _, _, .nil _, _, _, lowerValue, same, negative, nonnegative =>
    (negative.2 (same.symm ▸ nonnegative)).elim
  | _, _, .cons interval member tail, insideLower, insideUpper, lowerValue, same, negative, nonnegative => by
    let bounds := clocks.interval_bounds member
    have inside : domain.Contains interval.upper := ⟨bounds.1.trans interval.ordered.le, bounds.2⟩
    let upperValue := observe interval.upper inside
    if bracketed : 0 ≤ upperValue then
      let original := clocks.indexOf interval member
      let index := Fin.cast clocks.count_eq original.val
      have read : clocks.intervals.get index = interval := original.property
      refine ⟨index, lowerValue, upperValue, ?_, ?_, negative, bracketed⟩
      · exact same.trans (observation_congr observe (congrArg (fun cell : ClockCell => cell.lower) read).symm _ _)
      · exact observation_congr observe (congrArg (fun cell : ClockCell => cell.upper) read).symm _ _
    else
      exact scanBracket clocks observe tail inside insideUpper upperValue rfl
        (Arithmetic.lt_of_not_ge_direct bracketed) nonnegative
termination_by structural _ _ walk _ _ _ _ _ _ => walk

set_option genInjectivity false in
/-- One exact zero of a blend, retaining both original tetrahedra through its common clock occurrence. -/
public structure SegmentRoot (source : SectionVolume equation initial) (target : SectionVolume equation terminal)
    (shared : SegmentSplit.Common start finish) (proper : box.Proper) (time : Rational) where
  /-- The same common interval whose original readings bracketed the root. -/
  occurrence : Fin shared.clocks.intervals.length
  /-- The exact rational spatial clock of the root. -/
  clock : Rational
  /-- The root lies in the retained common interval. -/
  inside : (shared.clocks.intervals.get occurrence).lower ≤ clock ∧
    clock ≤ (shared.clocks.intervals.get occurrence).upper
  /-- The two original sampled fields blend to exact zero at this clock. -/
  zero : segmentValue source target start finish proper time clock (clockInDomain shared occurrence inside) = 0

namespace SegmentRoot

variable {shared : SegmentSplit.Common start finish} {time : Rational}
  (root : SegmentRoot source target shared proper time)

/-- Recover the root in the actual containing tetrahedron of the original source field. -/
public def initialLocation : Location initial (Box.segmentPoint first last root.clock) :=
  (shared.initialPieces.get root.occurrence).piece.location proper root.clock root.inside.1 root.inside.2

/-- Recover the root in the actual containing tetrahedron of the original target field. -/
public def terminalLocation : Location terminal (Box.segmentPoint first last root.clock) :=
  (shared.terminalPieces.get root.occurrence).piece.location proper root.clock root.inside.1 root.inside.2

/-- Both original retained locations read the exact root of the blend. -/
public theorem zero_atLocations (sourceFaces : CheckedFaces initial) (targetFaces : CheckedFaces terminal) :
    value (source.affineValue root.initialLocation) (target.affineValue root.terminalLocation) time = 0 :=
  (segmentValue_atPiece shared sourceFaces targetFaces root.occurrence time root.clock root.inside).symm.trans
    root.zero

/-- Strict original slopes identify every independently read zero with the retained blend clock. -/
public theorem unique (sourceSlopes : SegmentSlopes source start proper)
    (targetSlopes : SegmentSlopes target finish proper)
    (sourceFaces : CheckedFaces initial) (targetFaces : CheckedFaces terminal)
    (sourcePositive : ∀ occurrence, 0 < sourceSlopes.get occurrence)
    (targetPositive : ∀ occurrence, 0 < targetSlopes.get occurrence)
    (timeInside : 0 ≤ time ∧ time ≤ 1) {clock : Rational} (inside : domain.Contains clock)
    (zero : segmentValue source target start finish proper time clock inside = 0) :
    clock = root.clock := by
  let known := clockInDomain shared root.occurrence root.inside
  by_cases earlier : clock < root.clock
  · have strictly := segmentValue_lt sourceSlopes targetSlopes sourceFaces targetFaces sourcePositive
      targetPositive timeInside inside known earlier
    rw [zero, root.zero] at strictly
    exact (strictly.2 (Basic.le_refl _)).elim
  · by_cases later : root.clock < clock
    · have strictly := segmentValue_lt sourceSlopes targetSlopes sourceFaces targetFaces sourcePositive
        targetPositive timeInside known inside later
      rw [zero, root.zero] at strictly
      exact (strictly.2 (Basic.le_refl _)).elim
    · exact Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct later) (Arithmetic.le_of_not_gt_direct earlier)

/-- Temporal motion of the exact roots is paid by the actual original leaf interpolation errors.

Multiplying the spatial root displacement by the smaller original ray
slope leaves a bound linear in the time difference. The two remainder
terms refer to the two retained original locations of the later reading.
-/
public theorem clock_gap_le (sourceSlopes : SegmentSlopes source start proper)
    (targetSlopes : SegmentSlopes target finish proper) (sourceFaces : CheckedFaces initial)
    (targetFaces : CheckedFaces terminal) (insideTime : 0 ≤ time ∧ time ≤ 1) {nextTime : Rational}
    (next : SegmentRoot source target shared proper nextTime) :
    ratAbs (next.clock - root.clock) * min sourceSlopes.floor targetSlopes.floor ≤
      ratAbs (nextTime - time) * (FaceValueRange.remainderBound equation
        (initial.leaves.get next.initialLocation.1) +
        FaceValueRange.remainderBound equation (terminal.leaves.get next.terminalLocation.1)) := by
  let rootInside := clockInDomain shared root.occurrence root.inside
  let nextInside := clockInDomain shared next.occurrence next.inside
  let observe := segmentValue source target start finish proper
  let reading := source.affineValue next.initialLocation
  let final := target.affineValue next.terminalLocation
  have atRoot : observe time root.clock rootInside = 0 := root.zero
  have atNext : value reading final nextTime = 0 := next.zero_atLocations sourceFaces targetFaces
  have readNext : observe time next.clock nextInside = value reading final time :=
    segmentValue_atPiece shared sourceFaces targetFaces next.occurrence time next.clock next.inside
  have changeInTime : value reading final time - value reading final nextTime =
      (time - nextTime) * (final - reading) := by
    unfold value
    ring1
  calc
    _ ≤ ratAbs (observe time next.clock nextInside - observe time root.clock rootInside) :=
      segmentValue_abs_displacement_ge sourceSlopes targetSlopes sourceFaces targetFaces
        insideTime rootInside nextInside
    _ = ratAbs (value reading final time - value reading final nextTime) := by
      rw [atRoot, readNext, atNext]
    _ = ratAbs (nextTime - time) * ratAbs (reading - final) := by
      rw [changeInTime, abs_mul_direct, abs_sub_comm_direct time nextTime, abs_sub_comm_direct final reading]
    _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (source.abs_affineValue_sub_affineValue_le target next.initialLocation next.terminalLocation)
      (Arithmetic.abs_nonneg_direct _)

end SegmentRoot

/-- Construct the exact spatial root from the original two segment walks at the supplied blend time. -/
public def segmentRoot (shared : SegmentSplit.Common start finish)
    (sourceFaces : CheckedFaces initial) (targetFaces : CheckedFaces terminal) (time : Rational)
    (negative : segmentValue source target start finish proper time domain.lower
      ⟨Basic.le_refl _, domain.valid⟩ < 0)
    (nonnegative : 0 ≤ segmentValue source target start finish proper time domain.upper
      ⟨domain.valid, Basic.le_refl _⟩) : SegmentRoot source target shared proper time := by
  let observe := segmentValue source target start finish proper time
  let bracket := scanBracket shared.clocks observe shared.clocks.walk ⟨Basic.le_refl _, domain.valid⟩
    ⟨domain.valid, Basic.le_refl _⟩ (observe domain.lower ⟨Basic.le_refl _, domain.valid⟩) rfl negative nonnegative
  let interval := shared.clocks.intervals.get bracket.index
  let saved := Root.bracketed bracket.lowerValue bracket.upperValue bracket.negative bracket.nonnegative
  let unit := saved.val.clock
  let clock := interval.lower + (interval.upper - interval.lower) * unit
  have width : 0 ≤ interval.upper - interval.lower := Arithmetic.sub_nonneg_direct interval.ordered.le
  have inside : interval.lower ≤ clock ∧ clock ≤ interval.upper := by
    constructor
    · exact (show interval.lower = interval.lower + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl interval.lower)
          (Arithmetic.mul_nonneg_direct width saved.property.1))
    · exact (Arithmetic.add_le_add_direct (Basic.le_refl interval.lower)
        (Arithmetic.mul_le_mul_of_nonneg_left_direct saved.property.2 width)).trans_eq (by ring1)
  refine ⟨bracket.index, clock, inside, ?_⟩
  exact (segmentValue_affine shared sourceFaces targetFaces bracket.index time unit inside).trans
    ((congrArg₂ (fun low high => value low high unit) bracket.lower_eq.symm bracket.upper_eq.symm).trans saved.val.zero)

end Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy
