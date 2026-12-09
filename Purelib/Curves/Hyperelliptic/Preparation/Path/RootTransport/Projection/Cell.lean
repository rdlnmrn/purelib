module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Projection
public import Purelib.Data.Fin.Check
public import Purelib.Data.Fin.Product.Code
public import Purelib.Data.Rat.Interval.Width
import Purelib.Data.Rat.Interval.Comparison
import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Interval.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.RootIsolation.Owner.Bridge.Basic
import Purelib.Tactic.Ring

/-! # A common separating chart on a retained affine step

The exact source sample, whole-cell owner bridge box and restarted target
box retain their original indices. A finite check compares the two measured
outward losses with the original projected gap. Admission preserves the
same strict order throughout the original bridge and at the exact restart.
-/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Fin (Check)
open Purelib.Data.Fin.Product
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.Integration
open Purelib.Polynomial.Dense.Bivariate
open Purelib.RootIsolation
open Purelib.RootIsolation.Track

variable {family : Basic.DenseBivariate Canonical} {origin direction : Canonical}
  {interval : Interval.Bounds} {data : Prepared family origin direction interval} {bounds : data.RootBounds}
  {budget : RootStepBudget bounds}

/-- Exact rotated real intervals preserve refinement of the original boxes. -/
private theorem realBounds_refines (slope : Rational) {inner outer : Box} (refines : inner.Refines outer) :
    (Box.Rotation.realBounds slope inner).Refines (Box.Rotation.realBounds slope outer) := by
  have lower := Interval.Arithmetic.scale_contains slope (Box.Intervals.verticalInterval outer)
    (value := inner.yLower) ⟨refines.2.2.1, inner.y_valid.trans refines.2.2.2⟩
  have upper := Interval.Arithmetic.scale_contains slope (Box.Intervals.verticalInterval outer)
    (value := inner.yUpper) ⟨refines.2.2.1.trans inner.y_valid, refines.2.2.2⟩
  exact ⟨Arithmetic.add_le_add_direct refines.1 (Basic.le_min lower.1 upper.1),
    Arithmetic.add_le_add_direct refines.2.1 (Basic.max_le lower.2 upper.2)⟩

/-- The actual shared target refinement makes the source and restarted projections overlap.

Both comparisons read the anchor of the same original restarted-track
refinement. The original bridge box and the centered restart box supply
the two retained containment certificates.
-/
public theorem RootStep.projectedOverlap {start finish : Rational}
    {source : budget.Carrier start} {fibre : RootFibre data finish}
    {finishInside : interval.Contains finish}
    (step : RootStep budget source fibre finishInside) (slope : Rational) :
    (Box.Rotation.realBounds slope source.val.box).lower ≤
      (Box.Rotation.realBounds slope step.restarted.owner.val.box).upper ∧
    (Box.Rotation.realBounds slope step.restarted.owner.val.box).lower ≤
      (Box.Rotation.realBounds slope source.val.box).upper := by
  let restart := step.restarted
  let common := restart.overlap.refined.box
  have originalBox := (fibre.restartTrack_initialBox step.bridge.rightOwner).trans step.bridgeBox
  have restartBox := restart.owner_box.trans restart.box_eq
  have commonInside := common.contains_anchor
  have inOriginal := (Box.Refinement.StrictInterior.refines restart.overlap.originalStrict).contains commonInside
  have inNew := (Box.Refinement.StrictInterior.refines restart.overlap.centeredStrict).contains commonInside
  have inSource : source.val.box.Contains common.anchor :=
    Eq.mp (congrArg (fun box : Box => box.Contains common.anchor) originalBox) inOriginal
  have inTarget : restart.owner.val.box.Contains common.anchor :=
    Eq.mpr (congrArg (fun box : Box => box.Contains common.anchor) restartBox) inNew
  have fromSource := Box.Rotation.realBounds_contains slope _ inSource
  have fromTarget := Box.Rotation.realBounds_contains slope _ inTarget
  exact ⟨fromSource.1.trans fromTarget.2, fromTarget.1.trans fromSource.2⟩

/-- An actual source reading and an actual restarted reading differ by at most both projected widths.

The endpoint ranges overlap through the common winding-one refinement
retained by this step. The bound therefore concerns these exact two ranges
at the original index, including any refined source reading.
-/
public theorem RootStep.projectedDisplacement_le {start finish : Rational}
    {source : budget.Carrier start} {fibre : RootFibre data finish}
    {finishInside : interval.Contains finish}
    (step : RootStep budget source fibre finishInside) (slope : Rational) {first last : Rational}
    (firstInside : (Box.Rotation.realBounds slope source.val.box).Contains first)
    (lastInside : (Box.Rotation.realBounds slope step.restarted.owner.val.box).Contains last) :
    Fraction.abs (first - last) ≤ (Box.Rotation.realBounds slope source.val.box).width +
      (Box.Rotation.realBounds slope step.restarted.owner.val.box).width := by
  let firstRange := Box.Rotation.realBounds slope source.val.box
  let lastRange := Box.Rotation.realBounds slope step.restarted.owner.val.box
  let firstInterval : Interval := ⟨firstRange.lower, firstRange.upper, firstRange.valid⟩
  let lastInterval : Interval := ⟨lastRange.lower, lastRange.upper, lastRange.valid⟩
  exact Interval.abs_sub_le_of_overlaps (left := firstInterval) (right := lastInterval)
    firstInside lastInside (step.projectedOverlap slope)

namespace RootFamilyStep

variable {start finish : Rational} {count : Nat} {source : budget.Family start count}
  {sourceFibre : RootFibre data start} {fibre : RootFibre data finish} {finishInside : interval.Contains finish}
  {step : RootFamilyStep budget source fibre finishInside}
  {chart : Projection.Selection (fun index : Fin count => sourceFibre.track (source.atIndex index).val)}

set_option genInjectivity false in
/-- The projected samples and enclosing intervals of an exact retained cell.

At each original index the first interval is the chart-selected source
sample. The second encloses the exact original bridge projection on the
whole cell and the actual restarted endpoint projection. Both numerical
intervals are cached with readback at the same original owner index.
-/
public structure ProjectionCell (step : RootFamilyStep budget source fibre finishInside)
    (chart : Projection.Selection (fun index : Fin count => sourceFibre.track (source.atIndex index).val)) where
  /-- The cached pair of projected sample and enclosing interval at each original index. -/
  readings : DependentVector (fun _ : Fin count => Interval.Bounds × Interval.Bounds)
  /-- The exact reading of the original chart-selected sample. -/
  sample_eq : ∀ index, (readings.get index).1 = Box.Rotation.realBounds chart.slope (chart.states.get index).box
  /-- The enclosing interval is the hull of the original bridge and actual restarted endpoint. -/
  enclosure_eq : ∀ index, (readings.get index).2 =
    Interval.Arithmetic.hull (Box.Rotation.realBounds chart.slope (source.atIndex index).val.box)
      (Box.Rotation.realBounds chart.slope (step.entries.get index).restarted.owner.val.box)

namespace ProjectionCell

/-- Compute the exact projected sample and enclosure once at every original index. -/
public def build (step : RootFamilyStep budget source fibre finishInside)
    (chart : Projection.Selection (fun index : Fin count => sourceFibre.track (source.atIndex index).val)) :
    ProjectionCell step chart := by
  let entry (index : Fin count) :=
    (Box.Rotation.realBounds chart.slope (chart.states.get index).box,
      Interval.Arithmetic.hull (Box.Rotation.realBounds chart.slope (source.atIndex index).val.box)
        (Box.Rotation.realBounds chart.slope (step.entries.get index).restarted.owner.val.box))
  exact ⟨DependentVector.ofFn entry,
    fun index => congrArg Prod.fst (DependentVector.ofFn_get entry index),
    fun index => congrArg Prod.snd (DependentVector.ofFn_get entry index)⟩

/-- Read the exact projected source sample for this original root. -/
@[expose] public def sample (cell : ProjectionCell step chart) (index : Fin count) : Interval.Bounds :=
  (cell.readings.get index).1

/-- Read the enclosing projected interval covering the bridge and resulting restart. -/
@[expose] public def enclosure (cell : ProjectionCell step chart) (index : Fin count) : Interval.Bounds :=
  (cell.readings.get index).2

/-- The source bridge reading is inside the cached enclosing interval. -/
public theorem source_refines (cell : ProjectionCell step chart) (index : Fin count) :
    (Box.Rotation.realBounds chart.slope (source.atIndex index).val.box).Refines (cell.enclosure index) := by
  unfold enclosure
  rw [cell.enclosure_eq]
  exact ⟨Basic.min_le_left _ _, Basic.le_max_left _ _⟩

/-- The actual restarted target reading is inside the cached enclosing interval. -/
public theorem target_refines (cell : ProjectionCell step chart) (index : Fin count) :
    (Box.Rotation.realBounds chart.slope (step.entries.get index).restarted.owner.val.box).Refines
      (cell.enclosure index) := by
  unfold enclosure
  rw [cell.enclosure_eq]
  exact ⟨Basic.min_le_right _ _, Basic.le_max_right _ _⟩

/-- The chart-selected sample lies inside its original coarser source projection. -/
public theorem sample_refines_source (cell : ProjectionCell step chart) (index : Fin count) :
    (cell.sample index).Refines (Box.Rotation.realBounds chart.slope (source.atIndex index).val.box) := by
  let original := (source.atIndex index).val
  have refines : (chart.states.get index).box.Refines original.box :=
    Eq.mp (congrArg (fun box : Box => (chart.states.get index).box.Refines box)
      (sourceFibre.track_initialBox original)) (chart.refines index)
  unfold sample
  rw [cell.sample_eq]
  exact realBounds_refines chart.slope refines

/-- The chosen source sample lies in the cached enclosure. -/
public theorem sample_refines (cell : ProjectionCell step chart) (index : Fin count) :
    (cell.sample index).Refines (cell.enclosure index) :=
  let sampleInside := cell.sample_refines_source index
  let sourceInside := cell.source_refines index
  ⟨sourceInside.1.trans sampleInside.1, sampleInside.2.trans sourceInside.2⟩

/-- How far the exact enclosing interval extends below the projected source sample. -/
@[expose] public def lowerAllowance (cell : ProjectionCell step chart) (index : Fin count) : Rational :=
  (cell.sample index).lower - (cell.enclosure index).lower

/-- How far the exact enclosing interval extends above the projected source sample. -/
@[expose] public def upperAllowance (cell : ProjectionCell step chart) (index : Fin count) : Rational :=
  (cell.enclosure index).upper - (cell.sample index).upper

/-- Both measured outward allowances are nonnegative. -/
public theorem allowances_nonnegative (cell : ProjectionCell step chart) (index : Fin count) :
    0 ≤ cell.lowerAllowance index ∧ 0 ≤ cell.upperAllowance index :=
  ⟨Arithmetic.sub_nonneg_direct (cell.sample_refines index).1,
    Arithmetic.sub_nonneg_direct (cell.sample_refines index).2⟩

/-- The original step bounds each outward allowance by the source slack and actual target width.

The shared target refinement proves that the projected source owner and
restart overlap. Extending the original source projection by one target
width on either side therefore covers the exact hull that the check uses.
-/
public theorem allowances_le (cell : ProjectionCell step chart) (index : Fin count) :
    let original := Box.Rotation.realBounds chart.slope (source.atIndex index).val.box
    let target := Box.Rotation.realBounds chart.slope (step.entries.get index).restarted.owner.val.box
    cell.lowerAllowance index ≤ (cell.sample index).lower - original.lower + target.width ∧
      cell.upperAllowance index ≤ original.upper - (cell.sample index).upper + target.width := by
  let original := Box.Rotation.realBounds chart.slope (source.atIndex index).val.box
  let target := Box.Rotation.realBounds chart.slope (step.entries.get index).restarted.owner.val.box
  have overlap := (step.entries.get index).projectedOverlap chart.slope
  have lower : original.lower - target.width ≤ (cell.enclosure index).lower := by
    unfold enclosure
    rw [cell.enclosure_eq]
    apply Basic.le_min
    · have unshifted := Arithmetic.sub_le_sub_left_direct target.width_nonneg original.lower
      rwa [show original.lower - 0 = original.lower by ring1] at unshifted
    · calc
        original.lower - target.width ≤ target.upper - target.width :=
          Arithmetic.sub_le_sub_right_direct overlap.1 _
        _ = target.lower := by unfold Interval.Bounds.width; ring1
  have upper : (cell.enclosure index).upper ≤ original.upper + target.width := by
    unfold enclosure
    rw [cell.enclosure_eq]
    apply Basic.max_le
    · have unshifted : original.upper + 0 ≤ original.upper + target.width :=
        Arithmetic.add_le_add_direct le_rfl target.width_nonneg
      rwa [show original.upper + 0 = original.upper by ring1] at unshifted
    · calc
        target.upper = target.lower + target.width := by unfold Interval.Bounds.width; ring1
        _ ≤ original.upper + target.width :=
          Arithmetic.add_le_add_direct overlap.2 le_rfl
  exact ⟨(Arithmetic.sub_le_sub_left_direct lower (cell.sample index).lower).trans_eq (by ring1),
    (Arithmetic.sub_le_sub_right_direct upper (cell.sample index).upper).trans_eq (by ring1)⟩

/-- The exact source separation kept by the selected projection is present at every distinct pair. -/
public theorem sample_gap (cell : ProjectionCell step chart) {left right : Fin count} (different : left ≠ right) :
    chart.margin < (cell.sample right).lower - (cell.sample left).upper ∨
      chart.margin < (cell.sample left).lower - (cell.sample right).upper := by
  unfold sample
  rw [cell.sample_eq, cell.sample_eq]
  exact chart.gap left right different

/-- Every distinct pair has one of the two strict orders in the exact source projection. -/
public theorem sample_order (cell : ProjectionCell step chart) {left right : Fin count} (different : left ≠ right) :
    (cell.sample left).upper < (cell.sample right).lower ∨
      (cell.sample right).upper < (cell.sample left).lower := by
  rcases cell.sample_gap different with before | after
  · exact Or.inl (Arithmetic.lt_of_sub_pos_direct (chart.marginPositive.trans before))
  · exact Or.inr (Arithmetic.lt_of_sub_pos_direct (chart.marginPositive.trans after))

/-- The original projected gap loses precisely the two measured outward allowances. -/
public theorem enclosure_gap (cell : ProjectionCell step chart) (left right : Fin count) :
    ((cell.sample right).lower - (cell.sample left).upper) -
      (cell.upperAllowance left + cell.lowerAllowance right) =
      (cell.enclosure right).lower - (cell.enclosure left).upper := by
  unfold upperAllowance lowerAllowance
  ring1

/-- A forward source pair pays the total measured outward allowances against its actual projected gap. -/
@[expose] public def PairPaid (cell : ProjectionCell step chart) (pair : Fin (count * count)) : Prop :=
  (cell.sample (Code.left pair)).upper < (cell.sample (Code.right pair)).lower →
    cell.upperAllowance (Code.left pair) + cell.lowerAllowance (Code.right pair) <
      (cell.sample (Code.right pair)).lower - (cell.sample (Code.left pair)).upper

/-- The retained common source margin also pays a forward pair if it covers the computed motion. -/
public theorem paid_of_margin (cell : ProjectionCell step chart) (pair : Fin (count * count))
    (motion : cell.upperAllowance (Code.left pair) + cell.lowerAllowance (Code.right pair) ≤ chart.margin) :
    cell.PairPaid pair := by
  let left := Code.left pair
  let right := Code.right pair
  intro before
  have different : left ≠ right := by
    intro same
    have coinciding := congrArg cell.sample same
    have impossible : (cell.sample left).upper < (cell.sample left).lower :=
      before.trans_eq (congrArg Interval.Bounds.lower coinciding.symm)
    exact impossible.2 (cell.sample left).valid
  rcases cell.sample_gap different with forward | backward
  · exact motion.trans_lt forward
  · have reversed := Arithmetic.lt_of_sub_pos_direct (chart.marginPositive.trans backward)
    exact (reversed.2 ((cell.sample left).valid.trans (before.le.trans (cell.sample right).valid))).elim

/-- Compare the actual samples and enclosing intervals using direct rational order decisions. -/
private instance (cell : ProjectionCell step chart) : DecidablePred cell.PairPaid :=
  fun pair => by
    unfold PairPaid
    infer_instance

/-- Check every forward pair, retaining the first exact failing pair if a budget is insufficient. -/
public def check (cell : ProjectionCell step chart) : Check cell.PairPaid :=
  Check.check cell.PairPaid

/-- An insufficient finite allowance test keeps a genuine forward pair and the missed exact gap. -/
public theorem blocked (cell : ProjectionCell step chart) (pair : Fin (count * count))
    (failed : ¬ cell.PairPaid pair) :
    (cell.sample (Code.left pair)).upper < (cell.sample (Code.right pair)).lower ∧
      (cell.sample (Code.right pair)).lower - (cell.sample (Code.left pair)).upper ≤
        cell.upperAllowance (Code.left pair) + cell.lowerAllowance (Code.right pair) := by
  unfold PairPaid at failed
  by_cases before : (cell.sample (Code.left pair)).upper < (cell.sample (Code.right pair)).lower
  · exact ⟨before, Arithmetic.le_of_not_gt_direct (fun paid => failed (fun _ => paid))⟩
  · exact (failed (fun forward => (before forward).elim)).elim

/-- A paid forward pair retains a strict gap between the actual enclosing intervals. -/
public theorem enclosure_before (cell : ProjectionCell step chart) (paid : ∀ pair, cell.PairPaid pair)
    {left right : Fin count} (before : (cell.sample left).upper < (cell.sample right).lower) :
    (cell.enclosure left).upper < (cell.enclosure right).lower := by
  have atPair := paid (Code.encodePair (left, right))
  unfold PairPaid at atPair
  rw [Code.left_encode, Code.right_encode] at atPair
  have positive := Arithmetic.sub_pos_direct (atPair before)
  rw [cell.enclosure_gap left right] at positive
  exact Arithmetic.lt_of_sub_pos_direct positive

/-- A failed budget identifies overlapping enclosing intervals in the very same chart.

The overlap belongs to the original retained enclosures. The measured
loss and the forward sample order concern exactly the rejected pair.
-/
public theorem blocked_enclosures (cell : ProjectionCell step chart) (pair : Fin (count * count))
    (failed : ¬ cell.PairPaid pair) :
    (cell.enclosure (Code.left pair)).lower ≤ (cell.enclosure (Code.right pair)).upper ∧
      (cell.enclosure (Code.right pair)).lower ≤ (cell.enclosure (Code.left pair)).upper := by
  let left := Code.left pair
  let right := Code.right pair
  obtain ⟨before, unpaid⟩ := cell.blocked pair failed
  have nonpositive := Arithmetic.sub_le_sub_right_direct unpaid
    (cell.upperAllowance left + cell.lowerAllowance right)
  change ((cell.sample right).lower - (cell.sample left).upper) -
    (cell.upperAllowance left + cell.lowerAllowance right) ≤
      (cell.upperAllowance left + cell.lowerAllowance right) -
        (cell.upperAllowance left + cell.lowerAllowance right) at nonpositive
  rw [cell.enclosure_gap left right, show (cell.upperAllowance left + cell.lowerAllowance right) -
    (cell.upperAllowance left + cell.lowerAllowance right) = 0 by ring1] at nonpositive
  exact ⟨(cell.sample_refines left).1.trans ((cell.sample left).valid.trans
    (before.le.trans ((cell.sample right).valid.trans (cell.sample_refines right).2))),
    Arithmetic.le_of_not_gt_direct
      (fun reversed => (Arithmetic.sub_pos_direct reversed).2 nonpositive)⟩

/-- The exact retained restarted owners preserve the source sample's horizontal order. -/
public theorem target_before (cell : ProjectionCell step chart) (paid : ∀ pair, cell.PairPaid pair)
    {left right : Fin count} (before : (cell.sample left).upper < (cell.sample right).lower) :
    (Box.Rotation.realBounds chart.slope (step.entries.get left).restarted.owner.val.box).upper <
      (Box.Rotation.realBounds chart.slope (step.entries.get right).restarted.owner.val.box).lower :=
  (cell.target_refines left).2.trans_lt ((cell.enclosure_before paid before).trans_le (cell.target_refines right).1)

/-- The restarted target's exact strict projection order agrees with the source order. -/
public theorem target_before_iff (cell : ProjectionCell step chart) (paid : ∀ pair, cell.PairPaid pair)
    {left right : Fin count} :
    (Box.Rotation.realBounds chart.slope (step.entries.get left).restarted.owner.val.box).upper <
      (Box.Rotation.realBounds chart.slope (step.entries.get right).restarted.owner.val.box).lower ↔
        (cell.sample left).upper < (cell.sample right).lower := by
  constructor
  · intro before
    let first := Box.Rotation.realBounds chart.slope (step.entries.get left).restarted.owner.val.box
    let last := Box.Rotation.realBounds chart.slope (step.entries.get right).restarted.owner.val.box
    have different : left ≠ right := by
      intro same
      cases same
      exact before.2 first.valid
    rcases cell.sample_order different with forward | backward
    · exact forward
    · have reversed := cell.target_before paid backward
      exact (reversed.2 (first.valid.trans (before.le.trans last.valid))).elim
  · exact cell.target_before paid

/-- Every exact original bridge throughout the same retained cell preserves the source sample order.

The intermediate parameter lies in the actual paid schedule occurrence.
Both winding-one bridge boxes are the exact original source boxes, so the
same projected support payment covers all such rational parameters.
-/
public theorem bridge_before (cell : ProjectionCell step chart) (paid : ∀ pair, cell.PairPaid pair)
    (regular : data.Regular) (schedule : RootSchedule bounds budget.movement budget.floor)
    (member : (⟨start, finish⟩ : Partition.Interval) ∈ schedule.parts)
    {parameter : Rational} (inside : start ≤ parameter ∧ parameter ≤ finish)
    {left right : Fin count} (before : (cell.sample left).upper < (cell.sample right).lower) :
    (Box.Rotation.realBounds chart.slope (step.bridgeAt regular schedule member inside left).box).upper <
      (Box.Rotation.realBounds chart.slope (step.bridgeAt regular schedule member inside right).box).lower := by
  rw [step.bridgeAt_box regular schedule member inside left, step.bridgeAt_box regular schedule member inside right]
  exact (cell.source_refines left).2.trans_lt
    ((cell.enclosure_before paid before).trans_le (cell.source_refines right).1)

end ProjectionCell

end RootFamilyStep

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared
