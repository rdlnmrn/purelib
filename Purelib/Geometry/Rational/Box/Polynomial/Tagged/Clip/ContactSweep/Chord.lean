module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.PortsRefinement
-- The same supported interval map and original directed sweep ports supply the local field maps.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Closed
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Rat.Interval.SplitTransport
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # A reversible sampled chord profile on an original opposite-face sweep -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactArc

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket lower_le_midpoint midpoint_le_upper)
open Interval.Bisection renaming midpoint → rootMidpoint
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source} {axis : Axis} {depth : Nat}
variable (arc : ContactArc cell axis depth)

/-- The actual original directed sweep endpoint already used by the contact word. -/
@[expose] public def sweepPort (exit : Bool) : ContactPort model cell.sample.box :=
  (ContactPiece.sweep axis arc).port exit

/-- The original signed ordering gives a physical transverse coordinate at each unit parameter. -/
@[expose] public def sweepClock (time : Rational) : Rational :=
  let first := (arc.sweepPort false).clock
  let last := (arc.sweepPort true).clock
  (1 - time) * first + time * last

/-- The original sweep clock is the affine reading of its actual first and last transverse faces. -/
public theorem sweepClock_inside {time : Rational} (within : 0 ≤ time ∧ time ≤ 1) :
    (axisSpan axis.other cell.sample.box).Contains (arc.sweepClock time) := by
  have near : (axisSpan axis.other cell.sample.box).Contains (arc.sweepPort false).clock :=
    (arc.sweepPort false).clock_inside
  have far : (axisSpan axis.other cell.sample.box).Contains (arc.sweepPort true).clock :=
    (arc.sweepPort true).clock_inside
  have contained := Box.coordinate_between near far within
  have same : (arc.sweepPort false).clock +
      time * ((arc.sweepPort true).clock - (arc.sweepPort false).clock) = arc.sweepClock time := by
    unfold sweepClock
    dsimp only
    ring1
  rw [← same]
  exact contained

/-- The physical endpoints retain the exact original sweep clocks. -/
public theorem sweepClock_endpoints :
    arc.sweepClock 0 = (arc.sweepPort false).clock ∧ arc.sweepClock 1 = (arc.sweepPort true).clock := by
  unfold sweepClock
  dsimp only
  constructor <;> ring1

/-- A rational choice within an original transverse fiber, with both literal original pivot faces retained. -/
public def sweepRoot (time : Rational) (within : 0 ≤ time ∧ time ≤ 1) (steps : Nat) :
    Bracket (fiberValue model axis arc.sweep.rising (arc.sweepClock time)) 0 :=
  arc.sweep.bracket (arc.sweepClock time) (arc.sweepClock_inside within) steps

/-- The original observed nonlinear sweep root lies in its same original physical pivot interval. -/
public theorem sweepRoot_within (time : Rational) (within : 0 ≤ time ∧ time ≤ 1) (steps : Nat) :
    (arc.sweepRoot time within steps).interval.Refines (axisSpan axis cell.sample.box) :=
  (arc.sweep.initial (arc.sweepClock time) (arc.sweepClock_inside within)).refine_latest_refines steps

/-- The literal original midpoint chord as a physical pivot on its unchanged original transverse clock. -/
@[expose] public def sweepChord (time : Rational) : Rational :=
  let first := rootMidpoint (arc.sweepPort false).bracket.interval
  let last := rootMidpoint (arc.sweepPort true).bracket.interval
  (1 - time) * first + time * last

set_option genInjectivity false in
/-- Two split parameters and the support band of their original physical Cartesian fiber. -/
public structure SweepAnchor where
  /-- The common lower physical wall of the supported map. -/
  lower : Rational
  /-- The physical pivot of the unchanged original midpoint chord. -/
  sourcePivot : Rational
  /-- The physical pivot of the retained root sample. -/
  targetPivot : Rational
  /-- The common upper physical wall of the supported map. -/
  upper : Rational

/-- The two original split parameters lie strictly between the two finite support endpoints. -/
@[expose] public def SweepAnchor.Proper (data : SweepAnchor) : Prop :=
  data.lower < data.sourcePivot ∧ data.lower < data.targetPivot ∧
    data.sourcePivot < data.upper ∧ data.targetPivot < data.upper

/-- Decide whether both actual pivot splits are interior. -/
public instance (data : SweepAnchor) : Decidable data.Proper := by unfold SweepAnchor.Proper; infer_instance

/-- The sampled endpoint profile uses exactly the existing original keyed supported root band. -/
public def outerAnchor (exit : Bool) (steps : Nat) : SweepAnchor :=
  let port := arc.sweepPort exit
  ⟨port.bracket.interval.lower, rootMidpoint port.bracket.interval,
    rootMidpoint (port.refinedBracket steps).interval, port.bracket.interval.upper⟩

/-- The middle profile uses the true nonlinear bracket at the original middle transverse fiber. -/
public def middleAnchor (steps : Nat) : SweepAnchor :=
  let root := arc.sweepRoot (1 / 2) (by decide +kernel) steps
  let pivot := axisSpan axis cell.sample.box
  ⟨pivot.lower, arc.sweepChord (1 / 2), rootMidpoint root.interval, pivot.upper⟩

set_option genInjectivity false in
/-- A sampled profile retains the original two port anchors and one directly checked original interior sample. -/
public structure SweepProfile (steps : Nat) where
  /-- The cached original entering anchor. -/
  first : {data : SweepAnchor // data.Proper}
  /-- The cached anchor uses the original first physical port. -/
  first_eq : first.val = arc.outerAnchor false steps
  /-- The cached original middle nonlinear bracket sample. -/
  middle : {data : SweepAnchor // data.Proper}
  /-- The cached sample comes from the true original middle fiber. -/
  middle_eq : middle.val = arc.middleAnchor steps
  /-- The cached original leaving anchor. -/
  last : {data : SweepAnchor // data.Proper}
  /-- The cached anchor uses the original last physical port. -/
  last_eq : last.val = arc.outerAnchor true steps

set_option genInjectivity false in
/-- An unresolved local profile retains the three actual attempted comparisons on its original sweep. -/
public inductive SweepProfileCheck (steps : Nat)
  | ready (profile : SweepProfile arc steps)
  | unresolved (first middle last : SweepAnchor)
      (first_eq : first = arc.outerAnchor false steps) (middle_eq : middle = arc.middleAnchor steps)
      (last_eq : last = arc.outerAnchor true steps) (failed : ¬ (first.Proper ∧ middle.Proper ∧ last.Proper))

/-- Check and retain both original side bands and the original nonlinear middle root sample. -/
public def checkSweepProfile (steps : Nat) : SweepProfileCheck arc steps :=
  let first := arc.outerAnchor false steps
  let middle := arc.middleAnchor steps
  let last := arc.outerAnchor true steps
  if ready : first.Proper ∧ middle.Proper ∧ last.Proper then
    .ready ⟨⟨first, ready.1⟩, rfl, ⟨middle, ready.2.1⟩, rfl, ⟨last, ready.2.2⟩, rfl⟩
  else .unresolved first middle last rfl rfl rfl ready

namespace SweepProfile

open Interval.SplitTransport

variable {arc} {steps : Nat} (profile : SweepProfile arc steps)

/-- Interpolate between the actual two retained anchors on an original clock subinterval. -/
private def mix (first last : SweepAnchor) (time : Rational) : SweepAnchor :=
  ⟨(1 - time) * first.lower + time * last.lower,
    (1 - time) * first.sourcePivot + time * last.sourcePivot,
    (1 - time) * first.targetPivot + time * last.targetPivot,
    (1 - time) * first.upper + time * last.upper⟩

/-- The finite physical profile has two original clock subintervals with their same middle anchor. -/
public def sample (time : Rational) : SweepAnchor :=
  if time ≤ 1 / 2 then mix profile.first.val profile.middle.val (2 * time)
  else mix profile.middle.val profile.last.val (2 * time - 1)

/-- Both interpolation weights preserve strict comparisons of corresponding anchor coordinates. -/
private theorem mix_lt {a b c d time : Rational} (early : a < b) (late : c < d)
    (within : 0 ≤ time ∧ time ≤ 1) :
    (1 - time) * a + time * c < (1 - time) * b + time * d := by
  have complement := Arithmetic.sub_nonneg_direct within.2
  by_cases positive : 0 < time
  · have low := Arithmetic.mul_le_mul_of_nonneg_left_direct early.le complement
    have high := Arithmetic.mul_lt_mul_of_pos_left_direct positive late
    exact (Arithmetic.add_le_add_right_direct low (time * c)).trans_lt
      (Arithmetic.add_lt_add_left_direct high ((1 - time) * b))
  · have zero := Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct positive) within.1
    rw [zero]
    exact (show (1 - (0 : Rational)) * a + 0 * c = a by ring1).trans_lt
      (early.trans_eq (show b = (1 - (0 : Rational)) * b + 0 * d by ring1))

/-- Interpolating two checked anchors keeps both splits strictly supported. -/
private theorem mix_proper {first last : SweepAnchor} (early : first.Proper) (late : last.Proper)
    {time : Rational} (within : 0 ≤ time ∧ time ≤ 1) : (mix first last time).Proper :=
  ⟨mix_lt early.1 late.1 within, mix_lt early.2.1 late.2.1 within,
    mix_lt early.2.2.1 late.2.2.1 within, mix_lt early.2.2.2 late.2.2.2 within⟩

/-- The first half has a unit affine parameter on its actual original clock subinterval. -/
private theorem early_unit {time : Rational} (nonnegative : 0 ≤ time) (before : time ≤ 1 / 2) :
    0 ≤ 2 * time ∧ 2 * time ≤ 1 := by
  have multiplier : (0 : Rational) ≤ 2 := by decide +kernel
  exact ⟨Arithmetic.mul_nonneg_direct multiplier nonnegative,
    (Arithmetic.mul_le_mul_of_nonneg_left_direct before multiplier).trans_eq (by decide +kernel)⟩

/-- The second half has a unit affine parameter on its actual original clock subinterval. -/
private theorem late_unit {time : Rational} (after : (1 / 2 : Rational) ≤ time) (bound : time ≤ 1) :
    0 ≤ 2 * time - 1 ∧ 2 * time - 1 ≤ 1 := by
  have multiplier : (0 : Rational) ≤ 2 := by decide +kernel
  have first := (show (1 : Rational) = 2 * (1 / 2) by decide +kernel).trans_le
    (Arithmetic.mul_le_mul_of_nonneg_left_direct after multiplier)
  have last := Arithmetic.mul_le_mul_of_nonneg_left_direct bound multiplier
  exact ⟨Arithmetic.sub_nonneg_direct first,
    (Arithmetic.sub_le_sub_right_direct last 1).trans_eq (by decide +kernel)⟩

/-- Every actual clock query has a checked physical support interval containing both splits. -/
public theorem sample_proper {time : Rational} (within : 0 ≤ time ∧ time ≤ 1) :
    (profile.sample time).Proper := by
  unfold sample
  by_cases early : time ≤ 1 / 2
  · rw [ite_eq_left early]
    exact mix_proper profile.first.property profile.middle.property (early_unit within.1 early)
  · rw [ite_eq_right early]
    exact mix_proper profile.middle.property profile.last.property
      (late_unit (Arithmetic.lt_of_not_ge_direct early).le within.2)

/-- The two endpoint samples are exactly the old keyed original side anchor data. -/
public theorem sample_ends :
    profile.sample 0 = arc.outerAnchor false steps ∧ profile.sample 1 = arc.outerAnchor true steps := by
  have atStart : (0 : Rational) ≤ 1 / 2 := by decide +kernel
  have atLast : ¬ (1 : Rational) ≤ 1 / 2 := by decide +kernel
  constructor
  · unfold sample
    rw [ite_eq_left atStart, show (2 : Rational) * 0 = 0 by decide +kernel]
    unfold mix
    have same (a b : Rational) : (1 - (0 : Rational)) * a + 0 * b = a := by ring1
    rw [same, same, same, same]
    exact profile.first_eq
  · unfold sample
    rw [ite_eq_right atLast, show (2 : Rational) * 1 - 1 = 1 by decide +kernel]
    unfold mix
    have same (a b : Rational) : (1 - (1 : Rational)) * a + 1 * b = b := by ring1
    rw [same, same, same, same]
    exact profile.last_eq

/-- The halves join at the same actual original nonlinear interior sample. -/
public theorem sample_middle : profile.sample (1 / 2) = arc.middleAnchor steps := by
  have first : (1 / 2 : Rational) ≤ 1 / 2 := le_rfl
  unfold sample
  rw [ite_eq_left first, show (2 : Rational) * (1 / 2) = 1 by decide +kernel]
  unfold mix
  have same (a b : Rational) : (1 - (1 : Rational)) * a + 1 * b = b := by ring1
  rw [same, same, same, same]
  exact profile.middle_eq

/-- The read source pivot is the unchanged original midpoint chord throughout both actual subintervals. -/
public theorem source_eq (time : Rational) : (profile.sample time).sourcePivot = arc.sweepChord time := by
  unfold sample
  by_cases early : time ≤ 1 / 2
  · rw [ite_eq_left early, profile.first_eq, profile.middle_eq]
    unfold mix outerAnchor middleAnchor sweepChord
    dsimp only
    rw [show (1 / 2 : Rational) = 1 * 2⁻¹ from rfl]
    have half : (2 : Rational) * (2 : Rational)⁻¹ = 1 := by decide +kernel
    calc
      _ = (1 - (2 * 2⁻¹) * time) * rootMidpoint (arc.sweepPort false).bracket.interval +
          ((2 * 2⁻¹) * time) * rootMidpoint (arc.sweepPort true).bracket.interval := by ring1
      _ = _ := by rw [half, Fraction.Field.one_mul]
  · rw [ite_eq_right early, profile.middle_eq, profile.last_eq]
    unfold mix outerAnchor middleAnchor sweepChord
    dsimp only
    rw [show (1 / 2 : Rational) = 1 * 2⁻¹ from rfl]
    have half : (2 : Rational) * (2 : Rational)⁻¹ = 1 := by decide +kernel
    calc
      _ = ((2 - 2 * time) - (2 * 2⁻¹) * (1 - time)) * rootMidpoint (arc.sweepPort false).bracket.interval +
          ((2 * 2⁻¹) * (1 - time) + (2 * time - 1)) * rootMidpoint (arc.sweepPort true).bracket.interval := by ring1
      _ = _ := by rw [half, Fraction.Field.one_mul]; ring1

/-- The paired forward and reverse maps use the same actual physical support interval. -/
private def support (data : SweepAnchor) (proper : data.Proper) : Bounds :=
  ⟨data.lower, data.upper, (proper.1.trans proper.2.2.1).le⟩

/-- Move the source chord to the same finite profile on the original physical pivot fiber. -/
public def move {time : Rational} (within : 0 ≤ time ∧ time ≤ 1) (pivot : Rational) : Rational :=
  let data := profile.sample time
  ContactPort.onBand (support data (profile.sample_proper within)) data.sourcePivot data.targetPivot pivot

/-- Undo the same original supported physical fiber map. -/
public def moveBack {time : Rational} (within : 0 ≤ time ∧ time ≤ 1) (pivot : Rational) : Rational :=
  let data := profile.sample time
  ContactPort.onBand (support data (profile.sample_proper within)) data.targetPivot data.sourcePivot pivot

/-- Each actual physical fiber map has the exact inverse on the same original coordinate. -/
public theorem move_inverse {time : Rational} (within : 0 ≤ time ∧ time ≤ 1) (pivot : Rational) :
    profile.moveBack within (profile.move within pivot) = pivot ∧
      profile.move within (profile.moveBack within pivot) = pivot := by
  have proof := profile.sample_proper within
  have first : (support _ proof).lower < (profile.sample time).sourcePivot ∧
      (profile.sample time).sourcePivot < (support _ proof).upper := ⟨proof.1, proof.2.2.1⟩
  have last : (support _ proof).lower < (profile.sample time).targetPivot ∧
      (profile.sample time).targetPivot < (support _ proof).upper := ⟨proof.2.1, proof.2.2.2⟩
  exact ⟨ContactPort.onBand_reverse _ first last, ContactPort.onBand_reverse _ last first⟩

/-- The original chord moves to the actual physical sample profile on its unchanged transverse fiber. -/
public theorem move_chord {time : Rational} (within : 0 ≤ time ∧ time ≤ 1) :
    profile.move within (arc.sweepChord time) = (profile.sample time).targetPivot := by
  rw [← profile.source_eq time]
  have proof := profile.sample_proper within
  have inside : (support _ proof).Contains (profile.sample time).sourcePivot := ⟨proof.1.le, proof.2.2.1.le⟩
  unfold move ContactPort.onBand
  dsimp only
  rw [ite_eq_left inside]
  exact (onBounds_readback _ ⟨proof.1, proof.2.2.1⟩).2.2

/-- Transporting a legally supported endpoint sample to an equal support leaves the actual physical map unchanged. -/
private theorem same_band {first last : SweepAnchor} (same : first = last) (early : first.Proper)
    (late : last.Proper) (pivot : Rational) :
    ContactPort.onBand (support first early) first.sourcePivot first.targetPivot pivot =
      ContactPort.onBand (support last late) last.sourcePivot last.targetPivot pivot := by
  cases same
  rfl

/-- The first and last physical sweep lifts use exactly the original keyed port lift. -/
public theorem move_ends (zero : 0 ≤ (0 : Rational) ∧ (0 : Rational) ≤ 1)
    (one : 0 ≤ (1 : Rational) ∧ (1 : Rational) ≤ 1) (pivot : Rational) :
    profile.move zero pivot = (arc.sweepPort false).lift steps pivot ∧
      profile.move one pivot = (arc.sweepPort true).lift steps pivot := by
  have same := profile.sample_ends
  constructor
  · exact same_band same.1 (profile.sample_proper zero) (same.1 ▸ profile.sample_proper zero) pivot
  · exact same_band same.2 (profile.sample_proper one) (same.2 ▸ profile.sample_proper one) pivot

/-- An affine combination of two displayed containment comparisons respects their original common bounds. -/
private theorem mix_le {a b c d time : Rational} (early : a ≤ b) (late : c ≤ d)
    (within : 0 ≤ time ∧ time ≤ 1) :
    (1 - time) * a + time * c ≤ (1 - time) * b + time * d :=
  Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct early (Arithmetic.sub_nonneg_direct within.2))
    (Arithmetic.mul_le_mul_of_nonneg_left_direct late within.1)

/-- Both physical support endpoints remain in the same original leaf throughout the sweep. -/
private theorem support_refines {time : Rational} (within : 0 ≤ time ∧ time ≤ 1) :
    (support (profile.sample time) (profile.sample_proper within)).Refines (axisSpan axis cell.sample.box) := by
  let span := axisSpan axis cell.sample.box
  have side (exit : Bool) : span.lower ≤ (arc.outerAnchor exit steps).lower ∧
      (arc.outerAnchor exit steps).upper ≤ span.upper :=
    (ContactPiece.sweep axis arc).port_within exit
  have first := profile.first_eq ▸ side false
  have last := profile.last_eq ▸ side true
  have middle : span.lower ≤ profile.middle.val.lower ∧ profile.middle.val.upper ≤ span.upper := by
    rw [profile.middle_eq]
    exact ⟨le_rfl, le_rfl⟩
  have lerp (early late : SweepAnchor)
      (lo : span.lower ≤ early.lower ∧ early.upper ≤ span.upper)
      (hi : span.lower ≤ late.lower ∧ late.upper ≤ span.upper)
      {param : Rational} (unit : 0 ≤ param ∧ param ≤ 1) :
      span.lower ≤ (mix early late param).lower ∧ (mix early late param).upper ≤ span.upper :=
    ⟨(show span.lower = (1 - param) * span.lower + param * span.lower by ring1).trans_le
        (mix_le lo.1 hi.1 unit),
      (mix_le lo.2 hi.2 unit).trans_eq (by ring1)⟩
  change span.lower ≤ (profile.sample time).lower ∧ (profile.sample time).upper ≤ span.upper
  unfold sample
  by_cases early : time ≤ 1 / 2
  · rw [ite_eq_left early]
    exact lerp _ _ first middle (early_unit within.1 early)
  · rw [ite_eq_right early]
    exact lerp _ _ middle last (late_unit (Arithmetic.lt_of_not_ge_direct early).le within.2)

/-- The supported forward and reverse maps both retain original physical leaf membership. -/
public theorem move_inside {time pivot : Rational} (within : 0 ≤ time ∧ time ≤ 1)
    (inside : (axisSpan axis cell.sample.box).Contains pivot) :
    (axisSpan axis cell.sample.box).Contains (profile.move within pivot) ∧
      (axisSpan axis cell.sample.box).Contains (profile.moveBack within pivot) := by
  have refines := profile.support_refines within
  have splits := profile.sample_proper within
  let band := support (profile.sample time) splits
  have first : band.lower < (profile.sample time).sourcePivot ∧
      (profile.sample time).sourcePivot < band.upper := ⟨splits.1, splits.2.2.1⟩
  have last : band.lower < (profile.sample time).targetPivot ∧
      (profile.sample time).targetPivot < band.upper := ⟨splits.2.1, splits.2.2.2⟩
  exact ⟨ContactPort.onBand_inside refines first last inside, ContactPort.onBand_inside refines last first inside⟩

/-- Both uncrossed original pivot walls are fixed by the sweep field. -/
public theorem move_walls {time : Rational} (within : 0 ≤ time ∧ time ≤ 1) :
    let original := axisSpan axis cell.sample.box
    profile.move within original.lower = original.lower ∧ profile.move within original.upper = original.upper := by
  let original := axisSpan axis cell.sample.box
  let data := profile.sample time
  have proof := profile.sample_proper within
  let band := support data proof
  have inside := profile.support_refines within
  have ends := onBounds_readback (target := data.targetPivot) band ⟨proof.1, proof.2.2.1⟩
  change ContactPort.onBand band data.sourcePivot data.targetPivot original.lower = original.lower ∧
    ContactPort.onBand band data.sourcePivot data.targetPivot original.upper = original.upper
  unfold ContactPort.onBand
  constructor
  · by_cases contained : band.Contains original.lower
    · rw [ite_eq_left contained]
      have value : original.lower = band.lower := Basic.le_antisymm _ _ inside.1 contained.1
      exact (congrArg (onBounds band data.sourcePivot data.targetPivot) value).trans (ends.1.trans value.symm)
    · rw [ite_eq_right contained]
  · by_cases contained : band.Contains original.upper
    · rw [ite_eq_left contained]
      have value : original.upper = band.upper := Basic.le_antisymm _ _ contained.2 inside.2
      exact (congrArg (onBounds band data.sourcePivot data.targetPivot) value).trans (ends.2.1.trans value.symm)
    · rw [ite_eq_right contained]

/-- The actual forward point is read at the retained original transverse clock and its transported pivot. -/
public def forward {time : Rational} (within : 0 ≤ time ∧ time ≤ 1) (pivot : Rational) : Canonical :=
  fiberPoint axis (arc.sweepClock time) (profile.move within pivot)

/-- Each endpoint point map agrees with its literal original keyed port evaluation. -/
public theorem forward_ends (zero : 0 ≤ (0 : Rational) ∧ (0 : Rational) ≤ 1)
    (one : 0 ≤ (1 : Rational) ∧ (1 : Rational) ≤ 1) (pivot : Rational) :
    profile.forward zero pivot = (arc.sweepPort false).point ((arc.sweepPort false).lift steps pivot) ∧
      profile.forward one pivot = (arc.sweepPort true).point ((arc.sweepPort true).lift steps pivot) := by
  have clock := arc.sweepClock_endpoints
  have scalar := profile.move_ends zero one pivot
  exact ⟨congrArg₂ (fiberPoint axis) clock.1 scalar.1, congrArg₂ (fiberPoint axis) clock.2 scalar.2⟩

/-- The supported move preserves the two signed sides of the finite profile. -/
private theorem sides {time : Rational} (within : 0 ≤ time ∧ time ≤ 1) (pivot : Rational) :
    (pivot ≤ (profile.sample time).sourcePivot ↔ profile.move within pivot ≤ (profile.sample time).targetPivot) ∧
      ((profile.sample time).sourcePivot ≤ pivot ↔ (profile.sample time).targetPivot ≤ profile.move within pivot) := by
  let data := profile.sample time
  have proof := profile.sample_proper within
  let band := support data proof
  unfold move ContactPort.onBand
  by_cases inside : band.Contains pivot
  · rw [ite_eq_left inside]
    exact onBounds_sides band ⟨proof.1, proof.2.2.1⟩ ⟨proof.2.1, proof.2.2.2⟩
  · rw [ite_eq_right inside]
    by_cases early : pivot < data.lower
    · have old := early.trans proof.1
      have new := early.trans proof.2.1
      exact ⟨⟨fun _ => new.le, fun _ => old.le⟩,
        ⟨fun later => False.elim (old.2 later), fun later => False.elim (new.2 later)⟩⟩
    · have late : data.upper < pivot :=
        Arithmetic.lt_of_not_ge_direct fun high => inside ⟨Arithmetic.le_of_not_gt_direct early, high⟩
      have old := proof.2.2.1.trans late
      have new := proof.2.2.2.trans late
      exact ⟨⟨fun before => False.elim (old.2 before), fun before => False.elim (new.2 before)⟩,
        ⟨fun _ => new.le, fun _ => old.le⟩⟩

/-- Outside the actual sampled-profile and root enclosure, the original mask has the exact directed chord side. -/
public theorem clip_iff {time pivot : Rational} (within : 0 ≤ time ∧ time ≤ 1)
    (inside : (axisSpan axis cell.sample.box).Contains pivot)
    (clear : let sampled := (profile.sample time).targetPivot
      let actual := (arc.sweepRoot time within steps).interval
      profile.move within pivot < min sampled actual.lower ∨ max sampled actual.upper < profile.move within pivot) :
    clipValue model (profile.forward within pivot) ≤ 0 ↔
      if arc.sweep.rising then pivot ≤ arc.sweepChord time else arc.sweepChord time ≤ pivot := by
  let root := arc.sweepRoot time within steps
  let output := profile.move within pivot
  let tag := profile.forward within pivot
  have moved := (profile.move_inside within inside).1
  have rootInside := arc.sweepRoot_within time within steps
  have low : (axisSpan axis cell.sample.box).Contains root.interval.lower :=
    ⟨rootInside.1, root.interval.valid.trans rootInside.2⟩
  have high : (axisSpan axis cell.sample.box).Contains root.interval.upper :=
    ⟨rootInside.1.trans root.interval.valid, rootInside.2⟩
  have selected := profile.sides within pivot
  rw [profile.source_eq time] at selected
  change output < min (profile.sample time).targetPivot root.interval.lower ∨
    max (profile.sample time).targetPivot root.interval.upper < output at clear
  have across := arc.sweepClock_inside within
  rcases clear with before | after
  · have relation := before.trans_le (Basic.min_le_left _ _)
    have fromChord := selected.1.mpr relation.le
    have neg : orientedValue arc.sweep.rising (clipValue model tag) < 0 :=
      (arc.sweep.strict_mono across moved low (before.trans_le (Basic.min_le_right _ _))).trans_le
        (root.lower_eq ▸ root.below)
    cases direction : arc.sweep.rising
    · rw [direction] at neg
      change -(clipValue model tag) < 0 at neg
      have pos := Arithmetic.neg_lt_neg_direct neg
      rw [neg_zero, neg_neg] at pos
      exact ⟨fun kept => False.elim (pos.2 kept), fun side => False.elim (relation.2 (selected.2.mp side))⟩
    · rw [direction] at neg
      exact ⟨fun _ => fromChord, fun _ => neg.le⟩
  · have relation := (Basic.le_max_left _ _).trans_lt after
    have fromChord := selected.2.mpr relation.le
    have pos : 0 < orientedValue arc.sweep.rising (clipValue model tag) :=
      (root.upper_eq ▸ root.above).trans_lt
        (arc.sweep.strict_mono across high moved ((Basic.le_max_right _ _).trans_lt after))
    cases direction : arc.sweep.rising
    · rw [direction] at pos
      change 0 < -(clipValue model tag) at pos
      have neg := Arithmetic.neg_lt_neg_direct pos
      rw [neg_zero, neg_neg] at neg
      exact ⟨fun _ => fromChord, fun _ => neg.le⟩
    · rw [direction] at pos
      exact ⟨fun kept => False.elim (pos.2 kept), fun side => False.elim (relation.2 (selected.1.mp side))⟩

end SweepProfile

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactArc
