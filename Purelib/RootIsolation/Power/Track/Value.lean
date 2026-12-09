module

public import Purelib.RootIsolation.Track.Basic
public import Purelib.Polynomial.Power.Gaussian
public import Purelib.Riemann.RootContinuation.CoherentRoot
public import Purelib.Approximation.Gaussian.Sequence.Tail
public import Purelib.Approximation.Gaussian.Sequence.Arithmetic.Power
public import Purelib.Approximation.Gaussian.Name.Coherent.Apart
public import Purelib.Approximation.Gaussian.Sequence.Name.Exact
public import Purelib.Data.Gaussian.Power.Residual.Bounds
public import Purelib.Data.Nat.Subtraction
import Purelib.Geometry.Rational.Box.Separation.Certificate
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Process.Sampling

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Data.Gaussian

/-!
# Division-safe power-root names from original winding tracks

A positive-degree power-polynomial track supplies its original cached
approximation. A finite residual threshold gives candidate apartness;
whole-ball preparation retains the same operational root. Its power equation
uses the original track's geometrically shrinking residuals.
-/

public section

namespace Purelib.RootIsolation.Power

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.Approximation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Name.Basic
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Sequence
open Purelib.Approximation.Gaussian.Sequence.Name
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Rational
open Purelib.Riemann.RootContinuation
open Purelib.Data.Nat

/-- The original winding-one track for a displayed positive-degree power polynomial. -/
abbrev Track (parameter : Data.Gaussian.Basic.Canonical) (degree : Nat.Positive.RootDegree)
    (ambient : Geometry.Rational.Box) :=
  RootIsolation.Track.Basic.WindingOneTrack (Power.Gaussian.rootPolynomial parameter degree) ambient

namespace Track

/-- The original geometric polynomial-residual scale of a power-root track. -/
@[expose] def residualScale {parameter : Data.Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {ambient : Geometry.Rational.Box} (track : Track parameter degree ambient) : Rat.Fraction.Rational :=
  CoherentRoot.residualScale (Power.Gaussian.rootPolynomial parameter degree) ambient track

/-- The original residual scale is nonnegative. -/
theorem residualScale_nonneg {parameter : Data.Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {ambient : Geometry.Rational.Box} (track : Track parameter degree ambient) : 0 ≤ track.residualScale :=
  CoherentRoot.residualScale_nonneg _ _ track

/-- Compute the first original residual index below one quarter of the radicand quadrance. -/
@[expose] def baseIndex {parameter : Data.Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {ambient : Geometry.Rational.Box} (track : Track parameter degree ambient) : Nat :=
  Geometric.Search.firstQuarterBelow track.residualScale 0 (Norm.Basic.normSq parameter / 4)

/-- Select the same original apartness floor from an exact retained residual scale.

The original radicand request and zero starting index are unchanged. The
same supplied scalar can be reused by power comparisons and later source
requests, without evaluating the track's residual bound again.
-/
def prepareBaseIndex {parameter : Data.Gaussian.Basic.Canonical}
    {degree : Nat.Positive.RootDegree} {ambient : Geometry.Rational.Box}
    (track : Track parameter degree ambient)
    (retainedScale : {value : Rat.Fraction.Rational // value = track.residualScale}) :
    {value : Nat // value = track.baseIndex} :=
  let index := Geometric.Search.firstQuarterBelow retainedScale.val 0 (Norm.Basic.normSq parameter / 4)
  ⟨index, congrArg (fun value : Rat.Fraction.Rational =>
    Geometric.Search.firstQuarterBelow value 0 (Norm.Basic.normSq parameter / 4)) retainedScale.property⟩

/-- Retain the original cached root approximation at or beyond its computed apartness index. -/
@[expose] def approximation {parameter : Data.Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {ambient : Geometry.Rational.Box} (track : Track parameter degree ambient) : ApproximationData :=
  (CoherentRoot.approximation track).tail track.baseIndex

set_option genInjectivity false in
/-- The exact saved numerical cache of one original power-root track.

The original track remains the nominal owner. Its checked root-state
prefix, actual approximation, residual scale, apartness floor and actual
tail are all retained values. This structure stays in Type zero and
stores no higher-universe certificate or coherent-name wrapper.
-/
structure Cache {parameter : Data.Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {ambient : Geometry.Rational.Box} (track : Track parameter degree ambient) : Type where
  /-- The exact original shared root-state thunk prefix. -/
  stateCache : {entries : List (CoherentRoot.StateCache.Entry track) //
    entries = CoherentRoot.StateCache.buildPrefix 64 (CoherentRoot.StateCache.first track)}
  /-- The actual complete approximation built from that same retained prefix. -/
  approximation : {value : ApproximationData // value = CoherentRoot.StateCache.approximation track stateCache.val}
  /-- The original residual scale shared by all retained requests. -/
  residualScale : {value : Rat.Fraction.Rational // value = Track.residualScale track}
  /-- The same original apartness floor selected using the saved residual scale. -/
  baseIndex : {value : Nat // value = Track.baseIndex track}
  /-- The actual tail clamped by that same retained apartness floor. -/
  tail : {value : ApproximationData // value = approximation.val.tail baseIndex.val}

namespace Cache

variable {parameter : Data.Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
  {ambient : Geometry.Rational.Box}

/-- Prepare one original track's numerical cache with each scalar and sample program computed once.

The supplied track is an actual value argument. Its residual scale pays
both the retained original apartness floor and later power requests; the
same cached floor clamps the single retained tail. The prefix and full
approximation are likewise shared by all subsequent readers.
-/
def prepare (track : Track parameter degree ambient) : Cache track :=
  let scale : {value : Rat.Fraction.Rational // value = Track.residualScale track} :=
    ⟨Track.residualScale track, rfl⟩
  let base := prepareBaseIndex track scale
  let states := CoherentRoot.StateCache.ofTrack track
  let approximation := CoherentRoot.StateCache.approximation track states
  let tail := approximation.tail base.val
  ⟨⟨states, rfl⟩, ⟨approximation, rfl⟩, scale, base, ⟨tail, rfl⟩⟩

variable {track : Track parameter degree ambient}

/-- The saved complete approximation is the original deterministic track program. -/
theorem approximation_eq (cached : Cache track) :
    cached.approximation.val = CoherentRoot.approximation track :=
  cached.approximation.property.trans
    (congrArg (CoherentRoot.StateCache.approximation track) cached.stateCache.property)

/-- The saved tail is the same original division-safe track approximation. -/
theorem tail_eq (cached : Cache track) : cached.tail.val = Track.approximation track :=
  cached.tail.property.trans
    (congrArg₂ (fun actual : ApproximationData => fun index => actual.tail index)
      cached.approximation_eq cached.baseIndex.property)

/-- Package the original certificate using these same saved numerical values.

The actual prefix and approximation are forwarded as values. Only the
certificate and coherent-name wrappers are formed; neither the shared
thunk prefix nor its approximation is prepared again.
-/
def root (cached : Cache track) : CoherentRoot.CertifiedName track :=
  CoherentRoot.CertifiedName.ofApproximation track
    (by rewrite [Power.Gaussian.rootPolynomial_degree]; exact degree.positive)
    cached.stateCache cached.approximation

/-- The packaged certificate uses the same retained complete approximation. -/
theorem root_approximation (cached : Cache track) : cached.root.approximation = cached.approximation.val := (rfl)

/-- The packaged certificate keeps the same retained root-state prefix. -/
theorem root_stateCache (cached : Cache track) : cached.root.stateCache = cached.stateCache.val := (rfl)

end Cache

/-- The tailed sample is the same original track sample at the retained maximum index. -/
theorem approximation_sample {parameter : Data.Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {ambient : Geometry.Rational.Box} (track : Track parameter degree ambient) (index : Nat) :
    track.approximation.sample index = (CoherentRoot.approximation track).sample (max track.baseIndex index) := rfl

/-- Every retained power-root sample satisfies the original geometrically shrinking power residual bound. -/
theorem sample_residual_le {parameter : Data.Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {ambient : Geometry.Rational.Box} (track : Track parameter degree ambient) (index : Nat) :
    Norm.Basic.normSq (track.approximation.sample index ^ degree.value - parameter) ≤
      quarterRadius track.residualScale index := by
  have original := CoherentRoot.sample_residual_le track
    (by rw [Power.Gaussian.rootPolynomial_degree]; exact degree.positive) (max track.baseIndex index)
  rw [Power.Gaussian.rootPolynomial_eval] at original
  exact original.trans (quarterRadius_antitone track.residualScale_nonneg
    ((Order.max_eq_natMax track.baseIndex index).symm ▸ Order.le_max_right track.baseIndex index))

/-- The retained tail keeps every sample below the original quarter-quadrance residual threshold. -/
theorem sample_residual_lt_target {parameter : Data.Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {ambient : Geometry.Rational.Box} (nonzero : parameter ≠ 0) (track : Track parameter degree ambient)
    (index : Nat) :
    Norm.Basic.normSq (track.approximation.sample index ^ degree.value - parameter) <
      Norm.Basic.normSq parameter / 4 := by
  have original := CoherentRoot.sample_residual_le track
    (by rw [Power.Gaussian.rootPolynomial_degree]; exact degree.positive) (max track.baseIndex index)
  rw [Power.Gaussian.rootPolynomial_eval] at original
  have thresholdPositive := Rat.Fraction.Order.Field.div_pos_direct
    (Norm.Basic.normSq_pos nonzero) (show (0 : Rat.Fraction.Rational) < 4 by decide)
  have baseSmall := Geometric.Search.firstQuarterBelow_accurate track.residualScale track.residualScale_nonneg
    0 (Norm.Basic.normSq parameter / 4) thresholdPositive
  exact original.trans_lt ((quarterRadius_antitone track.residualScale_nonneg
    ((Order.max_eq_natMax track.baseIndex index).symm ▸ Order.le_max_left track.baseIndex index)).trans_lt baseSmall)

/-- Candidate apartness follows from the same original tail's power residual bounds. -/
@[expose] def possibleApart {parameter : Data.Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {ambient : Geometry.Rational.Box} (nonzero : parameter ≠ 0) (track : Track parameter degree ambient) :
    Approximation.Gaussian.Process.Apart.Possible.PossibleApart track.approximation.toProcess where
  lowerSq := min 1 (Norm.Basic.normSq parameter / 4)
  positive := Rat.Fraction.Order.Basic.lt_min (by decide)
    (Rat.Fraction.Order.Field.div_pos_direct (Norm.Basic.normSq_pos nonzero) (by decide))
  lower := by
    intro state value possible
    rcases possible with ⟨later, _order, rfl⟩
    exact Data.Gaussian.Power.Residual.Bounds.normSq_lower_of_power_residual degree.positive
      (sample_residual_lt_target nonzero track later).le

/-- The original tailed power-root approximation as a coherent persistent name. -/
@[expose] def rawRoot {parameter : Data.Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {ambient : Geometry.Rational.Box} (track : Track parameter degree ambient) : CoherentNamed :=
  CoherentNamed.ofApproximation track.approximation

/-- The retained apartness tail describes the same operational root as the original cached track name. -/
@[expose] def rawRoot_equivalent_named {parameter : Data.Gaussian.Basic.Canonical}
    {degree : Nat.Positive.RootDegree} {ambient : Geometry.Rational.Box} (track : Track parameter degree ambient) :
    NamedEquivalent track.rawRoot.name (CoherentRoot.named track).name :=
  NamedEquivalent.symm (Equivalence.approximationEquivalent_toNamed
    ((CoherentRoot.approximation track).tail_equivalent track.baseIndex))

/-- Prepare the original power-root name for division using its computed candidate lower bound. -/
@[expose] def root {parameter : Data.Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {ambient : Geometry.Rational.Box} (nonzero : parameter ≠ 0) (track : Track parameter degree ambient) :
    CoherentNamed := track.rawRoot.apartify (possibleApart nonzero track)

/-- Division preparation preserves operational agreement with the same original winding-track name. -/
@[expose] def root_equivalent_named {parameter : Data.Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {ambient : Geometry.Rational.Box} (nonzero : parameter ≠ 0) (track : Track parameter degree ambient) :
    NamedEquivalent (root nonzero track).name (CoherentRoot.named track).name :=
  (NamedEquivalent.symm (track.rawRoot.apartifyEquivalent (possibleApart nonzero track))).trans
    track.rawRoot_equivalent_named

/-- Whole-ball apartness belongs to exactly the prepared original power-root name. -/
@[expose] def rootApart {parameter : Data.Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {ambient : Geometry.Rational.Box} (nonzero : parameter ≠ 0) (track : Track parameter degree ambient) :
    Named.Apart (root nonzero track).name where
  certificate := Approximation.Gaussian.Process.Apart.Preparation.apartifyApart (possibleApart nonzero track)

/-- Whole-ball preparation keeps the original clipped radicand floor scaled by one eighth. -/
theorem rootApart_lowerSq {parameter : Data.Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {ambient : Geometry.Rational.Box} (nonzero : parameter ≠ 0) (track : Track parameter degree ambient) :
    (rootApart nonzero track).certificate.lowerSq = min 1 (Norm.Basic.normSq parameter / 4) / 8 := rfl

/-- Every possible prepared power-root reading stays inside the original track ambient box.

Whole-ball preparation retains an original finite source state. Its possible
readings are later samples of the same original nested winding track. -/
theorem root_possible_inside {parameter : Data.Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {ambient : Geometry.Rational.Box} (nonzero : parameter ≠ 0) (track : Track parameter degree ambient)
    (state : (root nonzero track).name.process.State) {value : Data.Gaussian.Basic.Canonical}
    (possible : (root nonzero track).name.process.Possible state value) : ambient.Contains value := by
  change track.approximation.Possible state.source value at possible
  rcases possible with ⟨later, _order, rfl⟩
  change ambient.Contains ((CoherentRoot.approximation track).sample (max track.baseIndex later))
  rw [CoherentRoot.approximation_sample]
  exact (CoherentRoot.state track (max track.baseIndex later)).refinesAmbient.contains
    (CoherentRoot.state track (max track.baseIndex later)).box.contains_anchor

/-- Every possible prepared root reading lies inside the same original initial winding box.

The actual retained tail sample is the anchor of a later state of the same
track. Its original nesting certificate refines the initial state box.
-/
theorem root_possible_inside_initial {parameter : Data.Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {ambient : Geometry.Rational.Box} (nonzero : parameter ≠ 0) (track : Track parameter degree ambient)
    (state : (root nonzero track).name.process.State) {value : Data.Gaussian.Basic.Canonical}
    (possible : (root nonzero track).name.process.Possible state value) : track.initial.box.Contains value := by
  change track.approximation.Possible state.source value at possible
  rcases possible with ⟨later, _order, rfl⟩
  change track.initial.box.Contains ((CoherentRoot.approximation track).sample (max track.baseIndex later))
  rw [CoherentRoot.approximation_sample]
  exact (CoherentRoot.state_refines_of_le track (Nat.zero_le (max track.baseIndex later))).contains
    (CoherentRoot.state track (max track.baseIndex later)).box.contains_anchor

/-- Every possible prepared root reading pays its same original radicand's quarter-residual threshold.

Whole-ball preparation retains an actual later sample of the original
apartness tail. Its original base index already pays this residual request,
so no new sample floor, comparison, or output program is constructed.
-/
theorem root_possible_residual {parameter : Data.Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {ambient : Geometry.Rational.Box} (nonzero : parameter ≠ 0) (track : Track parameter degree ambient)
    (state : (root nonzero track).name.process.State) {value : Data.Gaussian.Basic.Canonical}
    (possible : (root nonzero track).name.process.Possible state value) :
    Norm.Basic.normSq (value ^ degree.value - parameter) <
      Norm.Basic.normSq parameter / 4 := by
  change track.approximation.Possible state.source value at possible
  rcases possible with ⟨later, _order, rfl⟩
  exact sample_residual_lt_target nonzero track later

/-- Every possible prepared unit-root reading has squared norm at most five halves.

The same original possible-reading residual and unit radicand meet the
owned positive-power norm bound. This applies to arbitrary displayed
positive degree and preserves the prepared root's original process.
-/
theorem root_possible_normSq_le {parameter : Data.Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {ambient : Geometry.Rational.Box} (nonzero : parameter ≠ 0)
    (unit : Norm.Basic.normSq parameter = 1) (track : Track parameter degree ambient)
    (state : (root nonzero track).name.process.State) {value : Data.Gaussian.Basic.Canonical}
    (possible : (root nonzero track).name.process.Possible state value) :
    Norm.Basic.normSq value ≤ (5 / 2 : Rat.Fraction.Rational) := by
  have paid := root_possible_residual nonzero track state possible
  have unitPaid : Norm.Basic.normSq (value ^ degree.value - parameter) ≤
      (1 / 4 : Rat.Fraction.Rational) :=
    paid.le.trans_eq (congrArg (fun quadrance : Rat.Fraction.Rational => quadrance / 4) unit)
  exact Data.Gaussian.Power.Residual.Bounds.normSq_le_five_halves_of_power_residual
    degree.positive unit unitPaid

/-- Separated original initial winding boxes give operationally distinct prepared names.

The original boxes provide a positive coordinate gap. Every sampled name
reading remains in its own original box, so one finite comparison request
at the squared gap contradicts operational equivalence. -/
theorem root_not_equivalent_of_initial_separated {parameter : Data.Gaussian.Basic.Canonical}
    {degree : Nat.Positive.RootDegree} {firstBox secondBox : Geometry.Rational.Box}
    (nonzero : parameter ≠ 0) (first : Track parameter degree firstBox) (second : Track parameter degree secondBox)
    (separated : first.initial.box.Separated second.initial.box) :
    NamedEquivalent (root nonzero first).name (root nonzero second).name → False := by
  intro equivalent
  let certificate := Geometry.Rational.Box.separationCertificate separated
  let comparison := equivalent.compare 0 0 (certificate.gap ^ 2)
    (Rat.Fraction.Order.Arithmetic.pow_pos_direct certificate.positive 2)
  have close := comparison.close (Nat.le_refl comparison.leftIndex) (Nat.le_refl comparison.rightIndex)
  have firstInside := root_possible_inside_initial nonzero first
    (Process.Sampling.stateAt (root nonzero first).name.process (root nonzero first).name.state comparison.leftIndex)
    (Process.Sampling.witnessAt_possible _ _ _)
  have secondInside := root_possible_inside_initial nonzero second
    (Process.Sampling.stateAt (root nonzero second).name.process (root nonzero second).name.state comparison.rightIndex)
    (Process.Sampling.witnessAt_possible _ _ _)
  exact (not_lt_of_ge (certificate.lower firstInside secondInside)) close

/-- Separated original ambient boxes give operationally distinct prepared power-root names.

Both retained initial boxes refine their original ambients. Their inherited
positive separation excludes equivalence of those same original root programs.
-/
theorem root_not_equivalent_of_separated {parameter : Data.Gaussian.Basic.Canonical}
    {degree : Nat.Positive.RootDegree} {firstBox secondBox : Geometry.Rational.Box}
    (nonzero : parameter ≠ 0) (first : Track parameter degree firstBox) (second : Track parameter degree secondBox)
    (separated : firstBox.Separated secondBox) :
    NamedEquivalent (root nonzero first).name (root nonzero second).name → False :=
  root_not_equivalent_of_initial_separated nonzero first second
    (separated.of_refines first.initial.refinesAmbient second.initial.refinesAmbient)

/-- Compare the supplied original powered tail with its radicand using one saved residual scale.

The tail keeps its exact original track identity. Each request uses the
same supplied scalar, original maximum start and quarter-radius search;
no residual scale, base index or root approximation is prepared again.
-/
@[expose] def powerApproximation_equivalent_parameter_of_values {parameter : Data.Gaussian.Basic.Canonical}
    {degree : Nat.Positive.RootDegree} {ambient : Geometry.Rational.Box}
    (track : Track parameter degree ambient) (source : ApproximationData)
    (source_eq : source = track.approximation)
    (retainedScale : {value : Rat.Fraction.Rational // value = track.residualScale}) :
    Equivalent (Arithmetic.Power.approximation source degree.value)
      (Sequence.Constant.constantApproximation parameter) where
  compare := by
    intro leftStart rightStart target positive
    let start := max leftStart rightStart
    let index := Geometric.Search.firstQuarterBelow retainedScale.val start target
    have scaleNonnegative : 0 ≤ retainedScale.val :=
      Eq.mpr (congrArg (fun value : Rat.Fraction.Rational => 0 ≤ value) retainedScale.property)
        track.residualScale_nonneg
    have small := Geometric.Search.firstQuarterBelow_accurate retainedScale.val scaleNonnegative
      start target positive
    exact
      { leftIndex := index
        rightIndex := index
        left_ge := ((Order.max_eq_natMax leftStart rightStart).symm ▸ Order.le_max_left leftStart rightStart).trans
          (Geometric.Search.firstQuarterBelow_ge retainedScale.val start target)
        right_ge := ((Order.max_eq_natMax leftStart rightStart).symm ▸ Order.le_max_right leftStart rightStart).trans
          (Geometric.Search.firstQuarterBelow_ge retainedScale.val start target)
        close := by
          intro leftLater _rightLater leftOrder _rightOrder
          change Norm.Basic.normSq (source.sample leftLater ^ degree.value - parameter) < target
          have sampleRead := congrArg (fun actual : ApproximationData => actual.sample leftLater) source_eq
          have valueRead := congrArg (fun actual : Data.Gaussian.Basic.Canonical =>
            Norm.Basic.normSq (actual ^ degree.value - parameter)) sampleRead
          have residual : Norm.Basic.normSq (source.sample leftLater ^ degree.value - parameter) ≤
              quarterRadius retainedScale.val leftLater :=
            (valueRead.trans_le (sample_residual_le track leftLater)).trans_eq
              (congrArg (fun value : Rat.Fraction.Rational => quarterRadius value leftLater)
                retainedScale.property.symm)
          exact residual.trans_lt
            ((quarterRadius_antitone scaleNonnegative leftOrder).trans_lt small) }

/-- The original pointwise-powered tail is operationally the exact radicand.

Finite comparison indices are selected from the original residual scale.
The same original samples supply every permitted later reading. -/
@[expose] def powerApproximation_equivalent_parameter {parameter : Data.Gaussian.Basic.Canonical}
    {degree : Nat.Positive.RootDegree} {ambient : Geometry.Rational.Box} (track : Track parameter degree ambient) :
    Equivalent (Arithmetic.Power.approximation track.approximation degree.value)
      (Sequence.Constant.constantApproximation parameter) where
  compare := by
    intro leftStart rightStart target positive
    let retainedScale := track.residualScale
    exact (powerApproximation_equivalent_parameter_of_values track track.approximation rfl
      ⟨retainedScale, rfl⟩).compare leftStart rightStart target positive

/-- The positive power of the original raw root agrees with the exact radicand. -/
@[expose] def rawRoot_power {parameter : Data.Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {ambient : Geometry.Rational.Box} (track : Track parameter degree ambient) :
    NamedEquivalent (Name.Coherent.Power.positivePower track.rawRoot (degree.value - 1)).name
      (Named.exact parameter) := by
  have degreeSplit : degree.value - 1 + 1 = degree.value :=
    (Nat.add_comm _ _).trans (Subtraction.add_sub_of_le degree.positive)
  have toPowered := Arithmetic.Power.positivePower_toApproximation track.approximation (degree.value - 1)
  rw [degreeSplit] at toPowered
  exact toPowered.trans
    ((Equivalence.approximationEquivalent_toNamed track.powerApproximation_equivalent_parameter).trans
      (NamedEquivalent.symm (Sequence.Name.Exact.exact_toConstantNamed parameter)))

/-- The division-safe original root retains its operational power equation. -/
@[expose] def root_power {parameter : Data.Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {ambient : Geometry.Rational.Box} (nonzero : parameter ≠ 0) (track : Track parameter degree ambient) :
    NamedEquivalent (Name.Coherent.Power.positivePower (root nonzero track) (degree.value - 1)).name
      (Named.exact parameter) :=
  (Name.Coherent.Power.positivePower_respects (root nonzero track) track.rawRoot
    (NamedEquivalent.symm (track.rawRoot.apartifyEquivalent (possibleApart nonzero track)))
    (degree.value - 1)).trans track.rawRoot_power

/-- Compose the supplied powered-sample and residual comparisons for the same actual raw name. -/
private def rawPowerComparison {parameter : Data.Gaussian.Basic.Canonical}
    {degree : Nat.Positive.RootDegree} (source : ApproximationData)
    (raw : CoherentNamed) (raw_eq : raw = CoherentNamed.ofApproximation source)
    (toPowered : NamedEquivalent
      (Name.Coherent.Power.positivePower (CoherentNamed.ofApproximation source) (degree.value - 1)).name
      (Arithmetic.Power.approximation source degree.value).toNamed)
    (residual : Equivalent (Arithmetic.Power.approximation source degree.value)
      (Sequence.Constant.constantApproximation parameter)) :
    NamedEquivalent (Name.Coherent.Power.positivePower raw (degree.value - 1)).name
      (Named.exact parameter) := by
  have powered := toPowered.trans
    ((Equivalence.approximationEquivalent_toNamed residual).trans
      (NamedEquivalent.symm (Sequence.Name.Exact.exact_toConstantNamed parameter)))
  exact Eq.mpr (congrArg (fun actual : CoherentNamed =>
    NamedEquivalent (Name.Coherent.Power.positivePower actual (degree.value - 1)).name
      (Named.exact parameter)) raw_eq) powered

/-- The retained raw root satisfies its power equation using one supplied residual scale.

The original powered-sample and exact-constant comparisons are composed
in the same order. The actual source supplies the power approximation;
the supplied scale pays every residual request without being recomputed.
-/
def rawRoot_power_of_values_with_scale {parameter : Data.Gaussian.Basic.Canonical}
    {degree : Nat.Positive.RootDegree} {ambient : Geometry.Rational.Box}
    (track : Track parameter degree ambient) (source : ApproximationData)
    (source_eq : source = track.approximation) (raw : CoherentNamed)
    (raw_eq : raw = CoherentNamed.ofApproximation source)
    (retainedScale : {value : Rat.Fraction.Rational // value = track.residualScale}) :
    NamedEquivalent (Name.Coherent.Power.positivePower raw (degree.value - 1)).name
      (Named.exact parameter) := by
  have degreeSplit : degree.value - 1 + 1 = degree.value :=
    (Nat.add_comm _ _).trans (Subtraction.add_sub_of_le degree.positive)
  have toPowered := Arithmetic.Power.positivePower_toApproximation source (degree.value - 1)
  rw [degreeSplit] at toPowered
  have residual : Equivalent (Arithmetic.Power.approximation source degree.value)
      (Sequence.Constant.constantApproximation parameter) :=
    powerApproximation_equivalent_parameter_of_values track source source_eq retainedScale
  exact rawPowerComparison (parameter := parameter) (degree := degree) source raw raw_eq toPowered residual

/-- The power equation of an actual retained tail and its actual coherent wrapper.

The tail equality identifies the original power-track samples. Its existing
residual comparator keeps the same finite search and both starting bounds;
repeated multiplication consumes the supplied approximation and raw name.
-/
def rawRoot_power_of_values {parameter : Data.Gaussian.Basic.Canonical}
    {degree : Nat.Positive.RootDegree} {ambient : Geometry.Rational.Box}
    (track : Track parameter degree ambient) (source : ApproximationData)
    (source_eq : source = track.approximation) (raw : CoherentNamed)
    (raw_eq : raw = CoherentNamed.ofApproximation source) :
    NamedEquivalent (Name.Coherent.Power.positivePower raw (degree.value - 1)).name
      (Named.exact parameter) := by
  have degreeSplit : degree.value - 1 + 1 = degree.value :=
    (Nat.add_comm _ _).trans (Subtraction.add_sub_of_le degree.positive)
  have toPowered := Arithmetic.Power.positivePower_toApproximation source (degree.value - 1)
  rw [degreeSplit] at toPowered
  have residual : Equivalent (Arithmetic.Power.approximation source degree.value)
      (Sequence.Constant.constantApproximation parameter) :=
    Eq.mpr (congrArg (fun actual : ApproximationData =>
      Equivalent (Arithmetic.Power.approximation actual degree.value)
        (Sequence.Constant.constantApproximation parameter)) source_eq)
      track.powerApproximation_equivalent_parameter
  exact rawPowerComparison (parameter := parameter) (degree := degree) source raw raw_eq toPowered residual

/-- Compare an actual saved division-safe root with its supplied actual raw tail.

Only the original scalar candidate-apart certificate is transported. The
unchanged apartness comparator receives the actual raw name and does not
construct the saved division-safe output again.
-/
def root_equivalent_raw_of_values {parameter : Data.Gaussian.Basic.Canonical}
    {degree : Nat.Positive.RootDegree} {ambient : Geometry.Rational.Box}
    (nonzero : parameter ≠ 0) (track : Track parameter degree ambient)
    (source : ApproximationData) (source_eq : source = track.approximation)
    (raw : CoherentNamed) (raw_eq : raw = CoherentNamed.ofApproximation source)
    (value : CoherentNamed) (value_eq : value = root nonzero track) :
    NamedEquivalent value.name raw.name := by
  have rawOriginal : raw = track.rawRoot :=
    raw_eq.trans (congrArg CoherentNamed.ofApproximation source_eq)
  let apart : Process.Apart.Possible.PossibleApart raw.name.process :=
    Eq.mpr (congrArg (fun actual : CoherentNamed =>
      Process.Apart.Possible.PossibleApart actual.name.process) rawOriginal)
      (possibleApart nonzero track)
  have prepared_eq : raw.apartify apart = root nonzero track := by
    cases rawOriginal
    rfl
  exact Eq.mpr (congrArg (fun actual : CoherentNamed => NamedEquivalent actual.name raw.name)
    (value_eq.trans prepared_eq.symm)) (NamedEquivalent.symm (raw.apartifyEquivalent apart))

/-- Compare a saved division-safe root with its exact retained complete approximation.

The supplied base approximation, base index, derived tail, raw name and
root value retain their original whole-value readbacks. The original
apartness comparison and reversed tail comparison occur in the same order,
without constructing another approximation or searching for another index.
-/
def root_equivalent_named_of_values {parameter : Data.Gaussian.Basic.Canonical}
    {degree : Nat.Positive.RootDegree} {ambient : Geometry.Rational.Box}
    (nonzero : parameter ≠ 0) (track : Track parameter degree ambient)
    (baseApproximation : {value : ApproximationData // value = CoherentRoot.approximation track})
    (baseIndex : {value : Nat // value = track.baseIndex})
    (source : ApproximationData) (source_eq : source = baseApproximation.val.tail baseIndex.val)
    (raw : CoherentNamed) (raw_eq : raw = CoherentNamed.ofApproximation source)
    (value : CoherentNamed) (value_eq : value = root nonzero track) :
    NamedEquivalent value.name baseApproximation.val.toNamed := by
  have originalSource : source = track.approximation :=
    source_eq.trans (congrArg₂ (fun actual : ApproximationData => fun index => actual.tail index)
      baseApproximation.property baseIndex.property)
  let valueToRaw := root_equivalent_raw_of_values nonzero track source originalSource raw raw_eq value value_eq
  have rawRead : raw.name = source.toNamed := congrArg CoherentNamed.name raw_eq
  let tailComparison : Equivalent baseApproximation.val source :=
    Eq.mpr (congrArg (fun actual : ApproximationData => Equivalent baseApproximation.val actual) source_eq)
      (baseApproximation.val.tail_equivalent baseIndex.val)
  let rawToNamed : NamedEquivalent raw.name baseApproximation.val.toNamed :=
    (Equivalence.approximationEquivalent_toNamed tailComparison).symm.transport rawRead.symm rfl
  exact valueToRaw.trans rawToNamed

/-- Construct the original division-safe root from its actual retained tail and raw name.

Only the original candidate-apart certificate is transported to the supplied
raw value. The original apartify operation consumes that value once; the
readback identifies its complete result with the original root constructor.
-/
def prepareRoot {parameter : Data.Gaussian.Basic.Canonical}
    {degree : Nat.Positive.RootDegree} {ambient : Geometry.Rational.Box}
    (nonzero : parameter ≠ 0) (track : Track parameter degree ambient)
    (source : ApproximationData) (source_eq : source = track.approximation)
    (raw : CoherentNamed) (raw_eq : raw = CoherentNamed.ofApproximation source) :
    {value : CoherentNamed // value = root nonzero track} := by
  have rawOriginal : raw = track.rawRoot :=
    raw_eq.trans (congrArg CoherentNamed.ofApproximation source_eq)
  let apart : Process.Apart.Possible.PossibleApart raw.name.process :=
    Eq.mpr (congrArg (fun actual : CoherentNamed =>
      Process.Apart.Possible.PossibleApart actual.name.process) rawOriginal)
      (possibleApart nonzero track)
  have same : raw.apartify apart = root nonzero track := by
    cases rawOriginal
    rfl
  exact ⟨raw.apartify apart, same⟩

/-- Compose the supplied powered raw-name comparison with the same actual raw power equation. -/
private def rootPowerComparison {parameter : Data.Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    (value raw : CoherentNamed)
    (toRaw : NamedEquivalent (Name.Coherent.Power.positivePower value (degree.value - 1)).name
      (Name.Coherent.Power.positivePower raw (degree.value - 1)).name)
    (powered : NamedEquivalent (Name.Coherent.Power.positivePower raw (degree.value - 1)).name
      (Named.exact parameter)) :
    NamedEquivalent (Name.Coherent.Power.positivePower value (degree.value - 1)).name
      (Named.exact parameter) := toRaw.trans powered

/-- Lift the same retained raw power equation through the supplied division-safe root comparison.

The actual tail, raw name, root value and raw power relation are inputs.
The original powered raw-name comparison is composed with that same saved
relation, without rebuilding its powered-sample or residual computations.
-/
def root_power_of_values_from_raw {parameter : Data.Gaussian.Basic.Canonical}
    {degree : Nat.Positive.RootDegree} {ambient : Geometry.Rational.Box}
    (nonzero : parameter ≠ 0) (track : Track parameter degree ambient)
    (source : ApproximationData) (source_eq : source = track.approximation)
    (raw : CoherentNamed) (raw_eq : raw = CoherentNamed.ofApproximation source)
    (value : CoherentNamed) (value_eq : value = root nonzero track)
    (rawPower : NamedEquivalent (Name.Coherent.Power.positivePower raw (degree.value - 1)).name
      (Named.exact parameter)) :
    NamedEquivalent (Name.Coherent.Power.positivePower value (degree.value - 1)).name
      (Named.exact parameter) :=
  let toRaw := Name.Coherent.Power.positivePower_respects value raw
    (root_equivalent_raw_of_values nonzero track source source_eq raw raw_eq value value_eq)
    (degree.value - 1)
  rootPowerComparison (parameter := parameter) (degree := degree) value raw toRaw rawPower

/-- The saved division-safe root satisfies its original power equation using one retained residual scale.

The supplied source, raw name and root value remain the arithmetic inputs.
The original apartness and powered-sample comparison tree is unchanged,
and its residual branch consumes the same saved scalar on every request.
-/
def root_power_of_values_with_scale {parameter : Data.Gaussian.Basic.Canonical}
    {degree : Nat.Positive.RootDegree} {ambient : Geometry.Rational.Box}
    (nonzero : parameter ≠ 0) (track : Track parameter degree ambient)
    (source : ApproximationData) (source_eq : source = track.approximation)
    (raw : CoherentNamed) (raw_eq : raw = CoherentNamed.ofApproximation source)
    (value : CoherentNamed) (value_eq : value = root nonzero track)
    (retainedScale : {value : Rat.Fraction.Rational // value = track.residualScale}) :
    NamedEquivalent (Name.Coherent.Power.positivePower value (degree.value - 1)).name
      (Named.exact parameter) :=
  let toRaw := Name.Coherent.Power.positivePower_respects value raw
    (root_equivalent_raw_of_values nonzero track source source_eq raw raw_eq value value_eq)
    (degree.value - 1)
  let powered := rawRoot_power_of_values_with_scale track source source_eq raw raw_eq retainedScale
  rootPowerComparison (parameter := parameter) (degree := degree) value raw toRaw powered

/-- The original power equation using the supplied tail, raw name and saved division-safe value.

The original apartness and pointwise-power comparison chain is retained.
All arithmetic comparison auxiliaries start from the supplied actual values;
no default root or original cached approximation is produced by this reader.
-/
def root_power_of_values {parameter : Data.Gaussian.Basic.Canonical}
    {degree : Nat.Positive.RootDegree} {ambient : Geometry.Rational.Box}
    (nonzero : parameter ≠ 0) (track : Track parameter degree ambient)
    (source : ApproximationData) (source_eq : source = track.approximation)
    (raw : CoherentNamed) (raw_eq : raw = CoherentNamed.ofApproximation source)
    (value : CoherentNamed) (value_eq : value = root nonzero track) :
    NamedEquivalent (Name.Coherent.Power.positivePower value (degree.value - 1)).name
      (Named.exact parameter) :=
  let toRaw := Name.Coherent.Power.positivePower_respects value raw
    (root_equivalent_raw_of_values nonzero track source source_eq raw raw_eq value value_eq)
    (degree.value - 1)
  let powered := rawRoot_power_of_values track source source_eq raw raw_eq
  rootPowerComparison (parameter := parameter) (degree := degree) value raw toRaw powered

end Track

end Purelib.RootIsolation.Power
