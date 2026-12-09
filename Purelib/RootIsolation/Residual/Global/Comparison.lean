module

public import Purelib.RootIsolation.Residual.Global.Assignment
public import Purelib.RootIsolation.Exact.Ownership.Comparison
public import Purelib.RootIsolation.Exact.Separation
import Purelib.Tactic.Ring

/-!
# Quantitative readings of original residual-localization owners

One retained localization identifies its winding track with the same
original isolation owner. Finite comparison requests then bound actual
readings of that owner by the original rational localization sample.
-/

public section

namespace Purelib.RootIsolation.Residual.Global.Assignment

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Riemann.RootContinuation

variable {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
  {input : FTA.Squarefree.Input polynomial}

namespace Preparation

/-- Transport an original input owner selection to the exact retained isolation output.

The original track remains the index. The complete output identity transports
its actual owner bound and strict-refinement certificate; it replaces no
owner or selected track.
-/
@[expose] def retainedOwner (prepared : Preparation input)
    {track : Track.Basic.WindingOneTrack polynomial (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox polynomial)}
    (selected : Exact.Ownership.Basic.OwnerSelection input.isolation track) :
    Exact.Ownership.Basic.OwnerSelection prepared.output track := prepared.output_eq.symm ▸ selected

/-- Read an original selected owner directly from the retained isolation cache. -/
@[expose] def ownerTrack (prepared : Preparation input)
    {track : Track.Basic.WindingOneTrack polynomial (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox polynomial)}
    (selected : Exact.Ownership.Basic.OwnerSelection input.isolation track) :
    Track.Basic.WindingOneTrack polynomial (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox polynomial) :=
  (prepared.retainedOwner selected).ownerTrack

/-- Reading the retained cache returns the complete same nominal original owner track. -/
theorem ownerTrack_eq (prepared : Preparation input)
    {track : Track.Basic.WindingOneTrack polynomial (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox polynomial)}
    (selected : Exact.Ownership.Basic.OwnerSelection input.isolation track) :
    prepared.ownerTrack selected = selected.ownerTrack := by
  rcases prepared with ⟨elimination, output, eliminationSame, outputSame⟩
  cases outputSame
  rfl

/-- Every original selected-owner sample stays in its same original initial box read from the retained cache. -/
theorem ownerSample_inside (prepared : Preparation input)
    {track : Track.Basic.WindingOneTrack polynomial (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox polynomial)}
    (selected : Exact.Ownership.Basic.OwnerSelection input.isolation track) (index : Nat) :
    (prepared.ownerTrack selected).initial.box.Contains
      ((CoherentRoot.approximation (prepared.ownerTrack selected)).sample index) := by
  rw [CoherentRoot.approximation_sample]
  exact (CoherentRoot.state_refines_of_le (prepared.ownerTrack selected) (Nat.zero_le index)).contains
    (CoherentRoot.state (prepared.ownerTrack selected) index).box.contains_anchor

end Preparation

namespace AssignedResult

variable {sample : Gaussian.Basic.Canonical} {epsilon : Fraction.Rational}

/-- Compare a localized track with an exact supplied approximation of its retained owner. -/
def ownerApproximationEquivalent_of_owner_value (result : AssignedResult input sample epsilon)
    (prepared : Preparation input)
    (ownerRetained : {value : CoherentRoot.Approximation //
      value = CoherentRoot.approximation (prepared.ownerTrack result.owner)}) :
    Equivalent (CoherentRoot.approximation result.track) ownerRetained.val :=
  (prepared.retainedOwner result.owner).approximationEquivalent_of_owner_value
    input prepared.elimination (.canonical prepared.elimination) ownerRetained

/-- A localized track's original approximation agrees with its same original owner read from the retained cache. -/
def ownerApproximationEquivalent (result : AssignedResult input sample epsilon) (prepared : Preparation input) :
    Equivalent (CoherentRoot.approximation result.track)
      (CoherentRoot.approximation (prepared.ownerTrack result.owner)) :=
  (prepared.retainedOwner result.owner).approximationEquivalent input prepared.elimination
    (.canonical prepared.elimination)

/-- A retained finite floor beyond which the original owner's actual readings stay near the localization sample. -/
@[expose] def NearOwner (result : AssignedResult input sample epsilon) (prepared : Preparation input) : Type :=
  { floor : Nat // ∀ later, floor ≤ later →
    Gaussian.Norm.Basic.normSq
      ((CoherentRoot.approximation (prepared.ownerTrack result.owner)).sample later - sample) ≤ 38 * epsilon ^ 2 }

/-- Pay a near-owner floor using the same supplied original-owner approximation.

The zero starts, squared-radius request and returned right index are the
original ones. Equality changes only the proof-facing canonical endpoint;
the executable comparison consumes the supplied owner value.
-/
def nearOwner_of_owner_value (result : AssignedResult input sample epsilon) (prepared : Preparation input)
    (positive : 0 < epsilon)
    (ownerRetained : {value : CoherentRoot.Approximation //
      value = CoherentRoot.approximation (prepared.ownerTrack result.owner)}) :
    result.NearOwner prepared := by
  have targetPositive : 0 < epsilon ^ 2 := Fraction.Order.Arithmetic.pow_pos_direct positive 2
  let comparison := (result.ownerApproximationEquivalent_of_owner_value prepared ownerRetained).compare
    0 0 (epsilon ^ 2) targetPositive
  refine ⟨comparison.rightIndex, ?_⟩
  intro later order
  let retained := (CoherentRoot.approximation result.track).sample comparison.leftIndex
  have retainedInside : result.state.box.Contains retained := by
    change result.state.box.Contains ((CoherentRoot.approximation result.track).sample comparison.leftIndex)
    rw [CoherentRoot.approximation_sample]
    have originalInside := (CoherentRoot.state_refines_of_le result.track
      (Nat.zero_le comparison.leftIndex)).contains
        (CoherentRoot.state result.track comparison.leftIndex).box.contains_anchor
    change result.track.initial.box.Contains _ at originalInside
    rw [result.trackInitial] at originalInside
    exact originalInside
  have localized := result.bandNearSample retained retainedInside
  have radiusBound := Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Fraction.Order.Arithmetic.pow_le_pow_direct result.radiusPositive.le result.radiusLeRequested 2)
    (show (0 : Fraction.Rational) ≤ 18 by decide)
  have retainedNear : Gaussian.Norm.Basic.normSq (retained - sample) ≤ 18 * epsilon ^ 2 :=
    localized.trans radiusBound
  have close := comparison.close (Nat.le_refl comparison.leftIndex) order
  have ownerNearActual : Gaussian.Norm.Basic.normSq
      (ownerRetained.val.sample later - retained) ≤ epsilon ^ 2 := by
    rw [Gaussian.Norm.Bounds.normSq_sub_symm]
    exact close.le
  have ownerNear : Gaussian.Norm.Basic.normSq
      ((CoherentRoot.approximation (prepared.ownerTrack result.owner)).sample later - retained) ≤ epsilon ^ 2 := by
    rw [ownerRetained.property] at ownerNearActual
    exact ownerNearActual
  exact ((Gaussian.Norm.Bounds.normSq_sub_le_via _ retained sample).trans
    (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Fraction.Order.Arithmetic.add_le_add_direct ownerNear retainedNear) (by decide))).trans_eq (by ring1)

/-- Compute a finite original owner-reading floor with the actual localization sample's quantitative distance bound.

One comparison pays a squared-request tolerance between the original
localized track and its retained owner. The same localized state bounds
its actual anchor readings by eighteen squared radii, giving thirty-eight
squared requests for every later original owner reading.
-/
def nearOwner (result : AssignedResult input sample epsilon) (prepared : Preparation input)
    (positive : 0 < epsilon) : result.NearOwner prepared :=
  result.nearOwner_of_owner_value prepared positive
    ⟨CoherentRoot.approximation (prepared.ownerTrack result.owner), rfl⟩

/-- Two localized readings select the same retained original owner when their actual distance budget fits its gap.

Each localization supplies later readings of its same original owner near
its actual input sample. A shared later index and the measured sample
distance bound the owner-to-owner displacement. Distinct original boxes
would contradict the retained common positive isolation gap.
-/
theorem sameOwner_of_budget {firstSample secondSample : Gaussian.Basic.Canonical}
    {firstRadius secondRadius : Fraction.Rational}
    (first : AssignedResult input firstSample firstRadius) (second : AssignedResult input secondSample secondRadius)
    (prepared : Preparation input) (firstPositive : 0 < firstRadius) (secondPositive : 0 < secondRadius)
    (budget : 2 * (38 * firstRadius ^ 2 +
      2 * (Gaussian.Norm.Basic.normSq (firstSample - secondSample) + 38 * secondRadius ^ 2)) <
        prepared.output.separationGap) :
    (prepared.retainedOwner first.owner).owner = (prepared.retainedOwner second.owner).owner := by
  by_cases same : (prepared.retainedOwner first.owner).owner = (prepared.retainedOwner second.owner).owner
  · exact same
  · let firstNear := first.nearOwner prepared firstPositive
    let secondNear := second.nearOwner prepared secondPositive
    let index := max firstNear.val secondNear.val
    let firstPoint := (CoherentRoot.approximation (prepared.ownerTrack first.owner)).sample index
    let secondPoint := (CoherentRoot.approximation (prepared.ownerTrack second.owner)).sample index
    have firstBound := firstNear.property index (Data.Nat.Order.le_max_left _ _)
    have secondBound := secondNear.property index (Data.Nat.Order.le_max_right _ _)
    have lastBound : Gaussian.Norm.Basic.normSq (secondSample - secondPoint) ≤ 38 * secondRadius ^ 2 := by
      rw [Gaussian.Norm.Bounds.normSq_sub_symm]
      exact secondBound
    have close := Gaussian.Norm.Bounds.normSq_sub_le_weighted_sum firstPoint firstSample secondSample secondPoint
      (38 * firstRadius ^ 2) (Gaussian.Norm.Basic.normSq (firstSample - secondSample)) (38 * secondRadius ^ 2)
      firstBound (Fraction.Order.Basic.le_refl _) lastBound
    have lower := prepared.output.separationGap_lower
      (prepared.retainedOwner first.owner).owner (prepared.retainedOwner second.owner).owner same
      (prepared.ownerSample_inside first.owner index) (prepared.ownerSample_inside second.owner index)
    exact (not_lt_of_ge lower (close.trans_lt budget)).elim

/-- The same finite distance budget preserves the complete nominal original owner track in the retained cache. -/
theorem ownerTrack_eq_of_budget {firstSample secondSample : Gaussian.Basic.Canonical}
    {firstRadius secondRadius : Fraction.Rational}
    (first : AssignedResult input firstSample firstRadius) (second : AssignedResult input secondSample secondRadius)
    (prepared : Preparation input) (firstPositive : 0 < firstRadius) (secondPositive : 0 < secondRadius)
    (budget : 2 * (38 * firstRadius ^ 2 +
      2 * (Gaussian.Norm.Basic.normSq (firstSample - secondSample) + 38 * secondRadius ^ 2)) <
        prepared.output.separationGap) :
    prepared.ownerTrack first.owner = prepared.ownerTrack second.owner :=
  congrArg (fun index => prepared.output.tracks.get index)
    (first.sameOwner_of_budget second prepared firstPositive secondPositive budget)

end AssignedResult

end Purelib.RootIsolation.Residual.Global.Assignment
