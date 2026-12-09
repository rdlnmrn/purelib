module
public import Purelib.Riemann.Branches.PreparedSheetContinuationCore
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Riemann.RootContinuation.SquareRootReconditioning
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Riemann.Topology.SquareRootContinuationChain

import Purelib.RootIsolation.SquareRoot.Clearance.QuadraticCoefficientClearance
import Purelib.RootIsolation.SquareRoot.Clearance.ExactQuadraticOwnerClearance
import Purelib.Riemann.RootContinuation.UniformSquareRootPreparation
import Purelib.RootIsolation.SquareRoot.Owner.Transport
import Purelib.Riemann.RootContinuation.CertifiedSquareRoot
import Purelib.RootIsolation.Newton.Restart.Separated.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Clearance.Box.Boundary.Basic
import Purelib.Riemann.RootContinuation.SquareRootContinuation
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Polynomial.Power.Gaussian
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Riemann.RootContinuation.SquareRootDegree
import Purelib.RootIsolation.SquareRoot.Clearance.QuadraticLineClearance
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.RootIsolation.Track.Basic
import Purelib.Polynomial.Clearance.Box.Line.Basic
import Purelib.RootIsolation.State.WindingOne.Basic
import Mathlib.Order.Basic


open Purelib.Data.Rat.Fraction.Order

/-!
# Congruent prepared continuation and sheet-independent finite mesh checks

Source-root equivalence, cached start certificates, variation congruence
bounds, and sheet-independent finite mesh safety checks.
-/

variable {mode : Purelib.Polynomial.Geometry.ClearPath.ClearSegment.Mode}

namespace Purelib.Riemann.Branches.PreparedSheetContinuation

open Purelib.RootIsolation.Track
open Purelib.Data.Rat
open Purelib.Riemann.Branches Purelib.Riemann.Integration Purelib.Riemann.RootContinuation
open Purelib.RootIsolation.SquareRoot.Clearance.ExactQuadraticOwnerClearance
open Purelib.RootIsolation.SquareRoot.Clearance.QuadraticLineClearance.ExactQuadraticOwnerClearance
open Purelib.Data.Gaussian
open Purelib.Polynomial
open Purelib.RootIsolation.SquareRoot.Clearance
open Purelib.Approximation.Gaussian

open Purelib.Polynomial in
open Purelib.Riemann.Branches in
open Purelib.RootIsolation.SquareRoot.Clearance in
/-- Box identities and fixed quadratic clearance bounds for the actual cached advancement.

The certificate retains ambient dominance, the quadratic budget, and separate quarter-square bounds for the left ambient
clearance and the overall clearance. -/
public structure QuadraticAdvanceCache
    {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (within : segment.WithinAmbient) (left : Endpoint)
    (owner : Owner (polynomial.eval (segment.pointAt left.parameter)))
    (request : StepRequest)
    (cached : CachedSource segment left owner request)
    (cachedSmall : ClearSheetContinuation.variationBound segment
      left.parameter request.endpoint.parameter <
        cached.preparedOwner.track.initial.clearance.bound) : Prop where
  /-- The actual advanced initial box equals the retained prepared source box. -/ initialBox :
    (advanceCached segment within left owner request cached
      cachedSmall).track.initial.box = cached.preparedOwner.track.initial.box
  /-- The actual advanced ambient box equals the retained prepared source ambient box. -/ ambientBox :
    (advanceCached segment within left owner request cached
      cachedSmall).ambient = cached.preparedOwner.ambient
  /-- The specified quadratic transport floor is no greater than the indexed owner's clearance. -/ clearanceFloor :
    quadraticAmbientTransportFloor ≤
    (advanceCached segment within left owner request cached
      cachedSmall).track.initial.clearance.bound
  /-- The advanced left ambient clearance is at most one quarter of the squared source left clearance. -/
    ambientLeftQuarterSq :
    (advanceCached segment within left owner request cached
        cachedSmall).track.initial.ambientLeftClearance.bound ≤
      cached.preparedOwner.track.initial.ambientLeftClearance.bound ^ 2 / 4
  /-- The advanced overall clearance is at most one quarter of the squared source left clearance. -/ clearanceQuarterSq
    :
    (advanceCached segment within left owner request cached
        cachedSmall).track.initial.clearance.bound ≤
      cached.preparedOwner.track.initial.ambientLeftClearance.bound ^ 2 / 4
  /-- The indexed owner's clearance is dominated by each of its retained ambient clearances. -/ dominance :
    AmbientClearanceDominance
    (advanceCached segment within left owner request cached cachedSmall)
  /-- The indexed owner retains the certified quadratic ambient budget. -/ budget :
    QuadraticAmbientBudget
    (advanceCached segment within left owner request cached cachedSmall)

open Purelib.Data.Gaussian in
open Purelib.Polynomial in
open Purelib.Riemann.Branches in
open Purelib.RootIsolation.SquareRoot.Clearance in
/-- Certify cached advancement with the fixed quadratic floor from a residual margin of at least one half.

Retain distinct endpoint values, ambient dominance, the quadratic budget, a derivative margin at most one quarter, and
target squared norm at most 256. -/
public theorem quadraticAdvanceCache
    {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (within : segment.WithinAmbient) (left : Endpoint)
    (owner : Owner (polynomial.eval (segment.pointAt left.parameter)))
    (request : StepRequest)
    (cached : CachedSource segment left owner request)
    (cachedSmall : ClearSheetContinuation.variationBound segment
      left.parameter request.endpoint.parameter <
        cached.preparedOwner.track.initial.clearance.bound)
    (different :
      polynomial.eval (segment.pointAt left.parameter) ≠
        polynomial.eval (segment.pointAt request.endpoint.parameter))
    (derivativeMarginLe :
      ClearSheetContinuation.squareRootDerivativeMargin segment ≤
        (1 / 4 : Coordinate))
    (dominance : AmbientClearanceDominance cached.preparedOwner)
    (marginLower : (1 : Coordinate) / 2 ≤
      cached.preparedOwner.track.initial.clearance.bound -
        Norm.Basic.normSq
          (polynomial.eval (segment.pointAt left.parameter) -
            polynomial.eval (segment.pointAt request.endpoint.parameter)))
    (budget : QuadraticAmbientBudget cached.preparedOwner)
    (targetNormSqLe : Norm.Basic.normSq
      (polynomial.eval (segment.pointAt request.endpoint.parameter)) ≤ 256) :
    QuadraticAdvanceCache segment within left owner request cached
      cachedSmall := by
  let targetNonzero := segment.pointAt_eval_ne_zero
    request.endpoint.parameter request.endpoint.inside
  let moveSmall :=
    (ClearSheetContinuation.evaluation_variation_le segment
      within left.parameter request.endpoint.parameter left.inside
        request.endpoint.inside).trans_lt cachedSmall
  let transportCache :=
    quadraticAmbientTransportCache
      cached.preparedOwner targetNonzero moveSmall different dominance
        marginLower budget targetNormSqLe
  have advanceEq :=
    advanceCached_eq_reservedTransport_of_quadraticCache segment within left
      owner request cached cachedSmall transportCache derivativeMarginLe
  refine
    { initialBox := ?_
      ambientBox := ?_
      clearanceFloor := ?_
      ambientLeftQuarterSq := ?_
      clearanceQuarterSq := ?_
      dominance := ?_
      budget := ?_ }
  · rw [advanceEq]
    exact transportCache.initialBox
  · rw [advanceEq]
    exact transportCache.ambientBox
  · rw [advanceEq]
    exact transportCache.clearanceFloor
  · rw [advanceEq]
    exact transportCache.ambientLeftQuarterSq
  · rw [advanceEq]
    exact transportCache.clearanceQuarterSq
  · rw [advanceEq]
    exact transportCache.dominance
  · rw [advanceEq]
    exact transportCache.budget

open Purelib.Polynomial in
open Purelib.Riemann.Branches in
open Purelib.Riemann.RootContinuation in
/-- Recondition the exact transported owner through its retained square-root bridge at the target endpoint. -/
@[expose] public def stepBridge {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (within : segment.WithinAmbient) (left : Endpoint)
    (owner : Owner (polynomial.eval (segment.pointAt left.parameter)))
    (request : StepRequest)
    (small : ClearSheetContinuation.variationBound segment
      left.parameter request.endpoint.parameter <
        (prepared segment left owner request).track.initial.clearance.bound) :
    SquareRootReconditioning.Bridge
      (segment.pointAt_eval_ne_zero request.endpoint.parameter
        request.endpoint.inside)
      (transported segment within left owner request small) :=
  SquareRootReconditioning.bridge
    (segment.pointAt_eval_ne_zero request.endpoint.parameter
      request.endpoint.inside)
    (transported segment within left owner request small)

open Purelib.Approximation.Gaussian in
open Purelib.Polynomial in
open Purelib.Riemann.Branches in
open Purelib.Riemann.RootContinuation in
open Purelib.RootIsolation.SquareRoot.Clearance in
/-- Preparation preserves the named square root of the original source owner through every bounded-retry branch.

The constructive equivalence follows each retained candidate's origin and composes its actual common-track or
recentering comparison. -/
@[expose] public def sourceRootEquivalent {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (left : Endpoint)
    (owner : Owner (polynomial.eval (segment.pointAt left.parameter)))
    (request : StepRequest) :
    NamedEquivalent
      (owner.certificate
        (segment.pointAt_eval_ne_zero left.parameter left.inside)).value.name
      ((prepared segment left owner request).certificate
        (segment.pointAt_eval_ne_zero left.parameter left.inside)).value.name := by
  have baselineEquivalent : forall
      (candidate : Owner
        (polynomial.eval (segment.pointAt left.parameter))),
      NamedEquivalent
        (candidate.certificate
          (segment.pointAt_eval_ne_zero left.parameter left.inside)).value.name
        ((baselinePrepared segment left candidate request).certificate
          (segment.pointAt_eval_ne_zero left.parameter left.inside)).value.name := by
    intro candidate
    let common := UniformSquareRootPreparation.bridgeTrack segment
      left.parameter left.inside candidate request.rootDiameter
        request.rootDiameterPositive
    have oldToCommon :=
      SquareRootTrackEquivalence.rootEquivalent_of_initial_strict
        (segment.pointAt_eval_ne_zero left.parameter left.inside) candidate.track
          common
        (UniformSquareRootPreparation.bridgeTrack_initial_strict_owner
          segment left.parameter left.inside candidate
            request.rootDiameterPositive)
    by_cases ready : AlreadyPrepared segment left candidate request
    · have preparedToCommon :=
        SquareRootTrackEquivalence.rootEquivalent_of_initial_strict
          (segment.pointAt_eval_ne_zero left.parameter left.inside)
          (baselinePrepared segment left candidate request).track common (by
            rw [baselinePrepared_eq]
            rw [ite_eq_left ready]
            by_cases carries :
                ClearSheetContinuation.variationBound segment
                    left.parameter request.endpoint.parameter <
                  candidate.track.initial.clearance.bound
            · rw [ite_eq_left carries]
              exact
                UniformSquareRootPreparation.bridgeTrack_initial_strict_owner
                  segment left.parameter left.inside candidate request.rootDiameterPositive
            · rw [ite_eq_right carries, strengthenQuadraticOwner_initial_box]
              exact
                UniformSquareRootPreparation.bridgeTrack_initial_strict_owner
                  segment left.parameter left.inside candidate request.rootDiameterPositive)
      exact Equivalence.NamedEquivalent.trans oldToCommon
        preparedToCommon.symm
    · cases found : (CheckedSquareRootPreparation.attempt segment left.parameter
          candidate request.rootDiameter).value with
      | some accepted =>
          have selected : baselinePrepared segment left candidate request = accepted.value := by
            rw [baselinePrepared_eq]
            rw [ite_eq_right ready, found]
          rw [selected]
          exact SquareRootTrackEquivalence.rootEquivalent_of_initial_strict
            (segment.pointAt_eval_ne_zero left.parameter left.inside)
            candidate.track accepted.value.track accepted.strict
      | none =>
          rw [baselinePrepared_eq]
          rw [ite_eq_right ready, found]
          exact uniformPreparedRootEquivalent segment left candidate request
  have retryEquivalent : forall (retries : Nat)
      (candidate : Owner
        (polynomial.eval (segment.pointAt left.parameter))),
      NamedEquivalent
        (candidate.certificate
          (segment.pointAt_eval_ne_zero left.parameter left.inside)).value.name
        ((preparedWithRetries segment left candidate request
          retries).certificate
            (segment.pointAt_eval_ne_zero left.parameter left.inside)).value.name := by
    intro retries
    induction retries with
    | zero =>
        intro candidate
        simp only [preparedWithRetries_zero, Thunk.get]
        split
        · exact baselineEquivalent candidate
        · exact uniformPreparedRootEquivalent segment left candidate request
    | succ retries inductionHypothesis =>
        intro candidate
        simp only [preparedWithRetries_succ, Thunk.get]
        by_cases carries :
            ClearSheetContinuation.variationBound segment
                left.parameter request.endpoint.parameter <
              (baselinePrepared segment left candidate
                request).track.initial.clearance.bound
        · rw [ite_eq_left carries]
          exact baselineEquivalent candidate
        · rw [ite_eq_right carries]
          have reset : NamedEquivalent
              (candidate.certificate
                (segment.pointAt_eval_ne_zero left.parameter
                  left.inside)).value.name
              ((recentered candidate).certificate
                (segment.pointAt_eval_ne_zero left.parameter
                  left.inside)).value.name := by
            simpa only
                [SquareRootTrackEquivalence.ownerRootName] using
              recenteredRootEquivalent candidate
          have fallback := Equivalence.NamedEquivalent.trans reset
            (inductionHypothesis (recentered candidate))
          split
          · by_cases uniformCarries :
                ClearSheetContinuation.variationBound segment left.parameter request.endpoint.parameter <
                  (uniformPrepared segment left candidate request).track.initial.clearance.bound
            · rewrite (config := {transparency := .default}) [ite_eq_left uniformCarries]
              exact uniformPreparedRootEquivalent segment left candidate request
            · rewrite (config := {transparency := .default}) [ite_eq_right uniformCarries]
              exact fallback
          · cases coefficientRetry? segment left candidate request (recentered candidate) with
            | none => exact fallback
            | some coefficient =>
                dsimp only
                cases coefficient.origin with
                | coefficient equal =>
                    rw [equal]
                    exact coefficientStrengtheningRootEquivalent candidate
                | movedCoefficient equal =>
                    rw [equal]
                    exact Equivalence.NamedEquivalent.trans reset
                      (coefficientStrengtheningRootEquivalent (recentered candidate))
                | movedBaseline equal =>
                    rw [equal]
                    exact Equivalence.NamedEquivalent.trans reset
                      (baselineEquivalent (recentered candidate))
                | secondReset equal =>
                    rw [equal]
                    exact Equivalence.NamedEquivalent.trans reset
                      (recenteredRootEquivalent (recentered candidate))
  unfold prepared
  exact retryEquivalent preparationRetryCount owner

namespace CachedSource

open Purelib.Polynomial
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.Approximation.Gaussian
open Purelib.RootIsolation.SquareRoot.Owner.Transport
open Purelib.Riemann.RootContinuation

/-- The exact original CachedSource view at the actual geometric starting endpoint.

Only the original pointAt-zero equality reindexes the supplied original
owner. The original cache still retains the one actual preparation and its
whole factory identity; this is not another preparation record.
-/
@[expose] public def Start {polynomial : GaussianPolynomial} {ambient : Box} {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (owner : Owner (polynomial.eval start)) (request : StepRequest) : Type :=
  CachedSource segment Subdivision.Endpoint.first
    (castOwnerParameter (congrArg polynomial.eval segment.pointAt_zero).symm owner) request

/-- Prepare the supplied original source once on its actual starting point and retained segment request. -/
@[expose] public def atStart {polynomial : GaussianPolynomial} {ambient : Box} {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (owner : Owner (polynomial.eval start)) (request : StepRequest) : Start segment owner request :=
  canonical segment Subdivision.Endpoint.first
    (castOwnerParameter (congrArg polynomial.eval segment.pointAt_zero).symm owner) request

variable {polynomial : GaussianPolynomial} {ambient : Box} {start finish : Gaussian}
variable {segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode}
variable {owner : Owner (polynomial.eval start)} {request : StepRequest}

/-- Read that same prepared owner at the original geometric source point, changing only its exact parameter index. -/
@[expose] public def startPrepared (cached : Start segment owner request) : Owner (polynomial.eval start) :=
  castOwnerParameter (congrArg polynomial.eval segment.pointAt_zero) cached.preparedOwner

/-- The reindexed prepared source retains the exact whole original prepared owner cache heterogeneously. -/
public theorem startPrepared_heq (cached : Start segment owner request) :
    HEq (startPrepared (segment := segment)
        (owner := owner) (request := request) cached) cached.preparedOwner :=
  castOwnerParameter_heq _ _

/-- The actual cached prepared source satisfies its original root-diameter request. -/
public theorem startPrepared_diagonal (cached : Start segment owner request) :
    (startPrepared (segment := segment)
        (owner := owner) (request := request) cached).track.initial.box.diagonalSq < request.rootDiameter := by
  rewrite (config := {transparency := .default})
    [startPrepared, castOwnerParameter_initial_box, cached.preparedOwner_eq]
  exact prepared_diagonal_lt segment Subdivision.Endpoint.first _ request

/-- The original owner-independent predicted floor pays this actual cached prepared source's clearance. -/
public theorem startPrepared_clearance (cached : Start segment owner request) :
    UniformSquareRootPreparation.predictedClearance segment request.rootDiameter ≤
      (startPrepared (segment := segment)
        (owner := owner) (request := request) cached).track.initial.clearance.bound := by
  rewrite (config := {transparency := .default})
    [startPrepared, castOwnerParameter_clearance_bound, cached.preparedOwner_eq]
  exact preparedClearanceLower_le segment Subdivision.Endpoint.first _ request

/-- The genuine retained original source agrees with this exact cached prepared source before any target is created. -/
@[expose] public def startAgreement (cached : Start segment owner request) :
    NamedEquivalent (owner.certificate owner.parameterNonzero).value.name
      ((startPrepared (segment := segment)
        (owner := owner) (request := request) cached).certificate
        (startPrepared (segment := segment)
        (owner := owner) (request := request) cached).parameterNonzero).value.name := by
  let equal := congrArg polynomial.eval segment.pointAt_zero
  let original := castOwnerParameter equal.symm owner
  have retained : NamedEquivalent (original.certificate original.parameterNonzero).value.name
      (cached.preparedOwner.certificate cached.preparedOwner.parameterNonzero).value.name := by
    rewrite [cached.preparedOwner_eq]
    exact sourceRootEquivalent segment Subdivision.Endpoint.first original request
  exact Equivalence.NamedEquivalent.transport
    (SquareRootTrackEquivalence.ownerRootName_castOwnerParameter equal.symm owner)
    (SquareRootTrackEquivalence.ownerRootName_castOwnerParameter equal cached.preparedOwner).symm retained

end CachedSource

/-! ## Congruent continuation from equivalent prepared occurrences -/

section
open Purelib.Polynomial.Geometry.ClearPath (ClearSegment)
open Purelib.Riemann.Branches
open Purelib.Riemann.RootContinuation

set_option genInjectivity false in
/-- Variation bounds supporting continuation of one original root owner through its fresh and bridge-tail clearances. -/
public structure VariationCongruenceSide
    {polynomial : GaussianPolynomial} {ambient : Box} {start finish : Gaussian}
    (segment : ClearSegment polynomial ambient start finish mode)
    (left right : Endpoint)
    (owner : Owner (polynomial.eval (segment.pointAt left.parameter))) : Prop where
  /-- The variation fits the original owner's clearance. -/
  small : ClearSheetContinuation.variationBound segment left.parameter right.parameter <
    owner.track.initial.clearance.bound
  /-- The variation fits the owner's retained fresh-source clearance. -/
  fresh : ClearSheetContinuation.variationBound segment left.parameter right.parameter <
    SquareRootTrackEquivalence.freshSourceClearance
      (segment.pointAt_eval_ne_zero left.parameter left.inside) owner
  /-- The variation fits the owner's retained bridge-tail clearance. -/
  bridge : ClearSheetContinuation.variationBound segment left.parameter right.parameter <
    SquareRootTrackEquivalence.bridgeTailClearance
      (segment.pointAt_eval_ne_zero left.parameter left.inside) owner

set_option genInjectivity false in
/-- Seven strict variation bounds needed to compare continuation of two original root owners.

The bounds separately retain both source clearances, both fresh-owner clearances, both bridge-tail clearances, and the
first owner's fresh common clearance. -/
public structure VariationCongruenceSmall
    {polynomial : GaussianPolynomial} {ambient : Box} {start finish : Gaussian}
    (segment : ClearSegment polynomial ambient start finish mode)
    (left right : Endpoint)
    (first second : Owner (polynomial.eval (segment.pointAt left.parameter))) : Prop where
  /-- The variation bounds for the first original root owner. -/
  firstSide : VariationCongruenceSide segment left right first
  /-- The variation bounds for the second original root owner. -/
  secondSide : VariationCongruenceSide segment left right second
  /-- The variation fits the first owner's retained fresh-common clearance. -/
  freshCommon : ClearSheetContinuation.variationBound segment left.parameter right.parameter <
    SquareRootTrackEquivalence.freshCommonClearance
      (segment.pointAt_eval_ne_zero left.parameter left.inside) first

namespace VariationCongruenceSmall

/-- The variation fits the first original owner's clearance. -/
public theorem firstSmall {polynomial : GaussianPolynomial} {ambient : Box} {start finish : Gaussian}
    {segment : ClearSegment polynomial ambient start finish mode} {left right : Endpoint}
    {first second : Owner (polynomial.eval (segment.pointAt left.parameter))}
    (small : VariationCongruenceSmall segment left right first second) :
    ClearSheetContinuation.variationBound segment left.parameter right.parameter <
      first.track.initial.clearance.bound :=
  small.firstSide.small

/-- The variation fits the second original owner's clearance. -/
public theorem secondSmall {polynomial : GaussianPolynomial} {ambient : Box} {start finish : Gaussian}
    {segment : ClearSegment polynomial ambient start finish mode} {left right : Endpoint}
    {first second : Owner (polynomial.eval (segment.pointAt left.parameter))}
    (small : VariationCongruenceSmall segment left right first second) :
    ClearSheetContinuation.variationBound segment left.parameter right.parameter <
      second.track.initial.clearance.bound :=
  small.secondSide.small

/-- The variation fits the first owner's retained fresh-source clearance. -/
public theorem firstFresh {polynomial : GaussianPolynomial} {ambient : Box} {start finish : Gaussian}
    {segment : ClearSegment polynomial ambient start finish mode} {left right : Endpoint}
    {first second : Owner (polynomial.eval (segment.pointAt left.parameter))}
    (small : VariationCongruenceSmall segment left right first second) :
    ClearSheetContinuation.variationBound segment left.parameter right.parameter <
      SquareRootTrackEquivalence.freshSourceClearance
        (segment.pointAt_eval_ne_zero left.parameter left.inside) first :=
  small.firstSide.fresh

/-- The variation fits the second owner's retained fresh-source clearance. -/
public theorem secondFresh {polynomial : GaussianPolynomial} {ambient : Box} {start finish : Gaussian}
    {segment : ClearSegment polynomial ambient start finish mode} {left right : Endpoint}
    {first second : Owner (polynomial.eval (segment.pointAt left.parameter))}
    (small : VariationCongruenceSmall segment left right first second) :
    ClearSheetContinuation.variationBound segment left.parameter right.parameter <
      SquareRootTrackEquivalence.freshSourceClearance
        (segment.pointAt_eval_ne_zero left.parameter left.inside) second :=
  small.secondSide.fresh

/-- The variation fits the first owner's retained bridge-tail clearance. -/
public theorem firstBridge {polynomial : GaussianPolynomial} {ambient : Box} {start finish : Gaussian}
    {segment : ClearSegment polynomial ambient start finish mode} {left right : Endpoint}
    {first second : Owner (polynomial.eval (segment.pointAt left.parameter))}
    (small : VariationCongruenceSmall segment left right first second) :
    ClearSheetContinuation.variationBound segment left.parameter right.parameter <
      SquareRootTrackEquivalence.bridgeTailClearance
        (segment.pointAt_eval_ne_zero left.parameter left.inside) first :=
  small.firstSide.bridge

/-- The variation fits the second owner's retained bridge-tail clearance. -/
public theorem secondBridge {polynomial : GaussianPolynomial} {ambient : Box} {start finish : Gaussian}
    {segment : ClearSegment polynomial ambient start finish mode} {left right : Endpoint}
    {first second : Owner (polynomial.eval (segment.pointAt left.parameter))}
    (small : VariationCongruenceSmall segment left right first second) :
    ClearSheetContinuation.variationBound segment left.parameter right.parameter <
      SquareRootTrackEquivalence.bridgeTailClearance
        (segment.pointAt_eval_ne_zero left.parameter left.inside) second :=
  small.secondSide.bridge

open Purelib.Data.Gaussian in
/-- Turn the seven variation bounds into the corresponding squared-displacement continuation bounds using ambient
containment. -/
public theorem toContinuationCongruenceSmall
    {polynomial : GaussianPolynomial} {ambient : Box} {start finish : Gaussian}
    {segment : ClearSegment polynomial ambient start finish mode}
    (within : segment.WithinAmbient)
    {left right : Endpoint}
    {first second : Owner (polynomial.eval (segment.pointAt left.parameter))}
    (small : VariationCongruenceSmall segment left right first second) :
    SquareRootTrackEquivalence.ContinuationCongruenceSmall
      (segment.pointAt_eval_ne_zero left.parameter left.inside) first second
      (polynomial.eval (segment.pointAt right.parameter)) := by
  have variation :=
    ClearSheetContinuation.evaluation_variation_le segment within
      left.parameter right.parameter left.inside right.inside
  exact
    { firstSide :=
        { small := by simpa only [Norm.Basic.normSq_eq_canonical] using (variation.trans_lt small.firstSmall)
          fresh := by simpa only [Norm.Basic.normSq_eq_canonical] using (variation.trans_lt small.firstFresh)
          bridge := by simpa only [Norm.Basic.normSq_eq_canonical] using (variation.trans_lt small.firstBridge) }
      secondSide :=
        { small := by simpa only [Norm.Basic.normSq_eq_canonical] using (variation.trans_lt small.secondSmall)
          fresh := by simpa only [Norm.Basic.normSq_eq_canonical] using (variation.trans_lt small.secondFresh)
          bridge := by simpa only [Norm.Basic.normSq_eq_canonical] using (variation.trans_lt small.secondBridge) }
      freshCommon := by simpa only [Norm.Basic.normSq_eq_canonical] using (variation.trans_lt small.freshCommon) }

end VariationCongruenceSmall

end

open Purelib.Approximation.Gaussian in
open Purelib.Polynomial in
open Purelib.Riemann.RootContinuation in
/-- Equivalent source roots remain equivalent after separate preparations and continuation to a common target.

Both original owners and requests are retained; the seven variation bounds refer to their actual prepared owners at that
target. -/
@[expose] public def preparedContinuationAtRootEquivalent
    {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (within : segment.WithinAmbient) (left : Endpoint)
    (first second : Owner
      (polynomial.eval (segment.pointAt left.parameter)))
    (firstRequest secondRequest : StepRequest)
    (target : Endpoint)
    (sourceEquivalent : NamedEquivalent
      (SquareRootTrackEquivalence.ownerRootName
        (segment.pointAt_eval_ne_zero left.parameter left.inside) first)
      (SquareRootTrackEquivalence.ownerRootName
        (segment.pointAt_eval_ne_zero left.parameter left.inside) second))
    (small : VariationCongruenceSmall segment left target
      (prepared segment left first firstRequest)
      (prepared segment left second secondRequest)) :
    NamedEquivalent
      (SquareRootTrackEquivalence.continuedRootName
        (segment.pointAt_eval_ne_zero target.parameter target.inside)
        (prepared segment left first firstRequest)
        (small.toContinuationCongruenceSmall within).firstSmall)
      (SquareRootTrackEquivalence.continuedRootName
        (segment.pointAt_eval_ne_zero target.parameter target.inside)
        (prepared segment left second secondRequest)
        (small.toContinuationCongruenceSmall within).secondSmall) := by
  let sourceNonzero := segment.pointAt_eval_ne_zero left.parameter left.inside
  let firstPrepared := prepared segment left first firstRequest
  let secondPrepared := prepared segment left second secondRequest
  have firstPreparation := sourceRootEquivalent segment left first firstRequest
  have secondPreparation := sourceRootEquivalent segment left second
    secondRequest
  have preparedEquivalent : NamedEquivalent
      (SquareRootTrackEquivalence.ownerRootName sourceNonzero
        firstPrepared)
      (SquareRootTrackEquivalence.ownerRootName sourceNonzero
        secondPrepared) := by
    exact Equivalence.NamedEquivalent.trans
      firstPreparation.symm
        (Equivalence.NamedEquivalent.trans sourceEquivalent
          secondPreparation)
  exact
    SquareRootTrackEquivalence.rootEquivalent_continued_of_rootEquivalent
      sourceNonzero
      (segment.pointAt_eval_ne_zero target.parameter target.inside)
      firstPrepared secondPrepared preparedEquivalent
        (small.toContinuationCongruenceSmall within)

open Purelib.Approximation.Gaussian in
open Purelib.Data.Gaussian in
open Purelib.Polynomial in
open Purelib.Riemann.RootContinuation in
/-- Compare direct continuation with continuation through a prepared intermediate owner representing the same root.

The comparison retains the original source, intermediate owner, source-to-middle and source-to-target moves, and the
exact continuation-congruence bounds. -/
@[expose] public def directToPreparedContinuationRootEquivalent
    {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (left middle target : Endpoint)
    (source : Owner
      (polynomial.eval (segment.pointAt left.parameter)))
    (child : Owner
      (polynomial.eval (segment.pointAt middle.parameter)))
    (childRequest : StepRequest)
    (sourceMiddleSmall :
      Norm.Basic.normSq
        (polynomial.eval (segment.pointAt left.parameter) -
          polynomial.eval (segment.pointAt middle.parameter)) <
        source.track.initial.clearance.bound)
    (sourceTargetSmall :
      Norm.Basic.normSq
        (polynomial.eval (segment.pointAt left.parameter) -
          polynomial.eval (segment.pointAt target.parameter)) <
        source.track.initial.clearance.bound)
    (middleEquivalent : NamedEquivalent
      (SquareRootTrackEquivalence.ownerRootName
        (segment.pointAt_eval_ne_zero middle.parameter middle.inside)
        (source.advance
          (segment.pointAt_eval_ne_zero middle.parameter middle.inside)
          sourceMiddleSmall))
      (SquareRootTrackEquivalence.ownerRootName
        (segment.pointAt_eval_ne_zero middle.parameter middle.inside) child))
    (congruence :
      SquareRootTrackEquivalence.ContinuationCongruenceSmall
        (segment.pointAt_eval_ne_zero middle.parameter middle.inside)
        (source.advance
          (segment.pointAt_eval_ne_zero middle.parameter middle.inside)
          sourceMiddleSmall)
        (prepared segment middle child childRequest)
        (polynomial.eval (segment.pointAt target.parameter))) :
    NamedEquivalent
      (SquareRootTrackEquivalence.continuedRootName
        (segment.pointAt_eval_ne_zero target.parameter target.inside)
        source (by simpa only [Norm.Basic.normSq_eq_canonical] using sourceTargetSmall))
      (SquareRootTrackEquivalence.continuedRootName
        (segment.pointAt_eval_ne_zero target.parameter target.inside)
        (prepared segment middle child childRequest)
        congruence.secondSmall) := by
  let middleNonzero := segment.pointAt_eval_ne_zero middle.parameter
    middle.inside
  let targetNonzero := segment.pointAt_eval_ne_zero target.parameter
    target.inside
  let middleOwner := source.advance middleNonzero sourceMiddleSmall
  let childPrepared := prepared segment middle child childRequest
  have directToStaged :=
    SquareRootTrackEquivalence.rootEquivalent_continued_compose
      middleNonzero targetNonzero source.track (by simpa only [Norm.Basic.normSq_eq_canonical] using sourceMiddleSmall)
        (by simpa only [Norm.Basic.normSq_eq_canonical] using sourceTargetSmall) congruence.firstSmall
  have childPreparation := sourceRootEquivalent segment middle child
    childRequest
  have middleToPrepared : NamedEquivalent
      (SquareRootTrackEquivalence.ownerRootName middleNonzero
        middleOwner)
      (SquareRootTrackEquivalence.ownerRootName middleNonzero
        childPrepared) :=
    Equivalence.NamedEquivalent.trans middleEquivalent
      childPreparation
  have stagedToPrepared :=
    SquareRootTrackEquivalence.rootEquivalent_continued_of_rootEquivalent
      middleNonzero targetNonzero middleOwner childPrepared middleToPrepared
        congruence
  exact Equivalence.NamedEquivalent.trans directToStaged
    stagedToPrepared

open Purelib.Approximation.Gaussian in
open Purelib.Data.Gaussian in
open Purelib.Polynomial in
open Purelib.Riemann.Branches in
open Purelib.Riemann.RootContinuation in
/-- Direct advancement agrees in root name with a prepared, transported, and reserve-retained intermediate step.

The witness composes the supplied intermediate root equivalence with the actual preparation, transport, and retention
comparisons at the requested target. -/
@[expose] public def directToAdvanceRootEquivalent
    {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (within : segment.WithinAmbient)
    (left middle : Endpoint)
    (source : Owner
      (polynomial.eval (segment.pointAt left.parameter)))
    (child : Owner
      (polynomial.eval (segment.pointAt middle.parameter)))
    (childRequest : StepRequest)
    (childSmall : ClearSheetContinuation.variationBound segment
      middle.parameter childRequest.endpoint.parameter <
        (prepared segment middle child childRequest).track.initial.clearance.bound)
    (sourceMiddleSmall :
      Norm.Basic.normSq
        (polynomial.eval (segment.pointAt left.parameter) -
          polynomial.eval (segment.pointAt middle.parameter)) <
        source.track.initial.clearance.bound)
    (sourceTargetSmall :
      Norm.Basic.normSq
        (polynomial.eval (segment.pointAt left.parameter) -
          polynomial.eval
            (segment.pointAt childRequest.endpoint.parameter)) <
        source.track.initial.clearance.bound)
    (middleEquivalent : NamedEquivalent
      (SquareRootTrackEquivalence.ownerRootName
        (segment.pointAt_eval_ne_zero middle.parameter middle.inside)
        (source.advance
          (segment.pointAt_eval_ne_zero middle.parameter middle.inside)
          sourceMiddleSmall))
      (SquareRootTrackEquivalence.ownerRootName
        (segment.pointAt_eval_ne_zero middle.parameter middle.inside) child))
    (congruence :
      SquareRootTrackEquivalence.ContinuationCongruenceSmall
        (segment.pointAt_eval_ne_zero middle.parameter middle.inside)
        (source.advance
          (segment.pointAt_eval_ne_zero middle.parameter middle.inside)
          sourceMiddleSmall)
        (prepared segment middle child childRequest)
        (polynomial.eval
          (segment.pointAt childRequest.endpoint.parameter))) :
    NamedEquivalent
      (SquareRootTrackEquivalence.ownerRootName
        (segment.pointAt_eval_ne_zero childRequest.endpoint.parameter
          childRequest.endpoint.inside)
        (source.advance
          (segment.pointAt_eval_ne_zero childRequest.endpoint.parameter
            childRequest.endpoint.inside)
          sourceTargetSmall))
      (SquareRootTrackEquivalence.ownerRootName
        (segment.pointAt_eval_ne_zero childRequest.endpoint.parameter
          childRequest.endpoint.inside)
        (advance segment within middle child childRequest childSmall)) := by
  let targetNonzero := segment.pointAt_eval_ne_zero
    childRequest.endpoint.parameter childRequest.endpoint.inside
  have directToPrepared := directToPreparedContinuationRootEquivalent segment
    left middle childRequest.endpoint source child childRequest
      sourceMiddleSmall sourceTargetSmall middleEquivalent congruence
  have directToTransported : NamedEquivalent
      (SquareRootTrackEquivalence.ownerRootName targetNonzero
        (source.advance targetNonzero sourceTargetSmall))
      (transportedRootName segment within middle child childRequest
        childSmall) := by
    exact Equivalence.NamedEquivalent.trans directToPrepared
      (continuedRootNameEquivalentTransportedRootName segment within middle
        child childRequest childSmall)
  have transportedToAdvance := retainedAtReserveRootEquivalent
    (transported segment within middle child childRequest childSmall)
      (preparedClearanceLower segment middle childRequest)
  simpa only [advance, transportedRootName,
    SquareRootTrackEquivalence.ownerRootName] using
      Equivalence.NamedEquivalent.trans directToTransported
        transportedToAdvance

open Purelib.Polynomial in
open Purelib.Riemann.RootContinuation in
/-- Equivalent source roots yield equivalent prepared continuations for a common request and its certified variation
bounds. -/
@[expose] public def preparedContinuationRootEquivalent
    {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (within : segment.WithinAmbient) (left : Endpoint)
    (first second : Owner
      (polynomial.eval (segment.pointAt left.parameter)))
    (request : StepRequest)
    (sourceEquivalent : NamedEquivalent
      (SquareRootTrackEquivalence.ownerRootName
        (segment.pointAt_eval_ne_zero left.parameter left.inside) first)
      (SquareRootTrackEquivalence.ownerRootName
        (segment.pointAt_eval_ne_zero left.parameter left.inside) second))
    (small : VariationCongruenceSmall segment left request.endpoint
      (prepared segment left first request)
      (prepared segment left second request)) :
    NamedEquivalent
      (SquareRootTrackEquivalence.continuedRootName
        (segment.pointAt_eval_ne_zero request.endpoint.parameter
          request.endpoint.inside)
        (prepared segment left first request)
        (small.toContinuationCongruenceSmall within).firstSmall)
      (SquareRootTrackEquivalence.continuedRootName
        (segment.pointAt_eval_ne_zero request.endpoint.parameter
          request.endpoint.inside)
        (prepared segment left second request)
        (small.toContinuationCongruenceSmall within).secondSmall) := by
  exact preparedContinuationAtRootEquivalent segment within left first second
    request request request.endpoint sourceEquivalent small

section
open Purelib.Approximation.Gaussian
open Purelib.Polynomial
open Purelib.Riemann.RootContinuation
/-- Equivalent original roots yield equivalent reserved-transport names after their separate preparations for the same
request. -/
@[expose] public def transportedRootEquivalent
    {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (within : segment.WithinAmbient) (left : Endpoint)
    (first second : Owner
      (polynomial.eval (segment.pointAt left.parameter)))
    (request : StepRequest)
    (sourceEquivalent : NamedEquivalent
      (SquareRootTrackEquivalence.ownerRootName
        (segment.pointAt_eval_ne_zero left.parameter left.inside) first)
      (SquareRootTrackEquivalence.ownerRootName
        (segment.pointAt_eval_ne_zero left.parameter left.inside) second))
    (small : VariationCongruenceSmall segment left request.endpoint
      (prepared segment left first request)
      (prepared segment left second request)) :
    NamedEquivalent
      (transportedRootName segment within left first request small.firstSmall)
      (transportedRootName segment within left second request
        small.secondSmall) := by
  have firstGenericToTransported :=
    continuedRootNameEquivalentTransportedRootName segment within left first
      request small.firstSmall
  have genericEquivalent :=
    preparedContinuationRootEquivalent segment within left first second
      request sourceEquivalent small
  have secondGenericToTransported :=
    continuedRootNameEquivalentTransportedRootName segment within left second
      request small.secondSmall
  exact Equivalence.NamedEquivalent.trans
    firstGenericToTransported.symm
    (Equivalence.NamedEquivalent.trans genericEquivalent
      secondGenericToTransported)

/-- Prepared advancement preserves equivalence of the original source roots under the seven retained variation bounds.
-/
@[expose] public def advanceRootEquivalent_of_rootEquivalent
    {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (within : segment.WithinAmbient) (left : Endpoint)
    (first second : Owner
      (polynomial.eval (segment.pointAt left.parameter)))
    (request : StepRequest)
    (sourceEquivalent : NamedEquivalent
      (SquareRootTrackEquivalence.ownerRootName
        (segment.pointAt_eval_ne_zero left.parameter left.inside) first)
      (SquareRootTrackEquivalence.ownerRootName
        (segment.pointAt_eval_ne_zero left.parameter left.inside) second))
    (small : VariationCongruenceSmall segment left request.endpoint
      (prepared segment left first request)
      (prepared segment left second request)) :
    NamedEquivalent
      (SquareRootTrackEquivalence.ownerRootName
        (segment.pointAt_eval_ne_zero request.endpoint.parameter
          request.endpoint.inside)
        (advance segment within left first request small.firstSmall))
      (SquareRootTrackEquivalence.ownerRootName
        (segment.pointAt_eval_ne_zero request.endpoint.parameter
          request.endpoint.inside)
        (advance segment within left second request small.secondSmall)) := by
  let firstTransported := transported segment within left first request
    small.firstSmall
  let secondTransported := transported segment within left second request
    small.secondSmall
  have transportedEquivalent := transportedRootEquivalent segment within left
    first second request sourceEquivalent small
  have firstReset := retainedAtReserveRootEquivalent firstTransported
    (preparedClearanceLower segment left request)
  have secondReset := retainedAtReserveRootEquivalent secondTransported
    (preparedClearanceLower segment left request)
  have resetEquivalent :=
    Equivalence.NamedEquivalent.trans firstReset.symm
      (Equivalence.NamedEquivalent.trans transportedEquivalent
        secondReset)
  simpa only [advance, firstTransported, secondTransported, transportedRootName,
    SquareRootTrackEquivalence.ownerRootName] using resetEquivalent

/-! ## Sheet-independent finite mesh checks -/

end

section
open Purelib.Polynomial
open Purelib.Riemann.RootContinuation in
/-- Read the actual prepared clearance of one of the two canonical root owners at the current segment point. -/
@[expose] public def canonicalPreparedClearance {polynomial : GaussianPolynomial}
    {ambient : Box} {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (current : Endpoint) (request : StepRequest) (index : Fin 2) :
    Coordinate :=
  (prepared
    segment current
    (SquareRootReconditioning.canonicalOwner
      (segment.pointAt_eval_ne_zero current.parameter current.inside) index)
    request).track.initial.clearance.bound

/-- The minimum of the actual prepared clearances of the two original canonical root owners. -/
@[expose] public def canonicalPreparedClearanceFloor {polynomial : GaussianPolynomial}
    {ambient : Box} {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (current : Endpoint) (request : StepRequest) : Coordinate :=
  min
    (canonicalPreparedClearance segment current request
      (⟨0, by decide⟩ : Fin 2))
    (canonicalPreparedClearance segment current request
      (⟨1, by decide⟩ : Fin 2))

open Purelib.Riemann.RootContinuation in
/-- The minimum actual prepared clearance of the two canonical roots is positive. -/
public theorem canonicalPreparedClearanceFloor_positive
    {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (current : Endpoint) (request : StepRequest) :
    0 < canonicalPreparedClearanceFloor segment current request := by
  apply Basic.lt_min
  · exact (prepared
      segment current
      (SquareRootReconditioning.canonicalOwner
        (segment.pointAt_eval_ne_zero current.parameter current.inside)
          (⟨0, by decide⟩ : Fin 2)) request).track.initial.clearance.positive
  · exact (prepared
      segment current
      (SquareRootReconditioning.canonicalOwner
        (segment.pointAt_eval_ne_zero current.parameter current.inside)
          (⟨1, by decide⟩ : Fin 2)) request).track.initial.clearance.positive

/-- The minimum actual prepared clearance bounds either retained canonical root's clearance from below. -/
public theorem canonicalPreparedClearanceFloor_le
    {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (current : Endpoint) (request : StepRequest) (index : Fin 2) :
    canonicalPreparedClearanceFloor segment current request <=
      canonicalPreparedClearance segment current request index := by
  rcases index with ⟨value, bound⟩
  cases value with
  | zero => exact Basic.min_le_left _ _
  | succ value =>
      cases value with
      | zero => exact Basic.min_le_right _ _
      | succ value =>
          exact (Nat.not_lt_zero _
            (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ bound))).elim

open Purelib.Riemann.RootContinuation in
/-- The canonical prepared-clearance floor bounds preparation of the fresh owner selected from the original root. -/
public theorem canonicalPreparedClearanceFloor_le_freshOwner
    {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (current : Endpoint)
    (owner : Owner (polynomial.eval (segment.pointAt current.parameter)))
    (request : StepRequest) :
    canonicalPreparedClearanceFloor segment current request <=
      (prepared
        segment current
        (SquareRootReconditioning.freshOwner
          (segment.pointAt_eval_ne_zero current.parameter current.inside) owner)
        request).track.initial.clearance.bound := by
  rw [SquareRootReconditioning.freshOwner_eq_canonicalOwner]
  exact canonicalPreparedClearanceFloor_le segment current request _

/-- The predicted preparation clearance, independent of which of the two canonical root indices is supplied. -/
@[expose] public def canonicalPredictedClearance {polynomial : GaussianPolynomial}
    {ambient : Box} {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (current : Endpoint) (request : StepRequest) (_index : Fin 2) :
    Coordinate :=
  preparedClearanceLower segment current request

/-- The minimum of the predicted clearances associated with the two canonical root indices. -/
@[expose] public def canonicalPredictedClearanceFloor {polynomial : GaussianPolynomial}
    {ambient : Box} {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (current : Endpoint) (request : StepRequest) : Coordinate :=
  min
    (canonicalPredictedClearance segment current request
      (⟨0, by decide⟩ : Fin 2))
    (canonicalPredictedClearance segment current request
      (⟨1, by decide⟩ : Fin 2))

/-- The canonical predicted-clearance floor is strictly positive. -/
public theorem canonicalPredictedClearanceFloor_positive
    {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (current : Endpoint) (request : StepRequest) :
    0 < canonicalPredictedClearanceFloor segment current request := by
  apply Basic.lt_min <;>
    exact preparedClearanceLower_positive segment current request

/-- The predicted canonical floor is no larger than the minimum actual canonical prepared clearance. -/
public theorem canonicalPredictedClearanceFloor_le_actual
    {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (current : Endpoint) (request : StepRequest) :
    canonicalPredictedClearanceFloor segment current request ≤
      canonicalPreparedClearanceFloor segment current request := by
  unfold canonicalPredictedClearanceFloor canonicalPreparedClearanceFloor
    canonicalPredictedClearance canonicalPreparedClearance
  exact Basic.min_le_min
    (preparedClearanceLower_le segment current _ request)
    (preparedClearanceLower_le segment current _ request)

/-- The predicted canonical floor bounds the prepared clearance of every original owner. -/
public theorem canonicalPredictedClearanceFloor_le_prepared
    {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (current : Endpoint)
    (owner : Owner (polynomial.eval (segment.pointAt current.parameter)))
    (request : StepRequest) :
    canonicalPredictedClearanceFloor segment current request ≤
      (prepared segment current owner request).track.initial.clearance.bound :=
  (Basic.min_le_left _ _).trans
    (preparedClearanceLower_le segment current owner request)

section
open Purelib.Riemann.Branches
/-- Every successive request is ordered and has variation below its owner-independent predicted floor.

The recursive predicate advances through the exact request endpoints, retaining a uniform condition for the remaining
mesh. -/
@[expose] public def FreshMeshSafe {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode) :
    Endpoint -> List StepRequest -> Prop
  | _current, [] => True
  | current, request :: remaining =>
      current.parameter <= request.endpoint.parameter ∧
        ClearSheetContinuation.variationBound segment
            current.parameter request.endpoint.parameter <
          canonicalPredictedClearanceFloor segment current request ∧
        FreshMeshSafe segment request.endpoint remaining

/-- The first request fits the actual prepared owner, and all later requests satisfy the uniform predicted-floor
condition.

Each step is ordered by its retained endpoints; the first source owner remains an explicit input to the stronger initial
check. -/
@[expose] public def MeshSafe {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (current : Endpoint)
    (owner : Owner (polynomial.eval (segment.pointAt current.parameter))) :
    List StepRequest -> Prop
  | [] => True
  | request :: remaining =>
      current.parameter <= request.endpoint.parameter ∧
        ClearSheetContinuation.variationBound segment
            current.parameter request.endpoint.parameter <
          (prepared segment current owner request).track.initial.clearance.bound ∧
        FreshMeshSafe segment request.endpoint remaining

end

/-- Decide every ordered variation check along the exact finite request list. -/
public instance freshMeshSafeDecidable
    {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (current : Endpoint) (requests : List StepRequest) :
    Decidable (FreshMeshSafe segment current requests) := by
  induction requests generalizing current with
  | nil => exact isTrue trivial
  | cons request remaining inductionHypothesis =>
      simp only [FreshMeshSafe]
      letI := inductionHypothesis request.endpoint
      infer_instance

/-- Decide the initial owner-specific check and the remaining uniform mesh checks. -/
public instance meshSafeDecidable
    {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (current : Endpoint)
    (owner : Owner (polynomial.eval (segment.pointAt current.parameter)))
    (requests : List StepRequest) :
    Decidable (MeshSafe segment current owner requests) := by
  cases requests with
  | nil => exact isTrue trivial
  | cons request remaining =>
      simp only [MeshSafe]
      infer_instance

end

end Purelib.Riemann.Branches.PreparedSheetContinuation
