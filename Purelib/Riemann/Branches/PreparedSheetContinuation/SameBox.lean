module
public import Purelib.Riemann.Branches.PreparedSheetContinuationCore
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Riemann.Topology.SquareRootContinuationChain

import Purelib.RootIsolation.SquareRoot.Clearance.ExactQuadraticOwnerClearance
import Purelib.Riemann.RootContinuation.UniformSquareRootPreparation
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Clearance.Box.Boundary.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Polynomial.Power.Gaussian
import Purelib.Riemann.RootContinuation.SquareRootDegree
import Purelib.RootIsolation.SquareRoot.Clearance.QuadraticLineClearance
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.RootIsolation.Track.Basic
import Purelib.Polynomial.Clearance.Box.Line.Basic
import Purelib.RootIsolation.State.WindingOne.Basic
import Mathlib.Order.Basic


open Purelib.Data.Rat.Fraction.Order

/-!
# Same-box quadratic advance caches for prepared square-root continuation

Fixed-box ambient clearance and parametric step caches for repeated
diameter-prepared square-root moves inside one retained ambient box.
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

open Purelib.Data.Gaussian in
open Purelib.RootIsolation.SquareRoot.Clearance in
/-- A requested clearance floor identifies the actual cached advance with its zero-reserve transport.

The retained prepared owner supplies the original box and ambient. A positive residual floor, four side-majorant
bounds and their tradeoff pay the requested clearance and preserve ambient dominance at the advanced owner. -/
public theorem requestedFloorQuadraticAdvance
    {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (within : segment.WithinAmbient) (left : Endpoint)
    (owner : Owner (polynomial.eval (segment.pointAt left.parameter)))
    (request : StepRequest)
    (cached : CachedSource segment left owner request)
    (cachedSmall : ClearSheetContinuation.variationBound segment
      left.parameter request.endpoint.parameter < cached.preparedOwner.track.initial.clearance.bound)
    (different : polynomial.eval (segment.pointAt left.parameter) ≠
      polynomial.eval (segment.pointAt request.endpoint.parameter))
    (dominance : AmbientClearanceDominance cached.preparedOwner)
    (residualFloor sideUpper : Coordinate)
    (residualFloorPositive : 0 < residualFloor)
    (marginLower : residualFloor ≤ cached.preparedOwner.track.initial.clearance.bound -
      Norm.Basic.normSq (polynomial.eval (segment.pointAt left.parameter) -
        polynomial.eval (segment.pointAt request.endpoint.parameter)))
    (sideBounds : QuadraticAmbientSideMajorantBounds cached.preparedOwner sideUpper)
    (tradeoff : preparedClearanceLower segment left request ≤ residualFloor ^ 2 / (4 * sideUpper)) :
    let next := advanceCached segment within left owner request cached cachedSmall
    let transported := reservedTransport cached.preparedOwner
      (segment.pointAt_eval_ne_zero request.endpoint.parameter request.endpoint.inside)
      ((ClearSheetContinuation.evaluation_variation_le segment within left.parameter
        request.endpoint.parameter left.inside request.endpoint.inside).trans_lt cachedSmall) 0
    next = transported ∧ next.track.initial.box = cached.preparedOwner.track.initial.box ∧
      next.ambient = cached.preparedOwner.ambient ∧
      preparedClearanceLower segment left request ≤ next.track.initial.clearance.bound ∧
      AmbientClearanceDominance next := by
  let targetNonzero := segment.pointAt_eval_ne_zero request.endpoint.parameter request.endpoint.inside
  let moveSmall := (ClearSheetContinuation.evaluation_variation_le segment within left.parameter
    request.endpoint.parameter left.inside request.endpoint.inside).trans_lt cachedSmall
  have transport := requestedFloorQuadraticAmbientTransport cached.preparedOwner targetNonzero moveSmall
    different dominance (preparedClearanceLower segment left request) residualFloor sideUpper
      residualFloorPositive marginLower sideBounds tradeoff
  have same : advanceCached segment within left owner request cached cachedSmall =
      reservedTransport cached.preparedOwner targetNonzero moveSmall 0 := by
    unfold advanceCached transportReserve
    apply retainedAtReserve_eq_self
    exact transport.2.2.1
  exact ⟨same, same.symm ▸ transport⟩

section

variable
  {polynomial : GaussianPolynomial} {ambient : Box}
  {start finish : Gaussian}

open Purelib.RootIsolation.SquareRoot.Clearance in
/-- Exact four-side ambient clearance equalities for cached advancement. -/
public structure ExactAmbientSideBounds
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (within : segment.WithinAmbient) (left : Endpoint)
    (owner : Owner (polynomial.eval (segment.pointAt left.parameter)))
    (request : StepRequest)
    (cached : CachedSource segment left owner request)
    (cachedSmall : ClearSheetContinuation.variationBound segment
      left.parameter request.endpoint.parameter <
        cached.preparedOwner.track.initial.clearance.bound)
    (leftBound rightBound bottomBound topBound : Coordinate) : Prop where
  /-- The advanced owner's left ambient clearance equals the retained left bound. -/ ambientLeftBound :
    (advanceCached segment within left owner request cached
        cachedSmall).track.initial.ambientLeftClearance.bound = leftBound
  /-- The advanced owner's right ambient clearance equals the retained right bound. -/ ambientRightBound :
    (advanceCached segment within left owner request cached
        cachedSmall).track.initial.ambientRightClearance.bound = rightBound
  /-- The advanced owner's bottom ambient clearance equals the retained bottom bound. -/ ambientBottomBound :
    (advanceCached segment within left owner request cached
        cachedSmall).track.initial.ambientBottomClearance.bound = bottomBound
  /-- The advanced owner's top ambient clearance equals the retained top bound. -/ ambientTopBound :
    (advanceCached segment within left owner request cached
        cachedSmall).track.initial.ambientTopClearance.bound = topBound

open Purelib.RootIsolation.SquareRoot.Clearance in
/-- Exact box and clearance readings of cached advancement, with ambient dominance and the retained quadratic budget.

Each equality concerns the actual advanced owner and the given prepared cache. The five scalar bounds retain the four
ambient sides and their resulting clearance separately. -/
public structure ExactAmbientAdvanceCache
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (within : segment.WithinAmbient) (left : Endpoint)
    (owner : Owner (polynomial.eval (segment.pointAt left.parameter)))
    (request : StepRequest)
    (cached : CachedSource segment left owner request)
    (cachedSmall : ClearSheetContinuation.variationBound segment
      left.parameter request.endpoint.parameter <
        cached.preparedOwner.track.initial.clearance.bound)
    (leftBound rightBound bottomBound topBound clearanceBound : Coordinate) :
    Prop where
  /-- The actual advanced initial box equals the retained prepared source box. -/ initialBox :
    (advanceCached segment within left owner request cached
      cachedSmall).track.initial.box = cached.preparedOwner.track.initial.box
  /-- The actual advanced ambient box equals the retained prepared source ambient box. -/ ambientBox :
    (advanceCached segment within left owner request cached
      cachedSmall).ambient = cached.preparedOwner.ambient
  /-- The advanced owner's four ambient side clearances equal their retained bounds. -/ sideBounds :
    ExactAmbientSideBounds segment within left owner request cached cachedSmall
      leftBound rightBound bottomBound topBound
  /-- The advanced owner's clearance equals the retained overall bound. -/ clearanceBound :
    (advanceCached segment within left owner request cached
        cachedSmall).track.initial.clearance.bound = clearanceBound
  /-- The indexed owner's clearance is dominated by each of its retained ambient clearances. -/ dominance :
    AmbientClearanceDominance
    (advanceCached segment within left owner request cached cachedSmall)
  /-- The indexed owner retains the certified quadratic ambient budget. -/ budget :
    QuadraticAmbientBudget
    (advanceCached segment within left owner request cached cachedSmall)

end

open Purelib.Data.Gaussian in
open Purelib.Polynomial in
open Purelib.Riemann.Branches in
open Purelib.RootIsolation.SquareRoot.Clearance in
/-- Derive exact cached-advance readings from the retained ambient transport cache and its four side equations.

The predicted reserve must fit the resulting clearance, and the target squared norm must be at most 256; these
conditions preserve the exact transport result and its quadratic budget. -/
public theorem exactAmbientAdvanceCache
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
    {leftSmall : Norm.Basic.normSq
      (polynomial.eval (segment.pointAt left.parameter) -
        polynomial.eval (segment.pointAt request.endpoint.parameter)) <
      cached.preparedOwner.track.initial.ambientLeftClearance.bound}
    {rightSmall : Norm.Basic.normSq
      (polynomial.eval (segment.pointAt left.parameter) -
        polynomial.eval (segment.pointAt request.endpoint.parameter)) <
      cached.preparedOwner.track.initial.ambientRightClearance.bound}
    {bottomSmall : Norm.Basic.normSq
      (polynomial.eval (segment.pointAt left.parameter) -
        polynomial.eval (segment.pointAt request.endpoint.parameter)) <
      cached.preparedOwner.track.initial.ambientBottomClearance.bound}
    {topSmall : Norm.Basic.normSq
      (polynomial.eval (segment.pointAt left.parameter) -
        polynomial.eval (segment.pointAt request.endpoint.parameter)) <
      cached.preparedOwner.track.initial.ambientTopClearance.bound}
    (transportCache : AmbientReservedTransportCache cached.preparedOwner
      (segment.pointAt_eval_ne_zero request.endpoint.parameter
        request.endpoint.inside)
      ((ClearSheetContinuation.evaluation_variation_le segment
        within left.parameter request.endpoint.parameter left.inside
          request.endpoint.inside).trans_lt cachedSmall)
      0 leftSmall rightSmall bottomSmall topSmall)
    (leftBound rightBound bottomBound topBound clearanceBound : Coordinate)
    (leftBoundEq :
      (ambientLeftAfterMove cached.preparedOwner leftSmall).bound = leftBound)
    (rightBoundEq :
      (ambientRightAfterMove cached.preparedOwner rightSmall).bound = rightBound)
    (bottomBoundEq :
      (ambientBottomAfterMove cached.preparedOwner bottomSmall).bound =
        bottomBound)
    (topBoundEq :
      (ambientTopAfterMove cached.preparedOwner topSmall).bound = topBound)
    (clearanceBoundEq :
      min leftBound (min rightBound (min bottomBound topBound)) =
        clearanceBound)
    (retained : preparedClearanceLower segment left request ≤ clearanceBound)
    (budget : QuadraticAmbientBudget cached.preparedOwner)
    (targetNormSqLe : Norm.Basic.normSq
      (polynomial.eval (segment.pointAt request.endpoint.parameter)) ≤ 256) :
    ExactAmbientAdvanceCache segment within left owner request cached
      cachedSmall leftBound rightBound bottomBound topBound clearanceBound := by
  have advanceEq :
      advanceCached segment within left owner request cached cachedSmall =
        reservedTransport cached.preparedOwner
          (segment.pointAt_eval_ne_zero request.endpoint.parameter
            request.endpoint.inside)
          ((ClearSheetContinuation.evaluation_variation_le segment
            within left.parameter request.endpoint.parameter left.inside
              request.endpoint.inside).trans_lt cachedSmall) 0 := by
    unfold advanceCached transportReserve
    apply retainedAtReserve_eq_self
    calc
      preparedClearanceLower segment left request ≤ clearanceBound := retained
      _ = min leftBound (min rightBound (min bottomBound topBound)) :=
        clearanceBoundEq.symm
      _ = min (ambientLeftAfterMove cached.preparedOwner leftSmall).bound
          (min (ambientRightAfterMove cached.preparedOwner rightSmall).bound
            (min
              (ambientBottomAfterMove cached.preparedOwner bottomSmall).bound
              (ambientTopAfterMove cached.preparedOwner topSmall).bound)) := by
        rw [leftBoundEq, rightBoundEq, bottomBoundEq, topBoundEq]
      _ = (reservedTransport cached.preparedOwner
          (segment.pointAt_eval_ne_zero request.endpoint.parameter
            request.endpoint.inside)
          ((ClearSheetContinuation.evaluation_variation_le segment
            within left.parameter request.endpoint.parameter left.inside
              request.endpoint.inside).trans_lt cachedSmall)
          0).track.initial.clearance.bound := transportCache.clearanceBound.symm
  refine
    { initialBox := ?_
      ambientBox := ?_
      sideBounds :=
        { ambientLeftBound := ?_
          ambientRightBound := ?_
          ambientBottomBound := ?_
          ambientTopBound := ?_ }
      clearanceBound := ?_
      dominance := ?_
      budget := ?_ }
  · rw [advanceEq]
    exact transportCache.initialBox
  · rw [advanceEq]
    exact transportCache.ambientBox
  · rw [advanceEq, transportCache.ambientLeftBound]
    exact leftBoundEq
  · rw [advanceEq, transportCache.ambientRightBound]
    exact rightBoundEq
  · rw [advanceEq, transportCache.ambientBottomBound]
    exact bottomBoundEq
  · rw [advanceEq, transportCache.ambientTopBound]
    exact topBoundEq
  · rw [advanceEq, transportCache.clearanceBound, leftBoundEq, rightBoundEq,
      bottomBoundEq, topBoundEq]
    exact clearanceBoundEq
  · rw [advanceEq]
    exact transportCache.ambientClearanceDominance
  · rw [advanceEq]
    refine
      { parameterNormSqLe := targetNormSqLe
        verticalIntervalSqLe := ?_
        horizontalIntervalSqLe := ?_
        leftSqLe := ?_
        rightSqLe := ?_
        bottomSqLe := ?_
        topSqLe := ?_ }
    · rw [transportCache.ambientBox]
      exact budget.verticalIntervalSqLe
    · rw [transportCache.ambientBox]
      exact budget.horizontalIntervalSqLe
    · rw [transportCache.initialBox]
      exact budget.leftSqLe
    · rw [transportCache.initialBox]
      exact budget.rightSqLe
    · rw [transportCache.initialBox]
      exact budget.bottomSqLe
    · rw [transportCache.initialBox]
      exact budget.topSqLe

open Purelib.Polynomial in
open Purelib.Riemann.Branches in
open Purelib.RootIsolation.SquareRoot.Clearance in
/-- Box identities and quadratic clearance bounds for advancement at a retained margin floor.

The certificate retains the exact cached source, actual advanced owner, ambient dominance, and quadratic budget,
including separate side-clearance and overall-clearance upper bounds. -/
public structure ParametricQuadraticAdvanceCache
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
    (marginFloor : Coordinate) : Prop where
  /-- The actual advanced initial box equals the retained prepared source box. -/ initialBox :
    (advanceCached segment within left owner request cached
      cachedSmall).track.initial.box = cached.preparedOwner.track.initial.box
  /-- The actual advanced ambient box equals the retained prepared source ambient box. -/ ambientBox :
    (advanceCached segment within left owner request cached
      cachedSmall).ambient = cached.preparedOwner.ambient
  /-- The specified quadratic transport floor is no greater than the indexed owner's clearance. -/ clearanceFloor :
    quadraticAmbientTransportFloorAt marginFloor ≤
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

section
open Purelib.Data.Gaussian
open Purelib.Polynomial
open Purelib.Riemann.Branches
open Purelib.RootIsolation.SquareRoot.Clearance
/-- Certify cached advancement from a positive residual margin that pays the predicted transport floor.

The source and target polynomial values must differ, the source must retain ambient dominance and its quadratic budget,
and the target squared norm must be at most 256. -/
public theorem parametricQuadraticAdvanceCache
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
    (marginFloor : Coordinate) (marginFloorPositive : 0 < marginFloor)
    (predictedLeFloor : preparedClearanceLower segment left request ≤
      quadraticAmbientTransportFloorAt marginFloor)
    (dominance : AmbientClearanceDominance cached.preparedOwner)
    (marginLower : marginFloor ≤
      cached.preparedOwner.track.initial.clearance.bound -
        Norm.Basic.normSq
          (polynomial.eval (segment.pointAt left.parameter) -
            polynomial.eval (segment.pointAt request.endpoint.parameter)))
    (budget : QuadraticAmbientBudget cached.preparedOwner)
    (targetNormSqLe : Norm.Basic.normSq
      (polynomial.eval (segment.pointAt request.endpoint.parameter)) ≤ 256) :
    ParametricQuadraticAdvanceCache segment within left owner request cached
      cachedSmall marginFloor := by
  let targetNonzero := segment.pointAt_eval_ne_zero
    request.endpoint.parameter request.endpoint.inside
  let moveSmall :=
    (ClearSheetContinuation.evaluation_variation_le segment
      within left.parameter request.endpoint.parameter left.inside
        request.endpoint.inside).trans_lt cachedSmall
  let transportCache :=
    parametricQuadraticAmbientTransportCache
      cached.preparedOwner targetNonzero moveSmall different dominance
        marginFloor marginFloorPositive marginLower budget targetNormSqLe
  have advanceEq :
      advanceCached segment within left owner request cached cachedSmall =
        reservedTransport cached.preparedOwner targetNonzero moveSmall 0 := by
    unfold advanceCached transportReserve
    apply retainedAtReserve_eq_self
    exact predictedLeFloor.trans transportCache.clearanceFloor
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

/-- Certify advancement by a retained-floor tradeoff between residual margin and side majorants.

The positive residual floor and exact side upper bound must pay the requested quadratic transport floor through the
stated squared-margin inequality. -/
public theorem retainedFloorQuadraticAdvanceCache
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
    (retainedFloor residualFloor sideUpper : Coordinate)
    (predictedLeFloor : preparedClearanceLower segment left request ≤
      quadraticAmbientTransportFloorAt retainedFloor)
    (dominance : AmbientClearanceDominance cached.preparedOwner)
    (residualFloorPositive : 0 < residualFloor)
    (marginLower : residualFloor ≤
      cached.preparedOwner.track.initial.clearance.bound -
        Norm.Basic.normSq
          (polynomial.eval (segment.pointAt left.parameter) -
            polynomial.eval (segment.pointAt request.endpoint.parameter)))
    (sideBounds : QuadraticAmbientSideMajorantBounds cached.preparedOwner
      sideUpper)
    (tradeoff : quadraticAmbientTransportFloorAt retainedFloor ≤
      residualFloor ^ 2 / (4 * sideUpper))
    (budget : QuadraticAmbientBudget cached.preparedOwner)
    (targetNormSqLe : Norm.Basic.normSq
      (polynomial.eval (segment.pointAt request.endpoint.parameter)) ≤ 256) :
    ParametricQuadraticAdvanceCache segment within left owner request cached
      cachedSmall retainedFloor := by
  let targetNonzero := segment.pointAt_eval_ne_zero
    request.endpoint.parameter request.endpoint.inside
  let moveSmall :=
    (ClearSheetContinuation.evaluation_variation_le segment
      within left.parameter request.endpoint.parameter left.inside
        request.endpoint.inside).trans_lt cachedSmall
  let transportCache :=
    retainedFloorQuadraticAmbientTransportCache
      cached.preparedOwner targetNonzero moveSmall different dominance
        retainedFloor residualFloor sideUpper residualFloorPositive marginLower
          sideBounds tradeoff budget targetNormSqLe
  have advanceEq :
      advanceCached segment within left owner request cached cachedSmall =
        reservedTransport cached.preparedOwner targetNonzero moveSmall 0 := by
    unfold advanceCached transportReserve
    apply retainedAtReserve_eq_self
    exact predictedLeFloor.trans transportCache.clearanceFloor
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

/-- A residual margin of at least one sixteenth certifies advancement at the quadratic floor associated with one eighth.

The predicted reserve must fit that floor; retain the source dominance and quadratic budget, distinct endpoint values,
and the target squared-norm bound of 256. -/
public theorem eighthFloorQuadraticAdvanceCache_of_sixteenthMargin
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
    (predictedLeEighthFloor : preparedClearanceLower segment left request ≤
      quadraticAmbientTransportFloorAt (1 / 8 : Coordinate))
    (dominance : AmbientClearanceDominance cached.preparedOwner)
    (sixteenthMarginLower : (1 : Coordinate) / 16 ≤
      cached.preparedOwner.track.initial.clearance.bound -
        Norm.Basic.normSq
          (polynomial.eval (segment.pointAt left.parameter) -
            polynomial.eval (segment.pointAt request.endpoint.parameter)))
    (budget : QuadraticAmbientBudget cached.preparedOwner)
    (targetNormSqLe : Norm.Basic.normSq
      (polynomial.eval (segment.pointAt request.endpoint.parameter)) ≤ 256) :
    ParametricQuadraticAdvanceCache segment within left owner request cached
      cachedSmall (1 / 8 : Coordinate) := by
  let targetNonzero := segment.pointAt_eval_ne_zero
    request.endpoint.parameter request.endpoint.inside
  let moveSmall :=
    (ClearSheetContinuation.evaluation_variation_le segment
      within left.parameter request.endpoint.parameter left.inside
        request.endpoint.inside).trans_lt cachedSmall
  let transportCache :=
    eighthFloorQuadraticAmbientTransportCache_of_sixteenthMargin
      cached.preparedOwner targetNonzero moveSmall different dominance
        sixteenthMarginLower budget targetNormSqLe
  have advanceEq :
      advanceCached segment within left owner request cached cachedSmall =
        reservedTransport cached.preparedOwner targetNonzero moveSmall 0 := by
    unfold advanceCached transportReserve
    apply retainedAtReserve_eq_self
    exact predictedLeEighthFloor.trans transportCache.clearanceFloor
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

/-- A one-over-128 residual margin and side majorants bounded by 256 certify advancement at the one-eighth quadratic
floor. -/
public theorem eighthFloorQuadraticAdvanceCache_of_oneTwentyEighthMargin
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
    (predictedLeEighthFloor : preparedClearanceLower segment left request ≤
      quadraticAmbientTransportFloorAt (1 / 8 : Coordinate))
    (dominance : AmbientClearanceDominance cached.preparedOwner)
    (marginLower : (1 : Coordinate) / 128 ≤
      cached.preparedOwner.track.initial.clearance.bound -
        Norm.Basic.normSq
          (polynomial.eval (segment.pointAt left.parameter) -
            polynomial.eval (segment.pointAt request.endpoint.parameter)))
    (sideBounds : QuadraticAmbientSideMajorantBounds
      cached.preparedOwner 256)
    (budget : QuadraticAmbientBudget cached.preparedOwner)
    (targetNormSqLe : Norm.Basic.normSq
      (polynomial.eval (segment.pointAt request.endpoint.parameter)) ≤ 256) :
    ParametricQuadraticAdvanceCache segment within left owner request cached
      cachedSmall (1 / 8 : Coordinate) := by
  let targetNonzero := segment.pointAt_eval_ne_zero
    request.endpoint.parameter request.endpoint.inside
  let moveSmall :=
    (ClearSheetContinuation.evaluation_variation_le segment
      within left.parameter request.endpoint.parameter left.inside
        request.endpoint.inside).trans_lt cachedSmall
  let transportCache :=
    eighthFloorQuadraticAmbientTransportCache_of_oneTwentyEighthMargin
      cached.preparedOwner targetNonzero moveSmall different dominance
        marginLower sideBounds budget targetNormSqLe
  have advanceEq :
      advanceCached segment within left owner request cached cachedSmall =
        reservedTransport cached.preparedOwner targetNonzero moveSmall 0 := by
    unfold advanceCached transportReserve
    apply retainedAtReserve_eq_self
    exact predictedLeEighthFloor.trans transportCache.clearanceFloor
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

/-- A three-over-256 residual margin and side majorants bounded by 512 certify advancement at the one-eighth quadratic
floor. -/
public theorem eighthFloorQuadraticAdvanceCache_of_threeTwoFiftySixthMargin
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
    (predictedLeEighthFloor : preparedClearanceLower segment left request ≤
      quadraticAmbientTransportFloorAt (1 / 8 : Coordinate))
    (dominance : AmbientClearanceDominance cached.preparedOwner)
    (marginLower : (3 : Coordinate) / 256 ≤
      cached.preparedOwner.track.initial.clearance.bound -
        Norm.Basic.normSq
          (polynomial.eval (segment.pointAt left.parameter) -
            polynomial.eval (segment.pointAt request.endpoint.parameter)))
    (sideBounds : QuadraticAmbientSideMajorantBounds
      cached.preparedOwner 512)
    (budget : QuadraticAmbientBudget cached.preparedOwner)
    (targetNormSqLe : Norm.Basic.normSq
      (polynomial.eval (segment.pointAt request.endpoint.parameter)) ≤ 256) :
    ParametricQuadraticAdvanceCache segment within left owner request cached
      cachedSmall (1 / 8 : Coordinate) := by
  let targetNonzero := segment.pointAt_eval_ne_zero
    request.endpoint.parameter request.endpoint.inside
  let moveSmall :=
    (ClearSheetContinuation.evaluation_variation_le segment
      within left.parameter request.endpoint.parameter left.inside
        request.endpoint.inside).trans_lt cachedSmall
  let transportCache :=
    eighthFloorQuadraticAmbientTransportCache_of_threeTwoFiftySixthMargin
      cached.preparedOwner targetNonzero moveSmall different dominance
        marginLower sideBounds budget targetNormSqLe
  have advanceEq :
      advanceCached segment within left owner request cached cachedSmall =
        reservedTransport cached.preparedOwner targetNonzero moveSmall 0 := by
    unfold advanceCached transportReserve
    apply retainedAtReserve_eq_self
    exact predictedLeEighthFloor.trans transportCache.clearanceFloor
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

/-- A one-over-64 residual margin and side majorants bounded by 1024 certify advancement at the one-eighth quadratic
floor. -/
public theorem eighthFloorQuadraticAdvanceCache_of_sixtyFourthMargin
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
    (predictedLeEighthFloor : preparedClearanceLower segment left request ≤
      quadraticAmbientTransportFloorAt (1 / 8 : Coordinate))
    (dominance : AmbientClearanceDominance cached.preparedOwner)
    (marginLower : (1 : Coordinate) / 64 ≤
      cached.preparedOwner.track.initial.clearance.bound -
        Norm.Basic.normSq
          (polynomial.eval (segment.pointAt left.parameter) -
            polynomial.eval (segment.pointAt request.endpoint.parameter)))
    (sideBounds : QuadraticAmbientSideMajorantBounds
      cached.preparedOwner 1024)
    (budget : QuadraticAmbientBudget cached.preparedOwner)
    (targetNormSqLe : Norm.Basic.normSq
      (polynomial.eval (segment.pointAt request.endpoint.parameter)) ≤ 256) :
    ParametricQuadraticAdvanceCache segment within left owner request cached
      cachedSmall (1 / 8 : Coordinate) := by
  let targetNonzero := segment.pointAt_eval_ne_zero
    request.endpoint.parameter request.endpoint.inside
  let moveSmall :=
    (ClearSheetContinuation.evaluation_variation_le segment
      within left.parameter request.endpoint.parameter left.inside
        request.endpoint.inside).trans_lt cachedSmall
  let transportCache :=
    eighthFloorQuadraticAmbientTransportCache_of_sixtyFourthMargin
      cached.preparedOwner targetNonzero moveSmall different dominance
        marginLower sideBounds budget targetNormSqLe
  have advanceEq :
      advanceCached segment within left owner request cached cachedSmall =
        reservedTransport cached.preparedOwner targetNonzero moveSmall 0 := by
    unfold advanceCached transportReserve
    apply retainedAtReserve_eq_self
    exact predictedLeEighthFloor.trans transportCache.clearanceFloor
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

end

open Purelib.Polynomial in
open Purelib.RootIsolation.SquareRoot.Clearance in
/-- A root owner retaining a fixed initial box, transport floor, ambient dominance, budget, and side upper bound.

Its exact ambient box refines the retained box; these data allow successive certified steps to keep the same box
identity. -/
public structure ParametricSameBoxState
    {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (left : Endpoint)
    (owner : Owner (polynomial.eval (segment.pointAt left.parameter)))
    (box : Box) (preparedUpper marginFloor : Coordinate) : Prop where
  /-- The current owner's initial box is exactly the retained box. -/ boxEq : owner.track.initial.box = box
  /-- The specified quadratic transport floor is no greater than the indexed owner's clearance. -/ clearanceFloor :
    quadraticAmbientTransportFloorAt marginFloor ≤
    owner.track.initial.clearance.bound
  /-- The indexed owner's clearance is dominated by each of its retained ambient clearances. -/ dominance :
    AmbientClearanceDominance owner
  /-- The indexed owner retains the certified quadratic ambient budget. -/ budget :
    QuadraticAmbientBudget owner
  /-- The current left ambient clearance is at most the retained prepared upper bound. -/ ambientLeftLe :
    owner.track.initial.ambientLeftClearance.bound ≤ preparedUpper
  /-- The current ambient box refines the retained fixed box. -/ ambientRefines : owner.ambient.Refines box

open Purelib.Polynomial in
open Purelib.Riemann.Branches in
open Purelib.RootIsolation.SquareRoot.Clearance in
/-- Certificates for advancing a prepared source while retaining the exact fixed root box.

The step retains readiness, a carrying strengthened candidate, the canonical cache and advance certificate, and the next
owner's box, ambient refinement, and quarter-square side bound. -/
public structure ParametricSameBoxStep
    {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (within : segment.WithinAmbient) (left : Endpoint)
    (owner : Owner (polynomial.eval (segment.pointAt left.parameter)))
    (request : StepRequest) (box : Box)
    (directLower preparedUpper marginFloor : Coordinate) : Prop where
  /-- The retained owner satisfies the requested diameter, clearance floor, and root-ambient conditions. -/ ready :
    AlreadyPrepared segment left owner request
  /-- Exact quadratic strengthening of the source has enough clearance for the requested variation. -/
    strengthenedCarries :
    ClearSheetContinuation.variationBound segment left.parameter
        request.endpoint.parameter <
      (strengthenQuadraticOwner owner).track.initial.clearance.bound
  /-- The actual canonical prepared source has enough clearance for the requested variation. -/ canonicalSmall :
    ClearSheetContinuation.variationBound segment left.parameter
        request.endpoint.parameter <
      (prepared segment left owner request).track.initial.clearance.bound
  /-- The canonical cached source's left ambient clearance is at most the retained upper bound. -/ preparedAmbientLeftLe
    :
    (CachedSource.canonical segment left owner request).preparedOwner.track.initial.ambientLeftClearance.bound ≤
      preparedUpper
  /-- The quantitative certificate for advancing this exact canonical cached source. -/ advanceCache :
    ParametricQuadraticAdvanceCache segment within left owner
    request (CachedSource.canonical segment left owner request) canonicalSmall
      marginFloor
  /-- The actual next owner's initial box equals the retained fixed box. -/ nextOwnerBox :
    (advanceCached segment within left owner request
      (CachedSource.canonical segment left owner request)
        canonicalSmall).track.initial.box = box
  /-- The next left ambient clearance is at most one quarter of the squared retained upper bound. -/
    nextAmbientLeftLeQuarter :
    (advanceCached segment within left owner request
      (CachedSource.canonical segment left owner request)
        canonicalSmall).track.initial.ambientLeftClearance.bound ≤
      preparedUpper ^ 2 / 4
  /-- The actual next ambient box refines the original owner's ambient box. -/ nextAmbientRefines :
    (advanceCached segment within left owner request
      (CachedSource.canonical segment left owner request)
        canonicalSmall).ambient.Refines owner.ambient

namespace ParametricSameBoxStep

open Purelib.Polynomial
/-- Read the exact cached-advance owner certified by the retained same-box step. -/
@[expose] public def nextOwner
    {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    {segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode}
    {within : segment.WithinAmbient} {left : Endpoint}
    {owner : Owner (polynomial.eval (segment.pointAt left.parameter))}
    {request : StepRequest} {box : Box}
    {directLower preparedUpper marginFloor : Coordinate}
    (step : ParametricSameBoxStep segment within left owner request box
      directLower preparedUpper marginFloor) :
    Owner (polynomial.eval (segment.pointAt request.endpoint.parameter)) :=
  advanceCached segment within left owner request
    (CachedSource.canonical segment left owner request) step.canonicalSmall

/-- Transport a retained same-box state through its certified step when the quarter-square upper bound fits the original
upper bound. -/
public theorem nextState
    {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    {segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode}
    {within : segment.WithinAmbient} {left : Endpoint}
    {owner : Owner (polynomial.eval (segment.pointAt left.parameter))}
    {request : StepRequest} {box : Box}
    {directLower preparedUpper marginFloor : Coordinate}
    (step : ParametricSameBoxStep segment within left owner request box
      directLower preparedUpper marginFloor)
    (state : ParametricSameBoxState segment left owner box preparedUpper
      marginFloor)
    (quarterSquareLe : preparedUpper ^ 2 / 4 ≤ preparedUpper) :
    ParametricSameBoxState segment request.endpoint step.nextOwner box
      preparedUpper marginFloor :=
  { boxEq := step.nextOwnerBox
    clearanceFloor := step.advanceCache.clearanceFloor
    dominance := step.advanceCache.dominance
    budget := step.advanceCache.budget
    ambientLeftLe := step.nextAmbientLeftLeQuarter.trans quarterSquareLe
    ambientRefines := step.nextAmbientRefines.trans state.ambientRefines }

end ParametricSameBoxStep

section
open Purelib.RootIsolation.SquareRoot.Clearance.ExactQuadraticOwnerClearance
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Riemann.Branches
open Purelib.Riemann.RootContinuation
open Purelib.RootIsolation.SquareRoot.Clearance
/-- Construct a same-box step from direct boundary bounds and a positive residual margin.

Readiness comes from the retained box, clearance floor, and root-ambient refinement; the direct lower bound carries the
move while the margin pays the prescribed transport floor. -/
public theorem parametricSameBoxStep
    {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (within : segment.WithinAmbient) (left : Endpoint)
    (owner : Owner (polynomial.eval (segment.pointAt left.parameter)))
    (request : StepRequest) (box : Box)
    (boxEq : owner.track.initial.box = box)
    (boxSmall : box.diagonalSq < request.rootDiameter)
    (boxRefines : box.Refines
      (UniformSquareRootPreparation.rootAmbient segment))
    (currentFloor : Coordinate)
    (predictedLeCurrent :
      preparedClearanceLower segment left request ≤ currentFloor)
    (currentFloorLe : currentFloor ≤ owner.track.initial.clearance.bound)
    (dominance : AmbientClearanceDominance owner)
    (budget : QuadraticAmbientBudget owner)
    (directLower preparedUpper : Coordinate)
    (ownerAmbientLeftLe :
      owner.track.initial.ambientLeftClearance.bound ≤ preparedUpper)
    (directCache : DirectBoundaryBounds
      (polynomial.eval (segment.pointAt left.parameter)) box directLower
        preparedUpper)
    (variationLtDirectLower :
      ClearSheetContinuation.variationBound segment left.parameter
        request.endpoint.parameter < directLower)
    (different :
      polynomial.eval (segment.pointAt left.parameter) ≠
        polynomial.eval (segment.pointAt request.endpoint.parameter))
    (marginFloor : Coordinate) (marginFloorPositive : 0 < marginFloor)
    (predictedLeTransportFloor :
      preparedClearanceLower segment left request ≤
        quadraticAmbientTransportFloorAt marginFloor)
    (variationMargin : marginFloor ≤
      ClearSheetContinuation.variationBound segment left.parameter
          request.endpoint.parameter -
        Norm.Basic.normSq
          (polynomial.eval (segment.pointAt left.parameter) -
            polynomial.eval (segment.pointAt request.endpoint.parameter)))
    (targetNormSqLe : Norm.Basic.normSq
      (polynomial.eval (segment.pointAt request.endpoint.parameter)) ≤ 256) :
    ParametricSameBoxStep segment within left owner request box directLower
      preparedUpper marginFloor := by
  have ready : AlreadyPrepared segment left owner request :=
    ⟨boxEq ▸ boxSmall, predictedLeCurrent.trans currentFloorLe,
      boxEq ▸ boxRefines⟩
  let actualCache : DirectBoundaryBounds
      (polynomial.eval (segment.pointAt left.parameter))
      owner.track.initial.box directLower preparedUpper := by
    rw [boxEq]
    exact directCache
  have strengthenedCarries :
      ClearSheetContinuation.variationBound segment left.parameter
          request.endpoint.parameter <
        (strengthenQuadraticOwner owner).track.initial.clearance.bound :=
    (variationLtDirectLower.trans_le actualCache.lower_le).trans_le
      (directBoundaryClearance_le_strengthenQuadraticOwner owner
        actualCache.leftNonzero actualCache.rightNonzero
          actualCache.bottomNonzero actualCache.topNonzero)
  have canonicalSmall :=
    variation_lt_prepared_of_ready_of_strengthenedCarries segment left owner
      request ready strengthenedCarries
  let cached := CachedSource.canonical segment left owner request
  have preparedDominance : AmbientClearanceDominance cached.preparedOwner :=
    prepared_ambientClearanceDominance_of_ready_of_strengthenedCarries segment
      left owner request ready strengthenedCarries dominance
  have preparedBudget : QuadraticAmbientBudget cached.preparedOwner :=
    prepared_quadraticAmbientBudget_of_ready_of_strengthenedCarries segment
      left owner request ready strengthenedCarries budget
  have preparedAmbientLeftLe :
      cached.preparedOwner.track.initial.ambientLeftClearance.bound ≤
        preparedUpper := by
    change (prepared segment left owner request).track.initial.ambientLeftClearance.bound ≤
      preparedUpper
    by_cases carries :
        ClearSheetContinuation.variationBound segment
            left.parameter request.endpoint.parameter <
          owner.track.initial.clearance.bound
    · rw [prepared_eq_self_of_ready segment left owner request ready carries]
      exact ownerAmbientLeftLe
    · rw [prepared_eq_strengthenQuadraticOwner_of_ready segment left owner
        request ready carries strengthenedCarries]
      rcases strengthenQuadraticOwner_ambient_clearance_eq owner
          actualCache.leftNonzero actualCache.rightNonzero
            actualCache.bottomNonzero actualCache.topNonzero with
        ⟨leftEq, _rightEq, _bottomEq, _topEq⟩
      rw [leftEq, strengthenQuadraticOwner_clearance_eq_max owner
        actualCache.leftNonzero actualCache.rightNonzero
          actualCache.bottomNonzero actualCache.topNonzero]
      exact Basic.max_le (dominance.left.trans ownerAmbientLeftLe)
        actualCache.le_upper
  have preparedMargin : marginFloor ≤
      cached.preparedOwner.track.initial.clearance.bound -
        Norm.Basic.normSq
          (polynomial.eval (segment.pointAt left.parameter) -
            polynomial.eval (segment.pointAt request.endpoint.parameter)) :=
    prepared_margin_lower_of_ready_of_strengthenedCarries segment left owner
      request ready strengthenedCarries marginFloor _ variationMargin
  have advanceCache : ParametricQuadraticAdvanceCache segment within left owner
      request cached canonicalSmall marginFloor := by
    apply parametricQuadraticAdvanceCache segment within left owner request
      cached canonicalSmall different marginFloor marginFloorPositive
        predictedLeTransportFloor preparedDominance preparedMargin
          preparedBudget targetNormSqLe
  have nextOwnerBox :
      (advanceCached segment within left owner request cached
        canonicalSmall).track.initial.box = box := by
    calc
      (advanceCached segment within left owner request cached
          canonicalSmall).track.initial.box =
          cached.preparedOwner.track.initial.box := advanceCache.initialBox
      _ = owner.track.initial.box :=
        prepared_initial_box_eq_of_ready_of_strengthenedCarries segment left
          owner request ready strengthenedCarries
      _ = box := boxEq
  have preparedSquareLe :
      cached.preparedOwner.track.initial.ambientLeftClearance.bound ^ 2 ≤
        preparedUpper ^ 2 :=
    Arithmetic.pow_le_pow_direct
      cached.preparedOwner.track.initial.ambientLeftClearance.positive.le
        preparedAmbientLeftLe 2
  have quarterSquareLe :
      cached.preparedOwner.track.initial.ambientLeftClearance.bound ^ 2 / 4 ≤
        preparedUpper ^ 2 / 4 := by
    change
      cached.preparedOwner.track.initial.ambientLeftClearance.bound ^ 2 *
          (4 : Coordinate)⁻¹ ≤
        preparedUpper ^ 2 * (4 : Coordinate)⁻¹
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct
      preparedSquareLe
        (Field.inv_pos_direct (by decide)).le
  have nextAmbientLeftLeQuarter :=
    advanceCache.ambientLeftQuarterSq.trans quarterSquareLe
  have preparedAmbientRefines : cached.preparedOwner.ambient.Refines
      owner.ambient := by
    change (prepared segment left owner request).ambient.Refines owner.ambient
    by_cases carries :
        ClearSheetContinuation.variationBound segment
            left.parameter request.endpoint.parameter <
          owner.track.initial.clearance.bound
    · rw [prepared_eq_self_of_ready segment left owner request ready carries]
      exact Box.refines_refl _
    · rw [prepared_eq_strengthenQuadraticOwner_of_ready segment left owner
        request ready carries strengthenedCarries]
      exact strengthenQuadraticOwner_ambient_refines owner
  have nextAmbientRefines :
      (advanceCached segment within left owner request cached
        canonicalSmall).ambient.Refines owner.ambient := by
    rw [advanceCache.ambientBox]
    exact preparedAmbientRefines
  exact ⟨ready, strengthenedCarries, canonicalSmall, preparedAmbientLeftLe,
    advanceCache, nextOwnerBox, nextAmbientLeftLeQuarter,
      nextAmbientRefines⟩

/-- Construct a same-box step at the one-eighth quadratic floor from a one-sixteenth variation margin.

Retain the original box, direct boundary bounds, source budget and dominance, and distinct endpoint values with target
squared norm at most 256. -/
public theorem eighthFloorSameBoxStepOfSixteenthMargin
    {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (within : segment.WithinAmbient) (left : Endpoint)
    (owner : Owner (polynomial.eval (segment.pointAt left.parameter)))
    (request : StepRequest) (box : Box)
    (boxEq : owner.track.initial.box = box)
    (boxSmall : box.diagonalSq < request.rootDiameter)
    (boxRefines : box.Refines
      (UniformSquareRootPreparation.rootAmbient segment))
    (predictedLeEighthFloor :
      preparedClearanceLower segment left request ≤
        quadraticAmbientTransportFloorAt (1 / 8 : Coordinate))
    (eighthFloorLeCurrent :
      quadraticAmbientTransportFloorAt (1 / 8 : Coordinate) ≤
        owner.track.initial.clearance.bound)
    (dominance : AmbientClearanceDominance owner)
    (budget : QuadraticAmbientBudget owner)
    (directLower preparedUpper : Coordinate)
    (ownerAmbientLeftLe :
      owner.track.initial.ambientLeftClearance.bound ≤ preparedUpper)
    (directCache : DirectBoundaryBounds
      (polynomial.eval (segment.pointAt left.parameter)) box directLower
        preparedUpper)
    (variationLtDirectLower :
      ClearSheetContinuation.variationBound segment left.parameter
        request.endpoint.parameter < directLower)
    (different :
      polynomial.eval (segment.pointAt left.parameter) ≠
        polynomial.eval (segment.pointAt request.endpoint.parameter))
    (variationMargin : (1 : Coordinate) / 16 ≤
      ClearSheetContinuation.variationBound segment left.parameter
          request.endpoint.parameter -
        Norm.Basic.normSq
          (polynomial.eval (segment.pointAt left.parameter) -
            polynomial.eval (segment.pointAt request.endpoint.parameter)))
    (targetNormSqLe : Norm.Basic.normSq
      (polynomial.eval (segment.pointAt request.endpoint.parameter)) ≤ 256) :
    ParametricSameBoxStep segment within left owner request box directLower
      preparedUpper (1 / 8 : Coordinate) := by
  have ready : AlreadyPrepared segment left owner request :=
    ⟨boxEq ▸ boxSmall,
      predictedLeEighthFloor.trans eighthFloorLeCurrent,
      boxEq ▸ boxRefines⟩
  let actualCache : DirectBoundaryBounds
      (polynomial.eval (segment.pointAt left.parameter))
      owner.track.initial.box directLower preparedUpper := by
    rw [boxEq]
    exact directCache
  have strengthenedCarries :
      ClearSheetContinuation.variationBound segment left.parameter
          request.endpoint.parameter <
        (strengthenQuadraticOwner owner).track.initial.clearance.bound :=
    (variationLtDirectLower.trans_le actualCache.lower_le).trans_le
      (directBoundaryClearance_le_strengthenQuadraticOwner owner
        actualCache.leftNonzero actualCache.rightNonzero
          actualCache.bottomNonzero actualCache.topNonzero)
  have canonicalSmall :=
    variation_lt_prepared_of_ready_of_strengthenedCarries segment left owner
      request ready strengthenedCarries
  let cached := CachedSource.canonical segment left owner request
  have preparedDominance : AmbientClearanceDominance cached.preparedOwner :=
    prepared_ambientClearanceDominance_of_ready_of_strengthenedCarries segment
      left owner request ready strengthenedCarries dominance
  have preparedBudget : QuadraticAmbientBudget cached.preparedOwner :=
    prepared_quadraticAmbientBudget_of_ready_of_strengthenedCarries segment
      left owner request ready strengthenedCarries budget
  have preparedAmbientLeftLe :
      cached.preparedOwner.track.initial.ambientLeftClearance.bound ≤
        preparedUpper := by
    change (prepared segment left owner request).track.initial.ambientLeftClearance.bound ≤
      preparedUpper
    by_cases carries :
        ClearSheetContinuation.variationBound segment
            left.parameter request.endpoint.parameter <
          owner.track.initial.clearance.bound
    · rw [prepared_eq_self_of_ready segment left owner request ready carries]
      exact ownerAmbientLeftLe
    · rw [prepared_eq_strengthenQuadraticOwner_of_ready segment left owner
        request ready carries strengthenedCarries]
      rcases strengthenQuadraticOwner_ambient_clearance_eq owner
          actualCache.leftNonzero actualCache.rightNonzero
            actualCache.bottomNonzero actualCache.topNonzero with
        ⟨leftEq, _rightEq, _bottomEq, _topEq⟩
      rw [leftEq, strengthenQuadraticOwner_clearance_eq_max owner
        actualCache.leftNonzero actualCache.rightNonzero
          actualCache.bottomNonzero actualCache.topNonzero]
      exact Basic.max_le (dominance.left.trans ownerAmbientLeftLe)
        actualCache.le_upper
  have preparedMargin : (1 : Coordinate) / 16 ≤
      cached.preparedOwner.track.initial.clearance.bound -
        Norm.Basic.normSq
          (polynomial.eval (segment.pointAt left.parameter) -
            polynomial.eval (segment.pointAt request.endpoint.parameter)) :=
    prepared_margin_lower_of_ready_of_strengthenedCarries segment left owner
      request ready strengthenedCarries (1 / 16 : Coordinate) _
        variationMargin
  have advanceCache : ParametricQuadraticAdvanceCache segment within left owner
      request cached canonicalSmall (1 / 8 : Coordinate) := by
    apply eighthFloorQuadraticAdvanceCache_of_sixteenthMargin segment within
      left owner request cached canonicalSmall different
        predictedLeEighthFloor preparedDominance preparedMargin preparedBudget
          targetNormSqLe
  have nextOwnerBox :
      (advanceCached segment within left owner request cached
        canonicalSmall).track.initial.box = box := by
    calc
      (advanceCached segment within left owner request cached
          canonicalSmall).track.initial.box =
          cached.preparedOwner.track.initial.box := advanceCache.initialBox
      _ = owner.track.initial.box :=
        prepared_initial_box_eq_of_ready_of_strengthenedCarries segment left
          owner request ready strengthenedCarries
      _ = box := boxEq
  have preparedSquareLe :
      cached.preparedOwner.track.initial.ambientLeftClearance.bound ^ 2 ≤
        preparedUpper ^ 2 :=
    Arithmetic.pow_le_pow_direct
      cached.preparedOwner.track.initial.ambientLeftClearance.positive.le
        preparedAmbientLeftLe 2
  have quarterSquareLe :
      cached.preparedOwner.track.initial.ambientLeftClearance.bound ^ 2 / 4 ≤
        preparedUpper ^ 2 / 4 := by
    change
      cached.preparedOwner.track.initial.ambientLeftClearance.bound ^ 2 *
          (4 : Coordinate)⁻¹ ≤
        preparedUpper ^ 2 * (4 : Coordinate)⁻¹
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct
      preparedSquareLe
        (Field.inv_pos_direct (by decide)).le
  have nextAmbientLeftLeQuarter :=
    advanceCache.ambientLeftQuarterSq.trans quarterSquareLe
  have preparedAmbientRefines : cached.preparedOwner.ambient.Refines
      owner.ambient := by
    change (prepared segment left owner request).ambient.Refines owner.ambient
    by_cases carries :
        ClearSheetContinuation.variationBound segment
            left.parameter request.endpoint.parameter <
          owner.track.initial.clearance.bound
    · rw [prepared_eq_self_of_ready segment left owner request ready carries]
      exact Box.refines_refl _
    · rw [prepared_eq_strengthenQuadraticOwner_of_ready segment left owner
        request ready carries strengthenedCarries]
      exact strengthenQuadraticOwner_ambient_refines owner
  have nextAmbientRefines :
      (advanceCached segment within left owner request cached
        canonicalSmall).ambient.Refines owner.ambient := by
    rw [advanceCache.ambientBox]
    exact preparedAmbientRefines
  exact ⟨ready, strengthenedCarries, canonicalSmall, preparedAmbientLeftLe,
    advanceCache, nextOwnerBox, nextAmbientLeftLeQuarter,
      nextAmbientRefines⟩

end

open Purelib.Data.Gaussian in
open Purelib.Polynomial in
open Purelib.Riemann.Branches in
open Purelib.Riemann.RootContinuation in
open Purelib.RootIsolation.SquareRoot.Clearance in
/-- Construct the one-sixteenth-margin step using the box, floor, dominance, and budget already retained by a same-box
state. -/
public theorem eighthFloorSameBoxStepOfSixteenthMarginFromState
    {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (within : segment.WithinAmbient) (left : Endpoint)
    (owner : Owner (polynomial.eval (segment.pointAt left.parameter)))
    (request : StepRequest) (box : Box) (preparedUpper : Coordinate)
    (state : ParametricSameBoxState segment left owner box preparedUpper
      (1 / 8 : Coordinate))
    (boxSmall : box.diagonalSq < request.rootDiameter)
    (boxRefines : box.Refines
      (UniformSquareRootPreparation.rootAmbient segment))
    (predictedLeEighthFloor :
      preparedClearanceLower segment left request ≤
        quadraticAmbientTransportFloorAt (1 / 8 : Coordinate))
    (directLower : Coordinate)
    (directCache : DirectBoundaryBounds
      (polynomial.eval (segment.pointAt left.parameter)) box directLower
        preparedUpper)
    (variationLtDirectLower :
      ClearSheetContinuation.variationBound segment left.parameter
        request.endpoint.parameter < directLower)
    (different :
      polynomial.eval (segment.pointAt left.parameter) ≠
        polynomial.eval (segment.pointAt request.endpoint.parameter))
    (variationMargin : (1 : Coordinate) / 16 ≤
      ClearSheetContinuation.variationBound segment left.parameter
          request.endpoint.parameter -
        Norm.Basic.normSq
          (polynomial.eval (segment.pointAt left.parameter) -
            polynomial.eval (segment.pointAt request.endpoint.parameter)))
    (targetNormSqLe : Norm.Basic.normSq
      (polynomial.eval (segment.pointAt request.endpoint.parameter)) ≤ 256) :
    ParametricSameBoxStep segment within left owner request box directLower
      preparedUpper (1 / 8 : Coordinate) :=
  eighthFloorSameBoxStepOfSixteenthMargin segment within left owner request
    box state.boxEq boxSmall boxRefines predictedLeEighthFloor
      state.clearanceFloor state.dominance state.budget directLower
        preparedUpper state.ambientLeftLe directCache variationLtDirectLower
          different variationMargin targetNormSqLe

section
open Purelib.RootIsolation.SquareRoot.Clearance.ExactQuadraticOwnerClearance
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Riemann.Branches
open Purelib.Riemann.RootContinuation
open Purelib.RootIsolation.SquareRoot.Clearance
/-- Construct a same-box step at the one-eighth floor using a one-over-128 variation margin and box-side majorants
bounded by 256. -/
public theorem eighthFloorSameBoxStepOfOneTwentyEighthMargin
    {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (within : segment.WithinAmbient) (left : Endpoint)
    (owner : Owner (polynomial.eval (segment.pointAt left.parameter)))
    (request : StepRequest) (box : Box)
    (boxEq : owner.track.initial.box = box)
    (boxSmall : box.diagonalSq < request.rootDiameter)
    (boxRefines : box.Refines
      (UniformSquareRootPreparation.rootAmbient segment))
    (predictedLeEighthFloor :
      preparedClearanceLower segment left request ≤
        quadraticAmbientTransportFloorAt (1 / 8 : Coordinate))
    (eighthFloorLeCurrent :
      quadraticAmbientTransportFloorAt (1 / 8 : Coordinate) ≤
        owner.track.initial.clearance.bound)
    (dominance : AmbientClearanceDominance owner)
    (budget : QuadraticAmbientBudget owner)
    (directLower preparedUpper : Coordinate)
    (ownerAmbientLeftLe :
      owner.track.initial.ambientLeftClearance.bound ≤ preparedUpper)
    (directCache : DirectBoundaryBounds
      (polynomial.eval (segment.pointAt left.parameter)) box directLower
        preparedUpper)
    (variationLtDirectLower :
      ClearSheetContinuation.variationBound segment left.parameter
        request.endpoint.parameter < directLower)
    (different :
      polynomial.eval (segment.pointAt left.parameter) ≠
        polynomial.eval (segment.pointAt request.endpoint.parameter))
    (variationMargin : (1 : Coordinate) / 128 ≤
      ClearSheetContinuation.variationBound segment left.parameter
          request.endpoint.parameter -
        Norm.Basic.normSq
          (polynomial.eval (segment.pointAt left.parameter) -
            polynomial.eval (segment.pointAt request.endpoint.parameter)))
    (ownerAmbientRefines : owner.ambient.Refines box)
    (boxSideBounds : QuadraticBoxSideMajorantBounds
      (polynomial.eval (segment.pointAt left.parameter)) box 256)
    (targetNormSqLe : Norm.Basic.normSq
      (polynomial.eval (segment.pointAt request.endpoint.parameter)) ≤ 256) :
    ParametricSameBoxStep segment within left owner request box directLower
      preparedUpper (1 / 8 : Coordinate) := by
  have ready : AlreadyPrepared segment left owner request :=
    ⟨boxEq ▸ boxSmall,
      predictedLeEighthFloor.trans eighthFloorLeCurrent,
      boxEq ▸ boxRefines⟩
  let actualCache : DirectBoundaryBounds
      (polynomial.eval (segment.pointAt left.parameter))
      owner.track.initial.box directLower preparedUpper := by
    rw [boxEq]
    exact directCache
  have strengthenedCarries :
      ClearSheetContinuation.variationBound segment left.parameter
          request.endpoint.parameter <
        (strengthenQuadraticOwner owner).track.initial.clearance.bound :=
    (variationLtDirectLower.trans_le actualCache.lower_le).trans_le
      (directBoundaryClearance_le_strengthenQuadraticOwner owner
        actualCache.leftNonzero actualCache.rightNonzero
          actualCache.bottomNonzero actualCache.topNonzero)
  have canonicalSmall :=
    variation_lt_prepared_of_ready_of_strengthenedCarries segment left owner
      request ready strengthenedCarries
  let cached := CachedSource.canonical segment left owner request
  have preparedDominance : AmbientClearanceDominance cached.preparedOwner :=
    prepared_ambientClearanceDominance_of_ready_of_strengthenedCarries segment
      left owner request ready strengthenedCarries dominance
  have preparedBudget : QuadraticAmbientBudget cached.preparedOwner :=
    prepared_quadraticAmbientBudget_of_ready_of_strengthenedCarries segment
      left owner request ready strengthenedCarries budget
  have preparedAmbientRefines : cached.preparedOwner.ambient.Refines
      owner.ambient := by
    change (prepared segment left owner request).ambient.Refines owner.ambient
    by_cases carries :
        ClearSheetContinuation.variationBound segment
            left.parameter request.endpoint.parameter <
          owner.track.initial.clearance.bound
    · rw [prepared_eq_self_of_ready segment left owner request ready carries]
      exact Box.refines_refl _
    · rw [prepared_eq_strengthenQuadraticOwner_of_ready segment left owner
        request ready carries strengthenedCarries]
      exact strengthenQuadraticOwner_ambient_refines owner
  have preparedBoxEq : cached.preparedOwner.track.initial.box = box :=
    (prepared_initial_box_eq_of_ready_of_strengthenedCarries segment left
      owner request ready strengthenedCarries).trans boxEq
  have preparedSideBounds : QuadraticAmbientSideMajorantBounds
      cached.preparedOwner 256 :=
    quadraticAmbientSideMajorantBounds_of_box cached.preparedOwner box 256
      preparedBoxEq (preparedAmbientRefines.trans ownerAmbientRefines)
        boxSideBounds
  have preparedAmbientLeftLe :
      cached.preparedOwner.track.initial.ambientLeftClearance.bound ≤
        preparedUpper := by
    change (prepared segment left owner request).track.initial.ambientLeftClearance.bound ≤
      preparedUpper
    by_cases carries :
        ClearSheetContinuation.variationBound segment
            left.parameter request.endpoint.parameter <
          owner.track.initial.clearance.bound
    · rw [prepared_eq_self_of_ready segment left owner request ready carries]
      exact ownerAmbientLeftLe
    · rw [prepared_eq_strengthenQuadraticOwner_of_ready segment left owner
        request ready carries strengthenedCarries]
      rcases strengthenQuadraticOwner_ambient_clearance_eq owner
          actualCache.leftNonzero actualCache.rightNonzero
            actualCache.bottomNonzero actualCache.topNonzero with
        ⟨leftEq, _rightEq, _bottomEq, _topEq⟩
      rw [leftEq, strengthenQuadraticOwner_clearance_eq_max owner
        actualCache.leftNonzero actualCache.rightNonzero
          actualCache.bottomNonzero actualCache.topNonzero]
      exact Basic.max_le (dominance.left.trans ownerAmbientLeftLe)
        actualCache.le_upper
  have preparedMargin : (1 : Coordinate) / 128 ≤
      cached.preparedOwner.track.initial.clearance.bound -
        Norm.Basic.normSq
          (polynomial.eval (segment.pointAt left.parameter) -
            polynomial.eval (segment.pointAt request.endpoint.parameter)) :=
    prepared_margin_lower_of_ready_of_strengthenedCarries segment left owner
      request ready strengthenedCarries (1 / 128 : Coordinate) _
        variationMargin
  have advanceCache : ParametricQuadraticAdvanceCache segment within left owner
      request cached canonicalSmall (1 / 8 : Coordinate) := by
    apply eighthFloorQuadraticAdvanceCache_of_oneTwentyEighthMargin segment
      within left owner request cached canonicalSmall different
        predictedLeEighthFloor preparedDominance preparedMargin
          preparedSideBounds preparedBudget targetNormSqLe
  have nextOwnerBox :
      (advanceCached segment within left owner request cached
        canonicalSmall).track.initial.box = box := by
    calc
      (advanceCached segment within left owner request cached
          canonicalSmall).track.initial.box =
          cached.preparedOwner.track.initial.box := advanceCache.initialBox
      _ = owner.track.initial.box :=
        prepared_initial_box_eq_of_ready_of_strengthenedCarries segment left
          owner request ready strengthenedCarries
      _ = box := boxEq
  have preparedSquareLe :
      cached.preparedOwner.track.initial.ambientLeftClearance.bound ^ 2 ≤
        preparedUpper ^ 2 :=
    Arithmetic.pow_le_pow_direct
      cached.preparedOwner.track.initial.ambientLeftClearance.positive.le
        preparedAmbientLeftLe 2
  have quarterSquareLe :
      cached.preparedOwner.track.initial.ambientLeftClearance.bound ^ 2 / 4 ≤
        preparedUpper ^ 2 / 4 := by
    change
      cached.preparedOwner.track.initial.ambientLeftClearance.bound ^ 2 *
          (4 : Coordinate)⁻¹ ≤
        preparedUpper ^ 2 * (4 : Coordinate)⁻¹
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct
      preparedSquareLe
        (Field.inv_pos_direct (by decide)).le
  have nextAmbientLeftLeQuarter :=
    advanceCache.ambientLeftQuarterSq.trans quarterSquareLe
  have nextAmbientRefines :
      (advanceCached segment within left owner request cached
        canonicalSmall).ambient.Refines owner.ambient := by
    rw [advanceCache.ambientBox]
    exact preparedAmbientRefines
  exact ⟨ready, strengthenedCarries, canonicalSmall, preparedAmbientLeftLe,
    advanceCache, nextOwnerBox, nextAmbientLeftLeQuarter,
      nextAmbientRefines⟩

/-- Construct a same-box step from explicit residual and box-side bounds satisfying the retained-floor tradeoff.

All generated numerical bounds are supplied as certified hypotheses on the exact source and box; the construction
retains the source cache and resulting owner identities. -/
public theorem retainedFloorSameBoxStepOfGeneratedBounds
    {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (within : segment.WithinAmbient) (left : Endpoint)
    (owner : Owner (polynomial.eval (segment.pointAt left.parameter)))
    (request : StepRequest) (box : Box)
    (boxEq : owner.track.initial.box = box)
    (boxSmall : box.diagonalSq < request.rootDiameter)
    (boxRefines : box.Refines
      (UniformSquareRootPreparation.rootAmbient segment))
    (marginFloor : Coordinate)
    (predictedLeTransportFloor :
      preparedClearanceLower segment left request ≤
        quadraticAmbientTransportFloorAt marginFloor)
    (transportFloorLeCurrent :
      quadraticAmbientTransportFloorAt marginFloor ≤
        owner.track.initial.clearance.bound)
    (dominance : AmbientClearanceDominance owner)
    (budget : QuadraticAmbientBudget owner)
    (directLower preparedUpper : Coordinate)
    (ownerAmbientLeftLe :
      owner.track.initial.ambientLeftClearance.bound ≤ preparedUpper)
    (directCache : DirectBoundaryBounds
      (polynomial.eval (segment.pointAt left.parameter)) box directLower
        preparedUpper)
    (variationLtDirectLower :
      ClearSheetContinuation.variationBound segment left.parameter
        request.endpoint.parameter < directLower)
    (different :
      polynomial.eval (segment.pointAt left.parameter) ≠
        polynomial.eval (segment.pointAt request.endpoint.parameter))
    (residualFloor sideUpper : Coordinate)
    (residualFloorPositive : 0 < residualFloor)
    (variationMargin : residualFloor ≤
      ClearSheetContinuation.variationBound segment left.parameter
          request.endpoint.parameter -
        Norm.Basic.normSq
          (polynomial.eval (segment.pointAt left.parameter) -
            polynomial.eval (segment.pointAt request.endpoint.parameter)))
    (ownerAmbientRefines : owner.ambient.Refines box)
    (boxSideBounds : QuadraticBoxSideMajorantBounds
      (polynomial.eval (segment.pointAt left.parameter)) box sideUpper)
    (tradeoff : quadraticAmbientTransportFloorAt marginFloor ≤
      residualFloor ^ 2 / (4 * sideUpper))
    (targetNormSqLe : Norm.Basic.normSq
      (polynomial.eval (segment.pointAt request.endpoint.parameter)) ≤ 256) :
    ParametricSameBoxStep segment within left owner request box directLower
      preparedUpper marginFloor := by
  have ready : AlreadyPrepared segment left owner request :=
    ⟨boxEq ▸ boxSmall,
      predictedLeTransportFloor.trans transportFloorLeCurrent,
      boxEq ▸ boxRefines⟩
  let actualCache : DirectBoundaryBounds
      (polynomial.eval (segment.pointAt left.parameter))
      owner.track.initial.box directLower preparedUpper := by
    rw [boxEq]
    exact directCache
  have strengthenedCarries :
      ClearSheetContinuation.variationBound segment left.parameter
          request.endpoint.parameter <
        (strengthenQuadraticOwner owner).track.initial.clearance.bound :=
    (variationLtDirectLower.trans_le actualCache.lower_le).trans_le
      (directBoundaryClearance_le_strengthenQuadraticOwner owner
        actualCache.leftNonzero actualCache.rightNonzero
          actualCache.bottomNonzero actualCache.topNonzero)
  have canonicalSmall :=
    variation_lt_prepared_of_ready_of_strengthenedCarries segment left owner
      request ready strengthenedCarries
  let cached := CachedSource.canonical segment left owner request
  have preparedDominance : AmbientClearanceDominance cached.preparedOwner :=
    prepared_ambientClearanceDominance_of_ready_of_strengthenedCarries segment
      left owner request ready strengthenedCarries dominance
  have preparedBudget : QuadraticAmbientBudget cached.preparedOwner :=
    prepared_quadraticAmbientBudget_of_ready_of_strengthenedCarries segment
      left owner request ready strengthenedCarries budget
  have preparedAmbientRefines : cached.preparedOwner.ambient.Refines
      owner.ambient := by
    change (prepared segment left owner request).ambient.Refines owner.ambient
    by_cases carries :
        ClearSheetContinuation.variationBound segment
            left.parameter request.endpoint.parameter <
          owner.track.initial.clearance.bound
    · rw [prepared_eq_self_of_ready segment left owner request ready carries]
      exact Box.refines_refl _
    · rw [prepared_eq_strengthenQuadraticOwner_of_ready segment left owner
        request ready carries strengthenedCarries]
      exact strengthenQuadraticOwner_ambient_refines owner
  have preparedBoxEq : cached.preparedOwner.track.initial.box = box :=
    (prepared_initial_box_eq_of_ready_of_strengthenedCarries segment left
      owner request ready strengthenedCarries).trans boxEq
  have preparedSideBounds : QuadraticAmbientSideMajorantBounds
      cached.preparedOwner sideUpper :=
    quadraticAmbientSideMajorantBounds_of_box cached.preparedOwner box
      sideUpper preparedBoxEq
        (preparedAmbientRefines.trans ownerAmbientRefines) boxSideBounds
  have preparedAmbientLeftLe :
      cached.preparedOwner.track.initial.ambientLeftClearance.bound ≤
        preparedUpper := by
    change (prepared segment left owner request).track.initial.ambientLeftClearance.bound ≤
      preparedUpper
    by_cases carries :
        ClearSheetContinuation.variationBound segment
            left.parameter request.endpoint.parameter <
          owner.track.initial.clearance.bound
    · rw [prepared_eq_self_of_ready segment left owner request ready carries]
      exact ownerAmbientLeftLe
    · rw [prepared_eq_strengthenQuadraticOwner_of_ready segment left owner
        request ready carries strengthenedCarries]
      rcases strengthenQuadraticOwner_ambient_clearance_eq owner
          actualCache.leftNonzero actualCache.rightNonzero
            actualCache.bottomNonzero actualCache.topNonzero with
        ⟨leftEq, _rightEq, _bottomEq, _topEq⟩
      rw [leftEq, strengthenQuadraticOwner_clearance_eq_max owner
        actualCache.leftNonzero actualCache.rightNonzero
          actualCache.bottomNonzero actualCache.topNonzero]
      exact Basic.max_le (dominance.left.trans ownerAmbientLeftLe)
        actualCache.le_upper
  have preparedMargin : residualFloor ≤
      cached.preparedOwner.track.initial.clearance.bound -
        Norm.Basic.normSq
          (polynomial.eval (segment.pointAt left.parameter) -
            polynomial.eval (segment.pointAt request.endpoint.parameter)) :=
    prepared_margin_lower_of_ready_of_strengthenedCarries segment left owner
      request ready strengthenedCarries residualFloor _ variationMargin
  have advanceCache : ParametricQuadraticAdvanceCache segment within left owner
      request cached canonicalSmall marginFloor := by
    exact retainedFloorQuadraticAdvanceCache segment within left owner request
      cached canonicalSmall different marginFloor residualFloor sideUpper
        predictedLeTransportFloor preparedDominance residualFloorPositive
          preparedMargin preparedSideBounds tradeoff
            preparedBudget targetNormSqLe
  have nextOwnerBox :
      (advanceCached segment within left owner request cached
        canonicalSmall).track.initial.box = box := by
    calc
      (advanceCached segment within left owner request cached
          canonicalSmall).track.initial.box =
          cached.preparedOwner.track.initial.box := advanceCache.initialBox
      _ = owner.track.initial.box :=
        prepared_initial_box_eq_of_ready_of_strengthenedCarries segment left
          owner request ready strengthenedCarries
      _ = box := boxEq
  have preparedSquareLe :
      cached.preparedOwner.track.initial.ambientLeftClearance.bound ^ 2 ≤
        preparedUpper ^ 2 :=
    Arithmetic.pow_le_pow_direct
      cached.preparedOwner.track.initial.ambientLeftClearance.positive.le
        preparedAmbientLeftLe 2
  have quarterSquareLe :
      cached.preparedOwner.track.initial.ambientLeftClearance.bound ^ 2 / 4 ≤
        preparedUpper ^ 2 / 4 := by
    change
      cached.preparedOwner.track.initial.ambientLeftClearance.bound ^ 2 *
          (4 : Coordinate)⁻¹ ≤
        preparedUpper ^ 2 * (4 : Coordinate)⁻¹
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct
      preparedSquareLe
        (Field.inv_pos_direct (by decide)).le
  have nextAmbientLeftLeQuarter :=
    advanceCache.ambientLeftQuarterSq.trans quarterSquareLe
  have nextAmbientRefines :
      (advanceCached segment within left owner request cached
        canonicalSmall).ambient.Refines owner.ambient := by
    rw [advanceCache.ambientBox]
    exact preparedAmbientRefines
  exact ⟨ready, strengthenedCarries, canonicalSmall, preparedAmbientLeftLe,
    advanceCache, nextOwnerBox, nextAmbientLeftLeQuarter,
      nextAmbientRefines⟩

end

open Purelib.Data.Gaussian in
open Purelib.Polynomial in
open Purelib.Riemann.Branches in
open Purelib.Riemann.RootContinuation in
open Purelib.RootIsolation.SquareRoot.Clearance in
/-- Construct the explicit-bound same-box step using the original state's retained box, clearance, dominance, budget,
and ambient refinement. -/
public theorem retainedFloorSameBoxStepOfGeneratedBoundsFromState
    {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (within : segment.WithinAmbient) (left : Endpoint)
    (owner : Owner (polynomial.eval (segment.pointAt left.parameter)))
    (request : StepRequest) (box : Box) (preparedUpper : Coordinate)
    (marginFloor : Coordinate)
    (state : ParametricSameBoxState segment left owner box preparedUpper
      marginFloor)
    (boxSmall : box.diagonalSq < request.rootDiameter)
    (boxRefines : box.Refines
      (UniformSquareRootPreparation.rootAmbient segment))
    (predictedLeTransportFloor : preparedClearanceLower segment left request ≤
      quadraticAmbientTransportFloorAt marginFloor)
    (directLower : Coordinate)
    (directCache : DirectBoundaryBounds
      (polynomial.eval (segment.pointAt left.parameter)) box directLower
        preparedUpper)
    (variationLtDirectLower :
      ClearSheetContinuation.variationBound segment left.parameter
        request.endpoint.parameter < directLower)
    (different :
      polynomial.eval (segment.pointAt left.parameter) ≠
        polynomial.eval (segment.pointAt request.endpoint.parameter))
    (residualFloor sideUpper : Coordinate)
    (residualFloorPositive : 0 < residualFloor)
    (variationMargin : residualFloor ≤
      ClearSheetContinuation.variationBound segment left.parameter
          request.endpoint.parameter -
        Norm.Basic.normSq
          (polynomial.eval (segment.pointAt left.parameter) -
            polynomial.eval (segment.pointAt request.endpoint.parameter)))
    (boxSideBounds : QuadraticBoxSideMajorantBounds
      (polynomial.eval (segment.pointAt left.parameter)) box sideUpper)
    (tradeoff : quadraticAmbientTransportFloorAt marginFloor ≤
      residualFloor ^ 2 / (4 * sideUpper))
    (targetNormSqLe : Norm.Basic.normSq
      (polynomial.eval (segment.pointAt request.endpoint.parameter)) ≤ 256) :
    ParametricSameBoxStep segment within left owner request box directLower
      preparedUpper marginFloor :=
  retainedFloorSameBoxStepOfGeneratedBounds segment within left owner request
    box state.boxEq boxSmall boxRefines marginFloor predictedLeTransportFloor
      state.clearanceFloor state.dominance state.budget directLower
        preparedUpper state.ambientLeftLe directCache variationLtDirectLower
          different residualFloor sideUpper residualFloorPositive
            variationMargin state.ambientRefines boxSideBounds tradeoff
              targetNormSqLe

section
open Purelib.RootIsolation.SquareRoot.Clearance.ExactQuadraticOwnerClearance
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Riemann.Branches
open Purelib.Riemann.RootContinuation
open Purelib.RootIsolation.SquareRoot.Clearance
/-- Construct a same-box step at the one-eighth floor using a three-over-256 variation margin and box-side majorants
bounded by 512. -/
public theorem eighthFloorSameBoxStepOfThreeTwoFiftySixthMargin
    {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (within : segment.WithinAmbient) (left : Endpoint)
    (owner : Owner (polynomial.eval (segment.pointAt left.parameter)))
    (request : StepRequest) (box : Box)
    (boxEq : owner.track.initial.box = box)
    (boxSmall : box.diagonalSq < request.rootDiameter)
    (boxRefines : box.Refines
      (UniformSquareRootPreparation.rootAmbient segment))
    (predictedLeEighthFloor :
      preparedClearanceLower segment left request ≤
        quadraticAmbientTransportFloorAt (1 / 8 : Coordinate))
    (eighthFloorLeCurrent :
      quadraticAmbientTransportFloorAt (1 / 8 : Coordinate) ≤
        owner.track.initial.clearance.bound)
    (dominance : AmbientClearanceDominance owner)
    (budget : QuadraticAmbientBudget owner)
    (directLower preparedUpper : Coordinate)
    (ownerAmbientLeftLe :
      owner.track.initial.ambientLeftClearance.bound ≤ preparedUpper)
    (directCache : DirectBoundaryBounds
      (polynomial.eval (segment.pointAt left.parameter)) box directLower
        preparedUpper)
    (variationLtDirectLower :
      ClearSheetContinuation.variationBound segment left.parameter
        request.endpoint.parameter < directLower)
    (different :
      polynomial.eval (segment.pointAt left.parameter) ≠
        polynomial.eval (segment.pointAt request.endpoint.parameter))
    (variationMargin : (3 : Coordinate) / 256 ≤
      ClearSheetContinuation.variationBound segment left.parameter
          request.endpoint.parameter -
        Norm.Basic.normSq
          (polynomial.eval (segment.pointAt left.parameter) -
            polynomial.eval (segment.pointAt request.endpoint.parameter)))
    (ownerAmbientRefines : owner.ambient.Refines box)
    (boxSideBounds : QuadraticBoxSideMajorantBounds
      (polynomial.eval (segment.pointAt left.parameter)) box 512)
    (targetNormSqLe : Norm.Basic.normSq
      (polynomial.eval (segment.pointAt request.endpoint.parameter)) ≤ 256) :
    ParametricSameBoxStep segment within left owner request box directLower
      preparedUpper (1 / 8 : Coordinate) := by
  have ready : AlreadyPrepared segment left owner request :=
    ⟨boxEq ▸ boxSmall,
      predictedLeEighthFloor.trans eighthFloorLeCurrent,
      boxEq ▸ boxRefines⟩
  let actualCache : DirectBoundaryBounds
      (polynomial.eval (segment.pointAt left.parameter))
      owner.track.initial.box directLower preparedUpper := by
    rw [boxEq]
    exact directCache
  have strengthenedCarries :
      ClearSheetContinuation.variationBound segment left.parameter
          request.endpoint.parameter <
        (strengthenQuadraticOwner owner).track.initial.clearance.bound :=
    (variationLtDirectLower.trans_le actualCache.lower_le).trans_le
      (directBoundaryClearance_le_strengthenQuadraticOwner owner
        actualCache.leftNonzero actualCache.rightNonzero
          actualCache.bottomNonzero actualCache.topNonzero)
  have canonicalSmall :=
    variation_lt_prepared_of_ready_of_strengthenedCarries segment left owner
      request ready strengthenedCarries
  let cached := CachedSource.canonical segment left owner request
  have preparedDominance : AmbientClearanceDominance cached.preparedOwner :=
    prepared_ambientClearanceDominance_of_ready_of_strengthenedCarries segment
      left owner request ready strengthenedCarries dominance
  have preparedBudget : QuadraticAmbientBudget cached.preparedOwner :=
    prepared_quadraticAmbientBudget_of_ready_of_strengthenedCarries segment
      left owner request ready strengthenedCarries budget
  have preparedAmbientRefines : cached.preparedOwner.ambient.Refines
      owner.ambient := by
    change (prepared segment left owner request).ambient.Refines owner.ambient
    by_cases carries :
        ClearSheetContinuation.variationBound segment
            left.parameter request.endpoint.parameter <
          owner.track.initial.clearance.bound
    · rw [prepared_eq_self_of_ready segment left owner request ready carries]
      exact Box.refines_refl _
    · rw [prepared_eq_strengthenQuadraticOwner_of_ready segment left owner
        request ready carries strengthenedCarries]
      exact strengthenQuadraticOwner_ambient_refines owner
  have preparedBoxEq : cached.preparedOwner.track.initial.box = box :=
    (prepared_initial_box_eq_of_ready_of_strengthenedCarries segment left
      owner request ready strengthenedCarries).trans boxEq
  have preparedSideBounds : QuadraticAmbientSideMajorantBounds
      cached.preparedOwner 512 :=
    quadraticAmbientSideMajorantBounds_of_box cached.preparedOwner box 512
      preparedBoxEq (preparedAmbientRefines.trans ownerAmbientRefines)
        boxSideBounds
  have preparedAmbientLeftLe :
      cached.preparedOwner.track.initial.ambientLeftClearance.bound ≤
        preparedUpper := by
    change (prepared segment left owner request).track.initial.ambientLeftClearance.bound ≤
      preparedUpper
    by_cases carries :
        ClearSheetContinuation.variationBound segment
            left.parameter request.endpoint.parameter <
          owner.track.initial.clearance.bound
    · rw [prepared_eq_self_of_ready segment left owner request ready carries]
      exact ownerAmbientLeftLe
    · rw [prepared_eq_strengthenQuadraticOwner_of_ready segment left owner
        request ready carries strengthenedCarries]
      rcases strengthenQuadraticOwner_ambient_clearance_eq owner
          actualCache.leftNonzero actualCache.rightNonzero
            actualCache.bottomNonzero actualCache.topNonzero with
        ⟨leftEq, _rightEq, _bottomEq, _topEq⟩
      rw [leftEq, strengthenQuadraticOwner_clearance_eq_max owner
        actualCache.leftNonzero actualCache.rightNonzero
          actualCache.bottomNonzero actualCache.topNonzero]
      exact Basic.max_le (dominance.left.trans ownerAmbientLeftLe)
        actualCache.le_upper
  have preparedMargin : (3 : Coordinate) / 256 ≤
      cached.preparedOwner.track.initial.clearance.bound -
        Norm.Basic.normSq
          (polynomial.eval (segment.pointAt left.parameter) -
            polynomial.eval (segment.pointAt request.endpoint.parameter)) :=
    prepared_margin_lower_of_ready_of_strengthenedCarries segment left owner
      request ready strengthenedCarries (3 / 256 : Coordinate) _
        variationMargin
  have advanceCache : ParametricQuadraticAdvanceCache segment within left owner
      request cached canonicalSmall (1 / 8 : Coordinate) := by
    apply eighthFloorQuadraticAdvanceCache_of_threeTwoFiftySixthMargin segment
      within left owner request cached canonicalSmall different
        predictedLeEighthFloor preparedDominance preparedMargin
          preparedSideBounds preparedBudget targetNormSqLe
  have nextOwnerBox :
      (advanceCached segment within left owner request cached
        canonicalSmall).track.initial.box = box := by
    calc
      (advanceCached segment within left owner request cached
          canonicalSmall).track.initial.box =
          cached.preparedOwner.track.initial.box := advanceCache.initialBox
      _ = owner.track.initial.box :=
        prepared_initial_box_eq_of_ready_of_strengthenedCarries segment left
          owner request ready strengthenedCarries
      _ = box := boxEq
  have preparedSquareLe :
      cached.preparedOwner.track.initial.ambientLeftClearance.bound ^ 2 ≤
        preparedUpper ^ 2 :=
    Arithmetic.pow_le_pow_direct
      cached.preparedOwner.track.initial.ambientLeftClearance.positive.le
        preparedAmbientLeftLe 2
  have quarterSquareLe :
      cached.preparedOwner.track.initial.ambientLeftClearance.bound ^ 2 / 4 ≤
        preparedUpper ^ 2 / 4 := by
    change
      cached.preparedOwner.track.initial.ambientLeftClearance.bound ^ 2 *
          (4 : Coordinate)⁻¹ ≤
        preparedUpper ^ 2 * (4 : Coordinate)⁻¹
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct
      preparedSquareLe
        (Field.inv_pos_direct (by decide)).le
  have nextAmbientLeftLeQuarter :=
    advanceCache.ambientLeftQuarterSq.trans quarterSquareLe
  have nextAmbientRefines :
      (advanceCached segment within left owner request cached
        canonicalSmall).ambient.Refines owner.ambient := by
    rw [advanceCache.ambientBox]
    exact preparedAmbientRefines
  exact ⟨ready, strengthenedCarries, canonicalSmall, preparedAmbientLeftLe,
    advanceCache, nextOwnerBox, nextAmbientLeftLeQuarter,
      nextAmbientRefines⟩

/-- Construct a same-box step at the one-eighth floor using a one-over-64 variation margin and box-side majorants
bounded by 1024. -/
public theorem eighthFloorSameBoxStepOfSixtyFourthMargin
    {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (within : segment.WithinAmbient) (left : Endpoint)
    (owner : Owner (polynomial.eval (segment.pointAt left.parameter)))
    (request : StepRequest) (box : Box)
    (boxEq : owner.track.initial.box = box)
    (boxSmall : box.diagonalSq < request.rootDiameter)
    (boxRefines : box.Refines
      (UniformSquareRootPreparation.rootAmbient segment))
    (predictedLeEighthFloor :
      preparedClearanceLower segment left request ≤
        quadraticAmbientTransportFloorAt (1 / 8 : Coordinate))
    (eighthFloorLeCurrent :
      quadraticAmbientTransportFloorAt (1 / 8 : Coordinate) ≤
        owner.track.initial.clearance.bound)
    (dominance : AmbientClearanceDominance owner)
    (budget : QuadraticAmbientBudget owner)
    (directLower preparedUpper : Coordinate)
    (ownerAmbientLeftLe :
      owner.track.initial.ambientLeftClearance.bound ≤ preparedUpper)
    (directCache : DirectBoundaryBounds
      (polynomial.eval (segment.pointAt left.parameter)) box directLower
        preparedUpper)
    (variationLtDirectLower :
      ClearSheetContinuation.variationBound segment left.parameter
        request.endpoint.parameter < directLower)
    (different :
      polynomial.eval (segment.pointAt left.parameter) ≠
        polynomial.eval (segment.pointAt request.endpoint.parameter))
    (variationMargin : (1 : Coordinate) / 64 ≤
      ClearSheetContinuation.variationBound segment left.parameter
          request.endpoint.parameter -
        Norm.Basic.normSq
          (polynomial.eval (segment.pointAt left.parameter) -
            polynomial.eval (segment.pointAt request.endpoint.parameter)))
    (ownerAmbientRefines : owner.ambient.Refines box)
    (boxSideBounds : QuadraticBoxSideMajorantBounds
      (polynomial.eval (segment.pointAt left.parameter)) box 1024)
    (targetNormSqLe : Norm.Basic.normSq
      (polynomial.eval (segment.pointAt request.endpoint.parameter)) ≤ 256) :
    ParametricSameBoxStep segment within left owner request box directLower
      preparedUpper (1 / 8 : Coordinate) := by
  have ready : AlreadyPrepared segment left owner request :=
    ⟨boxEq ▸ boxSmall,
      predictedLeEighthFloor.trans eighthFloorLeCurrent,
      boxEq ▸ boxRefines⟩
  let actualCache : DirectBoundaryBounds
      (polynomial.eval (segment.pointAt left.parameter))
      owner.track.initial.box directLower preparedUpper := by
    rw [boxEq]
    exact directCache
  have strengthenedCarries :
      ClearSheetContinuation.variationBound segment left.parameter
          request.endpoint.parameter <
        (strengthenQuadraticOwner owner).track.initial.clearance.bound :=
    (variationLtDirectLower.trans_le actualCache.lower_le).trans_le
      (directBoundaryClearance_le_strengthenQuadraticOwner owner
        actualCache.leftNonzero actualCache.rightNonzero
          actualCache.bottomNonzero actualCache.topNonzero)
  have canonicalSmall :=
    variation_lt_prepared_of_ready_of_strengthenedCarries segment left owner
      request ready strengthenedCarries
  let cached := CachedSource.canonical segment left owner request
  have preparedDominance : AmbientClearanceDominance cached.preparedOwner :=
    prepared_ambientClearanceDominance_of_ready_of_strengthenedCarries segment
      left owner request ready strengthenedCarries dominance
  have preparedBudget : QuadraticAmbientBudget cached.preparedOwner :=
    prepared_quadraticAmbientBudget_of_ready_of_strengthenedCarries segment
      left owner request ready strengthenedCarries budget
  have preparedAmbientRefines : cached.preparedOwner.ambient.Refines
      owner.ambient := by
    change (prepared segment left owner request).ambient.Refines owner.ambient
    by_cases carries :
        ClearSheetContinuation.variationBound segment
            left.parameter request.endpoint.parameter <
          owner.track.initial.clearance.bound
    · rw [prepared_eq_self_of_ready segment left owner request ready carries]
      exact Box.refines_refl _
    · rw [prepared_eq_strengthenQuadraticOwner_of_ready segment left owner
        request ready carries strengthenedCarries]
      exact strengthenQuadraticOwner_ambient_refines owner
  have preparedBoxEq : cached.preparedOwner.track.initial.box = box :=
    (prepared_initial_box_eq_of_ready_of_strengthenedCarries segment left
      owner request ready strengthenedCarries).trans boxEq
  have preparedSideBounds : QuadraticAmbientSideMajorantBounds
      cached.preparedOwner 1024 :=
    quadraticAmbientSideMajorantBounds_of_box cached.preparedOwner box 1024
      preparedBoxEq (preparedAmbientRefines.trans ownerAmbientRefines)
        boxSideBounds
  have preparedAmbientLeftLe :
      cached.preparedOwner.track.initial.ambientLeftClearance.bound ≤
        preparedUpper := by
    change (prepared segment left owner request).track.initial.ambientLeftClearance.bound ≤
      preparedUpper
    by_cases carries :
        ClearSheetContinuation.variationBound segment
            left.parameter request.endpoint.parameter <
          owner.track.initial.clearance.bound
    · rw [prepared_eq_self_of_ready segment left owner request ready carries]
      exact ownerAmbientLeftLe
    · rw [prepared_eq_strengthenQuadraticOwner_of_ready segment left owner
        request ready carries strengthenedCarries]
      rcases strengthenQuadraticOwner_ambient_clearance_eq owner
          actualCache.leftNonzero actualCache.rightNonzero
            actualCache.bottomNonzero actualCache.topNonzero with
        ⟨leftEq, _rightEq, _bottomEq, _topEq⟩
      rw [leftEq, strengthenQuadraticOwner_clearance_eq_max owner
        actualCache.leftNonzero actualCache.rightNonzero
          actualCache.bottomNonzero actualCache.topNonzero]
      exact Basic.max_le (dominance.left.trans ownerAmbientLeftLe)
        actualCache.le_upper
  have preparedMargin : (1 : Coordinate) / 64 ≤
      cached.preparedOwner.track.initial.clearance.bound -
        Norm.Basic.normSq
          (polynomial.eval (segment.pointAt left.parameter) -
            polynomial.eval (segment.pointAt request.endpoint.parameter)) :=
    prepared_margin_lower_of_ready_of_strengthenedCarries segment left owner
      request ready strengthenedCarries (1 / 64 : Coordinate) _
        variationMargin
  have advanceCache : ParametricQuadraticAdvanceCache segment within left owner
      request cached canonicalSmall (1 / 8 : Coordinate) := by
    apply eighthFloorQuadraticAdvanceCache_of_sixtyFourthMargin segment
      within left owner request cached canonicalSmall different
        predictedLeEighthFloor preparedDominance preparedMargin
          preparedSideBounds preparedBudget targetNormSqLe
  have nextOwnerBox :
      (advanceCached segment within left owner request cached
        canonicalSmall).track.initial.box = box := by
    calc
      (advanceCached segment within left owner request cached
          canonicalSmall).track.initial.box =
          cached.preparedOwner.track.initial.box := advanceCache.initialBox
      _ = owner.track.initial.box :=
        prepared_initial_box_eq_of_ready_of_strengthenedCarries segment left
          owner request ready strengthenedCarries
      _ = box := boxEq
  have preparedSquareLe :
      cached.preparedOwner.track.initial.ambientLeftClearance.bound ^ 2 ≤
        preparedUpper ^ 2 :=
    Arithmetic.pow_le_pow_direct
      cached.preparedOwner.track.initial.ambientLeftClearance.positive.le
        preparedAmbientLeftLe 2
  have quarterSquareLe :
      cached.preparedOwner.track.initial.ambientLeftClearance.bound ^ 2 / 4 ≤
        preparedUpper ^ 2 / 4 := by
    change
      cached.preparedOwner.track.initial.ambientLeftClearance.bound ^ 2 *
          (4 : Coordinate)⁻¹ ≤
        preparedUpper ^ 2 * (4 : Coordinate)⁻¹
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct
      preparedSquareLe
        (Field.inv_pos_direct (by decide)).le
  have nextAmbientLeftLeQuarter :=
    advanceCache.ambientLeftQuarterSq.trans quarterSquareLe
  have nextAmbientRefines :
      (advanceCached segment within left owner request cached
        canonicalSmall).ambient.Refines owner.ambient := by
    rw [advanceCache.ambientBox]
    exact preparedAmbientRefines
  exact ⟨ready, strengthenedCarries, canonicalSmall, preparedAmbientLeftLe,
    advanceCache, nextOwnerBox, nextAmbientLeftLeQuarter,
      nextAmbientRefines⟩

end

section
open Purelib.Data.Gaussian
open Purelib.Polynomial
open Purelib.Riemann.Branches
open Purelib.Riemann.RootContinuation
open Purelib.RootIsolation.SquareRoot.Clearance
/-- Construct the one-over-128-margin step from the retained same-box state and box-side majorants bounded by 256. -/
public theorem eighthFloorSameBoxStepOfOneTwentyEighthMarginFromState
    {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (within : segment.WithinAmbient) (left : Endpoint)
    (owner : Owner (polynomial.eval (segment.pointAt left.parameter)))
    (request : StepRequest) (box : Box) (preparedUpper : Coordinate)
    (state : ParametricSameBoxState segment left owner box preparedUpper
      (1 / 8 : Coordinate))
    (boxSmall : box.diagonalSq < request.rootDiameter)
    (boxRefines : box.Refines
      (UniformSquareRootPreparation.rootAmbient segment))
    (predictedLeEighthFloor :
      preparedClearanceLower segment left request ≤
        quadraticAmbientTransportFloorAt (1 / 8 : Coordinate))
    (directLower : Coordinate)
    (directCache : DirectBoundaryBounds
      (polynomial.eval (segment.pointAt left.parameter)) box directLower
        preparedUpper)
    (variationLtDirectLower :
      ClearSheetContinuation.variationBound segment left.parameter
        request.endpoint.parameter < directLower)
    (different :
      polynomial.eval (segment.pointAt left.parameter) ≠
        polynomial.eval (segment.pointAt request.endpoint.parameter))
    (variationMargin : (1 : Coordinate) / 128 ≤
      ClearSheetContinuation.variationBound segment left.parameter
          request.endpoint.parameter -
        Norm.Basic.normSq
          (polynomial.eval (segment.pointAt left.parameter) -
            polynomial.eval (segment.pointAt request.endpoint.parameter)))
    (boxSideBounds : QuadraticBoxSideMajorantBounds
      (polynomial.eval (segment.pointAt left.parameter)) box 256)
    (targetNormSqLe : Norm.Basic.normSq
      (polynomial.eval (segment.pointAt request.endpoint.parameter)) ≤ 256) :
    ParametricSameBoxStep segment within left owner request box directLower
      preparedUpper (1 / 8 : Coordinate) :=
  eighthFloorSameBoxStepOfOneTwentyEighthMargin segment within left owner
    request box state.boxEq boxSmall boxRefines predictedLeEighthFloor
      state.clearanceFloor state.dominance state.budget directLower
        preparedUpper state.ambientLeftLe directCache variationLtDirectLower
          different variationMargin state.ambientRefines boxSideBounds
            targetNormSqLe

/-- Construct the three-over-256-margin step from the retained same-box state and box-side majorants bounded by 512. -/
public theorem eighthFloorSameBoxStepOfThreeTwoFiftySixthMarginFromState
    {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (within : segment.WithinAmbient) (left : Endpoint)
    (owner : Owner (polynomial.eval (segment.pointAt left.parameter)))
    (request : StepRequest) (box : Box) (preparedUpper : Coordinate)
    (state : ParametricSameBoxState segment left owner box preparedUpper
      (1 / 8 : Coordinate))
    (boxSmall : box.diagonalSq < request.rootDiameter)
    (boxRefines : box.Refines
      (UniformSquareRootPreparation.rootAmbient segment))
    (predictedLeEighthFloor :
      preparedClearanceLower segment left request ≤
        quadraticAmbientTransportFloorAt (1 / 8 : Coordinate))
    (directLower : Coordinate)
    (directCache : DirectBoundaryBounds
      (polynomial.eval (segment.pointAt left.parameter)) box directLower
        preparedUpper)
    (variationLtDirectLower :
      ClearSheetContinuation.variationBound segment left.parameter
        request.endpoint.parameter < directLower)
    (different :
      polynomial.eval (segment.pointAt left.parameter) ≠
        polynomial.eval (segment.pointAt request.endpoint.parameter))
    (variationMargin : (3 : Coordinate) / 256 ≤
      ClearSheetContinuation.variationBound segment left.parameter
          request.endpoint.parameter -
        Norm.Basic.normSq
          (polynomial.eval (segment.pointAt left.parameter) -
            polynomial.eval (segment.pointAt request.endpoint.parameter)))
    (boxSideBounds : QuadraticBoxSideMajorantBounds
      (polynomial.eval (segment.pointAt left.parameter)) box 512)
    (targetNormSqLe : Norm.Basic.normSq
      (polynomial.eval (segment.pointAt request.endpoint.parameter)) ≤ 256) :
    ParametricSameBoxStep segment within left owner request box directLower
      preparedUpper (1 / 8 : Coordinate) :=
  eighthFloorSameBoxStepOfThreeTwoFiftySixthMargin segment within left owner
    request box state.boxEq boxSmall boxRefines predictedLeEighthFloor
      state.clearanceFloor state.dominance state.budget directLower
        preparedUpper state.ambientLeftLe directCache variationLtDirectLower
          different variationMargin state.ambientRefines boxSideBounds
            targetNormSqLe

/-- Construct the one-over-64-margin step from the retained same-box state and box-side majorants bounded by 1024. -/
public theorem eighthFloorSameBoxStepOfSixtyFourthMarginFromState
    {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish mode)
    (within : segment.WithinAmbient) (left : Endpoint)
    (owner : Owner (polynomial.eval (segment.pointAt left.parameter)))
    (request : StepRequest) (box : Box) (preparedUpper : Coordinate)
    (state : ParametricSameBoxState segment left owner box preparedUpper
      (1 / 8 : Coordinate))
    (boxSmall : box.diagonalSq < request.rootDiameter)
    (boxRefines : box.Refines
      (UniformSquareRootPreparation.rootAmbient segment))
    (predictedLeEighthFloor :
      preparedClearanceLower segment left request ≤
        quadraticAmbientTransportFloorAt (1 / 8 : Coordinate))
    (directLower : Coordinate)
    (directCache : DirectBoundaryBounds
      (polynomial.eval (segment.pointAt left.parameter)) box directLower
        preparedUpper)
    (variationLtDirectLower :
      ClearSheetContinuation.variationBound segment left.parameter
        request.endpoint.parameter < directLower)
    (different :
      polynomial.eval (segment.pointAt left.parameter) ≠
        polynomial.eval (segment.pointAt request.endpoint.parameter))
    (variationMargin : (1 : Coordinate) / 64 ≤
      ClearSheetContinuation.variationBound segment left.parameter
          request.endpoint.parameter -
        Norm.Basic.normSq
          (polynomial.eval (segment.pointAt left.parameter) -
            polynomial.eval (segment.pointAt request.endpoint.parameter)))
    (boxSideBounds : QuadraticBoxSideMajorantBounds
      (polynomial.eval (segment.pointAt left.parameter)) box 1024)
    (targetNormSqLe : Norm.Basic.normSq
      (polynomial.eval (segment.pointAt request.endpoint.parameter)) ≤ 256) :
    ParametricSameBoxStep segment within left owner request box directLower
      preparedUpper (1 / 8 : Coordinate) :=
  eighthFloorSameBoxStepOfSixtyFourthMargin segment within left owner
    request box state.boxEq boxSmall boxRefines predictedLeEighthFloor
      state.clearanceFloor state.dominance state.budget directLower
        preparedUpper state.ambientLeftLe directCache variationLtDirectLower
          different variationMargin state.ambientRefines boxSideBounds
            targetNormSqLe

end


end Purelib.Riemann.Branches.PreparedSheetContinuation
