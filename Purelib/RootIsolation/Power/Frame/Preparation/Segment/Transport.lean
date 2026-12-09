module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
public import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Trace
public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Transport
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Nat.Order

open Purelib.Polynomial.Dense.Gaussian

/-!
# Clear-segment transport between retained endpoint frames

The original source frame supplies the initial preparation. The finite
trace retains every actual intermediate transport, and its prepared finish
frame is classified in the supplied original target frame. The resulting
endpoint bijection therefore uses the original endpoint indices.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Segment.Budget

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Riemann.Branches
open Purelib.Riemann.RootContinuation
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Rational

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {start finish : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
  {segment : Geometry.ClearPath.ClearSegment polynomial baseAmbient start finish}
  {budget : Budget segment degree}

/-- The exact initial unit parameter of an affine clear segment. -/
@[expose] def startParameter : ClearSheetContinuation.Subdivision.Endpoint := ⟨0, by constructor <;> decide⟩

/-- The exact terminal unit parameter of an affine clear segment. -/
@[expose] def finishParameter : ClearSheetContinuation.Subdivision.Endpoint := ⟨1, by constructor <;> decide⟩

/-- The same endpoint transport specialized to the original polynomial segment's radicands. -/
abbrev Transport (budget : Budget segment degree)
    (left right : ClearSheetContinuation.Subdivision.Endpoint)
    (first : Frame.Realization (polynomial.eval (segment.pointAt left.parameter)) degree)
    (last : Frame.Realization (polynomial.eval (segment.pointAt right.parameter)) degree) : Type 1 :=
  Preparation.Budget.Transport budget
    (fun parameter => polynomial.eval (segment.pointAt parameter))
    (fun parameter inside => segment.clearanceBound_le_eval_normSq
      (segment.pointAt_onCertifiedLine parameter inside)) left right first last

/-- The scalar-bound depth is the original polynomial variation depth, with no new search. -/
private theorem quadraticDepth_eq (budget : Budget segment degree)
    (left right : ClearSheetContinuation.Subdivision.Endpoint) :
    Preparation.Budget.depth budget
      (Bounds.Box.denseLipschitzBound
      (ClearSheetContinuation.segmentPolynomial segment) ClearSheetContinuation.parameterAmbient) left right =
        budget.depth left right :=
  congrArg (fun bound => Geometric.Search.firstQuarterBelow bound 0 budget.bound)
    (ClearSheetContinuation.variationBound_eq_denseLipschitz segment left.parameter right.parameter).symm

namespace Transport

/-- Prepare both original endpoint frames and retain their transport through the shared scalar-bound construction.

The scalar variation coefficient is the same original substituted polynomial
bound. The original dyadic search, sampled fibres and local matching loop are
used unchanged, with the original endpoint frame values supplied explicitly.
-/
def ofFrames (budget : Budget segment degree) (within : segment.WithinAmbient)
    (atLeastTwo : 2 ≤ degree.value) (left right : ClearSheetContinuation.Subdivision.Endpoint)
    (ordered : left.parameter ≤ right.parameter)
    (first : Frame.Realization (polynomial.eval (segment.pointAt left.parameter)) degree)
    (last : Frame.Realization (polynomial.eval (segment.pointAt right.parameter)) degree) :
    Transport budget left right first last :=
  Preparation.Budget.Transport.ofFrames budget
    (fun parameter => polynomial.eval (segment.pointAt parameter))
    (fun parameter inside => segment.clearanceBound_le_eval_normSq
      (segment.pointAt_onCertifiedLine parameter inside))
    (budget.parameter_upper within)
    (Bounds.Box.denseLipschitzBound
      (ClearSheetContinuation.segmentPolynomial segment) ClearSheetContinuation.parameterAmbient)
    (Bounds.Box.denseLipschitzBound_pos
      (ClearSheetContinuation.segmentPolynomial segment) ClearSheetContinuation.parameterAmbient).le
    (fun left right leftInside rightInside =>
      (ClearSheetContinuation.evaluation_variation_le segment within left right leftInside rightInside).trans_eq
        (ClearSheetContinuation.variationBound_eq_denseLipschitz segment left right)) atLeastTwo left right
          ordered first last

/-- The polynomial specialization retains its same original ordered dyadic targets. -/
theorem ofFrames_targets (budget : Budget segment degree) (within : segment.WithinAmbient)
    (atLeastTwo : 2 ≤ degree.value) (left right : ClearSheetContinuation.Subdivision.Endpoint)
    (ordered : left.parameter ≤ right.parameter)
    (first : Frame.Realization (polynomial.eval (segment.pointAt left.parameter)) degree)
    (last : Frame.Realization (polynomial.eval (segment.pointAt right.parameter)) degree) :
    (ofFrames budget within atLeastTwo left right ordered first last).trace.targets =
      ClearSheetContinuation.Subdivision.dyadicTargets (budget.depth left right) left right :=
  (Preparation.Budget.Transport.ofFrames_targets budget
    (fun parameter => polynomial.eval (segment.pointAt parameter))
    (fun parameter inside => segment.clearanceBound_le_eval_normSq
      (segment.pointAt_onCertifiedLine parameter inside))
    (budget.parameter_upper within)
    (Bounds.Box.denseLipschitzBound
      (ClearSheetContinuation.segmentPolynomial segment) ClearSheetContinuation.parameterAmbient)
    (Bounds.Box.denseLipschitzBound_pos
      (ClearSheetContinuation.segmentPolynomial segment) ClearSheetContinuation.parameterAmbient).le
    (fun left right leftInside rightInside =>
      (ClearSheetContinuation.evaluation_variation_le segment within left right leftInside rightInside).trans_eq
        (ClearSheetContinuation.variationBound_eq_denseLipschitz segment left right)) atLeastTwo left right
          ordered first last).trans
      (congrArg (fun depth => ClearSheetContinuation.Subdivision.dyadicTargets depth left right)
        ((Nat.Order.zero_max _).trans (quadraticDepth_eq budget left right)))

/-- The polynomial specialization's retained trace recovers the same original selected depth. -/
theorem ofFrames_binaryDepth (budget : Budget segment degree) (within : segment.WithinAmbient)
    (atLeastTwo : 2 ≤ degree.value) (left right : ClearSheetContinuation.Subdivision.Endpoint)
    (ordered : left.parameter ≤ right.parameter)
    (first : Frame.Realization (polynomial.eval (segment.pointAt left.parameter)) degree)
    (last : Frame.Realization (polynomial.eval (segment.pointAt right.parameter)) degree) :
    (ofFrames budget within atLeastTwo left right ordered first last).binaryDepth = budget.depth left right :=
  (Preparation.Budget.Transport.ofFrames_binaryDepth budget
    (fun parameter => polynomial.eval (segment.pointAt parameter))
    (fun parameter inside => segment.clearanceBound_le_eval_normSq
      (segment.pointAt_onCertifiedLine parameter inside))
    (budget.parameter_upper within)
    (Bounds.Box.denseLipschitzBound
      (ClearSheetContinuation.segmentPolynomial segment) ClearSheetContinuation.parameterAmbient)
    (Bounds.Box.denseLipschitzBound_pos
      (ClearSheetContinuation.segmentPolynomial segment) ClearSheetContinuation.parameterAmbient).le
    (fun left right leftInside rightInside =>
      (ClearSheetContinuation.evaluation_variation_le segment within left right leftInside rightInside).trans_eq
        (ClearSheetContinuation.variationBound_eq_denseLipschitz segment left right)) atLeastTwo left right
          ordered first last).trans ((Nat.Order.zero_max _).trans (quadraticDepth_eq budget left right))

end Transport

end Purelib.RootIsolation.Power.Frame.Preparation.Segment.Budget
