module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Transport
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
public import Purelib.RootIsolation.Power.Grid.FrameBank
import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Transport
public import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Transport.Lift
public import Purelib.Polynomial.Geometry.Grid.Walks
public import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Trace.Refinement

/-!
# Actual grid-edge transport between retained power frames

The grid's stored clear-line payload supplies its actual affine segment.
Both endpoint frames come from the same original vertex bank. A common
segment budget constructs the finite trace and its endpoint bijection.
-/

public section

namespace Purelib.RootIsolation.Power.Grid.FrameBank

open Purelib
open Purelib.Data
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.RootIsolation
open Purelib.Riemann.Branches
open Frame.Preparation.Segment

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {grid : ClearGrid polynomial ambient} {degree : Nat.Positive.RootDegree}
  {start finish : Gaussian.Basic.Canonical}

/-- Read the cached original starting vertex frame at the same segment's zero parameter. -/
@[expose] def initialFrame (frames : FrameBank grid degree) (edge : Walks.Edge grid start finish) :
    Frame.Realization (polynomial.eval (edge.segment.pointAt Budget.startParameter.parameter)) degree :=
  edge.segment.pointAt_zero.symm ▸ frames.frameAt start edge.vertices.1

/-- Read the cached original finishing vertex frame at the same segment's unit parameter. -/
@[expose] def finalFrame (frames : FrameBank grid degree) (edge : Walks.Edge grid start finish) :
    Frame.Realization (polynomial.eval (edge.segment.pointAt Budget.finishParameter.parameter)) degree :=
  edge.segment.pointAt_one.symm ▸ frames.frameAt finish edge.vertices.2

/-- The initial sampled frame reads the same original cached grid-root program at every sheet index. -/
theorem initialFrame_name (frames : FrameBank grid degree) (edge : Walks.Edge grid start finish)
    (index : Fin degree.value) :
    ((((frames.initialFrame edge).2.val.owners index).value (frames.initialFrame edge).1).name) =
      (((frames.rootFrame start edge.vertices.1).owners index).value (frames.nonzero start edge.vertices.1)).name :=
  Frame.Realization.name_cast polynomial.eval edge.segment.pointAt_zero
    (frames.frameAt start edge.vertices.1) index

/-- The final sampled frame reads the same original cached grid-root program at every sheet index. -/
theorem finalFrame_name (frames : FrameBank grid degree) (edge : Walks.Edge grid start finish)
    (index : Fin degree.value) :
    ((((frames.finalFrame edge).2.val.owners index).value (frames.finalFrame edge).1).name) =
      (((frames.rootFrame finish edge.vertices.2).owners index).value (frames.nonzero finish edge.vertices.2)).name :=
  Frame.Realization.name_cast polynomial.eval edge.segment.pointAt_one
    (frames.frameAt finish edge.vertices.2) index

/-- A common segment budget with its complete finite transport between the same cached grid endpoint frames. -/
@[expose] def EdgeTransport (frames : FrameBank grid degree) (edge : Walks.Edge grid start finish) : Type 1 :=
  (budget : Budget edge.segment degree) ×
    Budget.Transport budget Budget.startParameter Budget.finishParameter
      (frames.initialFrame edge) (frames.finalFrame edge)

namespace EdgeTransport

variable {frames : FrameBank grid degree} {edge : Walks.Edge grid start finish}

/-- Read the retained common preparation and subdivision budget of the same original grid edge. -/
@[expose] def budget (transport : EdgeTransport frames edge) : Budget edge.segment degree := transport.1

/-- Read the actual finite trace and terminal classifications between the same original cached endpoint frames. -/
@[expose] def transport (value : EdgeTransport frames edge) :
    Budget.Transport value.budget Budget.startParameter Budget.finishParameter
      (frames.initialFrame edge) (frames.finalFrame edge) := value.2

/-- Read the binary length of the same retained original grid-edge trace without another budget search. -/
@[expose] def binaryDepth (value : EdgeTransport frames edge) : Nat := value.transport.binaryDepth

/-- Read the finite bijection between the original cached endpoint sheet indices. -/
@[expose] def matching (value : EdgeTransport frames edge) : Fin.Bijection degree.value degree.value :=
  value.transport.matching

/-- Cache the rational root samples and original-target label of the same retained grid-edge transport.

The supplied edge transport is consumed as a value, retaining its numerical
budget, source fibre, continuation rows and target classifications. The
sampled lift performs no new root preparation.
-/
def lift (value : EdgeTransport frames edge) (sheet : Fin degree.value) : Budget.Transport.Lift value.transport sheet :=
  Budget.Transport.Lift.ofTransport value.transport sheet

/-- Construct the complete actual grid-edge trace from the original clear line and cached endpoint frames. -/
def ofEdge (frames : FrameBank grid degree) (atLeastTwo : 2 ≤ degree.value) (edge : Walks.Edge grid start finish) :
    EdgeTransport frames edge :=
  let budget := Budget.ofSegment edge.segment degree
  let first := frames.initialFrame edge
  let last := frames.finalFrame edge
  let transport := Budget.Transport.ofFrames budget edge.withinAmbient atLeastTwo
    Budget.startParameter Budget.finishParameter (by decide) first last
  ⟨budget, transport⟩

/-- The automatic original grid-edge transport retains its exact selected dyadic parameter word. -/
theorem ofEdge_targets (frames : FrameBank grid degree) (atLeastTwo : 2 ≤ degree.value)
    (edge : Walks.Edge grid start finish) :
    (ofEdge frames atLeastTwo edge).transport.trace.targets =
      ClearSheetContinuation.Subdivision.dyadicTargets
        ((ofEdge frames atLeastTwo edge).budget.depth Budget.startParameter Budget.finishParameter)
        Budget.startParameter Budget.finishParameter :=
  Budget.Transport.ofFrames_targets _ edge.withinAmbient atLeastTwo
    Budget.startParameter Budget.finishParameter (by decide) (frames.initialFrame edge) (frames.finalFrame edge)

/-- Reading the original grid-edge trace length recovers its same selected numerical subdivision depth. -/
theorem ofEdge_binaryDepth (frames : FrameBank grid degree) (atLeastTwo : 2 ≤ degree.value)
    (edge : Walks.Edge grid start finish) :
    (ofEdge frames atLeastTwo edge).binaryDepth =
      (ofEdge frames atLeastTwo edge).budget.depth Budget.startParameter Budget.finishParameter :=
  Budget.Transport.ofFrames_binaryDepth _ edge.withinAmbient atLeastTwo
    Budget.startParameter Budget.finishParameter (by decide) (frames.initialFrame edge) (frames.finalFrame edge)

/-- The automatic grid-edge transport's actual parameter pairs are dyadic at its retained trace depth. -/
theorem ofEdge_parameterEdges (frames : FrameBank grid degree) (atLeastTwo : 2 ≤ degree.value)
    (edge : Walks.Edge grid start finish) :
    (Budget.Trace.parameterEdges
      (segment := edge.segment)
      (ofEdge frames atLeastTwo edge).transport.trace) =
      ClearSheetContinuation.Subdivision.dyadicEdges (ofEdge frames atLeastTwo edge).binaryDepth
        Budget.startParameter Budget.finishParameter := by
  have actual := ((Budget.Trace.parameterEdges_eq
      (segment := edge.segment)
      (ofEdge frames atLeastTwo edge).transport.trace)).trans
    ((congrArg (ClearSheetContinuation.Subdivision.parameterEdgesFrom Budget.startParameter)
      (ofEdge_targets frames atLeastTwo edge)).trans
      (ClearSheetContinuation.Subdivision.parameterEdgesFrom_dyadicTargets _
        Budget.startParameter Budget.finishParameter))
  exact actual.trans (congrArg (fun depth => ClearSheetContinuation.Subdivision.dyadicEdges depth
    Budget.startParameter Budget.finishParameter) (ofEdge_binaryDepth frames atLeastTwo edge).symm)

end EdgeTransport

end Purelib.RootIsolation.Power.Grid.FrameBank
