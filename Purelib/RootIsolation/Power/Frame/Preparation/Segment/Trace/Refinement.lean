module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
public import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Trace
public import Purelib.Polynomial.Geometry.ClearPath.ClearSegment

/-! Geometric subdivision of the actual retained continuation word preserves
each original parameter interval and its traversal order. The automatic
dyadic trace recovers one complete finer word at its same retained depth. -/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Segment.Budget

open Purelib
open Purelib.Data
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.Riemann.Branches

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {start finish : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
  {segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish}
  {budget : Budget segment degree}

namespace Trace

/-- Read the actual consecutive parameter pairs from the original retained continuation nodes. -/
@[expose] def parameterEdges {first : ClearSheetContinuation.Subdivision.Endpoint} {fibre : Fibre budget first} :
    Trace budget first fibre → List ClearSheetContinuation.Subdivision.ParameterEdge
  | .nil _ _ => []
  | .cons next _ _ _ _ remaining =>
      ⟨first, next⟩ :: parameterEdges remaining

/-- The original parameter pairs are the consecutive edges of the same retained sample sequence. -/
theorem parameterEdges_eq {first : ClearSheetContinuation.Subdivision.Endpoint} {fibre : Fibre budget first}
    (trace : Trace budget first fibre) : trace.parameterEdges =
      ClearSheetContinuation.Subdivision.parameterEdgesFrom first trace.targets := by
  induction trace with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => exact congrArg (List.cons _) ih

/-- Subdivide each actual retained parameter edge geometrically and concatenate its descendants in traversal order. -/
@[expose] def refinedEdges {first : ClearSheetContinuation.Subdivision.Endpoint} {fibre : Fibre budget first}
    (trace : Trace budget first fibre) (extra : Nat) : List PreparedBoxBoundary.Edge :=
  trace.parameterEdges.flatMap fun edge => segment.dyadicEdges extra edge.left edge.right

/-- A retained dyadic parameter word refines to the same segment's complete finer geometric word.

The equality certifies the actual stored parameter pairs at the displayed
depth. Refinement groups their original descendants in traversal order;
it requires no numerical budget search or continuation reconstruction.
-/
theorem refinedEdges_eq {first : ClearSheetContinuation.Subdivision.Endpoint} {fibre : Fibre budget first}
    (trace : Trace budget first fibre) (depth extra : Nat) (last : ClearSheetContinuation.Subdivision.Endpoint)
    (same : trace.parameterEdges = ClearSheetContinuation.Subdivision.dyadicEdges depth first last) :
    trace.refinedEdges extra = segment.dyadicEdges (depth + extra) first last := by
  have grouped := congrArg (fun edges : List ClearSheetContinuation.Subdivision.ParameterEdge =>
    edges.flatMap fun edge => segment.dyadicEdges extra edge.left edge.right) same
  exact grouped.trans (segment.dyadicEdges_add depth extra first last).symm

end Trace

/-- The automatic trace's original consecutive parameter pairs are its exact selected dyadic edge word. -/
theorem trace_parameterEdges (budget : Budget segment degree) (within : segment.WithinAmbient)
    (atLeastTwo : 2 ≤ degree.value) (left right : ClearSheetContinuation.Subdivision.Endpoint)
    (ordered : left.parameter ≤ right.parameter) (source : Fibre budget left)
    (make : ∀ endpoint, Fibre budget endpoint := Fibre.ofEndpoint budget within atLeastTwo) :
    (budget.trace within atLeastTwo left right ordered source make).parameterEdges =
      ClearSheetContinuation.Subdivision.dyadicEdges (budget.depth left right) left right :=
  (Trace.parameterEdges_eq _).trans
    ((congrArg (ClearSheetContinuation.Subdivision.parameterEdgesFrom left)
      (budget.trace_targets within atLeastTwo left right ordered source make)).trans
      (ClearSheetContinuation.Subdivision.parameterEdgesFrom_dyadicTargets _ left right))

/-- Geometric refinement is the complete dyadic segment word at the retained trace depth plus extra.

The selected depth is read from the actual stored continuation-node count.
Every original edge keeps its complete descendant word in the same order;
no frame, continuation or numerical subdivision search is repeated.
-/
theorem trace_refinedEdges (budget : Budget segment degree) (within : segment.WithinAmbient)
    (atLeastTwo : 2 ≤ degree.value) (left right : ClearSheetContinuation.Subdivision.Endpoint)
    (ordered : left.parameter ≤ right.parameter) (source : Fibre budget left) (extra : Nat)
    (make : ∀ endpoint, Fibre budget endpoint := Fibre.ofEndpoint budget within atLeastTwo) :
    (budget.trace within atLeastTwo left right ordered source make).refinedEdges extra =
      segment.dyadicEdges ((budget.trace within atLeastTwo left right ordered source make).binaryDepth + extra)
        left right := by
  have grouped := (congrArg (fun edges : List ClearSheetContinuation.Subdivision.ParameterEdge =>
      edges.flatMap fun edge => segment.dyadicEdges extra edge.left edge.right)
    (budget.trace_parameterEdges within atLeastTwo left right ordered source make)).trans
    (segment.dyadicEdges_add (budget.depth left right) extra left right).symm
  have retained := congrArg (fun depth : Nat => segment.dyadicEdges (depth + extra) left right)
    (budget.trace_binaryDepth within atLeastTwo left right ordered source make)
  exact grouped.trans retained.symm

end Purelib.RootIsolation.Power.Frame.Preparation.Segment.Budget
