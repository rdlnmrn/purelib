module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget
public import Purelib.RootIsolation.Power.Frame.Preparation.Segment
public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
public import Purelib.Riemann.Branches.ClearSheetContinuation
import Init.Data.Nat.Log2
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Nat.BitWidth

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.RootIsolation.Power.Frame.Preparation

/-!
# Finite power-frame traces along clear segments

Dyadic subdivision pays the common prepared-root clearance on every actual
polynomial image subedge. Each sampled fibre is materialized once, and the
consecutive local transports share those same retained prepared frames.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Segment

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Approximation.Rational
open Purelib.Riemann.Branches

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {start finish : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
  {segment : Geometry.ClearPath.ClearSegment polynomial baseAmbient start finish}

namespace Budget

open Purelib.RootIsolation.Power.Frame.Preparation.Budget

/-- The original bounded-radicand fibre at this polynomial segment's exact sampled parameter. -/
abbrev Fibre (budget : Budget segment degree)
    (endpoint : ClearSheetContinuation.Subdivision.Endpoint) : Type 1 :=
  Preparation.Budget.Fibre budget
    (fun parameter => polynomial.eval (segment.pointAt parameter))
    (fun parameter inside => segment.clearanceBound_le_eval_normSq
      (segment.pointAt_onCertifiedLine parameter inside)) endpoint

namespace Fibre

variable {budget : Budget segment degree} {endpoint : ClearSheetContinuation.Subdivision.Endpoint}

/-- Prepare the supplied same original sample frame using the common segment caches. -/
@[expose] def ofOriginal (budget : Budget segment degree) (within : segment.WithinAmbient)
    (atLeastTwo : 2 ≤ degree.value) (endpoint : ClearSheetContinuation.Subdivision.Endpoint)
    (original : Frame.Realization (polynomial.eval (segment.pointAt endpoint.parameter)) degree) :
    Fibre budget endpoint :=
  FibreAt.ofOriginal budget (polynomial.eval (segment.pointAt endpoint.parameter))
    (segment.clearanceBound_le_eval_normSq (segment.pointAt_onCertifiedLine endpoint.parameter endpoint.inside))
    (budget.parameter_upper within endpoint.parameter endpoint.inside) original atLeastTwo

/-- Preparing a supplied sample frame retains that same original frame and its indices. -/
theorem ofOriginal_original (budget : Budget segment degree) (within : segment.WithinAmbient)
    (atLeastTwo : 2 ≤ degree.value) (endpoint : ClearSheetContinuation.Subdivision.Endpoint)
    (original : Frame.Realization (polynomial.eval (segment.pointAt endpoint.parameter)) degree) :
    (ofOriginal budget within atLeastTwo endpoint original).original = original := rfl

/-- Materialize one complete original sample frame and its prepared root bank using the common segment caches. -/
def ofEndpoint (budget : Budget segment degree) (within : segment.WithinAmbient)
    (atLeastTwo : 2 ≤ degree.value) (endpoint : ClearSheetContinuation.Subdivision.Endpoint) : Fibre budget endpoint :=
  Preparation.Budget.Fibre.ofEndpoint budget
    (fun parameter => polynomial.eval (segment.pointAt parameter))
    (fun parameter inside => segment.clearanceBound_le_eval_normSq
      (segment.pointAt_onCertifiedLine parameter inside))
    (budget.parameter_upper within) atLeastTwo endpoint

end Fibre

/-- The common movement allowance specialized to the original polynomial image subinterval. -/
abbrev ImageSmall (budget : Budget segment degree)
    (left right : ClearSheetContinuation.Subdivision.Endpoint) : Prop :=
  Preparation.Budget.ImageSmall budget (fun parameter => polynomial.eval (segment.pointAt parameter)) left right

/-- An ordered subedge's shared variation ceiling pays its entire actual polynomial image. -/
theorem imageSmall_of_variation (budget : Budget segment degree) (within : segment.WithinAmbient)
    (left right : ClearSheetContinuation.Subdivision.Endpoint)
    (small : ClearSheetContinuation.variationBound segment left.parameter right.parameter < budget.bound) :
    ImageSmall budget left right := by
  intro parameter leftParameter parameterRight
  exact (ClearSheetContinuation.evaluation_variation_le segment within left.parameter parameter left.inside
    ⟨left.inside.1.trans leftParameter, parameterRight.trans right.inside.2⟩).trans_lt
      ((ClearSheetContinuation.variationBound_le_of_between segment leftParameter parameterRight).trans_lt small)

/-- The same original finite trace specialized to actual polynomial segment radicands. -/
abbrev Trace (budget : Budget segment degree)
    (endpoint : ClearSheetContinuation.Subdivision.Endpoint) (fibre : Fibre budget endpoint) : Type 1 :=
  Preparation.Budget.Trace budget
    (fun parameter => polynomial.eval (segment.pointAt parameter))
    (fun parameter inside => segment.clearanceBound_le_eval_normSq
      (segment.pointAt_onCertifiedLine parameter inside)) endpoint fibre

/-- The original ordered polynomial variation bounds pay the same actual whole-image ceilings. -/
private theorem targetsBounded_of_variation (within : segment.WithinAmbient)
    (ceiling : Fraction.Rational) (first : ClearSheetContinuation.Subdivision.Endpoint)
    (targets : List ClearSheetContinuation.Subdivision.Endpoint)
    (bounded : ClearSheetContinuation.Subdivision.EdgeVariationBound segment ceiling first targets) :
    Preparation.Budget.TargetsBounded
      (fun parameter => polynomial.eval (segment.pointAt parameter)) ceiling first targets := by
  induction targets generalizing first with
  | nil => trivial
  | cons next remaining ih =>
      refine ⟨bounded.1, ?_, ih next bounded.2.2⟩
      intro parameter firstTime timeNext
      have inside : 0 ≤ parameter ∧ parameter ≤ 1 :=
        ⟨first.inside.1.trans firstTime, timeNext.trans next.inside.2⟩
      exact (ClearSheetContinuation.evaluation_variation_le
        segment within first.parameter parameter first.inside inside).trans
          ((ClearSheetContinuation.variationBound_le_of_between segment firstTime timeNext).trans bounded.2.1)

/-- Choose a finite dyadic subdivision depth from the actual segment variation and retained common clearance. -/
@[expose] def depth (budget : Budget segment degree)
    (left right : ClearSheetContinuation.Subdivision.Endpoint) : Nat :=
  Geometric.Search.firstQuarterBelow
    (ClearSheetContinuation.variationBound segment left.parameter right.parameter) 0 budget.bound

/-- The computed subdivision depth pays the same retained common clearance. -/
theorem depth_small (budget : Budget segment degree) (left right : ClearSheetContinuation.Subdivision.Endpoint) :
    quarterRadius
      (ClearSheetContinuation.variationBound segment left.parameter right.parameter)
      (budget.depth left right) < budget.bound :=
  Geometric.Search.firstQuarterBelow_accurate _ (ClearSheetContinuation.variationBound_nonneg segment _ _)
    0 budget.bound budget.bound_positive

/-- Construct a complete finite power-frame trace between ordered parameters of the original clear segment.

The selected target word is retained once. Its original total maker
materializes each target fibre before the shared move fold begins.
-/
def trace (budget : Budget segment degree) (within : segment.WithinAmbient) (atLeastTwo : 2 ≤ degree.value)
    (left right : ClearSheetContinuation.Subdivision.Endpoint) (ordered : left.parameter ≤ right.parameter)
    (source : Fibre budget left)
    (make : ∀ endpoint, Fibre budget endpoint := Fibre.ofEndpoint budget within atLeastTwo) :
    Trace budget left source :=
  let depth := budget.depth left right
  let ceiling := quarterRadius
    (ClearSheetContinuation.variationBound segment left.parameter right.parameter) depth
  let targets := ClearSheetContinuation.Subdivision.dyadicTargets depth left right
  let entries := Budget.Trace.TargetFibres.ofFn budget
    (fun parameter => polynomial.eval (segment.pointAt parameter))
    (fun parameter inside => segment.clearanceBound_le_eval_normSq
      (segment.pointAt_onCertifiedLine parameter inside)) targets make
  Budget.Trace.ofTargets budget
    (fun parameter => polynomial.eval (segment.pointAt parameter))
    (fun parameter inside => segment.clearanceBound_le_eval_normSq
      (segment.pointAt_onCertifiedLine parameter inside)) atLeastTwo ceiling (budget.depth_small left right)
        left source targets entries
    (targetsBounded_of_variation within ceiling left _
      (ClearSheetContinuation.Subdivision.dyadicTargets_edgeVariationBound segment depth left right ordered))

/-- The automatically chosen finite trace reaches the same original requested right endpoint. -/
theorem trace_endpoint (budget : Budget segment degree) (within : segment.WithinAmbient)
    (atLeastTwo : 2 ≤ degree.value) (left right : ClearSheetContinuation.Subdivision.Endpoint)
    (ordered : left.parameter ≤ right.parameter) (source : Fibre budget left)
    (make : ∀ endpoint, Fibre budget endpoint := Fibre.ofEndpoint budget within atLeastTwo) :
    (budget.trace within atLeastTwo left right ordered source make).endpoint = right :=
  (Budget.Trace.ofTargets_endpoint budget
    (fun parameter => polynomial.eval (segment.pointAt parameter))
    (fun parameter inside => segment.clearanceBound_le_eval_normSq
      (segment.pointAt_onCertifiedLine parameter inside)) atLeastTwo _ (budget.depth_small left right)
        left source _ _
      (targetsBounded_of_variation within _ left _
        (ClearSheetContinuation.Subdivision.dyadicTargets_edgeVariationBound
          segment (budget.depth left right) left right ordered))).trans
    (ClearSheetContinuation.Subdivision.dyadicTargets_finalTarget _ left right)

/-- The automatic trace retains the chosen dyadic sample list and all original parameter values. -/
theorem trace_targets (budget : Budget segment degree) (within : segment.WithinAmbient)
    (atLeastTwo : 2 ≤ degree.value) (left right : ClearSheetContinuation.Subdivision.Endpoint)
    (ordered : left.parameter ≤ right.parameter) (source : Fibre budget left)
    (make : ∀ endpoint, Fibre budget endpoint := Fibre.ofEndpoint budget within atLeastTwo) :
    (budget.trace within atLeastTwo left right ordered source make).targets =
      ClearSheetContinuation.Subdivision.dyadicTargets (budget.depth left right) left right :=
  Budget.Trace.ofTargets_targets budget
    (fun parameter => polynomial.eval (segment.pointAt parameter))
    (fun parameter inside => segment.clearanceBound_le_eval_normSq
      (segment.pointAt_onCertifiedLine parameter inside)) atLeastTwo _ (budget.depth_small left right)
        left source _ _
      (targetsBounded_of_variation within _ left _
        (ClearSheetContinuation.Subdivision.dyadicTargets_edgeVariationBound
          segment (budget.depth left right) left right ordered))

/-- The automatically constructed trace has exactly two to the selected depth actual continuation nodes. -/
theorem trace_length (budget : Budget segment degree) (within : segment.WithinAmbient)
    (atLeastTwo : 2 ≤ degree.value) (left right : ClearSheetContinuation.Subdivision.Endpoint)
    (ordered : left.parameter ≤ right.parameter) (source : Fibre budget left)
    (make : ∀ endpoint, Fibre budget endpoint := Fibre.ofEndpoint budget within atLeastTwo) :
    (budget.trace within atLeastTwo left right ordered source make).length = 2 ^ budget.depth left right :=
  (Budget.Trace.length_eq_targets_length _).trans
    ((congrArg List.length (budget.trace_targets within atLeastTwo left right ordered source make)).trans
      (ClearSheetContinuation.Subdivision.dyadicTargets_length _ left right))

/-- Reading the automatic trace's binary length recovers its original selected depth without another search. -/
theorem trace_binaryDepth (budget : Budget segment degree) (within : segment.WithinAmbient)
    (atLeastTwo : 2 ≤ degree.value) (left right : ClearSheetContinuation.Subdivision.Endpoint)
    (ordered : left.parameter ≤ right.parameter) (source : Fibre budget left)
    (make : ∀ endpoint, Fibre budget endpoint := Fibre.ofEndpoint budget within atLeastTwo) :
    (budget.trace within atLeastTwo left right ordered source make).binaryDepth = budget.depth left right :=
  (congrArg Nat.log2 (budget.trace_length within atLeastTwo left right ordered source make)).trans
    (Nat.BitWidth.log2_two_pow _)

/-- The automatic dyadic trace retains the builder's exact original requested terminal fibre. -/
theorem trace_terminal (budget : Budget segment degree) (within : segment.WithinAmbient)
    (atLeastTwo : 2 ≤ degree.value) (left right : ClearSheetContinuation.Subdivision.Endpoint)
    (ordered : left.parameter ≤ right.parameter) (source : Fibre budget left)
    (make : ∀ endpoint, Fibre budget endpoint := Fibre.ofEndpoint budget within atLeastTwo) :
    (budget.trace within atLeastTwo left right ordered source make).fibreAt right
      (budget.trace_endpoint within atLeastTwo left right ordered source make) = make right := by
  have nonempty : ClearSheetContinuation.Subdivision.dyadicTargets (budget.depth left right) left right ≠ [] := by
    intro empty
    have length := ClearSheetContinuation.Subdivision.dyadicTargets_length (budget.depth left right) left right
    rewrite [empty] at length
    exact (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2))).symm length
  let targets := ClearSheetContinuation.Subdivision.dyadicTargets (budget.depth left right) left right
  let entries := Budget.Trace.TargetFibres.ofFn budget
    (fun parameter => polynomial.eval (segment.pointAt parameter))
    (fun parameter inside => segment.clearanceBound_le_eval_normSq
      (segment.pointAt_onCertifiedLine parameter inside)) targets make
  have terminal := (Budget.Trace.ofTargets_terminal budget
    (fun parameter => polynomial.eval (segment.pointAt parameter))
    (fun parameter inside => segment.clearanceBound_le_eval_normSq
      (segment.pointAt_onCertifiedLine parameter inside)) atLeastTwo _ (budget.depth_small left right)
    left source targets entries (targetsBounded_of_variation within _ left _
      (ClearSheetContinuation.Subdivision.dyadicTargets_edgeVariationBound
        segment (budget.depth left right) left right ordered))).trans
          (Budget.Trace.TargetFibres.final_ofFn budget
            (fun parameter => polynomial.eval (segment.pointAt parameter))
            (fun parameter inside => segment.clearanceBound_le_eval_normSq
              (segment.pointAt_onCertifiedLine parameter inside)) left source targets make nonempty)
  have endpoint := ClearSheetContinuation.Subdivision.dyadicTargets_finalTarget (budget.depth left right) left right
  exact Budget.Trace.fibreAt_eq_of_endpoint _ make _ right _ endpoint terminal

end Budget

end Purelib.RootIsolation.Power.Frame.Preparation.Segment
