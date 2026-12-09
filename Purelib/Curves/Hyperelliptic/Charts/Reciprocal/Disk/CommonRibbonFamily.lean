module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Nat.Order
import Purelib.Data.List.Membership
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Approximation.Rational.Budget.Aggregate
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.Gaussian.Norm.Sum.Bounds
import Purelib.Data.List.Map
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ArcSamples
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.PairedRibbon
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.SheetAlignment
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCommonCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalPrimitives
import Purelib.Riemann.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Riemann.Integration.PreparedEdgeRecasting
import Purelib.Riemann.Integration.PreparedSubdivisionModelCore
import Purelib.Riemann.Normalization.InverseRootPolynomial
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonRibbon
import Init.Data.List.Lemmas
import Init.Prelude
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Tactic.Ring

public section

open Purelib
open Purelib.Approximation.Rational.Budget
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.PairedRibbon
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.SheetAlignment
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalPrimitives
open Purelib.Data.List
open Purelib.Riemann.Normalization

/-! One finite request for all paired ribbons on a retained common cover.
The aggregate keeps the endpoint sum explicit; it is not an area-smallness
claim for the source path before those offsets have been accounted for. -/
namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonRibbonFamily
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Riemann.Normalization.InverseRootPolynomial (Coordinate Gaussian)
open Purelib.Riemann.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Riemann.Integration.PreparedEdgeRecasting (recastCenteredEdge)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalPrimitives (SourcePrimitive CellPrimitive)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover (Cover)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCommonCover (CommonInterval CommonCover)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ArcSamples (Data Sample)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.SheetAlignment (RegularAlignment)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.PairedRibbon (PairedRibbonRequest)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonRibbon (evaluateCommon)
open Purelib.Riemann.Branches.UniformPrimitiveSheetCompatibility (PreparedPatch)
open _root_.Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
variable {genus count otherCount : Nat} {curve : HyperellipticCurve genus}
  {differential other : Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {parent : CenteredEdge curve differential} {patch :
    PreparedPatch parent}
  {otherPatch : PreparedPatch
    (recastCenteredEdge other parent)}
  {data : UniformReciprocalModels.Data patch count} {otherData :
    UniformReciprocalModels.Data otherPatch otherCount}
  {firstCover : Cover data} {secondCover :
    Cover otherData}
  {regular : RegularBounds.Data cap}

set_option genInjectivity false in
/-- One original common interval with its two retained cell comparisons and paid paired ribbon request. -/
structure CommonRibbonPlan (regular : RegularBounds.Data cap)
    (firstCover : Cover data) (secondCover : Cover otherData) (allowance :
      Coordinate) (minimum : Nat) where
  /-- The actual original interval of the retained common cover. -/ interval :
    CommonInterval firstCover secondCover
  /-- The retained first cell comparison or sample on this exact original common interval. -/ first : Data
    regular interval.first.cell
  /-- The retained second cell comparison or sample on this exact original common interval. -/ second : Data
    regular interval.second.cell
  /-- The paid paired ribbon request indexed by these original cell comparisons. -/ request :
    PairedRibbonRequest first second allowance minimum

constructive_injectivity CommonRibbonPlan

namespace CommonRibbonPlan
variable {allowance : Coordinate} {minimum : Nat}

/-- Cache the original common interval plans and their paid shared-stage request using the actual finite cover count. -/
@[expose] def build (regular : RegularBounds.Data cap) (interval : CommonInterval
  firstCover secondCover)
    (allowance : Coordinate) (positive : 0 < allowance) (minimum : Nat) :
    CommonRibbonPlan regular firstCover secondCover
      allowance minimum :=
  let first := Data.build regular interval.first.cell
  let second := Data.build regular interval.second.cell
  ⟨interval, first, second, PairedRibbonRequest.build first second allowance positive minimum⟩

/-- Compute a stage above all original retained interval requests, preserving the supplied minimum on an empty list. -/
@[expose] def maximumIndex : List (CommonRibbonPlan
  regular firstCover secondCover allowance minimum) → Nat
  | [] => minimum
  | head :: tail => max head.request.index
    (maximumIndex tail)

/-- Every original retained interval request is bounded by the computed common maximum stage. -/
theorem index_le {plans : List (CommonRibbonPlan regular
  firstCover secondCover allowance minimum)}
    {plan : CommonRibbonPlan regular firstCover
      secondCover allowance minimum} (member : plan ∈ plans) :
    plan.request.index ≤ maximumIndex
      plans := by
  induction plans with
  | nil => exact False.elim (List.not_mem_nil member)
  | cons head tail ih =>
      rcases Data.List.Membership.mem_cons.mp member with same | member
      · subst plan; exact Data.Nat.Order.le_max_left ..
      · exact (ih member).trans (Data.Nat.Order.le_max_right ..)

end CommonRibbonPlan

set_option genInjectivity false in
/-- One cached stage request for the complete original common reciprocal cover.

The retained per-interval budget pays both finite sum factors, and the exact interval readback ties every plan to the
original cover. -/
structure CommonRibbonRequest (regular : RegularBounds.Data cap)
    (common : CommonCover firstCover secondCover) (target :
      Coordinate) (minimum : Nat) where
  /-- The cached number of original common-cover intervals. -/ count : Nat
  /-- The cached count equals the original common interval-list length. -/ count_eq : count = common.intervals.length
  /-- The cached per-interval allowance paying the original full-cover target. -/ allowance :
    Coordinate
  /-- The allowance is the original aggregate budget for this exact interval count. -/ allowance_eq : allowance =
    Aggregate.perTerm target count
  /-- The retained per-interval allowance is strictly positive. -/ positive : 0 < allowance
  /-- Both original finite sum factors are paid by the retained allowance. -/ paid : (count :
    Coordinate) * ((count : Coordinate) * allowance) < target
  /-- The cached paired ribbon plans for every original common interval. -/ plans : List
    (CommonRibbonPlan regular firstCover secondCover
    allowance minimum)
  /-- The retained plans enumerate exactly the original common-cover intervals in order. -/ intervals_eq : plans.map
    CommonRibbonPlan.interval = common.intervals
  /-- The cached common polynomial stage for the original complete interval bank. -/ index : Nat
  /-- The common stage is exactly the maximum of the original retained interval requests. -/ index_eq : index =
    CommonRibbonPlan.maximumIndex plans

constructive_injectivity CommonRibbonRequest

namespace CommonRibbonRequest
variable {common : CommonCover firstCover
  secondCover} {target : Coordinate} {minimum : Nat}

/-- Cache the original common interval plans and their paid shared-stage request using the actual finite cover count. -/
@[expose] def build (regular : RegularBounds.Data cap) (common : CommonCover firstCover
  secondCover)
    (target : Coordinate) (positive : 0 < target) (minimum : Nat) :
      CommonRibbonRequest regular common target minimum
      := by
  let count := common.intervals.length
  let allowance := Aggregate.perTerm target count
  have allowancePositive := Aggregate.perTerm_positive positive count
  let plans := common.intervals.map (fun interval =>
    CommonRibbonPlan.build regular interval allowance
    allowancePositive minimum)
  have intervals : plans.map CommonRibbonPlan.interval =
    common.intervals := by
    dsimp only [plans]
    generalize common.intervals = entries
    induction entries with
    | nil => rfl
    | cons head tail ih => exact congrArg (List.cons head) ih
  exact ⟨count, rfl, allowance, rfl, allowancePositive, Aggregate.count_mul_perTerm_lt positive count,
    plans, intervals, CommonRibbonPlan.maximumIndex
      plans, rfl⟩

variable {stage depth : Nat} {box otherBox : Geometry.Rational.Box}
  {sample : Primitives.Sample cap differential stage box}
  {otherSample : Primitives.Sample cap other stage otherBox}
  {source : SourcePrimitive data stage}
    {otherSource : SourcePrimitive otherData
    stage}
  {request : CommonRibbonRequest regular common
    target minimum}

set_option genInjectivity false in
/-- Each entry retains its actual samples, signs and ribbon certificate. -/
structure Entry (request : CommonRibbonRequest regular
  common target minimum)
    (sample : Primitives.Sample cap differential stage box)
    (otherSample : Primitives.Sample cap other stage otherBox)
    (source : SourcePrimitive data stage) (otherSource :
      SourcePrimitive otherData stage) (depth : Nat) where
  /-- The original retained common-interval plan for this evaluated entry. -/ plan :
    CommonRibbonPlan regular firstCover secondCover
    request.allowance minimum
  /-- The retained first cell comparison or sample on this exact original common interval. -/ first : Sample
    plan.first sample
  /-- The retained second cell comparison or sample on this exact original common interval. -/ second :
    Sample plan.second otherSample
  /-- The retained sheet alignment of the actual first cap sample. -/ left : RegularAlignment first
  /-- The retained sheet alignment of the actual second cap sample. -/ right : RegularAlignment second
  /-- The cached paired ribbon certificate for these exact original samples and interval. -/ evaluated :
    PairedRibbonRequest.Evaluation plan.request source otherSource left right
    plan.interval.edge.left.parameter plan.interval.edge.right.parameter depth

constructive_injectivity Entry

/-- Evaluate one original interval's paired cap samples and retained sheet signs, caching its actual ribbon certificate.
-/
@[expose] def evaluateEntry (request :
  CommonRibbonRequest regular common target minimum)
    (sample : Primitives.Sample cap differential stage box)
    (otherSample : Primitives.Sample cap other stage otherBox)
    (source : SourcePrimitive data stage) (otherSource :
      SourcePrimitive otherData stage)
    (chart : HyperellipticReciprocal.originOrder curve = 0) (depth : Nat)
    (plan : CommonRibbonPlan regular firstCover
      secondCover request.allowance minimum)
    (later : plan.request.index ≤ stage) :
      Entry request sample
      otherSample source otherSource depth :=
  let first := Sample.ofPrimitive plan.first sample (CellPrimitive.build plan.interval.first.cell stage) rfl
  let second := Sample.ofPrimitive plan.second otherSample (CellPrimitive.build plan.interval.second.cell
    stage) rfl
  let left := RegularAlignment.build first chart
  let right := RegularAlignment.build second chart
  ⟨plan, first, second, left, right, evaluateCommon plan.interval plan.request source otherSource left
    right later depth⟩

/-- Evaluate each original retained interval plan at the supplied common stage and finite spatial depth. -/
@[expose] def evaluateEntries (request :
  CommonRibbonRequest regular common target minimum)
    (sample : Primitives.Sample cap differential stage box)
    (otherSample : Primitives.Sample cap other stage otherBox)
    (source : SourcePrimitive data stage) (otherSource :
      SourcePrimitive otherData stage)
    (chart : HyperellipticReciprocal.originOrder curve = 0) (depth : Nat) :
    (plans : List (CommonRibbonPlan regular firstCover
      secondCover request.allowance minimum)) →
    (∀ plan ∈ plans, plan.request.index ≤ stage) → List
      (Entry request sample
      otherSample source otherSource depth)
  | [], _ => []
  | plan :: tail, later =>
      evaluateEntry request sample
        otherSample source otherSource chart depth plan (later plan List.mem_cons_self) ::
        evaluateEntries
          request sample otherSample source otherSource chart depth tail
          (fun plan member => later plan (List.mem_cons_of_mem _ member))

/-- The evaluated original entry bank reads back exactly its retained plan list. -/
theorem evaluateEntries_plans (request :
  CommonRibbonRequest regular common target minimum)
    (sample : Primitives.Sample cap differential stage box)
    (otherSample : Primitives.Sample cap other stage otherBox)
    (source : SourcePrimitive data stage) (otherSource :
      SourcePrimitive otherData stage)
    (chart : HyperellipticReciprocal.originOrder curve = 0) (depth : Nat)
    (plans : List (CommonRibbonPlan regular firstCover
      secondCover request.allowance minimum))
    (later : ∀ plan ∈ plans, plan.request.index ≤ stage) :
    (evaluateEntries request sample
      otherSample source otherSource chart depth plans later).map
      Entry.plan = plans := by
  induction plans with
  | nil => rfl
  | cons head tail ih => exact congrArg (List.cons head) (ih _)

set_option genInjectivity false in
/-- Plan-readback, area-sum and remainder accuracy laws for a common-ribbon evaluation. -/
structure EvaluationLaws (request : CommonRibbonRequest regular common target minimum)
    (sample : Primitives.Sample cap differential stage box)
    (otherSample : Primitives.Sample cap other stage otherBox)
    (source : SourcePrimitive data stage) (otherSource : SourcePrimitive otherData stage)
    (depth : Nat)
    (entries : List (Entry request sample otherSample source otherSource depth))
    (sourceArea capArea endpoint remainder : Gaussian) : Prop where
  /-- The evaluated entries read back exactly the original request's plan list. -/
  plans_eq : entries.map Entry.plan = request.plans
  /-- The source area is exactly the sum of the retained original entry source areas. -/
  sourceArea_eq : sourceArea = gaussianSum (entries.map (fun entry => entry.evaluated.sourceArea))
  /-- The cap area is exactly the sum of the retained original entry cap areas. -/
  capArea_eq : capArea = gaussianSum (entries.map (fun entry => entry.evaluated.capArea))
  /-- The endpoint correction is exactly the sum of the retained original entry endpoint terms. -/
  endpoint_eq : endpoint = gaussianSum (entries.map (fun entry => entry.evaluated.endpoint))
  /-- The retained remainder is exactly source area minus cap area minus the original endpoint sum. -/
  remainder_eq : remainder = sourceArea - capArea - endpoint
  /-- The actual retained full-cover remainder satisfies the original requested target. -/
  accurate : normSq remainder < target

set_option genInjectivity false in
/-- Cached complete source and cap areas with the original open endpoint correction sum.

Every entry retains its actual samples and signs, and the summed remainder is certified against the shared requested
target. -/
structure Evaluation (request : CommonRibbonRequest
  regular common target minimum)
    (sample : Primitives.Sample cap differential stage box)
    (otherSample : Primitives.Sample cap other stage otherBox)
    (source : SourcePrimitive data stage) (otherSource :
      SourcePrimitive otherData stage) (depth : Nat) where
  /-- The actual original evaluated ribbon entries in retained cover order. -/
  entries : List (Entry request sample otherSample source otherSource depth)
  /-- The cached sum of original paired source interval areas. -/
  sourceArea : Gaussian
  /-- The cached sum of original retained cap interval areas. -/
  capArea : Gaussian
  /-- The cached sum of actual original open endpoint corrections. -/
  endpoint : Gaussian
  /-- The cached original source-minus-cap area after all endpoint corrections. -/
  remainder : Gaussian
  /-- Plan-readback, area-sum and remainder accuracy laws for the evaluation. -/
  laws : EvaluationLaws request sample otherSample source otherSource depth entries
    sourceArea capArea endpoint remainder

constructive_injectivity Evaluation

namespace Evaluation

/-- The evaluated entries read back exactly the original request's plan list. -/
theorem plans_eq (evaluated : Evaluation request sample otherSample source otherSource depth) :
    evaluated.entries.map Entry.plan = request.plans :=
  evaluated.laws.plans_eq

/-- The source area is exactly the sum of the retained original entry source areas. -/
theorem sourceArea_eq (evaluated : Evaluation request sample otherSample source otherSource depth) :
    evaluated.sourceArea =
      gaussianSum (evaluated.entries.map (fun entry => entry.evaluated.sourceArea)) :=
  evaluated.laws.sourceArea_eq

/-- The cap area is exactly the sum of the retained original entry cap areas. -/
theorem capArea_eq (evaluated : Evaluation request sample otherSample source otherSource depth) :
    evaluated.capArea =
      gaussianSum (evaluated.entries.map (fun entry => entry.evaluated.capArea)) :=
  evaluated.laws.capArea_eq

/-- The endpoint correction is exactly the sum of the retained original entry endpoint terms. -/
theorem endpoint_eq (evaluated : Evaluation request sample otherSample source otherSource depth) :
    evaluated.endpoint =
      gaussianSum (evaluated.entries.map (fun entry => entry.evaluated.endpoint)) :=
  evaluated.laws.endpoint_eq

/-- The retained remainder is exactly source area minus cap area minus the original endpoint sum. -/
theorem remainder_eq (evaluated : Evaluation request sample otherSample source otherSource depth) :
    evaluated.remainder = evaluated.sourceArea - evaluated.capArea - evaluated.endpoint :=
  evaluated.laws.remainder_eq

/-- The actual retained full-cover remainder satisfies the original requested target. -/
theorem accurate (evaluated : Evaluation request sample otherSample source otherSource depth) :
    normSq evaluated.remainder < target :=
  evaluated.laws.accurate

end Evaluation

/-- Fold the original cached ribbon entries once, preserving their endpoint corrections and paying the actual
finite-count budget. -/
@[expose] def ofEntries (request : CommonRibbonRequest
  regular common target minimum)
    (entries : List (Entry request
      sample otherSample source otherSource depth))
    (plans : entries.map Entry.plan =
      request.plans) : Evaluation
      request sample otherSample source otherSource depth := by
  let sourceArea := gaussianSum (entries.map (fun entry =>
    entry.evaluated.sourceArea))
  let capArea := gaussianSum (entries.map (fun entry => entry.evaluated.capArea))
  let endpoint := gaussianSum (entries.map (fun entry => entry.evaluated.endpoint))
  let remainder := gaussianSum (entries.map (fun entry => entry.evaluated.remainder))
  have identity : remainder = sourceArea - capArea - endpoint := by
    change gaussianSum (entries.map (fun entry => entry.evaluated.remainder)) =
      gaussianSum (entries.map (fun entry => entry.evaluated.sourceArea)) -
      gaussianSum (entries.map (fun entry => entry.evaluated.capArea)) -
      gaussianSum (entries.map (fun entry => entry.evaluated.endpoint))
    clear plans sourceArea capArea endpoint remainder
    induction entries with
    | nil => change (0 : Gaussian) = 0 - 0 - 0; ring1
    | cons head tail ih =>
        change head.evaluated.remainder + _ = (_ + _) - (_ + _) - (_ + _)
        rw [head.evaluated.remainder_eq, ih]
        ring1
  have bound := Data.Gaussian.Norm.Sum.Bounds.normSq_sum_le
    (entries.map (fun entry => entry.evaluated.remainder)) request.allowance (by
      intro value member
      obtain ⟨entry, _, rfl⟩ := Map.mem_map.mp member
      exact entry.evaluated.accurate.le)
  have length : entries.length = request.count := by
    have first := congrArg List.length plans
    have second := congrArg List.length request.intervals_eq
    rw [Map.length_map] at first second
    exact (first.trans second).trans request.count_eq.symm
  rw [Map.length_map, length] at bound
  exact
    { entries
      sourceArea
      capArea
      endpoint
      remainder
      laws := by
        exact
          { plans_eq := plans
            sourceArea_eq := rfl
            capArea_eq := rfl
            endpoint_eq := rfl
            remainder_eq := identity
            accurate := bound.trans_lt request.paid } }

/-- A shared late stage evaluates every requested interval at any spatial depth. The source polynomials are shared
across the complete family. -/
@[expose] def evaluate (request : CommonRibbonRequest
  regular common target minimum)
    (sample : Primitives.Sample cap differential stage box)
    (otherSample : Primitives.Sample cap other stage otherBox)
    (source : SourcePrimitive data stage) (otherSource :
      SourcePrimitive otherData stage)
    (chart : HyperellipticReciprocal.originOrder curve = 0) (later : request.index ≤ stage) (depth : Nat) :
    Evaluation request sample
      otherSample source otherSource depth := by
  have allLater (plan) (member : plan ∈ request.plans) : plan.request.index ≤ stage :=
    (CommonRibbonPlan.index_le member).trans
      (request.index_eq ▸ later)
  exact ofEntries request
    (evaluateEntries request sample
    otherSample source otherSource chart depth request.plans allLater)
    (evaluateEntries_plans request
      sample otherSample source otherSource chart depth request.plans allLater)

end CommonRibbonRequest
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonRibbonFamily
