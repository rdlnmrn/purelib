module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Nat.Order
import Purelib.Data.List.Membership
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonRibbonFamily
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonSignChain
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularComparison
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
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonBlockArea
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Nat.Basic
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonIncrementArea
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPrimitiveRibbon
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Integration.Path.PairedIncrementArea
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonRibbonFamily.CommonRibbonRequest

open Purelib.Approximation.Rational.Geometric

open Purelib.Data.Rat.Fraction.Order

public section

open Purelib.Data.Rat

open Purelib.Approximation
open Purelib.Curves
open Purelib.Data
open Purelib.Geometry
open Purelib.Riemann

/-! A computed model stage pays the uncorrected whole-parent area error.
All constants depend on the retained cover, not on final spatial depth. -/
namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonAreaRequest

open Purelib.Data.Rat.Fraction.Compatibility

variable {genus count otherCount : Nat} {curve : Basic.HyperellipticCurve genus} {differential other :
  Differentials.Basic.Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {parent : Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential} {patch :
    Branches.UniformPrimitiveSheetCompatibility.PreparedPatch parent}
  {otherPatch : Branches.UniformPrimitiveSheetCompatibility.PreparedPatch
    (Integration.PreparedEdgeRecasting.recastCenteredEdge other parent)}
  {data : UniformReciprocalModels.Data patch count} {otherData :
    UniformReciprocalModels.Data otherPatch otherCount}
  {firstCover : UniformReciprocalCover.Cover data} {secondCover :
    UniformReciprocalCover.Cover otherData}
  {regular : RegularBounds.Data cap} {common :
    UniformReciprocalCommonCover.CommonCover firstCover secondCover}
  {target : Normalization.InverseRootPolynomial.Coordinate} {minimum : Nat} {request :
    CommonRibbonFamily.CommonRibbonRequest regular common target minimum}

/-- Take the maximum of both original regular scales over the retained common ribbon plans. -/
@[expose] def regularMaximum {allowance : Normalization.InverseRootPolynomial.Coordinate} : List
  (CommonRibbonFamily.CommonRibbonPlan regular firstCover secondCover allowance
  minimum) → Normalization.InverseRootPolynomial.Coordinate
  | [] => 0
  | head :: tail => max (max (RegularComparison.Data.regularScale head.first)
    (RegularComparison.Data.regularScale head.second))
    (CommonAreaRequest.regularMaximum tail)

/-- The maximum retained regular scale is nonnegative. -/
private theorem regularMaximum_nonnegative {allowance : Normalization.InverseRootPolynomial.Coordinate}
    (plans : List (CommonRibbonFamily.CommonRibbonPlan regular firstCover
      secondCover allowance minimum)) : 0 ≤ regularMaximum plans
      := by
  induction plans with
  | nil => exact le_rfl
  | cons head tail ih => exact ih.trans (Basic.le_max_right ..)

/-- The original regular-scale maximum used by the area-request constructor is nonnegative. -/
theorem regularMaximum_nonnegative_for_build {allowance : Normalization.InverseRootPolynomial.Coordinate}
    (plans : List (CommonRibbonFamily.CommonRibbonPlan regular firstCover
      secondCover allowance minimum)) : 0 ≤ regularMaximum plans
      := by
  induction plans with
  | nil => exact le_rfl
  | cons head tail ih => exact ih.trans (Basic.le_max_right ..)

/-- Each retained ribbon plan's two original regular scales are below the common maximum. -/
private theorem regularMaximum_bounds {allowance : Normalization.InverseRootPolynomial.Coordinate}
    {plans : List (CommonRibbonFamily.CommonRibbonPlan regular firstCover
      secondCover allowance minimum)}
    {plan : CommonRibbonFamily.CommonRibbonPlan regular firstCover secondCover
      allowance minimum} (member : plan ∈ plans) :
    (RegularComparison.Data.regularScale plan.first) ≤
      regularMaximum plans ∧
      (RegularComparison.Data.regularScale plan.second) ≤
      regularMaximum plans := by
  induction plans with
  | nil => exact False.elim (List.not_mem_nil member)
  | cons head tail ih =>
      rcases Data.List.Membership.mem_cons.mp member with same | member
      · subst plan; exact ⟨(Basic.le_max_left ..).trans (Basic.le_max_left ..),
          (Basic.le_max_right ..).trans (Basic.le_max_left ..)⟩
      · exact ⟨(ih member).1.trans (Basic.le_max_right ..), (ih member).2.trans
          (Basic.le_max_right ..)⟩

set_option genInjectivity false in
/-- Cached regular and source scales, density, stage and geometric error for `AreaRequest`. -/
structure AreaRequestData where
  /-- The maximum regular scale of the original ribbon plans. -/
  regularScale : Normalization.InverseRootPolynomial.Coordinate
  /-- The maximum slope of the two original source models. -/
  sourceSlope : Normalization.InverseRootPolynomial.Coordinate
  /-- The cached common increment-density allowance. -/
  density : Normalization.InverseRootPolynomial.Coordinate
  /-- The cached count-weighted scale of the original whole-parent area bound. -/
  scale : Normalization.InverseRootPolynomial.Coordinate
  /-- The computed model stage paying the original area target. -/
  index : Nat
  /-- The cached geometric area allowance at the retained stage. -/
  error : Normalization.InverseRootPolynomial.Coordinate

set_option genInjectivity false in
/-- Count, regular-scale, source-slope, density and weighted-scale laws for `AreaRequest`. -/
structure AreaRequestScaleLaws (request : CommonRibbonFamily.CommonRibbonRequest regular
    common target minimum) (planCount : Nat) (payload : AreaRequestData) : Prop where
  /-- The cached count is exactly the original retained plan-list length. -/
  count_eq : planCount = request.plans.length
  /-- The cached regular scale equals the exact original plan maximum. -/
  regularScale_eq : payload.regularScale = regularMaximum request.plans
  /-- The retained regular scale is nonnegative. -/
  regularScale_nonnegative : 0 ≤ payload.regularScale
  /-- The cached slope is exactly the maximum of the original two source slopes. -/
  sourceSlope_eq : payload.sourceSlope = max data.sourceSlope otherData.sourceSlope
  /-- The retained common source slope is nonnegative. -/
  sourceSlope_nonnegative : 0 ≤ payload.sourceSlope
  /-- The density equals twice the sum of the retained source slope and regular scale. -/
  density_eq : payload.density = 2 * (payload.sourceSlope + payload.regularScale)
  /-- The retained increment-density allowance is nonnegative. -/
  density_nonnegative : 0 ≤ payload.density
  /-- The scale is the exact original quadratic-and-quartic count expression times the retained regular scale and
    density. -/
  scale_eq :
    payload.scale =
      32 * ((planCount : Normalization.InverseRootPolynomial.Coordinate) ^ 2 +
        (planCount : Normalization.InverseRootPolynomial.Coordinate) ^ 4) *
        payload.regularScale * payload.density

set_option genInjectivity false in
/-- Stage-selection, floor and geometric-error accuracy laws for `AreaRequest`. -/
structure AreaRequestStageLaws (request : CommonRibbonFamily.CommonRibbonRequest regular
    common target minimum) (payload : AreaRequestData) : Prop where
  /-- The retained whole-parent error scale is nonnegative. -/
  scale_nonnegative : 0 ≤ payload.scale
  /-- The stage is the original first-quarter-below search result above the request floor and stage two. -/
  index_eq : payload.index = Search.firstQuarterBelow payload.scale (max request.index 2) target
  /-- The retained area stage meets the original ribbon-request stage. -/
  original_le : request.index ≤ payload.index
  /-- The retained area stage is at least two. -/
  ready : 2 ≤ payload.index
  /-- The cached error is the quarter-radius of the retained scale at its actual stage. -/
  error_eq : payload.error = quarterRadius payload.scale payload.index
  /-- The retained geometric allowance is strictly below the original target. -/
  accurate : payload.error < target

set_option genInjectivity false in
/-- A computed stage paying the original whole-parent area error.

Cache the actual plan count, cover-dependent scales and geometric error with exact identities and strict payment. -/
structure AreaRequest (request : CommonRibbonFamily.CommonRibbonRequest regular
    common target minimum) where
  /-- The cached number of original common ribbon plans. -/
  count : Nat
  /-- The cached regular and source scales, density, stage and geometric error. -/
  payload : AreaRequestData
  /-- The count, regular-scale, source-slope, density and weighted-scale laws. -/
  scaleLaws : AreaRequestScaleLaws request count payload
  /-- The stage-selection, floor and geometric-error accuracy laws. -/
  stageLaws : AreaRequestStageLaws request payload

constructive_injectivity AreaRequest

namespace AreaRequest

/-- The maximum regular scale of the original ribbon plans. -/
abbrev regularScale (prepared : AreaRequest request) : Normalization.InverseRootPolynomial.Coordinate :=
  prepared.payload.regularScale

/-- The maximum slope of the two original source models. -/
abbrev sourceSlope (prepared : AreaRequest request) : Normalization.InverseRootPolynomial.Coordinate :=
  prepared.payload.sourceSlope

/-- The cached common increment-density allowance. -/
abbrev density (prepared : AreaRequest request) : Normalization.InverseRootPolynomial.Coordinate :=
  prepared.payload.density

/-- The cached count-weighted scale of the original whole-parent area bound. -/
abbrev scale (prepared : AreaRequest request) : Normalization.InverseRootPolynomial.Coordinate :=
  prepared.payload.scale

/-- The computed model stage paying the original area target. -/
abbrev index (prepared : AreaRequest request) : Nat :=
  prepared.payload.index

/-- The cached geometric area allowance at the retained stage. -/
abbrev error (prepared : AreaRequest request) : Normalization.InverseRootPolynomial.Coordinate :=
  prepared.payload.error

/-- The cached count is exactly the original retained plan-list length. -/
theorem count_eq (prepared : AreaRequest request) : prepared.count = request.plans.length :=
  prepared.scaleLaws.count_eq

/-- The cached regular scale equals the exact original plan maximum. -/
theorem regularScale_eq (prepared : AreaRequest request) :
    prepared.regularScale = regularMaximum request.plans :=
  prepared.scaleLaws.regularScale_eq

/-- The retained regular scale is nonnegative. -/
theorem regularScale_nonnegative (prepared : AreaRequest request) : 0 ≤ prepared.regularScale :=
  prepared.scaleLaws.regularScale_nonnegative

/-- The cached slope is exactly the maximum of the original two source slopes. -/
theorem sourceSlope_eq (prepared : AreaRequest request) :
    prepared.sourceSlope = max data.sourceSlope otherData.sourceSlope :=
  prepared.scaleLaws.sourceSlope_eq

/-- The retained common source slope is nonnegative. -/
theorem sourceSlope_nonnegative (prepared : AreaRequest request) : 0 ≤ prepared.sourceSlope :=
  prepared.scaleLaws.sourceSlope_nonnegative

/-- The density equals twice the sum of the retained source slope and regular scale. -/
theorem density_eq (prepared : AreaRequest request) :
    prepared.density = 2 * (prepared.sourceSlope + prepared.regularScale) :=
  prepared.scaleLaws.density_eq

/-- The retained increment-density allowance is nonnegative. -/
theorem density_nonnegative (prepared : AreaRequest request) : 0 ≤ prepared.density :=
  prepared.scaleLaws.density_nonnegative

/-- The scale is the exact original quadratic-and-quartic count expression times the retained regular scale and
  density. -/
theorem scale_eq (prepared : AreaRequest request) :
    prepared.scale =
      32 * ((prepared.count : Normalization.InverseRootPolynomial.Coordinate) ^ 2 +
        (prepared.count : Normalization.InverseRootPolynomial.Coordinate) ^ 4) *
        prepared.regularScale * prepared.density :=
  prepared.scaleLaws.scale_eq

/-- The retained whole-parent error scale is nonnegative. -/
theorem scale_nonnegative (prepared : AreaRequest request) : 0 ≤ prepared.scale :=
  prepared.stageLaws.scale_nonnegative

/-- The stage is the original first-quarter-below search result above the request floor and stage two. -/
theorem index_eq (prepared : AreaRequest request) :
    prepared.index = Search.firstQuarterBelow prepared.scale (max request.index 2) target :=
  prepared.stageLaws.index_eq

/-- The retained area stage meets the original ribbon-request stage. -/
theorem original_le (prepared : AreaRequest request) : request.index ≤ prepared.index :=
  prepared.stageLaws.original_le

/-- The retained area stage is at least two. -/
theorem ready (prepared : AreaRequest request) : 2 ≤ prepared.index :=
  prepared.stageLaws.ready

/-- The cached error is the quarter-radius of the retained scale at its actual stage. -/
theorem error_eq (prepared : AreaRequest request) :
    prepared.error = quarterRadius prepared.scale prepared.index :=
  prepared.stageLaws.error_eq

/-- The retained geometric allowance is strictly below the original target. -/
theorem accurate (prepared : AreaRequest request) : prepared.error < target :=
  prepared.stageLaws.accurate

end AreaRequest

/-- Cache the actual plan count and cover scales, then search for a stage paying the retained positive target. -/
@[expose] def AreaRequest.build (request : CommonRibbonFamily.CommonRibbonRequest
  regular common target minimum) (positive : 0 < target) :
  AreaRequest request := open Purelib.Data.Rat in by
  let count := request.plans.length
  let regularScale := regularMaximum request.plans
  have regularNonnegative := regularMaximum_nonnegative_for_build
    request.plans
  let sourceSlope := max data.sourceSlope otherData.sourceSlope
  have sourceNonnegative : 0 ≤ sourceSlope := data.sourceSlope_nonnegative.trans (Basic.le_max_left ..)
  let density := 2 * (sourceSlope + regularScale)
  have densityNonnegative : 0 ≤ density := Arithmetic.mul_nonneg_direct (by decide) (add_nonneg
    sourceNonnegative regularNonnegative)
  let scale := 32 * ((count : Normalization.InverseRootPolynomial.Coordinate)^2 + (count :
    Normalization.InverseRootPolynomial.Coordinate)^4) * regularScale * density
  have scaleNonnegative : 0 ≤ scale := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide +kernel) (add_nonneg
      (Arithmetic.sq_nonneg_direct _) (Arithmetic.pow_nonneg_direct
      (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le count)) 4)))
    regularNonnegative) densityNonnegative
  let index := Search.firstQuarterBelow scale (max request.index 2) target
  have later := Search.firstQuarterBelow_ge scale (max request.index 2) target
  exact ⟨count, ⟨regularScale, sourceSlope, density, scale, index, quarterRadius scale index⟩,
    ⟨rfl, rfl, regularNonnegative, rfl, sourceNonnegative, rfl, densityNonnegative, rfl⟩,
    ⟨scaleNonnegative, rfl, (Data.Nat.Order.le_max_left ..).trans later,
      (Data.Nat.Order.le_max_right ..).trans later, rfl,
      Search.firstQuarterBelow_accurate scale scaleNonnegative _ target positive⟩⟩

variable {stage depth : Nat} {box otherBox : Rational.Box}
  {sample : Cap.Primitives.Sample cap differential stage box}
  {otherSample : Cap.Primitives.Sample cap other stage otherBox}
  {source : UniformReciprocalPrimitives.SourcePrimitive data stage} {otherSource :
    UniformReciprocalPrimitives.SourcePrimitive otherData stage}
  {evaluated : CommonRibbonFamily.CommonRibbonRequest.Evaluation request sample
    otherSample source otherSource depth}

/-- The geometric quarter-radius is monotone in its rational scale at each fixed stage. -/
private theorem quarter_mono {first last : Normalization.InverseRootPolynomial.Coordinate} (order : first ≤ last) (stage
  : Nat) : quarterRadius first stage ≤ quarterRadius last stage :=
  open Purelib.Data.Rat in by
  rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct order (Arithmetic.pow_nonneg_direct
    (by decide) stage)

/-- Each original evaluated ribbon entry meets the retained common increment-error and slope bounds. -/
theorem AreaRequest.entry_bounds (prepared : AreaRequest request)
    (entry : CommonRibbonFamily.CommonRibbonRequest.Entry request sample
      otherSample source otherSource depth) (member : entry ∈ evaluated.entries) :
    entry.incrementError ≤ quarterRadius prepared.regularScale stage ∧ entry.incrementSlope ≤
      prepared.density := open Purelib in open Purelib.Data.Rat in by
  have retained : entry.plan ∈ request.plans := evaluated.plans_eq ▸ Data.List.Map.mem_map_of_mem member
  have bounds := regularMaximum_bounds retained
  rw [← prepared.regularScale_eq] at bounds
  have leftError := quarter_mono bounds.1 stage
  have rightError := quarter_mono bounds.2 stage
  have errorSmall := quarterRadius_le_scale prepared.regularScale_nonnegative stage
  have firstSource : data.sourceSlope ≤ prepared.sourceSlope := prepared.sourceSlope_eq ▸
    Basic.le_max_left ..
  have secondSource : otherData.sourceSlope ≤ prepared.sourceSlope := prepared.sourceSlope_eq ▸
    Basic.le_max_right ..
  have sourceDensity : prepared.sourceSlope ≤ prepared.density := by
    rw [prepared.density_eq]
    have sumNonnegative := add_nonneg prepared.sourceSlope_nonnegative prepared.regularScale_nonnegative
    calc
      _ ≤ prepared.sourceSlope + prepared.regularScale := le_add_of_nonneg_right prepared.regularScale_nonnegative
      _ ≤ (prepared.sourceSlope + prepared.regularScale) + (prepared.sourceSlope + prepared.regularScale) :=
        le_add_of_nonneg_right sumNonnegative
      _ = _ := by ring1
  refine ⟨Basic.max_le leftError rightError, Basic.max_le (Basic.max_le
    (firstSource.trans sourceDensity) (secondSource.trans sourceDensity)) ?_⟩
  rw [prepared.density_eq]
  exact Basic.max_le (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct firstSource (leftError.trans errorSmall)) (by decide))
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct
      secondSource (rightError.trans errorSmall)) (by decide))

/-- Each original ribbon's area, total-error and magnitude allowances fit the retained common bounds. -/
theorem AreaRequest.entry_allowances (prepared : AreaRequest
  request)
    (entry : CommonRibbonFamily.CommonRibbonRequest.Entry request sample
      otherSample source otherSource depth) (member : entry ∈ evaluated.entries) :
    entry.areaAllowance ≤ 16 * quarterRadius prepared.regularScale stage * prepared.density ∧
    entry.totalAllowance ≤ quarterRadius prepared.regularScale stage ∧ entry.totalBound ≤
      prepared.density := open Purelib.Data.Rat in by
  have bounds := prepared.entry_bounds entry member
  have errorNonnegative := quarterRadius_nonneg prepared.regularScale_nonnegative stage
  have localSlopeNonnegative : 0 ≤ entry.incrementSlope :=
    (data.sourceSlope_nonnegative.trans (Basic.le_max_left ..)).trans (Basic.le_max_left
      ..)
  have width : entry.plan.interval.edge.right.parameter - entry.plan.interval.edge.left.parameter ≤ 1 := by
    have zeroDifference (value : Fraction.Rational) : value - 0 = value := by ring1
    have within := Arithmetic.sub_le_sub_direct entry.plan.interval.edge.right.inside.2
      entry.plan.interval.edge.left.inside.1
    rw [zeroDifference] at within
    exact within
  have widthNonnegative := Arithmetic.sub_nonneg_direct entry.plan.interval.ordered
  have square : (entry.plan.interval.edge.right.parameter - entry.plan.interval.edge.left.parameter)^2 ≤ 1 :=
    (Arithmetic.pow_le_pow_direct widthNonnegative width 2).trans_eq (by decide)
  have fourth : (entry.plan.interval.edge.right.parameter - entry.plan.interval.edge.left.parameter)^4 ≤ 1 :=
    (Arithmetic.pow_le_pow_direct widthNonnegative width 4).trans_eq (by decide)
  have product := Arithmetic.mul_le_mul_direct bounds.1 bounds.2 localSlopeNonnegative errorNonnegative
  have areaProduct := Arithmetic.mul_le_mul_direct product fourth
    (Arithmetic.pow_nonneg_direct widthNonnegative 4)
    (Arithmetic.mul_nonneg_direct errorNonnegative prepared.density_nonnegative)
  rw [mul_one] at areaProduct
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct areaProduct (show (0 :
    Normalization.InverseRootPolynomial.Coordinate) ≤ 16 by decide)
  refine ⟨?_, ?_, ?_⟩
  · exact (by
      unfold Entry.areaAllowance;
      ring1 : entry.areaAllowance = 16 * ((entry.incrementError * entry.incrementSlope) *
        (entry.plan.interval.edge.right.parameter - entry.plan.interval.edge.left.parameter)^4)).trans_le
        (paid.trans_eq (by ring1))
  · exact (Arithmetic.mul_le_mul_direct bounds.1 square (Arithmetic.sq_nonneg_direct _)
      errorNonnegative).trans_eq (mul_one _)
  · exact (Arithmetic.mul_le_mul_direct bounds.2 square (Arithmetic.sq_nonneg_direct _)
      prepared.density_nonnegative).trans_eq (mul_one _)

/-- The original shared block budget is bounded by the retained whole-parent geometric error. -/
theorem AreaRequest.budget_bound (prepared : AreaRequest request)
    {shared : Evaluation.SharedPair
      evaluated} (budget :
      Evaluation.SharedPair.BlockBudget
      shared) :
    budget.error ≤ quarterRadius prepared.scale stage := open Purelib.Data.Rat in by
  have errorNonnegative := quarterRadius_nonneg prepared.regularScale_nonnegative stage
  have areaNonnegative := Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (show
    (0 : Normalization.InverseRootPolynomial.Coordinate) ≤ 16 by decide) errorNonnegative)
    prepared.density_nonnegative
  have bound := budget.error_le areaNonnegative errorNonnegative prepared.density_nonnegative
    (fun entry member => (prepared.entry_allowances entry member).1)
    (fun entry member => (prepared.entry_allowances entry member).2.1)
    (fun entry member => (prepared.entry_allowances entry member).2.2)
  have count : budget.count = prepared.count := by
    have length := congrArg List.length evaluated.plans_eq
    rw [Data.List.Map.length_map] at length
    exact budget.count_eq.trans (length.trans prepared.count_eq.symm)
  rw [count] at bound
  exact bound.trans_eq (by rw [prepared.scale_eq, quarterRadius_eq_mul_pow,
    quarterRadius_eq_mul_pow]; ring1)

/-- At every sufficiently late stage the original block budget is strictly below the requested target. -/
theorem AreaRequest.budget_accurate (prepared : AreaRequest
  request)
    {shared : Evaluation.SharedPair
      evaluated} (budget :
      Evaluation.SharedPair.BlockBudget
      shared) (later : prepared.index ≤ stage) :
    budget.error < target :=
  (prepared.budget_bound budget).trans_lt
    ((quarterRadius_antitone prepared.scale_nonnegative later).trans_lt
      (prepared.error_eq ▸ prepared.accurate))

namespace AreaRequest

set_option genInjectivity false in
/-- Certified strict success for the actual two concatenated parent paths.
The source models, alignments, bounds, paths and summaries remain available. -/
structure Certified (prepared : AreaRequest request)
    (sample : Cap.Primitives.Sample cap differential stage box)
    (otherSample : Cap.Primitives.Sample cap other stage otherBox) (fine : Nat) where
  /-- The first actual original source primitive model. -/ source :
    UniformReciprocalPrimitives.SourcePrimitive data stage
  /-- The second actual original source primitive model. -/ otherSource :
    UniformReciprocalPrimitives.SourcePrimitive otherData stage
  /-- The original common ribbon evaluation using both retained source models. -/ ribbons :
    CommonRibbonFamily.CommonRibbonRequest.Evaluation request sample otherSample
    source otherSource 0
  /-- The actual shared alignment of the two original ribbon paths. -/ shared :
    Evaluation.SharedPair ribbons
  /-- The retained block budget of that exact shared alignment. -/ budget :
    Evaluation.SharedPair.BlockBudget shared
  /-- The actual fine-stage comparison of the retained original blocks. -/ compared :
    Evaluation.SharedPair.BlockComparison
    budget fine
  /-- The two original complete area summaries differ by less than the retained target. -/ accurate :
    Gaussian.Norm.Basic.normSq
    (compared.firstSummary.areaValue - compared.secondSummary.areaValue) < target

constructive_injectivity Certified

/-- Evaluate both original source models and common ribbons, retaining the shared block comparison and strict area
certificate. -/
@[expose] def evaluate (prepared : AreaRequest request)
    (sample : Cap.Primitives.Sample cap differential stage box)
    (otherSample : Cap.Primitives.Sample cap other stage otherBox)
    (chart : HyperellipticReciprocal.originOrder curve = 0) (later : prepared.index ≤
      stage) (fine : Nat) :
    Certified prepared sample otherSample fine := by
  let source := UniformReciprocalPrimitives.SourcePrimitive.build data stage
  let otherSource := UniformReciprocalPrimitives.SourcePrimitive.build otherData stage
  let ribbons := request.evaluate sample otherSample source otherSource chart (prepared.original_le.trans later) 0
  let shared := ribbons.sharedPair (prepared.ready.trans later)
  let budget := shared.blockBudget
  let compared := budget.evaluate fine
  exact ⟨source, otherSource, ribbons, shared, budget, compared,
    compared.bounded.trans_lt (prepared.budget_accurate budget later)⟩

end AreaRequest
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonAreaRequest
