module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Riemann.Paths.OwnerTraceReadings
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Riemann.RootContinuation.CertifiedSquareRoot
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Riemann.Branches.PreparedSheetContinuationCore

public import Purelib.Riemann.Paths.PreparedTraceClearance
public import Purelib.Riemann.Branches.PreparedSheetContinuation
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Clearance.Pair.Cover.Prepare
import Purelib.Approximation.Gaussian.Sequence
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Polynomial.Dense.Gaussian.Components
import Purelib.Data.Rat.Fraction.Order.Basic
import Mathlib.Order.Basic

open Purelib.Data.Rat.Geometric.QuarterRadius
@[expose] public section

/-!
# Automatic common budgets for prepared square-root traces

The segment's positive polynomial clearance gives a root-norm lower bound
uniform over every owner and every displayed root reading on that segment.
Choose the root-box diameter and radicand variation from that common bound,
then compute one dyadic depth that also pays the ordinary prepared-continuation
clearance floor.  No successful search or caller-selected refinement is needed.
-/

namespace Purelib.Riemann.Paths

open Purelib.Riemann.Paths
open Purelib.Riemann.Paths.OwnerTraceReadings (Owner ownerApproximation)

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open _root_.Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients renaming CoefficientPolynomial -> Dense

open Purelib.Data.Gaussian.Basic.Canonical
open Purelib.Polynomial.Geometry.ClearPath (ClearSegment)
open Purelib.Riemann.Branches.PreparedSheetContinuation (Endpoint)

namespace PreparedTraceBudget

/-- The original rational Gaussian box carrier. -/
abbrev Box := Purelib.Geometry.Rational.Box

end PreparedTraceBudget

section

open Purelib.Approximation.Rational
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Riemann.Branches

set_option genInjectivity false in
/-- Retained scalar root-reading, diameter, movement, clearance-floor and variation caches. -/
structure PreparedTraceBudgetBounds where
  /-- The retained positive uniform squared-norm lower bound for original root readings. -/
  lower : Fraction.Rational
  /-- The retained positive original root-diameter request. -/
  rootDiameter : Fraction.Rational
  /-- The retained positive allowance on original parameter movement. -/
  movementBudget : Fraction.Rational
  /-- The cached uniform prepared clearance floor at the exact retained diameter. -/
  clearanceFloor : Fraction.Rational
  /-- The cached original segment variation between the exact retained endpoint parameters. -/
  variation : Fraction.Rational

set_option genInjectivity false in
/-- Clearance, lower-bound and root-diameter laws for a prepared trace budget. -/
structure PreparedTraceBudgetBaseLaws
    {polynomial : Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient : PreparedTraceBudget.Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (clearance : PreparedTraceClearance segment) (bounds : PreparedTraceBudgetBounds) : Prop where
  /-- The cache equals the original trace-clearance builder on that segment. -/
  clearance_eq : clearance = PreparedTraceClearance.build segment
  /-- The lower bound is the maximum of the capped segment and cached coordinate-clearance bounds. -/
  lower_eq : bounds.lower = max (min 1 (segment.clearanceBound / 4)) (clearance.cover.coordinateFloor / 2)
  /-- The retained root-reading lower bound is strictly positive. -/
  lower_positive : 0 < bounds.lower
  /-- The diameter equals the retained lower bound divided by 1024. -/
  rootDiameter_eq : bounds.rootDiameter = bounds.lower / 1024
  /-- The retained root-diameter request is strictly positive. -/
  rootDiameter_positive : 0 < bounds.rootDiameter

set_option genInjectivity false in
/-- Movement-budget, prepared-clearance-floor and segment-variation laws for a prepared trace budget. -/
structure PreparedTraceBudgetScaleLaws
    {polynomial : Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient : PreparedTraceBudget.Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (left right : Endpoint) (bounds : PreparedTraceBudgetBounds) : Prop where
  /-- The movement allowance equals the retained lower bound squared divided by 1024. -/
  movementBudget_eq : bounds.movementBudget = bounds.lower ^ 2 / 1024
  /-- The retained movement allowance is strictly positive. -/
  movementBudget_positive : 0 < bounds.movementBudget
  /-- The cache equals the original segment's prepared-clearance floor construction. -/
  clearanceFloor_eq : bounds.clearanceFloor =
    PreparedSheetContinuation.uniformPreparedClearanceFloor segment bounds.rootDiameter
  /-- The retained uniform prepared-clearance floor is strictly positive. -/
  clearanceFloor_positive : 0 < bounds.clearanceFloor
  /-- The cache equals the original variation-bound formula at those endpoints. -/
  variation_eq : bounds.variation = ClearSheetContinuation.variationBound segment left.parameter right.parameter

set_option genInjectivity false in
/-- Leaf-variation readback and strict clearance/movement payment laws for a prepared trace budget. -/
structure PreparedTraceBudgetLeafLaws (bounds : PreparedTraceBudgetBounds) (depth : Nat)
    (leafVariation : Fraction.Rational) : Prop where
  /-- The cache equals the original variation's exact quarter-radius schedule at that depth. -/
  leafVariation_eq : leafVariation = quarterRadius bounds.variation depth
  /-- The retained leaf variation is strictly below both original clearance and movement bounds. -/
  leafSmall : leafVariation < min bounds.clearanceFloor bounds.movementBudget

set_option genInjectivity false in
/-- Cached root-reading and movement budgets for an original prepared segment interval.

The retained clearance cover supplies a positive root-norm lower bound. Exact equations keep the root diameter, movement
allowance, prepared clearance floor, original variation and chosen dyadic depth with its strict leaf bound. -/
structure PreparedTraceBudget {polynomial :
  Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : PreparedTraceBudget.Box}
    {start finish : Basic.Canonical} (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (left right : Endpoint) where
  /-- The retained exact trace-clearance cache for the original segment. -/
  clearance : PreparedTraceClearance segment
  /-- Retained scalar root-reading, diameter, movement, clearance-floor and variation caches. -/
  bounds : PreparedTraceBudgetBounds
  /-- The retained dyadic depth selected to meet both original clearance and movement targets. -/
  depth : Nat
  /-- The cached original geometric variation at the retained depth. -/
  leafVariation : Fraction.Rational
  /-- Clearance, lower-bound and root-diameter laws. -/
  baseLaws : PreparedTraceBudgetBaseLaws segment clearance bounds
  /-- Movement-budget, prepared-clearance-floor and segment-variation laws. -/
  scaleLaws : PreparedTraceBudgetScaleLaws segment left right bounds
  /-- Leaf-variation readback and strict clearance/movement payment laws. -/
  leafLaws : PreparedTraceBudgetLeafLaws bounds depth leafVariation

constructive_injectivity PreparedTraceBudget

end

namespace PreparedTraceBudget

variable {polynomial : Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Box}
  {start finish :
  Purelib.Data.Gaussian.Basic.Canonical}
  {segment : ClearSegment polynomial ambient start finish} {left right : Endpoint}

section

open Purelib.Approximation.Rational
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Riemann.Branches

/-- The retained positive uniform squared-norm lower bound for original root readings. -/
abbrev lower (budget : PreparedTraceBudget segment left right) : Fraction.Rational := budget.bounds.lower

/-- The retained positive original root-diameter request. -/
abbrev rootDiameter (budget : PreparedTraceBudget segment left right) : Fraction.Rational := budget.bounds.rootDiameter

/-- The retained positive allowance on original parameter movement. -/
abbrev movementBudget (budget : PreparedTraceBudget segment left right) : Fraction.Rational :=
  budget.bounds.movementBudget

/-- The cached uniform prepared clearance floor at the exact retained diameter. -/
abbrev clearanceFloor (budget : PreparedTraceBudget segment left right) : Fraction.Rational :=
  budget.bounds.clearanceFloor

/-- The cached original segment variation between the exact retained endpoint parameters. -/
abbrev variation (budget : PreparedTraceBudget segment left right) : Fraction.Rational := budget.bounds.variation

/-- The cache equals the original trace-clearance builder on that segment. -/
theorem clearance_eq (budget : PreparedTraceBudget segment left right) :
    budget.clearance = PreparedTraceClearance.build segment :=
  budget.baseLaws.clearance_eq

/-- The lower bound is the maximum of the capped segment and cached coordinate-clearance bounds. -/
theorem lower_eq (budget : PreparedTraceBudget segment left right) :
    budget.lower = max (min 1 (segment.clearanceBound / 4)) (budget.clearance.cover.coordinateFloor / 2) :=
  budget.baseLaws.lower_eq

/-- The retained root-reading lower bound is strictly positive. -/
theorem lower_positive (budget : PreparedTraceBudget segment left right) : 0 < budget.lower :=
  budget.baseLaws.lower_positive

/-- The diameter equals the retained lower bound divided by 1024. -/
theorem rootDiameter_eq (budget : PreparedTraceBudget segment left right) :
    budget.rootDiameter = budget.lower / 1024 :=
  budget.baseLaws.rootDiameter_eq

/-- The retained root-diameter request is strictly positive. -/
theorem rootDiameter_positive (budget : PreparedTraceBudget segment left right) : 0 < budget.rootDiameter :=
  budget.baseLaws.rootDiameter_positive

/-- The movement allowance equals the retained lower bound squared divided by 1024. -/
theorem movementBudget_eq (budget : PreparedTraceBudget segment left right) :
    budget.movementBudget = budget.lower ^ 2 / 1024 :=
  budget.scaleLaws.movementBudget_eq

/-- The retained movement allowance is strictly positive. -/
theorem movementBudget_positive (budget : PreparedTraceBudget segment left right) : 0 < budget.movementBudget :=
  budget.scaleLaws.movementBudget_positive

/-- The cache equals the original segment's prepared-clearance floor construction. -/
theorem clearanceFloor_eq (budget : PreparedTraceBudget segment left right) :
    budget.clearanceFloor = PreparedSheetContinuation.uniformPreparedClearanceFloor segment budget.rootDiameter :=
  budget.scaleLaws.clearanceFloor_eq

/-- The retained uniform prepared-clearance floor is strictly positive. -/
theorem clearanceFloor_positive (budget : PreparedTraceBudget segment left right) : 0 < budget.clearanceFloor :=
  budget.scaleLaws.clearanceFloor_positive

/-- The cache equals the original variation-bound formula at those endpoints. -/
theorem variation_eq (budget : PreparedTraceBudget segment left right) :
    budget.variation = ClearSheetContinuation.variationBound segment left.parameter right.parameter :=
  budget.scaleLaws.variation_eq

/-- The cache equals the original variation's exact quarter-radius schedule at that depth. -/
theorem leafVariation_eq (budget : PreparedTraceBudget segment left right) :
    budget.leafVariation = quarterRadius budget.variation budget.depth :=
  budget.leafLaws.leafVariation_eq

/-- The retained leaf variation is strictly below both original clearance and movement bounds. -/
theorem leafSmall (budget : PreparedTraceBudget segment left right) :
    budget.leafVariation < min budget.clearanceFloor budget.movementBudget :=
  budget.leafLaws.leafSmall

end

open Purelib.Approximation.Rational in
open Purelib.Data.Rat in
open Purelib.Polynomial in
open Purelib.Riemann.Branches in
/-- Cache the original trace clearance and choose a dyadic depth paying both prepared clearance and root movement
budgets.

The positive lower bound combines the original segment and cached coordinate clearances; its exact diameter and squared
movement targets determine the retained geometric search. -/
def build (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish) (left right : Endpoint) :
    PreparedTraceBudget segment left right := by
  let clearance := PreparedTraceClearance.build segment
  let lower : Fraction.Rational := max (min 1 (segment.clearanceBound / 4))
    (clearance.cover.coordinateFloor / 2)
  have lowerPositive : 0 < lower := (Fraction.Order.Basic.lt_min (by decide)
    (Fraction.Order.Field.div_pos_direct segment.clearanceBound_positive (by decide))).trans_le
      (Fraction.Order.Basic.le_max_left _ _)
  let rootDiameter : Fraction.Rational := lower / 1024
  have diameterPositive : 0 < rootDiameter := Fraction.Order.Field.div_pos_direct lowerPositive (by decide +kernel)
  let movement : Fraction.Rational := lower ^ 2 / 1024
  have movementPositive : 0 < movement := Fraction.Order.Field.div_pos_direct
    (Fraction.Order.Arithmetic.pow_pos_direct lowerPositive 2) (by decide +kernel)
  let clearanceFloor := PreparedSheetContinuation.uniformPreparedClearanceFloor segment rootDiameter
  have clearancePositive : 0 < clearanceFloor :=
    PreparedSheetContinuation.uniformPreparedClearanceFloor_positive segment diameterPositive
  let variation := ClearSheetContinuation.variationBound segment left.parameter right.parameter
  let target := min clearanceFloor movement
  let depth := Geometric.Search.firstQuarterBelow variation 0 target
  exact
    { clearance := clearance
      bounds :=
        { lower := lower
          rootDiameter := rootDiameter
          movementBudget := movement
          clearanceFloor := clearanceFloor
          variation := variation }
      depth := depth
      leafVariation := quarterRadius variation depth
      baseLaws :=
        { clearance_eq := rfl
          lower_eq := rfl
          lower_positive := lowerPositive
          rootDiameter_eq := rfl
          rootDiameter_positive := diameterPositive }
      scaleLaws :=
        { movementBudget_eq := rfl
          movementBudget_positive := movementPositive
          clearanceFloor_eq := rfl
          clearanceFloor_positive := clearancePositive
          variation_eq := rfl }
      leafLaws :=
        { leafVariation_eq := rfl
          leafSmall := Geometric.Search.firstQuarterBelow_accurate variation
            (ClearSheetContinuation.variationBound_nonneg segment _ _) 0 target
            (Fraction.Order.Basic.lt_min clearancePositive movementPositive) } }

open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
open Purelib.Riemann.RootContinuation in
/-- Every sample of an original root owner along the retained segment satisfies the cached trace lower bound.

The original segment and cached coordinate clearances supply the two lower bounds. The same owner reading
satisfies both through its retained square-root certificate and the exact polynomial evaluation along the segment. -/
theorem root_lower (budget : PreparedTraceBudget segment left right)
    (parameter : Fraction.Rational) (inside : 0 ≤ parameter ∧ parameter ≤ 1)
    (owner : Owner (polynomial.eval (segment.pointAt parameter))) (index : Nat) :
    budget.lower ≤ normSq ((ownerApproximation owner).sample index) := by
  have parameterLower := segment.clearanceBound_le_eval_normSq
    (segment.pointAt_onCertifiedLine parameter inside)
  rw [Norm.Basic.normSq_eq_canonical] at parameterLower
  have quarterLower : segment.clearanceBound / 4 ≤ normSq (polynomial.eval (segment.pointAt parameter)) / 4 := by
    apply (Fraction.Order.Field.div_le_iff_pos (by decide : (0 : Fraction.Rational) < 4)).mpr
    rw [Fraction.Field.div_mul_cancel_of_ne _ _ (by decide : (4 : Fraction.Rational) ≠ 0)]
    exact parameterLower
  apply le_trans _ (CertifiedSquareRoot.sample_norm_lower owner.parameterNonzero owner.track index)
  rw [budget.lower_eq]
  apply Fraction.Order.Basic.max_le
  · apply le_trans _ (Fraction.Order.Basic.le_max_left _ _)
    exact Fraction.Order.Basic.le_min (Fraction.Order.Basic.min_le_left _ _) ((Fraction.Order.Basic.min_le_right _
      _).trans quarterLower)
  · apply le_trans _ (Fraction.Order.Basic.le_max_right _ _)
    apply (Fraction.Order.Field.div_le_iff_pos (by decide : (0 : Fraction.Rational) < 2)).mpr
    rw [Fraction.Field.div_mul_cancel_of_ne _ _ (by decide : (2 : Fraction.Rational) ≠ 0)]
    exact budget.clearance.coordinate_le parameter inside

open Purelib.Riemann.Branches in
open Purelib.Data.Rat in
/-- The retained depth and root diameter certify the original ordered dyadic mesh as safe for its starting owner. -/
theorem meshSafe (budget : PreparedTraceBudget segment left right)
    (owner : Owner (polynomial.eval (segment.pointAt left.parameter)))
    (ordered : left.parameter ≤ right.parameter) :
    PreparedSheetContinuation.Subdivision.DyadicMeshSafe segment left right owner
      budget.depth budget.rootDiameter budget.rootDiameter_positive := by
  apply PreparedSheetContinuation.Subdivision.dyadicMeshSafe_of_variation_lt_predictedClearanceFloor
    segment left right owner budget.depth budget.rootDiameter budget.rootDiameter_positive ordered
  have small := budget.leafSmall.trans_le (Fraction.Order.Basic.min_le_left budget.clearanceFloor budget.movementBudget)
  rw [budget.leafVariation_eq, budget.variation_eq, budget.clearanceFloor_eq] at small
  exact small.trans_le
    (PreparedSheetContinuation.Subdivision.uniformPreparedClearanceFloor_le_dyadicPredicted
      segment left right owner budget.depth budget.rootDiameter budget.rootDiameter_positive)

section
open Purelib.Riemann.Branches
/-- Construct the original checked dyadic subdivision using the retained depth, diameter and mesh-safety certificate. -/
def prepare (budget : PreparedTraceBudget segment left right) (within : segment.WithinAmbient)
    (owner : Owner (polynomial.eval (segment.pointAt left.parameter)))
    (ordered : left.parameter ≤ right.parameter) :
    PreparedSheetContinuation.Subdivision segment within left owner :=
  PreparedSheetContinuation.Subdivision.checkedDyadic segment within left right owner
    budget.depth budget.rootDiameter budget.rootDiameter_positive (budget.meshSafe owner ordered)

/-- Each retained request stays within the original root-diameter and source-to-endpoint variation budgets, in exact
request order. -/
def RequestsFit (budget : PreparedTraceBudget segment left right) :
    Endpoint → List PreparedSheetContinuation.StepRequest → Prop
  | _, [] => True
  | current, request :: remaining =>
      request.rootDiameter ≤ budget.rootDiameter ∧
        ClearSheetContinuation.variationBound segment
          current.parameter request.endpoint.parameter ≤ budget.movementBudget ∧
        RequestsFit budget request.endpoint remaining

end

open Purelib.Data.Rat in
open Purelib.Riemann.Branches in
/-- A retained endpoint variation bound and diameter bound certify every original request made at that same diameter. -/
private theorem requestsAtDiameter_fit (budget : PreparedTraceBudget segment left right)
    {diameter bound : Fraction.Rational} (positive : 0 < diameter) (small : diameter ≤ budget.rootDiameter)
    (boundLe : bound ≤ budget.movementBudget) :
    ∀ (current : Endpoint) (endpoints : List Endpoint),
      ClearSheetContinuation.Subdivision.EdgeVariationBound segment bound current endpoints →
      budget.RequestsFit current
        (PreparedSheetContinuation.Subdivision.requestsAtDiameter
          diameter positive endpoints)
  | _, [], _ => trivial
  | _current, endpoint :: remaining, bounds =>
      ⟨small, bounds.2.1.trans boundLe,
        requestsAtDiameter_fit budget positive small boundLe endpoint remaining bounds.2.2⟩

open Purelib.Approximation.Rational in
open Purelib.Data.Rat in
open Purelib.Riemann.Branches in
/-- Original dyadic requests fit the retained trace budget when their diameter and geometric variation satisfy the
supplied bounds. -/
theorem dyadicRequests_fit_of_variation (budget : PreparedTraceBudget segment left right)
    (ordered : left.parameter ≤ right.parameter) (depth : Nat) (diameter : Fraction.Rational)
    (positive : 0 < diameter) (small : diameter ≤ budget.rootDiameter)
    (movement : quarterRadius budget.variation depth ≤ budget.movementBudget) :
    budget.RequestsFit left
      (PreparedSheetContinuation.Subdivision.dyadicRequests depth left right diameter positive) := by
  rw [budget.variation_eq] at movement
  exact requestsAtDiameter_fit budget positive small movement left _
    (ClearSheetContinuation.Subdivision.dyadicTargets_edgeVariationBound segment depth left right ordered)

open Purelib.Riemann.Branches in
open Purelib.Data.Rat in
/-- The retained budget's exact chosen dyadic requests satisfy both original diameter and movement allowances. -/
theorem dyadicRequests_fit (budget : PreparedTraceBudget segment left right)
    (ordered : left.parameter ≤ right.parameter) :
    budget.RequestsFit left
      (PreparedSheetContinuation.Subdivision.dyadicRequests budget.depth left right
        budget.rootDiameter budget.rootDiameter_positive) := by
  exact budget.dyadicRequests_fit_of_variation ordered budget.depth budget.rootDiameter
    budget.rootDiameter_positive le_rfl (by
      rw [← budget.leafVariation_eq]
      exact budget.leafSmall.le.trans (Fraction.Order.Basic.min_le_right _ _))

open Purelib.Riemann.Branches in
/-- Every request of the retained checked subdivision satisfies the original trace budget.

The exact successful dyadic preparation equation identifies its stored request list with the original budgeted dyadic
requests. -/
theorem prepare_fit (budget : PreparedTraceBudget segment left right) (within : segment.WithinAmbient)
    (owner : Owner (polynomial.eval (segment.pointAt left.parameter)))
    (ordered : left.parameter ≤ right.parameter) :
    budget.RequestsFit left (budget.prepare within owner ordered).requests := by
  have success := PreparedSheetContinuation.Subdivision.tryDyadic_eq_some_checkedDyadic
    segment within left right owner budget.depth budget.rootDiameter budget.rootDiameter_positive
    (budget.meshSafe owner ordered)
  have requests := PreparedSheetContinuation.Subdivision.tryDyadic_requests
    segment within left right owner budget.depth budget.rootDiameter budget.rootDiameter_positive success
  change budget.RequestsFit left (budget.prepare within owner ordered).requests
  unfold prepare
  rw [requests]
  exact budget.dyadicRequests_fit ordered

end PreparedTraceBudget

end Purelib.Riemann.Paths
