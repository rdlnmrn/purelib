module

public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle.Comparison.Scale
import Purelib.Data.Rat.AccuracyRequest.Scaling
import Purelib.Algebra.NatCast
import Purelib.Calculus.Linear.Euler.Intervals
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Divisibility
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Data.Rat (AccuracyRequest)
/-! # Pay the two original ordinary boundary traces from a positive tolerance -/

public section

namespace Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle

open Purelib.Algebra
open Purelib.Approximation.Rational
open Purelib.Calculus.Linear
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Nat
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Vector (zipWith)
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian

variable {box : Box} {orientation : Orientation} {safe : BoundarySafety box orientation}
  {zero : Box.OutsideSide.Prepared box 0} {one : Box.OutsideSide.Prepared box 1}

/-- The ordinary charges and the rectangle are each paid by one eighth of the final squared-error request. -/
@[expose] def boundaryShare (request : AccuracyRequest) : AccuracyRequest :=
  request.divide 8 (by decide +kernel)

/-- The two original path scales give the total ordinary charge before taking an original refinement. -/
def ordinaryScale (cached : BoundaryCoarse safe) (bound : Rational) : Rational :=
  4 * (ordinaryPathScale cached true bound + ordinaryPathScale cached false bound)

/-- Keep the original geometric selection on the sum of the two cached whole-path scales. -/
abbrev OrdinaryDepth (cached : BoundaryCoarse safe) (bound : Rational) (request : AccuracyRequest) :=
  Geometric.Search.Selection (ordinaryScale cached bound) 0 (boundaryShare request).tolerance

/-- Select an ordinary preparation floor from an initial norm upper bound, before any local Euler execution. -/
def selectOrdinaryDepth (cached : BoundaryCoarse safe) (bound : Rational) (nonnegative : 0 ≤ bound)
    (request : AccuracyRequest) : OrdinaryDepth cached bound request :=
  let positive := (boundaryShare request).positive
  let scaleNonnegative := mul_nonneg_direct (by decide +kernel) (add_le_add_direct
    (ordinaryPathScale_nonnegative cached true nonnegative) (ordinaryPathScale_nonnegative cached false nonnegative))
  Geometric.Search.Selection.build (ordinaryScale cached bound) scaleNonnegative 0 (boundaryShare request).tolerance
    positive

namespace OrdinaryDepth

variable {cached : BoundaryCoarse safe} {bound : Rational} {request : AccuracyRequest}

/-- Turn the retained quarter-power stage into its exact dyadic depth floor. -/
@[expose] def floor (chosen : OrdinaryDepth cached bound request) : Nat := 2 * chosen.stage

/-- Both original ordinary executors use the same positive dyadic refinement from this depth. -/
@[expose] def refinement (chosen : OrdinaryDepth cached bound request) : Nat := 2 ^ chosen.floor

/-- The original requested ordinary refinement is positive. -/
theorem refinement_positive (chosen : OrdinaryDepth cached bound request) : 0 < chosen.refinement :=
  Nat.pow_pos (by decide +kernel)

/-- Each independent later offset gives a positive original ordinary refinement. -/
theorem later_positive (chosen : OrdinaryDepth cached bound request) (extra : Nat) :
    0 < chosen.refinement + extra :=
  Nat.lt_of_lt_of_le chosen.refinement_positive (Nat.le_add_right _ _)

/-- The sum of the original ordinary scales at the computed refinement strictly pays its allocated share. -/
theorem accurate_at_refinement (chosen : OrdinaryDepth cached bound request) :
    ordinaryScale cached bound / (chosen.refinement : Rational) < (boundaryShare request).tolerance := by
  have count : (chosen.refinement : Rational) = (4 : Rational) ^ chosen.stage := by
    unfold refinement floor
    rw [Nat.pow_mul, show (2 : Nat) ^ 2 = 4 by decide +kernel]
    exact NatCast.pow 4 chosen.stage
  rw [count, ← quarterRadius, ← chosen.allowance_eq]
  exact chosen.accurate

end OrdinaryDepth

namespace BoundaryAllocation

variable {depthFloor : Nat} {initial : Vec Canonical 2} {request : AccuracyRequest}
  (allocation : BoundaryAllocation safe zero one depthFloor initial request)

/-- The actual selected ordinary quotient refinement meets the shared dyadic depth floor.

The same original coarse axis count divides the common base count before
any doubling. The positive base quotient can thus only increase the
selected power of two in the matched refinement.
-/
theorem dyadicFloor_le (horizontalFirst trailing : Bool) :
    2 ^ depthFloor ≤ allocation.count / (allocation.coarse.get horizontalFirst trailing).val := by
  let axisCount := (allocation.coarse.get horizontalFirst trailing).val
  let baseCount := refinedCount zero one allocation.multiplier
  let factor : Nat := 2 ^ allocation.selection.stage
  have baseDivides := allocation.coarse.dvd_refinedCount zero one horizontalFirst trailing 0
  rw [Nat.pow_zero, Nat.mul_one, ← allocation.multiplier_eq] at baseDivides
  have basePositive := refinedCount_positive zero one allocation.multiplier_positive
  have axisPositive : 0 < axisCount := by
    change 0 < (allocation.coarse.get horizontalFirst trailing).val
    exact (allocation.coarse.get horizontalFirst trailing).property.symm ▸ Euler.intervalCount_positive 2 _ _
  have count : allocation.count = baseCount * factor :=
    allocation.count_eq.trans (Nat.mul_assoc _ _ _).symm
  have axisLe := Divisibility.le_of_dvd basePositive baseDivides
  calc
    _ ≤ factor := Nat.pow_le_pow_right (by decide +kernel) allocation.selection.lower
    _ = axisCount * factor / axisCount := (Division.mul_div_cancel_left factor axisPositive).symm
    _ ≤ _ := Division.div_le_div_right ((Nat.mul_le_mul_right factor axisLe).trans_eq count.symm) axisCount

end BoundaryAllocation

/-- The requested bound holds for the two actual ordinary endpoints once all original caches are prepared at the floor.

The selected middle comparison and both path-scale payments have their
explicit shares. The supplied initial norm upper bound is used for both
actual ordinary executions.
-/
theorem ordinaryAtFloor_lt {cached : BoundaryCoarse safe} {bound : Rational} {request : AccuracyRequest}
    (chosen : OrdinaryDepth cached bound request) {initial : Vec Canonical 2}
    (bounded : Norm.vector initial ≤ bound) {depthFloor : Nat}
    (allocation : BoundaryAllocation safe zero one depthFloor initial (boundaryShare request))
    (sameCoarse : allocation.coarse = cached) (paidDepth : chosen.floor ≤ depthFloor)
    {horizontalRefinement verticalRefinement : Nat} {horizontalPositive : 0 < horizontalRefinement}
    {verticalPositive : 0 < verticalRefinement}
    (horizontal : (orientation.boundaryPath box true (safe true false) (safe true true)).ConnectionPreparation
      horizontalRefinement horizontalPositive initial)
    (vertical : (orientation.boundaryPath box false (safe false false) (safe false true)).ConnectionPreparation
      verticalRefinement verticalPositive initial)
    (horizontalFloor : chosen.refinement ≤ horizontalRefinement)
    (verticalFloor : chosen.refinement ≤ verticalRefinement)
    (matchedHorizontal : BoundaryPreparation allocation.coarse allocation.count true initial)
    (matchedVertical : BoundaryPreparation allocation.coarse allocation.count false initial) :
    Norm.vector (zipWith (· - ·) horizontal.value vertical.value) < request.tolerance := by
  have later : chosen.refinement ≤ 2 ^ depthFloor := Nat.pow_le_pow_right (by decide +kernel) paidDepth
  have first := ordinaryBoundaryAllowance_le_scale allocation.coarse true horizontal matchedHorizontal
    chosen.refinement_positive horizontalFloor (later.trans (allocation.dyadicFloor_le true false))
    (later.trans (allocation.dyadicFloor_le true true)) bound bounded
  have last := ordinaryBoundaryAllowance_le_scale allocation.coarse false vertical matchedVertical
    chosen.refinement_positive verticalFloor (later.trans (allocation.dyadicFloor_le false false))
    (later.trans (allocation.dyadicFloor_le false true)) bound bounded
  have both :
      ordinaryBoundaryAllowance horizontal matchedHorizontal + ordinaryBoundaryAllowance vertical matchedVertical ≤
        ordinaryScale cached bound / (chosen.refinement : Rational) := by
    refine (add_le_add_direct first last).trans_eq ?_
    rw [sameCoarse]
    unfold ordinaryScale
    simp only [Field.div_eq_mul_inv_direct]
    ring1
  have localPaid := both.trans_lt chosen.accurate_at_refinement
  have combined := allocation.ordinary_difference_le horizontal vertical matchedHorizontal matchedVertical
  have four : (0 : Rational) < 4 := by decide +kernel
  calc
    _ ≤ 4 * (ordinaryBoundaryAllowance horizontal matchedHorizontal + (boundaryShare request).tolerance +
        ordinaryBoundaryAllowance vertical matchedVertical) := combined
    _ = 4 * ((ordinaryBoundaryAllowance horizontal matchedHorizontal +
        ordinaryBoundaryAllowance vertical matchedVertical) + (boundaryShare request).tolerance) := by ring1
    _ < 4 * ((boundaryShare request).tolerance + (boundaryShare request).tolerance) :=
      mul_lt_mul_of_pos_left_direct four (add_lt_add_right_direct localPaid _)
    _ = request.tolerance := by
      unfold boundaryShare AccuracyRequest.divide
      change 4 * (request.tolerance / 8 + request.tolerance / 8) = request.tolerance
      calc
        _ = (request.tolerance / 8) * 8 := by simp only [Field.div_eq_mul_inv_direct]; ring1
        _ = _ := Field.div_mul_cancel_of_ne _ _ (by decide +kernel)

section

-- Generate projections with the original signed path indices kept opaque.
attribute [local irreducible] Orientation.boundaryPath Orientation.boundaryAxis

set_option genInjectivity false in
/-- A requested comparison retains both original ordinary paths and both actual matched boundary caches.

It also keeps the original coarse bank, the dyadic ordinary selection and
the exact same allocation consumed by the two matched ordinary routes.
-/
structure OrdinaryAgreement (safe : BoundarySafety box orientation) (zero : Box.OutsideSide.Prepared box 0)
    (one : Box.OutsideSide.Prepared box 1) (initial : Vec Canonical 2) (bound : Rational)
    (request : AccuracyRequest) (horizontalExtra verticalExtra : Nat := 0) where
  /-- The original four coarse selections shared by both ordinary paths. -/
  coarse : BoundaryCoarse safe
  /-- The original finite depth selection on the two ordinary path scales. -/
  depth : OrdinaryDepth coarse bound request
  /-- The exact common rectangle allocation at that selected floor. -/
  allocation : BoundaryAllocation safe zero one depth.floor initial (boundaryShare request)
  /-- The horizontal-first safe-path execution at its own later ordinary refinement. -/
  horizontal : (orientation.boundaryPath box true (safe true false) (safe true true)).ConnectionPreparation
    (depth.refinement + horizontalExtra) (depth.later_positive horizontalExtra) initial
  /-- The vertical-first safe-path execution at its own later ordinary refinement. -/
  vertical : (orientation.boundaryPath box false (safe false false) (safe false true)).ConnectionPreparation
    (depth.refinement + verticalExtra) (depth.later_positive verticalExtra) initial
  /-- The actual matched horizontal-first pair on the common count. -/
  matchedHorizontal : BoundaryPreparation allocation.coarse allocation.count true initial
  /-- The actual matched vertical-first pair on the same common count. -/
  matchedVertical : BoundaryPreparation allocation.coarse allocation.count false initial
  /-- The two original ordinary endpoints meet the supplied strict squared-error request. -/
  accurate : Norm.vector (zipWith (· - ·) horizontal.value vertical.value) < request.tolerance

end

/-- Execute the original ordinary factories and matched routes from one already selected ordinary depth. -/
def prepareOrdinaryAgreementFromDepth {cached : BoundaryCoarse safe} {bound : Rational} {request : AccuracyRequest}
    (chosen : OrdinaryDepth cached bound request) (zero : Box.OutsideSide.Prepared box 0)
    (one : Box.OutsideSide.Prepared box 1) (initial : Vec Canonical 2)
    (bounded : Norm.vector initial ≤ bound) (horizontalExtra verticalExtra : Nat := 0) :
    OrdinaryAgreement safe zero one initial bound request horizontalExtra verticalExtra :=
  let allocation := allocateBoundaryFromCoarse cached zero one chosen.floor initial (boundaryShare request)
  let horizontal := cached.prepareOrdinary true (chosen.refinement + horizontalExtra)
    (chosen.later_positive horizontalExtra) initial
  let vertical := cached.prepareOrdinary false (chosen.refinement + verticalExtra)
    (chosen.later_positive verticalExtra) initial
  let matched := allocation.prepareBoth
  ⟨cached, chosen, allocation, horizontal, vertical, matched.1, matched.2.val,
    ordinaryAtFloor_lt chosen bounded allocation (allocateBoundaryFromCoarse_coarse _ _ _ _ _ _)
      (Nat.le_refl _) horizontal vertical (Nat.le_add_right _ _) (Nat.le_add_right _ _) matched.1 matched.2.val⟩

/-- Compute and pay a positive request for the actual two ordinary rectangle boundary executions.

Select all four original coarse counts once. Compute the ordinary floor
from the supplied initial norm bound before either ordinary path executes,
then add the two supplied offsets to that floor for the ordinary paths.
The matched rectangle uses the same floor and retained coarse bank.
-/
def prepareOrdinaryAgreement (safe : BoundarySafety box orientation) (zero : Box.OutsideSide.Prepared box 0)
    (one : Box.OutsideSide.Prepared box 1) (initial : Vec Canonical 2) (bound : Rational)
    (bounded : Norm.vector initial ≤ bound) (request : AccuracyRequest)
    (horizontalExtra verticalExtra : Nat := 0) :
    OrdinaryAgreement safe zero one initial bound request horizontalExtra verticalExtra :=
  let cached := BoundaryCoarse.select safe
  let chosen := selectOrdinaryDepth cached bound ((Norm.vector_nonnegative initial).trans bounded) request
  prepareOrdinaryAgreementFromDepth chosen zero one initial bounded horizontalExtra verticalExtra

end Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle

end
