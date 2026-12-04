module

public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle.Boundary.Orientation
public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle.Dyadic
import Purelib.Calculus.Linear.Euler.Intervals
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Divisibility
import Purelib.Data.Nat.LCM
import Purelib.LinearAlgebra.Gaussian.Norm

open Purelib.Data.Rat (AccuracyRequest)
/-! # One dyadic rectangle grid matching all four original ordinary-axis grids -/

public section

namespace Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle

open Purelib.Calculus.Linear
open Purelib.Curves.Legendre.Paths.AxisSegment
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Nat
open Purelib.Data.Vector (zipWith)
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian

variable {box : Box} {orientation : Orientation}

/-- Each of the four original boundary axes has its own supplied safety owner. -/
abbrev BoundarySafety (box : Box) (orientation : Orientation := Orientation.increasing) :=
  (horizontalFirst trailing : Bool) → AxisSegment.Safe (orientation.boundaryAxis box horizontalFirst trailing)

/-- The original coarse-count subtype accepted by the ordinary axis executor. -/
abbrev AxisCoarse {first last : Canonical} {axis : AxisSegment first last} (safe : AxisSegment.Safe axis) :=
  {count : Nat // count = Euler.intervalCount 2 safe.connectionCoefficientCeiling
    safe.connectionCoefficientCeiling_nonnegative}

section

-- Generate projections with the original signed axis indices kept opaque.
attribute [local irreducible] Orientation.boundaryAxis Orientation.boundaryStart Orientation.boundaryFinish

set_option genInjectivity false in
/-- Retain each original ordinary interval selector on its own boundary axis.

Both orders use their supplied safety owners and both original axes. The
four cached counts are selected before any refined Euler execution.
-/
structure BoundaryCoarse (safe : BoundarySafety box orientation) where
  /-- The horizontal-first order's leading axis interval count. -/
  horizontalLeading : AxisCoarse (safe true false)
  /-- The horizontal-first order's trailing axis interval count. -/
  horizontalTrailing : AxisCoarse (safe true true)
  /-- The vertical-first order's leading axis interval count. -/
  verticalLeading : AxisCoarse (safe false false)
  /-- The vertical-first order's trailing axis interval count. -/
  verticalTrailing : AxisCoarse (safe false true)

end

namespace BoundaryCoarse

variable {safe : BoundarySafety box orientation}

/-- Call each of the four original interval selectors once, before any Euler execution. -/
def select (safe : BoundarySafety box orientation) : BoundaryCoarse safe :=
  let coarse {first last : Canonical} {axis : AxisSegment first last} (owner : AxisSegment.Safe axis) :
      AxisCoarse owner :=
    ⟨Euler.intervalCount 2 owner.connectionCoefficientCeiling owner.connectionCoefficientCeiling_nonnegative, rfl⟩
  ⟨coarse (safe true false), coarse (safe true true), coarse (safe false false), coarse (safe false true)⟩

/-- Read the same retained ordinary coarse count at its original oriented position. -/
def get (cached : BoundaryCoarse safe) : (horizontalFirst trailing : Bool) → AxisCoarse (safe horizontalFirst trailing)
  | false, false => cached.verticalLeading
  | false, true => cached.verticalTrailing
  | true, false => cached.horizontalLeading
  | true, true => cached.horizontalTrailing

/-- The exact original interval selection for an ordinary axis is positive. -/
private theorem axisCoarse_positive {first last : Canonical} {axis : AxisSegment first last}
    {safeAxis : AxisSegment.Safe axis} (cached : AxisCoarse safeAxis) : 0 < cached.val :=
  cached.property.symm ▸ Euler.intervalCount_positive 2 _ _

/-- Use the original constructive least common multiples to share the four ordinary counts. -/
def common (cached : BoundaryCoarse safe) : Nat :=
  LCM.lcm (LCM.lcm cached.horizontalLeading.val cached.horizontalTrailing.val)
    (LCM.lcm cached.verticalLeading.val cached.verticalTrailing.val)

/-- All four original ordinary coarse counts divide their common count. -/
theorem dvd_common (cached : BoundaryCoarse safe) (horizontalFirst trailing : Bool) :
    (cached.get horizontalFirst trailing).val ∣ cached.common := by
  cases horizontalFirst
  · cases trailing
    · exact Divisibility.trans (LCM.left_dvd_lcm _ _) (LCM.right_dvd_lcm _ _)
    · exact Divisibility.trans (LCM.right_dvd_lcm _ _) (LCM.right_dvd_lcm _ _)
  · cases trailing
    · exact Divisibility.trans (LCM.left_dvd_lcm _ _) (LCM.left_dvd_lcm _ _)
    · exact Divisibility.trans (LCM.right_dvd_lcm _ _) (LCM.left_dvd_lcm _ _)

/-- A common count of the four positive ordinary axis selections is positive. -/
theorem common_positive (cached : BoundaryCoarse safe) : 0 < cached.common :=
  LCM.lcm_pos (LCM.lcm_pos (axisCoarse_positive cached.horizontalLeading)
    (axisCoarse_positive cached.horizontalTrailing))
    (LCM.lcm_pos (axisCoarse_positive cached.verticalLeading) (axisCoarse_positive cached.verticalTrailing))

variable (zero : Box.OutsideSide.Prepared box 0) (one : Box.OutsideSide.Prepared box 1)

/-- The factor extends the original rectangle coarse count to the common multiple of all five counts. -/
def multiplier (cached : BoundaryCoarse safe) : Nat :=
  let rectangle := coarseCount zero one
  LCM.lcm rectangle cached.common / rectangle

/-- The original rectangle coarse count is positive. -/
private theorem rectangleCoarse_positive : 0 < coarseCount zero one := Euler.intervalCount_positive 2 _ _

/-- The computed base multiplier is positive, even when the rectangle count already pays all ordinary counts. -/
theorem multiplier_positive (cached : BoundaryCoarse safe) : 0 < cached.multiplier zero one :=
  Division.div_pos (Divisibility.le_of_dvd
    (LCM.lcm_pos (rectangleCoarse_positive zero one) cached.common_positive) (LCM.left_dvd_lcm _ _))
    (rectangleCoarse_positive zero one)

/-- The original rectangle coarse count times the retained multiplier is exactly the original common multiple. -/
theorem multiplier_count (cached : BoundaryCoarse safe) :
    refinedCount zero one (cached.multiplier zero one) = LCM.lcm (coarseCount zero one) cached.common := by
  unfold refinedCount multiplier
  exact (Nat.mul_comm _ _).trans (Division.div_mul_cancel (LCM.left_dvd_lcm _ _))

/-- Each original axis count divides every dyadic refinement of the selected common base grid. -/
theorem dvd_refinedCount (cached : BoundaryCoarse safe) (horizontalFirst trailing : Bool) (depth : Nat) :
    (cached.get horizontalFirst trailing).val ∣
      refinedCount zero one (cached.multiplier zero one * 2 ^ depth) := by
  have count : refinedCount zero one (cached.multiplier zero one * 2 ^ depth) =
      refinedCount zero one (cached.multiplier zero one) * 2 ^ depth := (Nat.mul_assoc _ _ _).symm
  rw [count, multiplier_count]
  exact Divisibility.mul_right
    (Divisibility.trans (cached.dvd_common horizontalFirst trailing) (LCM.right_dvd_lcm _ _)) _

end BoundaryCoarse

variable {safe : BoundarySafety box orientation}

section

attribute [local irreducible] Orientation.boundaryAxis Orientation.boundaryStart Orientation.boundaryFinish

set_option genInjectivity false in
/-- Both ordinary Euler caches on their common original rectangle count.

The trailing cache starts at the literal leading endpoint. Their supplied
safety owners and cached coarse counts still determine both ordinary
refinement multipliers.
-/
structure BoundaryPreparation (cached : BoundaryCoarse safe) (count : Nat)
    (horizontalFirst : Bool) (initial : Vec Canonical 2) where
  /-- The original leading axis preparation on the exact quotient refinement. -/
  leading : (safe horizontalFirst false).ConnectionPreparation
    (count / (cached.get horizontalFirst false).val) initial
  /-- The original trailing axis preparation consuming the retained leading endpoint. -/
  trailing : (safe horizontalFirst true).ConnectionPreparation
    (count / (cached.get horizontalFirst true).val) leading.value
  /-- The leading preparation has exactly the common rectangle count. -/
  leading_count : leading.count = count
  /-- The trailing preparation has exactly the same common rectangle count. -/
  trailing_count : trailing.count = count

end

namespace BoundaryPreparation

variable {cached : BoundaryCoarse safe} {count : Nat} {horizontalFirst : Bool} {initial : Vec Canonical 2}

/-- The leading preparation reads the original selected coarse count of the leading safety owner. -/
theorem leading_coarse (prepared : BoundaryPreparation cached count horizontalFirst initial) :
    prepared.leading.coarse = (cached.get horizontalFirst false).val :=
  prepared.leading.coarse_eq.trans (cached.get horizontalFirst false).property.symm

/-- The trailing preparation reads the original selected coarse count of the trailing safety owner. -/
theorem trailing_coarse (prepared : BoundaryPreparation cached count horizontalFirst initial) :
    prepared.trailing.coarse = (cached.get horizontalFirst true).val :=
  prepared.trailing.coarse_eq.trans (cached.get horizontalFirst true).property.symm

/-- The signed boundary route endpoint is the literal trailing ordinary cache reading. -/
theorem orientedEndpoint_eq (prepared : BoundaryPreparation cached count horizontalFirst initial) :
    orientation.endpoint box (boundaryRoute count horizontalFirst) initial = prepared.trailing.value :=
  orientation.boundaryEndpoint_eq_preparations box (prepared.leading_count ▸ prepared.leading.count_positive)
    horizontalFirst initial prepared.leading prepared.trailing prepared.leading_count prepared.trailing_count

/-- The original increasing boundary route endpoint is the literal trailing ordinary cache reading. -/
theorem endpoint_eq {safe : BoundarySafety box} {cached : BoundaryCoarse safe} {count : Nat}
    {horizontalFirst : Bool} {initial : Vec Canonical 2}
    (prepared : BoundaryPreparation cached count horizontalFirst initial) :
    endpoint box (boundaryRoute count horizontalFirst) initial = prepared.trailing.value :=
  (endpoint_eq_increasing box (boundaryRoute count horizontalFirst) initial).trans prepared.orientedEndpoint_eq

end BoundaryPreparation

namespace BoundaryCoarse

/-- Run the original axis executor once from its already retained coarse selection and an exact divisible count. -/
private def prepareAxis {first last : Canonical} {axis : AxisSegment first last} {safeAxis : AxisSegment.Safe axis}
    (coarse : AxisCoarse safeAxis) (count : Nat) (positive : 0 < count) (divides : coarse.val ∣ count)
    (initial : Vec Canonical 2) :
    {prepared : safeAxis.ConnectionPreparation (count / coarse.val) initial // prepared.count = count} :=
  let refinement := count / coarse.val
  let prepared := safeAxis.prepareConnectionFromCoarse coarse refinement
    (Division.div_pos (Divisibility.le_of_dvd positive divides) (axisCoarse_positive coarse)) initial
  ⟨prepared, prepared.count_eq.trans ((congrArg (· * refinement) coarse.property.symm).trans
    ((Nat.mul_comm _ _).trans (Division.div_mul_cancel divides)))⟩

/-- Execute one original boundary order on the shared count, using each of its two cached coarse selections once. -/
def prepare (cached : BoundaryCoarse safe) (count : Nat) (positive : 0 < count)
    (horizontalFirst : Bool) (divides : ∀ trailing : Bool, (cached.get horizontalFirst trailing).val ∣ count)
    (initial : Vec Canonical 2) : BoundaryPreparation cached count horizontalFirst initial :=
  let leading := prepareAxis (cached.get horizontalFirst false) count positive (divides false) initial
  let trailing := prepareAxis (cached.get horizontalFirst true) count positive (divides true) leading.val.value
  ⟨leading.val, trailing.val, leading.property, trailing.property⟩

end BoundaryCoarse

set_option genInjectivity false in
/-- The original four coarse selections and one computed common dyadic grid.

The base multiplier and the final count are retained before either route
runs. All four ordinary axes read that same count from this allocation.
-/
structure BoundaryAllocation (safe : BoundarySafety box orientation) (zero : Box.OutsideSide.Prepared box 0)
    (one : Box.OutsideSide.Prepared box 1) (depthFloor : Nat)
    (initial : Vec Canonical 2) (request : AccuracyRequest) where
  /-- The actual four original ordinary coarse counts. -/
  coarse : BoundaryCoarse safe
  /-- The retained positive additional multiplier on the rectangle's base grid. -/
  multiplier : Nat
  /-- The multiplier uses the same cached ordinary counts and the original rectangle count. -/
  multiplier_eq : multiplier = coarse.multiplier zero one
  /-- The original finite dyadic search on the same multiplier and request. -/
  selection : BoundarySelection zero one multiplier depthFloor initial request
  /-- The common number of original steps along each ordinary boundary side. -/
  count : Nat
  /-- The common count is the displayed selected rectangle refinement. -/
  count_eq : count = refinedCount zero one selection.refinement

/-- Choose one paid common grid from the same four already retained ordinary coarse counts.

The rectangle search receives the actual computed compatible multiplier.
No Euler trace runs during allocation. Both route executions can consume
the same retained multiplier, selection, count and original coarse bank.
-/
def allocateBoundaryFromCoarse {safe : BoundarySafety box orientation} (coarse : BoundaryCoarse safe)
    (zero : Box.OutsideSide.Prepared box 0) (one : Box.OutsideSide.Prepared box 1) (depthFloor : Nat)
    (initial : Vec Canonical 2) (request : AccuracyRequest) :
    BoundaryAllocation safe zero one depthFloor initial request :=
  let multiplier := coarse.multiplier zero one
  let selection := selectBoundary zero one multiplier (coarse.multiplier_positive zero one) depthFloor initial request
  ⟨coarse, multiplier, rfl, selection, refinedCount zero one selection.refinement, rfl⟩

/-- Retain the same supplied four original coarse selections throughout common grid allocation. -/
theorem allocateBoundaryFromCoarse_coarse {safe : BoundarySafety box orientation} (coarse : BoundaryCoarse safe)
    (zero : Box.OutsideSide.Prepared box 0) (one : Box.OutsideSide.Prepared box 1) (depthFloor : Nat)
    (initial : Vec Canonical 2) (request : AccuracyRequest) :
    (allocateBoundaryFromCoarse coarse zero one depthFloor initial request).coarse = coarse := (rfl)

/-- Choose one paid common grid after caching all four original ordinary coarse counts. -/
def allocateBoundary (safe : BoundarySafety box orientation) (zero : Box.OutsideSide.Prepared box 0)
    (one : Box.OutsideSide.Prepared box 1) (depthFloor : Nat) (initial : Vec Canonical 2) (request : AccuracyRequest) :
    BoundaryAllocation safe zero one depthFloor initial request :=
  allocateBoundaryFromCoarse (BoundaryCoarse.select safe) zero one depthFloor initial request

namespace BoundaryAllocation

section Oriented

variable {zero : Box.OutsideSide.Prepared box 0} {one : Box.OutsideSide.Prepared box 1}
  {depthFloor : Nat} {initial : Vec Canonical 2} {request : AccuracyRequest}
  (allocation : BoundaryAllocation safe zero one depthFloor initial request)

/-- The allocation retains its positive computed additional multiplier. -/
theorem multiplier_positive : 0 < allocation.multiplier :=
  allocation.multiplier_eq.symm ▸ allocation.coarse.multiplier_positive zero one

/-- The shared grid count is positive for both original orders. -/
theorem count_positive : 0 < allocation.count :=
  allocation.count_eq.symm ▸ refinedCount_positive zero one
    (allocation.selection.refinement_positive allocation.multiplier_positive)

/-- The shared grid count is divisible by each actual retained ordinary coarse count. -/
theorem count_dvd (horizontalFirst trailing : Bool) :
    (allocation.coarse.get horizontalFirst trailing).val ∣ allocation.count := by
  rw [allocation.count_eq]
  change _ ∣ refinedCount zero one (allocation.multiplier * 2 ^ allocation.selection.stage)
  have count := congrArg (fun multiplier : Nat =>
    refinedCount zero one (multiplier * 2 ^ allocation.selection.stage)) allocation.multiplier_eq
  exact count.symm ▸ allocation.coarse.dvd_refinedCount zero one horizontalFirst trailing allocation.selection.stage

/-- Each original ordinary quotient refinement is positive at the retained common count. -/
theorem refinement_positive (horizontalFirst trailing : Bool) :
    0 < allocation.count / (allocation.coarse.get horizontalFirst trailing).val :=
  Division.div_pos (Divisibility.le_of_dvd allocation.count_positive (allocation.count_dvd horizontalFirst trailing))
    (BoundaryCoarse.axisCoarse_positive (allocation.coarse.get horizontalFirst trailing))

/-- Execute either actual ordinary boundary order on the retained common count.

The original executor consumes its own cached coarse count on each side
and initializes the trailing side with the literal leading endpoint.
-/
def prepare (horizontalFirst : Bool) :
    BoundaryPreparation allocation.coarse allocation.count horizontalFirst initial :=
  allocation.coarse.prepare allocation.count allocation.count_positive horizontalFirst
    (allocation.count_dvd horizontalFirst) initial

/-- The signed horizontal-first grid endpoint uses the retained terminal ordinary cache. -/
theorem orientedHorizontal_value_eq
    (prepared : BoundaryPreparation allocation.coarse allocation.count true initial) :
    let count := refinedCount zero one allocation.selection.refinement
    orientation.endpoint box (boundaryRoute count true) initial = prepared.trailing.value :=
  (congrArg (fun count : Nat => orientation.endpoint box (boundaryRoute count true) initial)
    allocation.count_eq.symm).trans prepared.orientedEndpoint_eq

/-- The signed vertical-first grid endpoint uses the retained terminal ordinary cache. -/
theorem orientedVertical_value_eq
    (prepared : BoundaryPreparation allocation.coarse allocation.count false initial) :
    let count := refinedCount zero one allocation.selection.refinement
    orientation.endpoint box (boundaryRoute count false) initial = prepared.trailing.value :=
  (congrArg (fun count : Nat => orientation.endpoint box (boundaryRoute count false) initial)
    allocation.count_eq.symm).trans prepared.orientedEndpoint_eq

/-- The two actual signed ordinary endings on the selected grid meet the strict squared-error request.

Each order keeps its original leading and trailing preparations. Their
four counts read the same selected rectangle count, whose signed sweep
uses the existing finite search allowance.
-/
theorem difference_lt
    (horizontalFirst : BoundaryPreparation allocation.coarse allocation.count true initial)
    (verticalFirst : BoundaryPreparation allocation.coarse allocation.count false initial) :
    Norm.vector (zipWith (· - ·) horizontalFirst.trailing.value verticalFirst.trailing.value) < request.tolerance := by
  let count := refinedCount zero one allocation.selection.refinement
  have paid := Orientation.boundaryPreparations_difference_le orientation box zero one
    allocation.selection.refinement (allocation.selection.refinement_positive allocation.multiplier_positive)
    initial horizontalFirst.leading horizontalFirst.trailing verticalFirst.leading verticalFirst.trailing
    (horizontalFirst.leading_count.trans allocation.count_eq) (horizontalFirst.trailing_count.trans allocation.count_eq)
    (verticalFirst.leading_count.trans allocation.count_eq) (verticalFirst.trailing_count.trans allocation.count_eq)
  calc
    _ ≤ endpointAllowance zero one initial * width count ^ 2 := paid
    _ = allocation.selection.allowance :=
      (boundaryScale_dyadic zero one allocation.multiplier allocation.selection.stage initial).trans
        allocation.selection.allowance_eq.symm
    _ < _ := allocation.selection.accurate

/-- Prepare the two original boundary orders once and retain the strict comparison of their actual endpoints. -/
def prepareBoth :
    (horizontal : BoundaryPreparation allocation.coarse allocation.count true initial) ×
      {vertical : BoundaryPreparation allocation.coarse allocation.count false initial //
        Norm.vector (zipWith (· - ·) horizontal.trailing.value vertical.trailing.value) < request.tolerance} :=
  let horizontal := allocation.prepare true
  let vertical := allocation.prepare false
  ⟨horizontal, vertical, allocation.difference_lt horizontal vertical⟩

end Oriented

section Increasing

variable {safe : BoundarySafety box}
  {zero : Box.OutsideSide.Prepared box 0} {one : Box.OutsideSide.Prepared box 1}
  {depthFloor : Nat} {initial : Vec Canonical 2} {request : AccuracyRequest}
  (allocation : BoundaryAllocation safe zero one depthFloor initial request)

/-- The chosen horizontal-first rectangle value is the original ordinary horizontal-first terminal cache. -/
theorem horizontal_value_eq
    (prepared : BoundaryPreparation allocation.coarse allocation.count true initial) :
    allocation.selection.values.1 = prepared.trailing.value :=
  allocation.selection.values_horizontal.trans
    ((congrArg (fun count : Nat => endpoint box (boundaryRoute count true) initial)
      allocation.count_eq.symm).trans prepared.endpoint_eq)

/-- The chosen vertical-first rectangle value is the original ordinary vertical-first terminal cache. -/
theorem vertical_value_eq
    (prepared : BoundaryPreparation allocation.coarse allocation.count false initial) :
    allocation.selection.values.2 = prepared.trailing.value :=
  allocation.selection.values_vertical.trans
    ((congrArg (fun count : Nat => endpoint box (boundaryRoute count false) initial)
      allocation.count_eq.symm).trans prepared.endpoint_eq)

end Increasing

end BoundaryAllocation

end Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle

end
