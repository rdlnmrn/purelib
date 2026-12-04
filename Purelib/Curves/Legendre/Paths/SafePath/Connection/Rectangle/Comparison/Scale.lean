module

public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle.Comparison
-- The pointwise bound below reduces Comparison's retained ordinary-boundary allowance.
public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Refinement
import Purelib.Algebra.Recurrence.Affine.Constant
import Purelib.Calculus.Linear.Euler.Schedule
import Purelib.Curves.Legendre.Paths.AxisSegment.Connection.Refinement
import Purelib.Curves.Legendre.Paths.AxisSegment.Connection.Reverse
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Read the original ordinary path scales from the four retained coarse counts -/

public section

namespace Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle

open Purelib.Algebra.Recurrence
open Purelib.Calculus.Linear
open Purelib.Curves.Legendre.Paths.AxisSegment
open Purelib.Curves.Legendre.Paths.SafePath.ConnectionPreparation (refinementCharge refinementCharge_nonnegative)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian

variable {box : Box} {orientation : Orientation} {safe : BoundarySafety box orientation}

/-- The original axis amplification expressed using its retained coarse count. -/
private def axisGrowth (coarse : Nat) : Rational :=
  Affine.iterate (fun _ => 2) (fun _ => 0) 1 coarse

/-- The original coarse-count amplification is nonnegative. -/
private theorem axisGrowth_nonnegative (coarse : Nat) : 0 ≤ axisGrowth coarse :=
  Affine.iterate_nonnegative _ _ _ _ (by decide +kernel) (fun _ _ => by decide +kernel) (fun _ _ => by decide +kernel)

/-- Apply the original two axis updates with the displayed coarse counts and initial bound. -/
private def scaleFromCounts (safe : BoundarySafety box orientation) (horizontalFirst : Bool)
    (bound : Rational) (first last : Nat) : Rational :=
  let firstGrowth := axisGrowth first
  let lastGrowth := axisGrowth last
  let firstBound := firstGrowth * bound
  let firstCharge := refinementCharge first firstGrowth
    (safe horizontalFirst false).connectionRefinementDefectFactor firstBound 0
  refinementCharge last lastGrowth
    (safe horizontalFirst true).connectionRefinementDefectFactor (lastGrowth * firstBound) firstCharge

/-- Read the existing ordered path refinement scale directly from its two original coarse counts.

The same original update is used in both steps. The scope retains the
caller’s original safety certificates and its initial quadrance ceiling.
No reference Euler trace is executed to find the scale.
-/
def ordinaryPathScale (cached : BoundaryCoarse safe) (horizontalFirst : Bool) (bound : Rational) : Rational :=
  scaleFromCounts safe horizontalFirst bound (cached.get horizontalFirst false).val
    (cached.get horizontalFirst true).val

/-- The original path scale at any retained ordinary refinement reads exactly the cached two-coarse update. -/
theorem ordinaryPathScale_eq (cached : BoundaryCoarse safe) (horizontalFirst : Bool)
    {refinement : Nat} {positive : 0 < refinement} {initial : Vec Canonical 2}
    (ordinary : (orientation.boundaryPath box horizontalFirst (safe horizontalFirst false)
      (safe horizontalFirst true)).ConnectionPreparation refinement positive initial) (bound : Rational) :
    ordinary.refinementScale bound 0 = ordinaryPathScale cached horizontalFirst bound := by
  unfold Orientation.boundaryPath at ordinary
  have first := ordinary.head.coarse_eq.trans (cached.get horizontalFirst false).property.symm
  have last := ordinary.tail.head.coarse_eq.trans (cached.get horizontalFirst true).property.symm
  refine (ConnectionPreparation.refinementScale_two ordinary bound 0).trans ?_
  exact congrArg₂ (scaleFromCounts safe horizontalFirst bound) first last

/-- The two original coarse updates produce a nonnegative charge from a nonnegative initial bound. -/
theorem ordinaryPathScale_nonnegative (cached : BoundaryCoarse safe) (horizontalFirst : Bool)
    {bound : Rational} (nonnegative : 0 ≤ bound) : 0 ≤ ordinaryPathScale cached horizontalFirst bound := by
  unfold ordinaryPathScale scaleFromCounts
  dsimp only
  have firstGrowth := axisGrowth_nonnegative (cached.get horizontalFirst false).val
  have lastGrowth := axisGrowth_nonnegative (cached.get horizontalFirst true).val
  have firstBound := mul_nonneg_direct firstGrowth nonnegative
  have firstCharge := refinementCharge_nonnegative (cached.get horizontalFirst false).val firstGrowth
    (safe horizontalFirst false).connectionRefinementDefectFactor_nonnegative firstBound (Order.Basic.le_refl _)
  exact refinementCharge_nonnegative _ lastGrowth
    (safe horizontalFirst true).connectionRefinementDefectFactor_nonnegative
    (mul_nonneg_direct lastGrowth firstBound) firstCharge

/-- Construct the original two-axis safe-path cache using the already retained coarse count on each axis.

Both axes still execute their ordinary factory at the supplied common
refinement. The second starts from the actual retained first endpoint.
-/
def BoundaryCoarse.prepareOrdinary (cached : BoundaryCoarse safe) (horizontalFirst : Bool)
    (refinement : Nat) (positive : 0 < refinement) (initial : Vec Canonical 2) :
    (orientation.boundaryPath box horizontalFirst (safe horizontalFirst false)
      (safe horizontalFirst true)).ConnectionPreparation refinement positive initial :=
  let first := (safe horizontalFirst false).prepareConnectionFromCoarse
    (cached.get horizontalFirst false) refinement positive initial
  let last := (safe horizontalFirst true).prepareConnectionFromCoarse
    (cached.get horizontalFirst true) refinement positive first.value
  ⟨⟨first, (safe horizontalFirst false).prepareConnectionFromCoarse_eq _ _ _ _⟩,
    ⟨⟨last, (safe horizontalFirst true).prepareConnectionFromCoarse_eq _ _ _ _⟩, ⟨last.value, rfl⟩⟩⟩

/-- The original endpoint scale increases with its Taylor factor at a fixed retained coarse count. -/
private theorem endpointScale_mono (coarse : Nat) {small large : Rational} (order : small ≤ large) :
    Euler.endpointScale coarse small ≤ Euler.endpointScale coarse large :=
  mul_le_mul_of_nonneg_left_direct order
    (mul_nonneg_direct (by decide +kernel) (Euler.doublingResponse_nonnegative coarse))

/-- Two reciprocals of refinements above one floor pay twice the bounded charge on that floor. -/
private theorem two_divisions_le {floor first last : Nat} (positive : 0 < floor)
    (firstFloor : floor ≤ first) (lastFloor : floor ≤ last) {scale bound : Rational}
    (nonnegative : 0 ≤ scale) (paid : scale ≤ bound) :
    scale / (first : Rational) + scale / (last : Rational) ≤ 2 * (bound / (floor : Rational)) := by
  have floorPositive := Cast.Order.natCast_pos_direct positive
  have sameDenominator : scale / (floor : Rational) ≤ bound / (floor : Rational) :=
    mul_le_mul_of_nonneg_right_direct paid (Order.Field.inv_pos_direct floorPositive).le
  have firstPaid := (Order.Field.div_le_div_of_nonneg_left_direct nonnegative floorPositive
    (Cast.Order.natCast_le_direct firstFloor)).trans sameDenominator
  have lastPaid := (Order.Field.div_le_div_of_nonneg_left_direct nonnegative floorPositive
    (Cast.Order.natCast_le_direct lastFloor)).trans sameDenominator
  exact (add_le_add_direct firstPaid lastPaid).trans_eq (by ring1)

/-- A common refinement floor pays the existing ordinary-to-matched allowance using the retained path scale.

The bound may exceed the norm of the actual initial vector. Its propagation
uses the exact first-axis amplification before charging the original
trailing axis. The three refinements are the original ordinary one and
the two actual quotient refinements in the matched route.
-/
theorem ordinaryBoundaryAllowance_le_scale (cached : BoundaryCoarse safe) (horizontalFirst : Bool)
    {floor refinement count : Nat} {positive : 0 < refinement} {initial : Vec Canonical 2}
    (ordinary : (orientation.boundaryPath box horizontalFirst (safe horizontalFirst false)
      (safe horizontalFirst true)).ConnectionPreparation refinement positive initial)
    (matched : BoundaryPreparation cached count horizontalFirst initial)
    (floorPositive : 0 < floor) (ordinaryFloor : floor ≤ refinement)
    (leadingFloor : floor ≤ count / (cached.get horizontalFirst false).val)
    (trailingFloor : floor ≤ count / (cached.get horizontalFirst true).val)
    (bound : Rational) (bounded : Norm.vector initial ≤ bound) :
    ordinaryBoundaryAllowance ordinary matched ≤
      4 * ordinaryPathScale cached horizontalFirst bound / (floor : Rational) := by
  unfold Orientation.boundaryPath at ordinary
  let first := ordinary.head
  let last := ordinary.tail.head
  let firstBound := first.amplification * bound
  let lastBound := last.amplification * firstBound
  let firstScale := Euler.endpointScale first.coarse ((safe horizontalFirst false).connectionRefinementDefectFactor *
    firstBound)
  let lastScale := Euler.endpointScale last.coarse ((safe horizontalFirst true).connectionRefinementDefectFactor *
    lastBound)
  have prefixBound := first.prefix_norm_le positive first.count (Nat.le_refl _)
  rw [← first.value_eq] at prefixBound
  have atJunction : Norm.vector first.value ≤ firstBound :=
    prefixBound.trans (mul_le_mul_of_nonneg_left_direct bounded first.amplification_nonnegative)
  have firstPaid : Euler.endpointScale first.coarse first.refinementFactor ≤ firstScale :=
    endpointScale_mono _ (mul_le_mul_of_nonneg_left_direct
      (mul_le_mul_of_nonneg_left_direct bounded first.amplification_nonnegative)
      (safe horizontalFirst false).connectionRefinementDefectFactor_nonnegative)
  have lastPaid : Euler.endpointScale last.coarse last.refinementFactor ≤ lastScale :=
    endpointScale_mono _ (mul_le_mul_of_nonneg_left_direct
      (mul_le_mul_of_nonneg_left_direct atJunction last.amplification_nonnegative)
      (safe horizontalFirst true).connectionRefinementDefectFactor_nonnegative)
  have firstNonnegative := Euler.endpointScale_nonnegative first.coarse _ first.refinementFactor_nonnegative
  have lastNonnegative := Euler.endpointScale_nonnegative last.coarse _ last.refinementFactor_nonnegative
  have firstTerms := two_divisions_le floorPositive ordinaryFloor leadingFloor firstNonnegative firstPaid
  have lastTerms := two_divisions_le floorPositive ordinaryFloor trailingFloor lastNonnegative lastPaid
  have sameGrowth : matched.trailing.amplification = last.amplification := by
    unfold Safe.ConnectionPreparation.amplification
    rewrite [matched.trailing.coarse_eq, last.coarse_eq]
    rfl
  have reads : ordinaryPathScale cached horizontalFirst bound =
      4 * last.amplification * firstScale + 2 * lastScale := by
    refine (ordinaryPathScale_eq cached horizontalFirst ordinary bound).symm.trans
      ((ConnectionPreparation.refinementScale_two ordinary bound 0).trans ?_)
    change refinementCharge last.coarse last.amplification
      (safe horizontalFirst true).connectionRefinementDefectFactor lastBound
      (refinementCharge first.coarse first.amplification
        (safe horizontalFirst false).connectionRefinementDefectFactor firstBound 0) = _
    unfold refinementCharge
    change 2 * (last.amplification * (2 * (first.amplification * 0 + firstScale)) + lastScale) = _
    ring1
  unfold ordinaryBoundaryAllowance
  rw [sameGrowth, reads]
  have two : (0 : Rational) ≤ 2 := by decide +kernel
  refine (mul_le_mul_of_nonneg_left_direct (add_le_add_direct
    (mul_le_mul_of_nonneg_left_direct lastTerms two)
    (mul_le_mul_of_nonneg_left_direct (mul_le_mul_of_nonneg_left_direct firstTerms two)
      last.amplification_nonnegative)) two).trans ?_
  apply le_of_sub_nonneg_direct
  have leftover : 0 ≤ 8 * last.amplification * firstScale / (floor : Rational) :=
    Order.Field.div_nonneg_direct (mul_nonneg_direct (mul_nonneg_direct (by decide +kernel)
      last.amplification_nonnegative) (firstNonnegative.trans firstPaid))
      (Cast.Order.natCast_pos_direct floorPositive).le
  exact leftover.trans_eq (by simp only [Field.div_eq_mul_inv_direct]; ring1)

end Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle

end
