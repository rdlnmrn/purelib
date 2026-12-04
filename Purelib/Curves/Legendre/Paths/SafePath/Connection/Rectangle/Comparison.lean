module

public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle.Ordinary
public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle.Boundary.Refinement
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-! # Compare the two original ordinary safe-path executions through the matched rectangle -/

public section

namespace Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle

open Purelib.Algebra.FiniteSum.Fin (sumFin_congr)
open Purelib.Calculus.Linear
open Purelib.Curves.Legendre.Paths.AxisSegment
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_neg)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Vector (zipWith)
open Purelib.Data.Vector.Basic (zipWith_apply)
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian

/-- The actual original ordinary-to-matched allowance using both fine axis scales. -/
@[expose] def ordinaryBoundaryAllowance {box : Box} {orientation : Orientation} {safe : BoundarySafety box orientation}
    {horizontalFirst : Bool}
    {refinement count : Nat} {positive : 0 < refinement} {initial : Vec Canonical 2}
    {cached : BoundaryCoarse safe}
    (original : (orientation.boundaryPath box horizontalFirst (safe horizontalFirst false)
      (safe horizontalFirst true)).ConnectionPreparation refinement positive initial)
    (matched : BoundaryPreparation cached count horizontalFirst initial) : Rational :=
  let firstRefinement := count / (cached.get horizontalFirst false).val
  let lastRefinement := count / (cached.get horizontalFirst true).val
  let firstScale := Euler.endpointScale original.head.coarse original.head.refinementFactor
  let lastScale := Euler.endpointScale original.tail.head.coarse original.tail.head.refinementFactor
  2 * (2 * (lastScale / (refinement : Rational) + lastScale / (lastRefinement : Rational)) +
    matched.trailing.amplification * (2 * (firstScale / (refinement : Rational) +
      firstScale / (firstRefinement : Rational))))

namespace BoundaryAllocation

variable {box : Box} {orientation : Orientation} {safe : BoundarySafety box orientation}
    {zero : Box.OutsideSide.Prepared box 0} {one : Box.OutsideSide.Prepared box 1}
    {depthFloor : Nat} {initial : Vec Canonical 2} {request : Purelib.Data.Rat.AccuracyRequest}
    (allocation : BoundaryAllocation safe zero one depthFloor initial request)

/-- Compare one actual ordinary endpoint against its already prepared matched terminal axis. -/
theorem ordinaryToMatched_le {horizontalFirst : Bool} {refinement : Nat} {positive : 0 < refinement}
    (ordinary : (orientation.boundaryPath box horizontalFirst (safe horizontalFirst false)
      (safe horizontalFirst true)).ConnectionPreparation refinement positive initial)
    (matched : BoundaryPreparation allocation.coarse allocation.count horizontalFirst initial) :
    Norm.vector (zipWith (· - ·) ordinary.value matched.trailing.value) ≤
      ordinaryBoundaryAllowance ordinary matched :=
  Orientation.ordinary_to_preparations_le ordinary matched.leading matched.trailing
    (allocation.refinement_positive horizontalFirst false) (allocation.refinement_positive horizontalFirst true)

/-- Reversing the whole vector difference preserves its quadrance. -/
private theorem reverse_quadrance (first last : Vec Canonical 2) :
    Norm.vector (zipWith (· - ·) first last) = Norm.vector (zipWith (· - ·) last first) := by
  unfold Norm.vector
  apply sumFin_congr
  intro row
  rw [zipWith_apply, zipWith_apply]
  exact (congrArg normSq (show first row - last row = -(last row - first row) by ring1)).trans (normSq_neg _)

/-- The three exact successive differences pay the total endpoint quadrance with one uniform factor. -/
private theorem three_differences_le (first second third last : Vec Canonical 2)
    {left middle right : Rational}
    (leftPaid : Norm.vector (zipWith (· - ·) first second) ≤ left)
    (middlePaid : Norm.vector (zipWith (· - ·) second third) ≤ middle)
    (rightPaid : Norm.vector (zipWith (· - ·) third last) ≤ right) :
    Norm.vector (zipWith (· - ·) first last) ≤ 4 * (left + middle + right) := by
  let firstDifference := zipWith (· - ·) first second
  let middleDifference := zipWith (· - ·) second third
  let lastDifference := zipWith (· - ·) third last
  let tail := zipWith (· + ·) middleDifference lastDifference
  have split : Norm.vector (zipWith (· - ·) first last) =
      Norm.vector (zipWith (· + ·) firstDifference tail) := by
    apply Norm.vector_congr
    intro row
    rw [zipWith_apply, zipWith_apply]
    unfold firstDifference tail middleDifference lastDifference
    rw [zipWith_apply, zipWith_apply, zipWith_apply, zipWith_apply]
    ring1
  have pair := Norm.vector_add_le_parameter 1 (by decide +kernel) middleDifference lastDifference
  have total := Norm.vector_add_le_parameter 1 (by decide +kernel) firstDifference tail
  rw [show (1 : Rational) + 1 = 2 by decide +kernel, show (2 : Rational) / 1 = 2 by decide +kernel] at pair total
  have two : (0 : Rational) ≤ 2 := by decide +kernel
  have tailPaid := pair.trans (add_le_add_direct (mul_le_mul_of_nonneg_left_direct middlePaid two)
    (mul_le_mul_of_nonneg_left_direct rightPaid two))
  have paid := total.trans (add_le_add_direct (mul_le_mul_of_nonneg_left_direct leftPaid two)
    (mul_le_mul_of_nonneg_left_direct tailPaid two))
  have leftNonnegative := (Norm.vector_nonnegative firstDifference).trans leftPaid
  have next : 2 * left + 2 * (2 * middle + 2 * right) ≤ 4 * (left + middle + right) :=
    le_of_sub_nonneg_direct ((mul_nonneg_direct two leftNonnegative).trans_eq (by ring1))
  exact split.trans_le (paid.trans next)

/-- Bound the actual independently selected ordinary boundary executions through the common rectangle.

The two ordinary grid allowances come from the original cached paths and
four matched original axes. The middle term is the strict request on the
same selected rectangle. The comparison consumes the caller's two
independent ordinary refinements and the already matched routes.
-/
theorem ordinary_difference_le {horizontalRefinement verticalRefinement : Nat}
    {horizontalPositive : 0 < horizontalRefinement} {verticalPositive : 0 < verticalRefinement}
    (horizontal : (orientation.boundaryPath box true (safe true false) (safe true true)).ConnectionPreparation
      horizontalRefinement horizontalPositive initial)
    (vertical : (orientation.boundaryPath box false (safe false false) (safe false true)).ConnectionPreparation
      verticalRefinement verticalPositive initial)
    (matchedHorizontal : BoundaryPreparation allocation.coarse allocation.count true initial)
    (matchedVertical : BoundaryPreparation allocation.coarse allocation.count false initial) :
    Norm.vector (zipWith (· - ·) horizontal.value vertical.value) ≤
      4 * (ordinaryBoundaryAllowance horizontal matchedHorizontal + request.tolerance +
        ordinaryBoundaryAllowance vertical matchedVertical) :=
  three_differences_le horizontal.value matchedHorizontal.trailing.value matchedVertical.trailing.value vertical.value
    (allocation.ordinaryToMatched_le horizontal matchedHorizontal)
    (allocation.difference_lt matchedHorizontal matchedVertical).le
    ((reverse_quadrance matchedVertical.trailing.value vertical.value).trans_le
      (allocation.ordinaryToMatched_le vertical matchedVertical))

end BoundaryAllocation

end Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle

end
