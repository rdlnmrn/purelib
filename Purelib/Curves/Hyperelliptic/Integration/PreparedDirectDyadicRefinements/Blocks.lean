module

meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.List.Map
public import Purelib.Data.List.Append
import Purelib.Data.Nat.Order
import Purelib.Approximation.Rational.Geometric.DyadicCount
import Purelib.Algebra.Field.ExplicitField
import Purelib.Polynomial.ClearSheetContinuation
public import Purelib.Curves.Hyperelliptic.Integration.PreparedDyadicRefinements
import Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Curves.Hyperelliptic.Integration.Algebraic.Path
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.Gaussian.Power.Bounds
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Rounding.Floor
import Purelib.Geometry.Path.Gaussian.Lifted.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Integration.Polynomial.Gaussian.Cell.Allowance
import Purelib.Integration.Polynomial.Gaussian.Cell.Basic
import Purelib.Integration.Polynomial.Gaussian.Cell.Constant
import Purelib.Integration.Polynomial.Gaussian.Path.Allowance
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Integration.Polynomial.Gaussian.Path.ComparisonAllowance
import Purelib.Integration.Polynomial.Gaussian.Path.CompatibleRefinement
import Purelib.Integration.Polynomial.Gaussian.Path.ConstantComparison
public import Purelib.Integration.Program.Gaussian.Sequential
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Roots.PreparedSheetContinuation
import Purelib.Roots.PreparedSheetContinuationCore
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionAutomaticModels
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Roots.Continuation.UniformSquareRootPreparation

import Purelib.Curves.Hyperelliptic.Branches.BranchCutLifts
import Purelib.Curves.Hyperelliptic.Differentials.PreparedModels
public import Purelib.Curves.Hyperelliptic.Integration.CheckedDirectGeometry
public import Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels.Integration
public import Purelib.Data.Task.Parallel
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Roots.State.WindingOne.Basic
import Purelib.Polynomial.Power.Gaussian
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Polynomial.Clearance.Box.Boundary.Basic
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Roots.SquareRoot.Continuation.SquareRootDegree
import Purelib.Roots.Continuation.BoundedPreparedSource
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Roots.Track.Basic
import Purelib.Polynomial.Dense.Evaluation
import Mathlib.Order.Basic
import Mathlib.Data.Nat.Basic
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega
import Mathlib.Algebra.Group.Defs

open Purelib.Polynomial

open Purelib.Roots

open Purelib.Roots.Continuation

open Purelib.Data.Rat.Geometric.QuarterRadius

open Purelib.Integration.Polynomial.Gaussian.Path.CompatibleRefinement

open Purelib.Curves.Hyperelliptic.Integration.Algebraic.Path

open Purelib.Data.Rat.Fraction.Order

open Purelib.Curves.Hyperelliptic

open Purelib.Integration.Polynomial.Gaussian

public section

/-!
# Direct dyadic refinements of prepared edges

Every child in this module is anchored directly to its coarse parent's fixed
prepared occurrence.  Consequently no staged child-owner congruence search is
needed: the accepted coarse move supplies every direct point query, while the
uniform preparation floor supplies every sufficiently fine child move.
-/

namespace Purelib.Curves.Hyperelliptic.Integration.PreparedDirectDyadicRefinements

open Purelib
open Purelib.Curves.Hyperelliptic.Differentials
open Purelib.Data.Rat
open Purelib.Curves.Hyperelliptic.Integration

open Purelib.Data.List

open Purelib.Curves.Hyperelliptic.Curves.AlgebraicDifferentials
open Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting
  (Owner Endpoint StepRequest CenteredEdge directRequest recastCenteredEdge recastPreparedEdge
   recastCenteredEdge_segment recastCenteredEdge_request recastCenteredEdge_left recastPreparedEdge_self
   CompatibleConstantPathRefinement recastCenteredEdge_self_weightedAllowance)
open Purelib.Geometry.Rational (Box)

open Purelib.Data.Gaussian in
/-- The canonical Gaussian rational carrier. -/
private abbrev Gaussian := Basic.Canonical

/-- The original parent's query owner transported to the retained current endpoint radicand. -/
@[expose] def directOwner {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (parent : CenteredEdge curve differential) (current : Endpoint)
    (position : PreparedSubdivisionModelCore.ParentPosition
      parent.edge current) :
    Owner
      (curve.polynomial.eval
        (parent.edge.segment.pointAt current.parameter)) :=
  CheckedDirectGeometry.queryOwnerAt parent.edge current position

/-- Construct a direct child edge using the parent's original query owner and canonical prepared cache.

The supplied position, endpoint order, positive diameter and clearance bound retain the original segment and sheet while
fixing the exact child request. -/
@[expose] def directChildEdge {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (parent : CenteredEdge curve differential) (current right : Endpoint)
    (position : PreparedSubdivisionModelCore.ParentPosition
      parent.edge current)
    (ordered : current.parameter <= right.parameter)
    (rootDiameter : Fraction.Rational) (rootDiameterPositive : 0 < rootDiameter)
    (small : ClearSheetContinuation.variationBound
      parent.edge.segment current.parameter right.parameter <
        (PreparedSheetContinuation.prepared parent.edge.segment
          current (directOwner parent current position)
          (directRequest right rootDiameter
            rootDiameterPositive)).track.initial.clearance.bound) :
    PreparedSubdivisionModelCore.PreparedEdge curve differential where
  base := parent.edge.base
  left := current
  owner := directOwner parent current position
  request := directRequest right rootDiameter rootDiameterPositive
  cached := PreparedSheetContinuation.CachedSource.canonical
    parent.edge.segment current (directOwner parent current position)
      (directRequest right rootDiameter rootDiameterPositive)
  ordered := ordered
  small := small
  sheet := parent.edge.sheet

/-- Equip the exact direct child edge with its canonical coefficient center state. -/
@[expose] def directChild {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (parent : CenteredEdge curve differential) (current right : Endpoint)
    (position : PreparedSubdivisionModelCore.ParentPosition
      parent.edge current)
    (ordered : current.parameter <= right.parameter)
    (rootDiameter : Fraction.Rational) (rootDiameterPositive : 0 < rootDiameter)
    (small : ClearSheetContinuation.variationBound
      parent.edge.segment current.parameter right.parameter <
        (PreparedSheetContinuation.prepared parent.edge.segment
          current (directOwner parent current position)
          (directRequest right rootDiameter
            rootDiameterPositive)).track.initial.clearance.bound) :
    CenteredEdge curve differential :=
  let edge := directChildEdge parent current right position ordered rootDiameter
    rootDiameterPositive small
  { edge := edge
    center :=
      PreparedConstantModels.PreparedEdge.CenterState.canonical edge }

/-- Relate the original parent and its direct child through the exact queried root owner.

The retained parent position and canonical child preparation form the actual checked leaf used by the root comparison.
-/
@[expose] def directChildAt {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (parent : CenteredEdge curve differential) (current right : Endpoint)
    (position : PreparedSubdivisionModelCore.ParentPosition
      parent.edge current)
    (ordered : current.parameter <= right.parameter)
    (rootDiameter : Fraction.Rational) (rootDiameterPositive : 0 < rootDiameter)
    (small : ClearSheetContinuation.variationBound
      parent.edge.segment current.parameter right.parameter <
        (PreparedSheetContinuation.prepared parent.edge.segment
          current (directOwner parent current position)
          (directRequest right rootDiameter
            rootDiameterPositive)).track.initial.clearance.bound) :
    PreparedSubdivisionModelCore.RootChildAt parent
      (directChild parent current right position ordered rootDiameter
        rootDiameterPositive small) := by
  let owner := directOwner parent current position
  let request := directRequest right rootDiameter rootDiameterPositive
  let cached := PreparedSheetContinuation.CachedSource.canonical
    parent.edge.segment current owner request
  let leaf : CheckedDirectGeometry.Leaf parent.edge current right rootDiameter :=
    { position := position
      owner := owner
      owner_eq := rfl
      positive := rootDiameterPositive
      ordered := ordered
      prepared := { cached := cached, small := small } }
  exact leaf.rootChildAt parent

/-- Variation below the uniform prepared-clearance floor pays the exact direct child's clearance condition. -/
theorem directChildSmall_of_variation_lt_uniform {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (parent : CenteredEdge curve differential) (current right : Endpoint)
    (position : PreparedSubdivisionModelCore.ParentPosition
      parent.edge current)
    (rootDiameter : Fraction.Rational) (rootDiameterPositive : 0 < rootDiameter)
    (below : ClearSheetContinuation.variationBound
      parent.edge.segment current.parameter right.parameter <
        PreparedSheetContinuation.uniformPreparedClearanceFloor
          parent.edge.segment rootDiameter) :
    ClearSheetContinuation.variationBound parent.edge.segment
      current.parameter right.parameter <
        (PreparedSheetContinuation.prepared parent.edge.segment
          current (directOwner parent current position)
          (directRequest right rootDiameter
            rootDiameterPositive)).track.initial.clearance.bound := by
  exact below.trans_le (by
    calc
      PreparedSheetContinuation.uniformPreparedClearanceFloor
          parent.edge.segment rootDiameter <=
        PreparedSheetContinuation.preparedClearanceLower
          parent.edge.segment current
            (directRequest right rootDiameter rootDiameterPositive) :=
        PreparedSheetContinuation.uniformPreparedClearanceFloor_le_predicted
          parent.edge.segment rootDiameter
      _ <=
          (PreparedSheetContinuation.prepared parent.edge.segment
            current (directOwner parent current position)
            (directRequest right rootDiameter
              rootDiameterPositive)).track.initial.clearance.bound :=
        PreparedSheetContinuation.preparedClearanceLower_le
          parent.edge.segment current (directOwner parent current position)
            (directRequest right rootDiameter rootDiameterPositive))

open Purelib.Algebra in
open Purelib.Approximation.Rational in
/-- Dividing the geometric radius scale by four equals increasing its index by one. -/
public theorem quarterRadius_div_four (scale : Fraction.Rational) (index : Nat) :
    quarterRadius (scale / 4) index =
      quarterRadius scale (index + 1) := by
  have scaleDiv : scale / 4 = scale * (1 / 4 : Fraction.Rational) := by
    rw [Field.ExplicitField.div_eq_mul_inv,
      Field.ExplicitField.div_eq_mul_inv,
      Fraction.Field.one_mul]
  rw [quarterRadius_eq_mul_pow,
    quarterRadius_eq_mul_pow, scaleDiv, pow_succ]
  ring1

open Purelib.Integration.Polynomial.Gaussian.Cell in
open Purelib.Integration.Polynomial.Gaussian.Path in
/-- The displacement sum of concatenated original cell lists is the sum of their displacements. -/
private theorem displacementSum_append
    (first second : List Basic.CellModel) :
    Basic.PathModel.displacementSum
        (first ++ second) =
      Basic.PathModel.displacementSum first +
        Basic.PathModel.displacementSum second := by
  induction first with
  | nil =>
      simp only [List.nil_append,
        Basic.PathModel.displacementSum_nil]
      exact (zero_add _).symm
  | cons cell remaining inductionHypothesis =>
      simp only [List.cons_append,
        Basic.PathModel.displacementSum_cons]
      rw [inductionHypothesis]
      ring1

open Purelib.Data.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
open Purelib.Polynomial.Dense.Gaussian in
/-- The squared Gaussian distance between the original segment's two parameter readings. -/
@[expose] def geometricMovement
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (left right : Fraction.Rational) : Fraction.Rational :=
  Norm.Basic.normSq
    (segment.pointAt right - segment.pointAt left)

/-- The rational midpoint's distance from the left endpoint is half the original interval width. -/
private theorem midpoint_sub_left (left right : Fraction.Rational) :
    ClearSheetContinuation.midpoint left right - left =
      (right - left) / 2 := by
  apply Fraction.Field.mul_right_cancel_of_ne
    (show (2 : Fraction.Rational) ≠ 0 by decide)
  calc
    (ClearSheetContinuation.midpoint left right - left) * 2 =
        ClearSheetContinuation.midpoint left right * 2 -
          left * 2 := by ring1
    _ = (left + right) - left * 2 := by
      rw [ClearSheetContinuation.midpoint,
        Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)]
    _ = right - left := by ring1
    _ = ((right - left) / 2) * 2 :=
      (Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)).symm

/-- The right endpoint's distance from the rational midpoint is half the original interval width. -/
private theorem right_sub_midpoint (left right : Fraction.Rational) :
    right - ClearSheetContinuation.midpoint left right =
      (right - left) / 2 := by
  apply Fraction.Field.mul_right_cancel_of_ne
    (show (2 : Fraction.Rational) ≠ 0 by decide)
  calc
    (right - ClearSheetContinuation.midpoint left right) * 2 =
        right * 2 -
          ClearSheetContinuation.midpoint left right * 2 := by
      ring1
    _ = right * 2 - (left + right) := by
      rw [ClearSheetContinuation.midpoint,
        Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)]
    _ = right - left := by ring1
    _ = ((right - left) / 2) * 2 :=
      (Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)).symm

/-- A strictly ordered rational interval's midpoint is strictly above its left endpoint. -/
public theorem left_lt_midpoint {left right : Fraction.Rational}
    (proper : left < right) :
    left < ClearSheetContinuation.midpoint left right := by
  apply Arithmetic.lt_of_mul_lt_mul_right_direct
    (c := (2 : Fraction.Rational))
  · calc
      left * 2 = left + left := by ring1
      _ < left + right :=
        Arithmetic.add_lt_add_left_direct proper left
      _ = ClearSheetContinuation.midpoint left right * 2 := by
        rw [ClearSheetContinuation.midpoint,
          Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)]
  · decide

/-- A strictly ordered rational interval's midpoint is strictly below its right endpoint. -/
public theorem midpoint_lt_right {left right : Fraction.Rational}
    (proper : left < right) :
    ClearSheetContinuation.midpoint left right < right := by
  apply Arithmetic.lt_of_mul_lt_mul_right_direct
    (c := (2 : Fraction.Rational))
  · calc
      ClearSheetContinuation.midpoint left right * 2 =
          left + right := by
        rw [ClearSheetContinuation.midpoint,
          Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)]
      _ < right + right :=
        Arithmetic.add_lt_add_right_direct proper right
      _ = right * 2 := by ring1
  · decide

section
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
/-- The original segment's squared movement over the left half interval is one quarter of its full movement. -/
public theorem geometricMovement_left_midpoint
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (left right : Fraction.Rational) :
    geometricMovement segment left
        (ClearSheetContinuation.midpoint left right) =
      geometricMovement segment left right / 4 := by
  unfold geometricMovement
  rw [segment.normSq_pointAt_sub_pointAt,
    segment.normSq_pointAt_sub_pointAt, midpoint_sub_left, pow_two,
    Fraction.Field.div_mul_div_direct,
    show (2 : Fraction.Rational) * 2 = 4 by decide]
  rw [Fraction.Field.div_eq_mul_inv_direct
      ((right - left) * (right - left)) 4]
  simp only [pow_two]
  rw [Fraction.Field.div_eq_mul_inv_direct
      ((right - left) * (right - left) *
        Norm.Basic.normSq (finish - start)) 4]
  ring1

/-- The original segment's squared movement over the right half interval is one quarter of its full movement. -/
public theorem geometricMovement_midpoint_right
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (left right : Fraction.Rational) :
    geometricMovement segment
        (ClearSheetContinuation.midpoint left right) right =
      geometricMovement segment left right / 4 := by
  unfold geometricMovement
  rw [segment.normSq_pointAt_sub_pointAt,
    segment.normSq_pointAt_sub_pointAt, right_sub_midpoint, pow_two,
    Fraction.Field.div_mul_div_direct,
    show (2 : Fraction.Rational) * 2 = 4 by decide]
  rw [Fraction.Field.div_eq_mul_inv_direct
      ((right - left) * (right - left)) 4]
  simp only [pow_two]
  rw [Fraction.Field.div_eq_mul_inv_direct
      ((right - left) * (right - left) *
        Norm.Basic.normSq (finish - start)) 4]
  ring1

end

/-- A common bound on the actual point movement of every retained centered child edge. -/
inductive ChildMovementBound {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (bound : Fraction.Rational) :
    List (CenteredEdge curve differential) -> Prop
  /-- The empty child list satisfies the movement bound. -/ | nil : ChildMovementBound bound []
  /-- Retain the exact head child's movement inequality and the bound for the original tail. -/ | cons {child :
    CenteredEdge curve differential}
      {children : List (CenteredEdge curve differential)}
      (head : child.edge.pointMovement <= bound)
      (tail : ChildMovementBound bound children) :
      ChildMovementBound bound (child :: children)

/-- Concatenate movement certificates at the same bound for the original child lists. -/
public theorem appendChildMovementBound {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    {bound : Fraction.Rational} :
    forall {first second : List (CenteredEdge curve differential)},
      ChildMovementBound bound first -> ChildMovementBound bound second ->
        ChildMovementBound bound (first ++ second)
  | [], _second, .nil, secondBound => secondBound
  | _ :: _, _second, .cons head tail, secondBound =>
      .cons head (appendChildMovementBound tail secondBound)

/-- Transport the retained child movement certificate along an equality of its scalar bound. -/
public theorem castChildMovementBound {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    {first second : Fraction.Rational}
    {children : List (CenteredEdge curve differential)}
    (equal : first = second) :
    ChildMovementBound first children -> ChildMovementBound second children := by
  subst second
  exact fun bounded => bounded

/-- A common bound on every retained child's actual model-error allowance. -/
inductive ChildModelErrorBound {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (bound : Fraction.Rational) :
    List (CenteredEdge curve differential) -> Prop
  /-- The empty child list satisfies the model-error bound. -/ | nil : ChildModelErrorBound bound []
  /-- Retain the exact head child's model-error inequality and the bound for the original tail. -/ | cons {child :
    CenteredEdge curve differential}
      {children : List (CenteredEdge curve differential)}
      (head : child.edge.modelErrorAllowance <= bound)
      (tail : ChildModelErrorBound bound children) :
      ChildModelErrorBound bound (child :: children)

/-- Concatenate model-error certificates at the same bound for the original child lists. -/
public theorem appendChildModelErrorBound {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    {bound : Fraction.Rational} :
    forall {first second : List (CenteredEdge curve differential)},
      ChildModelErrorBound bound first -> ChildModelErrorBound bound second ->
        ChildModelErrorBound bound (first ++ second)
  | [], _second, .nil, secondBound => secondBound
  | _ :: _, _second, .cons head tail, secondBound =>
      .cons head (appendChildModelErrorBound tail secondBound)

/-- Transport the retained child model-error certificate along an equality of bounds. -/
public theorem castChildModelErrorBound {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    {first second : Fraction.Rational}
    {children : List (CenteredEdge curve differential)}
    (equal : first = second) :
    ChildModelErrorBound first children ->
      ChildModelErrorBound second children := by
  subst second
  exact fun bounded => bounded

/-- Increase the common bound on the original children's model-error allowances. -/
private theorem ChildModelErrorBound.mono {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    {first second : Fraction.Rational}
    {children : List (CenteredEdge curve differential)}
    (bounded : ChildModelErrorBound first children)
    (less : first <= second) : ChildModelErrorBound second children := by
  induction bounded with
  | nil => exact .nil
  | cons head tail inductionHypothesis =>
      exact .cons (head.trans less) inductionHypothesis

/-! ### Compact bounds for already accepted dyadic segments

The executable prepared-path checker transports a genuinely dependent root
owner from one edge to the next.  Its retained integration cells therefore
must not be replaced by the owner-independent direct-refinement cells above.
For scheduling, however, only a numerical upper bound is required.  The
following finite predicates recover that bound from the displayed dyadic
request geometry without folding the expensive coefficient model of every
accepted leaf.
-/

section
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
/-- A common squared-movement bound between successive original target endpoints on the segment. -/
private inductive EndpointMovementBound
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (bound : Fraction.Rational) : Endpoint -> List Endpoint -> Prop
  /-- There are no further target movements to bound. -/ | nil (current : Endpoint) : EndpointMovementBound segment
    bound current []
  /-- Retain the movement inequality from the current endpoint to the next target and continue from that target. -/ |
    cons {current endpoint : Endpoint} {remaining : List Endpoint}
      (head : geometricMovement segment current.parameter endpoint.parameter <=
        bound)
      (tail : EndpointMovementBound segment bound endpoint remaining) :
      EndpointMovementBound segment bound current (endpoint :: remaining)

/-- Concatenate endpoint movement certificates through the first list's exact final target. -/
private theorem endpointMovementBound_append
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (bound : Fraction.Rational) :
    forall (current : Endpoint) (first second : List Endpoint),
      EndpointMovementBound segment bound current first ->
      EndpointMovementBound segment bound
        (ClearSheetContinuation.Subdivision.finalTarget current
          first) second ->
      EndpointMovementBound segment bound current (first ++ second)
  | _current, [], _second, .nil _, secondBound => secondBound
  | _current, _endpoint :: _remaining, _second, .cons head tail,
      secondBound =>
    .cons head
      (endpointMovementBound_append segment bound _ _ _ tail secondBound)

end

open Purelib.Approximation.Rational in
open Purelib.Data.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
open Purelib.Polynomial.Dense.Gaussian in
/-- Every original dyadic target step satisfies the full segment movement scaled by the corresponding quarter-radius. -/
private theorem dyadicTargets_endpointMovementBound
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish) :
    forall (depth : Nat) (left right : Endpoint),
      EndpointMovementBound segment
        (quarterRadius
          (geometricMovement segment left.parameter right.parameter) depth)
        left
        (ClearSheetContinuation.Subdivision.dyadicTargets depth
          left right)
  | 0, left, right => by
      apply EndpointMovementBound.cons
      · simpa only [quarterRadius_eq_mul_pow, pow_zero,
          Fraction.Field.mul_one_direct] using
            (le_refl (geometricMovement segment left.parameter
              right.parameter))
      · exact .nil right
  | depth + 1, left, right => by
      let middle : Endpoint :=
        ⟨ClearSheetContinuation.midpoint left.parameter
            right.parameter,
          ClearSheetContinuation.midpoint_inside
            left.inside right.inside⟩
      have first := dyadicTargets_endpointMovementBound segment depth left
        middle
      have second := dyadicTargets_endpointMovementBound segment depth middle
        right
      have firstScale :
          quarterRadius
              (geometricMovement segment left.parameter middle.parameter)
                depth =
            quarterRadius
              (geometricMovement segment left.parameter right.parameter)
                (depth + 1) := by
        change quarterRadius
            (geometricMovement segment left.parameter
              (ClearSheetContinuation.midpoint left.parameter
                right.parameter)) depth = _
        rw [geometricMovement_left_midpoint]
        exact quarterRadius_div_four _ _
      have secondScale :
          quarterRadius
              (geometricMovement segment middle.parameter right.parameter)
                depth =
            quarterRadius
              (geometricMovement segment left.parameter right.parameter)
                (depth + 1) := by
        change quarterRadius
            (geometricMovement segment
              (ClearSheetContinuation.midpoint left.parameter
                right.parameter) right.parameter) depth = _
        rw [geometricMovement_midpoint_right]
        exact quarterRadius_div_four _ _
      rw [firstScale] at first
      rw [secondScale] at second
      change EndpointMovementBound segment _ left
        (ClearSheetContinuation.Subdivision.dyadicTargets depth
            left middle ++
          ClearSheetContinuation.Subdivision.dyadicTargets depth
            middle right)
      apply endpointMovementBound_append segment _ left _ _ first
      simpa only
        [ClearSheetContinuation.Subdivision.dyadicTargets_finalTarget]
        using second

section
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
/-- Bounds on both geometric movement and requested root diameter for the actual ordered request list. -/
private inductive RequestTargets
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (movementBound rootDiameter : Fraction.Rational) :
    Endpoint -> List StepRequest -> Prop
  /-- The empty request list satisfies the common movement and diameter bounds. -/ | nil (current : Endpoint) :
      RequestTargets segment movementBound rootDiameter current []
  /-- Retain the next request's endpoint movement and root-diameter bounds and continue from its exact endpoint. -/ |
    cons {current : Endpoint} {request : StepRequest}
      {remaining : List StepRequest}
      (movement : geometricMovement segment current.parameter
        request.endpoint.parameter <= movementBound)
      (diameter : request.rootDiameter <= rootDiameter)
      (tail : RequestTargets segment movementBound rootDiameter
        request.endpoint remaining) :
      RequestTargets segment movementBound rootDiameter current
        (request :: remaining)

/-- Attach the fixed positive diameter to the original targets while retaining their movement bounds. -/
private theorem requestsAtDiameter_targets
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (movementBound rootDiameter : Fraction.Rational)
    (rootDiameterPositive : 0 < rootDiameter) :
    forall (current : Endpoint) (endpoints : List Endpoint),
      EndpointMovementBound segment movementBound current endpoints ->
      RequestTargets segment movementBound rootDiameter current
        (PreparedSheetContinuation.Subdivision.requestsAtDiameter
          rootDiameter rootDiameterPositive endpoints)
  | _current, [], .nil _ => .nil _
  | _current, _endpoint :: _remaining, .cons head tail =>
      .cons head le_rfl
        (requestsAtDiameter_targets segment movementBound rootDiameter
          rootDiameterPositive _ _ tail)

end

open Purelib.Approximation.Rational in
open Purelib.Data.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
open Purelib.Polynomial.Dense.Gaussian in
/-- The exact dyadic requests satisfy the geometric movement and retained diameter bounds. -/
private theorem dyadicRequests_targets
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (depth : Nat) (left right : Endpoint)
    (rootDiameter : Fraction.Rational) (rootDiameterPositive : 0 < rootDiameter) :
    RequestTargets segment
      (quarterRadius
        (geometricMovement segment left.parameter right.parameter) depth)
      rootDiameter left
      (PreparedSheetContinuation.Subdivision.dyadicRequests depth
        left right rootDiameter rootDiameterPositive) := by
  unfold PreparedSheetContinuation.Subdivision.dyadicRequests
  exact requestsAtDiameter_targets segment _ rootDiameter
    rootDiameterPositive left _
      (dyadicTargets_endpointMovementBound segment depth left right)

open Purelib.Approximation.Rational in
open Purelib.Data.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
/-- The point-error coefficient times the dyadic movement bound plus the root-error coefficient times the diameter
target.

Both coefficients use the original differential and segment; the movement term retains the requested interval and depth
separately from the root-diameter contribution. -/
@[expose] def localModelErrorBound {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (rootDiameter : Fraction.Rational) (depth : Nat) (left right : Fraction.Rational) :
    Fraction.Rational :=
  PreparedConstantModels.PreparedEdge.pointErrorCoefficient
      differential segment *
      quarterRadius
        (geometricMovement segment left right) depth +
    PreparedConstantModels.PreparedEdge.rootErrorCoefficient
      differential segment * rootDiameter

/-- Retained point and root coefficients with their combined local error value.

The two retained error coefficients are nonnegative and bounded at the displayed
segment and request indices. They describe the same prepared movement and root
diameter used by each child certificate. -/
structure PreparedSegmentLocalErrorBounds where
  /-- The retained scalar coefficient multiplying geometric movement in the local-error formula. -/ pointCoefficient :
    Fraction.Rational
  /-- The retained scalar coefficient multiplying the root diameter in the local-error formula. -/ rootCoefficient :
    Fraction.Rational
  /-- The local model-error bound computed from those retained coefficients. -/ error : Fraction.Rational

constructive_injectivity PreparedSegmentLocalErrorBounds

open Purelib.Approximation.Rational in
open Purelib.Data.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
/-- Compute the two local error coefficients and their combined bound with a shared denominator square.

The calculation retains the original segment's denominator floor, ambient power bounds, requested depth and diameter;
its fields expose the exact coefficient and error values. -/
@[expose] def preparedSegmentLocalErrorBounds {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (rootDiameter : Fraction.Rational) (depth : Nat) (left right : Fraction.Rational) :
    PreparedSegmentLocalErrorBounds :=
  let denominator :=
    PreparedModels.segmentDenominatorLower segment
  let denominatorSq := denominator * denominator
  let pointCoefficient :=
    (2 *
        (Power.Bounds.IntegrationQuotientVariation.powerSlope ambient.normSqBound
            differential.exponent *
          (UniformSquareRootPreparation.rootAmbient
            segment).normSqBound)) /
      denominatorSq
  let rootCoefficient :=
    (2 * ambient.normSqBound ^ differential.exponent) / denominatorSq + 1
  { pointCoefficient := pointCoefficient
    rootCoefficient := rootCoefficient
    error := pointCoefficient *
        quarterRadius
          (geometricMovement segment left right) depth +
      rootCoefficient * rootDiameter }

section
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational
open Purelib.Polynomial
/-- The retained point coefficient is exactly the original segment's point-error coefficient. -/
@[simp] theorem preparedSegmentLocalErrorBounds_pointCoefficient
    {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (rootDiameter : Fraction.Rational) (depth : Nat) (left right : Fraction.Rational) :
    (preparedSegmentLocalErrorBounds differential segment rootDiameter depth
      left right).pointCoefficient =
        PreparedConstantModels.PreparedEdge.pointErrorCoefficient
          differential segment := rfl

/-- The retained root coefficient is exactly the original segment's root-error coefficient. -/
@[simp] theorem preparedSegmentLocalErrorBounds_rootCoefficient
    {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (rootDiameter : Fraction.Rational) (depth : Nat) (left right : Fraction.Rational) :
    (preparedSegmentLocalErrorBounds differential segment rootDiameter depth
      left right).rootCoefficient =
        PreparedConstantModels.PreparedEdge.rootErrorCoefficient
          differential segment := rfl

/-- The retained computed error is exactly the specified local model-error bound. -/
@[simp] theorem preparedSegmentLocalErrorBounds_error
    {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (rootDiameter : Fraction.Rational) (depth : Nat) (left right : Fraction.Rational) :
    (preparedSegmentLocalErrorBounds differential segment rootDiameter depth
      left right).error =
        localModelErrorBound differential segment rootDiameter depth left
          right := rfl

end

open Purelib.Approximation.Rational in
open Purelib.Data.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
/-- The local model-error bound is nonnegative when the diameter target is nonnegative. -/
theorem localModelErrorBound_nonnegative {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    {rootDiameter : Fraction.Rational} (rootDiameterNonnegative : 0 <= rootDiameter)
    (depth : Nat) (left right : Fraction.Rational) :
    0 <= localModelErrorBound differential segment rootDiameter depth
      left right := by
  unfold localModelErrorBound
  exact add_nonneg
    (Arithmetic.mul_nonneg_direct
      (PreparedConstantModels.PreparedEdge.pointErrorCoefficient_nonnegative
        differential segment)
      (quarterRadius_nonneg
        (Norm.Basic.normSq_nonneg _) depth))
    (Arithmetic.mul_nonneg_direct
      (PreparedConstantModels.PreparedEdge.rootErrorCoefficient_nonnegative
        differential segment) rootDiameterNonnegative)

section
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
/-- The finite maximum of the actual cached prepared-box squared diagonals, with terminal value zero. -/
@[expose] def subdivisionPreparedRootDiameterMaximum
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient : Box} {start finish : Basic.Canonical}
    {segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish}
    {within : segment.WithinAmbient} {left : Endpoint}
    {owner : Owner (polynomial.eval (segment.pointAt left.parameter))} :
    PreparedSheetContinuation.Subdivision segment within left
        owner -> Fraction.Rational
  | .stop _ _ => 0
  | .next _ _ _ cached _ _ remaining =>
      max cached.preparedOwner.track.initial.box.diagonalSq
        (subdivisionPreparedRootDiameterMaximum remaining)

/-- The maximum of the actual cached prepared-root diameters is nonnegative. -/
theorem subdivisionPreparedRootDiameterMaximum_nonnegative
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient : Box} {start finish : Basic.Canonical}
    {segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish}
    {within : segment.WithinAmbient} {left : Endpoint}
    {owner : Owner (polynomial.eval (segment.pointAt left.parameter))} :
    forall subdivision :
        PreparedSheetContinuation.Subdivision segment within left
          owner,
      0 <= subdivisionPreparedRootDiameterMaximum subdivision
  | .stop _ _ => le_rfl
  | .next _ _ _ _ _ _ remaining =>
      (subdivisionPreparedRootDiameterMaximum_nonnegative remaining).trans
        (Basic.le_max_right _ _)

end

open Purelib.Data.Gaussian in
/-- The prepared edge's point movement is exactly its original segment's endpoint movement. -/
private theorem preparedEdge_pointMovement_eq_geometric {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (edge : PreparedSubdivisionModelCore.PreparedEdge curve
      differential) :
    edge.pointMovement = geometricMovement edge.segment edge.left.parameter
      edge.request.endpoint.parameter := by
  unfold PreparedConstantModels.PreparedEdge.pointMovement
    geometricMovement
  change Norm.Basic.normSq
      (edge.localSegment.pointAt 1 - edge.localSegment.pointAt 0) = _
  rw [edge.localSegment.pointAt_one, edge.localSegment.pointAt_zero]

section
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational
open Purelib.Polynomial
/-- Bound every retained centered child's error using the common movement bound and the actual cached-root diameter
maximum.

The estimate uses the original segment coefficients and each cached prepared box; the requested diameter is not
substituted for the observed maximum. -/
private theorem centeredEdges_childModelErrorBound_at_actualMaximum
    {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient) (sheet : Fin 2)
    (movementBound : Fraction.Rational) :
    forall {left : Endpoint}
      {owner : Owner (curve.polynomial.eval
        (segment.pointAt left.parameter))}
      (subdivision : PreparedSheetContinuation.Subdivision segment
        within left owner)
      (centers : PreparedSubdivisionModelCore.CenterStates curve
        differential sheet subdivision),
      ChildMovementBound movementBound
          (PreparedSubdivisionModelCore.centeredEdges curve
            differential sheet subdivision centers) ->
        ChildModelErrorBound
          (PreparedConstantModels.PreparedEdge.pointErrorCoefficient
                differential segment * movementBound +
            PreparedConstantModels.PreparedEdge.rootErrorCoefficient
                differential segment *
              subdivisionPreparedRootDiameterMaximum subdivision)
          (PreparedSubdivisionModelCore.centeredEdges curve
            differential sheet subdivision centers)
  | _, _, .stop _ _, _, bounded => by
      simp only [PreparedSubdivisionModelCore.centeredEdges] at bounded
      cases bounded
      exact .nil
  | _, _, .next left owner request cached ordered small remaining, centers,
      .cons headMovement tailMovement => by
      let edge := PreparedSubdivisionModelCore.edgeOfStep curve
        differential segment within left owner request cached ordered small
          sheet
      have headRoot : edge.preparedRootDiameter <=
          subdivisionPreparedRootDiameterMaximum
            (.next left owner request cached ordered small remaining) := by
        exact Basic.le_max_left _ _
      have headError : edge.modelErrorAllowance <=
          PreparedConstantModels.PreparedEdge.pointErrorCoefficient
                differential segment * movementBound +
            PreparedConstantModels.PreparedEdge.rootErrorCoefficient
                differential segment *
              subdivisionPreparedRootDiameterMaximum
                (.next left owner request cached ordered small remaining) :=
        edge.modelErrorAllowance_le_of_separate_targets movementBound _
          headMovement headRoot
      have tailBound :=
        centeredEdges_childModelErrorBound_at_actualMaximum curve differential
          segment within sheet movementBound remaining centers.2 tailMovement
      have tailMaximumLe :
          subdivisionPreparedRootDiameterMaximum remaining <=
            subdivisionPreparedRootDiameterMaximum
              (.next left owner request cached ordered small remaining) :=
        Basic.le_max_right _ _
      have scaledTailMaximumLe :
          PreparedConstantModels.PreparedEdge.rootErrorCoefficient
                differential segment *
              subdivisionPreparedRootDiameterMaximum remaining <=
            PreparedConstantModels.PreparedEdge.rootErrorCoefficient
                differential segment *
              subdivisionPreparedRootDiameterMaximum
                (.next left owner request cached ordered small remaining) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct
          tailMaximumLe
          (PreparedConstantModels.PreparedEdge.rootErrorCoefficient_nonnegative
            differential segment)
      exact .cons headError
        (tailBound.mono (add_le_add le_rfl scaledTailMaximumLe))

/-- Successful execution of the original request list retains the supplied movement and diameter-derived model-error
bounds.

The success equation identifies the actual canonical caches and recursive tail. The result holds for every center family
of that exact returned subdivision. -/
private theorem trySteps_childBounds {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient) (sheet : Fin 2)
    (movementBound rootDiameter : Fraction.Rational) :
    forall (requests : List StepRequest) (left : Endpoint)
      (owner : Owner (curve.polynomial.eval
        (segment.pointAt left.parameter)))
      {subdivision : PreparedSheetContinuation.Subdivision segment
        within left owner},
      RequestTargets segment movementBound rootDiameter left requests ->
      PreparedSheetContinuation.Subdivision.trySteps segment
          within left owner requests = some subdivision ->
      forall centers : PreparedSubdivisionModelCore.CenterStates curve
        differential sheet subdivision,
        ChildMovementBound movementBound
            (PreparedSubdivisionModelCore.centeredEdges curve
              differential sheet subdivision centers) /\
          ChildModelErrorBound
            (PreparedConstantModels.PreparedEdge.pointErrorCoefficient
                differential segment * movementBound +
              PreparedConstantModels.PreparedEdge.rootErrorCoefficient
                differential segment * rootDiameter)
            (PreparedSubdivisionModelCore.centeredEdges curve
              differential sheet subdivision centers)
  | [], left, owner, _subdivision, .nil _, success, centers => by
      simp only
        [PreparedSheetContinuation.Subdivision.trySteps] at success
      cases success
      exact ⟨ChildMovementBound.nil, ChildModelErrorBound.nil⟩
  | request :: remaining, left, owner, _subdivision,
      .cons movement diameter tailTargets, success, centers => by
      simp only
        [PreparedSheetContinuation.Subdivision.trySteps] at success
      split at success
      next ordered =>
        split at success
        next cachedSmall =>
          split at success
          next => contradiction
          next tail tailSuccess =>
            cases success
            let edge :=
              PreparedSubdivisionModelCore.edgeOfStep curve
                differential segment within left owner request
                  (PreparedSheetContinuation.CachedSource.canonical
                    segment left owner request) ordered cachedSmall sheet
            have edgeMovement : edge.pointMovement <= movementBound := by
              rw [preparedEdge_pointMovement_eq_geometric]
              exact movement
            have edgeError : edge.modelErrorAllowance <=
                PreparedConstantModels.PreparedEdge.pointErrorCoefficient
                    differential segment * movementBound +
                  PreparedConstantModels.PreparedEdge.rootErrorCoefficient
                    differential segment * rootDiameter := by
              exact edge.modelErrorAllowance_le_of_separate_targets
                movementBound rootDiameter edgeMovement
                  (edge.preparedRootDiameter_lt_requested.le.trans diameter)
            have tailBounds := trySteps_childBounds curve differential segment
              within sheet movementBound rootDiameter remaining request.endpoint
                (PreparedSheetContinuation.advanceCached segment
                  within left owner request
                    (PreparedSheetContinuation.CachedSource.canonical
                      segment left owner request) cachedSmall)
                tailTargets tailSuccess centers.2
            exact ⟨ChildMovementBound.cons edgeMovement tailBounds.1,
              ChildModelErrorBound.cons edgeError tailBounds.2⟩
        next => contradiction
      next => contradiction

/-- The original subdivision's request bounds imply movement and model-error bounds for every supplied center family. -/
private theorem subdivision_childBounds {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient) (sheet : Fin 2)
    (movementBound rootDiameter : Fraction.Rational) :
    forall {left : Endpoint}
      {owner : Owner (curve.polynomial.eval
        (segment.pointAt left.parameter))}
      (subdivision : PreparedSheetContinuation.Subdivision segment
        within left owner),
      RequestTargets segment movementBound rootDiameter left
          subdivision.requests ->
      forall centers : PreparedSubdivisionModelCore.CenterStates curve
        differential sheet subdivision,
        ChildMovementBound movementBound
            (PreparedSubdivisionModelCore.centeredEdges curve
              differential sheet subdivision centers) /\
          ChildModelErrorBound
            (PreparedConstantModels.PreparedEdge.pointErrorCoefficient
                differential segment * movementBound +
              PreparedConstantModels.PreparedEdge.rootErrorCoefficient
                differential segment * rootDiameter)
            (PreparedSubdivisionModelCore.centeredEdges curve
              differential sheet subdivision centers)
  | _, _, .stop left owner, .nil _, centers =>
      ⟨ChildMovementBound.nil, ChildModelErrorBound.nil⟩
  | _, _, .next left owner request cached ordered small remaining,
      .cons movement diameter tailTargets, centers => by
      let edge := PreparedSubdivisionModelCore.edgeOfStep curve
        differential segment within left owner request cached ordered small
          sheet
      have edgeMovement : edge.pointMovement <= movementBound := by
        rw [preparedEdge_pointMovement_eq_geometric]
        exact movement
      have edgeError : edge.modelErrorAllowance <=
          PreparedConstantModels.PreparedEdge.pointErrorCoefficient
                differential segment * movementBound +
            PreparedConstantModels.PreparedEdge.rootErrorCoefficient
                differential segment * rootDiameter :=
        edge.modelErrorAllowance_le_of_separate_targets movementBound
          rootDiameter edgeMovement
            (edge.preparedRootDiameter_lt_requested.le.trans diameter)
      have tailBounds := subdivision_childBounds curve differential segment
        within sheet movementBound rootDiameter remaining tailTargets centers.2
      exact ⟨ChildMovementBound.cons edgeMovement tailBounds.1,
        ChildModelErrorBound.cons edgeError tailBounds.2⟩

end

open Purelib.Data.Gaussian in
open Purelib.Polynomial in
/-- The direct child's point movement is exactly the original segment's requested endpoint movement. -/
private theorem directChild_pointMovement {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (parent : CenteredEdge curve differential) (current right : Endpoint)
    (position : PreparedSubdivisionModelCore.ParentPosition
      parent.edge current)
    (ordered : current.parameter <= right.parameter)
    (rootDiameter : Fraction.Rational) (rootDiameterPositive : 0 < rootDiameter)
    (small : ClearSheetContinuation.variationBound
      parent.edge.segment current.parameter right.parameter <
        (PreparedSheetContinuation.prepared parent.edge.segment
          current (directOwner parent current position)
          (directRequest right rootDiameter
            rootDiameterPositive)).track.initial.clearance.bound) :
    (directChild parent current right position ordered rootDiameter
      rootDiameterPositive small).edge.pointMovement =
        geometricMovement parent.edge.segment current.parameter
          right.parameter := by
  unfold PreparedConstantModels.PreparedEdge.pointMovement
    geometricMovement directChild directChildEdge
  change Norm.Basic.normSq
      ((PreparedModels.edge curve parent.edge.segment
        parent.edge.within current
          (directRequest right rootDiameter rootDiameterPositive)).pointAt 1 -
       (PreparedModels.edge curve parent.edge.segment
        parent.edge.within current
          (directRequest right rootDiameter rootDiameterPositive)).pointAt 0) = _
  unfold PreparedModels.edge
  rw [Geometry.ClearPath.ClearSegment.pointAt_one,
    Geometry.ClearPath.ClearSegment.pointAt_zero]
  dsimp only [directRequest]

/-- Append root comparison blocks at the same original parent while retaining the actual ordered children. -/
@[expose] public def appendRootChildBlock {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    {parent : CenteredEdge curve differential} :
    forall {first second : List (CenteredEdge curve differential)},
      PreparedSubdivisionModelCore.RootChildBlock parent first ->
      PreparedSubdivisionModelCore.RootChildBlock parent second ->
        PreparedSubdivisionModelCore.RootChildBlock parent
          (first ++ second)
  | [], _second, .nil, secondBlock => secondBlock
  | _ :: _, _second, .cons head tail, secondBlock =>
      .cons head (appendRootChildBlock tail secondBlock)

/-- Concatenating strictly ordered centered edge lists preserves strictness of every original edge. -/
public theorem allParentsProper_append {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :
    forall {first second : List (CenteredEdge curve differential)},
      PreparedDyadicRefinements.AllParentsProper first ->
      PreparedDyadicRefinements.AllParentsProper second ->
      PreparedDyadicRefinements.AllParentsProper (first ++ second)
  | [], _second, _firstProper, secondProper => secondProper
  | _ :: _, _second, firstProper, secondProper =>
      ⟨firstProper.1,
        allParentsProper_append firstProper.2 secondProper⟩

/-- Recasting the original centered edges preserves their strict endpoint ordering. -/
theorem allParentsProper_map_recast {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source target : Basic.Differential genus} :
    forall {parents : List (CenteredEdge curve source)},
      PreparedDyadicRefinements.AllParentsProper parents ->
      PreparedDyadicRefinements.AllParentsProper
        (parents.map (recastCenteredEdge target))
  | [], _proper => trivial
  | _ :: _, proper =>
      ⟨proper.1, allParentsProper_map_recast proper.2⟩

set_option linter.unusedVariables false in
open Purelib.Geometry.Path.Gaussian in
/-- Original centered edges joined at their exact lifted coordinate and sheet endpoints.

The dependent chain retains each actual edge and its successor endpoint rather than rebuilding an unindexed path
description. -/
inductive DirectPathChain {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :
    (parents : List (CenteredEdge curve differential)) ->
      {start finish : Lifted.Basic.LiftedPoint 2} -> Type 2
  /-- The empty chain at the original lifted point. -/ | nil (point : Lifted.Basic.LiftedPoint 2) : DirectPathChain []
    (start := point)
      (finish := point)
  /-- Join the original head edge to the retained tail at its exact requested lifted endpoint. -/ | cons (parent :
    CenteredEdge curve differential)
      {remaining : List (CenteredEdge curve differential)}
      {finish : Lifted.Basic.LiftedPoint 2}
      (tail : DirectPathChain remaining
        (start :=
          { coordinate := parent.edge.segment.pointAt
              parent.edge.request.endpoint.parameter
            sheet := parent.edge.sheet })
        (finish := finish)) :
      DirectPathChain (parent :: remaining)
        (start :=
          { coordinate := parent.edge.segment.pointAt parent.edge.left.parameter
            sheet := parent.edge.sheet })
        (finish := finish)

constructive_injectivity DirectPathChain

namespace DirectPathChain

section
open Purelib.Geometry.Path.Gaussian
/-- The first original child starts at the actual retained chain's initial coordinate.

The supplied nonempty chain begins with this retained child, whose
original starting-point equation identifies the same coordinate. -/
theorem head_coordinate {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    {child : CenteredEdge curve differential} {children : List (CenteredEdge curve differential)}
    {first last : Lifted.Basic.LiftedPoint 2}
    (chain : Nonempty (DirectPathChain (child :: children) (start := first) (finish := last))) :
    child.edge.point 0 = first.coordinate := by
  obtain ⟨chain⟩ := chain
  cases chain
  exact child.edge.point_zero

/-- Removing the first original child retains a chain from its actual terminal coordinate.

The supplied chain's tail retains the original remaining children and
finish endpoint, starting at the exact head child's terminal point. -/
theorem tail_chain {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    {child : CenteredEdge curve differential} {children : List (CenteredEdge curve differential)}
    {first last : Lifted.Basic.LiftedPoint 2}
    (chain : Nonempty (DirectPathChain (child :: children) (start := first) (finish := last))) :
    Nonempty (DirectPathChain children
      (start := ⟨child.edge.segment.pointAt child.edge.request.endpoint.parameter, child.edge.sheet⟩) (finish := last))
        := by
  obtain ⟨chain⟩ := chain
  cases chain with
  | cons _ tail => exact ⟨tail⟩

/-- A singleton original child chain ends at its actual child terminal coordinate.

The retained chain has no remaining child after its head. Its endpoint
equation identifies that original child's final coordinate. -/
theorem single_last {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    {child : CenteredEdge curve differential} {first last : Lifted.Basic.LiftedPoint 2}
    (chain : Nonempty (DirectPathChain [child] (start := first) (finish := last))) :
    child.edge.point 1 = last.coordinate := by
  obtain ⟨chain⟩ := chain
  cases chain with
  | cons _ tail =>
      cases tail
      exact child.edge.point_one

/-- Append original direct path chains at their identical retained lifted endpoint. -/
@[expose] def append {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :
    forall {first second : List (CenteredEdge curve differential)}
      {start middle finish : Lifted.Basic.LiftedPoint 2},
      DirectPathChain first (start := start) (finish := middle) ->
      DirectPathChain second (start := middle) (finish := finish) ->
        DirectPathChain (first ++ second) (start := start) (finish := finish)
  | [], _, _, _, _, .nil _, second => second
  | _ :: _, _, _, _, _, .cons parent tail, second =>
      .cons parent (append tail second)

end

/-- The centered model starts at its original segment's left request parameter. -/
public theorem model_start {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (parent : CenteredEdge curve differential) :
    parent.model.start =
      parent.edge.segment.pointAt parent.edge.left.parameter := by
  change parent.edge.point 0 = _
  change
    (PreparedModels.edge curve parent.edge.segment
      parent.edge.within parent.edge.left parent.edge.request).pointAt 0 = _
  unfold PreparedModels.edge
  simpa only [PreparedSheetContinuation.parameterAt_zero] using
    (PreparedSheetContinuation.pointAt_parameterAt
      parent.edge.segment parent.edge.within parent.edge.left
        parent.edge.request 0).symm

/-- The centered model finishes at its original segment's request endpoint parameter. -/
public theorem model_finish {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (parent : CenteredEdge curve differential) :
    parent.model.finish =
      parent.edge.segment.pointAt
        parent.edge.request.endpoint.parameter := by
  change parent.edge.point 1 = _
  change
    (PreparedModels.edge curve parent.edge.segment
      parent.edge.within parent.edge.left parent.edge.request).pointAt 1 = _
  unfold PreparedModels.edge
  simpa only [PreparedSheetContinuation.parameterAt_one] using
    (PreparedSheetContinuation.pointAt_parameterAt
      parent.edge.segment parent.edge.within parent.edge.left
        parent.edge.request 1).symm

open Purelib.Geometry.Path.Gaussian
/-- Read the lifted path by concatenating the original parent segments on their retained sheets. -/
@[expose] def path {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :
    forall {parents : List (CenteredEdge curve differential)}
      {start finish : Lifted.Basic.LiftedPoint 2},
      DirectPathChain parents (start := start) (finish := finish) ->
        Lifted.Basic.LiftedPath 2 start finish
  | [], _, _, .nil point => .nil point
  | _ :: _, _, _, .cons parent tail =>
      .cons
        (Branches.BranchCutLifts.ClearSegment.liftOnSheet parent.edge.sheet
          parent.edge.localSegment)
        tail.path

/-- Read uniform certificates for the original parent models along their retained direct chain. -/
@[expose] def certificates {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :
    forall {parents : List (CenteredEdge curve differential)}
      {start finish : Lifted.Basic.LiftedPoint 2}
      (chain : DirectPathChain parents (start := start) (finish := finish)),
      Basis.UniformPathCertificates curve differential
        (parents.map PreparedSubdivisionModelCore.CenteredEdge.model)
        chain.path
  | [], _, _, .nil point => .nil point
  | _ :: _, _, _, .cons parent tail =>
      .cons (model_start parent) (model_finish parent)
        (parent.edge.centeredValidCertificate curve differential parent.center)
        tail.certificates

/-- Recast the original chain to a target differential while preserving all lifted endpoint indices. -/
@[expose] def recast {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (target : Basic.Differential genus) :
    forall {parents : List (CenteredEdge curve source)}
      {start finish : Lifted.Basic.LiftedPoint 2},
      DirectPathChain parents (start := start) (finish := finish) ->
        DirectPathChain (parents.map (recastCenteredEdge target))
          (start := start) (finish := finish)
  | [], _, _, .nil point => .nil point
  | _ :: _, _, _, .cons parent tail =>
      .cons (recastCenteredEdge target parent) (recast target tail)

/-- Recasting the differential preserves the exact original lifted chain path. -/
theorem path_recast {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (target : Basic.Differential genus) :
    forall {parents : List (CenteredEdge curve source)}
      {start finish : Lifted.Basic.LiftedPoint 2}
      (chain : DirectPathChain parents (start := start) (finish := finish)),
      (chain.recast target).path = chain.path
  | [], _, _, .nil _ => rfl
  | _ :: _, _, _, .cons parent tail => by
      change
        Lifted.Basic.LiftedPath.cons
            (Branches.BranchCutLifts.ClearSegment.liftOnSheet
              parent.edge.sheet parent.edge.localSegment)
            (recast target tail).path =
          Lifted.Basic.LiftedPath.cons
            (Branches.BranchCutLifts.ClearSegment.liftOnSheet
              parent.edge.sheet parent.edge.localSegment)
            tail.path
      rw [path_recast target tail]

end DirectPathChain

open Purelib.Approximation.Rational in
open Purelib.Geometry.Path.Gaussian in
open Purelib.Integration.Polynomial.Gaussian.Path in
/-- The actual dyadic children with their original root comparisons, geometry and separate movement and error bounds.

The block retains its child count, strict parameter ordering, lifted chain and certified path, together with the exact
total displacement of the requested interval. -/
structure LocalBlock {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (parent : CenteredEdge curve differential) (left right : Endpoint)
    (depth : Nat) (rootDiameter : Fraction.Rational) where
  /-- The original ordered centered children retained by this block. -/ children : List (CenteredEdge curve
    differential)
  /-- There are exactly two to the retained depth child entries. -/ childCount : children.length = 2 ^ depth
  /-- Every retained parent or child interval is strictly increasing, as indexed by this record. -/ proper :
    PreparedDyadicRefinements.AllParentsProper children
  /-- The chain of this record's exact retained edge list at its original lifted endpoint indices. -/ chain :
    DirectPathChain children
    (start :=
      { coordinate := parent.edge.segment.pointAt left.parameter
        sheet := parent.edge.sheet })
    (finish :=
      { coordinate := parent.edge.segment.pointAt right.parameter
        sheet := parent.edge.sheet })
  /-- Root comparison certificates relating this exact parent to its retained child list. -/ roots :
    PreparedSubdivisionModelCore.RootChildBlock parent children
  /-- The retained lifted path through the block's original interval endpoints and sheet. -/ lifted :
    Lifted.Basic.LiftedPath 2
    ({ coordinate := parent.edge.segment.pointAt left.parameter
       sheet := parent.edge.sheet } : Lifted.Basic.LiftedPoint 2)
    ({ coordinate := parent.edge.segment.pointAt right.parameter
       sheet := parent.edge.sheet } : Lifted.Basic.LiftedPoint 2)
  /-- Uniform algebraic certificates for the exact child models on the retained lifted path. -/ certificates :
    Basis.UniformPathCertificates curve differential
    (children.map PreparedSubdivisionModelCore.CenteredEdge.model)
      lifted
  /-- Each child movement is bounded by the retained depth's quarter-scale original interval movement. -/ movements :
    ChildMovementBound
    (quarterRadius
      (geometricMovement parent.edge.segment left.parameter right.parameter)
      depth) children
  /-- Each child model error is bounded by the original segment's retained diameter-and-depth local bound. -/ errors :
    ChildModelErrorBound
    (localModelErrorBound differential parent.edge.segment rootDiameter depth
      left.parameter right.parameter) children
  /-- The sum of the retained child model displacements equals the original interval displacement. -/ displacement_eq :
    Basic.PathModel.displacementSum
        (children.map
          PreparedSubdivisionModelCore.CenteredEdge.model) =
      parent.edge.segment.pointAt right.parameter -
        parent.edge.segment.pointAt left.parameter

constructive_injectivity LocalBlock

open Purelib.Approximation.Rational in
open Purelib.Data.Gaussian in
open Purelib.Geometry.Path.Gaussian in
open Purelib.Integration.Polynomial.Gaussian.Path in
/-- Build a depth-zero local block from the actual accepted leaf and its strict endpoint order.

The original leaf cache supplies the canonical child, root comparison and lifted certificate; its movement and
prepared-root bound supply the separate local error estimate. -/
@[expose] def localBlockOfLeaf {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} (parent : CenteredEdge curve differential)
    (left right : Endpoint) (rootDiameter : Fraction.Rational)
    (leaf : CheckedDirectGeometry.Leaf parent.edge left right rootDiameter)
    (localProper : left.parameter < right.parameter) :
    LocalBlock parent left right 0 rootDiameter := by
  let child := leaf.centered
  have startEqual : child.model.start =
      parent.edge.segment.pointAt left.parameter := by
    change
      (PreparedModels.edge curve
        parent.edge.segment parent.edge.within left
          (directRequest right rootDiameter leaf.positive)).pointAt
          0 = parent.edge.segment.pointAt left.parameter
    unfold PreparedModels.edge
    simpa only [PreparedSheetContinuation.parameterAt_zero]
      using
        (PreparedSheetContinuation.pointAt_parameterAt
          parent.edge.segment parent.edge.within left
            (directRequest right rootDiameter leaf.positive) 0).symm
  have finishEqual : child.model.finish =
      parent.edge.segment.pointAt right.parameter := by
    change
      (PreparedModels.edge curve
        parent.edge.segment parent.edge.within left
          (directRequest right rootDiameter leaf.positive)).pointAt
          1 = parent.edge.segment.pointAt right.parameter
    unfold PreparedModels.edge
    simpa only [directRequest,
      PreparedSheetContinuation.parameterAt_one]
      using
        (PreparedSheetContinuation.pointAt_parameterAt
          parent.edge.segment parent.edge.within left
            (directRequest right rootDiameter leaf.positive) 1).symm
  have movementEqual : child.edge.pointMovement =
      geometricMovement parent.edge.segment left.parameter right.parameter := by
    unfold PreparedConstantModels.PreparedEdge.pointMovement geometricMovement
    change Norm.Basic.normSq
      (child.model.finish - child.model.start) = _
    rw [startEqual, finishEqual]
  let lifted : Lifted.Basic.LiftedPath 2
      ({ coordinate := parent.edge.segment.pointAt left.parameter,
         sheet := parent.edge.sheet } : Lifted.Basic.LiftedPoint 2)
      ({ coordinate := parent.edge.segment.pointAt right.parameter,
         sheet := parent.edge.sheet } : Lifted.Basic.LiftedPoint 2) :=
    .cons
      (Branches.BranchCutLifts.ClearSegment.liftOnSheet child.edge.sheet
        child.edge.localSegment)
      (.nil _)
  have childError : child.edge.modelErrorAllowance <=
      localModelErrorBound differential parent.edge.segment rootDiameter 0
        left.parameter right.parameter := by
    unfold localModelErrorBound
    apply child.edge.modelErrorAllowance_le_of_separate_targets
    · calc
        child.edge.pointMovement =
            geometricMovement parent.edge.segment left.parameter
              right.parameter :=
          movementEqual
        _ = quarterRadius
            (geometricMovement parent.edge.segment left.parameter
              right.parameter) 0 := by
          rewrite [quarterRadius_eq_mul_pow, pow_zero,
            Fraction.Field.mul_one_direct]
          exact Eq.refl _
        _ <= quarterRadius
            (geometricMovement parent.edge.segment left.parameter
              right.parameter) 0 := le_rfl
    · exact child.edge.preparedRootDiameter_lt_requested.le
  exact
    { children := [child]
      childCount := rfl
      proper := ⟨localProper, trivial⟩
      chain := .cons child (.nil _)
      roots := .cons (leaf.rootChildAt parent) .nil
      lifted := lifted
      certificates := .cons startEqual finishEqual
        (child.edge.centeredValidCertificate curve differential child.center)
        (.nil _)
      movements := .cons (by
        rw [movementEqual]
        simpa only [quarterRadius_eq_mul_pow, pow_zero,
          Fraction.Field.mul_one_direct] using
            (le_refl
              (geometricMovement parent.edge.segment left.parameter
                right.parameter))) .nil
      errors := .cons childError .nil
      displacement_eq := by
        simp only [List.map_cons, List.map_nil,
          Basic.PathModel.displacementSum_cons,
          Basic.PathModel.displacementSum_nil,
          add_zero]
        exact
          PreparedSubdivisionModelCore.CenteredEdge.model_displacement
            child }

open Purelib.Approximation.Rational in
open Purelib.Data.Gaussian in
/-- Join the exact left and right midpoint blocks to form the next dyadic level.

The constructor concatenates the original children, roots and certified geometry, transports each half's quarter-radius
bounds, and telescopes the retained displacement equations. -/
@[expose] def localBlockAppend {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} (parent : CenteredEdge curve differential)
    (depth : Nat) (left right : Endpoint) (rootDiameter : Fraction.Rational)
    (first : LocalBlock parent left (CheckedDirectGeometry.midpoint left right)
      depth rootDiameter)
    (second : LocalBlock parent (CheckedDirectGeometry.midpoint left right) right
      depth rootDiameter) : LocalBlock parent left right (depth + 1) rootDiameter := by
  have firstMovements : ChildMovementBound
      (quarterRadius
        (geometricMovement parent.edge.segment left.parameter
          right.parameter) (depth + 1)) first.children := by
    apply castChildMovementBound _ first.movements
    dsimp only [CheckedDirectGeometry.midpoint]
    rw [geometricMovement_left_midpoint, quarterRadius_div_four]
  have secondMovements : ChildMovementBound
      (quarterRadius
        (geometricMovement parent.edge.segment left.parameter
          right.parameter) (depth + 1)) second.children := by
    apply castChildMovementBound _ second.movements
    dsimp only [CheckedDirectGeometry.midpoint]
    rw [geometricMovement_midpoint_right, quarterRadius_div_four]
  have firstErrors : ChildModelErrorBound
      (localModelErrorBound differential parent.edge.segment rootDiameter
        (depth + 1) left.parameter right.parameter) first.children := by
    apply castChildModelErrorBound _ first.errors
    unfold localModelErrorBound
    dsimp only [CheckedDirectGeometry.midpoint]
    rw [geometricMovement_left_midpoint, quarterRadius_div_four]
  have secondErrors : ChildModelErrorBound
      (localModelErrorBound differential parent.edge.segment rootDiameter
        (depth + 1) left.parameter right.parameter) second.children := by
    apply castChildModelErrorBound _ second.errors
    unfold localModelErrorBound
    dsimp only [CheckedDirectGeometry.midpoint]
    rw [geometricMovement_midpoint_right, quarterRadius_div_four]
  exact
    { children := first.children ++ second.children
      childCount := by
        rw [Append.length_append, first.childCount, second.childCount,
          pow_succ]
        omega
      proper := allParentsProper_append first.proper second.proper
      chain := first.chain.append second.chain
      roots := appendRootChildBlock first.roots second.roots
      lifted := first.lifted.append second.lifted
      certificates := by
        simpa only [Map.map_append] using
          Basis.UniformPathCertificates.append first.lifted
            first.certificates
            second.certificates
      movements := appendChildMovementBound firstMovements secondMovements
      errors := appendChildModelErrorBound firstErrors secondErrors
      displacement_eq := by
        rw [Map.map_append, displacementSum_append,
          first.displacement_eq, second.displacement_eq]
        apply Basic.ext <;>
          simp only [Basic.add_re,
            Basic.add_im,
            Basic.sub_re,
            Basic.sub_im] <;> ring1 }

/-- Read a certified local block from the actual checked dyadic mesh.

Each leaf is retained directly, and each original midpoint split is combined with its exact left and right block
certificates. -/
@[expose] def checkedLocalBlock {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} (parent : CenteredEdge curve differential)
    (rootDiameter : Fraction.Rational) : {depth : Nat} → {left right : Endpoint} →
    CheckedDirectGeometry.Mesh parent.edge rootDiameter depth left right →
      LocalBlock parent left right depth rootDiameter
  | _, left, right, .leaf data proper => localBlockOfLeaf parent left right rootDiameter data proper
  | depth + 1, left, right, .split first second =>
      localBlockAppend parent depth left right rootDiameter
        (checkedLocalBlock parent rootDiameter first) (checkedLocalBlock parent rootDiameter second)

/-- The certified local block retains exactly the original checked mesh's centered children. -/
private theorem checkedLocalBlock_children {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} (parent : CenteredEdge curve differential)
    {rootDiameter : Fraction.Rational} {depth : Nat} {left right : Endpoint}
    (mesh : CheckedDirectGeometry.Mesh parent.edge rootDiameter depth left right) :
    (checkedLocalBlock parent rootDiameter mesh).children = mesh.children := by
  induction mesh with
  | leaf => rfl
  | split first second ihFirst ihSecond =>
      exact congrArg₂ List.append ihFirst ihSecond

section
open Purelib.Approximation.Rational
section

-- Keep rational addition folded while elaborating the indexed mesh recursion.
attribute [local irreducible] Purelib.Data.Rat.Fraction.add

/-- Construct the exact direct dyadic mesh when the retained quarter-radius variation lies below the uniform preparation
floor.

Each leaf uses its original parent query owner and canonical cache. Midpoint recursion transports the bound to the two
original half intervals and retains strict endpoint order. -/
@[expose] public def uniformLocalMesh {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (parent : CenteredEdge curve differential)
    (proper : parent.edge.left.parameter <
      parent.edge.request.endpoint.parameter)
    (rootDiameter : Fraction.Rational) (rootDiameterPositive : 0 < rootDiameter) :
    (depth : Nat) -> (left right : Endpoint) ->
    parent.edge.left.parameter <= left.parameter ->
    right.parameter <= parent.edge.request.endpoint.parameter ->
    left.parameter <= right.parameter ->
    left.parameter < right.parameter ->
    quarterRadius
        (ClearSheetContinuation.variationBound parent.edge.segment
          left.parameter right.parameter) depth <
      PreparedSheetContinuation.uniformPreparedClearanceFloor
        parent.edge.segment rootDiameter ->
          CheckedDirectGeometry.Mesh parent.edge rootDiameter depth left right
  | 0, left, right, lower, upper, ordered, localProper, below => by
      let position := PreparedSubdivisionModelCore.ParentPosition.ofBetween
        proper ⟨lower, ordered.trans upper⟩
      have variationBelow :
          ClearSheetContinuation.variationBound parent.edge.segment
              left.parameter right.parameter <
            PreparedSheetContinuation.uniformPreparedClearanceFloor
              parent.edge.segment rootDiameter := by
        simpa only [quarterRadius_eq_mul_pow, pow_zero,
          Fraction.Field.mul_one_direct] using below
      let small := directChildSmall_of_variation_lt_uniform parent left right
        position rootDiameter rootDiameterPositive variationBelow
      let owner := directOwner parent left position
      let cached := PreparedSheetContinuation.CachedSource.canonical
        parent.edge.segment left owner (directRequest right rootDiameter rootDiameterPositive)
      let leaf : CheckedDirectGeometry.Leaf parent.edge left right rootDiameter :=
        { position := position
          owner := owner
          owner_eq := rfl
          positive := rootDiameterPositive
          ordered := ordered
          prepared := { cached := cached, small := small } }
      exact .leaf leaf localProper
  | depth + 1, left, right, lower, upper, ordered, localProper, below => by
      let middle : Endpoint :=
        ⟨ClearSheetContinuation.midpoint left.parameter
            right.parameter,
          ClearSheetContinuation.midpoint_inside
            left.inside right.inside⟩
      have leftOrdered : left.parameter <= middle.parameter :=
        ClearSheetContinuation.left_le_midpoint ordered
      have rightOrdered : middle.parameter <= right.parameter :=
        ClearSheetContinuation.midpoint_le_right ordered
      have leftProper : left.parameter < middle.parameter :=
        left_lt_midpoint localProper
      have rightProper : middle.parameter < right.parameter :=
        midpoint_lt_right localProper
      have leftBelow :
          quarterRadius
              (ClearSheetContinuation.variationBound
                parent.edge.segment left.parameter middle.parameter) depth <
            PreparedSheetContinuation.uniformPreparedClearanceFloor
              parent.edge.segment rootDiameter := by
        change quarterRadius
            (ClearSheetContinuation.variationBound
              parent.edge.segment left.parameter
                (ClearSheetContinuation.midpoint
                  left.parameter right.parameter)) depth < _
        rw [ClearSheetContinuation.variationBound_left_midpoint,
          quarterRadius_div_four]
        exact below
      have rightBelow :
          quarterRadius
              (ClearSheetContinuation.variationBound
                parent.edge.segment middle.parameter right.parameter) depth <
            PreparedSheetContinuation.uniformPreparedClearanceFloor
              parent.edge.segment rootDiameter := by
        change quarterRadius
            (ClearSheetContinuation.variationBound
              parent.edge.segment
                (ClearSheetContinuation.midpoint
                  left.parameter right.parameter) right.parameter) depth < _
        rw [ClearSheetContinuation.variationBound_midpoint_right,
          quarterRadius_div_four]
        exact below
      let first := uniformLocalMesh parent proper rootDiameter
        rootDiameterPositive depth left middle lower
          (rightOrdered.trans upper) leftOrdered leftProper leftBelow
      let second := uniformLocalMesh parent proper rootDiameter
        rootDiameterPositive depth middle right (lower.trans leftOrdered) upper
          rightOrdered rightProper rightBelow
      exact .split first second

/-- Certify the exact uniform direct mesh using its retained variation and endpoint bounds. -/
@[expose] public def localDyadicBlock {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (parent : CenteredEdge curve differential)
    (proper : parent.edge.left.parameter <
      parent.edge.request.endpoint.parameter)
    (rootDiameter : Fraction.Rational) (rootDiameterPositive : 0 < rootDiameter) :
    (depth : Nat) -> (left right : Endpoint) ->
    parent.edge.left.parameter <= left.parameter ->
    right.parameter <= parent.edge.request.endpoint.parameter ->
    left.parameter <= right.parameter ->
    left.parameter < right.parameter ->
    quarterRadius
        (ClearSheetContinuation.variationBound parent.edge.segment
          left.parameter right.parameter) depth <
      PreparedSheetContinuation.uniformPreparedClearanceFloor
        parent.edge.segment rootDiameter ->
          LocalBlock parent left right depth rootDiameter
  | depth, left, right, lower, upper, ordered, localProper, below =>
      checkedLocalBlock parent rootDiameter
        (uniformLocalMesh parent proper rootDiameter rootDiameterPositive depth left right
          lower upper ordered localProper below)

end

/-- Recasting the differential preserves the actual local dyadic children up to the corresponding centered-edge recast.
-/
private theorem localDyadicBlock_children_recast {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (target : Basic.Differential genus)
    (parent : CenteredEdge curve source)
    (proper : parent.edge.left.parameter <
      parent.edge.request.endpoint.parameter)
    (rootDiameter : Fraction.Rational) (rootDiameterPositive : 0 < rootDiameter) :
    forall (depth : Nat) (left right : Endpoint)
      (lower : parent.edge.left.parameter <= left.parameter)
      (upper : right.parameter <= parent.edge.request.endpoint.parameter)
      (ordered : left.parameter <= right.parameter)
      (localProper : left.parameter < right.parameter)
      (below :
        quarterRadius
            (ClearSheetContinuation.variationBound
              parent.edge.segment left.parameter right.parameter) depth <
          PreparedSheetContinuation.uniformPreparedClearanceFloor
            parent.edge.segment rootDiameter),
      (localDyadicBlock (recastCenteredEdge target parent) proper rootDiameter
          rootDiameterPositive depth left right lower upper ordered localProper
            below).children =
        (localDyadicBlock parent proper rootDiameter rootDiameterPositive depth
          left right lower upper ordered localProper below).children.map
            (recastCenteredEdge target) := by
  intro depth
  induction depth with
  | zero =>
      intro left right lower upper ordered localProper below
      dsimp only [localDyadicBlock, uniformLocalMesh, checkedLocalBlock, localBlockOfLeaf,
        CheckedDirectGeometry.Leaf.centered,
        CheckedDirectGeometry.Leaf.edge, directOwner]
      delta CheckedDirectGeometry.queryOwnerAt
      rfl
  | succ depth ih =>
      intro left right lower upper ordered localProper below
      dsimp only [localDyadicBlock, uniformLocalMesh, checkedLocalBlock,
        localBlockAppend]
      rw [Map.map_append]
      apply congrArg₂ List.append
      · exact ih _ _ _ _ _ _ _
      · exact ih _ _ _ _ _ _ _

end

open Purelib.Integration.Polynomial.Gaussian.Path in
/-- Count, parameter-order, movement, model-error, and displacement laws for a direct parent block. -/
structure DirectParentBlockLaws {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (parent : CenteredEdge curve differential)
    (depth : Nat) (rootDiameter : Fraction.Rational)
    (children : List (CenteredEdge curve differential)) : Prop where
  /-- There are exactly two to the retained depth child entries. -/
  childCount : children.length = 2 ^ depth
  /-- Every retained parent or child interval is strictly increasing, as indexed by this record. -/
  proper : PreparedDyadicRefinements.AllParentsProper children
  /-- Each child movement is bounded by the retained depth's quarter-scale original interval movement. -/
  movements : ChildMovementBound
    (quarterRadius
      (geometricMovement parent.edge.segment parent.edge.left.parameter
        parent.edge.request.endpoint.parameter) depth) children
  /-- Each child model error is bounded by the original segment's retained diameter-and-depth local bound. -/
  errors : ChildModelErrorBound
    (localModelErrorBound differential parent.edge.segment rootDiameter depth
      parent.edge.left.parameter parent.edge.request.endpoint.parameter)
    children
  /-- The sum of the exact child model displacements equals the original parent model displacement. -/
  displacement_eq : Basic.PathModel.displacementSum
      (children.map PreparedSubdivisionModelCore.CenteredEdge.model) =
    parent.model.displacement

open Purelib.Geometry.Path.Gaussian in
/-- A complete direct dyadic child block retaining its depth, diameter and exact parent comparison.

The actual children carry their count, strict parameter order, lifted chain, root comparisons, uniform certificates and
separate movement and model-error bounds. Their total displacement is the original parent's displacement. -/
structure DirectParentBlock {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (parent : CenteredEdge curve differential) where
  /-- The retained common dyadic subdivision depth. -/
  depth : Nat
  /-- The retained requested root diameter indexing the checked construction. -/
  rootDiameter : Fraction.Rational
  /-- The original ordered centered children retained by this block. -/
  children : List (CenteredEdge curve differential)
  /-- The chain of this record's exact retained edge list at its original lifted endpoint indices. -/
  chain : DirectPathChain children
    (start :=
      { coordinate := parent.edge.segment.pointAt parent.edge.left.parameter
        sheet := parent.edge.sheet })
    (finish :=
      { coordinate := parent.edge.segment.pointAt
          parent.edge.request.endpoint.parameter
        sheet := parent.edge.sheet })
  /-- Root comparison certificates relating this exact parent to its retained child list. -/
  roots : PreparedSubdivisionModelCore.RootChildBlock parent children
  /-- The retained lifted path through the block's original interval endpoints and sheet. -/
  lifted : Lifted.Basic.LiftedPath 2
    ({ coordinate := parent.edge.segment.pointAt parent.edge.left.parameter
       sheet := parent.edge.sheet } : Lifted.Basic.LiftedPoint 2)
    ({ coordinate := parent.edge.segment.pointAt
        parent.edge.request.endpoint.parameter
       sheet := parent.edge.sheet } : Lifted.Basic.LiftedPoint 2)
  /-- Uniform algebraic certificates for the exact child models on the retained lifted path. -/
  certificates : Basis.UniformPathCertificates curve differential
    (children.map PreparedSubdivisionModelCore.CenteredEdge.model) lifted
  /-- The count, order, movement, model-error, and displacement laws for this block. -/
  laws : DirectParentBlockLaws parent depth rootDiameter children

constructive_injectivity DirectParentBlock

namespace DirectParentBlock

/-- There are exactly two to the retained depth child entries. -/
theorem childCount {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} {parent : CenteredEdge curve differential}
    (block : DirectParentBlock parent) : block.children.length = 2 ^ block.depth :=
  block.laws.childCount

/-- Every retained parent or child interval is strictly increasing, as indexed by this record. -/
theorem proper {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} {parent : CenteredEdge curve differential}
    (block : DirectParentBlock parent) : PreparedDyadicRefinements.AllParentsProper block.children :=
  block.laws.proper

/-- Each child movement is bounded by the retained depth's quarter-scale original interval movement. -/
theorem movements {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} {parent : CenteredEdge curve differential}
    (block : DirectParentBlock parent) :
    ChildMovementBound
      (quarterRadius
        (geometricMovement parent.edge.segment parent.edge.left.parameter
          parent.edge.request.endpoint.parameter) block.depth) block.children :=
  block.laws.movements

/-- Each child model error is bounded by the original segment's retained diameter-and-depth local bound. -/
theorem errors {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} {parent : CenteredEdge curve differential}
    (block : DirectParentBlock parent) :
    ChildModelErrorBound
      (localModelErrorBound differential parent.edge.segment block.rootDiameter block.depth
        parent.edge.left.parameter parent.edge.request.endpoint.parameter)
      block.children :=
  block.laws.errors

open Purelib.Integration.Polynomial.Gaussian.Path in
/-- The sum of the exact child model displacements equals the original parent model displacement. -/
theorem displacement_eq {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} {parent : CenteredEdge curve differential}
    (block : DirectParentBlock parent) :
    Basic.PathModel.displacementSum
        (block.children.map PreparedSubdivisionModelCore.CenteredEdge.model) =
      parent.model.displacement :=
  block.laws.displacement_eq

end DirectParentBlock

/-- Package the exact endpoint-spanning local block as a complete parent block.

All child data and bounds are retained; the original parent displacement equation transports the existing local
displacement certificate. -/
@[expose] def parentBlockOfLocal {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} (parent : CenteredEdge curve differential)
    (depth : Nat) (rootDiameter : Fraction.Rational)
    (localBlock : LocalBlock parent parent.edge.left parent.edge.request.endpoint depth rootDiameter) :
    DirectParentBlock parent := by
  exact
    { depth := depth
      rootDiameter := rootDiameter
      children := localBlock.children
      chain := localBlock.chain
      roots := localBlock.roots
      lifted := localBlock.lifted
      certificates := localBlock.certificates
      laws :=
        { childCount := localBlock.childCount
          proper := localBlock.proper
          movements := localBlock.movements
          errors := localBlock.errors
          displacement_eq := localBlock.displacement_eq.trans
            (PreparedSubdivisionModelCore.CenteredEdge.model_displacement
              parent).symm } }

/-- Certify the original checked mesh over the parent's full endpoint interval as a direct parent block. -/
@[expose] def checkedParentBlock {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} (parent : CenteredEdge curve differential)
    {depth : Nat} {rootDiameter : Fraction.Rational}
    (mesh : CheckedDirectGeometry.Mesh parent.edge rootDiameter depth
      parent.edge.left parent.edge.request.endpoint) : DirectParentBlock parent :=
  parentBlockOfLocal parent depth rootDiameter (checkedLocalBlock parent rootDiameter mesh)

/-- The certified parent block retains the exact input mesh depth. -/
@[simp] theorem checkedParentBlock_depth {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} (parent : CenteredEdge curve differential)
    {depth : Nat} {rootDiameter : Fraction.Rational}
    (mesh : CheckedDirectGeometry.Mesh parent.edge rootDiameter depth
      parent.edge.left parent.edge.request.endpoint) :
    (checkedParentBlock parent mesh).depth = depth := rfl

/-- The certified parent block retains the exact input root-diameter target. -/
@[simp] theorem checkedParentBlock_rootDiameter {genus : Nat} {curve : Basic.HyperellipticCurve
  genus}
    {differential : Basic.Differential genus} (parent : CenteredEdge curve differential)
    {depth : Nat} {rootDiameter : Fraction.Rational}
    (mesh : CheckedDirectGeometry.Mesh parent.edge rootDiameter depth
      parent.edge.left parent.edge.request.endpoint) :
    (checkedParentBlock parent mesh).rootDiameter = rootDiameter := rfl

/-- The certified parent block retains the exact original checked mesh children. -/
theorem checkedParentBlock_children {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} (parent : CenteredEdge curve differential)
    {depth : Nat} {rootDiameter : Fraction.Rational}
    (mesh : CheckedDirectGeometry.Mesh parent.edge rootDiameter depth
      parent.edge.left parent.edge.request.endpoint) :
    (checkedParentBlock parent mesh).children = mesh.children :=
  checkedLocalBlock_children parent mesh

open Purelib.Approximation.Rational in
/-- Construct the parent's direct mesh at any depth above its original sufficient-depth bound.

The geometric quarter-radius estimate supplies uniform preparation clearance for the exact parent endpoint interval and
positive diameter target. -/
@[expose] def uniformParentMesh {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (parent : CenteredEdge curve differential)
    (proper : parent.edge.left.parameter <
      parent.edge.request.endpoint.parameter)
    (rootDiameter : Fraction.Rational) (rootDiameterPositive : 0 < rootDiameter)
    (depth : Nat)
    (enough :
      PreparedSheetContinuation.Subdivision.sufficientDyadicDepth
        parent.edge.segment parent.edge.left parent.edge.request.endpoint
          rootDiameter <= depth) :
    CheckedDirectGeometry.Mesh parent.edge rootDiameter depth
      parent.edge.left parent.edge.request.endpoint := by
  have laterLe := quarterRadius_antitone
    (ClearSheetContinuation.variationBound_nonneg
      parent.edge.segment parent.edge.left.parameter
        parent.edge.request.endpoint.parameter) enough
  have below := laterLe.trans_lt
    (PreparedSheetContinuation.Subdivision.sufficientDyadicDepth_variation_lt
      parent.edge.segment parent.edge.left parent.edge.request.endpoint
        rootDiameterPositive)
  let localBlock := uniformLocalMesh parent proper rootDiameter
    rootDiameterPositive depth parent.edge.left parent.edge.request.endpoint
      (le_refl _) (le_refl _) parent.edge.ordered proper below
  exact localBlock

/-- Construct the complete direct parent block at a certified sufficient depth. -/
@[expose] def directParentBlockAtDepth {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (parent : CenteredEdge curve differential)
    (proper : parent.edge.left.parameter <
      parent.edge.request.endpoint.parameter)
    (rootDiameter : Fraction.Rational) (rootDiameterPositive : 0 < rootDiameter)
    (depth : Nat)
    (enough :
      PreparedSheetContinuation.Subdivision.sufficientDyadicDepth
        parent.edge.segment parent.edge.left parent.edge.request.endpoint
          rootDiameter <= depth) :
    DirectParentBlock parent :=
  checkedParentBlock parent
    (uniformParentMesh parent proper rootDiameter rootDiameterPositive depth enough)

/-- Constructing the sufficient-depth block after recasting gives exactly the recast original children. -/
theorem directParentBlockAtDepth_children_recast {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (target : Basic.Differential genus)
    (parent : CenteredEdge curve source)
    (proper : parent.edge.left.parameter <
      parent.edge.request.endpoint.parameter)
    (rootDiameter : Fraction.Rational) (rootDiameterPositive : 0 < rootDiameter)
    (depth : Nat)
    (enough :
      PreparedSheetContinuation.Subdivision.sufficientDyadicDepth
        parent.edge.segment parent.edge.left parent.edge.request.endpoint
          rootDiameter <= depth) :
    (directParentBlockAtDepth (recastCenteredEdge target parent) proper
        rootDiameter rootDiameterPositive depth enough).children =
      (directParentBlockAtDepth parent proper rootDiameter
        rootDiameterPositive depth enough).children.map
          (recastCenteredEdge target) := by
  unfold directParentBlockAtDepth checkedParentBlock parentBlockOfLocal uniformParentMesh
  apply localDyadicBlock_children_recast

/-- Construct the complete direct block at the original parent's sufficient depth for the positive diameter target. -/
@[expose] def directParentBlock {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (parent : CenteredEdge curve differential)
    (proper : parent.edge.left.parameter <
      parent.edge.request.endpoint.parameter)
    (rootDiameter : Fraction.Rational) (rootDiameterPositive : 0 < rootDiameter) :
    DirectParentBlock parent := by
  let depth :=
    PreparedSheetContinuation.Subdivision.sufficientDyadicDepth
      parent.edge.segment parent.edge.left parent.edge.request.endpoint
        rootDiameter
  exact directParentBlockAtDepth parent proper rootDiameter
    rootDiameterPositive depth (le_refl _)

section
open Purelib.Data.Gaussian
open Purelib.Integration.Polynomial.Gaussian.Cell
/-- The centered cell allowance is its point movement times sixteen model-error allowances. -/
private theorem centeredEdge_weightedAllowance_eq {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (child : CenteredEdge curve differential) :
    child.model.weightedAllowance =
      child.edge.pointMovement * (16 * child.edge.modelErrorAllowance) := by
  unfold PreparedSubdivisionModelCore.CenteredEdge.model
    Basic.CellModel.weightedAllowance
    Basic.CellModel.displacement
    PreparedConstantModels.PreparedEdge.centeredModel
    PreparedConstantModels.PreparedEdge.pointMovement
  rw [Norm.Basic.normSq_eq_canonical]

/-- The centered cell allowance is the original segment movement times its exact local allowance. -/
theorem centeredEdge_weightedAllowance_eq_geometric {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (parent : CenteredEdge curve differential) :
    parent.model.weightedAllowance =
      geometricMovement parent.edge.segment parent.edge.left.parameter
        parent.edge.request.endpoint.parameter *
          parent.model.localAllowance := by
  unfold Basic.CellModel.weightedAllowance
    geometricMovement
  rw [PreparedSubdivisionModelCore.CenteredEdge.model_displacement]
  rw [Norm.Basic.normSq_eq_canonical]

end

open Purelib.Data.Gaussian in
open Purelib.Integration.Polynomial.Gaussian.Cell in
open Purelib.Integration.Polynomial.Gaussian.Path in
/-- The actual comparison allowance is child movement times twice the sum of the parent and child local allowances. -/
private theorem comparisonCenteredEdge_weightedAllowance_eq {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (parent child : CenteredEdge curve differential) :
    (Basic.PathModel.comparisonCell
      parent.model child.model).weightedAllowance =
      child.edge.pointMovement *
        (2 * (parent.model.localAllowance +
          16 * child.edge.modelErrorAllowance)) := by
  unfold Basic.PathModel.comparisonCell
    Basic.PathModel.parentChildAllowance
    Basic.CellModel.withAllowance
    Basic.CellModel.weightedAllowance
    Basic.CellModel.displacement
    PreparedSubdivisionModelCore.CenteredEdge.model
    PreparedConstantModels.PreparedEdge.centeredModel
    PreparedConstantModels.PreparedEdge.pointMovement
  rw [Norm.Basic.normSq_eq_canonical]

section
open Purelib.Data.Gaussian
open Purelib.Integration.Polynomial.Gaussian.Path
/-- Separate bounds on the child's movement and model error bound its comparison allowance with the original parent. -/
private theorem comparisonCenteredEdge_weightedAllowance_le {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (parent child : CenteredEdge curve differential)
    (movementBound errorBound : Fraction.Rational)
    (movementLe : child.edge.pointMovement <= movementBound)
    (errorLe : child.edge.modelErrorAllowance <= errorBound) :
    (Basic.PathModel.comparisonCell
      parent.model child.model).weightedAllowance <=
      movementBound *
        (2 * (parent.model.localAllowance + 16 * errorBound)) := by
  have movementNonnegative : 0 <= child.edge.pointMovement :=
    Norm.Basic.normSq_nonneg _
  have movementBoundNonnegative : 0 <= movementBound :=
    movementNonnegative.trans movementLe
  have scaledErrorLe :
      16 * child.edge.modelErrorAllowance <= 16 * errorBound :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct errorLe
      (by decide)
  have allowanceLe :
      2 * (parent.model.localAllowance +
          16 * child.edge.modelErrorAllowance) <=
        2 * (parent.model.localAllowance + 16 * errorBound) :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct
      (add_le_add le_rfl scaledErrorLe) (by decide)
  have allowanceNonnegative :
      0 <= 2 * (parent.model.localAllowance +
        16 * child.edge.modelErrorAllowance) :=
    Arithmetic.mul_nonneg_direct (by decide)
      (add_nonneg parent.model.localAllowance_nonneg
        (Arithmetic.mul_nonneg_direct (by decide)
          child.edge.modelErrorAllowance_positive.le))
  rw [comparisonCenteredEdge_weightedAllowance_eq]
  exact Arithmetic.mul_le_mul_direct movementLe allowanceLe
    allowanceNonnegative movementBoundNonnegative

/-- The sum of child weighted allowances is bounded by the child count times the retained movement and scaled-error
product. -/
theorem totalWeightedAllowance_le_of_childBounds {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (movementBound errorBound : Fraction.Rational) :
    forall (children : List (CenteredEdge curve differential)),
      ChildMovementBound movementBound children ->
      ChildModelErrorBound errorBound children ->
      (Basic.PathModel.mk
        (children.map
          PreparedSubdivisionModelCore.CenteredEdge.model)).totalWeightedAllowance <=
        (children.length : Fraction.Rational) *
          (movementBound * (16 * errorBound))
  | [], .nil, .nil => by
      simp only [List.map_nil,
        Basic.PathModel.totalWeightedAllowance_eq_foldr,
        List.foldr_nil, List.length_nil, Nat.cast_zero,
        Fraction.Field.zero_mul_direct]
      exact le_rfl
  | child :: children, .cons movementHead movementTail,
      .cons errorHead errorTail => by
      have movementNonnegative : 0 <= child.edge.pointMovement :=
        Norm.Basic.normSq_nonneg _
      have movementBoundNonnegative : 0 <= movementBound :=
        movementNonnegative.trans movementHead
      have errorNonnegative : 0 <= child.edge.modelErrorAllowance :=
        child.edge.modelErrorAllowance_positive.le
      have scaledError :
          16 * child.edge.modelErrorAllowance <= 16 * errorBound :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct errorHead
          (by decide)
      have scaledErrorNonnegative :
          0 <= 16 * child.edge.modelErrorAllowance :=
        Arithmetic.mul_nonneg_direct (by decide)
          errorNonnegative
      have headBound : child.model.weightedAllowance <=
          movementBound * (16 * errorBound) := by
        rw [centeredEdge_weightedAllowance_eq]
        exact Arithmetic.mul_le_mul_direct movementHead
          scaledError scaledErrorNonnegative movementBoundNonnegative
      have tailBound := totalWeightedAllowance_le_of_childBounds
        movementBound errorBound children movementTail errorTail
      simp only [Basic.PathModel.totalWeightedAllowance_eq_foldr] at tailBound
      simp only [List.map_cons,
        Basic.PathModel.totalWeightedAllowance_eq_foldr,
        List.foldr_cons, List.length_cons, Nat.cast_succ]
      calc
        child.model.weightedAllowance +
            (children.map
              PreparedSubdivisionModelCore.CenteredEdge.model).foldr
                (fun cell total => cell.weightedAllowance + total) 0 <=
          movementBound * (16 * errorBound) +
            (children.length : Fraction.Rational) *
              (movementBound * (16 * errorBound)) :=
          add_le_add headBound tailBound
        _ = ((children.length : Fraction.Rational) + 1) *
            (movementBound * (16 * errorBound)) := by ring1

/-- The squared norm of the actual child integral sample is bounded by its movement bound times the retained
center-value bound.

The model uses its original constant center value; the supplied error allowance bounds that value and the movement bound
pays its exact displacement factor. -/
private theorem centeredEdge_integralSample_normSq_le {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (child : CenteredEdge curve differential)
    (movementBound errorBound : Fraction.Rational)
    (movementLe : child.edge.pointMovement <= movementBound)
    (errorLe : child.edge.modelErrorAllowance <= errorBound)
    (movementBoundNonnegative : 0 <= movementBound) :
    Norm.Basic.normSq child.model.integralSample <=
      movementBound *
        PreparedConstantModels.PreparedEdge.centerValueNormSqBound
          differential child.edge.segment errorBound := by
  have centerLe := child.center.value_normSq_le errorBound errorLe
  have centerNonnegative :
      0 <= Norm.Basic.normSq child.center.value :=
    Norm.Basic.normSq_nonneg _
  rw [Cell.Basic.CellModel.integralSample_constant
      child.model child.center.value (by rfl),
    Norm.Basic.normSq_mul]
  have displacementNorm :
      Norm.Basic.normSq child.model.displacement =
        child.edge.pointMovement := by
    rfl
  rw [displacementNorm]
  exact Arithmetic.mul_le_mul_direct movementLe centerLe
    centerNonnegative movementBoundNonnegative

end

section
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational
open Purelib.Polynomial
/-- Bound the sum of squared integral samples along the original prepared subdivision.

Common movement and model-error bounds give one scalar contribution per retained step, using the supplied center states
on the same segment and sheet. -/
private theorem centeredEdges_integralNormSqSum_le_of_childBounds
    {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient) (sheet : Fin 2)
    (movementBound errorBound : Fraction.Rational)
    (movementBoundNonnegative : 0 <= movementBound) :
    forall {left : Endpoint}
      {owner : Owner (curve.polynomial.eval
        (segment.pointAt left.parameter))}
      (subdivision : PreparedSheetContinuation.Subdivision segment
        within left owner)
      (centers : PreparedSubdivisionModelCore.CenterStates curve
        differential sheet subdivision),
      ChildMovementBound movementBound
          (PreparedSubdivisionModelCore.centeredEdges curve
            differential sheet subdivision centers) ->
      ChildModelErrorBound errorBound
          (PreparedSubdivisionModelCore.centeredEdges curve
            differential sheet subdivision centers) ->
      Norm.Sum.Basic.gaussianNormSqSum
          ((PreparedSubdivisionModelCore.centeredEdges curve
            differential sheet subdivision centers).map
              fun child => child.model.integralSample) <=
        (subdivision.stepCount : Fraction.Rational) *
          (movementBound *
            PreparedConstantModels.PreparedEdge.centerValueNormSqBound
              differential segment errorBound)
  | _, _, .stop _ _, _, movementBounds, errorBounds => by
      simp only [PreparedSubdivisionModelCore.centeredEdges]
        at movementBounds errorBounds ⊢
      cases movementBounds
      cases errorBounds
      simp only [List.map_nil,
        Norm.Sum.Basic.gaussianNormSqSum,
        PreparedSheetContinuation.Subdivision.stepCount_stop,
        Nat.cast_zero, Fraction.Field.zero_mul_direct]
      exact le_rfl
  | _, _, .next left owner request cached ordered small remaining, centers,
      .cons movementHead movementTail, .cons errorHead errorTail => by
      let child : CenteredEdge curve differential :=
        { edge := PreparedSubdivisionModelCore.edgeOfStep curve
            differential segment within left owner request cached ordered small
              sheet
          center := centers.1 }
      have headBound := centeredEdge_integralSample_normSq_le child
        movementBound errorBound movementHead errorHead
          movementBoundNonnegative
      have tailBound :=
        centeredEdges_integralNormSqSum_le_of_childBounds curve differential
          segment within sheet movementBound errorBound
            movementBoundNonnegative remaining centers.2 movementTail errorTail
      simp only [Norm.Basic.normSq_eq_canonical] at headBound
      simp only [PreparedSubdivisionModelCore.centeredEdges,
        List.map_cons, Norm.Sum.Basic.gaussianNormSqSum,
        PreparedSheetContinuation.Subdivision.stepCount_next,
        Nat.cast_succ]
      calc
        Basic.Canonical.normSq child.model.integralSample +
            Norm.Sum.Basic.gaussianNormSqSum
              ((PreparedSubdivisionModelCore.centeredEdges curve
                differential sheet remaining centers.2).map
                  fun child => child.model.integralSample) <=
          movementBound *
              PreparedConstantModels.PreparedEdge.centerValueNormSqBound
                differential segment errorBound +
            (remaining.stepCount : Fraction.Rational) *
              (movementBound *
                PreparedConstantModels.PreparedEdge.centerValueNormSqBound
                  differential segment errorBound) :=
          add_le_add headBound tailBound
        _ = ((remaining.stepCount : Fraction.Rational) + 1) *
            (movementBound *
              PreparedConstantModels.PreparedEdge.centerValueNormSqBound
                differential segment errorBound) := by ring1

/-- The centered-edge list has exactly one entry per retained subdivision step. -/
theorem centeredEdges_length_eq_stepCount {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    {segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish}
    {within : segment.WithinAmbient} {left : Endpoint}
    {owner : Owner (curve.polynomial.eval
      (segment.pointAt left.parameter))}
    (sheet : Fin 2) :
    forall (subdivision :
        PreparedSheetContinuation.Subdivision segment within left
          owner)
      (centers : PreparedSubdivisionModelCore.CenterStates curve
        differential sheet subdivision),
      (PreparedSubdivisionModelCore.centeredEdges curve differential
        sheet subdivision centers).length = subdivision.stepCount
  | .stop _ _, _ => rfl
  | .next _ _ _ _ _ _ remaining, centers => by
      simp only [PreparedSubdivisionModelCore.centeredEdges,
        List.length_cons,
        PreparedSheetContinuation.Subdivision.stepCount_next]
      exact congrArg Nat.succ
        (centeredEdges_length_eq_stepCount curve differential sheet remaining
          centers.2)

end

/-- Natural-number casts into the rational coordinate field are nonnegative. -/
theorem acceptedCoordinateNatCast_nonnegative (value : Nat) :
    (0 : Fraction.Rational) <= (value : Fraction.Rational) := by
  induction value with
  | zero => exact le_rfl
  | succ value inductionHypothesis =>
      rw [Nat.cast_succ]
      exact add_nonneg inductionHypothesis (by decide)

open Purelib.Approximation.Rational in
open Purelib.Data.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
open Purelib.Curves.Hyperelliptic.Paths in
/-- The total weighted-allowance bound for a complete dyadic segment at the requested root diameter.

Multiply the dyadic cell count by the quarter-scale movement and sixteen times the local model-error bound on the full
unit interval. -/
@[expose] def completeDyadicTotalWeightedBound {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (rootDiameter : Fraction.Rational) (depth : Nat) : Fraction.Rational :=
  ((2 ^ depth : Nat) : Fraction.Rational) *
    (quarterRadius
        (geometricMovement segment
          PreparedClearPathModels.zeroEndpoint.parameter
          PreparedClearPathModels.oneEndpoint.parameter) depth *
      (16 * localModelErrorBound differential segment rootDiameter depth
        PreparedClearPathModels.zeroEndpoint.parameter
        PreparedClearPathModels.oneEndpoint.parameter))

/-- The fixed dyadic rounding precision, equal to thirty-two bits. -/
@[expose] def preflightDyadicPrecision : Nat := 32

/-- The rational power of two corresponding to the preflight rounding precision. -/
@[expose] def preflightDyadicScale : Fraction.Rational :=
  (2 : Fraction.Rational) ^ preflightDyadicPrecision

/-- Round a rational quantity upward to the fixed preflight dyadic grid using a natural ceiling.

For a nonnegative input, the result is an upper bound with denominator equal to the retained power-of-two scale. -/
@[expose] def dyadicPreflightUpper (source : Fraction.Rational) : Fraction.Rational :=
  Fraction.Cast.fromInt
      (Int.ofNat
        (Rounding.Floor.ceilNat
          (source * preflightDyadicScale))) /
    preflightDyadicScale

/-- The preflight power-of-two scale is strictly positive. -/
private theorem preflightDyadicScale_positive :
    (0 : Fraction.Rational) < preflightDyadicScale := by
  unfold preflightDyadicScale
  exact Arithmetic.pow_pos_direct (by decide)
    preflightDyadicPrecision

/-- A nonnegative rational quantity is at most its upward preflight dyadic rounding. -/
theorem le_dyadicPreflightUpper {source : Fraction.Rational}
    (nonnegative : 0 <= source) : source <= dyadicPreflightUpper source := by
  unfold dyadicPreflightUpper
  apply (Field.le_div_iff_pos
    preflightDyadicScale_positive).2
  have ceilingBound :=
    Rounding.Floor.le_natCast_ceilNat_of_nonneg
    (Arithmetic.mul_nonneg_direct nonnegative
      preflightDyadicScale_positive.le)
  rw [Fraction.Cast.natCast_eq_fromInt] at ceilingBound
  exact ceilingBound

/-- The upward preflight rounding of a nonnegative input is nonnegative. -/
theorem dyadicPreflightUpper_nonnegative {source : Fraction.Rational}
    (nonnegative : 0 <= source) : 0 <= dyadicPreflightUpper source :=
  nonnegative.trans (le_dyadicPreflightUpper nonnegative)

open Purelib.Approximation.Rational in
open Purelib.Data.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
open Purelib.Curves.Hyperelliptic.Paths in
/-- A nonnegative requested root diameter gives a nonnegative complete-segment weighted bound. -/
theorem completeDyadicTotalWeightedBound_nonnegative {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    {rootDiameter : Fraction.Rational} (rootDiameterNonnegative : 0 <= rootDiameter)
    (depth : Nat) :
    0 <= completeDyadicTotalWeightedBound differential segment rootDiameter
      depth := by
  unfold completeDyadicTotalWeightedBound
  exact Arithmetic.mul_nonneg_direct
    (acceptedCoordinateNatCast_nonnegative _)
    (Arithmetic.mul_nonneg_direct
      (quarterRadius_nonneg
        (Norm.Basic.normSq_nonneg _) depth)
      (Arithmetic.mul_nonneg_direct (by decide)
        (localModelErrorBound_nonnegative differential segment
          rootDiameterNonnegative depth
          PreparedClearPathModels.zeroEndpoint.parameter
          PreparedClearPathModels.oneEndpoint.parameter)))

section
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational
open Purelib.Polynomial
/-- Round the requested-diameter complete-segment weighted bound upward to the preflight dyadic grid. -/
@[expose] def completeDyadicTotalWeightedDyadicBound {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (rootDiameter : Fraction.Rational) (depth : Nat) : Fraction.Rational :=
  dyadicPreflightUpper
    (completeDyadicTotalWeightedBound differential segment rootDiameter depth)

/-- For a nonnegative requested diameter, the dyadic preflight bound dominates the unrounded weighted bound. -/
theorem completeDyadicTotalWeightedBound_le_dyadicBound {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    {rootDiameter : Fraction.Rational} (rootDiameterNonnegative : 0 <= rootDiameter)
    (depth : Nat) :
    completeDyadicTotalWeightedBound differential segment rootDiameter depth <=
      completeDyadicTotalWeightedDyadicBound differential segment rootDiameter
        depth :=
  le_dyadicPreflightUpper
    (completeDyadicTotalWeightedBound_nonnegative differential segment
      rootDiameterNonnegative depth)

end

section
open Purelib.Approximation.Rational
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Curves.Hyperelliptic.Paths
/-- The complete-segment weighted bound using the actual cached root-diameter maximum.

The retained prepared subdivision supplies its actual maximum diameter; the specified dyadic depth supplies the cell
count and geometric movement factor. -/
@[expose] def completePreparedDyadicTotalWeightedBound {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient)
    (owner : Owner (curve.polynomial.eval start))
    (prepared : PreparedClearPathModels.CompleteSegment segment
      within owner)
    (depth : Nat) : Fraction.Rational :=
  ((2 ^ depth : Nat) : Fraction.Rational) *
    (quarterRadius
        (geometricMovement segment
          PreparedClearPathModels.zeroEndpoint.parameter
          PreparedClearPathModels.oneEndpoint.parameter) depth *
      (16 * localModelErrorBound differential segment
        (subdivisionPreparedRootDiameterMaximum prepared.subdivision) depth
          PreparedClearPathModels.zeroEndpoint.parameter
          PreparedClearPathModels.oneEndpoint.parameter))

/-- The complete-segment weighted bound computed from actual prepared root diameters is nonnegative. -/
theorem completePreparedDyadicTotalWeightedBound_nonnegative {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient)
    (owner : Owner (curve.polynomial.eval start))
    (prepared : PreparedClearPathModels.CompleteSegment segment
      within owner)
    (depth : Nat) :
    0 <= completePreparedDyadicTotalWeightedBound differential segment within
      owner prepared depth := by
  unfold completePreparedDyadicTotalWeightedBound
  exact Arithmetic.mul_nonneg_direct
    (acceptedCoordinateNatCast_nonnegative _)
    (Arithmetic.mul_nonneg_direct
      (quarterRadius_nonneg
        (Norm.Basic.normSq_nonneg _) depth)
      (Arithmetic.mul_nonneg_direct (by decide)
        (localModelErrorBound_nonnegative differential segment
          (subdivisionPreparedRootDiameterMaximum_nonnegative
            prepared.subdivision) depth
          PreparedClearPathModels.zeroEndpoint.parameter
          PreparedClearPathModels.oneEndpoint.parameter)))

end

section
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Curves.Hyperelliptic.Paths
/-- Round the actual-cache complete-segment weighted bound upward to the preflight dyadic grid. -/
@[expose] def completePreparedDyadicTotalWeightedDyadicBound {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient)
    (owner : Owner (curve.polynomial.eval start))
    (prepared : PreparedClearPathModels.CompleteSegment segment
      within owner)
    (depth : Nat) : Fraction.Rational :=
  dyadicPreflightUpper
    (completePreparedDyadicTotalWeightedBound differential segment within owner
      prepared depth)

/-- The dyadic preflight rounding dominates the weighted bound computed from actual caches. -/
theorem completePreparedDyadicTotalWeightedBound_le_dyadicBound
    {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient)
    (owner : Owner (curve.polynomial.eval start))
    (prepared : PreparedClearPathModels.CompleteSegment segment
      within owner)
    (depth : Nat) :
    completePreparedDyadicTotalWeightedBound differential segment within owner
        prepared depth <=
      completePreparedDyadicTotalWeightedDyadicBound differential segment
        within owner prepared depth :=
  le_dyadicPreflightUpper
    (completePreparedDyadicTotalWeightedBound_nonnegative differential segment
      within owner prepared depth)

end

section
open Purelib.Approximation.Rational
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Curves.Hyperelliptic.Paths
/-- A bound for the sum of squared integral samples at a requested root diameter and dyadic depth.

Each of the dyadic cells contributes its quarter-scale movement times the center-value squared-norm bound at the
corresponding local model error. -/
@[expose] def completeDyadicIntegralNormSqSumBound {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (rootDiameter : Fraction.Rational) (depth : Nat) : Fraction.Rational :=
  ((2 ^ depth : Nat) : Fraction.Rational) *
    (quarterRadius
        (geometricMovement segment
          PreparedClearPathModels.zeroEndpoint.parameter
          PreparedClearPathModels.oneEndpoint.parameter) depth *
      PreparedConstantModels.PreparedEdge.centerValueNormSqBound
        differential segment
          (localModelErrorBound differential segment rootDiameter depth
            PreparedClearPathModels.zeroEndpoint.parameter
            PreparedClearPathModels.oneEndpoint.parameter))

/-- The requested-diameter squared-integral bound with the center-value residual estimate.

The dyadic count and movement are unchanged; the residual center-value bound provides an upper estimate for the original
center-value expression. -/
@[expose] def completeDyadicIntegralNormSqResidualBound {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (rootDiameter : Fraction.Rational) (depth : Nat) : Fraction.Rational :=
  ((2 ^ depth : Nat) : Fraction.Rational) *
    (quarterRadius
        (geometricMovement segment
          PreparedClearPathModels.zeroEndpoint.parameter
          PreparedClearPathModels.oneEndpoint.parameter) depth *
      PreparedConstantModels.PreparedEdge.centerValueNormSqResidualBound
        differential segment
          (localModelErrorBound differential segment rootDiameter depth
            PreparedClearPathModels.zeroEndpoint.parameter
            PreparedClearPathModels.oneEndpoint.parameter))

end

open Purelib.Approximation.Rational in
open Purelib.Data.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
/-- The residual center-value estimate dominates the requested-diameter sum-of-squared-integrals bound. -/
theorem completeDyadicIntegralNormSqSumBound_le_residual {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (rootDiameter : Fraction.Rational) (depth : Nat) :
    completeDyadicIntegralNormSqSumBound differential segment rootDiameter
        depth <=
      completeDyadicIntegralNormSqResidualBound differential segment
        rootDiameter depth := by
  unfold completeDyadicIntegralNormSqSumBound
    completeDyadicIntegralNormSqResidualBound
  apply Arithmetic.mul_le_mul_of_nonneg_left_direct
  · apply Arithmetic.mul_le_mul_of_nonneg_left_direct
      (PreparedConstantModels.PreparedEdge.centerValueNormSqBound_le_residual
        differential segment _)
    exact quarterRadius_nonneg
      (Norm.Basic.normSq_nonneg _) depth
  · exact acceptedCoordinateNatCast_nonnegative _

open Purelib.Approximation.Rational in
open Purelib.Data.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
open Purelib.Curves.Hyperelliptic.Paths in
/-- A nonnegative requested root diameter makes the squared-integral residual bound nonnegative. -/
theorem completeDyadicIntegralNormSqResidualBound_nonnegative {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    {rootDiameter : Fraction.Rational} (rootDiameterNonnegative : 0 <= rootDiameter)
    (depth : Nat) :
    0 <= completeDyadicIntegralNormSqResidualBound differential segment
      rootDiameter depth := by
  unfold completeDyadicIntegralNormSqResidualBound
  exact Arithmetic.mul_nonneg_direct
    (acceptedCoordinateNatCast_nonnegative _)
    (Arithmetic.mul_nonneg_direct
      (quarterRadius_nonneg
        (Norm.Basic.normSq_nonneg _) depth)
      (PreparedConstantModels.PreparedEdge.centerValueNormSqResidualBound_nonnegative
        differential segment
        (localModelErrorBound_nonnegative differential segment
          rootDiameterNonnegative depth
          PreparedClearPathModels.zeroEndpoint.parameter
          PreparedClearPathModels.oneEndpoint.parameter)))

section
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational
open Purelib.Polynomial
/-- The natural-ceiling rational upper estimate of the requested-diameter squared-integral residual bound. -/
@[expose] def completeDyadicIntegralNormSqCeilBound {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (rootDiameter : Fraction.Rational) (depth : Nat) : Fraction.Rational :=
  Fraction.Cast.fromInt
    (Int.ofNat
      (Rounding.Floor.ceilNat
        (completeDyadicIntegralNormSqResidualBound differential segment
          rootDiameter depth)))

/-- The natural-ceiling estimate bounds the squared-integral sum expression for a nonnegative requested diameter. -/
theorem completeDyadicIntegralNormSqSumBound_le_ceilBound {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    {rootDiameter : Fraction.Rational} (rootDiameterNonnegative : 0 <= rootDiameter)
    (depth : Nat) :
    completeDyadicIntegralNormSqSumBound differential segment rootDiameter
        depth <=
      completeDyadicIntegralNormSqCeilBound differential segment rootDiameter
        depth := by
  unfold completeDyadicIntegralNormSqCeilBound
  have ceilingBound :=
    Rounding.Floor.le_natCast_ceilNat_of_nonneg
      (completeDyadicIntegralNormSqResidualBound_nonnegative differential
        segment rootDiameterNonnegative depth)
  rw [Fraction.Cast.natCast_eq_fromInt] at ceilingBound
  exact (completeDyadicIntegralNormSqSumBound_le_residual differential segment
    rootDiameter depth).trans ceilingBound

end

section
open Purelib.Approximation.Rational
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Curves.Hyperelliptic.Paths
/-- The sum-of-squared-integrals bound computed from the actual prepared root-diameter maximum.

The retained subdivision fixes the root error input, while the supplied depth determines the dyadic count and geometric
movement. -/
@[expose] def completePreparedDyadicIntegralNormSqSumBound {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient)
    (owner : Owner (curve.polynomial.eval start))
    (prepared : PreparedClearPathModels.CompleteSegment segment
      within owner)
    (depth : Nat) : Fraction.Rational :=
  ((2 ^ depth : Nat) : Fraction.Rational) *
    (quarterRadius
        (geometricMovement segment
          PreparedClearPathModels.zeroEndpoint.parameter
          PreparedClearPathModels.oneEndpoint.parameter) depth *
      PreparedConstantModels.PreparedEdge.centerValueNormSqBound
        differential segment
          (localModelErrorBound differential segment
            (subdivisionPreparedRootDiameterMaximum prepared.subdivision) depth
              PreparedClearPathModels.zeroEndpoint.parameter
              PreparedClearPathModels.oneEndpoint.parameter))

/-- The actual-cache sum-of-squared-integrals bound is nonnegative. -/
theorem completePreparedDyadicIntegralNormSqSumBound_nonnegative
    {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient)
    (owner : Owner (curve.polynomial.eval start))
    (prepared : PreparedClearPathModels.CompleteSegment segment
      within owner)
    (depth : Nat) :
    0 <= completePreparedDyadicIntegralNormSqSumBound differential segment
      within owner prepared depth := by
  unfold completePreparedDyadicIntegralNormSqSumBound
  exact Arithmetic.mul_nonneg_direct
    (acceptedCoordinateNatCast_nonnegative _)
    (Arithmetic.mul_nonneg_direct
      (quarterRadius_nonneg
        (Norm.Basic.normSq_nonneg _) depth)
      (PreparedConstantModels.PreparedEdge.centerValueNormSqBound_nonnegative
        differential segment
        (localModelErrorBound_nonnegative differential segment
          (subdivisionPreparedRootDiameterMaximum_nonnegative
            prepared.subdivision) depth
          PreparedClearPathModels.zeroEndpoint.parameter
          PreparedClearPathModels.oneEndpoint.parameter)))

/-- The actual-cache sum-of-squared-integrals bound using the residual center-value estimate. -/
@[expose] def completePreparedDyadicIntegralNormSqResidualBound {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient)
    (owner : Owner (curve.polynomial.eval start))
    (prepared : PreparedClearPathModels.CompleteSegment segment
      within owner)
    (depth : Nat) : Fraction.Rational :=
  ((2 ^ depth : Nat) : Fraction.Rational) *
    (quarterRadius
        (geometricMovement segment
          PreparedClearPathModels.zeroEndpoint.parameter
          PreparedClearPathModels.oneEndpoint.parameter) depth *
      PreparedConstantModels.PreparedEdge.centerValueNormSqResidualBound
        differential segment
          (localModelErrorBound differential segment
            (subdivisionPreparedRootDiameterMaximum prepared.subdivision) depth
              PreparedClearPathModels.zeroEndpoint.parameter
              PreparedClearPathModels.oneEndpoint.parameter))

/-- The residual estimate dominates the actual-cache squared-integral sum bound. -/
theorem completePreparedDyadicIntegralNormSqSumBound_le_residual
    {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient)
    (owner : Owner (curve.polynomial.eval start))
    (prepared : PreparedClearPathModels.CompleteSegment segment
      within owner)
    (depth : Nat) :
    completePreparedDyadicIntegralNormSqSumBound differential segment within
        owner prepared depth <=
      completePreparedDyadicIntegralNormSqResidualBound differential segment
        within owner prepared depth := by
  unfold completePreparedDyadicIntegralNormSqSumBound
    completePreparedDyadicIntegralNormSqResidualBound
  apply Arithmetic.mul_le_mul_of_nonneg_left_direct
  · apply Arithmetic.mul_le_mul_of_nonneg_left_direct
      (PreparedConstantModels.PreparedEdge.centerValueNormSqBound_le_residual
        differential segment _)
    exact quarterRadius_nonneg
      (Norm.Basic.normSq_nonneg _) depth
  · exact acceptedCoordinateNatCast_nonnegative _

/-- The actual-cache squared-integral residual bound is nonnegative. -/
theorem completePreparedDyadicIntegralNormSqResidualBound_nonnegative
    {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient)
    (owner : Owner (curve.polynomial.eval start))
    (prepared : PreparedClearPathModels.CompleteSegment segment
      within owner)
    (depth : Nat) :
    0 <= completePreparedDyadicIntegralNormSqResidualBound differential segment
      within owner prepared depth := by
  unfold completePreparedDyadicIntegralNormSqResidualBound
  exact Arithmetic.mul_nonneg_direct
    (acceptedCoordinateNatCast_nonnegative _)
    (Arithmetic.mul_nonneg_direct
      (quarterRadius_nonneg
        (Norm.Basic.normSq_nonneg _) depth)
      (PreparedConstantModels.PreparedEdge.centerValueNormSqResidualBound_nonnegative
        differential segment
        (localModelErrorBound_nonnegative differential segment
          (subdivisionPreparedRootDiameterMaximum_nonnegative
            prepared.subdivision) depth
          PreparedClearPathModels.zeroEndpoint.parameter
          PreparedClearPathModels.oneEndpoint.parameter)))

end

section
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Curves.Hyperelliptic.Paths
/-- The natural-ceiling rational estimate of the actual-cache squared-integral residual bound. -/
@[expose] def completePreparedDyadicIntegralNormSqCeilBound {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient)
    (owner : Owner (curve.polynomial.eval start))
    (prepared : PreparedClearPathModels.CompleteSegment segment
      within owner)
    (depth : Nat) : Fraction.Rational :=
  Fraction.Cast.fromInt
    (Int.ofNat
      (Rounding.Floor.ceilNat
        (completePreparedDyadicIntegralNormSqResidualBound differential segment
          within owner prepared depth)))

/-- The natural-ceiling estimate dominates the actual-cache squared-integral sum bound. -/
theorem completePreparedDyadicIntegralNormSqSumBound_le_ceilBound
    {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient)
    (owner : Owner (curve.polynomial.eval start))
    (prepared : PreparedClearPathModels.CompleteSegment segment
      within owner)
    (depth : Nat) :
    completePreparedDyadicIntegralNormSqSumBound differential segment within
        owner prepared depth <=
      completePreparedDyadicIntegralNormSqCeilBound differential segment
        within owner prepared depth := by
  unfold completePreparedDyadicIntegralNormSqCeilBound
  have ceilingBound :=
    Rounding.Floor.le_natCast_ceilNat_of_nonneg
      (completePreparedDyadicIntegralNormSqResidualBound_nonnegative
        differential segment within owner prepared depth)
  rw [Fraction.Cast.natCast_eq_fromInt] at ceilingBound
  exact (completePreparedDyadicIntegralNormSqSumBound_le_residual differential
    segment within owner prepared depth).trans ceilingBound

end

/-- The two scalar preflight estimates for a complete prepared segment.

The record stores a total weighted-allowance estimate and an estimate for the sum of squared integral samples; the
construction and projection laws specify their relation to the original prepared data. -/
structure PreparedSegmentPreflightBounds where
  /-- The upward rounded estimate of the retained total weighted allowance. -/ totalWeighted : Fraction.Rational
  /-- The natural-ceiling estimate for the retained sum of squared integral samples. -/ integralNormSqSum :
    Fraction.Rational

constructive_injectivity PreparedSegmentPreflightBounds

open Purelib.Approximation.Rational in
open Purelib.Data.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
open Purelib.Curves.Hyperelliptic.Paths in
/-- Compute both complete-segment preflight estimates with shared local bounds.

Reuse the actual cached root-diameter maximum, dyadic movement and local-error coefficients. Round the weighted estimate
on the fixed dyadic grid and the squared-integral residual estimate to a natural ceiling. -/
@[expose] def completePreparedDyadicPreflightBounds {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient)
    (owner : Owner (curve.polynomial.eval start))
    (prepared : PreparedClearPathModels.CompleteSegment segment
      within owner)
    (depth : Nat) : PreparedSegmentPreflightBounds :=
  let count : Fraction.Rational := ((2 ^ depth : Nat) : Fraction.Rational)
  let movement := quarterRadius
    (geometricMovement segment
      PreparedClearPathModels.zeroEndpoint.parameter
      PreparedClearPathModels.oneEndpoint.parameter) depth
  let rootMaximum :=
    subdivisionPreparedRootDiameterMaximum prepared.subdivision
  let localBounds := preparedSegmentLocalErrorBounds differential segment rootMaximum
    depth PreparedClearPathModels.zeroEndpoint.parameter
      PreparedClearPathModels.oneEndpoint.parameter
  let error := localBounds.error
  { totalWeighted :=
      dyadicPreflightUpper (count * (movement * (16 * error)))
    integralNormSqSum :=
      Fraction.Cast.fromInt
        (Int.ofNat
          (Rounding.Floor.ceilNat
            (count *
              (movement *
                PreparedConstantModels.PreparedEdge.centerValueNormSqResidualBound
                  differential segment error)))) }

section
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Curves.Hyperelliptic.Paths
/-- The shared preflight computation returns the specified dyadic weighted-allowance estimate. -/
@[simp] theorem completePreparedDyadicPreflightBounds_totalWeighted
    {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient)
    (owner : Owner (curve.polynomial.eval start))
    (prepared : PreparedClearPathModels.CompleteSegment segment
      within owner)
    (depth : Nat) :
    (completePreparedDyadicPreflightBounds differential segment within owner
      prepared depth).totalWeighted =
        completePreparedDyadicTotalWeightedDyadicBound differential segment within
          owner prepared depth := rfl

/-- The shared preflight computation returns the specified natural-ceiling squared-integral estimate. -/
@[simp] theorem completePreparedDyadicPreflightBounds_integralNormSqSum
    {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient)
    (owner : Owner (curve.polynomial.eval start))
    (prepared : PreparedClearPathModels.CompleteSegment segment
      within owner)
    (depth : Nat) :
    (completePreparedDyadicPreflightBounds differential segment within owner
      prepared depth).integralNormSqSum =
        completePreparedDyadicIntegralNormSqCeilBound differential segment
          within owner prepared depth := rfl

end

open Purelib.Data.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
/-- The requested-diameter aggregate allowance bound: dyadic count times the total weighted bound. -/
@[expose] def completeDyadicAggregateBound {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (rootDiameter : Fraction.Rational) (depth : Nat) : Fraction.Rational :=
  ((2 ^ depth : Nat) : Fraction.Rational) *
    completeDyadicTotalWeightedBound differential segment rootDiameter depth

section
open Purelib.Approximation.Rational
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational
open Purelib.Integration.Polynomial.Gaussian.Path
open Purelib.Polynomial
open Purelib.Curves.Hyperelliptic.Paths
/-- A successful complete dyadic preparation satisfies the requested-diameter total weighted bound.

The success equation identifies the original retained subdivision; its canonical centers and exact dyadic step count
supply the movement and model-error estimates. -/
theorem completeSegmentOfTryDyadic_totalWeightedAllowance_le {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient)
    (owner : Owner (curve.polynomial.eval start))
    (sheet : Fin 2) (depth : Nat) (rootDiameter : Fraction.Rational)
    (rootDiameterPositive : 0 < rootDiameter)
    {subdivision : PreparedSheetContinuation.Subdivision segment
      within PreparedClearPathModels.zeroEndpoint
        (PreparedClearPathModels.ownerAtStart segment owner)}
    (success :
      PreparedSheetContinuation.Subdivision.tryDyadic segment
          within PreparedClearPathModels.zeroEndpoint
            PreparedClearPathModels.oneEndpoint
              (PreparedClearPathModels.ownerAtStart segment owner)
                depth rootDiameter rootDiameterPositive = some subdivision) :
    let prepared :=
      PreparedClearPathModels.CompleteSegment.ofTryDyadic segment
        within owner depth rootDiameter rootDiameterPositive success
    (Basic.PathModel.mk
      ((prepared.centeredEdges curve differential sheet).map
        PreparedSubdivisionModelCore.CenteredEdge.model)).totalWeightedAllowance <=
      completeDyadicTotalWeightedBound differential segment rootDiameter
        depth := by
  let movementBound := quarterRadius
    (geometricMovement segment
      PreparedClearPathModels.zeroEndpoint.parameter
      PreparedClearPathModels.oneEndpoint.parameter) depth
  let errorBound := localModelErrorBound differential segment rootDiameter
    depth PreparedClearPathModels.zeroEndpoint.parameter
      PreparedClearPathModels.oneEndpoint.parameter
  let centers :=
    PreparedSubdivisionAutomaticModels.canonicalCenterStates curve
      differential sheet subdivision
  have bounds := trySteps_childBounds curve differential segment within sheet
    movementBound rootDiameter
      (PreparedSheetContinuation.Subdivision.dyadicRequests depth
        PreparedClearPathModels.zeroEndpoint
          PreparedClearPathModels.oneEndpoint rootDiameter
            rootDiameterPositive)
      PreparedClearPathModels.zeroEndpoint
      (PreparedClearPathModels.ownerAtStart segment owner)
      (dyadicRequests_targets segment depth
        PreparedClearPathModels.zeroEndpoint
          PreparedClearPathModels.oneEndpoint rootDiameter
            rootDiameterPositive)
      success centers
  change
    (Basic.PathModel.mk
      ((PreparedSubdivisionModelCore.centeredEdges curve differential
        sheet subdivision centers).map
          PreparedSubdivisionModelCore.CenteredEdge.model)).totalWeightedAllowance <= _
  have totalBound := totalWeightedAllowance_le_of_childBounds movementBound
    errorBound _ bounds.1 bounds.2
  rw [centeredEdges_length_eq_stepCount curve differential sheet subdivision
      centers,
    PreparedSheetContinuation.Subdivision.tryDyadic_stepCount
      segment within PreparedClearPathModels.zeroEndpoint
        PreparedClearPathModels.oneEndpoint
          (PreparedClearPathModels.ownerAtStart segment owner)
            depth rootDiameter rootDiameterPositive success] at totalBound
  simpa only [completeDyadicTotalWeightedBound, movementBound, errorBound]
    using totalBound

/-- A successful complete dyadic preparation satisfies the weighted bound computed from its actual cached diameters. -/
theorem completeSegmentOfTryDyadic_preparedTotalWeightedAllowance_le
    {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient)
    (owner : Owner (curve.polynomial.eval start))
    (sheet : Fin 2) (depth : Nat) (rootDiameter : Fraction.Rational)
    (rootDiameterPositive : 0 < rootDiameter)
    {subdivision : PreparedSheetContinuation.Subdivision segment
      within PreparedClearPathModels.zeroEndpoint
        (PreparedClearPathModels.ownerAtStart segment owner)}
    (success :
      PreparedSheetContinuation.Subdivision.tryDyadic segment
          within PreparedClearPathModels.zeroEndpoint
            PreparedClearPathModels.oneEndpoint
              (PreparedClearPathModels.ownerAtStart segment owner)
                depth rootDiameter rootDiameterPositive = some subdivision) :
    let prepared :=
      PreparedClearPathModels.CompleteSegment.ofTryDyadic segment
        within owner depth rootDiameter rootDiameterPositive success
    (Basic.PathModel.mk
      ((prepared.centeredEdges curve differential sheet).map
        PreparedSubdivisionModelCore.CenteredEdge.model)).totalWeightedAllowance <=
      completePreparedDyadicTotalWeightedBound differential segment within
        owner prepared depth := by
  let movementBound := quarterRadius
    (geometricMovement segment
      PreparedClearPathModels.zeroEndpoint.parameter
      PreparedClearPathModels.oneEndpoint.parameter) depth
  let errorBound := localModelErrorBound differential segment
    (subdivisionPreparedRootDiameterMaximum subdivision) depth
      PreparedClearPathModels.zeroEndpoint.parameter
      PreparedClearPathModels.oneEndpoint.parameter
  let centers :=
    PreparedSubdivisionAutomaticModels.canonicalCenterStates curve
      differential sheet subdivision
  have requestBounds := trySteps_childBounds curve differential segment within
    sheet movementBound rootDiameter
      (PreparedSheetContinuation.Subdivision.dyadicRequests depth
        PreparedClearPathModels.zeroEndpoint
          PreparedClearPathModels.oneEndpoint rootDiameter
            rootDiameterPositive)
      PreparedClearPathModels.zeroEndpoint
      (PreparedClearPathModels.ownerAtStart segment owner)
      (dyadicRequests_targets segment depth
        PreparedClearPathModels.zeroEndpoint
          PreparedClearPathModels.oneEndpoint rootDiameter
            rootDiameterPositive)
      success centers
  have actualErrorBound :=
    centeredEdges_childModelErrorBound_at_actualMaximum curve differential
      segment within sheet movementBound subdivision centers requestBounds.1
  change
    (Basic.PathModel.mk
      ((PreparedSubdivisionModelCore.centeredEdges curve differential
        sheet subdivision centers).map
          PreparedSubdivisionModelCore.CenteredEdge.model)).totalWeightedAllowance <= _
  have totalBound := totalWeightedAllowance_le_of_childBounds movementBound
    errorBound _ requestBounds.1 actualErrorBound
  rw [centeredEdges_length_eq_stepCount curve differential sheet subdivision
      centers,
    PreparedSheetContinuation.Subdivision.tryDyadic_stepCount
      segment within PreparedClearPathModels.zeroEndpoint
        PreparedClearPathModels.oneEndpoint
          (PreparedClearPathModels.ownerAtStart segment owner)
            depth rootDiameter rootDiameterPositive success] at totalBound
  simpa only [completePreparedDyadicTotalWeightedBound, movementBound,
    errorBound, PreparedClearPathModels.CompleteSegment.ofTryDyadic]
    using totalBound

end

section
open Purelib.Approximation.Rational
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Curves.Hyperelliptic.Paths
/-- A successful complete dyadic preparation satisfies the requested-diameter sum-of-squared-integrals bound. -/
theorem completeSegmentOfTryDyadic_integralNormSqSum_le
    {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient)
    (owner : Owner (curve.polynomial.eval start))
    (sheet : Fin 2) (depth : Nat) (rootDiameter : Fraction.Rational)
    (rootDiameterPositive : 0 < rootDiameter)
    {subdivision : PreparedSheetContinuation.Subdivision segment
      within PreparedClearPathModels.zeroEndpoint
        (PreparedClearPathModels.ownerAtStart segment owner)}
    (success :
      PreparedSheetContinuation.Subdivision.tryDyadic segment
          within PreparedClearPathModels.zeroEndpoint
            PreparedClearPathModels.oneEndpoint
              (PreparedClearPathModels.ownerAtStart segment owner)
                depth rootDiameter rootDiameterPositive = some subdivision) :
    let prepared :=
      PreparedClearPathModels.CompleteSegment.ofTryDyadic segment
        within owner depth rootDiameter rootDiameterPositive success
    Norm.Sum.Basic.gaussianNormSqSum
      ((prepared.centeredEdges curve differential sheet).map
        fun child => child.model.integralSample) <=
      completeDyadicIntegralNormSqSumBound differential segment rootDiameter
        depth := by
  let movementBound := quarterRadius
    (geometricMovement segment
      PreparedClearPathModels.zeroEndpoint.parameter
      PreparedClearPathModels.oneEndpoint.parameter) depth
  let errorBound := localModelErrorBound differential segment rootDiameter
    depth PreparedClearPathModels.zeroEndpoint.parameter
      PreparedClearPathModels.oneEndpoint.parameter
  let centers :=
    PreparedSubdivisionAutomaticModels.canonicalCenterStates curve
      differential sheet subdivision
  have requestBounds := trySteps_childBounds curve differential segment within
    sheet movementBound rootDiameter
      (PreparedSheetContinuation.Subdivision.dyadicRequests depth
        PreparedClearPathModels.zeroEndpoint
          PreparedClearPathModels.oneEndpoint rootDiameter
            rootDiameterPositive)
      PreparedClearPathModels.zeroEndpoint
      (PreparedClearPathModels.ownerAtStart segment owner)
      (dyadicRequests_targets segment depth
        PreparedClearPathModels.zeroEndpoint
          PreparedClearPathModels.oneEndpoint rootDiameter
            rootDiameterPositive)
      success centers
  have movementBoundNonnegative : 0 <= movementBound :=
    quarterRadius_nonneg
      (Norm.Basic.normSq_nonneg _) depth
  change
    Norm.Sum.Basic.gaussianNormSqSum
      ((PreparedSubdivisionModelCore.centeredEdges curve differential
        sheet subdivision centers).map
          fun child => child.model.integralSample) <= _
  have sampleBound :=
    centeredEdges_integralNormSqSum_le_of_childBounds curve differential
      segment within sheet movementBound errorBound movementBoundNonnegative
        subdivision centers requestBounds.1 requestBounds.2
  rw [PreparedSheetContinuation.Subdivision.tryDyadic_stepCount
      segment within PreparedClearPathModels.zeroEndpoint
        PreparedClearPathModels.oneEndpoint
          (PreparedClearPathModels.ownerAtStart segment owner)
            depth rootDiameter rootDiameterPositive success] at sampleBound
  simpa only [completeDyadicIntegralNormSqSumBound, movementBound, errorBound,
    PreparedClearPathModels.CompleteSegment.ofTryDyadic]
    using sampleBound

/-- A successful complete dyadic preparation satisfies the sum-of-squared-integrals bound computed from its actual
caches. -/
theorem completeSegmentOfTryDyadic_preparedIntegralNormSqSum_le
    {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient)
    (owner : Owner (curve.polynomial.eval start))
    (sheet : Fin 2) (depth : Nat) (rootDiameter : Fraction.Rational)
    (rootDiameterPositive : 0 < rootDiameter)
    {subdivision : PreparedSheetContinuation.Subdivision segment
      within PreparedClearPathModels.zeroEndpoint
        (PreparedClearPathModels.ownerAtStart segment owner)}
    (success :
      PreparedSheetContinuation.Subdivision.tryDyadic segment
          within PreparedClearPathModels.zeroEndpoint
            PreparedClearPathModels.oneEndpoint
              (PreparedClearPathModels.ownerAtStart segment owner)
                depth rootDiameter rootDiameterPositive = some subdivision) :
    let prepared :=
      PreparedClearPathModels.CompleteSegment.ofTryDyadic segment
        within owner depth rootDiameter rootDiameterPositive success
    Norm.Sum.Basic.gaussianNormSqSum
      ((prepared.centeredEdges curve differential sheet).map
        fun child => child.model.integralSample) <=
      completePreparedDyadicIntegralNormSqSumBound differential segment within
        owner prepared depth := by
  let movementBound := quarterRadius
    (geometricMovement segment
      PreparedClearPathModels.zeroEndpoint.parameter
      PreparedClearPathModels.oneEndpoint.parameter) depth
  let errorBound := localModelErrorBound differential segment
    (subdivisionPreparedRootDiameterMaximum subdivision) depth
      PreparedClearPathModels.zeroEndpoint.parameter
      PreparedClearPathModels.oneEndpoint.parameter
  let centers :=
    PreparedSubdivisionAutomaticModels.canonicalCenterStates curve
      differential sheet subdivision
  have requestBounds := trySteps_childBounds curve differential segment within
    sheet movementBound rootDiameter
      (PreparedSheetContinuation.Subdivision.dyadicRequests depth
        PreparedClearPathModels.zeroEndpoint
          PreparedClearPathModels.oneEndpoint rootDiameter
            rootDiameterPositive)
      PreparedClearPathModels.zeroEndpoint
      (PreparedClearPathModels.ownerAtStart segment owner)
      (dyadicRequests_targets segment depth
        PreparedClearPathModels.zeroEndpoint
          PreparedClearPathModels.oneEndpoint rootDiameter
            rootDiameterPositive)
      success centers
  have actualErrorBound :=
    centeredEdges_childModelErrorBound_at_actualMaximum curve differential
      segment within sheet movementBound subdivision centers requestBounds.1
  have movementBoundNonnegative : 0 <= movementBound :=
    quarterRadius_nonneg
      (Norm.Basic.normSq_nonneg _) depth
  change
    Norm.Sum.Basic.gaussianNormSqSum
      ((PreparedSubdivisionModelCore.centeredEdges curve differential
        sheet subdivision centers).map
          fun child => child.model.integralSample) <= _
  have sampleBound :=
    centeredEdges_integralNormSqSum_le_of_childBounds curve differential
      segment within sheet movementBound errorBound movementBoundNonnegative
        subdivision centers requestBounds.1 actualErrorBound
  rw [PreparedSheetContinuation.Subdivision.tryDyadic_stepCount
      segment within PreparedClearPathModels.zeroEndpoint
        PreparedClearPathModels.oneEndpoint
          (PreparedClearPathModels.ownerAtStart segment owner)
            depth rootDiameter rootDiameterPositive success] at sampleBound
  simpa only [completePreparedDyadicIntegralNormSqSumBound, movementBound,
    errorBound, PreparedClearPathModels.CompleteSegment.ofTryDyadic]
    using sampleBound

end

section
open Purelib.Approximation.Rational
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational
open Purelib.Integration.Polynomial.Gaussian.Path
open Purelib.Polynomial
open Purelib.Curves.Hyperelliptic.Paths
/-- A complete preparation with exactly the stated dyadic requests satisfies the requested-diameter weighted bound.

The request-list equality retains the original subdivision and supplies its exact dyadic count and movement estimates
without rerunning preparation. -/
theorem completePreparedSegment_totalWeightedAllowance_le {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient)
    (owner : Owner (curve.polynomial.eval start))
    (sheet : Fin 2) (depth : Nat) (rootDiameter : Fraction.Rational)
    (rootDiameterPositive : 0 < rootDiameter)
    (prepared : PreparedClearPathModels.CompleteSegment segment
      within owner)
    (requests_eq : prepared.subdivision.requests =
      PreparedSheetContinuation.Subdivision.dyadicRequests depth
        PreparedClearPathModels.zeroEndpoint
          PreparedClearPathModels.oneEndpoint rootDiameter
            rootDiameterPositive) :
    (Basic.PathModel.mk
      ((prepared.centeredEdges curve differential sheet).map
        PreparedSubdivisionModelCore.CenteredEdge.model)).totalWeightedAllowance <=
      completeDyadicTotalWeightedBound differential segment rootDiameter
        depth := by
  let movementBound := quarterRadius
    (geometricMovement segment
      PreparedClearPathModels.zeroEndpoint.parameter
      PreparedClearPathModels.oneEndpoint.parameter) depth
  let errorBound := localModelErrorBound differential segment rootDiameter
    depth PreparedClearPathModels.zeroEndpoint.parameter
      PreparedClearPathModels.oneEndpoint.parameter
  let subdivision := prepared.subdivision
  let centers := PreparedSubdivisionAutomaticModels.canonicalCenterStates
    curve differential sheet subdivision
  have targets : RequestTargets segment movementBound rootDiameter
      PreparedClearPathModels.zeroEndpoint subdivision.requests := by
    rw [requests_eq]
    exact dyadicRequests_targets segment depth
      PreparedClearPathModels.zeroEndpoint
        PreparedClearPathModels.oneEndpoint rootDiameter
          rootDiameterPositive
  have bounds := subdivision_childBounds curve differential segment within
    sheet movementBound rootDiameter subdivision targets centers
  change
    (Basic.PathModel.mk
      ((PreparedSubdivisionModelCore.centeredEdges curve differential
        sheet subdivision centers).map
          PreparedSubdivisionModelCore.CenteredEdge.model)).totalWeightedAllowance <= _
  have totalBound := totalWeightedAllowance_le_of_childBounds movementBound
    errorBound _ bounds.1 bounds.2
  have stepCount : subdivision.stepCount = 2 ^ depth := by
    rw [← PreparedSheetContinuation.Subdivision.requests_length,
      requests_eq]
    dsimp only [PreparedSheetContinuation.Subdivision.dyadicRequests]
    rewrite [PreparedSheetContinuation.Subdivision.requestsAtDiameter_length,
      ClearSheetContinuation.Subdivision.dyadicTargets_length]
    exact Eq.refl _
  rw [centeredEdges_length_eq_stepCount curve differential sheet subdivision
      centers, stepCount] at totalBound
  simpa only [completeDyadicTotalWeightedBound, movementBound, errorBound]
    using totalBound

/-- A complete preparation with the stated dyadic requests satisfies the weighted bound using its actual cached
diameters. -/
theorem completePreparedSegment_preparedTotalWeightedAllowance_le
    {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient)
    (owner : Owner (curve.polynomial.eval start))
    (sheet : Fin 2) (depth : Nat) (rootDiameter : Fraction.Rational)
    (rootDiameterPositive : 0 < rootDiameter)
    (prepared : PreparedClearPathModels.CompleteSegment segment
      within owner)
    (requests_eq : prepared.subdivision.requests =
      PreparedSheetContinuation.Subdivision.dyadicRequests depth
        PreparedClearPathModels.zeroEndpoint
          PreparedClearPathModels.oneEndpoint rootDiameter
            rootDiameterPositive) :
    (Basic.PathModel.mk
      ((prepared.centeredEdges curve differential sheet).map
        PreparedSubdivisionModelCore.CenteredEdge.model)).totalWeightedAllowance <=
      completePreparedDyadicTotalWeightedBound differential segment within
        owner prepared depth := by
  let movementBound := quarterRadius
    (geometricMovement segment
      PreparedClearPathModels.zeroEndpoint.parameter
      PreparedClearPathModels.oneEndpoint.parameter) depth
  let errorBound := localModelErrorBound differential segment
    (subdivisionPreparedRootDiameterMaximum prepared.subdivision) depth
      PreparedClearPathModels.zeroEndpoint.parameter
      PreparedClearPathModels.oneEndpoint.parameter
  let subdivision := prepared.subdivision
  let centers := PreparedSubdivisionAutomaticModels.canonicalCenterStates
    curve differential sheet subdivision
  have targets : RequestTargets segment movementBound rootDiameter
      PreparedClearPathModels.zeroEndpoint subdivision.requests := by
    rw [requests_eq]
    exact dyadicRequests_targets segment depth
      PreparedClearPathModels.zeroEndpoint
        PreparedClearPathModels.oneEndpoint rootDiameter
          rootDiameterPositive
  have requestBounds := subdivision_childBounds curve differential segment
    within sheet movementBound rootDiameter subdivision targets centers
  have actualErrorBound :=
    centeredEdges_childModelErrorBound_at_actualMaximum curve differential
      segment within sheet movementBound subdivision centers requestBounds.1
  change
    (Basic.PathModel.mk
      ((PreparedSubdivisionModelCore.centeredEdges curve differential
        sheet subdivision centers).map
          PreparedSubdivisionModelCore.CenteredEdge.model)).totalWeightedAllowance <= _
  have totalBound := totalWeightedAllowance_le_of_childBounds movementBound
    errorBound _ requestBounds.1 actualErrorBound
  have stepCount : subdivision.stepCount = 2 ^ depth := by
    rw [← PreparedSheetContinuation.Subdivision.requests_length,
      requests_eq]
    dsimp only [PreparedSheetContinuation.Subdivision.dyadicRequests]
    rewrite [PreparedSheetContinuation.Subdivision.requestsAtDiameter_length,
      ClearSheetContinuation.Subdivision.dyadicTargets_length]
    exact Eq.refl _
  rw [centeredEdges_length_eq_stepCount curve differential sheet subdivision
      centers, stepCount] at totalBound
  simpa only [completePreparedDyadicTotalWeightedBound, movementBound,
    errorBound, subdivision] using totalBound

end

section
open Purelib.Approximation.Rational
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Curves.Hyperelliptic.Paths
/-- A complete preparation with the stated dyadic requests satisfies the requested-diameter squared-integral sum bound.
-/
theorem completePreparedSegment_integralNormSqSum_le {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient)
    (owner : Owner (curve.polynomial.eval start))
    (sheet : Fin 2) (depth : Nat) (rootDiameter : Fraction.Rational)
    (rootDiameterPositive : 0 < rootDiameter)
    (prepared : PreparedClearPathModels.CompleteSegment segment
      within owner)
    (requests_eq : prepared.subdivision.requests =
      PreparedSheetContinuation.Subdivision.dyadicRequests depth
        PreparedClearPathModels.zeroEndpoint
          PreparedClearPathModels.oneEndpoint rootDiameter
            rootDiameterPositive) :
    Norm.Sum.Basic.gaussianNormSqSum
      ((prepared.centeredEdges curve differential sheet).map
        fun child => child.model.integralSample) <=
      completeDyadicIntegralNormSqSumBound differential segment rootDiameter
        depth := by
  let movementBound := quarterRadius
    (geometricMovement segment
      PreparedClearPathModels.zeroEndpoint.parameter
      PreparedClearPathModels.oneEndpoint.parameter) depth
  let errorBound := localModelErrorBound differential segment rootDiameter
    depth PreparedClearPathModels.zeroEndpoint.parameter
      PreparedClearPathModels.oneEndpoint.parameter
  let subdivision := prepared.subdivision
  let centers := PreparedSubdivisionAutomaticModels.canonicalCenterStates
    curve differential sheet subdivision
  have targets : RequestTargets segment movementBound rootDiameter
      PreparedClearPathModels.zeroEndpoint subdivision.requests := by
    rw [requests_eq]
    exact dyadicRequests_targets segment depth
      PreparedClearPathModels.zeroEndpoint
        PreparedClearPathModels.oneEndpoint rootDiameter
          rootDiameterPositive
  have requestBounds := subdivision_childBounds curve differential segment
    within sheet movementBound rootDiameter subdivision targets centers
  have movementBoundNonnegative : 0 <= movementBound :=
    quarterRadius_nonneg
      (Norm.Basic.normSq_nonneg _) depth
  change
    Norm.Sum.Basic.gaussianNormSqSum
      ((PreparedSubdivisionModelCore.centeredEdges curve differential
        sheet subdivision centers).map
          fun child => child.model.integralSample) <= _
  have sampleBound :=
    centeredEdges_integralNormSqSum_le_of_childBounds curve differential
      segment within sheet movementBound errorBound movementBoundNonnegative
        subdivision centers requestBounds.1 requestBounds.2
  have stepCount : subdivision.stepCount = 2 ^ depth := by
    rw [← PreparedSheetContinuation.Subdivision.requests_length,
      requests_eq]
    dsimp only [PreparedSheetContinuation.Subdivision.dyadicRequests]
    rewrite [PreparedSheetContinuation.Subdivision.requestsAtDiameter_length,
      ClearSheetContinuation.Subdivision.dyadicTargets_length]
    exact Eq.refl _
  rw [stepCount] at sampleBound
  simpa only [completeDyadicIntegralNormSqSumBound, movementBound, errorBound]
    using sampleBound

/-- A complete preparation with the stated dyadic requests satisfies the actual-cache squared-integral sum bound. -/
theorem completePreparedSegment_preparedIntegralNormSqSum_le {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient)
    (owner : Owner (curve.polynomial.eval start))
    (sheet : Fin 2) (depth : Nat) (rootDiameter : Fraction.Rational)
    (rootDiameterPositive : 0 < rootDiameter)
    (prepared : PreparedClearPathModels.CompleteSegment segment
      within owner)
    (requests_eq : prepared.subdivision.requests =
      PreparedSheetContinuation.Subdivision.dyadicRequests depth
        PreparedClearPathModels.zeroEndpoint
          PreparedClearPathModels.oneEndpoint rootDiameter
            rootDiameterPositive) :
    Norm.Sum.Basic.gaussianNormSqSum
      ((prepared.centeredEdges curve differential sheet).map
        fun child => child.model.integralSample) <=
      completePreparedDyadicIntegralNormSqSumBound differential segment within
        owner prepared depth := by
  let movementBound := quarterRadius
    (geometricMovement segment
      PreparedClearPathModels.zeroEndpoint.parameter
      PreparedClearPathModels.oneEndpoint.parameter) depth
  let errorBound := localModelErrorBound differential segment
    (subdivisionPreparedRootDiameterMaximum prepared.subdivision) depth
      PreparedClearPathModels.zeroEndpoint.parameter
      PreparedClearPathModels.oneEndpoint.parameter
  let subdivision := prepared.subdivision
  let centers := PreparedSubdivisionAutomaticModels.canonicalCenterStates
    curve differential sheet subdivision
  have targets : RequestTargets segment movementBound rootDiameter
      PreparedClearPathModels.zeroEndpoint subdivision.requests := by
    rw [requests_eq]
    exact dyadicRequests_targets segment depth
      PreparedClearPathModels.zeroEndpoint
        PreparedClearPathModels.oneEndpoint rootDiameter
          rootDiameterPositive
  have requestBounds := subdivision_childBounds curve differential segment
    within sheet movementBound rootDiameter subdivision targets centers
  have actualErrorBound :=
    centeredEdges_childModelErrorBound_at_actualMaximum curve differential
      segment within sheet movementBound subdivision centers requestBounds.1
  have movementBoundNonnegative : 0 <= movementBound :=
    quarterRadius_nonneg
      (Norm.Basic.normSq_nonneg _) depth
  change
    Norm.Sum.Basic.gaussianNormSqSum
      ((PreparedSubdivisionModelCore.centeredEdges curve differential
        sheet subdivision centers).map
          fun child => child.model.integralSample) <= _
  have sampleBound :=
    centeredEdges_integralNormSqSum_le_of_childBounds curve differential
      segment within sheet movementBound errorBound movementBoundNonnegative
        subdivision centers requestBounds.1 actualErrorBound
  have stepCount : subdivision.stepCount = 2 ^ depth := by
    rw [← PreparedSheetContinuation.Subdivision.requests_length,
      requests_eq]
    dsimp only [PreparedSheetContinuation.Subdivision.dyadicRequests]
    rewrite [PreparedSheetContinuation.Subdivision.requestsAtDiameter_length,
      ClearSheetContinuation.Subdivision.dyadicTargets_length]
    exact Eq.refl _
  rw [stepCount] at sampleBound
  simpa only [completePreparedDyadicIntegralNormSqSumBound, movementBound,
    errorBound, subdivision] using sampleBound

end

open Purelib.Approximation.Rational in
open Purelib.Data.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Integration.Polynomial.Gaussian.Path in
open Purelib.Polynomial in
open Purelib.Curves.Hyperelliptic.Paths in
/-- A successful complete dyadic preparation satisfies the requested-diameter aggregate allowance bound.

Scale the total weighted bound by the exact retained dyadic cell count, matching the definition of aggregate allowance.
-/
theorem completeSegmentOfTryDyadic_aggregateAllowance_le {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient)
    (owner : Owner (curve.polynomial.eval start))
    (sheet : Fin 2) (depth : Nat) (rootDiameter : Fraction.Rational)
    (rootDiameterPositive : 0 < rootDiameter)
    {subdivision : PreparedSheetContinuation.Subdivision segment
      within PreparedClearPathModels.zeroEndpoint
        (PreparedClearPathModels.ownerAtStart segment owner)}
    (success :
      PreparedSheetContinuation.Subdivision.tryDyadic segment
          within PreparedClearPathModels.zeroEndpoint
            PreparedClearPathModels.oneEndpoint
              (PreparedClearPathModels.ownerAtStart segment owner)
                depth rootDiameter rootDiameterPositive = some subdivision) :
    let prepared :=
      PreparedClearPathModels.CompleteSegment.ofTryDyadic segment
        within owner depth rootDiameter rootDiameterPositive success
    (Basic.PathModel.mk
      ((prepared.centeredEdges curve differential sheet).map
        PreparedSubdivisionModelCore.CenteredEdge.model)).aggregateAllowance <=
      completeDyadicAggregateBound differential segment rootDiameter depth := by
  let movementBound := quarterRadius
    (geometricMovement segment
      PreparedClearPathModels.zeroEndpoint.parameter
      PreparedClearPathModels.oneEndpoint.parameter) depth
  let errorBound := localModelErrorBound differential segment rootDiameter
    depth PreparedClearPathModels.zeroEndpoint.parameter
      PreparedClearPathModels.oneEndpoint.parameter
  let prepared :=
    PreparedClearPathModels.CompleteSegment.ofTryDyadic segment
      within owner depth rootDiameter rootDiameterPositive success
  let centers :=
    PreparedSubdivisionAutomaticModels.canonicalCenterStates curve
      differential sheet subdivision
  have bounds := trySteps_childBounds curve differential segment within sheet
    movementBound rootDiameter
      (PreparedSheetContinuation.Subdivision.dyadicRequests depth
        PreparedClearPathModels.zeroEndpoint
          PreparedClearPathModels.oneEndpoint rootDiameter
            rootDiameterPositive)
      PreparedClearPathModels.zeroEndpoint
      (PreparedClearPathModels.ownerAtStart segment owner)
      (dyadicRequests_targets segment depth
        PreparedClearPathModels.zeroEndpoint
          PreparedClearPathModels.oneEndpoint rootDiameter
            rootDiameterPositive)
      success centers
  change
    (Basic.PathModel.mk
      ((PreparedSubdivisionModelCore.centeredEdges curve differential
        sheet subdivision centers).map
          PreparedSubdivisionModelCore.CenteredEdge.model)).aggregateAllowance <= _
  unfold Basic.PathModel.aggregateAllowance
  rw [Map.length_map]
  have totalBound := totalWeightedAllowance_le_of_childBounds movementBound
    errorBound _ bounds.1 bounds.2
  have countNonnegative : (0 : Fraction.Rational) <=
      ((PreparedSubdivisionModelCore.centeredEdges curve differential
        sheet subdivision centers).length : Fraction.Rational) :=
    acceptedCoordinateNatCast_nonnegative _
  have scaled :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct totalBound
      countNonnegative
  rw [centeredEdges_length_eq_stepCount curve differential sheet subdivision
      centers,
    PreparedSheetContinuation.Subdivision.tryDyadic_stepCount
      segment within PreparedClearPathModels.zeroEndpoint
        PreparedClearPathModels.oneEndpoint
          (PreparedClearPathModels.ownerAtStart segment owner)
            depth rootDiameter rootDiameterPositive success] at scaled
  rw [centeredEdges_length_eq_stepCount curve differential sheet subdivision
      centers,
    PreparedSheetContinuation.Subdivision.tryDyadic_stepCount
      segment within PreparedClearPathModels.zeroEndpoint
        PreparedClearPathModels.oneEndpoint
          (PreparedClearPathModels.ownerAtStart segment owner)
            depth rootDiameter rootDiameterPositive success]
  simpa only [completeDyadicAggregateBound,
    completeDyadicTotalWeightedBound, movementBound, errorBound] using scaled

open Purelib.Integration.Polynomial.Gaussian.Path in
/-- Bound the total parent-child comparison allowance from common child movement and model-error bounds.

Each retained child contributes its movement bound times twice the sum of the original parent's local allowance and
sixteen times the child-error bound. -/
theorem totalComparisonAllowance_le_of_childBounds {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (parent : CenteredEdge curve differential)
    (movementBound errorBound : Fraction.Rational) :
    forall (children : List (CenteredEdge curve differential)),
      ChildMovementBound movementBound children ->
      ChildModelErrorBound errorBound children ->
      (Basic.PathModel.mk
        (children.map (fun child =>
          Basic.PathModel.comparisonCell
            parent.model child.model))).totalWeightedAllowance <=
        (children.length : Fraction.Rational) *
          (movementBound *
            (2 * (parent.model.localAllowance + 16 * errorBound)))
  | [], .nil, .nil => by
      simp only [List.map_nil,
        Basic.PathModel.totalWeightedAllowance_eq_foldr,
        List.foldr_nil, List.length_nil, Nat.cast_zero,
        Fraction.Field.zero_mul_direct]
      exact le_rfl
  | child :: children, .cons movementHead movementTail,
      .cons errorHead errorTail => by
      have headBound := comparisonCenteredEdge_weightedAllowance_le
        parent child movementBound errorBound movementHead errorHead
      have tailBound := totalComparisonAllowance_le_of_childBounds
        parent movementBound errorBound children movementTail errorTail
      simp only [Basic.PathModel.totalWeightedAllowance_eq_foldr] at tailBound
      simp only [List.map_cons,
        Basic.PathModel.totalWeightedAllowance_eq_foldr,
        List.foldr_cons, List.length_cons, Nat.cast_succ]
      calc
        (Basic.PathModel.comparisonCell
            parent.model child.model).weightedAllowance +
            (children.map (fun remaining =>
              Basic.PathModel.comparisonCell
                parent.model remaining.model)).foldr
                (fun cell total => cell.weightedAllowance + total) 0 <=
          movementBound *
              (2 * (parent.model.localAllowance + 16 * errorBound)) +
            (children.length : Fraction.Rational) *
              (movementBound *
                (2 * (parent.model.localAllowance + 16 * errorBound))) :=
          add_le_add headBound tailBound
        _ = ((children.length : Fraction.Rational) + 1) *
            (movementBound *
              (2 * (parent.model.localAllowance + 16 * errorBound))) := by
          ring1

open Purelib.Integration.Polynomial.Gaussian.Cell in
open Purelib.Integration.Polynomial.Gaussian.Path in
/-- Total weighted allowance is additive under concatenation of the original cell lists. -/
theorem totalWeightedAllowance_append
    (first second :
      List Basic.CellModel) :
    (Basic.PathModel.mk
      (first ++ second)).totalWeightedAllowance =
      (Basic.PathModel.mk
        first).totalWeightedAllowance +
      (Basic.PathModel.mk
        second).totalWeightedAllowance := by
  induction first with
  | nil =>
      simp only [List.nil_append,
        Basic.PathModel.totalWeightedAllowance_eq_foldr,
        List.foldr_nil]
      rw [zero_add]
  | cons cell remaining inductionHypothesis =>
      simp only [List.cons_append,
        Basic.PathModel.totalWeightedAllowance_eq_foldr,
        List.foldr_cons]
      simp only [Basic.PathModel.totalWeightedAllowance_eq_foldr] at inductionHypothesis
      change
        (remaining ++ second).foldr
            (fun resourceModel total => resourceModel.weightedAllowance + total) 0 =
          remaining.foldr
              (fun resourceModel total => resourceModel.weightedAllowance + total) 0 +
            second.foldr
              (fun resourceModel total => resourceModel.weightedAllowance + total) 0 at inductionHypothesis
      rw [inductionHypothesis]
      ring1

open Purelib.Data.Gaussian in
/-- The sum of squared Gaussian norms is additive under list concatenation. -/
theorem gaussianNormSqSum_append (first second : List Basic.Canonical) :
    Norm.Sum.Basic.gaussianNormSqSum (first ++ second) =
      Norm.Sum.Basic.gaussianNormSqSum first +
        Norm.Sum.Basic.gaussianNormSqSum second := by
  induction first with
  | nil =>
      simp only [List.nil_append,
        Norm.Sum.Basic.gaussianNormSqSum]
      rw [zero_add]
  | cons value remaining inductionHypothesis =>
      simp only [List.cons_append,
        Norm.Sum.Basic.gaussianNormSqSum]
      rw [inductionHypothesis]
      ring1

open Purelib.Integration.Polynomial.Gaussian.Cell in
/-- Transport a compatible constant-path refinement along an equality of its child-cell list. -/
@[expose] public def castCompatibleChildren
    {parents first second :
      List Basic.CellModel}
    (refinement : CompatibleConstantPathRefinement parents first)
    (equal : first = second) :
    CompatibleConstantPathRefinement parents second :=
  equal ▸ refinement

open Purelib.Integration.Polynomial.Gaussian.Cell in
open Purelib.Integration.Polynomial.Gaussian.Path in
/-- Transport along a child-list equality preserves the original refinement's comparison allowance. -/
theorem castCompatibleChildren_comparisonAllowance_eq
    {parents first second :
      List Basic.CellModel}
    (refinement : CompatibleConstantPathRefinement parents first)
    (equal : first = second) :
    (PathModel.CompatibleConstantPathRefinement.comparisonAllowance (castCompatibleChildren
      refinement equal)) =
      (PathModel.CompatibleConstantPathRefinement.comparisonAllowance refinement) := by
  cases equal
  rfl

namespace DirectParentBlock

/-- Natural-number casts into the rational coordinate field are nonnegative. -/
theorem coordinateNatCast_nonnegative (value : Nat) :
    (0 : Fraction.Rational) <= (value : Fraction.Rational) := by
  induction value with
  | zero => exact le_rfl
  | succ value inductionHypothesis =>
      rw [Nat.cast_succ]
      exact add_nonneg inductionHypothesis (by decide)

/-- Every natural power of a nonzero rational coordinate is nonzero. -/
private theorem coordinatePow_ne_zero (value : Fraction.Rational)
    (nonzero : value ≠ 0) : forall exponent : Nat, value ^ exponent ≠ 0
  | 0 => by
      change (1 : Fraction.Rational) ≠ 0
      decide
  | exponent + 1 => by
      rw [pow_succ]
      exact Fraction.Field.mul_ne_zero_direct
        (coordinatePow_ne_zero value nonzero exponent) nonzero

open Purelib.Approximation.Rational in
/-- The square of the dyadic cell count cancels the quarter-radius scaling exactly.

Both occurrences of the dyadic count use the displayed depth. The existing
quarter-radius cancellation applies to the original scalar without a sign condition. -/
theorem dyadicCountSquare_mul_quarterRadius
    (scale : Fraction.Rational) (depth : Nat) :
    ((2 ^ depth : Nat) : Fraction.Rational) *
        (((2 ^ depth : Nat) : Fraction.Rational) *
          quarterRadius scale depth) =
      scale :=
  Geometric.DyadicCount.dyadic_count_cancel scale depth

open Purelib.Integration.Polynomial.Gaussian.Cell in
/-- Replace each retained child model's local allowance by the same supplied nonnegative value.

The original child displacements and samples remain those of their models; only the common allowance is specified anew.
-/
@[expose] def constantAllowanceCells {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    {parent : CenteredEdge curve differential}
    (block : DirectParentBlock parent) (allowance : Fraction.Rational)
    (allowanceNonnegative : 0 <= allowance) :
    List Basic.CellModel :=
  block.children.map fun child =>
    child.model.withAllowance allowance allowanceNonnegative

open Purelib.Data.Gaussian in
open Purelib.Integration.Polynomial.Gaussian.Cell in
open Purelib.Integration.Polynomial.Gaussian.Path in
/-- Common child movement bounds control total weighted allowance after assigning one nonnegative local allowance. -/
private theorem totalConstantAllowance_le_of_movements {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (movementBound allowance : Fraction.Rational)
    (allowanceNonnegative : 0 <= allowance) :
    forall (children : List (CenteredEdge curve differential)),
      ChildMovementBound movementBound children ->
      (Basic.PathModel.mk
        (children.map fun child =>
          child.model.withAllowance allowance
            allowanceNonnegative)).totalWeightedAllowance <=
        (children.length : Fraction.Rational) * (movementBound * allowance)
  | [], .nil => by
      simp only [List.map_nil,
        Basic.PathModel.totalWeightedAllowance_eq_foldr,
        List.foldr_nil, List.length_nil, Nat.cast_zero,
        Fraction.Field.zero_mul_direct]
      exact le_rfl
  | child :: children, .cons head tail => by
      have headBound :
          (child.model.withAllowance allowance
            allowanceNonnegative).weightedAllowance <=
            movementBound * allowance := by
        unfold Basic.CellModel.weightedAllowance
        rw [Basic.CellModel.withAllowance_displacement]
        rw [PreparedSubdivisionModelCore.CenteredEdge.model_displacement, ← Norm.Basic.normSq_eq_canonical]
        change geometricMovement child.edge.segment child.edge.left.parameter
          child.edge.request.endpoint.parameter * allowance <= movementBound * allowance
        rw [← preparedEdge_pointMovement_eq_geometric child.edge]
        exact Arithmetic.mul_le_mul_of_nonneg_right_direct head
          allowanceNonnegative
      have tailBound := totalConstantAllowance_le_of_movements movementBound
        allowance allowanceNonnegative children tail
      simp only [Basic.PathModel.totalWeightedAllowance_eq_foldr] at tailBound
      simp only [List.map_cons,
        Basic.PathModel.totalWeightedAllowance_eq_foldr,
        List.foldr_cons, List.length_cons, Nat.cast_succ]
      calc
        (child.model.withAllowance allowance
              allowanceNonnegative).weightedAllowance +
            (children.map fun remaining =>
              remaining.model.withAllowance allowance
                allowanceNonnegative).foldr
              (fun resourceModel total => resourceModel.weightedAllowance + total) 0 <=
          movementBound * allowance +
            (children.length : Fraction.Rational) *
              (movementBound * allowance) :=
          add_le_add headBound tailBound
        _ = ((children.length : Fraction.Rational) + 1) *
            (movementBound * allowance) := by ring1

section
open Purelib.Approximation.Rational
open Purelib.Integration.Polynomial.Gaussian.Path
/-- Uniform-allowance child models have aggregate allowance at most the original interval movement times that allowance.

The retained child count and quarter-scale movement bounds cancel their dyadic factors exactly. -/
theorem constantAllowanceCells_aggregateAllowance_le {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    {parent : CenteredEdge curve differential}
    (block : DirectParentBlock parent) (allowance : Fraction.Rational)
    (allowanceNonnegative : 0 <= allowance) :
    (Basic.PathModel.mk
      (block.constantAllowanceCells allowance
        allowanceNonnegative)).aggregateAllowance <=
      geometricMovement parent.edge.segment parent.edge.left.parameter
        parent.edge.request.endpoint.parameter * allowance := by
  let movementBound := quarterRadius
    (geometricMovement parent.edge.segment parent.edge.left.parameter
      parent.edge.request.endpoint.parameter) block.depth
  have totalBound := totalConstantAllowance_le_of_movements movementBound
    allowance allowanceNonnegative block.children block.movements
  unfold Basic.PathModel.aggregateAllowance
  unfold constantAllowanceCells
  rw [Map.length_map, block.childCount]
  have countNonnegative :
      (0 : Fraction.Rational) <= ((2 ^ block.depth : Nat) : Fraction.Rational) :=
    coordinateNatCast_nonnegative _
  have scaled :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct totalBound
      countNonnegative
  rw [block.childCount] at scaled
  simp only [Basic.PathModel.totalWeightedAllowance_eq_foldr] at scaled ⊢
  calc
    ((2 ^ block.depth : Nat) : Fraction.Rational) *
        (block.children.map fun child =>
          child.model.withAllowance allowance
            allowanceNonnegative).foldr
          (fun cell total => cell.weightedAllowance + total) 0 <=
      ((2 ^ block.depth : Nat) : Fraction.Rational) *
        (((2 ^ block.depth : Nat) : Fraction.Rational) *
          (movementBound * allowance)) := scaled
    _ = (((2 ^ block.depth : Nat) : Fraction.Rational) *
          (((2 ^ block.depth : Nat) : Fraction.Rational) * movementBound)) *
        allowance := by ring1
    _ = geometricMovement parent.edge.segment parent.edge.left.parameter
          parent.edge.request.endpoint.parameter * allowance := by
      rw [dyadicCountSquare_mul_quarterRadius]

/-- Bound a direct parent block's aggregate allowance by its dyadic count and common movement-error product. -/
theorem aggregateAllowance_le {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    {parent : CenteredEdge curve differential}
    (block : DirectParentBlock parent) :
    (Basic.PathModel.mk
      (block.children.map
        PreparedSubdivisionModelCore.CenteredEdge.model)).aggregateAllowance <=
      ((2 ^ block.depth : Nat) : Fraction.Rational) *
        (((2 ^ block.depth : Nat) : Fraction.Rational) *
          (quarterRadius
            (geometricMovement parent.edge.segment parent.edge.left.parameter
              parent.edge.request.endpoint.parameter) block.depth *
            (16 * localModelErrorBound differential parent.edge.segment
              block.rootDiameter block.depth parent.edge.left.parameter
                parent.edge.request.endpoint.parameter))) := by
  unfold Basic.PathModel.aggregateAllowance
  rw [Map.length_map, block.childCount]
  let movementBound := quarterRadius
    (geometricMovement parent.edge.segment parent.edge.left.parameter
      parent.edge.request.endpoint.parameter) block.depth
  let errorBound := localModelErrorBound differential parent.edge.segment
    block.rootDiameter block.depth parent.edge.left.parameter
      parent.edge.request.endpoint.parameter
  have totalBound := totalWeightedAllowance_le_of_childBounds
    movementBound errorBound block.children block.movements block.errors
  have lengthNonnegative :
      (0 : Fraction.Rational) <= (block.children.length : Fraction.Rational) := by
    exact coordinateNatCast_nonnegative block.children.length
  have scaled :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct totalBound
      lengthNonnegative
  rw [block.childCount] at scaled
  simpa only [movementBound, errorBound] using scaled

/-- A direct parent block's aggregate allowance is bounded by the original interval movement times sixteen times its
local model-error bound. -/
theorem aggregateAllowance_le_local {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    {parent : CenteredEdge curve differential}
    (block : DirectParentBlock parent) :
    (Basic.PathModel.mk
      (block.children.map
        PreparedSubdivisionModelCore.CenteredEdge.model)).aggregateAllowance <=
      geometricMovement parent.edge.segment parent.edge.left.parameter
          parent.edge.request.endpoint.parameter *
        (16 * localModelErrorBound differential parent.edge.segment
          block.rootDiameter block.depth parent.edge.left.parameter
            parent.edge.request.endpoint.parameter) := by
  calc
    (Basic.PathModel.mk
        (block.children.map
          PreparedSubdivisionModelCore.CenteredEdge.model)).aggregateAllowance <=
      ((2 ^ block.depth : Nat) : Fraction.Rational) *
        (((2 ^ block.depth : Nat) : Fraction.Rational) *
          (quarterRadius
            (geometricMovement parent.edge.segment parent.edge.left.parameter
              parent.edge.request.endpoint.parameter) block.depth *
            (16 * localModelErrorBound differential parent.edge.segment
              block.rootDiameter block.depth parent.edge.left.parameter
                parent.edge.request.endpoint.parameter))) :=
      block.aggregateAllowance_le
    _ = (((2 ^ block.depth : Nat) : Fraction.Rational) *
          (((2 ^ block.depth : Nat) : Fraction.Rational) *
            quarterRadius
              (geometricMovement parent.edge.segment parent.edge.left.parameter
                parent.edge.request.endpoint.parameter) block.depth)) *
        (16 * localModelErrorBound differential parent.edge.segment
          block.rootDiameter block.depth parent.edge.left.parameter
            parent.edge.request.endpoint.parameter) := by
      ring1
    _ = geometricMovement parent.edge.segment parent.edge.left.parameter
          parent.edge.request.endpoint.parameter *
        (16 * localModelErrorBound differential parent.edge.segment
          block.rootDiameter block.depth parent.edge.left.parameter
            parent.edge.request.endpoint.parameter) := by
      rw [dyadicCountSquare_mul_quarterRadius]

end

/-- Read the compatible constant-path refinement from the retained root comparisons and displacement equalities. -/
@[expose] def toCompatible {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    {parent : CenteredEdge curve differential}
    (block : DirectParentBlock parent) :
    CompatibleConstantPathRefinement [parent.model]
      (block.children.map
        PreparedSubdivisionModelCore.CenteredEdge.model) := by
  let refinement :=
    PreparedSubdivisionModelCore.CenteredEdgeRefinement.cons parent
      block.roots block.displacement_eq
      (PreparedSubdivisionModelCore.CenteredEdgeRefinement.nil
        (curve := curve) (differential := differential))
  simpa only [List.map_cons, List.map_nil, Append.append_nil] using
    refinement.toCompatible

end DirectParentBlock

/-- A direct refinement block for each entry of the original parent-edge list.

The dependent list retains each parent's own dyadic child block, including its geometric, root-comparison and
quantitative certificates. -/
inductive DirectBlockRefinement {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :
    List (CenteredEdge curve differential) -> Type 2
  /-- The empty original parent list has no refinement blocks. -/ | nil : DirectBlockRefinement []
  /-- Retain the direct block of the original head parent and the refinement of the original tail. -/ | cons {parent :
    CenteredEdge curve differential}
      {remaining : List (CenteredEdge curve differential)}
      (block : DirectParentBlock parent)
      (tail : DirectBlockRefinement remaining) :
      DirectBlockRefinement (parent :: remaining)

constructive_injectivity DirectBlockRefinement

namespace DirectBlockRefinement

/-- Concatenate the child-edge lists of the retained direct refinement blocks in parent order. -/
@[expose] def children {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :
    {parents : List (CenteredEdge curve differential)} ->
      DirectBlockRefinement parents ->
        List (CenteredEdge curve differential)
  | [], .nil => []
  | _ :: _, .cons block tail => block.children ++ tail.children

/-- Read the original centered-edge refinement from each direct block's root comparisons and displacement equality. -/
@[expose] def toCenteredEdgeRefinement {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :
    forall {parents : List (CenteredEdge curve differential)}
      (blocks : DirectBlockRefinement parents),
      PreparedSubdivisionModelCore.CenteredEdgeRefinement parents
        blocks.children
  | [], .nil => .nil
  | _ :: _, .cons block tail =>
      .cons _ block.roots block.displacement_eq
        tail.toCenteredEdgeRefinement

/-- Read the compatible constant-path refinement from the retained root comparisons and displacement equalities. -/
@[expose] def toCompatible {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    {parents : List (CenteredEdge curve differential)}
    (blocks : DirectBlockRefinement parents) :
    CompatibleConstantPathRefinement
      (parents.map PreparedSubdivisionModelCore.CenteredEdge.model)
      (blocks.children.map
        PreparedSubdivisionModelCore.CenteredEdge.model) :=
  blocks.toCenteredEdgeRefinement.toCompatible

/-- Every child retained by a direct block refinement has a strictly increasing parameter interval. -/
theorem childrenProper {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :
    forall {parents : List (CenteredEdge curve differential)}
      (blocks : DirectBlockRefinement parents),
      PreparedDyadicRefinements.AllParentsProper blocks.children
  | [], .nil => trivial
  | _ :: _, .cons block tail =>
      allParentsProper_append block.proper tail.childrenProper

open Purelib.Geometry.Path.Gaussian in
/-- Replace each parent of the supplied direct path chain by its retained child chain.

The resulting chain uses the exact concatenated child list and preserves the original lifted start and finish indices.
-/
@[expose] def refinedChain {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :
    forall {parents : List (CenteredEdge curve differential)}
      {start finish : Lifted.Basic.LiftedPoint 2}
      (blocks : DirectBlockRefinement parents),
      DirectPathChain parents (start := start) (finish := finish) ->
        DirectPathChain blocks.children (start := start) (finish := finish)
  | [], _, _, .nil, .nil point => .nil point
  | _ :: _, _, _, .cons block tailBlocks, .cons _ tailChain =>
      block.chain.append (refinedChain tailBlocks tailChain)

end DirectBlockRefinement

open Purelib.Geometry.Path.Gaussian in
/-- A proper ordered centered-edge list with its original lifted endpoints and direct path chain.

The chain is indexed by the same parent list, so subsequent refinements retain endpoint and sheet continuity. -/
structure DirectRefinementState {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus) where
  /-- The original lifted starting point, including its retained sheet. -/ start : Lifted.Basic.LiftedPoint 2
  /-- The original lifted finishing point, including its retained sheet. -/ finish : Lifted.Basic.LiftedPoint 2
  /-- The original ordered centered-edge list indexing the retained chain. -/ parents : List (CenteredEdge curve
    differential)
  /-- Every retained parent or child interval is strictly increasing, as indexed by this record. -/ proper :
    PreparedDyadicRefinements.AllParentsProper parents
  /-- The chain of this record's exact retained edge list at its original lifted endpoint indices. -/ chain :
    DirectPathChain parents (start := start) (finish := finish)

constructive_injectivity DirectRefinementState

end Purelib.Curves.Hyperelliptic.Integration.PreparedDirectDyadicRefinements
