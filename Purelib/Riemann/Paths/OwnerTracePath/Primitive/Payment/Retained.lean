module

public import Purelib.Riemann.Paths.OwnerTracePath.Primitive.Payment
public import Purelib.Data.Cached

open Purelib.Data.Rat (AccuracyRequest)
/-! # Checked aggregate payment of a retained observation spine

The original local request and all observations remain unchanged. The
actual link count determines an inverse available whole request and the
local request needed for a supplied target. The retained comparison is an
allocation test: failure leaves that exact numerical requirement unpaid.
-/

public section

namespace Purelib.Riemann.Paths.OwnerTracePath.OwnerPath.Primitive.Spine

open Purelib
open Purelib.Algebra.Quadratic.Pair.Polynomial (Coefficients Expression)
open Purelib.Approximation.Rational.Budget
open Purelib.Data (Cached)
open Purelib.Data.Gaussian
open Purelib.Data (Cached)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Riemann.Paths.OwnerTraceReadings (Owner)

variable {polynomial : Coefficients} {expression : Expression polynomial} {accuracy : AccuracyRequest}
variable {start finish : Canonical} {left : Owner (polynomial.eval start)} {right : Owner (polynomial.eval finish)}
variable {path : OwnerPath polynomial start left finish right}

set_option genInjectivity false in
/-- A checked allocation retains the whole old spine, both requests, actual count, computed budgets and decision.

The original Decidable carries either the sufficient allocation proof or
its negation. An unpaid allocation does not assert that the observed sum
violates the target. Its inverse available request and count-squared
estimate remain valid for the same unchanged observations in either case.
-/
structure Payment (observed : Spine expression accuracy path) (requested : AccuracyRequest)
    (budgetCount : Nat) where
  /-- The SAME whole observation spine; payment checking never re-observes its vertices. -/
  retained : Cached observed
  /-- The actual unchanged local request retained with the old observations. -/
  oldAccuracy : Cached accuracy
  /-- The supplied whole-word target as retained data. -/
  target : Cached requested
  /-- The exact original path-link occurrence count. -/
  count : Cached budgetCount
  /-- The count is certified by the SAME retained path, including repeated and stationary links. -/
  path_count : path.vertices.length = count.value
  /-- The local request actually required by this whole target and literal occurrence count. -/
  required : Cached (localRequest target.value count.value)
  /-- The whole request already payable by the unchanged observations at this actual count. -/
  available : Cached (requestFor oldAccuracy.value count.value)
  /-- The computed count-squared error estimate, with both actual count factors retained. -/
  estimate : Cached (Aggregate.countCoordinate count.value *
    (Aggregate.countCoordinate count.value * oldAccuracy.value.tolerance))
  /-- The original finite allocation decision, retaining the positive or negative proof.

  The negative branch identifies only insufficient allocation evidence at
  the old request. It keeps the complete attempted spine and exact required
  request; it is not an invalidity or impossibility certificate for the sum.
  -/
  allocation : Cached (inferInstance : Decidable (oldAccuracy.value.tolerance ≤ required.value.tolerance))

namespace Payment

/-- Compute the finite allocation once while retaining every old observation and its unchanged local request.

The count certificate concerns the literal supplied path. No path, Query,
Point, join, Vertex or stationary comparison is constructed here.
-/
def build (observed : Spine expression accuracy path) (target : AccuracyRequest) (count : Nat)
    (sameCount : path.vertices.length = count) : Payment observed target count :=
  let required := localRequest target count
  let available := requestFor accuracy count
  let estimate := Aggregate.countCoordinate count *
    (Aggregate.countCoordinate count * accuracy.tolerance)
  let allocation : Decidable (accuracy.tolerance ≤ required.tolerance) := inferInstance
  { retained := ⟨observed, rfl⟩
    oldAccuracy := ⟨accuracy, rfl⟩
    target := ⟨target, rfl⟩
    count := ⟨count, rfl⟩
    path_count := sameCount
    required := ⟨required, rfl⟩
    available := ⟨available, rfl⟩
    estimate := ⟨estimate, rfl⟩
    allocation := ⟨allocation, rfl⟩ }

variable {observed : Spine expression accuracy path} {requested : AccuracyRequest} {budgetCount : Nat}
variable (attempted : Payment observed requested budgetCount)

/-- The actual cached observations satisfy the computed finite estimate in either allocation branch. -/
theorem estimate_bound : Norm.Basic.normSq (Norm.Sum.Basic.gaussianSum attempted.retained.value.jumps) ≤
    attempted.estimate.value := by
  have bounded := attempted.retained.value.jumps_error_le
  rewrite [attempted.path_count] at bounded
  have estimate : attempted.estimate.value =
      Aggregate.countCoordinate attempted.count.value *
        (Aggregate.countCoordinate attempted.count.value * accuracy.tolerance) := by
    calc
      attempted.estimate.value = Aggregate.countCoordinate attempted.count.value *
          (Aggregate.countCoordinate attempted.count.value * attempted.oldAccuracy.value.tolerance) :=
        attempted.estimate.eq
      _ = Aggregate.countCoordinate attempted.count.value *
          (Aggregate.countCoordinate attempted.count.value * accuracy.tolerance) := by
        rewrite [attempted.oldAccuracy.eq]
        rfl
  have upperEq : Aggregate.countCoordinate attempted.count.value *
      (Aggregate.countCoordinate attempted.count.value * accuracy.tolerance) =
      (attempted.count.value : Rational) * ((attempted.count.value : Rational) * accuracy.tolerance) := by
    rewrite [Aggregate.countCoordinate_eq]
    rfl
  exact Eq.mpr (congrArg (fun upper =>
    Norm.Basic.normSq (Norm.Sum.Basic.gaussianSum attempted.retained.value.jumps) ≤ upper)
    (estimate.trans upperEq)) bounded

/-- The inverse available request is always paid by the SAME old observations and actual count. -/
theorem available_bound : Norm.Basic.normSq (Norm.Sum.Basic.gaussianSum attempted.retained.value.jumps) <
    attempted.available.value.tolerance := by
  have inverse := (congrArg
    (fun request : AccuracyRequest => (localRequest request attempted.count.value).tolerance)
      attempted.available.eq).trans
    (congrArg AccuracyRequest.tolerance (localRequest_requestFor attempted.oldAccuracy.value attempted.count.value))
  have localBound : attempted.oldAccuracy.value.tolerance ≤
      (localRequest attempted.available.value attempted.count.value).tolerance :=
    Eq.mpr (congrArg (fun upper => attempted.oldAccuracy.value.tolerance ≤ upper) inverse)
      (Data.Rat.Fraction.Order.Basic.le_refl _)
  have localBound : accuracy.tolerance ≤
      (localRequest attempted.available.value attempted.count.value).tolerance :=
    Eq.mp (congrArg (fun req : AccuracyRequest => req.tolerance ≤ _) attempted.oldAccuracy.eq) localBound
  exact attempted.retained.value.jumps_error_lt attempted.available.value.positive attempted.path_count.le localBound

/-- A positive original allocation result pays the supplied target using exactly the retained observations. -/
theorem target_bound (paid : attempted.oldAccuracy.value.tolerance ≤ attempted.required.value.tolerance) :
    Norm.Basic.normSq (Norm.Sum.Basic.gaussianSum attempted.retained.value.jumps) <
      attempted.target.value.tolerance := by
  have paid : accuracy.tolerance ≤ (localRequest attempted.target.value attempted.count.value).tolerance :=
    Eq.mp (congrArg (fun req : AccuracyRequest => accuracy.tolerance ≤ req.tolerance) attempted.required.eq)
      (Eq.mp (congrArg (fun req : AccuracyRequest => req.tolerance ≤ attempted.required.value.tolerance)
        attempted.oldAccuracy.eq) paid)
  exact attempted.retained.value.jumps_error_lt attempted.target.value.positive attempted.path_count.le paid

end Payment

end Purelib.Riemann.Paths.OwnerTracePath.OwnerPath.Primitive.Spine

end
