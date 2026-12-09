module

public import Purelib.Riemann.Branches.ClearSheetContinuation
public import Purelib.Topology.Chain.PathBoundary
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! Exact endpoint joins in the original consecutive dyadic parameter word. -/

namespace Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision

open Purelib.Data.List
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

/-- The first consecutive edge starts at its original initial endpoint. -/
private theorem parameterEdgesFrom_first (current : Endpoint) (targets : List Endpoint)
    (bound : 0 < (parameterEdgesFrom current targets).length) :
    ((parameterEdgesFrom current targets)[0]'bound).left = current := by
  cases targets with
  | nil => exact (Nat.not_lt_zero 0 bound).elim
  | cons endpoint remaining => rfl

/-- Consecutive original parameter edges share the same retained endpoint. -/
private theorem parameterEdgesFrom_adjacent (current : Endpoint) (targets : List Endpoint)
    (index : Nat) (firstBound : index < (parameterEdgesFrom current targets).length)
    (lastBound : index + 1 < (parameterEdgesFrom current targets).length) :
    ((parameterEdgesFrom current targets)[index]'firstBound).right =
      ((parameterEdgesFrom current targets)[index + 1]'lastBound).left := by
  induction targets generalizing current index with
  | nil => exact (Nat.not_lt_zero index firstBound).elim
  | cons endpoint remaining ih =>
      cases index with
      | zero =>
          cases remaining with
          | nil => exact (Nat.lt_irrefl 1 lastBound).elim
          | cons next tail => rfl
      | succ index =>
          exact ih endpoint index (Nat.lt_of_succ_lt_succ firstBound)
            (Nat.lt_of_succ_lt_succ lastBound)

/-- The final original parameter edge finishes at the same original finite target. -/
private theorem parameterEdgesFrom_last (current : Endpoint) (targets : List Endpoint)
    (index : Nat) (bound : index < (parameterEdgesFrom current targets).length)
    (final : index + 1 = (parameterEdgesFrom current targets).length) :
    ((parameterEdgesFrom current targets)[index]'bound).right = finalTarget current targets := by
  induction targets generalizing current index with
  | nil => exact (Nat.not_lt_zero index bound).elim
  | cons endpoint remaining ih =>
      cases index with
      | zero =>
          cases remaining with
          | nil => rfl
          | cons next tail =>
              have impossible : False := Nat.noConfusion (Nat.succ.inj final)
              exact impossible.elim
      | succ index =>
          exact ih endpoint index (Nat.lt_of_succ_lt_succ bound) (Nat.succ.inj final)

/-- The first actual dyadic edge starts at its same supplied initial endpoint. -/
public theorem dyadicEdges_first (depth : Nat) (left right : Endpoint)
    (bound : 0 < (dyadicEdges depth left right).length) :
    ((dyadicEdges depth left right)[0]'bound).left = left := by
  have word := parameterEdgesFrom_dyadicTargets depth left right
  have originalBound : 0 < (parameterEdgesFrom left (dyadicTargets depth left right)).length :=
    bound.trans_eq (congrArg List.length word).symm
  have selected : ((parameterEdgesFrom left (dyadicTargets depth left right))[0]'originalBound) =
      ((dyadicEdges depth left right)[0]'bound) := getElem_congr word rfl originalBound
  exact (congrArg ParameterEdge.left selected).symm.trans
    (parameterEdgesFrom_first left (dyadicTargets depth left right) originalBound)

/-- Consecutive actual dyadic edges share their same saved original endpoint. -/
public theorem dyadicEdges_adjacent (depth : Nat) (left right : Endpoint) (index : Nat)
    (firstBound : index < (dyadicEdges depth left right).length)
    (lastBound : index + 1 < (dyadicEdges depth left right).length) :
    ((dyadicEdges depth left right)[index]'firstBound).right =
      ((dyadicEdges depth left right)[index + 1]'lastBound).left := by
  have word := parameterEdgesFrom_dyadicTargets depth left right
  have originalFirst : index < (parameterEdgesFrom left (dyadicTargets depth left right)).length :=
    firstBound.trans_eq (congrArg List.length word).symm
  have originalLast : index + 1 < (parameterEdgesFrom left (dyadicTargets depth left right)).length :=
    lastBound.trans_eq (congrArg List.length word).symm
  have firstEntry : ((parameterEdgesFrom left (dyadicTargets depth left right))[index]'originalFirst) =
      ((dyadicEdges depth left right)[index]'firstBound) := getElem_congr word rfl originalFirst
  have lastEntry : ((parameterEdgesFrom left (dyadicTargets depth left right))[index + 1]'originalLast) =
      ((dyadicEdges depth left right)[index + 1]'lastBound) := getElem_congr word rfl originalLast
  have firstRead := congrArg ParameterEdge.right firstEntry
  have lastRead := congrArg ParameterEdge.left lastEntry
  exact firstRead.symm.trans
    ((parameterEdgesFrom_adjacent left (dyadicTargets depth left right) index originalFirst originalLast).trans
      lastRead)

/-- The final actual dyadic edge finishes at its same supplied final endpoint. -/
public theorem dyadicEdges_last (depth : Nat) (left right : Endpoint) (index : Nat)
    (bound : index < (dyadicEdges depth left right).length)
    (final : index + 1 = (dyadicEdges depth left right).length) :
    ((dyadicEdges depth left right)[index]'bound).right = right := by
  have word := parameterEdgesFrom_dyadicTargets depth left right
  have originalBound : index < (parameterEdgesFrom left (dyadicTargets depth left right)).length :=
    bound.trans_eq (congrArg List.length word).symm
  have originalFinal : index + 1 = (parameterEdgesFrom left (dyadicTargets depth left right)).length :=
    final.trans (congrArg List.length word).symm
  have selectedEntry : ((parameterEdgesFrom left (dyadicTargets depth left right))[index]'originalBound) =
      ((dyadicEdges depth left right)[index]'bound) := getElem_congr word rfl originalBound
  have selected := congrArg ParameterEdge.right selectedEntry
  exact selected.symm.trans
    ((parameterEdgesFrom_last left (dyadicTargets depth left right) index originalBound originalFinal).trans
      (dyadicTargets_finalTarget depth left right))

/-- The original ordered dyadic edges form one exact path between their supplied endpoints.

Every midpoint is the original proof-bearing endpoint shared by the two
recursive halves. Concatenation retains both complete ordered edge lists,
including repeated and stationary endpoint occurrences.
-/
public theorem dyadicEdges_path (depth : Nat) (left right : Endpoint) :
    PathEndpoints ParameterEdge.left ParameterEdge.right (dyadicEdges depth left right) left right := by
  induction depth generalizing left right with
  | zero => exact .cons (.nil right)
  | succ depth previous =>
      let middle : Endpoint :=
        ⟨midpoint left.parameter right.parameter, midpoint_inside left.inside right.inside⟩
      exact (previous left middle).append (previous middle right)

namespace ParameterEdge

open Purelib.Data.Rat.Fraction.Order

/-- A time between the same retained parameter endpoints has no larger squared displacement from the left.

The ordered endpoint values are the original edge's parameters. The claim
uses only the two supplied interval inequalities and retains that same edge.
-/
public theorem squared_displacement_le (edge : ParameterEdge) (time : Coordinate)
    (leftTime : edge.left.parameter ≤ time) (timeRight : time ≤ edge.right.parameter) :
    (edge.left.parameter - time) ^ 2 ≤ (edge.left.parameter - edge.right.parameter) ^ 2 := by
  have nonnegative := Arithmetic.sub_nonneg_direct leftTime
  have ordered := Arithmetic.sub_le_sub_right_direct timeRight edge.left.parameter
  have squared := Arithmetic.pow_le_pow_direct nonnegative ordered 2
  calc
    (edge.left.parameter - time) ^ 2 = (time - edge.left.parameter) ^ 2 := by ring1
    _ ≤ (edge.right.parameter - edge.left.parameter) ^ 2 := squared
    _ = (edge.left.parameter - edge.right.parameter) ^ 2 := by ring1

end ParameterEdge

end Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision
