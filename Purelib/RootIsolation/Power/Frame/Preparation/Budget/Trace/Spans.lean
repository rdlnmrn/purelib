module

public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.List.Membership
import Purelib.Tactic.Ring

/-! # Exact spatial widths of the original retained native trace -/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Rat.Fraction (Rational)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ)
open Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision (Endpoint ParameterEdge parameterEdgesFrom)

variable {lower upper : Rational} {degree : Nat.Positive.RootDegree} {budget : Budget lower upper degree}
  {parameterAt : Rational → Canonical}
  {parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → lower ≤ normSq (parameterAt time)}
  {first : Endpoint} {fibre : Fibre budget parameterAt parameterLower first}

/-- Every interval in the original native trace has an ordered pair of scalar endpoints. -/
public theorem parameterEdges_ordered (trace : Trace budget parameterAt parameterLower first fibre)
    (edge : ParameterEdge) (member : edge ∈ parameterEdgesFrom first trace.targets) :
    edge.left.parameter ≤ edge.right.parameter := by
  induction trace with
  | nil => exact (List.not_mem_nil member).elim
  | cons next _ ordered _ _ rest previous =>
      rcases List.Membership.mem_cons.mp member with head | tail
      · exact (congrArg (fun item : ParameterEdge => item.left.parameter) head).trans_le
          (ordered.trans_eq (congrArg (fun item : ParameterEdge => item.right.parameter) head).symm)
      · exact previous tail

/-- The original ordered native time widths telescope to the trace's displayed spatial span.

This applies to the same stored trace and to its original cuts. A
stationary edge contributes zero without changing its signed occurrence.
-/
public theorem parameterEdges_sum_widths (trace : Trace budget parameterAt parameterLower first fibre) :
    let edges := parameterEdgesFrom first trace.targets
    sumFin (fun index : Fin edges.length => (edges.get index).right.parameter - (edges.get index).left.parameter) =
      trace.endpoint.parameter - first.parameter := by
  induction trace with
  | nil endpoint _ =>
      change (0 : Rational) = endpoint.parameter - endpoint.parameter
      ring1
  | @cons current _ next nextFibre _ _ move rest previous =>
      let tail := parameterEdgesFrom next rest.targets
      let head : ParameterEdge := ⟨current, next⟩
      change sumFin (fun index : Fin (head :: tail).length =>
        ((head :: tail).get index).right.parameter - ((head :: tail).get index).left.parameter) =
        rest.endpoint.parameter - current.parameter
      rw [sumFin_succ]
      change next.parameter - current.parameter +
        sumFin (fun index : Fin tail.length => (tail.get index).right.parameter - (tail.get index).left.parameter) = _
      rw [previous]
      ring1

end Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
