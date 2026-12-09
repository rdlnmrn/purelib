module

public import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Endpoints
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

namespace Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision

open Purelib.Data.List

namespace ParameterEdge

open Purelib.Data.Rat.Fraction.Order

/-- Interpolate inside the same two retained unit-interval endpoints.

The result is an original Endpoint. Its parameter is the affine scalar
combination of the supplied edge clocks, with unit membership derived
from their original bounds and the supplied interpolation clock.
-/
public def interpolate (edge : ParameterEdge) (time : Coordinate) (unit : 0 ≤ time ∧ time ≤ 1) : Endpoint := by
  let value := (1 - time) * edge.left.parameter + time * edge.right.parameter
  have complement := Arithmetic.sub_nonneg_direct unit.2
  have lower := Arithmetic.add_le_add_direct
    (Arithmetic.mul_nonneg_direct complement edge.left.inside.1)
    (Arithmetic.mul_nonneg_direct unit.1 edge.right.inside.1)
  have upper := Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct edge.left.inside.2 complement)
    (Arithmetic.mul_le_mul_of_nonneg_left_direct edge.right.inside.2 unit.1)
  exact ⟨value, (show (0 : Coordinate) = 0 + 0 by decide).trans_le lower,
    upper.trans_eq (by ring1)⟩

/-- The interpolated endpoint reads the same affine scalar combination of the original two clocks. -/
public theorem interpolate_parameter (edge : ParameterEdge) (time : Coordinate) (unit : 0 ≤ time ∧ time ≤ 1) :
    (edge.interpolate time unit).parameter = (1 - time) * edge.left.parameter + time * edge.right.parameter := by
  rfl

/-- Two independent interpolation clocks retain the original signed endpoint displacement exactly. -/
public theorem interpolate_difference (edge : ParameterEdge) (first last : Coordinate)
    (firstUnit : 0 ≤ first ∧ first ≤ 1) (lastUnit : 0 ≤ last ∧ last ≤ 1) :
    (edge.interpolate first firstUnit).parameter - (edge.interpolate last lastUnit).parameter =
      (edge.right.parameter - edge.left.parameter) * (first - last) := by
  exact (congrArg₂ (fun left right : Coordinate => left - right)
    (edge.interpolate_parameter first firstUnit) (edge.interpolate_parameter last lastUnit)).trans (by ring1)

/-- Ordered retained endpoint clocks bound their actual interpolated clock from both sides. -/
public theorem interpolate_between (edge : ParameterEdge) (ordered : edge.left.parameter ≤ edge.right.parameter)
    (time : Coordinate) (unit : 0 ≤ time ∧ time ≤ 1) :
    edge.left.parameter ≤ (edge.interpolate time unit).parameter ∧
      (edge.interpolate time unit).parameter ≤ edge.right.parameter := by
  have difference := Arithmetic.sub_nonneg_direct ordered
  have first := Arithmetic.mul_nonneg_direct unit.1 difference
  have last := Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct unit.2) difference
  have firstRead : time * (edge.right.parameter - edge.left.parameter) =
      (edge.interpolate time unit).parameter - edge.left.parameter := by
    rewrite [edge.interpolate_parameter]
    ring1
  have lastRead : (1 - time) * (edge.right.parameter - edge.left.parameter) =
      edge.right.parameter - (edge.interpolate time unit).parameter := by
    rewrite [edge.interpolate_parameter]
    ring1
  exact ⟨Arithmetic.le_of_sub_nonneg_direct (first.trans_eq firstRead),
    Arithmetic.le_of_sub_nonneg_direct (last.trans_eq lastRead)⟩

/-- Two clocks inside the same retained parameter interval have no larger squared separation.

Either order of the actual clocks is allowed. Their four scalar interval
bounds compare the same difference with the original endpoint difference.
-/
public theorem squared_between_le (edge : ParameterEdge) (first last : Coordinate)
    (firstInside : edge.left.parameter ≤ first ∧ first ≤ edge.right.parameter)
    (lastInside : edge.left.parameter ≤ last ∧ last ≤ edge.right.parameter) :
    (first - last) ^ 2 ≤ (edge.left.parameter - edge.right.parameter) ^ 2 := by
  have orderedBound (x y : Coordinate)
      (xInside : edge.left.parameter ≤ x ∧ x ≤ edge.right.parameter)
      (yInside : edge.left.parameter ≤ y ∧ y ≤ edge.right.parameter) (ordered : x ≤ y) :
      (x - y) ^ 2 ≤ (edge.left.parameter - edge.right.parameter) ^ 2 := by
    have difference := Arithmetic.sub_le_sub_direct yInside.2 xInside.1
    have squared := Arithmetic.pow_le_pow_direct (Arithmetic.sub_nonneg_direct ordered) difference 2
    exact (show (x - y) ^ 2 = (y - x) ^ 2 by ring1).trans_le
      (squared.trans_eq (by ring1))
  rcases Basic.le_total first last with ordered | ordered
  · exact orderedBound first last firstInside lastInside ordered
  · exact (show (first - last) ^ 2 = (last - first) ^ 2 by ring1).trans_le
      (orderedBound last first lastInside firstInside ordered)

/-- Interpolating a unit-interval parameter edge does not increase squared clock displacement.

Both retained edge endpoints lie in the unit interval. The statement permits
stationary and reversed edges, and preserves the independent input clocks.
-/
public theorem interpolate_sq_difference_le (edge : ParameterEdge) (first last : Coordinate)
    (firstUnit : 0 ≤ first ∧ first ≤ 1) (lastUnit : 0 ≤ last ∧ last ≤ 1) :
    ((edge.interpolate first firstUnit).parameter - (edge.interpolate last lastUnit).parameter) ^ 2 ≤
      (first - last) ^ 2 := by
  let unitEdge : ParameterEdge := ⟨Endpoint.first, Endpoint.last⟩
  have width : (edge.right.parameter - edge.left.parameter) ^ 2 ≤ 1 := by
    have bounded := unitEdge.squared_between_le edge.right.parameter edge.left.parameter
      edge.right.inside edge.left.inside
    exact bounded.trans_eq (by decide)
  calc
    ((edge.interpolate first firstUnit).parameter - (edge.interpolate last lastUnit).parameter) ^ 2 =
        (edge.right.parameter - edge.left.parameter) ^ 2 * (first - last) ^ 2 := by
      rw [edge.interpolate_difference first last firstUnit lastUnit]
      ring1
    _ ≤ 1 * (first - last) ^ 2 :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct width (Arithmetic.sq_nonneg_direct _)
    _ = (first - last) ^ 2 := by ring1

end ParameterEdge

end Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision
