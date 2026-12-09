module

public import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Interpolation.Words
import Purelib.Data.List.Append
import Purelib.Data.List.Reverse
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Reversal of the original complete dyadic endpoint word -/

namespace Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision

open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat

/-- The complete original word reversed is the same subdivision from the opposite endpoint.

The two original halves exchange order at their shared midpoint.
The reverse retains even repeated endpoints at their individual occurrences.
-/
public theorem dyadicWord_reverse (depth : Nat) (left right : Endpoint) :
    (left :: dyadicTargets depth left right).reverse = right :: dyadicTargets depth right left := by
  induction depth generalizing left right with
  | zero => rfl
  | succ depth previous =>
    let middle : Endpoint :=
      ⟨midpoint left.parameter right.parameter, midpoint_inside left.inside right.inside⟩
    let other : Endpoint :=
      ⟨midpoint right.parameter left.parameter, midpoint_inside right.inside left.inside⟩
    have scalar : other.parameter = middle.parameter :=
      congrArg (fun value : Coordinate => value / 2) (Fraction.Field.add_comm right.parameter left.parameter)
    have same : other = middle :=
      congrArg ParameterEdge.left (ParameterEdge.eq_of_parameters ⟨other, other⟩ ⟨middle, middle⟩ ⟨scalar, scalar⟩)
    change ((left :: dyadicTargets depth left middle) ++ dyadicTargets depth middle right).reverse =
      (right :: dyadicTargets depth right other) ++ dyadicTargets depth other left
    rewrite [same, Reverse.reverse_append, previous left middle]
    have latter := (Reverse.reverse_cons middle (dyadicTargets depth middle right)).symm.trans
      (previous middle right)
    exact (Append.append_assoc (dyadicTargets depth middle right).reverse [middle]
      (dyadicTargets depth middle left)).symm.trans
      (congrArg (fun initial => initial ++ dyadicTargets depth middle left) latter)

/-- Read the original forward unit clock at its complementary parameter. -/
@[expose] public def Endpoint.complement (endpoint : Endpoint) : Endpoint :=
  (⟨Endpoint.last, Endpoint.first⟩ : ParameterEdge).interpolate endpoint.parameter endpoint.inside

/-- The complementary endpoint retains exactly one minus the input clock. -/
public theorem Endpoint.complement_parameter (endpoint : Endpoint) :
    endpoint.complement.parameter = 1 - endpoint.parameter :=
  ((⟨Endpoint.last, Endpoint.first⟩ : ParameterEdge).interpolate_parameter endpoint.parameter endpoint.inside).trans
    (by
      change (1 - endpoint.parameter) * 1 + endpoint.parameter * 0 = 1 - endpoint.parameter
      ring1)

/-- Reversing the forward word and reading complementary clocks recovers the exact increasing unit word. -/
public theorem dyadicUnitWord_reverse_complement (depth : Nat) :
    ((Endpoint.first :: dyadicTargets depth Endpoint.first Endpoint.last).reverse).map Endpoint.complement =
      Endpoint.first :: dyadicTargets depth Endpoint.first Endpoint.last := by
  let original := Endpoint.first :: dyadicTargets depth Endpoint.first Endpoint.last
  let edge : ParameterEdge := ⟨Endpoint.last, Endpoint.first⟩
  have reflected : original.map Endpoint.complement =
      Endpoint.last :: dyadicTargets depth Endpoint.last Endpoint.first := edge.interpolate_unitWord depth
  exact (Reverse.map_reverse Endpoint.complement original).trans
    ((congrArg List.reverse reflected).trans (dyadicWord_reverse depth Endpoint.last Endpoint.first))

end Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision
