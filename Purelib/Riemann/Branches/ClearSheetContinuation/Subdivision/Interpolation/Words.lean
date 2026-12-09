module

public import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Interpolation
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Affine transport of retained dyadic parameter words

The original interpolation maps every endpoint and consecutive edge of a
dyadic word in its original order. Whole Endpoint equalities identify the
midpoint and the two boundary entries; bounded readbacks retain the same
natural occurrence index and its explicit bounds.
-/

public section

namespace Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.List

namespace Endpoint

/-- Equal scalar parameters identify the original endpoint records and their proof fields. -/
private theorem eq_of_parameter (first last : Endpoint) (same : first.parameter = last.parameter) :
    first = last := by
  cases first with
  | mk firstParameter _firstInside =>
      cases last with
      | mk lastParameter _lastInside =>
          change firstParameter = lastParameter at same
          cases same
          rfl

end Endpoint

/-- Mapping original endpoints maps the same consecutive edge word in its retained order.

The head keeps its original two transformed endpoints. Structural recursion
then maps only the remaining target list from that same transformed next
endpoint, including repeated and stationary occurrences.
-/
theorem parameterEdgesFrom_map (transform : Endpoint → Endpoint) (current : Endpoint) (targets : List Endpoint) :
    (parameterEdgesFrom current targets).map
        (fun edge => (⟨transform edge.left, transform edge.right⟩ : ParameterEdge)) =
      parameterEdgesFrom (transform current) (targets.map transform) := by
  induction targets generalizing current with
  | nil => rfl
  | cons next remaining inductionHypothesis =>
      change (⟨transform current, transform next⟩ : ParameterEdge) ::
          (parameterEdgesFrom next remaining).map _ =
        (⟨transform current, transform next⟩ : ParameterEdge) ::
          parameterEdgesFrom (transform next) (remaining.map transform)
      exact congrArg (List.cons _) (inductionHypothesis next)

namespace ParameterEdge

/-- Interpolation at zero returns the same original left endpoint record. -/
theorem interpolate_zero (edge : ParameterEdge) (unit : (0 : Coordinate) ≤ 0 ∧ (0 : Coordinate) ≤ 1) :
    edge.interpolate 0 unit = edge.left := by
  apply Endpoint.eq_of_parameter
  exact (edge.interpolate_parameter 0 unit).trans (by ring1)

/-- Interpolation at one returns the same original right endpoint record. -/
theorem interpolate_one (edge : ParameterEdge) (unit : (0 : Coordinate) ≤ 1 ∧ (1 : Coordinate) ≤ 1) :
    edge.interpolate 1 unit = edge.right := by
  apply Endpoint.eq_of_parameter
  exact (edge.interpolate_parameter 1 unit).trans (by ring1)

/-- Interpolation carries the original midpoint endpoint to the midpoint of its same two endpoint images.

The scalar readback is affine and the original nonzero denominator two is
cancelled directly. Equality of the retained scalar parameters identifies
the complete original Endpoint records and their unit certificates.
-/
theorem interpolate_midpoint (edge : ParameterEdge) (left right : Endpoint) :
    edge.interpolate (midpoint left.parameter right.parameter) (midpoint_inside left.inside right.inside) =
      ⟨midpoint (edge.interpolate left.parameter left.inside).parameter
          (edge.interpolate right.parameter right.inside).parameter,
        midpoint_inside (edge.interpolate left.parameter left.inside).inside
          (edge.interpolate right.parameter right.inside).inside⟩ := by
  apply Endpoint.eq_of_parameter
  change (edge.interpolate (midpoint left.parameter right.parameter)
      (midpoint_inside left.inside right.inside)).parameter =
    midpoint (edge.interpolate left.parameter left.inside).parameter
      (edge.interpolate right.parameter right.inside).parameter
  rewrite [interpolate_parameter, interpolate_parameter, interpolate_parameter]
  let firstValue := (1 - left.parameter) * edge.left.parameter + left.parameter * edge.right.parameter
  let lastValue := (1 - right.parameter) * edge.left.parameter + right.parameter * edge.right.parameter
  have clockTwice : midpoint left.parameter right.parameter * 2 = left.parameter + right.parameter :=
    Fraction.Field.div_mul_cancel_of_ne (left.parameter + right.parameter) 2 (by decide)
  have imageTwice : midpoint firstValue lastValue * 2 = firstValue + lastValue :=
    Fraction.Field.div_mul_cancel_of_ne (firstValue + lastValue) 2 (by decide)
  apply Fraction.Field.mul_right_cancel_of_ne (by decide : (2 : Coordinate) ≠ 0)
  calc
    ((1 - midpoint left.parameter right.parameter) * edge.left.parameter +
        midpoint left.parameter right.parameter * edge.right.parameter) * 2 =
      2 * edge.left.parameter + (midpoint left.parameter right.parameter * 2) *
        (edge.right.parameter - edge.left.parameter) := by ring1
    _ = 2 * edge.left.parameter + (left.parameter + right.parameter) *
        (edge.right.parameter - edge.left.parameter) :=
      congrArg (fun value : Coordinate =>
        2 * edge.left.parameter + value * (edge.right.parameter - edge.left.parameter)) clockTwice
    _ = firstValue + lastValue := by
      dsimp only [firstValue, lastValue]
      ring1
    _ = midpoint firstValue lastValue * 2 := imageTwice.symm

/-- Interpolation maps the complete ordered dyadic target word to the same depth between its endpoint images.

Each successor split uses the original retained midpoint. Its complete
interpolated Endpoint equality identifies that split with the target word's
original midpoint; both recursive halves retain their occurrence order.
-/
theorem interpolate_dyadicTargets (edge : ParameterEdge) (depth : Nat) (left right : Endpoint) :
    (dyadicTargets depth left right).map (fun clock => edge.interpolate clock.parameter clock.inside) =
      dyadicTargets depth (edge.interpolate left.parameter left.inside)
        (edge.interpolate right.parameter right.inside) := by
  induction depth generalizing left right with
  | zero => rfl
  | succ depth inductionHypothesis =>
      let middle : Endpoint :=
        ⟨midpoint left.parameter right.parameter, midpoint_inside left.inside right.inside⟩
      change ((dyadicTargets depth left middle ++ dyadicTargets depth middle right).map _) = _
      rewrite [Map.map_append, inductionHypothesis left middle, inductionHypothesis middle right]
      have middleRead := edge.interpolate_midpoint left right
      exact congrArg₂ List.append
        (congrArg (fun last : Endpoint =>
          dyadicTargets depth (edge.interpolate left.parameter left.inside) last) middleRead)
        (congrArg (fun first : Endpoint =>
          dyadicTargets depth first (edge.interpolate right.parameter right.inside)) middleRead)

/-- Interpolation maps the same original consecutive dyadic edge occurrences to the endpoint-image subdivision.

The exact target-word transport is consumed through the original
parameterEdgesFrom operation. No coordinate lookup, reordered edge list
or equality inferred only from its length is involved.
-/
theorem interpolate_dyadicEdges (edge : ParameterEdge) (depth : Nat) (left right : Endpoint) :
    (dyadicEdges depth left right).map (fun part =>
      (⟨edge.interpolate part.left.parameter part.left.inside,
        edge.interpolate part.right.parameter part.right.inside⟩ : ParameterEdge)) =
      dyadicEdges depth (edge.interpolate left.parameter left.inside)
        (edge.interpolate right.parameter right.inside) := by
  let transform := fun clock : Endpoint => edge.interpolate clock.parameter clock.inside
  let edges := fun part : ParameterEdge => (⟨transform part.left, transform part.right⟩ : ParameterEdge)
  have original := congrArg (fun parts : List ParameterEdge => parts.map edges)
    (parameterEdgesFrom_dyadicTargets depth left right).symm
  have mapped := parameterEdgesFrom_map transform left (dyadicTargets depth left right)
  have targets := congrArg (parameterEdgesFrom (transform left)) (edge.interpolate_dyadicTargets depth left right)
  exact original.trans (mapped.trans (targets.trans (parameterEdgesFrom_dyadicTargets depth _ _)))

/-- Interpolation sends the original unit dyadic target word to the same word on the supplied actual edge. -/
theorem interpolate_unitTargets (edge : ParameterEdge) (depth : Nat) :
    (dyadicTargets depth ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩).map
        (fun clock => edge.interpolate clock.parameter clock.inside) =
      dyadicTargets depth edge.left edge.right :=
  (edge.interpolate_dyadicTargets depth _ _).trans
    (congrArg₂ (dyadicTargets depth) (edge.interpolate_zero _) (edge.interpolate_one _))

/-- Interpolation sends the original unit dyadic edge word to the same ordered subdivision of the actual edge. -/
theorem interpolate_unitEdges (edge : ParameterEdge) (depth : Nat) :
    (dyadicEdges depth ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩).map (fun part =>
      (⟨edge.interpolate part.left.parameter part.left.inside,
        edge.interpolate part.right.parameter part.right.inside⟩ : ParameterEdge)) =
      dyadicEdges depth edge.left edge.right :=
  (edge.interpolate_dyadicEdges depth _ _).trans
    (congrArg₂ (dyadicEdges depth) (edge.interpolate_zero _) (edge.interpolate_one _))

/-- The complete unit vertex word maps to the same initial endpoint followed by its actual dyadic targets.

The original first entry and all repeated target occurrences are retained.
The final entry is therefore the same original edge.right by the existing
dyadicTargets_finalTarget law, independently of the displayed length.
-/
theorem interpolate_unitWord (edge : ParameterEdge) (depth : Nat) :
    ((⟨0, by constructor <;> decide⟩ : Endpoint) ::
      dyadicTargets depth ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩).map
        (fun clock => edge.interpolate clock.parameter clock.inside) =
      edge.left :: dyadicTargets depth edge.left edge.right := by
  change edge.interpolate 0 _ :: _ = _
  exact congrArg₂ List.cons (edge.interpolate_zero _) (edge.interpolate_unitTargets depth)

/-- An interpolated dyadic target keeps the exact same bounded natural occurrence index.

The two explicit bounds belong to their respective original words. The
ordered word equality, followed by the original map readback, identifies
the actual Endpoint records at that index.
-/
theorem interpolate_targets_get (edge : ParameterEdge) (depth : Nat) (left right : Endpoint)
    (index : Nat) (bound : index < (dyadicTargets depth left right).length)
    (targetBound : index < (dyadicTargets depth (edge.interpolate left.parameter left.inside)
      (edge.interpolate right.parameter right.inside)).length) :
    edge.interpolate ((dyadicTargets depth left right)[index]'bound).parameter
        ((dyadicTargets depth left right)[index]'bound).inside =
      (dyadicTargets depth (edge.interpolate left.parameter left.inside)
        (edge.interpolate right.parameter right.inside))[index]'targetBound := by
  let transform := fun clock : Endpoint => edge.interpolate clock.parameter clock.inside
  have mappedBound := bound.trans_eq (Map.length_map transform (dyadicTargets depth left right)).symm
  have mapped := Map.getElem_map transform (dyadicTargets depth left right) index bound mappedBound
  have selected : ((dyadicTargets depth left right).map transform)[index]'mappedBound =
      (dyadicTargets depth (edge.interpolate left.parameter left.inside)
        (edge.interpolate right.parameter right.inside))[index]'targetBound :=
    getElem_congr (edge.interpolate_dyadicTargets depth left right) rfl mappedBound
  exact mapped.symm.trans selected

/-- An interpolated dyadic edge keeps both original endpoint records at the same bounded occurrence index.

The equality is read from the complete ordered edge-word transport, not
from equal endpoint coordinates or matching word lengths. Both source
and target index bounds remain explicit.
-/
theorem interpolate_edges_get (edge : ParameterEdge) (depth : Nat) (left right : Endpoint)
    (index : Nat) (bound : index < (dyadicEdges depth left right).length)
    (targetBound : index < (dyadicEdges depth (edge.interpolate left.parameter left.inside)
      (edge.interpolate right.parameter right.inside)).length) :
    (⟨edge.interpolate ((dyadicEdges depth left right)[index]'bound).left.parameter
        ((dyadicEdges depth left right)[index]'bound).left.inside,
      edge.interpolate ((dyadicEdges depth left right)[index]'bound).right.parameter
        ((dyadicEdges depth left right)[index]'bound).right.inside⟩ : ParameterEdge) =
      (dyadicEdges depth (edge.interpolate left.parameter left.inside)
        (edge.interpolate right.parameter right.inside))[index]'targetBound := by
  let transform := fun part : ParameterEdge =>
    (⟨edge.interpolate part.left.parameter part.left.inside,
      edge.interpolate part.right.parameter part.right.inside⟩ : ParameterEdge)
  have mappedBound := bound.trans_eq (Map.length_map transform (dyadicEdges depth left right)).symm
  have mapped := Map.getElem_map transform (dyadicEdges depth left right) index bound mappedBound
  have selected : ((dyadicEdges depth left right).map transform)[index]'mappedBound =
      (dyadicEdges depth (edge.interpolate left.parameter left.inside)
        (edge.interpolate right.parameter right.inside))[index]'targetBound :=
    getElem_congr (edge.interpolate_dyadicEdges depth left right) rfl mappedBound
  exact mapped.symm.trans selected

end ParameterEdge

end Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision

end
