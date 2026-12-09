module

public import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Endpoints
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Tactic.QuotientFreeOmega

/-! A retained dyadic endpoint word preserves its original order and bounded
positions. Its original edge occurrences read consecutive endpoints, and
every retained vertex has an explicit incident edge.
-/

namespace Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision

/-- The initial endpoint followed by its actual retained finite dyadic target word. -/
@[expose] public def EndpointWord (depth : Nat) (left right : Endpoint) : Type :=
  {points : List Endpoint // points = left :: dyadicTargets depth left right}

namespace EndpointWord

variable {depth : Nat} {left right : Endpoint}

/-- Materialize the original dyadic endpoint word once, preserving order and repetitions. -/
public def build (depth : Nat) (left right : Endpoint) : EndpointWord depth left right :=
  ⟨left :: dyadicTargets depth left right, rfl⟩

/-- Read an original endpoint by its bounded position in the retained word. -/
@[expose] public def get (word : EndpointWord depth left right) (index : Fin word.val.length) : Endpoint :=
  word.val[index.val]'index.isLt

/-- The retained dyadic endpoint word contains its supplied initial endpoint. -/
public theorem nonempty (word : EndpointWord depth left right) : 0 < word.val.length := by
  exact Eq.mpr (congrArg (fun points : List Endpoint => 0 < points.length) word.property)
    (Nat.zero_lt_succ _)

/-- The original first bounded position of the retained endpoint word. -/
@[expose] public def first (word : EndpointWord depth left right) : Fin word.val.length :=
  ⟨0, word.nonempty⟩

/-- The original final bounded position of the retained endpoint word. -/
@[expose] public def last (word : EndpointWord depth left right) : Fin word.val.length :=
  ⟨word.val.length - 1, Nat.sub_lt word.nonempty (by decide)⟩

/-- The first retained word entry is the same supplied initial endpoint. -/
public theorem get_first (word : EndpointWord depth left right) : word.get word.first = left := by
  cases word with
  | mk points same =>
      cases same
      rfl

/-- The last position of an endpoint word reads its original final-target fold. -/
private theorem finalTarget_get (current : Endpoint) : (targets : List Endpoint) →
    (current :: targets)[targets.length]'(Nat.lt_succ_self targets.length) = finalTarget current targets
  | [] => rfl
  | target :: remaining => finalTarget_get target remaining

/-- The final retained word entry is the same supplied terminal endpoint. -/
public theorem get_last (word : EndpointWord depth left right) : word.get word.last = right := by
  cases word with
  | mk points same =>
      cases same
      exact (finalTarget_get left (dyadicTargets depth left right)).trans
        (dyadicTargets_finalTarget depth left right)

/-- Distinct supplied endpoints retain distinct first and final word positions. -/
public theorem first_ne_last (word : EndpointWord depth left right) (different : left ≠ right) :
    word.first ≠ word.last := by
  intro same
  exact different (word.get_first.symm.trans ((congrArg word.get same).trans word.get_last))

open Purelib.Data.List

/-- Distinct supplied endpoints require at least two original clock occurrences. -/
public theorem two_le_length (word : EndpointWord depth left right) (different : left ≠ right) :
    2 ≤ word.val.length := by
  apply Nat.le_of_not_gt
  intro short
  have separated := word.first_ne_last different
  have firstBound := word.first.isLt
  have lastBound := word.last.isLt
  have firstZero : word.first.val = 0 := by omega0
  have lastZero : word.last.val = 0 := by omega0
  exact separated (Fin.ext (firstZero.trans lastZero.symm))

/-- The retained endpoint word has exactly one more position than its original dyadic edge word. -/
public theorem length_eq (word : EndpointWord depth left right) :
    word.val.length = (dyadicEdges depth left right).length + 1 :=
  (congrArg List.length word.property).trans
    ((congrArg (fun count : Nat => count + 1) (dyadicTargets_length depth left right)).trans
      (congrArg (fun count : Nat => count + 1) (dyadicEdges_length depth left right)).symm)

/-- Transport a consecutive position of the SAME retained word to its original dyadic-edge index.

The original complete word-length law supplies the scalar cast. Its
numerical position is unchanged, and no dyadic word is materialized again.
-/
@[expose] public def edgeIndex (word : EndpointWord depth left right) (index : Fin (word.val.length - 1)) :
    Fin (dyadicEdges depth left right).length :=
  Fin.cast ((congrArg (fun length : Nat => length - 1) word.length_eq).trans
    (show (dyadicEdges depth left right).length + 1 - 1 = (dyadicEdges depth left right).length from rfl)) index

/-- The complete original word's edge-index transport retains its SAME ordinal value. -/
public theorem edgeIndex_val (word : EndpointWord depth left right) (index : Fin (word.val.length - 1)) :
    (word.edgeIndex index).val = index.val := rfl

/-- The original left endpoint position of one bounded dyadic edge occurrence. -/
@[expose] public def leftIndex (word : EndpointWord depth left right)
    (edge : Fin (dyadicEdges depth left right).length) : Fin word.val.length :=
  ⟨edge.val, (edge.isLt.trans (Nat.lt_succ_self _)).trans_eq word.length_eq.symm⟩

/-- The consecutive original right endpoint position of the same bounded dyadic edge occurrence. -/
@[expose] public def rightIndex (word : EndpointWord depth left right)
    (edge : Fin (dyadicEdges depth left right).length) : Fin word.val.length :=
  ⟨edge.val + 1, (Nat.succ_lt_succ edge.isLt).trans_eq word.length_eq.symm⟩

/-- Consecutive-edge construction reads its original left endpoint at the same word position. -/
private theorem parameterEdges_left (current : Endpoint) :
    (targets : List Endpoint) → (index : Nat) →
    (edgeBound : index < (parameterEdgesFrom current targets).length) →
    (pointBound : index < (current :: targets).length) →
    (current :: targets)[index]'pointBound =
      ((parameterEdgesFrom current targets)[index]'edgeBound).left
  | [], index, edgeBound, _ => (Nat.not_lt_zero index edgeBound).elim
  | _target :: _remaining, 0, _, _ => rfl
  | target :: remaining, index + 1, edgeBound, pointBound =>
      parameterEdges_left target remaining index (Nat.lt_of_succ_lt_succ edgeBound)
        (Nat.lt_of_succ_lt_succ pointBound)

/-- Consecutive-edge construction reads its original right endpoint at the next word position. -/
private theorem parameterEdges_right (current : Endpoint) :
    (targets : List Endpoint) → (index : Nat) →
    (edgeBound : index < (parameterEdgesFrom current targets).length) →
    (pointBound : index + 1 < (current :: targets).length) →
    (current :: targets)[index + 1]'pointBound =
      ((parameterEdgesFrom current targets)[index]'edgeBound).right
  | [], index, edgeBound, _ => (Nat.not_lt_zero index edgeBound).elim
  | _target :: _remaining, 0, _, _ => rfl
  | target :: remaining, index + 1, edgeBound, pointBound =>
      parameterEdges_right target remaining index (Nat.lt_of_succ_lt_succ edgeBound)
        (Nat.lt_of_succ_lt_succ pointBound)

/-- A retained word position reads the same actual dyadic edge's original left endpoint. -/
public theorem get_leftIndex (word : EndpointWord depth left right)
    (edge : Fin (dyadicEdges depth left right).length) :
    word.get (word.leftIndex edge) = ((dyadicEdges depth left right)[edge.val]'edge.isLt).left := by
  have sameEdges := parameterEdgesFrom_dyadicTargets depth left right
  have beforeBound : edge.val < (parameterEdgesFrom left (dyadicTargets depth left right)).length :=
    edge.isLt.trans_eq (congrArg List.length sameEdges).symm
  have selected :
      ((parameterEdgesFrom left (dyadicTargets depth left right))[edge.val]'beforeBound) =
        ((dyadicEdges depth left right)[edge.val]'edge.isLt) :=
    getElem_congr sameEdges rfl beforeBound
  have pointBound : edge.val < word.val.length := (word.leftIndex edge).isLt
  cases word with
  | mk points same =>
      cases same
      exact (parameterEdges_left left (dyadicTargets depth left right) edge.val beforeBound pointBound).trans
        (congrArg ParameterEdge.left selected)

/-- The next retained word position reads the same actual dyadic edge's original right endpoint. -/
public theorem get_rightIndex (word : EndpointWord depth left right)
    (edge : Fin (dyadicEdges depth left right).length) :
    word.get (word.rightIndex edge) = ((dyadicEdges depth left right)[edge.val]'edge.isLt).right := by
  have sameEdges := parameterEdgesFrom_dyadicTargets depth left right
  have beforeBound : edge.val < (parameterEdgesFrom left (dyadicTargets depth left right)).length :=
    edge.isLt.trans_eq (congrArg List.length sameEdges).symm
  have selected :
      ((parameterEdgesFrom left (dyadicTargets depth left right))[edge.val]'beforeBound) =
        ((dyadicEdges depth left right)[edge.val]'edge.isLt) :=
    getElem_congr sameEdges rfl beforeBound
  have pointBound : edge.val + 1 < word.val.length := (word.rightIndex edge).isLt
  cases word with
  | mk points same =>
      cases same
      exact (parameterEdges_right left (dyadicTargets depth left right) edge.val beforeBound pointBound).trans
        (congrArg ParameterEdge.right selected)

/-- Every retained endpoint position belongs to one actual adjacent dyadic edge occurrence.

The position itself selects the edge to its right when that edge exists.
The final word position selects the original last edge to its left. Both
witnesses keep the same original bounded edge and endpoint indices.
-/
public theorem incident_edge (word : EndpointWord depth left right) (point : Fin word.val.length) :
    ∃ edge : Fin (dyadicEdges depth left right).length,
      point = word.leftIndex edge ∨ point = word.rightIndex edge := by
  by_cases before : point.val < (dyadicEdges depth left right).length
  · refine ⟨⟨point.val, before⟩, Or.inl ?_⟩
    apply Fin.ext
    rfl
  · have total := point.isLt.trans_eq word.length_eq
    have final : point.val = (dyadicEdges depth left right).length :=
      Nat.le_antisymm (Nat.le_of_lt_succ total) (Nat.le_of_not_lt before)
    have positive : 0 < (dyadicEdges depth left right).length :=
      (show 0 < (2 : Nat) ^ depth from Nat.pow_pos (by decide)).trans_eq
        (dyadicEdges_length depth left right).symm
    let edge : Fin (dyadicEdges depth left right).length :=
      ⟨(dyadicEdges depth left right).length - 1, Nat.sub_lt positive (by decide)⟩
    have successor : (dyadicEdges depth left right).length - 1 + 1 =
        (dyadicEdges depth left right).length := Nat.sub_add_cancel (Nat.succ_le_of_lt positive)
    refine ⟨edge, Or.inr ?_⟩
    apply Fin.ext
    exact final.trans successor.symm

end EndpointWord

end Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision
