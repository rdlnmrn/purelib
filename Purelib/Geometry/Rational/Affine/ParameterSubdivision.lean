module

public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Algebra.Field.ExplicitField
import Purelib.Data.List.Append
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.Nat.Multiplication
import Purelib.Data.Nat.Subtraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! Ordered rational parameters and their exact finite dyadic subdivisions. -/

public section

namespace Purelib.Polynomial.ClearSheetContinuation

open Purelib.Data.List
open Purelib.Data.Nat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Geometric.QuarterRadius

open Purelib.Data.Rat in
/-- The exact rational parameter carrier. -/
abbrev Coordinate := Fraction.Rational

/-- The rational arithmetic midpoint of two parameters. -/
@[expose] def midpoint (left right : Coordinate) : Coordinate := (left + right) / 2

section
open Purelib.Data.Rat
/-- For ordered parameters, the left endpoint is at most their midpoint. -/
theorem left_le_midpoint {left right : Coordinate} (ordered : left <= right) :
    left <= midpoint left right := by
  apply (Field.le_div_iff_pos
    (by decide : (0 : Coordinate) < 2)).2
  calc
    left * 2 = left + left := by ring1
    _ <= left + right := add_le_add (le_refl _) ordered

/-- For ordered parameters, the midpoint is at most the right endpoint. -/
theorem midpoint_le_right {left right : Coordinate} (ordered : left <= right) :
    midpoint left right <= right := by
  apply (Field.div_le_iff_pos
    (by decide : (0 : Coordinate) < 2)).2
  calc
    left + right <= right + right := add_le_add ordered (le_refl _)
    _ = right * 2 := by ring1

/-- For strictly ordered parameters, the left endpoint is strictly below the midpoint. -/
theorem left_lt_midpoint {left right : Coordinate} (ordered : left < right) :
    left < midpoint left right := by
  apply (Field.lt_div_iff_pos
    (by decide : (0 : Coordinate) < 2)).2
  calc
    left * 2 = left + left := by ring1
    _ < left + right :=
      Arithmetic.add_lt_add_left_direct ordered left

/-- For strictly ordered parameters, the midpoint is strictly below the right endpoint. -/
theorem midpoint_lt_right {left right : Coordinate} (ordered : left < right) :
    midpoint left right < right := by
  apply (Field.div_lt_iff_pos
    (by decide : (0 : Coordinate) < 2)).2
  calc
    left + right < right + right :=
      Arithmetic.add_lt_add_right_direct ordered right
    _ = right * 2 := by ring1

/-- The midpoint of two unit-interval parameters lies in the unit interval. -/
theorem midpoint_inside {left right : Coordinate}
    (leftInside : (0 : Coordinate) <= left ∧ left <= 1)
    (rightInside : (0 : Coordinate) <= right ∧ right <= 1) :
    (0 : Coordinate) <= midpoint left right ∧ midpoint left right <= 1 := by
  constructor
  · exact Field.div_nonneg_direct
      (add_nonneg leftInside.1 rightInside.1) (by decide)
  · apply (Field.div_le_iff_pos
      (show (0 : Coordinate) < 2 by decide)).2
    calc
      left + right <= 1 + 1 := add_le_add leftInside.2 rightInside.2
      _ = 1 * 2 := by ring1

/-- The displacement from the left endpoint to the midpoint is half the full signed displacement. -/
theorem left_sub_midpoint (left right : Coordinate) :
    left - midpoint left right = (left - right) / 2 := by
  apply Fraction.Field.mul_right_cancel_of_ne
    (show (2 : Coordinate) ≠ 0 by decide)
  calc
    (left - midpoint left right) * 2 =
        left * 2 - midpoint left right * 2 := by ring1
    _ = left * 2 - (left + right) := by
      rw [midpoint,
        Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)]
    _ = left - right := by ring1
    _ = ((left - right) / 2) * 2 :=
      (Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)).symm

/-- The displacement from the midpoint to the right endpoint is half the full signed displacement. -/
theorem midpoint_sub_right (left right : Coordinate) :
    midpoint left right - right = (left - right) / 2 := by
  apply Fraction.Field.mul_right_cancel_of_ne
    (show (2 : Coordinate) ≠ 0 by decide)
  calc
    (midpoint left right - right) * 2 =
        midpoint left right * 2 - right * 2 := by ring1
    _ = (left + right) - right * 2 := by
      rw [midpoint,
        Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)]
    _ = left - right := by ring1
    _ = ((left - right) / 2) * 2 :=
      (Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)).symm

end

namespace Subdivision

/-- A rational segment parameter retaining its membership in the unit interval.

The same rational value carries its lower and upper parameter bounds.
Subdivision endpoints use that retained value and certificate together. -/
structure Endpoint where
  /-- The retained rational segment parameter. -/ parameter : Coordinate
  /-- The retained parameter lies between zero and one. -/ inside : (0 : Coordinate) <= parameter ∧ parameter <= 1

constructive_injectivity Endpoint

namespace Endpoint

/-- The original left unit-interval endpoint with its exact rational bounds. -/
@[expose] def first : Endpoint := ⟨0, by constructor <;> decide +kernel⟩

/-- The original right unit-interval endpoint with its exact rational bounds. -/
@[expose] def last : Endpoint := ⟨1, by constructor <;> decide +kernel⟩

end Endpoint

/-- Read the last supplied endpoint, using the current endpoint when the list is empty. -/
@[expose] def finalTarget (current : Endpoint) : List Endpoint -> Endpoint
  | [] => current
  | sample :: remaining => finalTarget sample remaining

/-- Reading the final endpoint of concatenated samples composes the two endpoint readings. -/
theorem finalTarget_append (current : Endpoint)
    (first second : List Endpoint) :
    finalTarget current (first ++ second) =
      finalTarget (finalTarget current first) second := by
  induction first generalizing current with
  | nil => rfl
  | cons sample remaining inductionHypothesis =>
      exact inductionHypothesis sample

/-- Bisect the original parameter interval recursively and list its ordered right endpoints.

Depth zero retains only the original right endpoint; each successor concatenates the two exact midpoint subdivisions. -/
@[expose] def dyadicTargets : Nat -> Endpoint -> Endpoint -> List Endpoint
  | 0, _left, right => [right]
  | depth + 1, left, right =>
      let middle : Endpoint :=
        ⟨midpoint left.parameter right.parameter,
          midpoint_inside left.inside right.inside⟩
      dyadicTargets depth left middle ++
        dyadicTargets depth middle right

/-- An ordered pair of retained unit-interval endpoints.

Both endpoint records retain their own exact parameters and unit-interval
certificates. The displayed left-to-right order is the original list order. -/
structure ParameterEdge where
  /-- The retained left endpoint of the parameter edge. -/ left : Endpoint
  /-- The retained right endpoint of the parameter edge. -/ right : Endpoint

constructive_injectivity ParameterEdge

namespace ParameterEdge

/-- Equal left and right parameter values identify the retained parameter edge.

The endpoint records retain only those exact rational values and their
unit-interval certificates. Equality of both parameters therefore identifies
the complete edge, with its original endpoint ownership unchanged. -/
theorem eq_of_parameters (first second : ParameterEdge)
    (same : first.left.parameter = second.left.parameter ∧
      first.right.parameter = second.right.parameter) : first = second := by
  cases first with
  | mk left right =>
    cases second with
    | mk otherLeft otherRight =>
      cases left
      cases right
      cases otherLeft
      cases otherRight
      rcases same with ⟨leftEq, rightEq⟩
      dsimp only at leftEq rightEq
      subst_vars
      rfl

end ParameterEdge

/-- Form consecutive parameter edges from the current endpoint and the supplied sample list. -/
@[expose] def parameterEdgesFrom : Endpoint -> List Endpoint -> List ParameterEdge
  | _current, [] => []
  | current, endpoint :: remaining =>
      { left := current, right := endpoint } ::
        parameterEdgesFrom endpoint remaining

/-- Edges from concatenated samples split at the exact final endpoint of the first list. -/
theorem parameterEdgesFrom_append (current : Endpoint)
    (first second : List Endpoint) :
    parameterEdgesFrom current (first ++ second) =
      parameterEdgesFrom current first ++
        parameterEdgesFrom (finalTarget current first) second := by
  induction first generalizing current with
  | nil => rfl
  | cons endpoint remaining inductionHypothesis =>
      simp only [List.cons_append, parameterEdgesFrom, finalTarget]
      exact congrArg (List.cons { left := current, right := endpoint })
        (inductionHypothesis endpoint)

/-- Recursively bisect a parameter interval into its ordered list of dyadic edges. -/
@[expose] def dyadicEdges : Nat -> Endpoint -> Endpoint -> List ParameterEdge
  | 0, left, right => [{ left := left, right := right }]
  | depth + 1, left, right =>
      let middle : Endpoint :=
        ⟨midpoint left.parameter right.parameter,
          midpoint_inside left.inside right.inside⟩
      dyadicEdges depth left middle ++ dyadicEdges depth middle right

/-- The right endpoints of the dyadic edge list are exactly the retained dyadic targets.

Each midpoint split uses the same two retained endpoint lists. Mapping the
right projection preserves their concatenation and recursive ordering. -/
theorem dyadicEdges_rights (depth : Nat) (left right : Endpoint) :
    (dyadicEdges depth left right).map (fun edge => edge.right) =
      dyadicTargets depth left right := by
  induction depth generalizing left right with
  | zero => rfl
  | succ depth inductionHypothesis =>
      simp only [dyadicEdges, dyadicTargets, Map.map_append]
      rw [inductionHypothesis, inductionHypothesis]

/-- Every retained dyadic edge stays ordered inside its original parameter interval. -/
theorem dyadicEdges_between (depth : Nat) (left right : Endpoint)
    (ordered : left.parameter ≤ right.parameter) {edge : ParameterEdge}
    (member : edge ∈ dyadicEdges depth left right) :
    left.parameter ≤ edge.left.parameter ∧ edge.left.parameter ≤ edge.right.parameter ∧
      edge.right.parameter ≤ right.parameter := by
  induction depth generalizing left right with
  | zero =>
      rcases Membership.mem_cons.mp member with same | impossible
      · cases same
        exact ⟨le_refl _, ordered, le_refl _⟩
      · exact (List.not_mem_nil impossible).elim
  | succ depth ih =>
      let middle : Endpoint := ⟨midpoint left.parameter right.parameter, midpoint_inside left.inside right.inside⟩
      change edge ∈ dyadicEdges depth left middle ++ dyadicEdges depth middle right at member
      rcases Membership.mem_append.mp member with earlier | later
      · have between := ih left middle (left_le_midpoint ordered) earlier
        exact ⟨between.1, between.2.1, between.2.2.trans (midpoint_le_right ordered)⟩
      · have between := ih middle right (midpoint_le_right ordered) later
        exact ⟨(left_le_midpoint ordered).trans between.1, between.2.1, between.2.2⟩

/-- Replace each retained parameter edge by its dyadic refinement at the additional depth. -/
@[expose] def refineDyadicEdges (additionalDepth : Nat)
    (edges : List ParameterEdge) : List ParameterEdge :=
  edges.flatMap fun edge =>
    dyadicEdges additionalDepth edge.left edge.right

/-- Subdivision at a sum of depths equals refinement of every original coarse dyadic edge.

The additional depth refines each original coarse edge in order. Structural
concatenation preserves its endpoints, midpoint splits and multiplicities. -/
theorem dyadicEdges_add (earlier additional : Nat)
    (left right : Endpoint) :
    dyadicEdges (earlier + additional) left right =
      refineDyadicEdges additional (dyadicEdges earlier left right) := by
  induction earlier generalizing left right with
  | zero =>
      rw [Nat.zero_add]
      change dyadicEdges additional left right = dyadicEdges additional left right ++ []
      exact (Append.append_nil _).symm
  | succ earlier inductionHypothesis =>
      let middle : Endpoint :=
        ⟨midpoint left.parameter right.parameter,
          midpoint_inside left.inside right.inside⟩
      rw [Nat.succ_add]
      change dyadicEdges (earlier + additional) left middle ++
          dyadicEdges (earlier + additional) middle right =
        (dyadicEdges earlier left middle ++ dyadicEdges earlier middle right).flatMap
          (fun edge => dyadicEdges additional edge.left edge.right)
      rw [Flatten.flatMap_append]
      exact congrArg₂ (fun first second : List ParameterEdge => first ++ second)
        (inductionHypothesis left middle) (inductionHypothesis middle right)

/-- Depth-d dyadic subdivision has exactly two to the power d edges.

Each successor depth concatenates the two retained midpoint subdivisions.
Their original lengths add to the displayed binary power. -/
@[simp] theorem dyadicEdges_length (depth : Nat)
    (left right : Endpoint) :
    (dyadicEdges depth left right).length = 2 ^ depth := by
  induction depth generalizing left right with
  | zero => rfl
  | succ depth inductionHypothesis =>
      let middle : Endpoint :=
        ⟨midpoint left.parameter right.parameter,
          midpoint_inside left.inside right.inside⟩
      calc
        (dyadicEdges (depth + 1) left right).length =
            (dyadicEdges depth left middle).length +
              (dyadicEdges depth middle right).length :=
          Append.length_append _ _
        _ = 2 ^ depth + 2 ^ depth :=
          congrArg₂ Nat.add (inductionHypothesis left middle)
            (inductionHypothesis middle right)
        _ = 2 ^ (depth + 1) := by rw [pow_succ, Nat.mul_two]

/-- Compute one dyadic parameter edge directly from its bounded index.

The truncated excess of the successor index over the midpoint width selects
the half. For the right half, its predecessor is the adjusted index. -/
@[expose] def dyadicEdgeAt : (depth : Nat) -> Endpoint -> Endpoint ->
    Fin (2 ^ depth) -> ParameterEdge
  | 0, left, right, _index => { left := left, right := right }
  | depth + 1, left, right, index =>
      let middle : Endpoint :=
        ⟨midpoint left.parameter right.parameter,
          midpoint_inside left.inside right.inside⟩
      let excess := Multiplication.subTwoPow (index.val + 1) depth
      if lower : excess = 0 then
        dyadicEdgeAt depth left middle ⟨index.val, by
          have difference : index.val + 1 - 2 ^ depth = 0 :=
            (Multiplication.subTwoPow_eq _ _).symm.trans lower
          exact Nat.le_of_sub_eq_zero difference⟩
      else
        dyadicEdgeAt depth middle right
          ⟨excess.pred, by
            have upper : 2 ^ depth ≤ index.val := Nat.le_of_not_lt (fun smaller =>
              lower ((Multiplication.subTwoPow_eq _ _).trans (Nat.sub_eq_zero_of_le smaller)))
            have total := index.isLt
            have total' : index.val < 2 ^ depth + 2 ^ depth := by
              have doubled : 2 ^ (depth + 1) = 2 ^ depth + 2 ^ depth := by
                rw [pow_succ, Nat.mul_two]
              exact (congrArg (fun bound : Nat => index.val < bound) doubled).mp total
            change (Multiplication.subTwoPow (index.val + 1) depth).pred < 2 ^ depth
            rw [Multiplication.subTwoPow_eq, ← Nat.pred_sub]
            exact Subtraction.sub_lt_left_of_lt_add upper total'⟩

/-- Every indexed dyadic edge inherits weak ordering of the original endpoints. -/
theorem dyadicEdgeAt_ordered (depth : Nat) (left right : Endpoint)
    (index : Fin (2 ^ depth)) (ordered : left.parameter <= right.parameter) :
    (dyadicEdgeAt depth left right index).left.parameter <=
      (dyadicEdgeAt depth left right index).right.parameter := by
  induction depth generalizing left right with
  | zero => exact ordered
  | succ depth inductionHypothesis =>
      unfold dyadicEdgeAt
      dsimp only
      split
      · apply inductionHypothesis
        exact left_le_midpoint ordered
      · apply inductionHypothesis
        exact midpoint_le_right ordered

/-- Every indexed dyadic edge inherits strict ordering of the original endpoints. -/
theorem dyadicEdgeAt_strict (depth : Nat) (left right : Endpoint)
    (index : Fin (2 ^ depth)) (ordered : left.parameter < right.parameter) :
    (dyadicEdgeAt depth left right index).left.parameter <
      (dyadicEdgeAt depth left right index).right.parameter := by
  induction depth generalizing left right with
  | zero => exact ordered
  | succ depth inductionHypothesis =>
      unfold dyadicEdgeAt
      dsimp only
      split
      · apply inductionHypothesis
        exact left_lt_midpoint ordered
      · apply inductionHypothesis
        exact midpoint_lt_right ordered

/-- Every member of the actual dyadic edge list inherits strict original endpoint order.

The proof follows the displayed midpoint concatenation and original list
membership. It preserves the actual edge occurrence without selecting a
new subdivision or converting it to a separately computed indexed edge.
-/
theorem dyadicEdges_strict (depth : Nat) (left right : Endpoint)
    (ordered : left.parameter < right.parameter) (edge : ParameterEdge)
    (member : edge ∈ dyadicEdges depth left right) : edge.left.parameter < edge.right.parameter := by
  induction depth generalizing left right with
  | zero =>
      have equal : edge = { left := left, right := right } := Membership.mem_singleton.mp member
      subst edge
      exact ordered
  | succ depth inductionHypothesis =>
      rcases Membership.mem_append.mp member with member | member
      · exact inductionHypothesis left _ (left_lt_midpoint ordered) member
      · exact inductionHypothesis _ right (midpoint_lt_right ordered) member

/-- Divide the original variation bound by four at each retained depth. -/
@[expose] def quarterVariation : Nat -> Coordinate -> Coordinate
  | 0, bound => bound
  | depth + 1, bound => quarterVariation depth (bound / 4)

open Purelib.Data.Rat in
/-- Repeated division by four preserves ordering of the original bounds. -/
theorem quarterVariation_mono (depth : Nat) {left right : Coordinate}
    (lessEqual : left <= right) :
    quarterVariation depth left <= quarterVariation depth right := by
  induction depth generalizing left right with
  | zero => exact lessEqual
  | succ depth inductionHypothesis =>
      apply inductionHypothesis
      apply (Field.div_le_iff_pos (by decide)).2
      rw [Fraction.Field.div_mul_cancel_of_ne]
      · exact lessEqual
      · decide

/-- Depth-d dyadic subdivision has exactly two to the power d target endpoints.

The two retained midpoint target lists contribute their original lengths at
each successor depth, preserving the exact binary count. -/
@[simp] theorem dyadicTargets_length (depth : Nat)
    (left right : Endpoint) :
    (dyadicTargets depth left right).length = 2 ^ depth := by
  induction depth generalizing left right with
  | zero => rfl
  | succ depth inductionHypothesis =>
      let middle : Endpoint :=
        ⟨midpoint left.parameter right.parameter,
          midpoint_inside left.inside right.inside⟩
      calc
        (dyadicTargets (depth + 1) left right).length =
            (dyadicTargets depth left middle).length +
              (dyadicTargets depth middle right).length :=
          Append.length_append _ _
        _ = 2 ^ depth + 2 ^ depth :=
          congrArg₂ Nat.add (inductionHypothesis left middle)
            (inductionHypothesis middle right)
        _ = 2 ^ (depth + 1) := by rw [pow_succ, Nat.mul_two]

/-- The final dyadic target is exactly the original right endpoint. -/
@[simp] theorem dyadicTargets_finalTarget (depth : Nat)
    (left right : Endpoint) :
    finalTarget left (dyadicTargets depth left right) = right := by
  induction depth generalizing left right with
  | zero => rfl
  | succ depth inductionHypothesis =>
      let middle : Endpoint :=
        ⟨midpoint left.parameter right.parameter,
          midpoint_inside left.inside right.inside⟩
      rw [dyadicTargets, finalTarget_append,
        inductionHypothesis left middle,
        inductionHypothesis middle right]

/-- Consecutive edges of the exact dyadic target list equal the retained dyadic edge list. -/
theorem parameterEdgesFrom_dyadicTargets (depth : Nat)
    (left right : Endpoint) :
    parameterEdgesFrom left (dyadicTargets depth left right) =
      dyadicEdges depth left right := by
  induction depth generalizing left right with
  | zero => rfl
  | succ depth inductionHypothesis =>
      let middle : Endpoint :=
        ⟨midpoint left.parameter right.parameter,
          midpoint_inside left.inside right.inside⟩
      rw [dyadicTargets, parameterEdgesFrom_append,
        dyadicTargets_finalTarget]
      change
        parameterEdgesFrom left (dyadicTargets depth left middle) ++
            parameterEdgesFrom middle (dyadicTargets depth middle right) =
          dyadicEdges depth left middle ++ dyadicEdges depth middle right
      rw [inductionHypothesis, inductionHypothesis]

open Purelib.Algebra in
open Purelib.Data.Rat in
/-- Dividing the original scale by four advances its quarter-radius index by one. -/
theorem quarterRadius_div_four (scale : Coordinate) (index : Nat) :
    quarterRadius (scale / 4) index =
      quarterRadius scale (index + 1) := by
  have scaleDiv : scale / 4 = scale * (1 / 4 : Coordinate) := by
    rw [Field.ExplicitField.div_eq_mul_inv,
      Field.ExplicitField.div_eq_mul_inv,
      Fraction.Field.one_mul]
  rw [quarterRadius_eq_mul_pow,
    quarterRadius_eq_mul_pow, scaleDiv, pow_succ]
  ring1

open Purelib.Data.Rat in
/-- Every retained dyadic parameter edge has the same quartered squared displacement.

The original ordered endpoints and midpoint construction determine the
actual edge list. Each bisection halves its signed displacement, so its
square is quartered independently of any polynomial or continuation data.
-/
theorem dyadicEdges_displacement (depth : Nat) (left right : Endpoint) {edge : ParameterEdge}
    (member : edge ∈ dyadicEdges depth left right) :
    (edge.left.parameter - edge.right.parameter) ^ 2 =
      quarterRadius
        ((left.parameter - right.parameter) ^ 2) depth := by
  have squareHalf (value : Coordinate) : (value / 2) ^ 2 = value ^ 2 / 4 := by
    rewrite [Fraction.Field.div_eq_mul_inv_direct value 2, Fraction.Field.div_eq_mul_inv_direct (value ^ 2) 4,
      Fraction.Field.mul_pow_direct, show ((2 : Coordinate)⁻¹) ^ 2 = (4 : Coordinate)⁻¹ by decide]
    rfl
  induction depth generalizing left right with
  | zero =>
      rcases Membership.mem_cons.mp member with same | impossible
      · cases same
        rewrite [quarterRadius_eq_mul_pow, pow_zero]
        exact (Fraction.Field.mul_one_direct _).symm
      · exact (List.not_mem_nil impossible).elim
  | succ depth ih =>
      let middle : Endpoint := ⟨midpoint left.parameter right.parameter, midpoint_inside left.inside right.inside⟩
      change edge ∈ dyadicEdges depth left middle ++ dyadicEdges depth middle right at member
      rcases Membership.mem_append.mp member with earlier | later
      · rewrite [ih left middle earlier]
        change _ = _
        rewrite [left_sub_midpoint, squareHalf]
        exact quarterRadius_div_four _ _
      · rewrite [ih middle right later]
        change _ = _
        rewrite [midpoint_sub_right, squareHalf]
        exact quarterRadius_div_four _ _

end Subdivision

end Purelib.Polynomial.ClearSheetContinuation
