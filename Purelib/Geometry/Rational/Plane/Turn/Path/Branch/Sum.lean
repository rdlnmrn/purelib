module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Branch
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Finite branch transport on original path occurrences

Every occurrence retains its own traversal, original endpoint samples,
zero-exclusion cover and constructed final branch. Actual terminal
corrections and an endpoint-occurrence permutation derive the complete
integer turn of the original finite word, including whole-path winding.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Branch

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat (Interval)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Data.List
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

variable {parameter : Rational} {Item Endpoint : Type}

/-- The actual whole-path turn and its computed terminal correction give the selected endpoint displacement.

The branch retains the original traversal and final lift. Its correction
uses target minus that final lift, so the complete path winding remains
in this equation even when its projected endpoint directions coincide.
-/
theorem turn_correction {edge : PolynomialEdge} {interval : Interval.Bounds}
    {path : Traversal edge parameter interval} {initial : Lifted parameter}
    (branch : Branch path initial) (target : Lifted parameter)
    (terminal_eq : target.direction = path.terminal.direction) :
    Lifted.compose path.turn (Lifted.integerTurns path.positive (branch.correction target terminal_eq).value) =
      Lifted.compose initial.inverse target := by
  apply Lifted.compose_left_cancel initial
  rewrite [← Lifted.compose_assoc, ← branch.final_eq, ← Lifted.compose_assoc initial initial.inverse target,
    Lifted.compose_inverse, Lifted.zero_compose]
  exact (branch.correction target terminal_eq).sound

/-- Original traversal families retain each occurrence's actual polynomial and parameter bounds. -/
abbrev Traversals (edges : Item → PolynomialEdge) (parameter : Rational) (intervals : Item → Interval.Bounds) :=
  ∀ item, Traversal (edges item) parameter (intervals item)

/-- Actual branch caches remain indexed by their original traversal and supplied original initial lift. -/
abbrev Branches {edges : Item → PolynomialEdge} {intervals : Item → Interval.Bounds}
    (paths : Traversals edges parameter intervals) (initial : Item → Lifted parameter) :=
  ∀ item, Branch (paths item) (initial item)

set_option genInjectivity false in
/-- Sequential branches on an ordered word of original winding comparisons.

Each occurrence retains its own branch. The next branch starts at the
preceding saved final lift, including repeated occurrences of the same edge.
-/
inductive Sequential {edges : Item → PolynomialEdge}
    (comparisons : ∀ item, Winding.Comparison (edges item) parameter) :
    List Item → Lifted parameter → Type
  /-- The empty word retains its supplied initial lift. -/
  | nil (initial : Lifted parameter) : Sequential comparisons [] initial
  /-- Prepend an actual branch and continue from its saved final lift. -/
  | cons {item : Item} {items : List Item} {initial : Lifted parameter}
      (head : Branch (comparisons item).traversal initial)
      (tail : Sequential comparisons items head.final) : Sequential comparisons (item :: items) initial

constructive_injectivity Sequential

namespace Sequential

/-- Read the final saved lift of the ordered branch chain. -/
@[expose] def final {edges : Item → PolynomialEdge}
    {comparisons : ∀ item, Winding.Comparison (edges item) parameter}
    {items : List Item} {initial : Lifted parameter} : Sequential comparisons items initial → Lifted parameter
  | .nil initial => initial
  | .cons _ tail => tail.final

/-- Construct the original ordered branches using genuine endpoint meetings.

The comparison bank is adopted directly. Each branch is built once, and its
saved final lift becomes the next source; the empty word keeps the input lift.
-/
@[expose] def prepare {edges : Item → PolynomialEdge}
    (comparisons : ∀ item, Winding.Comparison (edges item) parameter)
    (items : List Item) (initial : Lifted parameter) {last : Direction parameter}
    (path : PathEndpoints
      (fun item => (comparisons item).traversal.initial.direction)
      (fun item => (comparisons item).traversal.terminal.direction) items initial.direction last) :
    Sequential comparisons items initial :=
  match items with
  | [] => .nil initial
  | item :: rest =>
    let head := ofComparison (comparisons item) initial path.cons_start
    .cons head (prepare comparisons rest head.final (path.cons_tail.castStart head.terminal_eq.symm))

/-- Concatenate two retained branch chains at their identical saved intermediate lift. -/
@[expose] def append {edges : Item → PolynomialEdge}
    {comparisons : ∀ item, Winding.Comparison (edges item) parameter}
    {items : List Item} {initial : Lifted parameter} (left : Sequential comparisons items initial)
    {more : List Item} (right : Sequential comparisons more left.final) :
    Sequential comparisons (items ++ more) initial :=
  match left with
  | .nil _ => right
  | .cons head tail => .cons head (tail.append right)

/-- Concatenation reads the final lift of the original retained right chain. -/
theorem append_final {edges : Item → PolynomialEdge}
    {comparisons : ∀ item, Winding.Comparison (edges item) parameter}
    {items : List Item} {initial : Lifted parameter} (left : Sequential comparisons items initial)
    {more : List Item} (right : Sequential comparisons more left.final) :
    (left.append right).final = right.final := by
  induction left with
  | nil => rfl
  | cons head tail ih => exact ih right

/-- The sequential final lift is the initial lift composed with the actual ordered path turns. -/
theorem final_eq {edges : Item → PolynomialEdge}
    {comparisons : ∀ item, Winding.Comparison (edges item) parameter}
    {items : List Item} {initial : Lifted parameter} (branches : Sequential comparisons items initial)
    (positive : 0 < parameter) :
    branches.final = Lifted.compose initial
      (Lifted.sum positive (fun item => (comparisons item).traversal.turn) items) := by
  induction branches with
  | nil initial => exact (Lifted.compose_zero positive initial).symm
  | cons head tail ih =>
    change tail.final = Lifted.compose _ (Lifted.compose _ _)
    rewrite [ih, head.final_eq, Lifted.compose_assoc]
    rfl

/-- The final branch retains the actual last ray and the sum of the original signed crossings. -/
theorem final_readback {edges : Item → PolynomialEdge}
    {comparisons : ∀ item, Winding.Comparison (edges item) parameter}
    {items : List Item} {initial : Lifted parameter} (branches : Sequential comparisons items initial)
    (positive : 0 < parameter) {last : Direction parameter}
    (path : PathEndpoints
      (fun item => (comparisons item).traversal.initial.direction)
      (fun item => (comparisons item).traversal.terminal.direction) items initial.direction last) :
    branches.final = Lifted.compose (Lifted.positiveTurn positive last)
      (Lifted.integerTurns positive
        (initial.winding + (items.map (fun item => (comparisons item).traversal.crossings)).foldl Int.add 0)) := by
  let turns := Lifted.sum positive (fun item => (comparisons item).traversal.turn) items
  let count := (items.map (fun item => (comparisons item).traversal.crossings)).foldl Int.add 0
  have start : initial = Lifted.compose (Lifted.positiveTurn positive initial.direction)
      (Lifted.integerTurns positive initial.winding) := by
    rewrite [Lifted.compose_integerTurns]
    apply Lifted.ext
    · rfl
    · change initial.winding = 0 + initial.winding
      omega0
  have ordered := Winding.Comparison.sum_initial_compose_turn comparisons positive items path
  change Lifted.compose (Lifted.positiveTurn positive initial.direction) turns =
    Lifted.compose (Lifted.positiveTurn positive last) (Lifted.integerTurns positive count) at ordered
  calc
    _ = Lifted.compose initial turns := branches.final_eq positive
    _ = Lifted.compose (Lifted.compose (Lifted.positiveTurn positive initial.direction)
        (Lifted.integerTurns positive initial.winding)) turns := congrArg (fun x => Lifted.compose x turns) start
    _ = Lifted.compose (Lifted.compose (Lifted.positiveTurn positive initial.direction) turns)
        (Lifted.integerTurns positive initial.winding) := by
      rewrite [Lifted.compose_assoc, Lifted.compose_comm (Lifted.integerTurns positive initial.winding) turns,
        ← Lifted.compose_assoc]
      rfl
    _ = Lifted.compose (Lifted.compose (Lifted.positiveTurn positive last) (Lifted.integerTurns positive count))
        (Lifted.integerTurns positive initial.winding) :=
      congrArg (fun x => Lifted.compose x (Lifted.integerTurns positive initial.winding)) ordered
    _ = _ := by
      rewrite [Lifted.compose_assoc, Lifted.integerTurns_compose]
      have swap : count + initial.winding = initial.winding + count := by omega0
      rewrite [swap]
      rfl

/-- The final saved winding includes precisely the independent crossings of the original ordered word. -/
theorem final_winding {edges : Item → PolynomialEdge}
    {comparisons : ∀ item, Winding.Comparison (edges item) parameter}
    {items : List Item} {initial : Lifted parameter} (branches : Sequential comparisons items initial)
    (positive : 0 < parameter) {last : Direction parameter}
    (path : PathEndpoints
      (fun item => (comparisons item).traversal.initial.direction)
      (fun item => (comparisons item).traversal.terminal.direction) items initial.direction last) :
    branches.final.winding = initial.winding +
      (items.map (fun item => (comparisons item).traversal.crossings)).foldl Int.add 0 := by
  have reading := congrArg Lifted.winding (branches.final_readback positive path)
  rewrite [Lifted.compose_integerTurns] at reading
  change branches.final.winding = 0 + (initial.winding +
    (items.map (fun item => (comparisons item).traversal.crossings)).foldl Int.add 0) at reading
  omega0

/-- Subtract the original anchor winding from the exact retained final lift.

The result is the right fold of the same original local scanner crossings.
Each dependent tail retains the previous branch's actual final lift, so
order and repeated phase occurrences stay intact, including the empty word.
-/
theorem winding_change_eq {edges : Item → PolynomialEdge}
    {comparisons : ∀ item, Winding.Comparison (edges item) parameter}
    {items : List Item} {initial : Lifted parameter} (branches : Sequential comparisons items initial) :
    branches.final.winding - initial.winding =
      (items.map (fun item => (comparisons item).traversal.crossings)).foldr Int.add 0 := by
  have saved {items : List Item} {initial : Lifted parameter}
      (branches : Sequential comparisons items initial) :
      branches.final.winding = initial.winding +
        (items.map (fun item => (comparisons item).traversal.crossings)).foldr Int.add 0 := by
    induction branches with
    | nil initial => exact (Int.add_zero initial.winding).symm
    | cons head tail retained =>
      exact retained.trans ((congrArg (fun winding => winding + _) head.winding_eq).trans
        (Int.add_assoc _ _ _))
  rewrite [saved branches, Int.add_comm initial.winding, Int.add_sub_cancel]
  rfl

/-- The saved final lift projects to the last actual endpoint of the original word. -/
theorem terminal_eq {edges : Item → PolynomialEdge}
    {comparisons : ∀ item, Winding.Comparison (edges item) parameter}
    {items : List Item} {initial : Lifted parameter} (branches : Sequential comparisons items initial)
    (positive : 0 < parameter) {last : Direction parameter}
    (path : PathEndpoints
      (fun item => (comparisons item).traversal.initial.direction)
      (fun item => (comparisons item).traversal.terminal.direction) items initial.direction last) :
    branches.final.direction = last := by
  have reading := congrArg Lifted.direction (branches.final_readback positive path)
  rewrite [Lifted.compose_integerTurns] at reading
  exact reading

/-- Compute the correction from the saved final branch to a lift on the actual last endpoint. -/
def correction {edges : Item → PolynomialEdge}
    {comparisons : ∀ item, Winding.Comparison (edges item) parameter}
    {items : List Item} {initial : Lifted parameter} (branches : Sequential comparisons items initial)
    (positive : 0 < parameter) {last : Direction parameter}
    (path : PathEndpoints
      (fun item => (comparisons item).traversal.initial.direction)
      (fun item => (comparisons item).traversal.terminal.direction) items initial.direction last)
    (target : Lifted parameter) (target_eq : target.direction = last) : Lifted.Correction branches.final target :=
  Lifted.Correction.ofDirections branches.final target ((branches.terminal_eq positive path).trans target_eq.symm)

/-- The correction uses the selected target and the actual saved sequential final winding. -/
theorem correction_value {edges : Item → PolynomialEdge}
    {comparisons : ∀ item, Winding.Comparison (edges item) parameter}
    {items : List Item} {initial : Lifted parameter} (branches : Sequential comparisons items initial)
    (positive : 0 < parameter) {last : Direction parameter}
    (path : PathEndpoints
      (fun item => (comparisons item).traversal.initial.direction)
      (fun item => (comparisons item).traversal.terminal.direction) items initial.direction last)
    (target : Lifted parameter) (target_eq : target.direction = last) :
    (branches.correction positive path target target_eq).value = target.winding -
      (initial.winding + (items.map (fun item => (comparisons item).traversal.crossings)).foldl Int.add 0) := by
  change target.winding - branches.final.winding = _
  rewrite [branches.final_winding positive path]
  rfl

/-- The computed sequential correction vanishes exactly at the retained final lift. -/
theorem correction_zero_iff {edges : Item → PolynomialEdge}
    {comparisons : ∀ item, Winding.Comparison (edges item) parameter}
    {items : List Item} {initial : Lifted parameter} (branches : Sequential comparisons items initial)
    (positive : 0 < parameter) {last : Direction parameter}
    (path : PathEndpoints
      (fun item => (comparisons item).traversal.initial.direction)
      (fun item => (comparisons item).traversal.terminal.direction) items initial.direction last)
    (target : Lifted parameter) (target_eq : target.direction = last) :
    (branches.correction positive path target target_eq).value = 0 ↔ branches.final = target :=
  (branches.correction positive path target target_eq).value_eq_zero_iff

/-- The original raw word retains both endpoint phases and the actual sequential winding change. -/
theorem raw_eq {edges : Item → PolynomialEdge}
    {comparisons : ∀ item, Winding.Comparison (edges item) parameter}
    {items : List Item} {initial : Lifted parameter} (branches : Sequential comparisons items initial)
    (positive : 0 < parameter) {last : Direction parameter}
    (path : PathEndpoints
      (fun item => (comparisons item).traversal.initial.direction)
      (fun item => (comparisons item).traversal.terminal.direction) items initial.direction last) :
    (items.map (fun item => (edges item).doubledWinding)).foldl Int.add 0 =
      Purelib.Data.Sign.Pair.Cut.quarterPhase (Purelib.Data.Sign.ofCoordinate last.value.re)
        (Purelib.Data.Sign.ofCoordinate last.value.im) -
        Purelib.Data.Sign.Pair.Cut.quarterPhase (Purelib.Data.Sign.ofCoordinate initial.direction.value.re)
          (Purelib.Data.Sign.ofCoordinate initial.direction.value.im) +
        4 * (branches.final.winding - initial.winding) := by
  have raw := Winding.Comparison.sum_raw_of_path comparisons items path
  have winding := branches.final_winding positive path
  omega0

end Sequential

/-- A finite original word and its actual terminal corrections derive the corresponding endpoint-displacement sum.

Every path occurrence, repeated index and constructed branch stays in its
original order. The integer fold reads only the actual computed terminal
corrections; no proposed total turn or integer is supplied.
-/
theorem sum_turns_correction {edges : Item → PolynomialEdge} {intervals : Item → Interval.Bounds}
    (positive : 0 < parameter) (paths : Traversals edges parameter intervals)
    (initial target : Item → Lifted parameter) (branches : Branches paths initial)
    (terminal_eq : ∀ item, (target item).direction = (paths item).terminal.direction) (items : List Item) :
    Lifted.compose (Lifted.sum positive (fun item => (paths item).turn) items)
      (Lifted.integerTurns positive
        ((items.map (fun item => ((branches item).correction (target item) (terminal_eq item)).value)).foldl
          Int.add 0)) =
      Lifted.sum positive (fun item => Lifted.compose (initial item).inverse (target item)) items := by
  have each := Lifted.sum_congr positive items
    (fun item => Lifted.compose (paths item).turn
      (Lifted.integerTurns positive ((branches item).correction (target item) (terminal_eq item)).value))
    (fun item => Lifted.compose (initial item).inverse (target item))
    (fun item _ => (branches item).turn_correction (target item) (terminal_eq item))
  rewrite [Lifted.sum_compose, Lifted.sum_integerTurns] at each
  exact each

/-- A genuine permutation of endpoint occurrences determines the complete turn from the original branch corrections.

The endpoint bank supplies actual selected lifts. The permutation retains
every source and target occurrence, while each branch still supplies its
whole-path scan and zero exclusion. Consequently the integer is the
negative actual correction fold, rather than an endpoint-only winding.
-/
theorem sum_turns_eq_integerTurns {edges : Item → PolynomialEdge} {intervals : Item → Interval.Bounds}
    (positive : 0 < parameter) (paths : Traversals edges parameter intervals)
    (endpoint : Endpoint → Lifted parameter) (source target : Item → Endpoint)
    (branches : Branches paths (fun item => endpoint (source item)))
    (terminal_eq : ∀ item, (endpoint (target item)).direction = (paths item).terminal.direction)
    (items : List Item) (ordering : List.Perm (items.map source) (items.map target)) :
    Lifted.sum positive (fun item => (paths item).turn) items =
      Lifted.integerTurns positive
        (-((items.map (fun item => ((branches item).correction (endpoint (target item))
          (terminal_eq item)).value)).foldl Int.add 0)) := by
  have source_reading := Lifted.sum_map positive endpoint source items
  have target_reading := Lifted.sum_map positive endpoint target items
  have same := source_reading.symm.trans ((Lifted.sum_permutation positive endpoint ordering).trans target_reading)
  have cancelled := sum_turns_correction positive paths (fun item => endpoint (source item))
    (fun item => endpoint (target item)) branches terminal_eq items
  rewrite [Lifted.sum_compose, ← Lifted.inverse_sum, same, Lifted.inverse_compose] at cancelled
  apply Lifted.compose_right_cancel _ _
    (Lifted.integerTurns positive
      ((items.map (fun item => ((branches item).correction (endpoint (target item))
        (terminal_eq item)).value)).foldl Int.add 0))
  have opposite (value : Int) :
      Lifted.compose (Lifted.integerTurns positive (-value)) (Lifted.integerTurns positive value) =
        Lifted.zero positive := by
    rewrite [Lifted.integerTurns_compose]
    have count : -value + value = 0 := by omega0
    rewrite [count]
    rfl
  exact cancelled.trans (opposite _).symm

end Purelib.Geometry.Rational.Plane.Turn.Path.Branch
