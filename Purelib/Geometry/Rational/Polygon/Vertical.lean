module

public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Data.Fin.Check
import Purelib.Data.Int.Arithmetic
import Purelib.Data.List.Filter
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Permutation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rectangle.Partition.PreparedSegmentCuts
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Vertical chambers of oriented rational polygon boundaries -/

public section

namespace Purelib.Geometry.Rational.Polygon.Vertical

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.List
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions (Interval)
open Purelib.Geometry.Rectangle.Partition.PreparedSegmentCuts (midpoint_bounds)

set_option genInjectivity false in
/-- A straight directed segment at its original component and segment position. -/
structure Edge where
  /-- Position of the source boundary component. -/
  component : Nat
  /-- Position of the directed segment in that component. -/
  position : Nat
  /-- First original endpoint. -/
  start : Point Rational
  /-- Last original endpoint. -/
  finish : Point Rational

constructive_injectivity Edge

namespace Edge

/-- Read a nonvertical source edge at an abscissa by exact affine interpolation. -/
@[expose] def ordinate (edge : Edge) (x : Rational) : Rational :=
  edge.start.y + (x - edge.start.x) * ((edge.finish.y - edge.start.y) / (edge.finish.x - edge.start.x))

/-- The original edge crosses the vertical line strictly between its two endpoints. -/
@[expose] def Crosses (edge : Edge) (x : Rational) : Prop :=
  min edge.start.x edge.finish.x < x ∧ x < max edge.start.x edge.finish.x

/-- Decide whether the original abscissa is strictly inside the edge's horizontal span. -/
instance (edge : Edge) (x : Rational) : Decidable (edge.Crosses x) :=
  inferInstanceAs (Decidable (_ < x ∧ x < _))

/-- All event abscissae of the original edge occurrence bank. -/
@[expose] def cuts (edges : List Edge) : List Rational :=
  edges.flatMap fun edge => [edge.start.x, edge.finish.x]

/-- A closed horizontal frame for all original endpoints. -/
@[expose] def bounds (edges : List Edge) : Rational × Rational :=
  let coordinates := cuts edges
  let first := coordinates.headD 0
  coordinates.foldl (fun bound x => (min bound.1 x, max bound.2 x)) (first, first)

/-- Extending a frame by a finite coordinate list retains the previous two bounds and contains every new event. -/
private theorem fold_bounds (base : Rational × Rational) (values : List Rational) :
    let extended := values.foldl (fun bound x => (min bound.1 x, max bound.2 x)) base
    extended.1 ≤ base.1 ∧ base.2 ≤ extended.2 ∧ ∀ value ∈ values, extended.1 ≤ value ∧ value ≤ extended.2 := by
  induction values generalizing base with
  | nil => exact ⟨Basic.le_refl _, Basic.le_refl _, fun _ absent => by nomatch absent⟩
  | cons value tail retained =>
      let step := (min base.1 value, max base.2 value)
      have bounds := retained step
      exact ⟨bounds.1.trans (Basic.min_le_left _ _), (Basic.le_max_left _ _).trans bounds.2.1,
        fun event member => by
          rcases Membership.mem_cons.mp member with rfl | inTail
          · exact ⟨bounds.1.trans (Basic.min_le_right _ _), (Basic.le_max_right _ _).trans bounds.2.1⟩
          · exact bounds.2.2 event inTail⟩

/-- Every exact original event abscissa is in the computed horizontal frame. -/
theorem cut_in_bounds (edges : List Edge) {x : Rational} (member : x ∈ cuts edges) :
    (bounds edges).1 ≤ x ∧ x ≤ (bounds edges).2 := by
  exact (fold_bounds ((cuts edges).headD 0, (cuts edges).headD 0) (cuts edges)).2.2 x member

end Edge

/-- Walk one original directed component from its first vertex to its closing edge. -/
@[expose] def closeLoop (component : Nat) (base : Point Rational) :
    Nat → Point Rational → List (Point Rational) → List Edge
  | position, start, [] => [⟨component, position, start, base⟩]
  | position, start, next :: rest =>
      ⟨component, position, start, next⟩ :: closeLoop component base (position + 1) next rest

/-- Enumerate the source segments of each displayed loop in its original directed order.

The last vertex of each loop is connected to its first vertex. Separate
components keep their original positions, including clockwise hole boundaries.
-/
@[expose] def edges : List (List (Point Rational)) → Nat → List Edge
  | [], _ => []
  | [] :: rest, component => edges rest (component + 1)
  | (first :: tail) :: rest, component =>
      closeLoop component first 0 first tail ++ edges rest (component + 1)

/-- Reading the endpoints of the original component follows its vertex word and closing vertex. -/
private theorem closeLoop_endpoints (component : Nat) (base : Point Rational) :
    ∀ (position : Nat) (start : Point Rational) (tail : List (Point Rational)),
      (closeLoop component base position start tail).map (fun edge : Edge => (edge.start, edge.finish)) =
        List.zip (start :: tail) (tail ++ [base])
  | _, _, [] => rfl
  | position, start, next :: rest => by
    change (start, next) :: _ = (start, next) :: _
    exact congrArg (List.cons (start, next)) (closeLoop_endpoints component base (position + 1) next rest)

/-- A single original component retains each successive vertex pair, including the final return. -/
theorem edges_single_endpoints (vertices : List (Point Rational)) (component : Nat) :
    (edges [vertices] component).map (fun edge : Edge => (edge.start, edge.finish)) =
      List.zip vertices (vertices.tail ++ vertices.take 1) := by
  cases vertices with
  | nil => rfl
  | cons first tail =>
    change ((closeLoop component first 0 first tail) ++ []).map (fun edge : Edge => (edge.start, edge.finish)) =
      List.zip (first :: tail) (tail ++ [first])
    rw [List.append_nil]
    exact closeLoop_endpoints component first 0 first tail

/-- Selecting the original component label keeps its entire directed edge word. -/
private theorem closeLoop_filter_component (component : Nat) (base : Point Rational) :
    ∀ (position : Nat) (start : Point Rational) (tail : List (Point Rational)),
      (closeLoop component base position start tail).filter (fun edge => decide (edge.component = component)) =
        closeLoop component base position start tail
  | position, start, [] => by
    let edge : Edge := ⟨component, position, start, base⟩
    exact Filter.filter_cons_of_pos (predicate := fun e : Edge => decide (e.component = component))
      (decide_eq_true (show edge.component = component from rfl))
  | position, start, next :: rest => by
    let edge : Edge := ⟨component, position, start, next⟩
    let tail := closeLoop component base (position + 1) next rest
    let retained : Edge → Bool := fun candidate => decide (candidate.component = component)
    change (edge :: tail).filter retained = edge :: tail
    rw [Filter.filter_cons_of_pos (predicate := retained) (decide_eq_true (show edge.component = component from rfl))]
    exact congrArg (List.cons edge) (closeLoop_filter_component component base (position + 1) next rest)

/-- All sides of a single input component retain its original component label. -/
theorem edges_single_filter (vertices : List (Point Rational)) (component : Nat) :
    (edges [vertices] component).filter (fun edge => decide (edge.component = component)) =
      edges [vertices] component := by
  cases vertices with
  | nil => rfl
  | cons first rest =>
    change ((closeLoop component first 0 first rest) ++ []).filter _ =
      (closeLoop component first 0 first rest) ++ []
    rw [List.append_nil]
    exact closeLoop_filter_component component first 0 first rest

/-- Selecting a different component removes every occurrence of this one original edge word. -/
private theorem edges_single_filter_other (vertices : List (Point Rational)) (component selected : Nat)
    (distinct : component ≠ selected) :
    (edges [vertices] component).filter (fun edge => decide (edge.component = selected)) = [] := by
  let segments := edges [vertices] component
  have retained (edge : Edge) (member : edge ∈ segments) : edge.component = component := by
    have filtered : edge ∈ segments.filter (fun candidate => decide (candidate.component = component)) :=
      (edges_single_filter vertices component).symm ▸ member
    exact of_decide_eq_true ((Filter.mem_filter.mp filtered).2)
  have empty (word : List Edge) (original : ∀ edge ∈ word, edge.component = component) :
      word.filter (fun edge => decide (edge.component = selected)) = [] := by
    induction word with
    | nil => rfl
    | cons edge tail rest =>
      have rejects : ¬ decide (edge.component = selected) = true :=
        fun equality => distinct ((original edge List.mem_cons_self).symm.trans (of_decide_eq_true equality))
      rw [Filter.filter_cons_of_neg (predicate := fun item : Edge => decide (item.component = selected)) rejects]
      exact rest (fun member belongs => original member (List.Mem.tail edge belongs))
  exact empty segments retained

/-- The first displayed loop and the original remaining components retain disjoint ordered edge blocks. -/
private theorem edges_cons (first : List (Point Rational)) (tail : List (List (Point Rational))) (index : Nat) :
    edges (first :: tail) index = edges [first] index ++ edges tail (index + 1) := by
  cases first with
  | nil => rfl
  | cons head tail =>
    change closeLoop index head 0 head tail ++ _ = (closeLoop index head 0 head tail ++ []) ++ _
    rw [List.append_nil]

/-- Components with larger original labels have an empty filter at an earlier label. -/
private theorem edges_filter_before (loops : List (List (Point Rational))) (start selected : Nat)
    (earlier : selected < start) :
    (edges loops start).filter (fun edge => decide (edge.component = selected)) = [] := by
  induction loops generalizing start with
  | nil => rfl
  | cons first tail retained =>
    rw [edges_cons, Filter.filter_append, edges_single_filter_other first start selected (Nat.ne_of_gt earlier),
      retained (start + 1) (Nat.lt_trans earlier (Nat.lt_succ_self start))]
    rfl

/-- Filtering the whole original edge inventory at a bounded component keeps its exact directed edge word. -/
theorem edges_filter_component (loops : List (List (Point Rational))) (start : Nat)
    (index : Fin loops.length) :
    (edges loops start).filter (fun edge => decide (edge.component = start + index.val)) =
      edges [loops.get index] (start + index.val) := by
  induction loops generalizing start with
  | nil => exact Fin.elim0 index
  | cons first tail retained =>
    refine Fin.cases ?_ (fun index => ?_) index
    · change (edges (first :: tail) start).filter (fun edge => decide (edge.component = start + 0)) =
        edges [first] (start + 0)
      rw [Nat.add_zero, edges_cons, Filter.filter_append, edges_single_filter,
        edges_filter_before tail (start + 1) start (Nat.lt_succ_self start), List.append_nil]
    · let selected := (start + 1) + index.val
      have clock : start + index.succ.val = selected := by
        change start + (index.val + 1) = (start + 1) + index.val
        rw [Nat.add_comm index.val 1, Nat.add_assoc]
      have later : start < selected :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self start) (Nat.le_add_right (start + 1) index.val)
      change (edges (first :: tail) start).filter (fun edge => decide (edge.component = start + index.succ.val)) =
        edges [tail.get index] (start + index.succ.val)
      rw [clock, edges_cons, Filter.filter_append, edges_single_filter_other first start selected (Nat.ne_of_lt later)]
      exact retained (start + 1) index

/-- Filtering the exact two original boundary loops recovers each independent directed edge word. -/
theorem edges_two_filters (first last : List (Point Rational)) :
    ((edges [first, last] 0).filter (fun edge => decide (edge.component = 0)) = edges [first] 0) ∧
      ((edges [first, last] 0).filter (fun edge => decide (edge.component = 1)) = edges [last] 1) := by
  rw [edges_cons, Filter.filter_append, Filter.filter_append]
  have outside := edges_single_filter_other last 1 0 (by decide +kernel)
  have inside := edges_single_filter_other first 0 1 (by decide +kernel)
  change (edges [first] 0).filter _ ++ (edges [last] 1).filter _ = _ ∧
    (edges [first] 0).filter _ ++ (edges [last] 1).filter _ = _
  rw [outside, inside, edges_single_filter first 0, edges_single_filter last 1, List.append_nil]
  exact ⟨rfl, rfl⟩

/-- The original edge at a bounded occurrence of the retained bank. -/
abbrev edgeAt (edges : List Edge) (index : Fin edges.length) : Edge := edges[index.val]'index.isLt

/-- The midpoint of a retained proper horizontal interval. -/
@[expose] def midpoint (span : Interval) : Rational := (span.lower + span.upper) / 2

/-- Retain all original edge occurrences meeting the vertical line at the given abscissa. -/
private def crossingWord (edges : List Edge) (x : Rational) : List (Fin edges.length) :=
  (List.ofFn fun index : Fin edges.length => index).filter
    (fun index => decide ((edgeAt edges index).Crosses x))

/-- Insert one member by its ordinate while retaining both occurrences at an equality. -/
private def insertCrossing {size : Nat} (height : Fin size → Rational) (index : Fin size) :
    List (Fin size) → List (Fin size)
  | [] => [index]
  | next :: rest =>
      if height index ≤ height next then index :: next :: rest
      else next :: insertCrossing height index rest

/-- Insertion changes only the order of the original occurrences. -/
private theorem insertCrossing_perm {size : Nat} (height : Fin size → Rational) (index : Fin size) :
    ∀ word, List.Perm (insertCrossing height index word) (index :: word)
  | [] => .cons _ .nil
  | next :: rest => by
      unfold insertCrossing
      split
      · exact .cons _ (.cons _ (Permutation.refl _))
      · exact (List.Perm.cons next (insertCrossing_perm height index rest)).trans (.swap _ _ _)

/-- Sort a finite crossing word by ordinate, preserving every original occurrence. -/
private def sortCrossings {size : Nat} (height : Fin size → Rational) : List (Fin size) → List (Fin size)
  | [] => []
  | next :: rest => insertCrossing height next (sortCrossings height rest)

/-- Sorting preserves the complete multiplicities of the original word. -/
private theorem sortCrossings_perm {size : Nat} (height : Fin size → Rational) :
    ∀ word, List.Perm (sortCrossings height word) word
  | [] => .nil
  | next :: rest =>
      (insertCrossing_perm height next _).trans (.cons next (sortCrossings_perm height rest))

/-- The original midpoint crossings, in ascending ordinate order. -/
def crossings (edges : List Edge) (span : Interval) : List (Fin edges.length) :=
  sortCrossings (fun index => (edgeAt edges index).ordinate (midpoint span)) (crossingWord edges (midpoint span))

/-- A retained crossing is precisely the original edge occurrence active at the midpoint. -/
theorem mem_crossings (edges : List Edge) (span : Interval) (index : Fin edges.length) :
    index ∈ crossings edges span ↔ (edgeAt edges index).Crosses (midpoint span) := by
  let height := fun index : Fin edges.length => (edgeAt edges index).ordinate (midpoint span)
  let word := crossingWord edges (midpoint span)
  have preserved := Permutation.mem_iff (sortCrossings_perm height word) index
  constructor
  · intro member
    have original := preserved.mp member
    exact of_decide_eq_true (Filter.mem_filter.mp original).2
  · intro active
    apply preserved.mpr
    exact Filter.mem_filter.mpr ⟨OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩, decide_eq_true active⟩

/-- Compare the endpoint ordinates weakly and the midpoint ordinates strictly. -/
@[expose] def Ordered (edges : List Edge) (span : Interval) (first last : Fin edges.length) : Prop :=
  (edgeAt edges first).ordinate span.lower ≤ (edgeAt edges last).ordinate span.lower ∧
  (edgeAt edges first).ordinate span.upper ≤ (edgeAt edges last).ordinate span.upper ∧
  (edgeAt edges first).ordinate (midpoint span) < (edgeAt edges last).ordinate (midpoint span)

/-- Decide the three exact comparisons on the two original crossings. -/
instance (edges : List Edge) (span : Interval) (first last : Fin edges.length) :
    Decidable (Ordered edges span first last) := by
  unfold Ordered
  infer_instance

/-- The original affine ordinate respects interpolation across any two abscissae. -/
theorem Edge.ordinate_interpolate (edge : Edge) (left right time : Rational) :
    edge.ordinate (left + time * (right - left)) =
      (1 - time) * edge.ordinate left + time * edge.ordinate right := by
  unfold Edge.ordinate
  ring1

/-- The chamber clock represents the actual abscissa with its exact rational interpolation fraction. -/
theorem interval_clock (span : Interval) (x : Rational) :
    span.lower + ((x - span.lower) / (span.upper - span.lower)) *
      (span.upper - span.lower) = x := by
  have positive : 0 < span.upper - span.lower := (Basic.lt_iff_zero_lt_sub _ _).mp span.ordered
  rewrite [Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne']
  ring1

/-- The bounded clock has coefficients in the closed unit interval. -/
theorem interval_clock_bounds (span : Interval) {x : Rational}
    (low : span.lower ≤ x) (high : x ≤ span.upper) :
    0 ≤ (x - span.lower) / (span.upper - span.lower) ∧
      (x - span.lower) / (span.upper - span.lower) ≤ 1 := by
  have positive : 0 < span.upper - span.lower := (Basic.lt_iff_zero_lt_sub _ _).mp span.ordered
  exact ⟨Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct low) positive.le,
    (Field.div_le_iff_pos positive).mpr (by
      rewrite [one_mul]
      exact Arithmetic.sub_le_sub_right_direct high span.lower)⟩

/-- The two original affine readings interpolate the same interval clock at a bounded query. -/
private theorem ordinate_difference (first last : Edge) (span : Interval) (x : Rational) :
    let time := (x - span.lower) / (span.upper - span.lower)
    last.ordinate x - first.ordinate x =
       (1 - time) * (last.ordinate span.lower - first.ordinate span.lower) +
         time * (last.ordinate span.upper - first.ordinate span.upper) := by
  intro time
  have left := first.ordinate_interpolate span.lower span.upper time
  have right := last.ordinate_interpolate span.lower span.upper time
  change first.ordinate (span.lower + time * (span.upper - span.lower)) = _ at left
  change last.ordinate (span.lower + time * (span.upper - span.lower)) = _ at right
  rewrite [interval_clock span x] at left right
  rewrite [left, right]
  ring1

/-- A comparison of original edges holds on the full closed chamber, including both event abscissae. -/
theorem Ordered.at {edges : List Edge} {span : Interval} {first last : Fin edges.length}
    (ordered : Ordered edges span first last) {x : Rational} (low : span.lower ≤ x) (high : x ≤ span.upper) :
    (edgeAt edges first).ordinate x ≤ (edgeAt edges last).ordinate x := by
  let time := (x - span.lower) / (span.upper - span.lower)
  have range := interval_clock_bounds span low high
  have comparison := Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct ordered.1 (Arithmetic.sub_nonneg_direct range.2))
    (Arithmetic.mul_le_mul_of_nonneg_left_direct ordered.2.1 range.1)
  have left := (edgeAt edges first).ordinate_interpolate span.lower span.upper time
  have right := (edgeAt edges last).ordinate_interpolate span.lower span.upper time
  change (edgeAt edges first).ordinate (span.lower + time * (span.upper - span.lower)) = _ at left
  change (edgeAt edges last).ordinate (span.lower + time * (span.upper - span.lower)) = _ at right
  rewrite [interval_clock span x] at left right
  exact left.trans_le (comparison.trans_eq right.symm)

/-- Comparisons of original edges stay strict everywhere in the open chamber. -/
theorem Ordered.strictAt {edges : List Edge} {span : Interval} {first last : Fin edges.length}
    (ordered : Ordered edges span first last) {x : Rational} (low : span.lower < x) (high : x < span.upper) :
    (edgeAt edges first).ordinate x < (edgeAt edges last).ordinate x := by
  let left := (edgeAt edges last).ordinate span.lower - (edgeAt edges first).ordinate span.lower
  let right := (edgeAt edges last).ordinate span.upper - (edgeAt edges first).ordinate span.upper
  have leftNonnegative : 0 ≤ left := Arithmetic.sub_nonneg_direct ordered.1
  have rightNonnegative : 0 ≤ right := Arithmetic.sub_nonneg_direct ordered.2.1
  have width : 0 < span.upper - span.lower := Arithmetic.sub_pos_direct span.ordered
  let time := (x - span.lower) / (span.upper - span.lower)
  have timePositive : 0 < time := Field.div_pos_direct (Arithmetic.sub_pos_direct low) width
  have timeLess : time < 1 := (Field.div_lt_iff_pos width).mpr (by
    rewrite [one_mul]
    exact Arithmetic.sub_lt_sub_right_direct high span.lower)
  have complement : 0 < 1 - time := Arithmetic.sub_pos_direct timeLess
  have middlePositive := Arithmetic.sub_pos_direct ordered.2.2
  rewrite [ordinate_difference _ _ span (midpoint span)] at middlePositive
  have onePositive : 0 < left ∨ 0 < right := by
    by_cases leftZero : left = 0
    · refine Or.inr ⟨rightNonnegative, fun reverse => ?_⟩
      have rightZero := Basic.le_antisymm right 0 reverse rightNonnegative
      change 0 < (1 - _) * left + _ * right at middlePositive
      rewrite [leftZero, rightZero, mul_zero, mul_zero, zero_add] at middlePositive
      exact lt_irrefl _ middlePositive
    · exact Or.inl ⟨leftNonnegative, fun reverse => leftZero (Basic.le_antisymm left 0 reverse leftNonnegative)⟩
  have productLeft := Arithmetic.mul_nonneg_direct complement.le leftNonnegative
  have productRight := Arithmetic.mul_nonneg_direct timePositive.le rightNonnegative
  apply Arithmetic.lt_of_sub_pos_direct
  rewrite [ordinate_difference _ _ span x]
  change 0 < (1 - time) * left + time * right
  rcases onePositive with leftPositive | rightPositive
  · exact (Arithmetic.mul_pos_direct complement leftPositive).trans_le
      ((show (1 - time) * left = (1 - time) * left + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl _) productRight))
  · exact (Arithmetic.mul_pos_direct timePositive rightPositive).trans_le
      ((show time * right = 0 + time * right by ring1).trans_le
        (Arithmetic.add_le_add_direct productLeft (Basic.le_refl _)))

/-- Pairing a crossing word alternates the rightward entry and leftward exit edges. -/
@[expose] def Oriented (edges : List Edge) : List (Fin edges.length) → Prop
  | [] => True
  | [_] => False
  | lower :: upper :: rest =>
      (edgeAt edges lower).start.x < (edgeAt edges lower).finish.x ∧
      (edgeAt edges upper).finish.x < (edgeAt edges upper).start.x ∧ Oriented edges rest

/-- Decide which crossing pairs bound positive occupancy of an oriented region. -/
instance orientedDecidable (edges : List Edge) : (word : List (Fin edges.length)) →
    Decidable (Oriented edges word)
  | [] => .isTrue True.intro
  | [_] => .isFalse (fun impossible => impossible)
  | _ :: _ :: rest =>
      let := orientedDecidable edges rest
      inferInstanceAs (Decidable (_ < _ ∧ _ < _ ∧ Oriented edges rest))

set_option genInjectivity false in
/-- A filled band between two actual directed crossings of a proper interval.

Endpoint heights are allowed to agree. Its midpoint is strictly interior,
so a pinched band never collapses along its whole horizontal extent.
-/
structure Band (edges : List Edge) (span : Interval) where
  /-- The original rightward crossing along the lower edge. -/
  lower : Fin edges.length
  /-- The original leftward crossing along the upper edge. -/
  upper : Fin edges.length
  /-- The weak endpoint order and strict midpoint order of these two edges. -/
  ordered : Ordered edges span lower upper
  /-- The lower boundary is oriented from left to right. -/
  lowerDirection : (edgeAt edges lower).start.x < (edgeAt edges lower).finish.x
  /-- The upper boundary is oriented from right to left. -/
  upperDirection : (edgeAt edges upper).finish.x < (edgeAt edges upper).start.x

constructive_injectivity Band

namespace Band

/-- The closed physical band between the original affine boundaries. -/
@[expose] def Contains {edges : List Edge} {span : Interval} (band : Band edges span)
    (point : Point Rational) : Prop :=
  span.lower ≤ point.x ∧ point.x ≤ span.upper ∧
    (edgeAt edges band.lower).ordinate point.x ≤ point.y ∧ point.y ≤ (edgeAt edges band.upper).ordinate point.x

/-- Decide closed membership by the original rational affine ordinates. -/
instance {edges : List Edge} {span : Interval} (band : Band edges span) (point : Point Rational) :
    Decidable (band.Contains point) := by
  unfold Contains
  infer_instance

end Band

/-- Turn the exact checked crossing order into its original adjacent occupied pairs. -/
def pairBands (edges : List Edge) (span : Interval) :
    (word : List (Fin edges.length)) → word.Pairwise (Ordered edges span) →
      Oriented edges word → List (Band edges span)
  | [], _, _ => []
  | [_], _, impossible => False.elim impossible
  | lower :: upper :: rest, ordered, oriented =>
      let first := List.pairwise_cons.mp ordered
      ⟨lower, upper, first.1 upper List.mem_cons_self, oriented.1, oriented.2.1⟩ ::
        pairBands edges span rest (List.pairwise_cons.mp first.2).2 oriented.2.2

set_option genInjectivity false in
/-- A chamber keeps the exact midpoint crossing word and its occupied bands.

All comparisons use the original directed edge occurrences. An accepted
chamber has weak endpoint and strict midpoint order across the entire word.
-/
structure Chamber (edges : List Edge) (span : Interval) where
  /-- The retained sorted list of original edge occurrences. -/
  word : List (Fin edges.length)
  /-- The retained word is the original sort of its actual midpoint crossings. -/
  word_eq : word = crossings edges span
  /-- Endpoint and midpoint comparisons hold throughout the retained word. -/
  ordered : word.Pairwise (Ordered edges span)
  /-- The original crossing directions alternate entry and exit. -/
  oriented : Oriented edges word
  /-- The occupied band cache consumes the original paired crossings. -/
  bands : List (Band edges span)
  /-- The retained bands are exactly the prescribed occupied pairs. -/
  bands_eq : bands = pairBands edges span word ordered oriented

constructive_injectivity Chamber

set_option genInjectivity false in
/-- The finite exact chamber comparison, including its original failed word. -/
inductive Chamber.Preparation (edges : List Edge) (span : Interval) where
  /-- The checked original chamber. -/
  | ready (chamber : Chamber edges span)
  /-- The attempted original crossing word failed the full endpoint and midpoint checks. -/
  | order (word : List (Fin edges.length)) (same : word = crossings edges span)
      (violation : ¬ word.Pairwise (Ordered edges span))
  /-- The attempted original crossing word failed the oriented occupancy check. -/
  | orientation (word : List (Fin edges.length)) (same : word = crossings edges span)
      (ordered : word.Pairwise (Ordered edges span)) (violation : ¬ Oriented edges word)

constructive_injectivity Chamber.Preparation

/-- Scan the retained midpoint crossings once and check their order and alternating directions. -/
def Chamber.prepare (edges : List Edge) (span : Interval) : Chamber.Preparation edges span :=
  let word := crossings edges span
  if ordered : word.Pairwise (Ordered edges span) then
    if oriented : Oriented edges word then
      .ready ⟨word, rfl, ordered, oriented, pairBands edges span word ordered oriented, rfl⟩
    else .orientation word rfl ordered oriented
  else .order word rfl ordered

/-- The chamber result has retained a violated order or direction condition at its original word. -/
@[expose] def Chamber.Preparation.Rejected {edges : List Edge} {span : Interval} :
    Chamber.Preparation edges span → Prop
  | .ready _ => False
  | .order .. | .orientation .. => True

set_option genInjectivity false in
/-- A scan of the original retained horizontal intervals. -/
private inductive Scan (edges : List Edge) (spans : List Interval) where
  /-- The ordered chamber cache has one entry per original retained interval. -/
  | ready (chambers : List (Sigma (Chamber edges))) (retained : chambers.map Sigma.fst = spans)
  /-- An original interval has a retained failed comparison. -/
  | rejected (span : Interval) (member : span ∈ spans) (attempt : Chamber.Preparation edges span)
      (violation : attempt.Rejected)

constructive_injectivity Scan

/-- Construct the chamber cache from the unchanged interval partition. -/
private def scan (edges : List Edge) : (spans : List Interval) → Scan edges spans
  | [] => .ready [] rfl
  | span :: rest =>
      match Chamber.prepare edges span with
      | .ready chamber =>
          match scan edges rest with
          | .ready tail retained => .ready (⟨span, chamber⟩ :: tail) (congrArg (List.cons span) retained)
          | .rejected span member attempt violation =>
              .rejected span (List.Mem.tail _ member) attempt violation
      | .order word same violation =>
          .rejected span List.mem_cons_self (.order word same violation) True.intro
      | .orientation word same ordered violation =>
          .rejected span List.mem_cons_self (.orientation word same ordered violation) True.intro

set_option genInjectivity false in
/-- Checked vertical preparation of the original displayed directed loops.

The edge bank retains all original component and segment positions. The
axis partition has every vertex abscissa. Its original chambers retain
both the full crossing inventory and the occupied band cache.
-/
structure Prepared (loops : List (List (Point Rational))) where
  /-- The retained original directed edge bank. -/
  edges : List Edge
  /-- The bank enumerates the input loops in their original order. -/
  edges_eq : edges = Vertical.edges loops 0
  /-- Every original component has at least three displayed vertices. -/
  properComponents : ∀ index : Fin loops.length, 3 ≤ (loops[index.val]'index.isLt).length
  /-- Each original edge has distinct directed endpoints. -/
  nonconstant : ∀ index : Fin edges.length, (edgeAt edges index).start ≠ (edgeAt edges index).finish
  /-- The retained horizontal partition with all original event abscissae. -/
  axis : AxisPartition (Edge.bounds edges).1 (Edge.bounds edges).2 (Edge.cuts edges)
  /-- The checked chambers in actual original horizontal order. -/
  chambers : List (Sigma (Chamber edges))
  /-- The chamber cache projects to the actual original interval partition. -/
  chambers_eq : chambers.map Sigma.fst = axis.intervals

constructive_injectivity Prepared

/-- Each original edge's horizontal endpoints occur in the original event list. -/
private theorem Edge.endpoint_cuts (edges : List Edge) (index : Fin edges.length) :
    (edgeAt edges index).start.x ∈ Edge.cuts edges ∧ (edgeAt edges index).finish.x ∈ Edge.cuts edges := by
  have occurrence : edgeAt edges index ∈ edges := List.getElem_mem index.isLt
  exact ⟨Flatten.mem_flatMap.mpr ⟨_, occurrence, List.mem_cons_self⟩,
    Flatten.mem_flatMap.mpr ⟨_, occurrence, List.Mem.tail _ List.mem_cons_self⟩⟩

/-- Both endpoint cuts of each exact original edge are included in the retained chamber partition. -/
theorem Prepared.edge_cuts {loops : List (List (Point Rational))} (saved : Prepared loops)
    (index : Fin saved.edges.length) :
    (edgeAt saved.edges index).start.x ∈ saved.axis.coordinates ∧
      (edgeAt saved.edges index).finish.x ∈ saved.axis.coordinates := by
  have events := Edge.endpoint_cuts saved.edges index
  exact ⟨saved.axis.cut_mem events.1 (Edge.cut_in_bounds saved.edges events.1),
    saved.axis.cut_mem events.2 (Edge.cut_in_bounds saved.edges events.2)⟩

/-- Two points in an open chamber have the same strict comparison with any event abscissa. -/
private theorem compare_at_event {span : Interval} {event first last : Rational}
    (outside : event ≤ span.lower ∨ span.upper ≤ event)
    (firstInside : span.lower < first ∧ first < span.upper)
    (lastInside : span.lower < last ∧ last < span.upper) :
    (event < first ↔ event < last) ∧ (first < event ↔ last < event) := by
  rcases outside with before | after
  · exact ⟨⟨fun _ => before.trans_lt lastInside.1, fun _ => before.trans_lt firstInside.1⟩,
      ⟨fun h => (lt_irrefl _ (h.trans_le (before.trans firstInside.1.le))).elim,
        fun h => (lt_irrefl _ (h.trans_le (before.trans lastInside.1.le))).elim⟩⟩
  · exact ⟨⟨fun h => (lt_irrefl _ (h.trans_le (firstInside.2.le.trans after))).elim,
      fun h => (lt_irrefl _ (h.trans_le (lastInside.2.le.trans after))).elim⟩,
      ⟨fun _ => lastInside.2.trans_le after, fun _ => firstInside.2.trans_le after⟩⟩

/-- The midpoint inventory contains exactly the original edges that cross any open chamber fibre. -/
theorem Prepared.chamber_crosses {loops : List (List (Point Rational))} (saved : Prepared loops)
    {span : Interval} (intervalMember : span ∈ saved.axis.intervals) (index : Fin saved.edges.length)
    {x : Rational} (inside : span.lower < x ∧ x < span.upper) :
    index ∈ crossings saved.edges span ↔ (edgeAt saved.edges index).Crosses x := by
  let edge := edgeAt saved.edges index
  have cuts := Edge.endpoint_cuts saved.edges index
  have first := compare_at_event (saved.axis.cut_outside intervalMember cuts.1)
    (midpoint_bounds span) inside
  have last := compare_at_event (saved.axis.cut_outside intervalMember cuts.2)
    (midpoint_bounds span) inside
  apply (mem_crossings saved.edges span index).trans
  change (min edge.start.x edge.finish.x < midpoint span ∧ midpoint span < max edge.start.x edge.finish.x) ↔
    (min edge.start.x edge.finish.x < x ∧ x < max edge.start.x edge.finish.x)
  rcases Basic.le_total edge.start.x edge.finish.x with forward | backward
  · rewrite [Basic.min_eq_left forward, Basic.max_eq_right forward]
    exact ⟨fun ⟨low, high⟩ => ⟨first.1.mp low, last.2.mp high⟩,
      fun ⟨low, high⟩ => ⟨first.1.mpr low, last.2.mpr high⟩⟩
  · rewrite [Basic.min_eq_right backward, Basic.max_eq_left backward]
    exact ⟨fun ⟨low, high⟩ => ⟨last.1.mp low, first.2.mp high⟩,
      fun ⟨low, high⟩ => ⟨last.1.mpr low, first.2.mpr high⟩⟩

/-- Signed contribution of an original crossing strictly below a query point. -/
private def crossingContribution (edge : Edge) (point : Point Rational) : Int :=
  if edge.ordinate point.x < point.y then
    if edge.start.x < edge.finish.x then 1 else -1
  else 0

/-- Fold signed contributions in the displayed original edge occurrence order. -/
private def crossingSum (edges : List Edge) (point : Point Rational) : List (Fin edges.length) → Int
  | [] => 0
  | edge :: remaining => crossingContribution (edgeAt edges edge) point + crossingSum edges point remaining

/-- The exact signed vertical-ray count evaluated directly on the original directed boundary edges.

The ray uses strict ordinate comparison. At an abscissa distinct from
all original vertex events it includes the upper boundaries of occupied
bands and excludes their lower boundaries.
-/
def signedWinding (edges : List Edge) (point : Point Rational) : Int :=
  crossingSum edges point (crossingWord edges point.x)

/-- The signed fold is unchanged by a permutation of the original edge occurrences. -/
private theorem crossingSum_perm (edges : List Edge) (point : Point Rational)
    {first last : List (Fin edges.length)} (perm : List.Perm first last) :
    crossingSum edges point first = crossingSum edges point last := by
  induction perm with
  | nil => rfl
  | cons head _ retained => exact congrArg (crossingContribution (edgeAt edges head) point + ·) retained
  | swap first last tail =>
      let a := crossingContribution (edgeAt edges first) point
      let b := crossingContribution (edgeAt edges last) point
      let remaining := crossingSum edges point tail
      change b + (a + remaining) = a + (b + remaining)
      rewrite [← Purelib.Data.Int.Arithmetic.add_assoc b a remaining, Purelib.Data.Int.Arithmetic.add_comm b a]
      exact Purelib.Data.Int.Arithmetic.add_assoc _ _ _
  | trans _ _ first last => exact first.trans last

/-- A finite word entirely at or above the query has signed count zero. -/
private theorem crossingSum_zero (edges : List Edge) (point : Point Rational) :
    ∀ (word : List (Fin edges.length)),
      (∀ edge ∈ word, point.y ≤ (edgeAt edges edge).ordinate point.x) → crossingSum edges point word = 0
  | [], _ => rfl
  | head :: rest, above => by
      change crossingContribution (edgeAt edges head) point + crossingSum edges point rest = 0
      have tail := crossingSum_zero edges point rest (fun edge member => above edge (List.Mem.tail head member))
      rewrite [crossingContribution, ite_eq_right (not_lt_of_ge (above head List.mem_cons_self)), tail]
      rfl

/-- A generated band retains its actual lower occurrence from the original ordered crossing word. -/
private theorem pairBands_lower (edges : List Edge) (span : Interval) :
    ∀ (word : List (Fin edges.length)) (ordered : word.Pairwise (Ordered edges span))
      (oriented : Oriented edges word) (band : Band edges span),
      band ∈ pairBands edges span word ordered oriented → band.lower ∈ word
  | [], _, _, _, member => by nomatch member
  | [_], _, impossible, _, _ => False.elim impossible
  | lower :: upper :: rest, ordered, oriented, band, member => by
      rcases Membership.mem_cons.mp member with rfl | member
      · exact List.mem_cons_self
      · exact List.Mem.tail lower (List.Mem.tail upper (pairBands_lower edges span rest _ _ band member))

/-- A strictly increasing crossing word with consecutive oriented pairs reads one precisely on the occupied bands. -/
private theorem crossingSum_pairs (edges : List Edge) (span : Interval) (point : Point Rational)
    (within : span.lower < point.x ∧ point.x < span.upper) :
    ∀ (word : List (Fin edges.length)) (ordered : word.Pairwise (Ordered edges span))
      (oriented : Oriented edges word),
      crossingSum edges point word = 1 ↔ ∃ band ∈ pairBands edges span word ordered oriented,
        (edgeAt edges band.lower).ordinate point.x < point.y ∧ point.y ≤ (edgeAt edges band.upper).ordinate point.x
  | [], _, _ => ⟨fun impossible => (show (0 : Int) ≠ 1 by decide) impossible |>.elim,
      fun ⟨_, absent, _⟩ => by nomatch absent⟩
  | [_], _, impossible => False.elim impossible
  | lower :: upper :: rest, ordered, oriented => by
      let orderedLower := List.pairwise_cons.mp ordered
      let orderedUpper := List.pairwise_cons.mp orderedLower.2
      let low := (edgeAt edges lower).ordinate point.x
      let high := (edgeAt edges upper).ordinate point.x
      let band : Band edges span := ⟨lower, upper, orderedLower.1 upper List.mem_cons_self, oriented.1, oriented.2.1⟩
      let tail := pairBands edges span rest orderedUpper.2 oriented.2.2
      have pairHeight : low < high := band.ordered.strictAt within.1 within.2
      have restHigher (edge : Fin edges.length) (member : edge ∈ rest) :
          high < (edgeAt edges edge).ordinate point.x :=
        (orderedUpper.1 edge member).strictAt within.1 within.2
      have region : pairBands edges span (lower :: upper :: rest) ordered oriented = band :: tail := rfl
      rewrite [region]
      change crossingContribution (edgeAt edges lower) point +
        (crossingContribution (edgeAt edges upper) point + crossingSum edges point rest) = 1 ↔ _
      have rightward : (edgeAt edges lower).start.x < (edgeAt edges lower).finish.x := oriented.1
      have leftward : ¬ (edgeAt edges upper).start.x < (edgeAt edges upper).finish.x :=
        fun comparison => oriented.2.1.not_ge comparison.le
      by_cases belowTop : point.y ≤ high
      · have restAbove (edge : Fin edges.length) (member : edge ∈ rest) :=
          belowTop.trans (restHigher edge member).le
        have tailZero := crossingSum_zero edges point rest restAbove
        have noTail (candidate : Band edges span) (member : candidate ∈ tail) :
            ¬ (edgeAt edges candidate.lower).ordinate point.x < point.y :=
          not_lt_of_ge (restAbove candidate.lower (pairBands_lower edges span rest _ _ candidate member))
        change point.y ≤ (edgeAt edges upper).ordinate point.x at belowTop
        rewrite [crossingContribution, crossingContribution, ite_eq_right (not_lt_of_ge belowTop), tailZero]
        by_cases aboveBottom : (edgeAt edges lower).ordinate point.x < point.y
        · rewrite [ite_eq_left aboveBottom, ite_eq_left rightward]
          exact ⟨fun _ => ⟨band, List.mem_cons_self, aboveBottom, belowTop⟩, fun _ => rfl⟩
        · rewrite [ite_eq_right aboveBottom]
          constructor
          · intro impossible
            exact ((show (0 : Int) ≠ 1 by decide) impossible).elim
          · rintro ⟨candidate, member, active⟩
            rcases Membership.mem_cons.mp member with rfl | inTail
            · exact (aboveBottom active.1).elim
            · exact (noTail candidate inTail active.1).elim
      · have aboveTop : high < point.y := lt_of_not_ge belowTop
        have aboveBottom : low < point.y := pairHeight.trans aboveTop
        change (edgeAt edges upper).ordinate point.x < point.y at aboveTop
        change (edgeAt edges lower).ordinate point.x < point.y at aboveBottom
        rewrite [crossingContribution, crossingContribution, ite_eq_left aboveBottom, ite_eq_left rightward,
          ite_eq_left aboveTop, ite_eq_right leftward]
        have cancel : (1 : Int) + (-1 + crossingSum edges point rest) = crossingSum edges point rest := by
          rewrite [← Purelib.Data.Int.Arithmetic.add_assoc, show (1 : Int) + (-1) = 0 by decide]
          exact Int.zero_add _
        rewrite [cancel]
        have remaining := crossingSum_pairs edges span point within rest orderedUpper.2 oriented.2.2
        constructor
        · intro nonzero
          obtain ⟨candidate, member, active⟩ := remaining.mp nonzero
          exact ⟨candidate, List.Mem.tail band member, active⟩
        · rintro ⟨candidate, member, active⟩
          rcases Membership.mem_cons.mp member with rfl | inTail
          · exact (belowTop active.2).elim
          · exact remaining.mpr ⟨candidate, inTail, active⟩

/-- The signed original directed boundary ray independently recovers every open-chamber occupied band.

The point's abscissa must lie strictly inside the retained interval.
Its ordinate uses the signed ray convention of strict crossing below
the point, so the band has a strict lower and a weak upper bound.
-/
theorem Prepared.winding_chamber {loops : List (List (Point Rational))} (saved : Prepared loops)
    {span : Interval} (intervalMember : span ∈ saved.axis.intervals) (chamber : Chamber saved.edges span)
    (point : Point Rational) (within : span.lower < point.x ∧ point.x < span.upper) :
    signedWinding saved.edges point = 1 ↔ ∃ band ∈ chamber.bands,
      (edgeAt saved.edges band.lower).ordinate point.x < point.y ∧
        point.y ≤ (edgeAt saved.edges band.upper).ordinate point.x := by
  let before := fun index : Fin saved.edges.length => decide ((edgeAt saved.edges index).Crosses (midpoint span))
  let after := fun index : Fin saved.edges.length => decide ((edgeAt saved.edges index).Crosses point.x)
  have testEq (index : Fin saved.edges.length) : before index = after index := by
    have atMidpoint := mem_crossings saved.edges span index
    have actual := saved.chamber_crosses intervalMember index within
    have same := atMidpoint.symm.trans actual
    by_cases crosses : (edgeAt saved.edges index).Crosses (midpoint span)
    · exact (decide_eq_true crosses).trans (decide_eq_true (same.mp crosses)).symm
    · exact (decide_eq_false crosses).trans (decide_eq_false (fun active => crosses (same.mpr active))).symm
  have words : crossingWord saved.edges (midpoint span) = crossingWord saved.edges point.x :=
    Filter.filter_congr before after testEq _
  have sorted : List.Perm chamber.word (crossingWord saved.edges (midpoint span)) := by
    rewrite [chamber.word_eq]
    exact sortCrossings_perm _ _
  have values := crossingSum_perm saved.edges point sorted
  rewrite [words] at values
  change crossingSum saved.edges point chamber.word = signedWinding saved.edges point at values
  rewrite [← values, chamber.bands_eq]
  exact crossingSum_pairs saved.edges span point within chamber.word chamber.ordered chamber.oriented

/-- Membership in the closure of occupied chamber bands, including their limit heights at the event abscissae. -/
@[expose] def Prepared.Contains {loops : List (List (Point Rational))} (saved : Prepared loops)
    (point : Point Rational) : Prop :=
  ∃ chamber ∈ saved.chambers, ∃ band ∈ chamber.2.bands, band.Contains point

set_option genInjectivity false in
/-- The exact polygon sweep retains a successful cache or the witnessed first failed condition. -/
inductive Preparation (loops : List (List (Point Rational))) where
  /-- All original source and horizontal chamber checks succeeded. -/
  | ready (saved : Prepared loops)
  /-- A bounded original component has too few vertices. -/
  | shortLoop (component : Fin loops.length) (violation : ¬ 3 ≤ (loops[component.val]'component.isLt).length)
  /-- A bounded original directed segment has equal endpoints. -/
  | constantEdge (index : Fin (edges loops 0).length)
      (violation : (edgeAt (edges loops 0) index).start = (edgeAt (edges loops 0) index).finish)
  /-- The original vertices have no positive horizontal span. -/
  | horizontal (violation : ¬ (Edge.bounds (edges loops 0)).1 < (Edge.bounds (edges loops 0)).2)
  /-- An original retained chamber has a comparison failure. -/
  | chamber (source : List Edge) (same : source = edges loops 0)
      (axis : AxisPartition (Edge.bounds source).1 (Edge.bounds source).2 (Edge.cuts source))
      (span : Interval) (member : span ∈ axis.intervals) (attempt : Chamber.Preparation source span)
      (violation : attempt.Rejected)

constructive_injectivity Preparation

/-- Build and check the finite vertical chambers from the exact original loop vertices. -/
def prepare (loops : List (List (Point Rational))) : Preparation loops :=
  match Purelib.Data.Fin.Check.check (fun index : Fin loops.length => 3 ≤ (loops[index.val]'index.isLt).length) with
  | .invalid index violation => .shortLoop index violation
  | .valid components =>
    let source := edges loops 0
    match Purelib.Data.Fin.Check.check (fun index : Fin source.length =>
        (edgeAt source index).start ≠ (edgeAt source index).finish) with
    | .invalid index violation =>
        .constantEdge index
          (if same : (edgeAt source index).start = (edgeAt source index).finish then same
           else False.elim (violation same))
    | .valid nonconstant =>
      let bound := Edge.bounds source
      if proper : bound.1 < bound.2 then
        let axis := AxisPartition.build bound.1 bound.2 proper (Edge.cuts source)
        match scan source axis.intervals with
        | .ready chambers retained => .ready ⟨source, rfl, components, nonconstant, axis, chambers, retained⟩
        | .rejected span member attempt violation =>
            .chamber source rfl axis span member attempt violation
      else .horizontal proper

end Purelib.Geometry.Rational.Polygon.Vertical

end
