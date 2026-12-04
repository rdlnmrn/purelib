module
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Geometry.Rational.Plane.Turn.Direction.Carry

import Purelib.Geometry.Rational.Plane.Turn.Lifted
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Correction
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Parameter
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Reverse

/-!
# Finite sums of actual signed lifted turns

The retained positive parameter supplies the empty sum. Each actual entry is
read once and composed with the retained tail. Ordered concatenation,
permutation, signed reversal and finite interchange preserve both direction
and integer winding through the original proved lifted group laws.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Lifted

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List
open Purelib.Algebra.Quadratic (Pair)

universe u v

variable {parameter : Rational} {Item : Type u} {Source : Type v}

/-- Compose a finite ordered list of actual retained turns in one original positive parameter. -/
@[expose] def sum (positive : 0 < parameter) (value : Item → Lifted parameter) : List Item → Lifted parameter
  | [] => zero positive
  | head :: tail => compose (value head) (sum positive value tail)

/-- The empty finite sum retains the included initial ray and zero signed winding. -/
theorem sum_nil (positive : 0 < parameter) (value : Item → Lifted parameter) : sum positive value [] = zero positive :=
  rfl

/-- A singleton sum reads its same actual original turn. -/
theorem sum_singleton (positive : 0 < parameter) (value : Item → Lifted parameter) (entry : Item) :
    sum positive value [entry] = value entry := compose_zero positive (value entry)

/-- Pointwise agreement on the original finite entries preserves the actual signed lifted sum. -/
theorem sum_congr (positive : 0 < parameter) (values : List Item) (left right : Item → Lifted parameter)
    (same : ∀ entry ∈ values, left entry = right entry) : sum positive left values = sum positive right values := by
  induction values with
  | nil => rfl
  | cons head tail retained =>
      exact congrArg₂ compose (same head (List.Mem.head tail))
        (retained (fun entry member => same entry (List.Mem.tail head member)))

/-- Equal original parameter indices and pointwise heterogeneous readings preserve the same complete ordered sum.

Only members of the supplied finite word require readings. Equality
elimination and the original scalar congruence retain every supplied turn,
its complete winding and the same list order without constructing scans.
-/
theorem sum_heq {source target : Rational} (sameParameter : source = target)
    (sourcePositive : 0 < source) (targetPositive : 0 < target) (items : List Item)
    (actual : Item → Lifted target) (retained : Item → Lifted source)
    (same : ∀ item ∈ items, HEq (actual item) (retained item)) :
    HEq (sum targetPositive actual items) (sum sourcePositive retained items) := by
  cases sameParameter
  exact heq_of_eq (sum_congr targetPositive items actual retained
    (fun item member => eq_of_heq (same item member)))

/-- Concatenating the same ordered original lists composes their actual signed lifted sums. -/
theorem sum_append (positive : 0 < parameter) (value : Item → Lifted parameter) (left right : List Item) :
    sum positive value (left ++ right) = compose (sum positive value left) (sum positive value right) := by
  induction left with
  | nil => exact (zero_compose positive _).symm
  | cons head tail retained =>
      change compose (value head) (sum positive value (tail ++ right)) = _
      rewrite [retained]
      exact (compose_assoc _ _ _).symm

/-- Reversing the original finite occurrence order preserves its same signed lifted sum. -/
theorem sum_reverse (positive : 0 < parameter) (value : Item → Lifted parameter) (values : List Item) :
    sum positive value values.reverse = sum positive value values := by
  induction values with
  | nil => rfl
  | cons head tail retained =>
    rewrite [Purelib.Data.List.Reverse.reverse_cons, sum_append, sum_singleton, retained]
    exact compose_comm _ _

/-- A retained finite occurrence permutation preserves the same original signed lifted sum. -/
theorem sum_permutation (positive : 0 < parameter) (value : Item → Lifted parameter)
    {left right : List Item} (ordering : List.Perm left right) :
    sum positive value left = sum positive value right := by
  induction ordering with
  | nil => rfl
  | cons head _ retained => exact congrArg (compose (value head)) retained
  | swap first second tail =>
      change compose (value second) (compose (value first) (sum positive value tail)) =
        compose (value first) (compose (value second) (sum positive value tail))
      rewrite [← compose_assoc, compose_comm (value second) (value first), compose_assoc]
      rfl
  | trans _ _ first last => exact first.trans last

/-- Reading mapped original entries gives the same actual finite sum as composing the two retained readings. -/
theorem sum_map (positive : 0 < parameter) (value : Item → Lifted parameter) (entry : Source → Item)
    (values : List Source) : sum positive value (values.map entry) = sum positive (fun source => value (entry source))
      values := by
  induction values with
  | nil => rfl
  | cons head tail retained => exact congrArg (compose (value (entry head))) retained

/-- Reading every bounded entry of the same original list preserves its complete ordered lifted sum.

The actual list supplies every entry and its index bound. Original finite
materialization and mapped-sum readback identify that same word without
constructing replacement turns or assuming a total displacement.
-/
theorem sum_getElem (positive : 0 < parameter) (value : Item → Lifted parameter) (values : List Item) :
    sum positive (fun index : Fin values.length => value (values[index.val]'index.isLt))
      (List.ofFn (fun index : Fin values.length => index)) = sum positive value values := by
  have original : (List.ofFn (fun index : Fin values.length => index)).map
      (fun index => values[index.val]'index.isLt) = values :=
    (OfFn.Basic.map_ofFn (function := fun index : Fin values.length => index)
      (transform := fun index => values[index.val]'index.isLt)).trans (OfFn.Basic.ofFn_getElem values)
  exact (sum_map positive value (fun index => values[index.val]'index.isLt)
    (List.ofFn (fun index : Fin values.length => index))).symm.trans
      (congrArg (sum positive value) original)

/-- Signed reversal distributes over the finite original ordered sum. -/
theorem inverse_sum (positive : 0 < parameter) (value : Item → Lifted parameter) (values : List Item) :
    (sum positive value values).inverse = sum positive (fun entry => (value entry).inverse) values := by
  induction values with
  | nil => exact inverse_zero positive
  | cons head tail retained =>
      change (compose (value head) (sum positive value tail)).inverse = _
      rewrite [inverse_compose_eq, retained]
      rfl

/-- Pointwise composition interchanges with the same original finite signed lifted sum. -/
theorem sum_compose (positive : 0 < parameter) (left right : Item → Lifted parameter) (values : List Item) :
    sum positive (fun entry => compose (left entry) (right entry)) values =
      compose (sum positive left values) (sum positive right values) := by
  induction values with
  | nil => exact (zero_compose positive _).symm
  | cons head tail retained =>
      change compose (compose (left head) (right head))
        (sum positive (fun entry => compose (left entry) (right entry)) tail) = _
      rewrite [retained]
      exact compose_interchange _ _ _ _

/-- Consecutive inverse boundary terms telescope to both genuine open endpoints.

Both finite turn banks retain their original order and may have nonzero
full winding. Each actual adjacent boundary is the inverse of the previous
one. The derived open fold keeps its first and last terms; no cyclic
closure or desired total displacement is assumed.
-/
theorem sum_open_inverse (positive : 0 < parameter) {count : Nat}
    (first last : Fin (count + 1) → Lifted parameter)
    (joined : ∀ index : Fin count, first index.succ = (last index.castSucc).inverse) :
    compose (sum positive id (List.ofFn first)) (sum positive id (List.ofFn last)) =
      compose (first 0) (last (Fin.last count)) := by
  induction count with
  | zero =>
    change compose (compose (first 0) (zero positive)) (compose (last 0) (zero positive)) = _
    rewrite [compose_zero, compose_zero]
    rfl
  | succ count retained =>
    have tail := retained (fun index => first index.succ) (fun index => last index.succ)
      (fun index => joined index.succ)
    have firstRow : List.ofFn first = first 0 ::
        List.ofFn (fun index : Fin (count + 1) => first index.succ) := OfFn.Basic.ofFn_succ
    have lastRow : List.ofFn last = last 0 ::
        List.ofFn (fun index : Fin (count + 1) => last index.succ) := OfFn.Basic.ofFn_succ
    rewrite [firstRow, lastRow]
    change compose (compose (first 0) (sum positive id (List.ofFn (fun index => first index.succ))))
      (compose (last 0) (sum positive id (List.ofFn (fun index => last index.succ)))) = _
    apply (compose_interchange _ _ _ _).trans
    rewrite [tail]
    have paired : first (1 : Fin (count + 2)) = (last (0 : Fin (count + 2))).inverse := joined 0
    change compose (compose (first 0) (last 0))
      (compose (first 1) (last (Fin.last (count + 1)))) = _
    rewrite [paired, compose_assoc, ← compose_assoc (last 0) (last 0).inverse,
      compose_inverse, zero_compose]
    rfl

/-- Positive parameter transport commutes with the same original ordered finite lifted sum. -/
theorem transport_sum {source target : Rational} (change : Pair.ParameterMap Rational source target)
    (factorPositive : 0 < change.factor) (sourcePositive : 0 < source) (targetPositive : 0 < target)
    (reading : Item → Lifted source) (values : List Item) :
    transport change factorPositive targetPositive (sum sourcePositive reading values) =
      sum targetPositive (fun entry => transport change factorPositive targetPositive (reading entry)) values := by
  induction values with
  | nil => exact transport_zero change factorPositive sourcePositive targetPositive
  | cons head tail retained =>
      dsimp only [sum]
      rewrite [transport_compose, retained]
      rfl

/-- Repeating one retained actual turn over a finite list gives its original natural multiple. -/
theorem sum_constant (turn : Lifted parameter) (values : List Item) :
    sum turn.positive (fun _ => turn) values = naturalMultiple turn values.length := by
  induction values with
  | nil => rfl
  | cons head tail retained =>
      change compose turn (sum turn.positive (fun _ : Item => turn) tail) =
        compose (naturalMultiple turn tail.length) turn
      rewrite [retained]
      exact compose_comm _ _

/-- Flattening the actual original finite fibers gives the same sum of their retained local sums. -/
theorem sum_flatMap (positive : 0 < parameter) (value : Item → Lifted parameter) (fiber : Source → List Item)
    (values : List Source) :
    sum positive value (values.flatMap fiber) = sum positive (fun source => sum positive value (fiber source)) values :=
  by
    induction values with
    | nil => rfl
    | cons head tail retained =>
        change sum positive value (fiber head ++ tail.flatMap fiber) = _
        rewrite [sum_append, retained]
        rfl

/-- A finite list of zero lifted turns has zero original signed sum. -/
theorem sum_zero (positive : 0 < parameter) (values : List Item) :
    sum positive (fun _ : Item => zero positive) values = zero positive := by
  induction values with
  | nil => rfl
  | cons head tail retained =>
      change compose (zero positive) (sum positive (fun _ : Item => zero positive) tail) = _
      rewrite [retained]
      exact zero_compose positive _

/-- Flattening retained original words composes the signed sums of those same words. -/
theorem sum_flatten (positive : 0 < parameter) (value : Item → Lifted parameter) (words : List (List Item)) :
    sum positive value words.flatten = sum positive (fun word => sum positive value word) words := by
  induction words with
  | nil => rfl
  | cons head tail retained =>
      change sum positive value (head ++ tail.flatten) = _
      rewrite [sum_append, retained]
      rfl

/-- An occurrence permutation retains every internal pair's complete signed contribution beside the boundary sum.

Both members of every pair remain original occurrences, including repeated
entries. Their composed lifts are retained without assuming cancellation;
in particular, a nonzero integer winding survives even when its direction
is the included initial ray.
-/
theorem sum_sewn (positive : 0 < parameter) (value : Item → Lifted parameter)
    (whole boundary : List Item) (pairs : List (Item × Item))
    (ordering : List.Perm whole (boundary ++ pairs.flatMap (fun pair => [pair.1, pair.2]))) :
    sum positive value whole = compose (sum positive value boundary)
      (sum positive (fun pair => compose (value pair.1) (value pair.2)) pairs) := by
  have paired := sum_flatMap positive value (fun pair : Item × Item => [pair.1, pair.2]) pairs
  have readings := sum_congr positive pairs (fun pair => sum positive value [pair.1, pair.2])
    (fun pair => compose (value pair.1) (value pair.2)) (by
      intro pair _member
      exact congrArg (compose (value pair.1)) (sum_singleton positive value pair.2))
  exact (sum_permutation positive value ordering).trans
    ((sum_append positive value boundary _).trans
      (congrArg (compose (sum positive value boundary)) (paired.trans readings)))

/-- An actual occurrence permutation removes only supplied opposite pairs from the original signed sum.

Both entries of each pair remain original occurrences. The local inverse
law is proved separately for those entries; no equality of the outer sums
or total winding is accepted as an input.
-/
theorem sum_sewn_eq (positive : 0 < parameter) (value : Item → Lifted parameter)
    (whole boundary : List Item) (pairs : List (Item × Item))
    (ordering : List.Perm whole (boundary ++ pairs.flatMap (fun pair => [pair.1, pair.2])))
    (opposite : ∀ pair ∈ pairs, compose (value pair.1) (value pair.2) = zero positive) :
    sum positive value whole = sum positive value boundary := by
  have paired := sum_congr positive pairs (fun pair => compose (value pair.1) (value pair.2))
    (fun _ => zero positive) opposite
  exact (sum_sewn positive value whole boundary pairs ordering).trans
    ((congrArg (compose (sum positive value boundary)) (paired.trans (sum_zero positive pairs))).trans
      (compose_zero positive _))

/-- A genuine finite endpoint-occurrence permutation cancels the corresponding signed lifted displacements.

Every pair retains its two original endpoint indices. The permutation
identifies their complete occurrence inventories, including repetitions;
no equality of the total displacement or integer winding is supplied.
-/
theorem sum_displacements_eq_zero (positive : 0 < parameter) (value : Item → Lifted parameter)
    (pairs : List (Item × Item)) (ordering : List.Perm (pairs.map Prod.fst) (pairs.map Prod.snd)) :
    sum positive (fun pair => compose (value pair.1) (value pair.2).inverse) pairs = zero positive := by
  rewrite [sum_compose, ← inverse_sum]
  have source := sum_map positive value Prod.fst pairs
  have target := sum_map positive value Prod.snd pairs
  have same := source.symm.trans ((sum_permutation positive value ordering).trans target)
  rewrite [same]
  exact compose_inverse _

/-- An original initial integer turn combines with the same ordered integer-turn occurrence fold. -/
private theorem sum_integerTurns_acc (positive : 0 < parameter) (value : Item → Int) :
    ∀ (items : List Item) (initial : Int),
      compose (integerTurns positive initial) (sum positive (fun item => integerTurns positive (value item)) items) =
        integerTurns positive ((items.map value).foldl Int.add initial)
  | [], initial => compose_zero positive _
  | item :: items, initial => by
      change compose (integerTurns positive initial)
        (compose (integerTurns positive (value item))
          (sum positive (fun item => integerTurns positive (value item)) items)) = _
      rewrite [← compose_assoc, integerTurns_compose]
      exact sum_integerTurns_acc positive value items (initial + value item)

/-- The signed sum of original integer-turn occurrences reads their actual ordered integer fold.

The same list preserves every occurrence and repetition. The fold updates
its retained integer accumulator in source order; no proposed total count
or winding equality is supplied.
-/
theorem sum_integerTurns (positive : 0 < parameter) (value : Item → Int) (items : List Item) :
    sum positive (fun item => integerTurns positive (value item)) items =
      integerTurns positive ((items.map value).foldl Int.add 0) :=
  (zero_compose positive _).symm.trans (sum_integerTurns_acc positive value items 0)

/-- Actual original correction certificates derive the complete finite signed correction telescope.

Each retained correction supplies its genuine source, target and soundness
law. Pointwise composition and the original integer-turn group law derive
the aggregate relation with the same ordered correction-value fold; no
candidate integer, equality of totals or exponential identity is an input.
-/
theorem sum_corrections (positive : 0 < parameter) (source target : Item → Lifted parameter)
    (corrections : ∀ item, Correction (source item) (target item)) (items : List Item) :
    sum positive target items = compose (sum positive source items)
      (integerTurns positive ((items.map (fun item => (corrections item).value)).foldl Int.add 0)) := by
  have each := sum_congr positive items target
    (fun item => compose (source item) (integerTurns positive (corrections item).value))
    (fun item _ => (corrections item).sound.symm)
  exact each.trans ((sum_compose positive source (fun item => integerTurns positive (corrections item).value)
    items).trans (congrArg (compose (sum positive source items))
      (sum_integerTurns positive (fun item => (corrections item).value) items)))

/-- Three half-turn complements compose to a full turn when the original turns compose to a half turn.

The supplied signed lifts keep the same positive parameter. The original
composition and inverse laws determine the complete winding, including
all three retained complements; projected directions alone are insufficient.
-/
theorem three_complements {parameter : Rational} (positive : 0 < parameter)
    (first middle last : Lifted parameter)
    (total : compose (compose first middle) last = halfTurn positive) :
    compose (compose (halfTurn positive) first.inverse)
      (compose (compose (halfTurn positive) middle.inverse)
        (compose (halfTurn positive) last.inverse)) = fullTurn positive := by
  rewrite [← compose_assoc]
  rewrite [compose_interchange (halfTurn positive) first.inverse
    (halfTurn positive) middle.inverse]
  rewrite [compose_interchange
    (compose (halfTurn positive) (halfTurn positive))
    (compose first.inverse middle.inverse) (halfTurn positive) last.inverse]
  rewrite [← inverse_compose_eq, ← inverse_compose_eq, total,
    compose_assoc, compose_inverse, compose_zero, halfTurn_compose]
  rfl

end Purelib.Geometry.Rational.Plane.Turn.Lifted

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Lifted

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List

/-- The original successor occurrence permutation cancels both endpoint corrections in the actual cut-count word.

Every original initial and terminal direction remains an operand. Genuine
terminal-to-successor-initial incidence and the original finite occurrence
permutation identify the two endpoint-indicator sums. Proper orientation
then equates the complete integer-turn branch fold to the half-open cut
membership fold, without supplying a total count or full-star conclusion.
-/
theorem sum_branchCarry_cut {parameter : Rational} {Item : Type*} (positive : 0 < parameter)
    (initial terminal : Item → Direction parameter) (next : Item → Item) (items : List Item)
    (ordering : List.Perm (items.map next) items)
    (joined : ∀ item ∈ items, terminal item = initial (next item))
    (proper : ∀ item ∈ items, 0 < Direction.cross (initial item) (terminal item)) :
    sum positive (fun item => integerTurns positive (Direction.branchCarry (initial item) (terminal item))) items =
      sum positive (fun item => integerTurns positive
        (if 0 ≤ Direction.cross (initial item) Direction.one ∧
          0 < Direction.cross Direction.one (terminal item) then 1 else 0)) items := by
  let before := fun item => integerTurns positive (if Direction.Before Direction.one (initial item) then 0 else 1)
  let after := fun item => integerTurns positive (if Direction.Before Direction.one (terminal item) then 0 else 1)
  let carry := fun item => integerTurns positive (Direction.branchCarry (initial item) (terminal item))
  let member := fun item => integerTurns positive
    (if 0 ≤ Direction.cross (initial item) Direction.one ∧
      0 < Direction.cross Direction.one (terminal item) then 1 else 0)
  have balance (a b c d : Int) (same : a + b - c = d) : a + b = d + c := by omega0
  have each (item : Item) (inside : item ∈ items) :
      compose (carry item) (before item) = compose (member item) (after item) := by
    have actual := balance _ _ _ _ (Direction.branchCarry_cut (initial item) (terminal item) (proper item inside))
    change compose (integerTurns positive _) (integerTurns positive _) =
      compose (integerTurns positive _) (integerTurns positive _)
    rewrite [integerTurns_compose, integerTurns_compose, actual]
    rfl
  have pointwise := sum_congr positive items after (fun item => before (next item)) (by
    intro item inside
    exact congrArg (fun direction : Direction parameter =>
      integerTurns positive (if Direction.Before Direction.one direction then 0 else 1)) (joined item inside))
  have endpoints : sum positive before items = sum positive after items :=
    (pointwise.trans ((sum_map positive before next items).symm.trans
      (sum_permutation positive before ordering))).symm
  have actual := sum_congr positive items (fun item => compose (carry item) (before item))
    (fun item => compose (member item) (after item)) each
  rewrite [sum_compose, sum_compose, ← endpoints] at actual
  exact compose_right_cancel _ _ _ actual

/-- The same ordered integer accumulator reads equal corrected branch and half-open membership counts.

This is the winding projection of the full integer-turn telescope. The
original word and chronological left-fold operations are unchanged; no
integer is defined from an output or prescribed as a desired winding.
-/
theorem branchCarry_fold_cut {parameter : Rational} {Item : Type*} (positive : 0 < parameter)
    (initial terminal : Item → Direction parameter) (next : Item → Item) (items : List Item)
    (ordering : List.Perm (items.map next) items)
    (joined : ∀ item ∈ items, terminal item = initial (next item))
    (proper : ∀ item ∈ items, 0 < Direction.cross (initial item) (terminal item)) :
    (items.map fun item => Direction.branchCarry (initial item) (terminal item)).foldl Int.add 0 =
      (items.map fun item => if 0 ≤ Direction.cross (initial item) Direction.one ∧
        0 < Direction.cross Direction.one (terminal item) then 1 else 0).foldl Int.add 0 := by
  have actual := sum_branchCarry_cut positive initial terminal next items ordering joined proper
  rewrite [sum_integerTurns, sum_integerTurns] at actual
  exact congrArg Lifted.winding actual

/-- A duplicate-free original occurrence word with one genuinely covered predicate occurrence has one full unit.

The retained selected occurrence supplies coverage. Structural recursion
uses the original no-duplicate certificate and pointwise uniqueness to
exclude every other occurrence, preserving the original finite order.
-/
private theorem sum_unique_indicator {parameter : Rational} {Item : Type*} (positive : 0 < parameter)
    (predicate : Item → Prop) [DecidablePred predicate] (selected : Item) (selectedInside : predicate selected) :
    ∀ (items : List Item), items.Nodup → selected ∈ items →
      (∀ item ∈ items, predicate item → item = selected) →
      sum positive (fun item => if predicate item then fullTurn positive else zero positive) items =
        fullTurn positive
  | [], _, inside, _ => by nomatch inside
  | head :: remaining, distinct, inside, only => by
      cases distinct with
      | cons fresh tailDistinct =>
          cases inside with
          | head =>
              have zeroReadings := sum_congr positive remaining
                (fun item => if predicate item then fullTurn positive else zero positive)
                (fun _ => zero positive) (by
                  intro item member
                  have outside : ¬ predicate item := fun actual =>
                    fresh item member (only item (List.Mem.tail selected member) actual).symm
                  exact ite_eq_right outside)
              change compose (if predicate selected then fullTurn positive else zero positive)
                (sum positive (fun item => if predicate item then fullTurn positive else zero positive) remaining) = _
              rewrite [ite_eq_left selectedInside, zeroReadings, sum_zero]
              exact compose_zero positive _
          | tail _ member =>
              have outside : ¬ predicate head := fun actual =>
                fresh selected member (only head (List.Mem.head remaining) actual)
              have tailOnly (item : Item) (inTail : item ∈ remaining) (actual : predicate item) : item = selected :=
                only item (List.Mem.tail head inTail) actual
              change compose (if predicate head then fullTurn positive else zero positive)
                (sum positive (fun item => if predicate item then fullTurn positive else zero positive) remaining) = _
              rewrite [ite_eq_right outside, zero_compose]
              exact sum_unique_indicator positive predicate selected selectedInside
                remaining tailDistinct member tailOnly

/-- Independent unique half-open cut coverage calibrates the actual original branch fold to one complete turn.

The supplied covered occurrence and nonoverlap statement concern genuine
half-open determinant gates on a duplicate-free original occurrence word.
Original successor incidence first cancels both endpoint indicators; no
winding, turn or proposed total is supplied as a premise.
-/
theorem sum_branchCarry_of_unique_cut {parameter : Rational} {Item : Type*} (positive : 0 < parameter)
    (initial terminal : Item → Direction parameter) (next : Item → Item) (items : List Item)
    (ordering : List.Perm (items.map next) items)
    (joined : ∀ item ∈ items, terminal item = initial (next item))
    (proper : ∀ item ∈ items, 0 < Direction.cross (initial item) (terminal item))
    (distinct : items.Nodup) (selected : Item) (selectedMember : selected ∈ items)
    (selectedInside : 0 ≤ Direction.cross (initial selected) Direction.one ∧
      0 < Direction.cross Direction.one (terminal selected))
    (unique : ∀ item ∈ items, 0 ≤ Direction.cross (initial item) Direction.one ∧
      0 < Direction.cross Direction.one (terminal item) → item = selected) :
    sum positive (fun item => integerTurns positive (Direction.branchCarry (initial item) (terminal item))) items =
      fullTurn positive := by
  have scalar := sum_congr positive items
    (fun item => integerTurns positive
      (if 0 ≤ Direction.cross (initial item) Direction.one ∧
        0 < Direction.cross Direction.one (terminal item) then 1 else 0))
    (fun item => if 0 ≤ Direction.cross (initial item) Direction.one ∧
      0 < Direction.cross Direction.one (terminal item) then fullTurn positive else zero positive) (by
        intro item _
        by_cases inside : 0 ≤ Direction.cross (initial item) Direction.one ∧
            0 < Direction.cross Direction.one (terminal item)
        · rewrite [ite_eq_left inside, ite_eq_left inside]
          rfl
        · rewrite [ite_eq_right inside, ite_eq_right inside]
          rfl)
  exact (sum_branchCarry_cut positive initial terminal next items ordering joined proper).trans
    (scalar.trans (sum_unique_indicator positive
      (fun item => 0 ≤ Direction.cross (initial item) Direction.one ∧
        0 < Direction.cross Direction.one (terminal item)) selected selectedInside items distinct
      selectedMember unique))

/-- Actual proper sector directions and unique cut coverage derive the complete original closed-star turn.

Each summand is the canonical positive lift of its original retained sector
direction. The actual initial-times-sector equals terminal ray equations
relate those local directions to the independently retained endpoint phases.
Their original successor permutation cancels the entire phase word; the
geometric unique cut then calibrates its signed integer. Arbitrary path scans
retain their own independent full turns and are not assigned winding zero.
-/
theorem sum_positive_turns_of_unique_cut {parameter : Rational} {Item : Type*} (positive : 0 < parameter)
    (directions initial terminal : Item → Direction parameter) (next : Item → Item) (items : List Item)
    (ordering : List.Perm (items.map next) items)
    (joined : ∀ item ∈ items, terminal item = initial (next item))
    (products : ∀ item ∈ items, Direction.multiply positive (initial item) (directions item) = terminal item)
    (proper : ∀ item ∈ items, 0 < Direction.cross (initial item) (terminal item))
    (distinct : items.Nodup) (selected : Item) (selectedMember : selected ∈ items)
    (selectedInside : 0 ≤ Direction.cross (initial selected) Direction.one ∧
      0 < Direction.cross Direction.one (terminal selected))
    (unique : ∀ item ∈ items, 0 ≤ Direction.cross (initial item) Direction.one ∧
      0 < Direction.cross Direction.one (terminal item) → item = selected) :
    sum positive (fun item => positiveTurn positive (directions item)) items = fullTurn positive := by
  let first := fun item => positiveTurn positive (initial item)
  let last := fun item => positiveTurn positive (terminal item)
  let turns := fun item => positiveTurn positive (directions item)
  let counts := fun item => integerTurns positive (Direction.branchCarry (initial item) (terminal item))
  have each (item : Item) (inside : item ∈ items) :
      compose (first item) (turns item) = compose (last item) (counts item) := by
    have product := products item inside
    have carry := Direction.carry_of_product positive (initial item) (directions item) (terminal item) product.symm
    rewrite [compose_integerTurns]
    apply Lifted.ext
    · exact product
    · change 0 + 0 + Direction.carry positive (initial item) (directions item) =
        0 + Direction.branchCarry (initial item) (terminal item)
      rewrite [carry]
      rfl
  have pointwise := sum_congr positive items last (fun item => first (next item)) (by
    intro item inside
    exact congrArg (positiveTurn positive) (joined item inside))
  have endpoints : sum positive first items = sum positive last items :=
    (pointwise.trans ((sum_map positive first next items).symm.trans
      (sum_permutation positive first ordering))).symm
  have actual := sum_congr positive items (fun item => compose (first item) (turns item))
    (fun item => compose (last item) (counts item)) each
  rewrite [sum_compose, sum_compose, ← endpoints] at actual
  exact (compose_left_cancel _ _ _ actual).trans
    (sum_branchCarry_of_unique_cut positive initial terminal next items ordering joined proper
      distinct selected selectedMember selectedInside unique)

end Purelib.Geometry.Rational.Plane.Turn.Lifted

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Lifted

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List

/-- Reading a bounded original word is the same retained finite sum as reading its materialized values. -/
private theorem sum_ofFn_reading {parameter : Rational} {Item : Type*} {count : Nat}
    (positive : 0 < parameter) (value : Item → Lifted parameter) (items : Fin count → Item) :
    sum positive id (List.ofFn (fun index => value (items index))) = sum positive value (List.ofFn items) :=
  (congrArg (sum positive id) (OfFn.Basic.map_ofFn (function := items) (transform := value)).symm).trans
    (sum_map positive id value (List.ofFn items))

/-- Actual consecutive boundary terms transport a pointwise balance to both open endpoints. -/
private theorem sum_open_balance {parameter : Rational} {count : Nat} (positive : 0 < parameter)
    (initial terminal turns counts : Fin (count + 1) → Lifted parameter)
    (joined : ∀ index : Fin count, initial index.succ = terminal index.castSucc)
    (each : ∀ index, compose (initial index) (turns index) = compose (terminal index) (counts index)) :
    compose (initial 0) (sum positive id (List.ofFn turns)) =
      compose (terminal (Fin.last count)) (sum positive id (List.ofFn counts)) := by
  let indices := List.ofFn (fun index : Fin (count + 1) => index)
  have pointwise := sum_congr positive indices (fun index => compose (initial index) (turns index))
    (fun index => compose (terminal index) (counts index)) (fun index _ => each index)
  rewrite [sum_compose, sum_compose] at pointwise
  have boundary := sum_open_inverse positive (fun index => (initial index).inverse) terminal
    (fun index => congrArg Lifted.inverse (joined index))
  have materialized (values : Fin (count + 1) → Lifted parameter) :
      sum positive id (List.ofFn values) = sum positive values indices :=
    sum_ofFn_reading positive values (fun index => index)
  rewrite [materialized, materialized, ← inverse_sum] at boundary
  have reduced := congrArg (compose (sum positive initial indices).inverse) pointwise
  rewrite [← compose_assoc, inverse_compose, zero_compose] at reduced
  rewrite [materialized, materialized, reduced, ← compose_assoc _ (sum positive terminal indices), boundary,
    compose_assoc (initial 0).inverse,
    ← compose_assoc (initial 0) (initial 0).inverse, compose_inverse, zero_compose]
  rfl

/-- The original open occurrence chain retains both endpoint corrections in its actual cut-count telescope.

Proper sectors keep their original endpoint rays and branch carries. Only
actual consecutive incidence is used; no cyclic permutation, geometric
coverage, winding or proposed total is supplied. The included first cut
and the final cut remain distinct scalar terms.
-/
theorem sum_branchCarry_open_cut {parameter : Rational} {Item : Type*} {count : Nat}
    (positive : 0 < parameter) (initial terminal : Item → Direction parameter)
    (items : Fin (count + 1) → Item)
    (joined : ∀ index : Fin count, initial (items index.succ) = terminal (items index.castSucc))
    (proper : ∀ index, 0 < Direction.cross (initial (items index)) (terminal (items index))) :
    compose (integerTurns positive (if Direction.Before Direction.one (initial (items 0)) then 0 else 1))
        (sum positive (fun item => integerTurns positive (Direction.branchCarry (initial item) (terminal item)))
          (List.ofFn items)) =
      compose (integerTurns positive
        (if Direction.Before Direction.one (terminal (items (Fin.last count))) then 0 else 1))
        (sum positive (fun item => integerTurns positive
          (if 0 ≤ Direction.cross (initial item) Direction.one ∧
            0 < Direction.cross Direction.one (terminal item) then 1 else 0)) (List.ofFn items)) := by
  let before := fun index => integerTurns positive
    (if Direction.Before Direction.one (initial (items index)) then 0 else 1)
  let after := fun index => integerTurns positive
    (if Direction.Before Direction.one (terminal (items index)) then 0 else 1)
  let carry := fun index => integerTurns positive
    (Direction.branchCarry (initial (items index)) (terminal (items index)))
  let member := fun index => integerTurns positive
    (if 0 ≤ Direction.cross (initial (items index)) Direction.one ∧
      0 < Direction.cross Direction.one (terminal (items index)) then 1 else 0)
  have incidence (index : Fin count) : before index.succ = after index.castSucc :=
    congrArg (fun direction : Direction parameter =>
      integerTurns positive (if Direction.Before Direction.one direction then 0 else 1)) (joined index)
  have each (index : Fin (count + 1)) : compose (before index) (carry index) =
      compose (after index) (member index) := by
    have actual := Direction.branchCarry_cut (initial (items index)) (terminal (items index)) (proper index)
    have balance (a b c d : Int) (same : a + b - c = d) : b + a = c + d := by omega0
    have scalar := balance _ _ _ _ actual
    change compose (integerTurns positive _) (integerTurns positive _) =
      compose (integerTurns positive _) (integerTurns positive _)
    rewrite [integerTurns_compose, integerTurns_compose, scalar]
    rfl
  have actual := sum_open_balance positive before after carry member incidence each
  have carryOriginal := sum_ofFn_reading positive
    (fun item => integerTurns positive (Direction.branchCarry (initial item) (terminal item))) items
  have memberOriginal := sum_ofFn_reading positive (fun item => integerTurns positive
    (if 0 ≤ Direction.cross (initial item) Direction.one ∧
      0 < Direction.cross Direction.one (terminal item) then 1 else 0)) items
  exact (congrArg (compose (before 0)) carryOriginal).symm.trans
    (actual.trans (congrArg (compose (after (Fin.last count))) memberOriginal))

/-- Unique actual start-cut membership calibrates an open positive sector word to its genuine endpoint opening.

The original duplicate-free word and consecutive endpoint incidences are
retained. A distinct terminal ray gives its canonical positive relative
turn, including reflex openings; a coincident terminal ray retains the
full-turn correction. No full-star, half-turn or path winding is assumed.
-/
theorem sum_positive_turns_open_of_unique_cut {parameter : Rational} {Item : Type*} {count : Nat}
    (positive : 0 < parameter) (directions initial terminal : Item → Direction parameter)
    (items : Fin (count + 1) → Item)
    (joined : ∀ index : Fin count, initial (items index.succ) = terminal (items index.castSucc))
    (products : ∀ index, Direction.multiply positive (initial (items index)) (directions (items index)) =
      terminal (items index))
    (proper : ∀ index, 0 < Direction.cross (initial (items index)) (terminal (items index)))
    (initialOriginal : initial (items 0) = Direction.one) (distinct : (List.ofFn items).Nodup)
    (selected : Item) (selectedMember : selected ∈ List.ofFn items)
    (selectedInside : 0 ≤ Direction.cross (initial selected) Direction.one ∧
      0 < Direction.cross Direction.one (terminal selected))
    (unique : ∀ item ∈ List.ofFn items, 0 ≤ Direction.cross (initial item) Direction.one ∧
      0 < Direction.cross Direction.one (terminal item) → item = selected) :
    sum positive (fun item => positiveTurn positive (directions item)) (List.ofFn items) =
      compose (positiveTurn positive (terminal (items (Fin.last count))))
        (integerTurns positive
          (if Direction.Before Direction.one (terminal (items (Fin.last count))) then 0 else 1)) := by
  let before := fun index => positiveTurn positive (initial (items index))
  let after := fun index => positiveTurn positive (terminal (items index))
  let turns := fun index => positiveTurn positive (directions (items index))
  let counts := fun index => integerTurns positive
    (Direction.branchCarry (initial (items index)) (terminal (items index)))
  have each (index : Fin (count + 1)) : compose (before index) (turns index) =
      compose (after index) (counts index) := by
    have product := products index
    have carry := Direction.carry_of_product positive (initial (items index)) (directions (items index))
      (terminal (items index)) product.symm
    rewrite [compose_integerTurns]
    apply Lifted.ext
    · exact product
    · change 0 + 0 + Direction.carry positive (initial (items index)) (directions (items index)) =
        0 + Direction.branchCarry (initial (items index)) (terminal (items index))
      rewrite [carry]
      rfl
  have actual := sum_open_balance positive before after turns counts
    (fun index => congrArg (positiveTurn positive) (joined index)) each
  have memberReading := sum_congr positive (List.ofFn items)
    (fun item => integerTurns positive
      (if 0 ≤ Direction.cross (initial item) Direction.one ∧
        0 < Direction.cross Direction.one (terminal item) then 1 else 0))
    (fun item => if 0 ≤ Direction.cross (initial item) Direction.one ∧
      0 < Direction.cross Direction.one (terminal item) then fullTurn positive else zero positive) (by
        intro item _
        by_cases inside : 0 ≤ Direction.cross (initial item) Direction.one ∧
            0 < Direction.cross Direction.one (terminal item)
        · rewrite [ite_eq_left inside, ite_eq_left inside]
          rfl
        · rewrite [ite_eq_right inside, ite_eq_right inside]
          rfl)
  have members := memberReading.trans (sum_unique_indicator positive
    (fun item => 0 ≤ Direction.cross (initial item) Direction.one ∧
      0 < Direction.cross Direction.one (terminal item)) selected selectedInside (List.ofFn items)
      distinct selectedMember unique)
  have cut := sum_branchCarry_open_cut positive initial terminal items joined proper
  rewrite [initialOriginal, ite_eq_right (Direction.not_before_one Direction.one), members] at cut
  have countReading := compose_left_cancel (fullTurn positive) _ _ (cut.trans (compose_comm _ _))
  have storedCounts := (sum_ofFn_reading positive
    (fun item => integerTurns positive (Direction.branchCarry (initial item) (terminal item))) items).trans countReading
  have start : before 0 = zero positive := congrArg (positiveTurn positive) initialOriginal
  rewrite [start, zero_compose, storedCounts] at actual
  exact (sum_ofFn_reading positive (fun item => positiveTurn positive (directions item)) items).symm.trans actual

end Purelib.Geometry.Rational.Plane.Turn.Lifted
