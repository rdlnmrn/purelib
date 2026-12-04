module

public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange
public import Purelib.Data.Fin.Check
import Purelib.Data.List.Filter
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Pairwise
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Quiet rational cuts of an indexed affine direction change

Compute cuts between adjacent endpoints of the original crossing windows.
A successful cut leaves every window strictly on one side. Two such cuts
separate a block of original pair occurrences from crossings outside it.
-/

namespace Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange

open Purelib.Data.Fin
open Purelib.Data.Fin.Product
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Coordinates.Rotation (rotate)
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Rotation (crossingParameter interpolate)

/-- A cut avoids this pair's complete retained tie window when the pair crosses. -/
@[expose] public def Event.AwayAt {count : Nat} {boxes : Fin count → Box} {first last : Rational}
    {pair : Fin (count * count)} (event : Event boxes first last pair) (cut : Rational) : Prop :=
  match event with
  | .crossing certificate => certificate.window.upper < cut ∨ cut < certificate.window.lower
  | _ => True

/-- The cut test uses only the original two window endpoints when a crossing is present. -/
private instance awayDecidable {count : Nat} {boxes : Fin count → Box} {first last : Rational}
    {pair : Fin (count * count)} (event : Event boxes first last pair) (cut : Rational) :
    Decidable (event.AwayAt cut) := by
  cases event <;> unfold Event.AwayAt <;> infer_instance

/-- Check every original indexed occurrence and retain an obstructing pair when a window meets the cut. -/
public def Events.checkCut {count : Nat} {boxes : Fin count → Box} {first last : Rational}
    (events : Events boxes first last) (cut : Rational) :
    Check (fun pair => (events.get pair).AwayAt cut) :=
  Check.check (fun pair => (events.get pair).AwayAt cut)

/-- Every original contained reading pair is still in first-chart order before its complete tie window. -/
public theorem Crossing.readings_beforeWindow {first last cut : Rational} {left right : Box}
    (crossing : Crossing first last left right) (before : cut < crossing.window.lower)
    {a b : Canonical} (inA : left.Contains a) (inB : right.Contains b) :
    (rotate (interpolate first last cut) a).re < (rotate (interpolate first last cut) b).re := by
  have bounded := crossing.inversion.window_contains inA inB
  rw [← crossing.window_eq] at bounded
  exact (crossing.inversion.order_at inA inB cut).1 (before.trans_le bounded.1)

/-- Every original contained reading pair is in last-chart order after its complete tie window. -/
public theorem Crossing.readings_afterWindow {first last cut : Rational} {left right : Box}
    (crossing : Crossing first last left right) (after : crossing.window.upper < cut)
    {a b : Canonical} (inA : left.Contains a) (inB : right.Contains b) :
    (rotate (interpolate first last cut) b).re < (rotate (interpolate first last cut) a).re := by
  have bounded := crossing.inversion.window_contains inA inB
  rw [← crossing.window_eq] at bounded
  exact (crossing.inversion.order_at inA inB cut).2 (bounded.2.trans_lt after)

/-- The literal average of the two original cut bounds. -/
private def midpoint (left right : Rational) : Rational := (left + right) / 2

/-- A proper gap has a midpoint strictly between its own endpoints. -/
private theorem midpoint_inside {left right : Rational} (ordered : left < right) :
    left < midpoint left right ∧ midpoint left right < right := by
  have positive : (0 : Rational) < 2 := by decide +kernel
  constructor
  · apply (Field.lt_div_iff_pos positive).mpr
    rw [show left * 2 = left + left by ring1]
    exact Arithmetic.add_lt_add_left_direct ordered left
  · apply (Field.div_lt_iff_pos positive).mpr
    exact (Arithmetic.add_lt_add_right_direct ordered right).trans_eq
      (show right + right = right * 2 by ring1)

/-- Visit each adjacent pair of retained coordinates in list order. -/
private def midpoints : List Rational → List Rational
  | left :: right :: tail => midpoint left right :: midpoints (right :: tail)
  | _ => []

/-- Each midpoint has witnesses for the two original coordinates that produced it. -/
private theorem midpoints_bounds : (points : List Rational) → points.Pairwise (· < ·) →
    ∀ {value}, value ∈ midpoints points →
      ∃ left, left ∈ points ∧ ∃ right, right ∈ points ∧ left < value ∧ value < right
  | [], _, _, member => by cases member
  | [_], _, _, member => by cases member
  | left :: right :: tail, ordered, value, member => by
    change value ∈ midpoint left right :: midpoints (right :: tail) at member
    rcases Membership.mem_cons.mp member with head | later
    · have inside := midpoint_inside ((List.pairwise_cons.mp ordered).1 right (List.Mem.head tail))
      rw [head]
      exact ⟨left, List.Mem.head _, right, List.Mem.tail _ (List.Mem.head _), inside.1, inside.2⟩
    · obtain ⟨lower, foundLower, upper, foundUpper, inside⟩ :=
        midpoints_bounds (right :: tail) (List.pairwise_cons.mp ordered).2 later
      exact ⟨lower, List.Mem.tail _ foundLower, upper, List.Mem.tail _ foundUpper, inside⟩

/-- Adjacent midpoints of a strictly increasing list preserve the same strict order. -/
private theorem midpoints_ordered : (points : List Rational) → points.Pairwise (· < ·) →
    (midpoints points).Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.Pairwise.nil
  | left :: right :: tail, ordered => by
    have nextOrdered := (List.pairwise_cons.mp ordered).2
    apply List.Pairwise.cons _ (midpoints_ordered (right :: tail) nextOrdered)
    intro value member
    obtain ⟨lower, found, _, _, above, _⟩ := midpoints_bounds (right :: tail) nextOrdered member
    have earlier : right ≤ lower := by
      rcases Membership.mem_cons.mp found with same | later
      · exact le_of_eq same.symm
      · exact ((List.pairwise_cons.mp nextOrdered).1 lower later).le
    exact (midpoint_inside ((List.pairwise_cons.mp ordered).1 right (List.Mem.head tail))).2.trans
      (earlier.trans_lt above)

/-- Each retained original parameter is between the two original chart endpoints. -/
private theorem Events.parameter_unit {count : Nat} {boxes : Fin count → Box} {first last : Rational}
    (events : Events boxes first last) {cut : Rational} (member : cut ∈ events.parameters) :
    0 ≤ cut ∧ cut ≤ 1 := by
  have afterZero : 0 ≤ cut := by
    rw [events.parameters_eq] at member
    rcases Membership.mem_cons.mp member with first | tail
    · exact le_of_eq first.symm
    · have ordered := events.parameters_ordered
      rw [events.parameters_eq] at ordered
      exact ((List.pairwise_cons.mp ordered).1 cut tail).le
  have beforeOne : cut ≤ 1 := by
    rw [events.parameters_eq] at member
    rcases Membership.mem_cons.mp member with first | tail
    · rw [first]
      decide +kernel
    · rcases Membership.mem_append.mp tail with interior | final
      · have ordered := events.parameters_ordered
        rw [events.parameters_eq] at ordered
        exact ((Pairwise.split_append (List.pairwise_cons.mp ordered).2).2.2
          cut interior 1 (List.Mem.head [])).le
      · exact le_of_eq (Membership.mem_singleton.mp final)
  exact ⟨afterZero, beforeOne⟩

/-- The successful quiet midpoints retain the order of the original endpoint gaps. -/
private def Events.quietMidpoints {count : Nat} {boxes : Fin count → Box} {first last : Rational}
    (events : Events boxes first last) : List Rational :=
  (midpoints events.parameters).filter (fun cut =>
    match events.checkCut cut with
    | .valid _ => true
    | .invalid _ _ => false)

/-- A retained quiet midpoint has strict interior room and a certificate for every original pair. -/
private theorem Events.quietMidpoint_spec {count : Nat} {boxes : Fin count → Box} {first last : Rational}
    (events : Events boxes first last) {cut : Rational} (member : cut ∈ events.quietMidpoints) :
    (0 < cut ∧ cut < 1) ∧ ∀ pair, (events.get pair).AwayAt cut := by
  have accepted := Filter.mem_filter.mp member
  obtain ⟨left, leftMem, right, rightMem, above, below⟩ :=
    midpoints_bounds events.parameters events.parameters_ordered accepted.1
  refine ⟨⟨(events.parameter_unit leftMem).1.trans_lt above, below.trans_le (events.parameter_unit rightMem).2⟩, ?_⟩
  have tested := accepted.2
  cases found : events.checkCut cut with
  | valid checked => exact checked
  | invalid pair different =>
      rw [found] at tested
      exact (Bool.noConfusion tested : False).elim

/-- Sorted quiet rational cuts of the original affine interpolation, including the original endpoints.

Each intermediate cut is computed in a gap between adjacent reported
window bounds. All original pair occurrences remain in the event table.
-/
public def Events.quietCuts {count : Nat} {boxes : Fin count → Box} {first last : Rational}
    (events : Events boxes first last) : List Rational :=
  0 :: (events.quietMidpoints ++ [1])

/-- The quiet cuts have the two literal original chart parameters at their ends. -/
public theorem Events.quietCuts_eq {count : Nat} {boxes : Fin count → Box} {first last : Rational}
    (events : Events boxes first last) :
    ∃ interior, events.quietCuts = 0 :: (interior ++ [1]) := ⟨events.quietMidpoints, rfl⟩

/-- The finite quiet cut list is strictly increasing, including both original endpoints. -/
public theorem Events.quietCuts_ordered {count : Nat} {boxes : Fin count → Box} {first last : Rational}
    (events : Events boxes first last) : events.quietCuts.Pairwise (· < ·) := by
  have ordered : events.quietMidpoints.Pairwise (· < ·) :=
    Filter.pairwise_filter _ (midpoints_ordered events.parameters events.parameters_ordered)
  have appended : (events.quietMidpoints ++ [1]).Pairwise (· < ·) :=
    Pairwise.pairwise_append ordered (Pairwise.pairwise_singleton (· < ·) (1 : Rational))
      (fun left member right final => by
        rw [Membership.mem_singleton.mp final]
        exact (events.quietMidpoint_spec member).1.2)
  apply List.Pairwise.cons _ appended
  intro cut member
  rcases Membership.mem_append.mp member with interior | final
  · exact (events.quietMidpoint_spec interior).1.1
  · rw [Membership.mem_singleton.mp final]
    decide +kernel

/-- Every computed cut belongs to the original interpolation and misses every retained window. -/
public theorem Events.quietCut_spec {count : Nat} {boxes : Fin count → Box} {first last : Rational}
    (events : Events boxes first last) {cut : Rational} (member : cut ∈ events.quietCuts) :
    (0 ≤ cut ∧ cut ≤ 1) ∧ ∀ pair, (events.get pair).AwayAt cut := by
  change cut ∈ 0 :: (events.quietMidpoints ++ [1]) at member
  rcases Membership.mem_cons.mp member with atZero | rest
  · rw [atZero]
    refine ⟨⟨le_rfl, ?_⟩, ?_⟩
    · decide +kernel
    · intro pair
      cases found : events.get pair with
      | diagonal _ => exact True.intro
      | reverse _ => exact True.intro
      | ordered _ _ => exact True.intro
      | crossing crossing => exact Or.inr crossing.window_inside.1
  · rcases Membership.mem_append.mp rest with interior | atOne
    · obtain ⟨inside, checked⟩ := events.quietMidpoint_spec interior
      exact ⟨⟨inside.1.le, inside.2.le⟩, checked⟩
    · rw [Membership.mem_singleton.mp atOne]
      refine ⟨⟨?_, le_rfl⟩, ?_⟩
      · decide +kernel
      · intro pair
        cases found : events.get pair with
        | diagonal _ => exact True.intro
        | reverse _ => exact True.intro
        | ordered _ _ => exact True.intro
        | crossing crossing => exact Or.inl crossing.window_inside.2

set_option genInjectivity false in
/-- A computed midpoint has the same strict sides of the original coordinates. -/
private structure MidpointSide (points : List Rational) (point : Rational) where
  /-- The exact midpoint produced from the original consecutive coordinates. -/
  cut : Rational
  /-- The selected value belongs to the original midpoint enumeration. -/
  listed : cut ∈ midpoints points
  /-- Original coordinates strictly left of the request remain to the left. -/
  before : ∀ parameter ∈ points, parameter < point → parameter < cut
  /-- Original coordinates strictly right of the request remain to the right. -/
  after : ∀ parameter ∈ points, point < parameter → cut < parameter

/-- Locate the midpoint of an original gap containing the requested point. -/
private def midpointSide (point : Rational) :
    (head : Rational) → (tail : List Rational) → (head :: tail).Pairwise (· < ·) →
    head ≤ point → (∃ upper ∈ tail, point ≤ upper) → MidpointSide (head :: tail) point
  | _, [], _, _, bounded => False.elim (by
    obtain ⟨_, absent, _⟩ := bounded
    cases absent)
  | head, next :: tail, ordered, above, bounded => by
    have orderedRest := (List.pairwise_cons.mp ordered).2
    by_cases inFirst : point ≤ next
    · have strict := midpoint_inside ((List.pairwise_cons.mp ordered).1 next (List.Mem.head tail))
      refine ⟨midpoint head next, List.Mem.head _, ?_, ?_⟩
      · intro parameter found before
        rcases Membership.mem_cons.mp found with atHead | inTail
        · exact atHead.symm ▸ strict.1
        · have atLeastNext : next ≤ parameter := by
            rcases Membership.mem_cons.mp inTail with atNext | later
            · exact atNext.symm ▸ le_rfl
            · exact ((List.pairwise_cons.mp orderedRest).1 parameter later).le
          exact (before.2 (inFirst.trans atLeastNext)).elim
      · intro parameter found after
        rcases Membership.mem_cons.mp found with atHead | inTail
        · exact (after.2 (atHead.symm ▸ above)).elim
        · rcases Membership.mem_cons.mp inTail with atNext | later
          · exact atNext.symm ▸ strict.2
          · exact strict.2.trans ((List.pairwise_cons.mp orderedRest).1 parameter later)
    · have afterNext := Arithmetic.lt_of_not_ge_direct inFirst
      have laterBound : ∃ upper ∈ tail, point ≤ upper := by
        obtain ⟨upper, member, paid⟩ := bounded
        rcases Membership.mem_cons.mp member with atNext | later
        · exact (afterNext.2 (atNext ▸ paid)).elim
        · exact ⟨upper, later, paid⟩
      let result := midpointSide point next tail orderedRest afterNext.le laterBound
      refine ⟨result.cut, List.Mem.tail _ result.listed, ?_, ?_⟩
      · intro parameter found before
        rcases Membership.mem_cons.mp found with atHead | later
        · have nextBefore := result.before next (List.Mem.head _) afterNext
          exact atHead.symm ▸ ((List.pairwise_cons.mp ordered).1 next (List.Mem.head _)).trans nextBefore
        · exact result.before parameter later before
      · intro parameter found after
        rcases Membership.mem_cons.mp found with atHead | later
        · exact (after.2 (atHead.symm ▸ above)).elim
        · exact result.after parameter later after

set_option genInjectivity false in
/-- A quiet rational request is represented by a midpoint of the same original window gap. -/
public structure Events.CutRepresentative {count : Nat} {boxes : Fin count → Box} {first last : Rational}
    (events : Events boxes first last) (point : Rational) where
  /-- The exact canonical midpoint admitted by the original collar owner. -/
  cut : Rational
  /-- The computed midpoint is in the same original event table's quiet list. -/
  quiet : cut ∈ events.quietCuts
  /-- Every exact original event row was quiet at the proposed rational point. -/
  checked : ∀ pair, (events.get pair).AwayAt point
  /-- The midpoint preserves every original endpoint strictly before the request. -/
  before : ∀ parameter ∈ events.parameters, parameter < point → parameter < cut
  /-- The midpoint preserves every original endpoint strictly after the request. -/
  after : ∀ parameter ∈ events.parameters, point < parameter → cut < parameter

/-- Read the canonical quiet midpoint for a request verified against every original event.

The finite walk finds two consecutive original window endpoints surrounding
the exact request. Each original crossing has the same side of the midpoint
as of the request, even if the midpoint is outside a narrower named gap. -/
public def Events.representCut {count : Nat} {boxes : Fin count → Box} {first last : Rational}
    (events : Events boxes first last) {point : Rational} (unit : 0 ≤ point ∧ point ≤ 1)
    (paid : ∀ pair, (events.get pair).AwayAt point) : events.CutRepresentative point := by
  let points := events.interiorCuts ++ [1]
  have ordered : (0 :: points).Pairwise (· < ·) := events.parameters_eq ▸ events.parameters_ordered
  have right : (1 : Rational) ∈ points := Membership.mem_append.mpr (Or.inr (List.Mem.head []))
  let result := midpointSide point 0 points ordered unit.1 ⟨1, right, unit.2⟩
  have before (parameter : Rational) (member : parameter ∈ events.parameters) :
      parameter < point → parameter < result.cut := result.before parameter (events.parameters_eq ▸ member)
  have after (parameter : Rational) (member : parameter ∈ events.parameters) :
      point < parameter → result.cut < parameter := result.after parameter (events.parameters_eq ▸ member)
  refine ⟨result.cut, ?_, paid, before, after⟩
  have checked (pair : Fin (count * count)) : (events.get pair).AwayAt result.cut := by
    have same := paid pair
    cases found : events.get pair with
    | diagonal _ => exact True.intro
    | reverse _ => exact True.intro
    | ordered _ _ => exact True.intro
    | crossing crossing =>
      rw [found] at same
      have bounds := events.windowCuts_mem found
      have listed (parameter : Rational) (member : parameter ∈ events.interiorCuts) :
          parameter ∈ events.parameters :=
        events.parameters_eq.symm ▸ List.Mem.tail _ (Membership.mem_append.mpr (Or.inl member))
      exact same.elim (fun earlier => Or.inl (before _ (listed _ bounds.2) earlier))
        (fun later => Or.inr (after _ (listed _ bounds.1) later))
  have listed : result.cut ∈ midpoints events.parameters :=
    events.parameters_eq.symm ▸ result.listed
  have kept : result.cut ∈ events.quietMidpoints := by
    apply Filter.mem_filter.mpr
    refine ⟨listed, ?_⟩
    cases events.checkCut result.cut with
    | valid _ => rfl
    | invalid pair different => exact (different (checked pair)).elim
  exact List.Mem.tail _ (Membership.mem_append.mpr (Or.inl kept))

/-- A represented cut preserves the original window side of a crossing already passed by the request. -/
public theorem Events.CutRepresentative.past {count : Nat} {boxes : Fin count → Box} {first last : Rational}
    {events : Events boxes first last} {point : Rational} (result : events.CutRepresentative point)
    {pair : Fin (count * count)}
    {crossing : Crossing first last (boxes (Code.left pair)) (boxes (Code.right pair))}
    (found : events.get pair = .crossing crossing) (past : crossing.window.upper < point) :
    crossing.window.upper < result.cut :=
  result.before _ (events.parameters_eq.symm ▸
    List.Mem.tail _ (Membership.mem_append.mpr (Or.inl (events.windowCuts_mem found).2))) past

/-- A represented cut preserves the original window side of a crossing still ahead of the request. -/
public theorem Events.CutRepresentative.future {count : Nat} {boxes : Fin count → Box} {first last : Rational}
    {events : Events boxes first last} {point : Rational} (result : events.CutRepresentative point)
    {pair : Fin (count * count)}
    {crossing : Crossing first last (boxes (Code.left pair)) (boxes (Code.right pair))}
    (found : events.get pair = .crossing crossing) (future : point < crossing.window.lower) :
    result.cut < crossing.window.lower :=
  result.after _ (events.parameters_eq.symm ▸
    List.Mem.tail _ (Membership.mem_append.mpr (Or.inl (events.windowCuts_mem found).1))) future

set_option genInjectivity false in
/-- An interpolation block bounded by two paid cuts of the same original event table. -/
public structure Block {count : Nat} {boxes : Fin count → Box} {first last : Rational}
    (events : Events boxes first last) where
  /-- The exact rational interval in the original interpolation parameters. -/
  interval : Interval.Bounds
  /-- Both parameters come from the finite quiet cuts of the same affine direction change. -/
  cuts : interval.lower ∈ events.quietCuts ∧ interval.upper ∈ events.quietCuts
  /-- The two original cuts are distinct and ordered. -/
  proper : interval.lower < interval.upper

namespace Block

variable {count : Nat} {boxes : Fin count → Box} {first last : Rational} {events : Events boxes first last}

/-- Every original interpolation parameter within a block belongs to the unit parameter interval. -/
public theorem unit (block : Block events) {cut : Rational} (inside : block.interval.Contains cut) :
    0 ≤ cut ∧ cut ≤ 1 :=
  ⟨(events.quietCut_spec block.cuts.1).1.1.trans inside.1,
    inside.2.trans (events.quietCut_spec block.cuts.2).1.2⟩

/-- Each original crossing window lies entirely before, within, or after the selected block. -/
public theorem window_side (block : Block events) {pair : Fin (count * count)}
    {crossing : Crossing first last (boxes (Code.left pair)) (boxes (Code.right pair))}
    (found : events.get pair = .crossing crossing) :
    crossing.window.upper < block.interval.lower ∨
      (block.interval.lower < crossing.window.lower ∧ crossing.window.upper < block.interval.upper) ∨
      block.interval.upper < crossing.window.lower := by
  have left := (events.quietCut_spec block.cuts.1).2 pair
  have right := (events.quietCut_spec block.cuts.2).2 pair
  rw [found] at left right
  rcases left with earlier | leftGap
  · exact Or.inl earlier
  · rcases right with rightGap | later
    · exact Or.inr (Or.inl ⟨leftGap, rightGap⟩)
    · exact Or.inr (Or.inr later)

/-- The exact original pair occurrences in a block, with coincident windows kept separately. -/
public def indices (block : Block events) : List (Fin (count * count)) :=
  (List.ofFn fun pair : Fin (count * count) => pair).filter fun pair =>
    match events.get pair with
    | .crossing crossing =>
        decide (block.interval.lower < crossing.window.lower ∧ crossing.window.upper < block.interval.upper)
    | _ => false

/-- Each active index is a literal crossing in the same original event table. -/
public theorem crossing_of_mem (block : Block events) {pair : Fin (count * count)}
    (active : pair ∈ block.indices) :
    ∃ crossing, events.get pair = .crossing crossing := by
  unfold indices at active
  have tested := (Filter.mem_filter.mp active).2
  cases found : events.get pair with
  | diagonal _ =>
      rw [found] at tested
      exact (Bool.noConfusion tested : False).elim
  | reverse _ =>
      rw [found] at tested
      exact (Bool.noConfusion tested : False).elim
  | ordered _ _ =>
      rw [found] at tested
      exact (Bool.noConfusion tested : False).elim
  | crossing crossing => exact ⟨crossing, rfl⟩

/-- A block contains an index precisely when its original crossing window lies strictly between the cuts. -/
public theorem mem_indices (block : Block events) {pair : Fin (count * count)}
    {crossing : Crossing first last (boxes (Code.left pair)) (boxes (Code.right pair))}
    (found : events.get pair = .crossing crossing) :
    pair ∈ block.indices ↔
      block.interval.lower < crossing.window.lower ∧ crossing.window.upper < block.interval.upper := by
  unfold indices
  constructor
  · intro member
    have tested := (Filter.mem_filter.mp member).2
    rw [found] at tested
    exact of_decide_eq_true tested
  · intro contained
    apply Filter.mem_filter.mpr
    refine ⟨OfFn.Basic.mem_ofFn.mpr ⟨pair, rfl⟩, ?_⟩
    rw [found]
    exact decide_eq_true contained

/-- An original pair not in this block has its actual strict order on the entire block.

The two disjoint alternatives distinguish a previous window from a
subsequent one. This uses the literal affine slope and the original pair
of contained readings, even if other owners cross inside the block.
-/
public theorem outside_order (block : Block events) {pair : Fin (count * count)}
    {crossing : Crossing first last (boxes (Code.left pair)) (boxes (Code.right pair))}
    (found : events.get pair = .crossing crossing) (outside : pair ∉ block.indices) :
    (∀ {cut}, block.interval.Contains cut → ∀ {a b : Canonical},
      (boxes (Code.left pair)).Contains a → (boxes (Code.right pair)).Contains b →
      (rotate (interpolate first last cut) b).re < (rotate (interpolate first last cut) a).re) ∨
    (∀ {cut}, block.interval.Contains cut → ∀ {a b : Canonical},
      (boxes (Code.left pair)).Contains a → (boxes (Code.right pair)).Contains b →
      (rotate (interpolate first last cut) a).re < (rotate (interpolate first last cut) b).re) := by
  rcases block.window_side found with earlier | inside | later
  · exact Or.inl (fun {_} inBlock {_ _} inA inB => crossing.readings_afterWindow (earlier.trans_le inBlock.1) inA inB)
  · exact (outside ((block.mem_indices found).mpr inside)).elim
  · exact Or.inr (fun {_} inBlock {_ _} inA inB => crossing.readings_beforeWindow (inBlock.2.trans_lt later) inA inB)

/-- Every genuine tie between the cuts keeps its exact original indexed occurrence in this block. -/
public theorem mem_indices_of_tie (block : Block events) {pair : Fin (count * count)} {cut : Rational}
    (initial : Box.Rotation.Before first (boxes (Code.left pair)) (boxes (Code.right pair)))
    (inBlock : block.interval.Contains cut) {a b : Canonical}
    (inA : (boxes (Code.left pair)).Contains a) (inB : (boxes (Code.right pair)).Contains b)
    (tie : (rotate (interpolate first last cut) a).re = (rotate (interpolate first last cut) b).re) :
    pair ∈ block.indices := by
  obtain ⟨crossing, found, inWindow⟩ := (events.get pair).crossing_of_tie initial (block.unit inBlock) inA inB tie
  rcases block.window_side found with earlier | inside | later
  · exact (earlier.2 (inBlock.1.trans inWindow.2)).elim
  · exact (block.mem_indices found).mpr inside
  · exact (later.2 (inWindow.1.trans inBlock.2)).elim

end Block

end Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange
