module

public import Purelib.Geometry.Space.Box.Basic
public import Purelib.Data.Rat.Interval.Width
public import Purelib.Data.List.Multiplicity
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Interval.Bisection
import Purelib.Data.Rat.Interval.Cut
import Purelib.Data.List.Append
import Purelib.Data.List.Membership
import Purelib.Data.List.Pairwise
import Purelib.Data.Rat.Fraction.Order.Basic

/-! # Finite partitions of rational spatial boxes -/

namespace Purelib.Geometry.Space.Box

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data
open Purelib.Data.List

set_option genInjectivity false in
/-- An interior cut of the selected coordinate interval of the original box. -/
public structure Cut (box : Box) where
  /-- The coordinate whose interval is split. -/
  direction : Fin 3
  /-- The exact rational coordinate of the cut. -/
  value : Rational
  /-- The cut follows the original lower endpoint. -/
  lower : (box.axis direction).lower < value
  /-- The cut precedes the original upper endpoint. -/
  upper : value < (box.axis direction).upper

namespace Cut

variable {box : Box}

/-- Bisect an original coordinate interval of positive width. -/
public def midpoint (box : Box) (direction : Fin 3)
    (positive : (box.axis direction).lower < (box.axis direction).upper) : Cut box :=
  ⟨direction, Interval.Bisection.midpoint (box.axis direction),
    Interval.Bisection.lower_lt_midpoint _ positive, Interval.Bisection.midpoint_lt_upper _ positive⟩

/-- Keep the closed child below the original cut, including its cut face. -/
public def below (cut : Cut box) : Box :=
  box.withAxis cut.direction ((box.axis cut.direction).leftChild cut.value cut.lower.le)

/-- Keep the closed child above the original cut, including its cut face. -/
public def above (cut : Cut box) : Box :=
  box.withAxis cut.direction ((box.axis cut.direction).rightChild cut.value cut.upper.le)

/-- The upper endpoint of the lower child's cut axis is the original cut. -/
public theorem below_upper (cut : Cut box) :
    (cut.below.axis cut.direction).upper = cut.value := by
  rw [below, withAxis_same]
  rfl

/-- The lower endpoint of the upper child's cut axis is the original cut. -/
public theorem above_lower (cut : Cut box) :
    (cut.above.axis cut.direction).lower = cut.value := by
  rw [above, withAxis_same]
  rfl

/-- Each lower-child endpoint is inherited except the upper endpoint of the cut axis. -/
public theorem below_endpoint (cut : Cut box) (axis : Fin 3) (upper : Bool) :
    cut.below.endpoint axis upper =
      if axis = cut.direction ∧ upper = true then cut.value else box.endpoint axis upper := by
  by_cases selected : axis = cut.direction
  · subst axis
    cases upper
    · have same : ¬ (cut.direction = cut.direction ∧ false = true) := fun conditions =>
        Bool.false_ne_true conditions.2
      rw [ite_eq_right same, Box.endpoint_lower, Box.endpoint_lower, below, withAxis_same]
      rfl
    · rw [ite_eq_left ⟨rfl, rfl⟩, Box.endpoint_upper, below_upper]
  · have different : ¬ (axis = cut.direction ∧ upper = true) := fun conditions => selected conditions.1
    cases upper
    · rw [ite_eq_right different, Box.endpoint_lower, Box.endpoint_lower, below, withAxis_other _ _ _ _ selected]
    · rw [ite_eq_right different, Box.endpoint_upper, Box.endpoint_upper, below, withAxis_other _ _ _ _ selected]

/-- Each upper-child endpoint is inherited except the lower endpoint of the cut axis. -/
public theorem above_endpoint (cut : Cut box) (axis : Fin 3) (upper : Bool) :
    cut.above.endpoint axis upper =
      if axis = cut.direction ∧ upper = false then cut.value else box.endpoint axis upper := by
  by_cases selected : axis = cut.direction
  · subst axis
    cases upper
    · rw [ite_eq_left ⟨rfl, rfl⟩, Box.endpoint_lower, above_lower]
    · have same : ¬ (cut.direction = cut.direction ∧ true = false) := fun conditions =>
        Bool.false_ne_true conditions.2.symm
      rw [ite_eq_right same, Box.endpoint_upper, Box.endpoint_upper, above, withAxis_same]
      rfl
  · have different : ¬ (axis = cut.direction ∧ upper = false) := fun conditions => selected conditions.1
    cases upper
    · rw [ite_eq_right different, Box.endpoint_lower, Box.endpoint_lower, above, withAxis_other _ _ _ _ selected]
    · rw [ite_eq_right different, Box.endpoint_upper, Box.endpoint_upper, above, withAxis_other _ _ _ _ selected]

/-- The lower child refines the original box. -/
public theorem below_refines (cut : Cut box) : cut.below.Refines box := by
  intro direction
  if same : direction = cut.direction then
    subst direction
    rw [below, withAxis_same]
    exact ⟨le_rfl, cut.upper.le⟩
  else
    rw [below, withAxis_other _ _ _ _ same]
    exact ⟨le_rfl, le_rfl⟩

/-- The upper child refines the original box. -/
public theorem above_refines (cut : Cut box) : cut.above.Refines box := by
  intro direction
  if same : direction = cut.direction then
    subst direction
    rw [above, withAxis_same]
    exact ⟨cut.lower.le, le_rfl⟩
  else
    rw [above, withAxis_other _ _ _ _ same]
    exact ⟨le_rfl, le_rfl⟩

/-- The lower child contains each original point at or below the cut. -/
public theorem below_contains (cut : Cut box) {point : Fin 3 → Rational} (inside : box.Contains point)
    (before : point cut.direction ≤ cut.value) : cut.below.Contains point := by
  intro direction
  if same : direction = cut.direction then
    subst direction
    rw [below, withAxis_same]
    exact ⟨(inside cut.direction).1, before⟩
  else
    rw [below, withAxis_other _ _ _ _ same]
    exact inside direction

/-- The upper child contains each original point at or above the cut. -/
public theorem above_contains (cut : Cut box) {point : Fin 3 → Rational} (inside : box.Contains point)
    (after : cut.value ≤ point cut.direction) : cut.above.Contains point := by
  intro direction
  if same : direction = cut.direction then
    subst direction
    rw [above, withAxis_same]
    exact ⟨after, (inside cut.direction).2⟩
  else
    rw [above, withAxis_other _ _ _ _ same]
    exact inside direction

/-- Every original point belongs to at least one of the two closed children. -/
public theorem cover (cut : Cut box) {point : Fin 3 → Rational} (inside : box.Contains point) :
    cut.below.Contains point ∨ cut.above.Contains point :=
  if before : point cut.direction ≤ cut.value then Or.inl (cut.below_contains inside before)
  else Or.inr (cut.above_contains inside (le_of_not_ge before))

/-- A strict interior cut preserves positive width in every coordinate of the lower box. -/
private theorem below_proper (cut : Cut box) (proper : box.Proper) : cut.below.Proper := by
  intro direction
  if same : direction = cut.direction then
    subst direction
    rw [below, withAxis_same]
    exact cut.lower
  else
    rw [below, withAxis_other _ _ _ _ same]
    exact proper direction

/-- A strict interior cut preserves positive width in every coordinate of the upper box. -/
private theorem above_proper (cut : Cut box) (proper : box.Proper) : cut.above.Proper := by
  intro direction
  if same : direction = cut.direction then
    subst direction
    rw [above, withAxis_same]
    exact cut.upper
  else
    rw [above, withAxis_other _ _ _ _ same]
    exact proper direction

end Cut

set_option genInjectivity false in
/-- A finite subdivision retains every interior cut of the original closed box.

Both subtrees are indexed by the exact child of that cut. The leaf case
retains an uncut box, so a submitted tree covers its entire original box.
-/
public inductive Partition : Box → Type where
  /-- Retain the original box as one leaf. -/
  | leaf (box : Box) : Partition box
  /-- Subdivide both of the exact children of the original cut. -/
  | split {box : Box} (cut : Cut box) (below : Partition cut.below)
      (above : Partition cut.above) : Partition box

namespace Partition

variable {box : Box}

/-- Enumerate the original leaf occurrences in lower-child, upper-child order. -/
@[expose] public def leaves : {box : Box} → Partition box → List Box
  | _, .leaf box => [box]
  | _, .split _ below above => below.leaves ++ above.leaves

/-- Locate an original point at an exact leaf index.

At a shared cut face the lower child is selected. The returned index
uses the same lower-then-upper order as the retained leaf enumeration.
-/
@[expose] public def locate : {box : Box} → (partition : Partition box) → (point : Fin 3 → Rational) →
    box.Contains point → { index : Fin partition.leaves.length //
      (partition.leaves[index.val]'index.isLt).Contains point }
  | _, .leaf _, _, inside => ⟨⟨0, by exact Nat.zero_lt_succ 0⟩, inside⟩
  | _, .split cut below above, point, inside =>
      if before : point cut.direction ≤ cut.value then
        let child := locate below point (cut.below_contains inside before)
        have bound : child.val.val < (below.leaves ++ above.leaves).length := by
          rw [Append.length_append]
          exact Nat.lt_of_lt_of_le child.val.isLt (Nat.le_add_right _ _)
        ⟨⟨child.val.val, bound⟩, by
          change ((below.leaves ++ above.leaves)[child.val.val]'bound).Contains point
          rw [Append.getElem_append_left below.leaves above.leaves child.val.val child.val.isLt bound]
          exact child.property⟩
      else
        let child := locate above point (cut.above_contains inside (le_of_not_ge before))
        have bound : below.leaves.length + child.val.val < (below.leaves ++ above.leaves).length := by
          rw [Append.length_append]
          exact Nat.add_lt_add_left child.val.isLt _
        ⟨⟨below.leaves.length + child.val.val, bound⟩, by
          change ((below.leaves ++ above.leaves)[below.leaves.length + child.val.val]'bound).Contains point
          rw [Append.getElem_append_right below.leaves above.leaves child.val.val child.val.isLt bound]
          exact child.property⟩

/-- Extend a partition by subdividing each original leaf in place.

The original cuts and the order of their two children are retained.
The supplied subdivision starts at the exact box of each leaf.
-/
public def refine : {box : Box} → Partition box → ((child : Box) → Partition child) → Partition box
  | _, .leaf box, subdivide => subdivide box
  | _, .split cut below above, subdivide => .split cut (below.refine subdivide) (above.refine subdivide)

/-- Apply the indicated axis bisections in order to every resulting leaf.

A fixed coordinate has zero width and is left in place. This also lets the
same schedule refine a covered box face in its original ambient coordinates.
-/
public def bisect : List (Fin 3) → (box : Box) → Partition box
  | [], box => .leaf box
  | direction :: remaining, box =>
    if positive : (box.axis direction).lower < (box.axis direction).upper then
      let cut := Cut.midpoint box direction positive
      .split cut (bisect remaining cut.below) (bisect remaining cut.above)
    else bisect remaining box

/-- Every listed leaf is a coordinatewise refinement of its original box. -/
public theorem leaf_refines (partition : Partition box) {child : Box}
    (member : child ∈ partition.leaves) : child.Refines box := by
  induction partition with
  | leaf parent =>
    cases member with
    | head => exact fun _ => ⟨le_rfl, le_rfl⟩
    | tail _ impossible => nomatch impossible
  | split cut below above belowIH aboveIH =>
    change child ∈ below.leaves ++ above.leaves at member
    cases Membership.mem_append.mp member with
    | inl branch => exact (belowIH branch).trans cut.below_refines
    | inr branch => exact (aboveIH branch).trans cut.above_refines

/-- Every point of the original box is contained in a listed leaf. -/
public theorem cover (partition : Partition box) {point : Fin 3 → Rational}
    (inside : box.Contains point) : ∃ child ∈ partition.leaves, child.Contains point := by
  induction partition with
  | leaf parent => exact ⟨parent, List.mem_cons_self, inside⟩
  | split cut below above belowIH aboveIH =>
    cases cut.cover inside with
    | inl branch =>
      obtain ⟨child, member, childInside⟩ := belowIH branch
      exact ⟨child, Membership.mem_append.mpr (Or.inl member), childInside⟩
    | inr branch =>
      obtain ⟨child, member, childInside⟩ := aboveIH branch
      exact ⟨child, Membership.mem_append.mpr (Or.inr member), childInside⟩

/-- Every leaf of a proper original box has positive width in every coordinate. -/
public theorem leaf_proper (partition : Partition box) (proper : box.Proper) {child : Box}
    (member : child ∈ partition.leaves) : child.Proper := by
  induction partition with
  | leaf parent =>
    cases member with
    | head => exact proper
    | tail _ impossible => nomatch impossible
  | split cut below above belowIH aboveIH =>
    change child ∈ below.leaves ++ above.leaves at member
    cases Membership.mem_append.mp member with
    | inl lower => exact belowIH (cut.below_proper proper) lower
    | inr upper => exact aboveIH (cut.above_proper proper) upper

/-- Distinct positions in the original leaf list have disjoint interiors. -/
public theorem interiors_disjoint (partition : Partition box) :
    partition.leaves.Pairwise
      (fun first last => ∀ point : Fin 3 → Rational,
        first.StrictContains point → last.StrictContains point → False) := by
  induction partition with
  | leaf parent => exact List.Pairwise.pairwise_singleton _ parent
  | split cut below above belowIH aboveIH =>
    apply List.Pairwise.pairwise_append belowIH aboveIH
    intro first firstMember last lastMember point firstInside lastInside
    have belowBound := (below.leaf_refines firstMember cut.direction).2
    have aboveBound := (above.leaf_refines lastMember cut.direction).1
    rw [cut.below_upper] at belowBound
    rw [cut.above_lower] at aboveBound
    exact not_lt_of_ge (aboveBound.trans (lastInside cut.direction).1.le)
      ((firstInside cut.direction).2.trans_le belowBound)

/-- A midpoint cut halves the lower child's selected width and preserves every other width. -/
private theorem midpoint_below_width (box : Box) (direction coordinate : Fin 3)
    (positive : (box.axis direction).lower < (box.axis direction).upper) :
    (((Cut.midpoint box direction positive).below).axis coordinate).width =
      if direction = coordinate then (1 / 2 : Rational) * (box.axis coordinate).width else
        (box.axis coordinate).width := by
  if equal : direction = coordinate then
    subst coordinate
    dsimp only [Cut.below, Cut.midpoint]
    rewrite [withAxis_same, ite_eq_left rfl]
    change ((box.axis direction).lower + (box.axis direction).upper) / 2 - (box.axis direction).lower =
      (1 / 2 : Rational) * ((box.axis direction).upper - (box.axis direction).lower)
    rewrite [Interval.Bisection.midpoint_sub_lower_eq_half_width]
    exact Fraction.Field.mul_comm _ _
  else
    dsimp only [Cut.below, Cut.midpoint]
    rewrite [withAxis_other _ _ _ _ (Ne.symm equal), ite_eq_right equal]
    rfl

/-- A midpoint cut halves the upper child's selected width and preserves every other width. -/
private theorem midpoint_above_width (box : Box) (direction coordinate : Fin 3)
    (positive : (box.axis direction).lower < (box.axis direction).upper) :
    (((Cut.midpoint box direction positive).above).axis coordinate).width =
      if direction = coordinate then (1 / 2 : Rational) * (box.axis coordinate).width else
        (box.axis coordinate).width := by
  if equal : direction = coordinate then
    subst coordinate
    dsimp only [Cut.above, Cut.midpoint]
    rewrite [withAxis_same, ite_eq_left rfl]
    change (box.axis direction).upper - ((box.axis direction).lower + (box.axis direction).upper) / 2 =
      (1 / 2 : Rational) * ((box.axis direction).upper - (box.axis direction).lower)
    rewrite [Interval.Bisection.upper_sub_midpoint_eq_half_width]
    exact Fraction.Field.mul_comm _ _
  else
    dsimp only [Cut.above, Cut.midpoint]
    rewrite [withAxis_other _ _ _ _ (Ne.symm equal), ite_eq_right equal]
    rfl

/-- Every listed bisection leaf has the original width halved once per occurrence of its axis.

A scheduled cut at a zero-width coordinate can be skipped since its
original width already equals one half of itself.
-/
public theorem bisect_leaf_width (schedule : List (Fin 3)) (parent child : Box) (coordinate : Fin 3)
    (member : child ∈ (bisect schedule parent).leaves) :
    (child.axis coordinate).width =
      (1 / 2 : Rational) ^ List.countItem schedule coordinate * (parent.axis coordinate).width := by
  induction schedule generalizing parent with
  | nil =>
    change child ∈ [parent] at member
    cases member with
    | head =>
      change _ = (1 / 2 : Rational) ^ 0 * _
      rewrite [pow_zero, one_mul]
      rfl
    | tail _ impossible => nomatch impossible
  | cons direction remaining ih =>
    have shortened : ∃ branch : Box, child ∈ (bisect remaining branch).leaves ∧
        (branch.axis coordinate).width = if direction = coordinate then
          (1 / 2 : Rational) * (parent.axis coordinate).width else (parent.axis coordinate).width := by
      if positive : (parent.axis direction).lower < (parent.axis direction).upper then
        rewrite [bisect, dite_eq_left positive] at member
        let cut := Cut.midpoint parent direction positive
        change child ∈ (bisect remaining cut.below).leaves ++ (bisect remaining cut.above).leaves at member
        cases Membership.mem_append.mp member with
        | inl below => exact ⟨cut.below, below, midpoint_below_width parent direction coordinate positive⟩
        | inr above => exact ⟨cut.above, above, midpoint_above_width parent direction coordinate positive⟩
      else
        rewrite [bisect, dite_eq_right positive] at member
        refine ⟨parent, member, ?_⟩
        if equal : direction = coordinate then
          subst coordinate
          have widthZero : (parent.axis direction).width = 0 := by
            have same := le_antisymm (parent.axis direction).valid
              (Fraction.Order.Arithmetic.le_of_not_gt_direct positive)
            unfold Interval.Bounds.width
            rewrite [same]
            ring1
          rewrite [ite_eq_left rfl, widthZero, mul_zero]
          rfl
        else
          exact (ite_eq_right equal).symm
    rcases shortened with ⟨branch, branchMember, width⟩
    if equal : direction = coordinate then
      have count : List.countItem (direction :: remaining) coordinate =
          List.countItem remaining coordinate + 1 := by
        change (if direction = coordinate then 1 else 0) + _ = _
        rewrite [ite_eq_left equal]
        exact Nat.add_comm _ _
      rewrite [ih branch branchMember, width, ite_eq_left equal, count, pow_succ]
      ring1
    else
      have count : List.countItem (direction :: remaining) coordinate = List.countItem remaining coordinate := by
        change (if direction = coordinate then 1 else 0) + _ = _
        rewrite [ite_eq_right equal]
        exact Nat.zero_add _
      rewrite [ih branch branchMember, width, ite_eq_right equal, count]
      rfl

/-- Run one midpoint split along each spatial axis in every round. -/
public def roundSchedule : Nat → List (Fin 3)
  | 0 => []
  | depth + 1 => [0, 1, 2] ++ roundSchedule depth

/-- Each complete midpoint round contributes one occurrence of every original direction. -/
private theorem count_roundSchedule (depth : Nat) (direction : Fin 3) :
    List.countItem (roundSchedule depth) direction = depth := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
    have roundCount : List.countItem ([0, 1, 2] : List (Fin 3)) direction = 1 := by
      refine Fin.cases (rfl) ?_ direction
      intro tail
      refine Fin.cases (rfl) ?_ tail
      intro final
      exact Fin.cases (rfl) (fun impossible => Fin.elim0 impossible) final
    change List.countItem ([0, 1, 2] ++ roundSchedule depth) direction = depth + 1
    rewrite [List.countItem_append, roundCount, ih]
    exact Nat.add_comm _ _

/-- Every original coordinate width has its common dyadic contraction after complete rounds. -/
public theorem round_leaf_width (depth : Nat) (parent child : Box) (coordinate : Fin 3)
    (member : child ∈ (bisect (roundSchedule depth) parent).leaves) :
    (child.axis coordinate).width = (1 / 2 : Rational) ^ depth * (parent.axis coordinate).width := by
  have exactWidth := bisect_leaf_width (roundSchedule depth) parent child coordinate member
  rewrite [count_roundSchedule] at exactWidth
  exact exactWidth

end Partition

namespace Partition

/-- Two coordinate intervals coincide or have disjoint interiors along that axis. -/
@[expose] public def AxisCompatible (first last : Interval.Bounds) : Prop :=
  first = last ∨ first.upper ≤ last.lower ∨ last.upper ≤ first.lower

/-- A rational bounds interval is determined by its endpoints. -/
private theorem bounds_eq {first last : Interval.Bounds}
    (lower : first.lower = last.lower) (upper : first.upper = last.upper) : first = last := by
  cases first
  cases last
  cases lower
  cases upper
  rfl

/-- Equal endpoint readings give two coincident coordinate intervals. -/
public theorem AxisCompatible.of_endpoints {first last : Interval.Bounds}
    (lower : first.lower = last.lower) (upper : first.upper = last.upper) : AxisCompatible first last :=
  Or.inl (bounds_eq lower upper)

/-- Synchronous bisections of matching parent coordinates keep that coordinate aligned on every leaf pair.

Cuts along the retained coordinate either descend into the same half or
separate at the common midpoint. Cuts on other axes leave the selected
coordinate unchanged in both children.
-/
public theorem bisect_axisCompatible (schedule : List (Fin 3)) (axis : Fin 3)
    {first last left right : Box} (firstProper : first.Proper) (lastProper : last.Proper)
    (same : first.axis axis = last.axis axis)
    (leftMember : left ∈ (bisect schedule first).leaves)
    (rightMember : right ∈ (bisect schedule last).leaves) :
    AxisCompatible (left.axis axis) (right.axis axis) := by
  induction schedule generalizing first last with
  | nil =>
    have left_eq : left = first := Membership.mem_singleton.mp leftMember
    have right_eq : right = last := Membership.mem_singleton.mp rightMember
    exact Or.inl ((congrArg (fun box : Box => box.axis axis) left_eq).trans
      (same.trans (congrArg (fun box : Box => box.axis axis) right_eq).symm))
  | cons direction rest next =>
    let firstCut := Cut.midpoint first direction (firstProper direction)
    let lastCut := Cut.midpoint last direction (lastProper direction)
    rw [bisect, dite_eq_left (firstProper direction)] at leftMember
    rw [bisect, dite_eq_left (lastProper direction)] at rightMember
    change left ∈ (bisect rest firstCut.below).leaves ++ (bisect rest firstCut.above).leaves at leftMember
    change right ∈ (bisect rest lastCut.below).leaves ++ (bisect rest lastCut.above).leaves at rightMember
    by_cases cutAxis : direction = axis
    · subst direction
      have contact : firstCut.value = lastCut.value := congrArg Interval.Bisection.midpoint same
      have below : firstCut.below.axis axis = lastCut.below.axis axis := by
        change (first.withAxis axis ((first.axis axis).leftChild firstCut.value firstCut.lower.le)).axis axis =
          (last.withAxis axis ((last.axis axis).leftChild lastCut.value lastCut.lower.le)).axis axis
        rw [withAxis_same, withAxis_same]
        have lower : (first.axis axis).lower = (last.axis axis).lower := congrArg Interval.Bounds.lower same
        exact bounds_eq lower contact
      have above : firstCut.above.axis axis = lastCut.above.axis axis := by
        change (first.withAxis axis ((first.axis axis).rightChild firstCut.value firstCut.upper.le)).axis axis =
          (last.withAxis axis ((last.axis axis).rightChild lastCut.value lastCut.upper.le)).axis axis
        rw [withAxis_same, withAxis_same]
        have upper : (first.axis axis).upper = (last.axis axis).upper := congrArg Interval.Bounds.upper same
        exact bounds_eq contact upper
      rcases Membership.mem_append.mp leftMember with leftBelow | leftAbove
      · rcases Membership.mem_append.mp rightMember with rightBelow | rightAbove
        · exact next (firstCut.below_proper firstProper) (lastCut.below_proper lastProper)
            below leftBelow rightBelow
        · have lower := ((bisect rest firstCut.below).leaf_refines leftBelow axis).2
          have upper := ((bisect rest lastCut.above).leaf_refines rightAbove axis).1
          rw [show (firstCut.below.axis axis).upper = firstCut.value from firstCut.below_upper, contact] at lower
          rw [show (lastCut.above.axis axis).lower = lastCut.value from lastCut.above_lower] at upper
          exact Or.inr (Or.inl (lower.trans upper))
      · rcases Membership.mem_append.mp rightMember with rightBelow | rightAbove
        · have lower := ((bisect rest lastCut.below).leaf_refines rightBelow axis).2
          have upper := ((bisect rest firstCut.above).leaf_refines leftAbove axis).1
          rw [show (lastCut.below.axis axis).upper = lastCut.value from lastCut.below_upper, ← contact] at lower
          rw [show (firstCut.above.axis axis).lower = firstCut.value from firstCut.above_lower] at upper
          exact Or.inr (Or.inr (lower.trans upper))
        · exact next (firstCut.above_proper firstProper) (lastCut.above_proper lastProper)
            above leftAbove rightAbove
    · have transverse : axis ≠ direction := fun per => cutAxis per.symm
      have firstBelow : firstCut.below.axis axis = first.axis axis :=
        withAxis_other first direction axis
          ((first.axis direction).leftChild firstCut.value firstCut.lower.le) transverse
      have firstAbove : firstCut.above.axis axis = first.axis axis :=
        withAxis_other first direction axis
          ((first.axis direction).rightChild firstCut.value firstCut.upper.le) transverse
      have lastBelow : lastCut.below.axis axis = last.axis axis :=
        withAxis_other last direction axis
          ((last.axis direction).leftChild lastCut.value lastCut.lower.le) transverse
      have lastAbove : lastCut.above.axis axis = last.axis axis :=
        withAxis_other last direction axis
          ((last.axis direction).rightChild lastCut.value lastCut.upper.le) transverse
      rcases Membership.mem_append.mp leftMember with leftLow | leftHigh
      · rcases Membership.mem_append.mp rightMember with rightLow | rightHigh
        · exact next (firstCut.below_proper firstProper) (lastCut.below_proper lastProper)
            (firstBelow.trans (same.trans lastBelow.symm)) leftLow rightLow
        · exact next (firstCut.below_proper firstProper) (lastCut.above_proper lastProper)
            (firstBelow.trans (same.trans lastAbove.symm)) leftLow rightHigh
      · rcases Membership.mem_append.mp rightMember with rightLow | rightHigh
        · exact next (firstCut.above_proper firstProper) (lastCut.below_proper lastProper)
            (firstAbove.trans (same.trans lastBelow.symm)) leftHigh rightLow
        · exact next (firstCut.above_proper firstProper) (lastCut.above_proper lastProper)
            (firstAbove.trans (same.trans lastAbove.symm)) leftHigh rightHigh

end Partition

end Purelib.Geometry.Space.Box
