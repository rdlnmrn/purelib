module

public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Phase.Order
public import Purelib.Data.List.Permutation
import Purelib.Data.List.Membership
import Purelib.Data.List.Map
import Purelib.Data.List.Pairwise
public import Purelib.Data.Rat.Fraction.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Nat.Order
import Purelib.Tactic.Ring

/-! # Sort original crossing occurrences into simultaneous classes

Insertion compares original phase programs. Equal phases keep every
occurrence inside one class; strict comparisons order the representatives.
The output carries the exact input-list permutation and the original
named comparisons for all members of a class.
-/

namespace Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.PhaseOrder

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

universe u
variable {Item : Type u} {source : Item → GeometricApproximation}

set_option genInjectivity false in
/-- A class retains its original representative and the named equality of each occurrence. -/
public structure Group (source : Item → GeometricApproximation) where
  /-- A literal original occurrence selected as representative. -/
  representative : Item
  /-- Every occurrence carries its actual comparison to the same literal representative. -/
  entries : List ((item : Item) ×
    NamedEquivalent (source item).toApproximation.toNamed (source representative).toApproximation.toNamed)
  /-- The selected representative occurs in the class. -/
  present : representative ∈ entries.map Sigma.fst

namespace Group

/-- The indexed original occurrences retained with the same phase representative. -/
@[expose] public def members (group : Group source) : List Item := group.entries.map Sigma.fst

/-- A singleton class retains its exact original occurrence. -/
@[expose] public def single (source : Item → GeometricApproximation) (item : Item) : Group source where
  representative := item
  entries := [⟨item, NamedEquivalent.refl (source item).toApproximation.toNamed⟩]
  present := List.Mem.head []

/-- Insert a simultaneous occurrence without changing the group's selected original representative. -/
@[expose] public def add (group : Group source) (item : Item)
    (equivalent : NamedEquivalent (source item).toApproximation.toNamed
      (source group.representative).toApproximation.toNamed) : Group source where
  representative := group.representative
  entries := ⟨item, equivalent⟩ :: group.entries
  present := List.Mem.tail _ group.present

/-- A reported member carries the same original phase as its literal representative. -/
public theorem agrees (group : Group source) {item : Item} (present : item ∈ group.members) :
    Nonempty (NamedEquivalent (source item).toApproximation.toNamed
      (source group.representative).toApproximation.toNamed) := by
  obtain ⟨entry, _, same⟩ := Map.mem_map.mp present
  exact ⟨same ▸ entry.2⟩

/-- Members of strictly ordered classes cannot be operationally equivalent. -/
public theorem distinct {a b : Group source}
    (ordered : Earlier (source a.representative) (source b.representative))
    {first second : Item} (atA : first ∈ a.members) (atB : second ∈ b.members) :
    ¬ Nonempty (NamedEquivalent (source first).toApproximation.toNamed (source second).toApproximation.toNamed) := by
  intro ⟨same⟩
  obtain ⟨aSame⟩ := a.agrees atA
  obtain ⟨bSame⟩ := b.agrees atB
  exact ordered.rejects ⟨aSame.symm.trans (same.trans bSame)⟩

end Group

set_option genInjectivity false in
/-- All strictly ordered representatives share a positive late-stage gap. -/
public structure Separation (source : Item → GeometricApproximation) (groups : List (Group source)) where
  /-- The stage paying every strict gap in the retained list. -/
  stage : Nat
  /-- The minimum positive gap from the insertion comparisons. -/
  gap : Rational
  /-- The common gap is strictly positive. -/
  positive : 0 < gap
  /-- The same rational floor applies to every ordered pair at all later stages. -/
  lower : ∀ {index : Nat}, stage ≤ index → groups.Pairwise (fun left right =>
    gap ≤ ((source right.representative).sample index).re - ((source left.representative).sample index).re)

namespace Separation

/-- Lower the paid gap in each ordered relation of the same group list. -/
private theorem weaken {groups : List (Group source)} {index : Nat} {oldGap gap : Rational}
    (bound : gap ≤ oldGap) (separated : groups.Pairwise (fun left right =>
      oldGap ≤ ((source right.representative).sample index).re - ((source left.representative).sample index).re)) :
    groups.Pairwise (fun left right =>
      gap ≤ ((source right.representative).sample index).re - ((source left.representative).sample index).re) := by
  induction separated with
  | nil => exact .nil
  | cons head _ tail => exact .cons (fun other present => bound.trans (head other present)) tail

/-- Discard the first group while keeping the same computed stage and gap. -/
private def tail {head : Group source} {rest : List (Group source)}
    (separation : Separation source (head :: rest)) : Separation source rest :=
  ⟨separation.stage, separation.gap, separation.positive,
    fun later => (List.pairwise_cons.mp (separation.lower later)).2⟩

/-- Recover signed order from the original computed certificate at two increasing indices. -/
public def between {groups : List (Group source)} (separation : Separation source groups)
    (first last : Fin groups.length) (increasing : first.val < last.val) :
    Earlier (source (groups.get first).representative) (source (groups.get last).representative) :=
  ⟨separation.stage, separation.gap, separation.positive, fun later =>
    Pairwise.pairwise_getElem (separation.lower later) first.val last.val first.isLt last.isLt increasing⟩

/-- Recover the original proposition-valued all-pairs signed order. -/
private theorem ordered {groups : List (Group source)} (separation : Separation source groups) :
    groups.Pairwise (fun left right => Nonempty (Earlier (source left.representative)
      (source right.representative))) := by
  induction groups with
  | nil => exact .nil
  | cons head rest infer =>
    apply List.Pairwise.cons
    · intro other found
      exact ⟨⟨separation.stage, separation.gap, separation.positive,
        fun later => (List.pairwise_cons.mp (separation.lower later)).1 other found⟩⟩
    · exact infer separation.tail

end Separation

set_option genInjectivity false in
/-- A sorted output retains the complete original occurrences and strict class order. -/
public structure Sorted (source : Item → GeometricApproximation) (input : List Item) where
  /-- The strictly ordered simultaneous classes. -/
  groups : List (Group source)
  /-- The stage and positive common gap computed during the original insertion sort. -/
  separation : Separation source groups
  /-- The flattened classes preserve exactly the original input occurrences and multiplicities. -/
  permutation : List.Perm input (groups.flatMap Group.members)

/-- Each earlier representative has a signed gap from every later representative. -/
public theorem Sorted.ordered {input : List Item} (sorted : Sorted source input) :
    sorted.groups.Pairwise (fun left right => Nonempty (Earlier (source left.representative)
      (source right.representative))) :=
  sorted.separation.ordered

/-- Adding a positive second displacement preserves a floor on the first. -/
private theorem extendGap {gap first middle last : Rational}
    (paid : gap ≤ middle - first) (ordered : 0 ≤ last - middle) : gap ≤ last - first := by
  have combined := (Arithmetic.add_le_add_direct paid ordered).trans_eq (by ring1 : _ = last - first)
  have neutral : gap = gap + 0 := by ring1
  exact neutral.le.trans combined

/-- Input lists with at most one representative have no strict gaps to pay. -/
private theorem onePositive : (0 : Rational) < 1 := by decide +kernel

/-- Insert one original occurrence while retaining order and the origin of every class representative. -/
private def insert (compare : ∀ left right, PhaseOrder (source left) (source right)) (item : Item) :
    (groups : List (Group source)) →
    Separation source groups →
    {result : Sorted source (item :: groups.flatMap Group.members) //
      ∀ group ∈ result.groups, group.representative = item ∨
        ∃ original ∈ groups, group.representative = original.representative}
  | [], _ => by
    let group := Group.single source item
    refine ⟨⟨[group], ⟨0, 1, onePositive, fun _ => Pairwise.pairwise_singleton _ _⟩,
      Permutation.refl [item]⟩, ?_⟩
    · intro selected found
      rw [Membership.mem_singleton.mp found]
      exact Or.inl rfl
  | head :: tail, sorted => by
    cases compare item head.representative with
    | earlier paid =>
      let group := Group.single source item
      let gap := min paid.gap sorted.gap
      refine ⟨⟨group :: head :: tail, ⟨max paid.stage sorted.stage, gap,
        Basic.lt_min paid.positive sorted.positive, ?_⟩, ?_⟩, ?_⟩
      · intro index later
        have paidLater := (Data.Nat.Order.le_max_left paid.stage sorted.stage).trans later
        have oldLater := (Data.Nat.Order.le_max_right paid.stage sorted.stage).trans later
        have old := sorted.lower oldLater
        apply List.Pairwise.cons ?_ (Separation.weaken (Basic.min_le_right paid.gap sorted.gap) old)
        intro other existing
        have lower := (Basic.min_le_left paid.gap sorted.gap).trans (paid.lower paidLater)
        rcases Membership.mem_cons.mp existing with same | inTail
        · exact same ▸ lower
        · exact extendGap lower
            (sorted.positive.le.trans ((List.pairwise_cons.mp old).1 other inTail))
      · exact Permutation.refl _
      · intro selected found
        rcases Membership.mem_cons.mp found with same | original
        · exact Or.inl (by rw [same]; rfl)
        · exact Or.inr ⟨selected, original, rfl⟩
    | simultaneous same =>
      let group := head.add item same
      refine ⟨⟨group :: tail, ⟨sorted.stage, sorted.gap, sorted.positive, ?_⟩, Permutation.refl _⟩, ?_⟩
      · intro index later
        have old := List.pairwise_cons.mp (sorted.lower later)
        exact .cons old.1 old.2
      · intro selected found
        rcases Membership.mem_cons.mp found with sameHead | later
        · exact Or.inr ⟨head, List.Mem.head _, by rw [sameHead]; rfl⟩
        · exact Or.inr ⟨selected, List.Mem.tail _ later, rfl⟩
    | later paid =>
      let result := insert compare item tail sorted.tail
      let step := result.val.separation
      let oldStage := max paid.stage sorted.stage
      let oldGap := min paid.gap sorted.gap
      let gap := min oldGap step.gap
      refine ⟨⟨head :: result.val.groups, ⟨max oldStage step.stage, gap,
        Basic.lt_min (Basic.lt_min paid.positive sorted.positive) step.positive, ?_⟩, ?_⟩, ?_⟩
      · intro index later
        have oldLater := (Data.Nat.Order.le_max_left oldStage step.stage).trans later
        have stepLater := (Data.Nat.Order.le_max_right oldStage step.stage).trans later
        have paidLater := (Data.Nat.Order.le_max_left paid.stage sorted.stage).trans oldLater
        have headLater := (Data.Nat.Order.le_max_right paid.stage sorted.stage).trans oldLater
        have oldPaid := Basic.min_le_left oldGap step.gap
        apply List.Pairwise.cons ?_ (Separation.weaken (Basic.min_le_right oldGap step.gap) (step.lower stepLater))
        intro other found
        rcases result.property other found with inserted | original
        · have lower := oldPaid.trans ((Basic.min_le_left paid.gap sorted.gap).trans (paid.lower paidLater))
          exact inserted ▸ lower
        · obtain ⟨previous, inTail, same⟩ := original
          have readback := (List.pairwise_cons.mp (sorted.lower headLater)).1 previous inTail
          exact same ▸ (oldPaid.trans ((Basic.min_le_right paid.gap sorted.gap).trans readback))
      · change List.Perm (item :: (head.members ++ tail.flatMap Group.members))
          (head.members ++ result.val.groups.flatMap Group.members)
        exact (Permutation.move_head item head.members (tail.flatMap Group.members)).trans
          (Permutation.append_left head.members result.val.permutation)
      · intro selected found
        rcases Membership.mem_cons.mp found with atHead | inTail
        · exact Or.inr ⟨head, List.Mem.head _, congrArg Group.representative atHead⟩
        · exact (result.property selected inTail).imp id (fun ⟨previous, found, same⟩ =>
            ⟨previous, List.Mem.tail _ found, same⟩)

/-- Sort the supplied original occurrences using their exact phase comparisons. -/
public def sort (compare : ∀ left right, PhaseOrder (source left) (source right)) :
    (input : List Item) → Sorted source input
  | [] => ⟨[], ⟨0, 1, onePositive, fun _ => .nil⟩, List.Perm.nil⟩
  | head :: tail =>
    let retained := sort compare tail
    let result := (insert compare head retained.groups retained.separation).val
    ⟨result.groups, result.separation, (List.Perm.cons head retained.permutation).trans result.permutation⟩

end Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.PhaseOrder
