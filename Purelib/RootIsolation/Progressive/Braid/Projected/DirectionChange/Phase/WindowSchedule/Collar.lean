module

public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Phase.WindowSchedule.Order
import Purelib.Tactic.QuotientFreeOmega

/-! # Recover the original collar of one phase class from its paid neighboring cuts -/

namespace Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.PhaseOrder.WindowSchedule

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Fin.Product
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)

universe u
variable {Item : Type u} {source : Item → GeometricApproximation} {input : List Item}
  {count : Nat} {boxes : Fin count → Box} {first last : Rational} {events : Events boxes first last}
  {parent : Block events} {pair : Item → Fin (count * count)}
  {crossing : (item : Item) → Crossing first last (boxes (Code.left (pair item))) (boxes (Code.right (pair item)))}
  {classes : Sorted source input}

/-- One already paid split and the two exact original adjacent representatives that it separates. -/
public abbrev PaidSplit (parent : Block events) (pair : Item → Fin (count * count))
    (classes : Sorted source input) (gap : Fin (classes.groups.length - 1)) :=
  {split : parent.Split //
    pair (classes.groups.get (left gap)).representative ∈ split.left.indices ∧
      pair (classes.groups.get (right gap)).representative ∈ split.right.indices}

set_option genInjectivity false in
/-- A strictly located original collar keeps exactly its selected simultaneous class. -/
public structure ClassCollar (parent : Block events) (pair : Item → Fin (count * count))
    (classes : Sorted source input) (center : Fin classes.groups.length) where
  /-- The actual subcollar of the original event table and interpolation. -/
  block : Block events
  /-- Both of its cuts lie in the original parent collar. -/
  contained : parent.interval.lower ≤ block.interval.lower ∧ block.interval.upper ≤ parent.interval.upper
  /-- Each original class occurrence stays in this collar precisely when it belongs to the displayed class. -/
  classifies : ∀ index : Fin classes.groups.length, ∀ {item : Item}, item ∈ (classes.groups.get index).members →
    (pair item ∈ block.indices ↔ index = center)

variable (found : ∀ item, events.get (pair item) = .crossing (crossing item))
  (active : ∀ item, pair item ∈ parent.indices)
  (inWindow : ∀ item stage, (crossing item).window.Contains ((source item).sample stage).re)

include found active inWindow in
/-- A paid cut places precisely the earlier classes on its left side. -/
public theorem paid_mem_left {gap : Fin (classes.groups.length - 1)}
    (paid : PaidSplit parent pair classes gap)
    (index : Fin classes.groups.length) {item : Item} (member : item ∈ (classes.groups.get index).members) :
    pair item ∈ paid.val.left.indices ↔ index.val ≤ (left gap).val := by
  constructor
  · intro present
    by_cases early : index.val ≤ (left gap).val
    · exact early
    · have after : (right gap).val ≤ index.val := Nat.lt_of_not_ge early
      exact (paid.val.disjoint (found item) present
        (mem_right_of_representative found active inWindow paid.property.2 index after member)).elim
  · exact fun before => mem_left_of_representative found active inWindow paid.property.1 index before member

include found active inWindow in
/-- A paid cut places precisely the later classes on its right side. -/
public theorem paid_mem_right {gap : Fin (classes.groups.length - 1)}
    (paid : PaidSplit parent pair classes gap)
    (index : Fin classes.groups.length) {item : Item} (member : item ∈ (classes.groups.get index).members) :
    pair item ∈ paid.val.right.indices ↔ (right gap).val ≤ index.val := by
  constructor
  · intro present
    by_cases later : (right gap).val ≤ index.val
    · exact later
    · have before : index.val ≤ (left gap).val := Nat.le_of_lt_succ (Nat.lt_of_not_ge later)
      exact (paid.val.disjoint (found item)
        (mem_left_of_representative found active inWindow paid.property.1 index before member) present).elim
  · exact fun after => mem_right_of_representative found active inWindow paid.property.2 index after member

namespace ClassCollar

/-- With one exact phase class the original parent collar already isolates every occurrence of that class. -/
public def only (one : classes.groups.length = 1) (center : Fin classes.groups.length) :
    ClassCollar parent pair classes center :=
  ⟨parent, ⟨le_rfl, le_rfl⟩, fun index {item} _ =>
    ⟨fun _ => Fin.ext (by have firstBound := index.isLt; have lastBound := center.isLt; omega0),
      fun _ => active item⟩⟩

/-- The first class keeps the old lower cut and its paid adjacent upper cut. -/
public def initial {gap : Fin (classes.groups.length - 1)}
    (paid : PaidSplit parent pair classes gap) (firstGap : gap.val = 0) :
    ClassCollar parent pair classes (left gap) :=
  ⟨paid.val.left, ⟨le_rfl, paid.val.interior.2.le⟩, fun index {item} member =>
    (paid_mem_left found active inWindow paid index member).trans
      ⟨fun before => Fin.ext (by change index.val = gap.val; change index.val ≤ gap.val at before; omega0),
        fun same => (congrArg Fin.val same).le⟩⟩

/-- The last class keeps its paid adjacent lower cut and the old upper cut. -/
public def terminal {gap : Fin (classes.groups.length - 1)} (paid : PaidSplit parent pair classes gap)
    (lastGap : (right gap).val + 1 = classes.groups.length) : ClassCollar parent pair classes (right gap) :=
  ⟨paid.val.right, ⟨paid.val.interior.1.le, le_rfl⟩, fun index {item} member =>
    (paid_mem_right found active inWindow paid index member).trans
      ⟨fun after => Fin.ext (by have bounded := index.isLt; omega0),
        fun same => (congrArg Fin.val same.symm).le⟩⟩

include found active inWindow in
/-- The two paid adjacent boundaries keep the same middle representative and exactly its class. -/
public def middle {before after : Fin (classes.groups.length - 1)}
    (lower : PaidSplit parent pair classes before) (upper : PaidSplit parent pair classes after)
    (together : right before = left after) : ClassCollar parent pair classes (right before) := by
  let center := right before
  have past : pair (classes.groups.get center).representative ∈ lower.val.right.indices := lower.property.2
  have future : pair (classes.groups.get center).representative ∈ upper.val.left.indices :=
    Eq.mpr (congrArg (fun index : Fin classes.groups.length =>
      pair (classes.groups.get index).representative ∈ upper.val.left.indices) together) upper.property.1
  have ordered := lower.val.lt_of_common upper.val (found (classes.groups.get center).representative) past future
  let block := lower.val.between upper.val ordered
  refine ⟨block, ⟨lower.val.interior.1.le, upper.val.interior.2.le⟩, ?_⟩
  intro index item member
  have sides := lower.val.mem_between upper.val ordered (found item)
  have leftSide := paid_mem_right found active inWindow lower index member
  have rightSide := paid_mem_left found active inWindow upper index member
  have sameValue := congrArg Fin.val together
  exact sides.trans
    ⟨fun both => Fin.ext (Nat.le_antisymm (Nat.le_trans (rightSide.mp both.2) sameValue.symm.le) (leftSide.mp both.1)),
      fun same => ⟨leftSide.mpr (congrArg Fin.val same.symm).le,
        rightSide.mpr ((congrArg Fin.val same).trans sameValue).le⟩⟩

end ClassCollar

set_option genInjectivity false in
/-- A class remains unresolved at this original adjacent gap and the exact cached attempt is still available. -/
public structure MissingCut (schedule : WindowSchedule parent pair crossing classes)
    (center : Fin classes.groups.length) where
  /-- The precise adjacent gap in the already materialized schedule. -/
  gap : Fin (classes.groups.length - 1)
  /-- This attempt neighbors the displayed class. -/
  adjacent : left gap = center ∨ right gap = center
  /-- The original attempt has no paid split. Its full result remains in the schedule. -/
  unpaid : (schedule.get gap).paid? = none

include found active inWindow in
/-- Locate the selected class using the same original paid splits on both neighboring gaps. -/
public def locateClass (schedule : WindowSchedule parent pair crossing classes)
    (center : Fin classes.groups.length) :
    ClassCollar parent pair classes center ⊕ MissingCut schedule center := by
  if one : classes.groups.length = 1 then
    exact .inl (ClassCollar.only active one center)
  else if initial : center.val = 0 then
    let after : Fin (classes.groups.length - 1) := ⟨center.val, by have bounded := center.isLt; omega0⟩
    have after_eq : left after = center := Fin.ext rfl
    match selected : (schedule.get after).paid? with
    | none => exact .inr ⟨after, .inl after_eq, selected⟩
    | some upper => exact .inl (after_eq ▸ ClassCollar.initial found active inWindow upper initial)
  else
    let before : Fin (classes.groups.length - 1) :=
      ⟨center.val - 1, by have bounded := center.isLt; omega0⟩
    have before_eq : right before = center := Fin.ext (by change center.val - 1 + 1 = center.val; omega0)
    match selected : (schedule.get before).paid? with
    | none => exact .inr ⟨before, .inr before_eq, selected⟩
    | some lower =>
      if terminal : center.val + 1 = classes.groups.length then
        exact .inl (before_eq ▸ ClassCollar.terminal found active inWindow lower
          ((congrArg (fun index => index.val + 1) before_eq).trans terminal))
      else
        let after : Fin (classes.groups.length - 1) := ⟨center.val, by have bounded := center.isLt; omega0⟩
        have after_eq : left after = center := Fin.ext rfl
        match selected : (schedule.get after).paid? with
        | none => exact .inr ⟨after, .inl after_eq, selected⟩
        | some upper => exact .inl (before_eq ▸ ClassCollar.middle found active inWindow lower upper
            (before_eq.trans after_eq.symm))

end Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.PhaseOrder.WindowSchedule
