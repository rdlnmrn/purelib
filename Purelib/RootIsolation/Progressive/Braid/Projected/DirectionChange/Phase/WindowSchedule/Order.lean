module

public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Phase.WindowSchedule
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Algebraic phase membership on either side of a paid original window split -/

namespace Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.PhaseOrder.WindowSchedule

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Fin.Product
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)

universe u
variable {Item : Type u} {source : Item → GeometricApproximation} {input : List Item}
  {count : Nat} {boxes : Fin count → Box} {first last : Rational} {events : Events boxes first last}
  {parent : Block events} {split : parent.Split}
  {pair : Item → Fin (count * count)}
  {crossing : (item : Item) → Crossing first last (boxes (Code.left (pair item))) (boxes (Code.right (pair item)))}
  (found : ∀ item, events.get (pair item) = .crossing (crossing item))
  (active : ∀ item, pair item ∈ parent.indices)
  (inWindow : ∀ item stage, (crossing item).window.Contains ((source item).sample stage).re)

/-- Two of the original windows on opposite sides of a quiet cut pay a strict named phase comparison. -/
private def windowEarlier {before after : Item} {cut : Rational}
    (left : (crossing before).window.upper < cut) (right : cut < (crossing after).window.lower) :
    Earlier (source before) (source after) where
  stage := 0
  gap := (crossing after).window.lower - (crossing before).window.upper
  positive := Arithmetic.sub_pos_direct (left.trans right)
  lower := fun {index} _ => Arithmetic.sub_le_sub_direct (inWindow after index).1 (inWindow before index).2

include found active inWindow

/-- A paid left representative places every member of its exact original phase class on the same side. -/
private theorem memberLeft (group : Group source)
    (representative : pair group.representative ∈ split.left.indices) {item : Item}
    (member : item ∈ group.members) : pair item ∈ split.left.indices := by
  have away := (events.quietCut_spec split.quiet).2 (pair item)
  rw [found item] at away
  rcases away with before | after
  · exact (split.left.mem_indices (found item)).mpr ⟨((parent.mem_indices (found item)).mp (active item)).1, before⟩
  · have earlier := windowEarlier inWindow
      ((split.left.mem_indices (found group.representative)).mp representative).2 after
    obtain ⟨same⟩ := group.agrees member
    exact (earlier.rejects ⟨same.symm⟩).elim

/-- A paid right representative places every member of its exact original phase class on the same side. -/
private theorem memberRight (group : Group source)
    (representative : pair group.representative ∈ split.right.indices) {item : Item}
    (member : item ∈ group.members) : pair item ∈ split.right.indices := by
  have away := (events.quietCut_spec split.quiet).2 (pair item)
  rw [found item] at away
  rcases away with before | after
  · have earlier := windowEarlier inWindow before
      ((split.right.mem_indices (found group.representative)).mp representative).1
    exact (earlier.rejects (group.agrees member)).elim
  · exact (split.right.mem_indices (found item)).mpr ⟨after, ((parent.mem_indices (found item)).mp (active item)).2⟩

variable {classes : Sorted source input} {border : Fin classes.groups.length}

/-- Every class through the paid left representative stays in the exact original left collar. -/
public theorem mem_left_of_representative
    (paid : pair (classes.groups.get border).representative ∈ split.left.indices)
    (index : Fin classes.groups.length) (before : index.val ≤ border.val)
    {item : Item} (member : item ∈ (classes.groups.get index).members) : pair item ∈ split.left.indices := by
  apply memberLeft found active inWindow (classes.groups.get index) ?_ member
  cases Nat.lt_or_eq_of_le before with
  | inl earlier =>
    let original := (classes.groups.get index).representative
    let adjacent := (classes.groups.get border).representative
    have ordered := classes.separation.between index border earlier
    have laterWindow := ((split.left.mem_indices (found adjacent)).mp paid).2
    have laterSample := (inWindow adjacent ordered.stage).2.trans_lt laterWindow
    exact split.mem_left (found original) (active original) (inWindow original ordered.stage)
      ((ordered.order (Nat.le_refl _)).trans laterSample)
  | inr same =>
    have sameIndex : index = border := Fin.eq_of_val_eq same
    rw [sameIndex]
    exact paid

/-- Every class from the paid right representative stays in the exact original right collar. -/
public theorem mem_right_of_representative
    (paid : pair (classes.groups.get border).representative ∈ split.right.indices)
    (index : Fin classes.groups.length) (after : border.val ≤ index.val)
    {item : Item} (member : item ∈ (classes.groups.get index).members) : pair item ∈ split.right.indices := by
  apply memberRight found active inWindow (classes.groups.get index) ?_ member
  cases Nat.lt_or_eq_of_le after with
  | inl later =>
    let original := (classes.groups.get index).representative
    let adjacent := (classes.groups.get border).representative
    have ordered := classes.separation.between border index later
    have earlierWindow := ((split.right.mem_indices (found adjacent)).mp paid).1
    have earlierSample := earlierWindow.trans_le (inWindow adjacent ordered.stage).1
    exact split.mem_right (found original) (active original) (inWindow original ordered.stage)
      (earlierSample.trans (ordered.order (Nat.le_refl _)))
  | inr same =>
    have sameIndex : border = index := Fin.eq_of_val_eq same
    rw [← sameIndex]
    exact paid

end Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.PhaseOrder.WindowSchedule
