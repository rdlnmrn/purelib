module

public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Data.List.OfFn.Basic

/-! # Signed exterior turns of original ordered sector fans -/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Lifted

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List

/-- The signed exterior complements of the original sectors sum to their half-turn units minus their opening.

Each complement uses the same positive parameter and the actual inverse of
its sector turn. The identity retains all winding in the original sector
sum.
-/
theorem sum_half_complements {parameter : Rational} {Item : Type*} (positive : 0 < parameter)
    (sectors : Item → Lifted parameter) (items : List Item) :
    sum positive (fun item => compose (halfTurn positive) (sectors item).inverse) items =
      compose (naturalMultiple (halfTurn positive) items.length) (sum positive sectors items).inverse := by
  rewrite [sum_compose, sum_constant, ← inverse_sum]
  rfl

/-- An ordered closed star contributes its corner half turns minus one full turn.

The signed corners come from the retained positive sectors. Actual
cyclic endpoint incidence and the unique half-open cut derive the
complete full-turn angle of the same original word.
-/
theorem sum_half_complements_of_closed_cut {parameter : Rational} {Item : Type*} (positive : 0 < parameter)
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
    sum positive (fun item => compose (halfTurn positive) (positiveTurn positive (directions item)).inverse) items =
      compose (naturalMultiple (halfTurn positive) items.length) (fullTurn positive).inverse := by
  rewrite [sum_half_complements, sum_positive_turns_of_unique_cut positive directions initial terminal next
    items ordering joined products proper distinct selected selectedMember selectedInside unique]
  rfl

/-- An ordered open star contributes the true signed endpoint complement and one half turn per internal seam.

The retained fan starts at its included cut and ends on a distinct
original terminal direction. Its complete positive opening can pass a half
turn, in which case the endpoint complement is a negative exterior turn.
-/
theorem sum_half_complements_of_open_cut {parameter : Rational} {Item : Type*} {count : Nat}
    (positive : 0 < parameter) (directions initial terminal : Item → Direction parameter)
    (items : Fin (count + 1) → Item)
    (joined : ∀ index : Fin count, initial (items index.succ) = terminal (items index.castSucc))
    (products : ∀ index, Direction.multiply positive (initial (items index)) (directions (items index)) =
      terminal (items index))
    (proper : ∀ index, 0 < Direction.cross (initial (items index)) (terminal (items index)))
    (initialOriginal : initial (items 0) = Direction.one) (distinct : (List.ofFn items).Nodup)
    (endDistinct : terminal (items (Fin.last count)) ≠ Direction.one)
    (selected : Item) (selectedMember : selected ∈ List.ofFn items)
    (selectedInside : 0 ≤ Direction.cross (initial selected) Direction.one ∧
      0 < Direction.cross Direction.one (terminal selected))
    (unique : ∀ item ∈ List.ofFn items, 0 ≤ Direction.cross (initial item) Direction.one ∧
      0 < Direction.cross Direction.one (terminal item) → item = selected) :
    sum positive (fun item => compose (halfTurn positive) (positiveTurn positive (directions item)).inverse)
      (List.ofFn items) =
      compose (naturalMultiple (halfTurn positive) count)
        (compose (halfTurn positive) (positiveTurn positive (terminal (items (Fin.last count)))).inverse) := by
  have opening := sum_positive_turns_open_of_unique_cut positive directions initial terminal items
    joined products proper initialOriginal distinct selected selectedMember selectedInside unique
  have before := (Direction.one_before_iff _).mpr endDistinct
  rewrite [ite_eq_left before] at opening
  change _ = compose _ (zero positive) at opening
  rewrite [compose_zero] at opening
  rewrite [sum_half_complements, opening, OfFn.Basic.length_ofFn]
  exact compose_assoc _ _ _

end Purelib.Geometry.Rational.Plane.Turn.Lifted
