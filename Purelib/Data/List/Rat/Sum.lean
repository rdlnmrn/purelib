module
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic

import Purelib.Data.Rat.Fraction.Field
public import Purelib.Data.Rat.Fraction.Order
import Purelib.Tactic.Ring
import Purelib.Algebra.NatCast

section
/-!
# Uniform bounds for finite rational list sums

Every retained mapped occurrence is bounded by the same rational ceiling.
Structural recursion preserves the original list and its multiplicity.
-/

public section

namespace Purelib.Data.List.Rat

open Purelib.Algebra

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction

open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Bounds.Abs

/-- Two finite folds are close when their actual corresponding entries pay the supplied local errors. -/
theorem sum_sub_le {Item : Type} (first last error : Item → Rational) :
    ∀ items : List Item, (∀ item ∈ items, Fraction.abs (first item - last item) ≤ error item) →
      Fraction.abs ((items.map first).sum - (items.map last).sum) ≤ (items.map error).sum
  | [], _ => by
      change Fraction.abs ((0 : Rational) - 0) ≤ 0
      decide +kernel
  | head :: tail, paid => by
      let a := (tail.map first).sum
      let b := (tail.map last).sum
      change Fraction.abs ((first head + a) - (last head + b)) ≤ error head + _
      rw [show (first head + a) - (last head + b) = (first head - last head) + (a - b) by ring1]
      exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
        (paid head (List.Mem.head _)) (sum_sub_le first last error tail
          (fun item member => paid item (List.Mem.tail head member))))

/-- Bound a finite rational sum by its number of entries times a common upper bound.

Each retained input occurrence must satisfy the displayed weak bound. The estimate
includes repeated entries and uses direct finite rational addition inequalities. -/
theorem sum_map_le_length_mul_of_bounded {β : Type}
    (items : List β) (value : β → Rational) (ceiling : Rational)
    (bounded : ∀ item, item ∈ items → value item ≤ ceiling) :
    (items.map value).sum ≤ (items.length : Rational) * ceiling := by
  induction items with
  | nil =>
      simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero,
        zero_mul]
      exact le_rfl
  | cons item remaining inductionHypothesis =>
      have tailBounded : ∀ candidate, candidate ∈ remaining →
          value candidate ≤ ceiling := by
        intro candidate member
        exact bounded candidate (List.mem_cons_of_mem item member)
      simp only [List.map_cons, List.sum_cons, List.length_cons,
        NatCast.add, Nat.cast_one]
      calc
        value item + (remaining.map value).sum ≤
            ceiling + (remaining.length : Rational) * ceiling :=
          Arithmetic.add_le_add_direct
            (bounded item List.mem_cons_self)
            (inductionHypothesis tailBounded)
        _ = ((remaining.length : Rational) + 1) * ceiling := by ring1
end Purelib.Data.List.Rat

end
