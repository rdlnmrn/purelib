module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid
public import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Data.List.Append
import Purelib.Data.List.Flatten
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Payments for selected original grid squares

The ordered grid selection is counted against any list of occurrences. The
latter may repeat original indices, including those produced by clamping.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid

open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum coordinateSum_map_const)

/-- The original Cartesian index table is duplicate-free. -/
theorem squares_unique (n : Nat) : (squares n).Nodup := by
  let indices : List (Fin n) := List.ofFn fun i => i
  let fiber := fun i : Fin n => List.ofFn fun j : Fin n => (i, j)
  have rowsEq : (List.ofFn fun i : Fin n => fiber i) = indices.map fiber := by
    have mapped := OfFn.Basic.map_ofFn (function := fun i : Fin n => i) (transform := fiber)
    change indices.map fiber = (List.ofFn fun i : Fin n => fiber i) at mapped
    exact mapped.symm
  change (List.ofFn fun i : Fin n => fiber i).flatten |>.Nodup
  rw [rowsEq, ← Flatten.flatMap_eq]
  apply Nodup.flatMap fiber
    (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ equal => equal))
  · intro i _
    apply OfFn.Nodup.nodup_ofFn_of_injective
    intro j k equal
    exact congrArg Prod.snd equal
  · intro first _ second _ distinct pair firstMember secondMember
    obtain ⟨j, firstEq⟩ := OfFn.Basic.mem_ofFn.mp firstMember
    obtain ⟨k, secondEq⟩ := OfFn.Basic.mem_ofFn.mp secondMember
    exact distinct (congrArg Prod.fst (firstEq.trans secondEq.symm))

/-- A duplicate-free list included in a possibly repeated list has no greater length. -/
private theorem length_le_occurrences {α : Type} :
    ∀ {chosen : List α}, chosen.Nodup → ∀ {carrier : List α},
      (∀ value ∈ chosen, value ∈ carrier) → chosen.length ≤ carrier.length
  | [], _, _, _ => Nat.zero_le _
  | head :: tail, unique, carrier, contained => by
      obtain ⟨before, after, split⟩ := Membership.split_of_mem (contained head List.mem_cons_self)
      have tailContained : ∀ value ∈ tail, value ∈ before ++ after := by
        intro value member
        have occurrence := contained value (List.mem_cons_of_mem head member)
        rw [split] at occurrence
        rcases Membership.mem_append.mp occurrence with earlier | later
        · exact Membership.mem_append.mpr (Or.inl earlier)
        · cases later with
          | head =>
              exact False.elim ((List.pairwise_cons.mp unique).1 head member rfl)
          | tail _ later => exact Membership.mem_append.mpr (Or.inr later)
      have bound := length_le_occurrences (List.pairwise_cons.mp unique).2 tailContained
      rw [Append.length_append] at bound
      rw [split, List.length_cons, Append.length_append, List.length_cons]
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using Nat.add_le_add_right bound 1

/-- The selected original squares are bounded by any covering occurrence list.

The filtered grid remains in its original order. A covering list may contain
repeated indices; each distinct selected square requires one occurrence.
-/
theorem filtered_length_le_occurrences {n : Nat} (mask : Index n → Bool)
    (occurrences : List (Index n))
    (covered : ∀ index ∈ (squares n).filter mask, index ∈ occurrences) :
    ((squares n).filter mask).length ≤ occurrences.length :=
  length_le_occurrences (Nodup.filter _ (squares_unique n)) covered

/-- The nonnegative selected grid sum is bounded by an occurrence-count payment.

The sum uses exactly the original filtered squares and their values. Coverage
need only hold for selected squares; repetitions in the supplied occurrence
list increase the payment without changing the selected sum.
-/
theorem filtered_sum_payment {n : Nat} (positive : 0 < n) (mask : Index n → Bool)
    (occurrences : List (Index n)) (value : Index n → Rational) (ceiling : Rational)
    (ceilingNonnegative : 0 ≤ ceiling)
    (covered : ∀ index ∈ (squares n).filter mask, index ∈ occurrences)
    (bounds : ∀ index ∈ (squares n).filter mask, 0 ≤ value index ∧ value index ≤ ceiling) :
    0 ≤ coordinateSum (((squares n).filter mask).map value) * area n ∧
      coordinateSum (((squares n).filter mask).map value) * area n ≤
        (occurrences.length : Rational) * ceiling * area n := by
  let selected := (squares n).filter mask
  have sums : 0 ≤ coordinateSum (selected.map value) ∧
      coordinateSum (selected.map value) ≤ coordinateSum (selected.map (fun _ => ceiling)) := by
    have go : ∀ (items : List (Index n)),
        (∀ index ∈ items, 0 ≤ value index ∧ value index ≤ ceiling) →
        0 ≤ coordinateSum (items.map value) ∧
          coordinateSum (items.map value) ≤ coordinateSum (items.map (fun _ => ceiling)) := by
      intro items
      induction items with
      | nil => intro _; exact ⟨le_rfl, le_rfl⟩
      | cons item tail ih =>
          intro itemBounds
          have head := itemBounds item List.mem_cons_self
          have rest := ih (fun index member => itemBounds index (List.mem_cons_of_mem item member))
          have nonnegative := Arithmetic.add_le_add_direct head.1 rest.1
          rewrite [Fraction.Field.zero_add] at nonnegative
          exact ⟨nonnegative, Arithmetic.add_le_add_direct head.2 rest.2⟩
    exact go selected bounds
  have mesh : (0 : Rational) ≤ 1 / (n : Rational) :=
    (Field.div_pos_direct (by decide) (Fraction.Cast.Order.natCast_pos_direct positive)).le
  have areaNonnegative : (0 : Rational) ≤ area n := Arithmetic.mul_nonneg_direct mesh mesh
  have count := Fraction.Cast.Order.natCast_le_direct
    (filtered_length_le_occurrences mask occurrences covered)
  rw [coordinateSum_map_const] at sums
  exact ⟨Arithmetic.mul_nonneg_direct sums.1 areaNonnegative,
    (Arithmetic.mul_le_mul_of_nonneg_right_direct sums.2 areaNonnegative).trans
      (Arithmetic.mul_le_mul_of_nonneg_right_direct
        (Arithmetic.mul_le_mul_of_nonneg_right_direct count ceilingNonnegative) areaNonnegative)⟩

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid

end
