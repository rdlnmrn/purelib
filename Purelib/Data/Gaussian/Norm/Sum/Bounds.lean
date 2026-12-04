module
public import Purelib.Algebra.FiniteSum.List.Basic
public import Batteries.Data.List.Basic
import Purelib.Data.List.Map
import Purelib.Algebra.NatCast
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
public import Purelib.Data.Gaussian.Norm.Sum.Basic
public import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Mathlib.Order.Basic
import Purelib.Tactic.Ring

section
public section

/-!
# Uniform bounds for finite Gaussian sums

A common squared-norm bound controls the sum of entry norms and the norm of
their Gaussian sum. The bounds retain the actual list length, including zero.
-/

namespace Purelib.Data.Gaussian.Norm.Sum.Bounds

open Purelib.Algebra in
open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
/-- A uniform entry squared-norm bound bounds their sum by list length times that bound.

Structural recursion adds the original head's scalar bound to the retained
tail bound. The exact natural length cast expands into the same two scalar summands. -/
theorem normSum_le (values : List Basic.Canonical) (bound :
  Fraction.Rational)
    (bounded : ∀ value ∈ values, Basic.normSq value ≤ bound) :
    Norm.Sum.Basic.gaussianNormSqSum values ≤ (values.length : Fraction.Rational) * bound := by
  induction values with
  | nil => change (0 : Fraction.Rational) ≤ 0 * bound; rw [Fraction.Field.zero_mul_direct]
  | cons value values ih =>
      have step := add_le_add (show Basic.Canonical.normSq value ≤ bound from
        by simpa only [Norm.Basic.normSq_eq_canonical] using bounded value (List.mem_cons_self ..))
        (ih fun other member => bounded other (List.mem_cons_of_mem _ member))
      apply step.trans_eq
      simp only [List.length_cons, NatCast.add, Nat.cast_one]
      ring1

open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
/-- A uniform list-entry squared-norm bound bounds the list-sum norm by length squared times the bound. -/
theorem normSq_sum_le (values : List Basic.Canonical) (bound :
  Fraction.Rational)
    (bounded : ∀ value ∈ values, Basic.normSq value ≤ bound) :
    Basic.normSq (Basic.gaussianSum values) ≤ (values.length : Fraction.Rational) *
      ((values.length : Fraction.Rational) * bound) := by
  apply (show Basic.normSq (Basic.gaussianSum values) ≤
      (values.length : Fraction.Rational) * Norm.Sum.Basic.gaussianNormSqSum values from
    by simpa only [Norm.Basic.normSq_eq_canonical] using Norm.Sum.Basic.normSq_gaussianSum_le values).trans
    (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct (normSum_le values bound bounded)
      (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)))
end Purelib.Data.Gaussian.Norm.Sum.Bounds

end

public section

namespace Purelib.Data.Gaussian.Norm.Sum.Bounds

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Algebra.FiniteSum.Rational
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow)
open Purelib.Algebra.FiniteSum.List.Basic (scalarSum)

/-- Ordered pointwise squared-norm payments bound the same finite sum of squared norms.

The existing paired-list relation retains every error and its corresponding
payment in order. Structural recursion adds the actual head payment to the
unchanged tail without replacing the individual bounds by a uniform one.
-/
theorem normSum_le_scalarSum {values : List Basic.Canonical} {payments : List Fraction.Rational}
    (paid : List.Forall₂ (fun value payment => Basic.normSq value ≤ payment) values payments) :
    Norm.Sum.Basic.gaussianNormSqSum values ≤ scalarSum payments := by
  induction paid with
  | nil => exact Fraction.Order.Basic.le_refl 0
  | @cons value payment values payments first _ ih =>
      change Basic.Canonical.normSq value + Norm.Sum.Basic.gaussianNormSqSum values ≤
        payment + scalarSum payments
      rewrite [Norm.Basic.normSq_eq_canonical] at first
      exact Fraction.Order.Arithmetic.add_le_add_direct first ih

/-- A common squared-norm bound controls the difference of two ordered Gaussian sums.

The finite list retains both readings at each entry. Summing their pointwise
differences yields the exact length-squared factor without changing either sum. -/
public theorem normSq_gaussianSum_map_sub_le {Alpha : Type u} (values : List Alpha) (left right : Alpha →
  Basic.Canonical) {bound : Fraction.Rational}
    (small : ∀ value ∈ values, Basic.normSq (left value - right value) ≤ bound) :
    Basic.normSq (Basic.gaussianSum (values.map left) - Basic.gaussianSum
      (values.map right)) ≤
      (values.length : Fraction.Rational) * ((values.length : Fraction.Rational) * bound) := by
  have estimate := normSq_sum_le (values.map (fun value => left value - right value)) bound (by
    intro value member
    obtain ⟨original, member, equal⟩ := Data.List.Map.mem_map.mp member
    rw [← equal]
    exact small original member)
  rw [Norm.Sum.Basic.gaussianSum_map_sub, Data.List.Map.length_map] at estimate
  exact estimate

/-- A scalar occurrence count moves through the same original finite quarter-radius payment. -/
private theorem count_quarter (count scale : Fraction.Rational) (stage : Nat) :
    count * (count * quarterRadius scale stage) =
      quarterRadius (count ^ 2 * scale) stage := by
  have scalar (count scale power : Fraction.Rational) : count * (count * (scale * power)) =
      (count ^ 2 * scale) * power := by ring1
  rewrite [quarterRadius_eq_mul_pow,
    quarterRadius_eq_mul_pow]
  exact scalar _ _ _

/-- Genuine uniform finite quarter-radius errors pay both ordered sums at their actual length-squared scale.

Each original entry retains both readings and its genuine same-stage
squared error. The original finite Gaussian sum bound and scalar decay
identity derive the displayed whole comparison without a limit object.
-/
theorem normSq_gaussianSum_map_sub_quarter_le {Item : Type u} (items : List Item)
    (left right : Item → Basic.Canonical) {scale : Fraction.Rational} (stage : Nat)
    (bounded : ∀ item ∈ items, Basic.normSq (left item - right item) ≤
      quarterRadius scale stage) :
    Basic.normSq (Basic.gaussianSum (items.map left) - Basic.gaussianSum (items.map right)) ≤
      quarterRadius ((items.length : Fraction.Rational) ^ 2 * scale) stage := by
  have original := normSq_gaussianSum_map_sub_le items left right bounded
  rewrite [count_quarter] at original
  exact original

/-- Original per-entry bounds pay the sum of the same retained Gaussian squared norms.

The original occurrence list controls both mapped lists, including repeated
positions. Scalar induction retains the actual head bound and unchanged
tail, without replacing heterogeneous budgets by a maximum.
-/
theorem normSum_map_le {Item : Type u} (items : List Item) (value : Item → Basic.Canonical)
    (bound : Item → Fraction.Rational)
    (bounded : ∀ item ∈ items, Basic.normSq (value item) ≤ bound item) :
    Norm.Sum.Basic.gaussianNormSqSum (items.map value) ≤
      Squares.coordinateSum (items.map bound) := by
  induction items with
  | nil => exact Fraction.Order.Basic.le_refl _
  | cons item tail retained =>
      change Basic.Canonical.normSq (value item) + Norm.Sum.Basic.gaussianNormSqSum (tail.map value) ≤
        bound item + Squares.coordinateSum (tail.map bound)
      have head := bounded item (List.Mem.head tail)
      rewrite [Basic.normSq_eq_canonical] at head
      exact Fraction.Order.Arithmetic.add_le_add_direct head
        (retained (fun other member => bounded other (List.Mem.tail item member)))

/-- Different original per-entry discrepancies pay two retained Gaussian sums with the genuine occurrence count.

The bound is list length times the sum of those same squared-discrepancy
budgets. Both original readings, the ordering and every repeated occurrence
remain explicit; no desired equality or comparison of sums is assumed.
-/
theorem normSq_gaussianSum_map_sub_le_sum {Item : Type u} (items : List Item)
    (left right : Item → Basic.Canonical) (bound : Item → Fraction.Rational)
    (bounded : ∀ item ∈ items, Basic.normSq (left item - right item) ≤ bound item) :
    Basic.normSq (Basic.gaussianSum (items.map left) - Basic.gaussianSum (items.map right)) ≤
      (items.length : Fraction.Rational) *
        Squares.coordinateSum (items.map bound) := by
  have original := Norm.Sum.Basic.normSq_gaussianSum_le (items.map (fun item => left item - right item))
  rewrite [← Basic.normSq_eq_canonical, Norm.Sum.Basic.gaussianSum_map_sub,
    Data.List.Map.length_map] at original
  exact original.trans (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (normSum_map_le items (fun item => left item - right item) bound bounded)
    (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)))

/-- The finite heterogeneous quarter-radius budget sum retains its original scalar scale. -/
private theorem sum_quarters {Item : Type u} (items : List Item)
    (scale : Item → Fraction.Rational) (stage : Nat) :
    Squares.coordinateSum (items.map (fun item => quarterRadius (scale item) stage)) =
      quarterRadius (Squares.coordinateSum (items.map scale)) stage := by
  induction items with
  | nil =>
      change (0 : Fraction.Rational) = quarterRadius 0 stage
      rewrite [quarterRadius_eq_mul_pow]
      exact (Fraction.Field.zero_mul_direct _).symm
  | cons item tail retained =>
      change quarterRadius (scale item) stage +
        Squares.coordinateSum (tail.map (fun entry => quarterRadius (scale entry) stage)) =
          quarterRadius (scale item + Squares.coordinateSum (tail.map scale)) stage
      rewrite [retained, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
      generalize (1 / 4 : Fraction.Rational) ^ stage = decay
      ring1

/-- Genuine heterogeneous finite sample errors pay the same ordered sum at its actual occurrence scale.

Each entry keeps its own true quarter-radius budget, without replacing
those budgets by a maximum or equating stages. The bound retains list
order and repeated occurrences, and uses the original finite sum of
squared discrepancies and the exact scalar decay identity.
-/
theorem normSq_gaussianSum_map_sub_quarter_le_sum {Item : Type u} (items : List Item)
    (left right : Item → Basic.Canonical) (scale : Item → Fraction.Rational) (stage : Nat)
    (bounded : ∀ item ∈ items, Basic.normSq (left item - right item) ≤ quarterRadius (scale item) stage) :
    Basic.normSq (Basic.gaussianSum (items.map left) - Basic.gaussianSum (items.map right)) ≤
      quarterRadius ((items.length : Fraction.Rational) * Squares.coordinateSum (items.map scale)) stage := by
  have actual := normSq_gaussianSum_map_sub_le_sum items left right
    (fun item => quarterRadius (scale item) stage) bounded
  rewrite [sum_quarters] at actual
  apply actual.trans_eq
  have scalar (count scale decay : Fraction.Rational) : count * (scale * decay) = (count * scale) * decay := by
    ring1
  rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
  exact scalar _ _ _

end Purelib.Data.Gaussian.Norm.Sum.Bounds

end
