module
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.List.OfFn.Basic
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.Data.Rat.Fraction.Field
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring
import Purelib.Algebra.NatCast

open Purelib.Data.Rat

open Purelib.Data.Rat.Fraction
open Purelib.Algebra

/-!
# Finite norm inequalities over constructive Gaussian coordinates

The finite Cauchy--Schwarz bound below is derived from the exact identity

`n * Σ xᵢ² - (Σ xᵢ)² = Σ_{i<j} (xᵢ-xⱼ)²`.

Every sum is structural recursion on an explicit list.  In particular, the
proof uses neither a finite-support wrapper nor any infinite carrier.
-/

namespace Purelib.Algebra.FiniteSum.Rational.Squares

open Purelib.Data.List
open Purelib.Data

/-- Sum a finite list of rational coordinates.

Structural recursion adds each head to the sum of the remaining list, starting from zero. -/
@[expose] public def coordinateSum : List Fraction.Rational → Fraction.Rational
  | [] => 0
  | value :: values => value + coordinateSum values

/-- The coordinate fold agrees with the ordinary list sum on the same spine. -/
public theorem coordinateSum_eq_sum : ∀ values : List Fraction.Rational, coordinateSum values = values.sum
  | [] => rfl
  | head :: tail => by
      change head + coordinateSum tail = head + tail.sum
      rw [coordinateSum_eq_sum tail]

/-- The coordinate sum of a concatenation is the sum of both coordinate sums.

Structural recursion follows the retained left spine and leaves the supplied
right suffix unchanged. Rational associativity preserves each displayed
coordinate and its order, including repeated entries.
-/
public theorem coordinateSum_append (left right : List Fraction.Rational) :
    coordinateSum (left ++ right) = coordinateSum left + coordinateSum right := by
  induction left with
  | nil => exact (_root_.zero_add _).symm
  | cons value rest ih =>
      change value + coordinateSum (rest ++ right) = _
      rw [ih]
      exact (Fraction.Field.add_assoc _ _ _).symm

/-- A constant weight on every original occurrence sums to its actual count times that same weight. -/
public theorem coordinateSum_map_const {Item : Type u} (items : List Item) (value : Fraction.Rational) :
    coordinateSum (items.map (fun _ => value)) = (items.length : Fraction.Rational) * value := by
  induction items with
  | nil => change (0 : Fraction.Rational) = 0 * value; ring1
  | cons item tail retained =>
      change value + coordinateSum (tail.map (fun _ => value)) = _
      rewrite [retained, List.length_cons, NatCast.add, Nat.cast_one]
      ring1

/-- Sum the squares of a finite list of rational coordinates.

Each coordinate contributes its square once, including repeated list entries. -/
@[expose] public def coordinateSquareSum : List Fraction.Rational → Fraction.Rational
  | [] => 0
  | value :: values => value ^ 2 + coordinateSquareSum values

/-- Sum squared distances from one rational value to a finite list.

Every list entry contributes the square of its difference from the fixed value. -/
@[expose] public def squareDistanceSum (value : Fraction.Rational) : List Fraction.Rational → Fraction.Rational
  | [] => 0
  | other :: others =>
      (value - other) ^ 2 + squareDistanceSum value others

/-- Sum squared differences over all ordered positions with the first earlier.

Each pair of distinct list positions contributes once; equal coordinate values contribute zero. -/
@[expose] public def pairSquareDistanceSum : List Fraction.Rational → Fraction.Rational
  | [] => 0
  | value :: values =>
      squareDistanceSum value values + pairSquareDistanceSum values

/-- The sum of squared rational coordinates is nonnegative.

The claim holds for every finite list, including the empty list. -/
public theorem coordinateSquareSum_nonneg (values : List Fraction.Rational) :
    0 ≤ coordinateSquareSum values := by
  induction values with
  | nil => exact le_rfl
  | cons value values inductionHypothesis =>
      exact add_nonneg
        (Order.Arithmetic.sq_nonneg_direct value)
        inductionHypothesis

/-- A finite sum of squared rational distances is nonnegative.

The fixed value and every list entry are arbitrary rational numbers. -/
public theorem squareDistanceSum_nonneg (value : Fraction.Rational)
    (values : List Fraction.Rational) :
    0 ≤ squareDistanceSum value values := by
  induction values with
  | nil => exact le_rfl
  | cons other others inductionHypothesis =>
      exact add_nonneg
        (Order.Arithmetic.sq_nonneg_direct (value - other))
        inductionHypothesis

/-- The total squared difference over pairs of list positions is nonnegative.

Each pair contributes a nonnegative rational square. -/
public theorem pairSquareDistanceSum_nonneg (values : List Fraction.Rational) :
    0 ≤ pairSquareDistanceSum values := by
  induction values with
  | nil => exact le_rfl
  | cons value values inductionHypothesis =>
      exact add_nonneg (squareDistanceSum_nonneg value values)
        inductionHypothesis

/-- Expand a finite sum of squared distances.

The expression uses the list length, the sum of its coordinates, and the sum of their squares. -/
public theorem squareDistanceSum_eq (value : Fraction.Rational) :
    ∀ values : List Fraction.Rational,
      squareDistanceSum value values =
        (values.length : Fraction.Rational) * value ^ 2 -
          2 * value * coordinateSum values + coordinateSquareSum values
  | [] => by
      change (0 : Fraction.Rational) = 0 * value ^ 2 - 2 * value * 0 + 0
      ring1
  | other :: others => by
      rw [squareDistanceSum, squareDistanceSum_eq value others,
        coordinateSum, coordinateSquareSum]
      rw [List.length_cons, NatCast.add, Nat.cast_one]
      ring1

/-- Relate rational coordinate sums to pairwise squared differences.

The list length times the sum of squares, minus the square of the sum, equals the sum of squared differences over pairs
of distinct positions. -/
public theorem sum_sq_identity : ∀ values : List Fraction.Rational,
    (values.length : Fraction.Rational) * coordinateSquareSum values -
        coordinateSum values ^ 2 =
      pairSquareDistanceSum values
  | [] => by
      change (0 : Fraction.Rational) * 0 - 0 ^ 2 = 0
      ring1
  | value :: values => by
      rw [coordinateSquareSum, coordinateSum, pairSquareDistanceSum,
        squareDistanceSum_eq value values, ← sum_sq_identity values]
      rw [List.length_cons, NatCast.add, Nat.cast_one]
      ring1

/-- Bound the square of a rational coordinate sum by its sum of squares.

The multiplier is the explicit list length, and the bound also covers the empty list. -/
public theorem coordinateSum_sq_le (values : List Fraction.Rational) :
    coordinateSum values ^ 2 ≤
      (values.length : Fraction.Rational) * coordinateSquareSum values := by
  apply Order.Arithmetic.le_of_sub_nonneg_direct
  rw [sum_sq_identity]
  exact pairSquareDistanceSum_nonneg values
/-- The coordinate sum of nonnegative mapped weights is nonnegative.

Each retained list entry supplies its own nonnegativity certificate; the
structural sum retains those entries in their original order. -/
public theorem coordinateSum_map_nonnegative {Entry : Type} (weight : Entry → Fraction.Rational)
    (entries : List Entry) (positive : ∀ entry ∈ entries, 0 ≤ weight entry) :
    0 ≤ coordinateSum (entries.map weight) := by
  induction entries with
  | nil => exact le_rfl
  | cons entry tail ih =>
      exact add_nonneg (positive entry List.mem_cons_self)
        (ih (fun other member => positive other (List.mem_cons_of_mem _ member)))

/-- A retained nonnegative entry weight is bounded by the complete coordinate sum.

The membership witness selects an actual occurrence, and nonnegative weights
on every retained entry ensure the remaining occurrences cannot decrease its bound. -/
public theorem coordinate_le_coordinateSum_map {Entry : Type} (weight : Entry → Fraction.Rational)
    (entries : List Entry) (positive : ∀ entry ∈ entries, 0 ≤ weight entry)
    (entry : Entry) (member : entry ∈ entries) :
    weight entry ≤ coordinateSum (entries.map weight) := by
  induction entries with
  | nil => exact (List.not_mem_nil member).elim
  | cons head tail ih =>
      have tailPositive := fun other belongs => positive other (List.mem_cons_of_mem head belongs)
      rcases Membership.mem_cons.mp member with rfl | member
      · exact le_add_of_nonneg_right (coordinateSum_map_nonnegative weight tail tailPositive)
      · exact (ih tailPositive member).trans (le_add_of_nonneg_left (positive head List.mem_cons_self))

/-- The coordinate sum of mapped entries equals the sum over their original bounded list indices.

Every index retains its original strict length bound and selects the same displayed entry, including repeated
coordinates. Structural recursion separates the head from the retained tail. -/
public theorem coordinateSum_map_eq_sumFin {Alpha : Type} (items : List Alpha) (value : Alpha → Fraction.Rational) :
    coordinateSum (items.map value) = FiniteSum.Fin.sumFin (fun index : Fin items.length => value
      (items[index.val]'index.isLt)) := by
  induction items with
  | nil => rfl
  | cons first rest ih =>
      rw [FiniteSum.Fin.sumFin_succ]
      change value first + coordinateSum (rest.map value) = value first + FiniteSum.Fin.sumFin (fun index : Fin
        rest.length => value (rest[index.val]'index.isLt))
      rw [ih]

/-- The coordinate sum of a mapped finite enumeration equals its original indexed sum.

The same entry and coordinate functions are evaluated at each original finite index. The successor equation preserves
the zero entry and exact bounded tail. -/
public theorem coordinateSum_map_ofFn {Alpha : Type} {count : Nat} (items : Fin count → Alpha) (value : Alpha →
  Fraction.Rational) :
    coordinateSum ((List.ofFn items).map value) = FiniteSum.Fin.sumFin (fun index => value (items index)) := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [List.OfFn.Basic.ofFn_succ, FiniteSum.Fin.sumFin_succ]
      change value (items 0) + coordinateSum ((List.ofFn fun index : Fin count => items index.succ).map value) = _
      rw [ih]

/-- The coordinate sum of flattened finite groups equals the indexed sum of their group sums.

Flattening retains every original group and ordered occurrence. The append certificate separates each displayed group
from the remaining indexed groups. -/
public theorem coordinateSum_map_flatten_ofFn {Alpha : Type} {count : Nat} (groups : Fin count → List Alpha) (value :
  Alpha → Fraction.Rational) :
    coordinateSum ((List.ofFn groups).flatten.map value) = FiniteSum.Fin.sumFin (fun index => coordinateSum ((groups
      index).map value)) := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [List.OfFn.Basic.ofFn_succ, List.flatten_cons, List.Map.map_append, coordinateSum_append,
        FiniteSum.Fin.sumFin_succ, ih]

section Weighted

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat.Fraction.Order

/-- A finite nonnegative weighted coordinate sum satisfies its original mass-times-energy bound.

The weights may vanish and the explicit finite family may be empty. The
proof expands the actual double sum of weighted squared differences; no
square root, normalized measure or completed sum is introduced.
-/
public theorem weighted_sum_sq_le {count : Nat} (weights values : Fin count → Fraction.Rational)
    (nonnegative : ∀ index, 0 ≤ weights index) :
    sumFin (fun index => weights index * values index) ^ 2 ≤
      sumFin weights * sumFin (fun index => weights index * values index ^ 2) := by
  let mass := sumFin weights
  let center := sumFin (fun index => weights index * values index)
  let energy := sumFin (fun index => weights index * values index ^ 2)
  have inner (first : Fin count) :
      sumFin (fun last => weights first * weights last * (values first - values last) ^ 2) =
        weights first * values first ^ 2 * mass + weights first * energy -
          (2 * (weights first * values first)) * center := by
    have expanded := sumFin_congr (fun last : Fin count =>
      show weights first * weights last * (values first - values last) ^ 2 =
        (weights first * values first ^ 2) * weights last +
          weights first * (weights last * values last ^ 2) -
            (2 * (weights first * values first)) * (weights last * values last) by ring1)
    exact expanded.trans (by
      rewrite [sumFin_sub, sumFin_add, sumFin_mul_left, sumFin_mul_left, sumFin_mul_left]
      rfl)
  have identity :
      sumFin (fun first => sumFin (fun last =>
        weights first * weights last * (values first - values last) ^ 2)) =
        2 * (mass * energy - center ^ 2) := by
    have expanded := sumFin_congr inner
    exact expanded.trans (by
      rewrite [sumFin_sub, sumFin_add, sumFin_mul_right, sumFin_mul_right, sumFin_mul_right,
        sumFin_mul_left]
      dsimp only [mass, energy, center]
      ring1)
  have positive := Order.weight_sum_nonnegative
    (fun first => sumFin (fun last => weights first * weights last * (values first - values last) ^ 2))
    (fun first => Order.weight_sum_nonnegative
      (fun last => weights first * weights last * (values first - values last) ^ 2)
      (fun last => Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct (nonnegative first) (nonnegative last))
        (Arithmetic.sq_nonneg_direct _)))
  have difference : 0 ≤ 2 * (mass * energy - center ^ 2) := positive.trans_eq identity
  have paid := Fraction.Order.Field.div_nonneg_direct difference (by decide : (0 : Fraction.Rational) ≤ 2)
  have scalar (value : Fraction.Rational) : (2 * value) / 2 = value := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    calc
      _ = value * (2 * (2 : Fraction.Rational)⁻¹) := by ring1
      _ = value := by rewrite [show (2 : Fraction.Rational) * (2 : Fraction.Rational)⁻¹ = 1 by decide]; ring1
  exact Arithmetic.le_of_sub_nonneg_direct (paid.trans_eq (scalar _))

/-- The same nonnegative mass bound applies to an actual ordered finite occurrence word.

Repeated entries keep their original positions. The original bounded list
indices and coordinate-sum readbacks specialize the finite weighted law;
no new weighted-sum object or cached observation is constructed.
-/
public theorem coordinateSum_weighted_sq_le {Entry : Type} (entries : List Entry)
    (weights values : Entry → Fraction.Rational) (nonnegative : ∀ entry ∈ entries, 0 ≤ weights entry) :
    coordinateSum (entries.map (fun entry => weights entry * values entry)) ^ 2 ≤
      coordinateSum (entries.map weights) *
        coordinateSum (entries.map (fun entry => weights entry * values entry ^ 2)) := by
  have paid := weighted_sum_sq_le
    (fun index : Fin entries.length => weights (entries[index.val]'index.isLt))
    (fun index : Fin entries.length => values (entries[index.val]'index.isLt))
    (fun index => nonnegative _ (List.getElem_mem index.isLt))
  have center := coordinateSum_map_eq_sumFin entries (fun entry => weights entry * values entry)
  have mass := coordinateSum_map_eq_sumFin entries weights
  have energy := coordinateSum_map_eq_sumFin entries (fun entry => weights entry * values entry ^ 2)
  exact (congrArg (fun value : Fraction.Rational => value ^ 2) center).trans_le
    (paid.trans_eq (congrArg₂ (fun mass energy : Fraction.Rational => mass * energy) mass.symm energy.symm))

/-- The same finite overlap matrix derives its row-minus-column weighted observation exactly.

The displayed row and column sums are computed from the actual common
weights. No equality of observations, partition words or indices is assumed;
finite distributivity and the original rectangular interchange law give it.
-/
public theorem weighted_difference_eq {firstCount lastCount : Nat}
    (weights : Fin firstCount → Fin lastCount → Fraction.Rational)
    (first : Fin firstCount → Fraction.Rational) (last : Fin lastCount → Fraction.Rational) :
    sumFin (fun index => sumFin (weights index) * first index) -
        sumFin (fun index => sumFin (fun previous => weights previous index) * last index) =
      sumFin (fun previous => sumFin (fun index =>
        weights previous index * (first previous - last index))) := by
  have row (previous : Fin firstCount) :
      sumFin (fun index => weights previous index * (first previous - last index)) =
        sumFin (weights previous) * first previous -
          sumFin (fun index => weights previous index * last index) := by
    have expanded := sumFin_congr (fun index : Fin lastCount =>
      show weights previous index * (first previous - last index) =
        weights previous index * first previous - weights previous index * last index by ring1)
    exact expanded.trans (by rewrite [sumFin_sub, sumFin_mul_right]; rfl)
  have expanded := sumFin_congr row
  exact (expanded.trans (by
    rewrite [sumFin_sub, sumFin_swap (fun previous index => weights previous index * last index)]
    exact congrArg (fun value : Fraction.Rational =>
      sumFin (fun previous => sumFin (weights previous) * first previous) - value)
        (sumFin_congr (fun index => sumFin_mul_right (fun previous => weights previous index) (last index))))).symm

/-- A nonnegative finite overlap matrix bounds the difference of its actual weighted margins.

The original ordered rectangular occurrences supply the common mass and
squared local differences. The finite weighted coordinate law applies even
when some rows, columns or all weights vanish, without normalizing by mass.
-/
public theorem weighted_difference_sq_le {firstCount lastCount : Nat}
    (weights : Fin firstCount → Fin lastCount → Fraction.Rational)
    (first : Fin firstCount → Fraction.Rational) (last : Fin lastCount → Fraction.Rational)
    (nonnegative : ∀ previous index, 0 ≤ weights previous index) :
    (sumFin (fun index => sumFin (weights index) * first index) -
      sumFin (fun index => sumFin (fun previous => weights previous index) * last index)) ^ 2 ≤
      sumFin (fun previous => sumFin (weights previous)) *
        sumFin (fun previous => sumFin (fun index =>
          weights previous index * (first previous - last index) ^ 2)) := by
  let groups := fun previous : Fin firstCount =>
    List.ofFn (fun index : Fin lastCount => (previous, index))
  let word := (List.ofFn groups).flatten
  have fold (value : Fin firstCount × Fin lastCount → Fraction.Rational) :
      coordinateSum (word.map value) =
        sumFin (fun previous => sumFin (fun index => value (previous, index))) :=
    (coordinateSum_map_flatten_ofFn groups value).trans
      (sumFin_congr (fun previous => coordinateSum_map_ofFn
        (fun index : Fin lastCount => (previous, index)) value))
  have paid := coordinateSum_weighted_sq_le word
    (fun pair => weights pair.1 pair.2) (fun pair => first pair.1 - last pair.2)
    (fun pair _member => nonnegative pair.1 pair.2)
  have center := fold (fun pair => weights pair.1 pair.2 * (first pair.1 - last pair.2))
  have mass := fold (fun pair => weights pair.1 pair.2)
  have energy := fold (fun pair => weights pair.1 pair.2 * (first pair.1 - last pair.2) ^ 2)
  have difference := weighted_difference_eq weights first last
  exact (congrArg (fun value : Fraction.Rational => value ^ 2)
    (difference.trans center.symm)).trans_le
      (paid.trans_eq (congrArg₂ (fun mass energy : Fraction.Rational => mass * energy) mass energy))

end Weighted

end Purelib.Algebra.FiniteSum.Rational.Squares
