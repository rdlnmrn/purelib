module

public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Field
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Algebra.Field.ExplicitField
import Purelib.Algebra.NatCast
import Purelib.Data.List.Range.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Mathlib.Order.Basic
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

/-! Uniform rational grid points and their ordered node lists. -/

public section

namespace Purelib.Data.Rat.Grid.Uniform

open Purelib.Algebra
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order

/-- The exact rational grid point given by index divided by denominator. -/
@[expose] def point (denominator index : Nat) : Fraction.Rational :=
  (index : Fraction.Rational) / (denominator : Fraction.Rational)

/-- Enumerate consecutive rational grid points after the supplied starting index. -/
@[expose] def nodes (denominator : Nat) : Nat → Nat → List Fraction.Rational
  | _, 0 => []
  | start, count + 1 => point denominator (start + 1) :: nodes denominator (start + 1) count

/-- The retained grid node list has exactly the requested count. -/
theorem nodes_length (denominator : Nat) : ∀ start count,
    (nodes denominator start count).length = count
  | _, 0 => rfl
  | start, count + 1 => by
      change (nodes denominator (start + 1) count).length + 1 = count + 1
      rw [nodes_length]

/-- Consecutive grid nodes equal the natural range mapped with the retained index offset.

Structural recursion retains the original count and starting index. Scalar
index transport relates each same occurrence without comparing functions. -/
theorem nodes_eq_map (denominator : Nat) : ∀ start count,
    nodes denominator start count =
      (List.range count).map (fun index => point denominator (start + index + 1))
  | _, 0 => rfl
  | start, count + 1 => by
      rw [nodes, Range.Basic.range_succ_eq_map, List.map_cons, Map.map_map,
        nodes_eq_map denominator (start + 1) count]
      apply congrArg (List.cons (point denominator (start + 1)))
      apply Map.map_congr_left
      intro index _
      change point denominator (start + 1 + index + 1) = point denominator (start + (index + 1) + 1)
      rw [show start + 1 + index + 1 = start + (index + 1) + 1 from by omega0]

/-- A positive denominator preserves strict order between natural grid indices. -/
theorem point_lt {denominator left right : Nat} (positive : 0 < denominator) (order : left < right) :
    point denominator left < point denominator right := by
  change (left : Fraction.Rational) * (denominator : Fraction.Rational)⁻¹ <
    (right : Fraction.Rational) * (denominator : Fraction.Rational)⁻¹
  exact Arithmetic.mul_lt_mul_of_pos_right_direct
    (Fraction.Cast.Order.natCast_lt_direct order)
    (Fraction.Order.Field.inv_pos_direct (Fraction.Cast.Order.natCast_pos_direct positive))

/-- Weak order between natural grid indices is preserved for every denominator, including zero. -/
theorem point_le {denominator left right : Nat} (order : left ≤ right) :
    point denominator left ≤ point denominator right := by
  cases denominator with
  | zero =>
      change (left : Fraction.Rational) / (0 : Fraction.Rational) ≤
        (right : Fraction.Rational) / (0 : Fraction.Rational)
      rw [Fraction.Field.div_zero_direct, Fraction.Field.div_zero_direct]
  | succ d =>
      rcases Nat.lt_or_eq_of_le order with strictly | same
      · exact (point_lt (Nat.succ_pos d) strictly).le
      · rw [same]

/-- An index at most the positive denominator gives a point in the closed unit interval. -/
theorem point_bounds {denominator index : Nat} (positive : 0 < denominator) (within : index ≤ denominator) :
    0 ≤ point denominator index ∧ point denominator index ≤ 1 := by
  have denominatorPositive := Fraction.Cast.Order.natCast_pos_direct positive
  constructor
  · exact Fraction.Order.Field.div_nonneg_direct
      (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le index)) denominatorPositive.le
  · apply (Fraction.Order.Field.div_le_iff_pos denominatorPositive).mpr
    rw [Fraction.Field.one_mul]
    exact Fraction.Cast.Order.natCast_le_direct within

/-- The zero-index grid point is zero for every denominator. -/
theorem point_zero (denominator : Nat) : point denominator 0 = 0 :=
  Fraction.Field.zero_div_direct _

/-- A positive denominator's own grid index gives the unit endpoint. -/
theorem point_self {denominator : Nat} (positive : 0 < denominator) : point denominator denominator = 1 := by
  change (denominator : Fraction.Rational) * (denominator : Fraction.Rational)⁻¹ = 1
  exact Purelib.Algebra.Field.ExplicitField.mul_inv_cancel _
    (Fraction.Cast.Order.natCast_pos_direct positive).ne'

/-- Grid nodes are strictly increasing when their denominator is positive. -/
theorem nodes_sorted {denominator : Nat} (positive : 0 < denominator) : ∀ start count,
    (nodes denominator start count).Pairwise (· < ·)
  | _, 0 => List.Pairwise.nil
  | start, count + 1 => by
      apply List.pairwise_cons.mpr
      refine ⟨?_, nodes_sorted positive (start + 1) count⟩
      intro value member
      rw [nodes_eq_map] at member
      obtain ⟨index, _, rfl⟩ := Map.mem_map.mp member
      exact point_lt positive (by omega0)

/-- Every retained uniform interior node lies strictly between zero and one. -/
theorem uniform_nodes_inside (extra : Nat) :
    ∀ value ∈ nodes (extra + 1) 0 extra, 0 < value ∧ value < 1 := by
  intro value member
  rw [nodes_eq_map] at member
  obtain ⟨index, inRange, rfl⟩ := Map.mem_map.mp member
  have indexBound := Range.Basic.mem_range.mp inRange
  constructor
  · rw [← point_zero (extra + 1)]
    exact point_lt (Nat.succ_pos extra) (by omega0)
  · rw [← point_self (Nat.succ_pos extra)]
    exact point_lt (Nat.succ_pos extra) (by omega0)

/-- Consecutive grid points differ by the reciprocal of their retained denominator.

The scalar successor cast separates the next index into its predecessor and
one. Total division preserves the identity even for denominator zero. -/
theorem point_step (denominator start : Nat) :
    point denominator (start + 1) - point denominator start = 1 / (denominator : Fraction.Rational) := by
  unfold point
  rw [NatCast.add, Nat.cast_one]
  simp only [Purelib.Algebra.Field.ExplicitField.div_eq_mul_inv]
  ring1

end Purelib.Data.Rat.Grid.Uniform

end
