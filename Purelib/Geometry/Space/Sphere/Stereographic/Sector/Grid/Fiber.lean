module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid.Payment
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Multiplication
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
import Purelib.Data.List.Nodup
import Purelib.Data.List.Map
import Purelib.Data.List.Filter
import Purelib.Tactic.QuotientFreeOmega

/-! # Finite grid fibers

Natural residues distinguish grid coordinates whose distance is smaller than the
residue width. This applies to the actual indices, including closed endpoints.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid

open Purelib.Data.Nat
open Purelib.Data.List

/-- Equal residues of two natural coordinates less than one modulus apart are equal. -/
private theorem residue_eq_of_close {left right width : Nat} (leftClose : left < right + width)
    (rightClose : right < left + width)
    (same : left % width = right % width) : left = right := by
  have leftDecomp := Division.mod_add_div left width
  have rightDecomp := Division.mod_add_div right width
  by_cases order : left / width ≤ right / width
  · by_cases strict : left / width < right / width
    · have mult := Nat.mul_le_mul_left width (Nat.succ_le_of_lt strict)
      rw [Nat.mul_succ] at mult
      omega0
    · have quotientEq : left / width = right / width := by omega0
      rw [quotientEq] at leftDecomp
      omega0
  · have strict : right / width < left / width := Nat.lt_of_not_ge order
    have mult := Nat.mul_le_mul_left width (Nat.succ_le_of_lt strict)
    rw [Nat.mul_succ] at mult
    omega0

/-- A finite list remains duplicate-free under a map injective on its members. -/
private theorem map_unique_on {α β : Type} (f : α → β) :
    ∀ {items : List α}, items.Nodup →
      (∀ x ∈ items, ∀ y ∈ items, f x = f y → x = y) →
      (items.map f).Nodup
  | [], _, _ => .nil
  | head :: tail, unique, injective => by
      have parts := List.pairwise_cons.mp unique
      apply List.Pairwise.cons
      · intro value member equal
        obtain ⟨source, sourceMember, sourceEqual⟩ := Map.mem_map.mp member
        apply parts.1 source sourceMember
        exact injective head List.mem_cons_self source (List.mem_cons_of_mem head sourceMember)
          (equal.trans sourceEqual.symm)
      · apply map_unique_on f parts.2
        intro first firstMember second secondMember equal
        exact injective first (List.mem_cons_of_mem head firstMember)
          second (List.mem_cons_of_mem head secondMember) equal

/-- A selected original grid table with coordinate diameter below `width` has at most `width²` entries.

The comparison applies to each pair of retained indices in both coordinates.
The original filtered table is counted by its injective pair of natural residues.
-/
private theorem filtered_length_le_of_coordinate_close {n width : Nat} (positive : 0 < width)
    (mask : Index n → Bool)
    (close : ∀ first ∈ (squares n).filter mask, ∀ second ∈ (squares n).filter mask,
      first.1.val < second.1.val + width ∧ first.2.val < second.2.val + width) :
    ((squares n).filter mask).length ≤ width * width := by
  let selected := (squares n).filter mask
  let charge : Index n → Index width := fun index =>
    (⟨index.1.val % width, Nat.mod_lt _ positive⟩,
      ⟨index.2.val % width, Nat.mod_lt _ positive⟩)
  have unique : selected.Nodup := Nodup.filter _ (squares_unique n)
  have mappedUnique : (selected.map charge).Nodup := by
    apply map_unique_on charge unique
    intro first firstMember second secondMember equal
    have forward := close first firstMember second secondMember
    have backward := close second secondMember first firstMember
    have firstEq := congrArg (fun index : Index width => index.1.val) equal
    have secondEq := congrArg (fun index : Index width => index.2.val) equal
    apply Prod.ext <;> apply Fin.ext
    · exact residue_eq_of_close forward.1 backward.1 firstEq
    · exact residue_eq_of_close forward.2 backward.2 secondEq
  have count := Nodup.nodup_length_le_of_mem mappedUnique (squares_unique width)
    (fun index _ => squares_complete index)
  rw [Map.length_map, squares_length] at count
  exact count

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Quadrant)

/-- Cross multiplication reads a weak comparison of two positive-denominator natural ratios. -/
private theorem natural_cross {a b m n : Nat} (mPositive : 0 < m) (nPositive : 0 < n)
    (comparison : (a : Rational) / (m : Rational) ≤ (b : Rational) / (n : Rational)) :
    a * n ≤ b * m := by
  have mr := Fraction.Cast.Order.natCast_pos_direct mPositive
  have nr := Fraction.Cast.Order.natCast_pos_direct nPositive
  have scaled := (Field.le_div_iff_pos nr).mp comparison
  have scaled' : ((a : Rational) * (n : Rational)) / (m : Rational) ≤ (b : Rational) := by
    have identity : ((a : Rational) / (m : Rational)) * (n : Rational) =
        ((a : Rational) * (n : Rational)) / (m : Rational) := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    rw [← identity]
    exact scaled
  have crossed := (Field.div_le_iff_pos mr).mp scaled'
  rw [← Fraction.Cast.natCast_mul_direct, ← Fraction.Cast.natCast_mul_direct] at crossed
  exact Fraction.Cast.Order.natCast_le_iff_direct.mp crossed

/-- An original lower endpoint is its natural index divided by its grid width. -/
private theorem lower_ratio {n : Nat} (index : Fin n) :
    lower index = (index.val : Rational) / (n : Rational) := by
  rw [lower_eq_mesh]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- An original upper endpoint is the successor index divided by its grid width. -/
private theorem upper_ratio {n : Nat} (index : Fin n) :
    upper index = ((index.val + 1 : Nat) : Rational) / (n : Rational) := by
  rw [upper_eq_mesh]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Two sample coordinates in a closed mesh interval differ by at most its grid width. -/
private theorem coordinate_close {m n : Nat} (mPositive : 0 < m) (nPositive : 0 < n)
    (square : Fin m) (first second : Fin n)
    (firstUpper : lower first ≤ upper square) (secondLower : lower square ≤ lower second) :
    first.val < second.val + (n / m + 1) := by
  rw [lower_ratio, upper_ratio] at firstUpper
  rw [lower_ratio, lower_ratio] at secondLower
  have upper := natural_cross nPositive mPositive firstUpper
  have lower := natural_cross mPositive nPositive secondLower
  have scaled : first.val * m ≤ second.val * m + n := by
    rw [Multiplication.right_distrib, Nat.one_mul] at upper
    exact Nat.le_trans upper (Nat.add_le_add_right lower n)
  by_cases ordered : first.val ≤ second.val
  · exact Nat.lt_of_le_of_lt ordered (Nat.lt_add_of_pos_right (Nat.zero_lt_succ _))
  · have difference : (first.val - second.val) * m ≤ n := by
      have subtract := Nat.sub_le_sub_right scaled (second.val * m)
      rw [Subtraction.add_sub_cancel_left] at subtract
      rw [← Multiplication.right_sub_distrib] at subtract
      exact subtract
    have quotient := Division.div_le_div_right difference m
    rw [Nat.mul_comm, Division.mul_div_cancel_left _ mPositive] at quotient
    omega0

/-- The original grid samples lying in one closed rotated mesh square. -/
@[expose] def fiber (quarter : Quadrant) (gridDepth : Nat)
    {meshDepth : Nat} (square : Index (2 ^ meshDepth)) : List (Index (2 ^ gridDepth)) :=
  let width := Multiplication.twoPow gridDepth
  let retained := (squares width).filter fun index =>
    decide (QuadrantContains quarter square (PhysicalGrid.sample quarter index))
  cast (congrArg (fun count => List (Index count)) (Multiplication.twoPow_eq gridDepth)) retained

/-- Fiber enumeration keeps the original ordered square list at the logical width. -/
theorem fiber_eq (quarter : Quadrant) (gridDepth : Nat)
    {meshDepth : Nat} (square : Index (2 ^ meshDepth)) :
    fiber quarter gridDepth square = (squares (2 ^ gridDepth)).filter fun index =>
      decide (QuadrantContains quarter square (PhysicalGrid.sample quarter index)) := by
  have transport (first last : Nat) (same : first = last) :
      cast (congrArg (fun count => List (Index count)) same)
        ((squares first).filter fun index =>
          decide (QuadrantContains quarter square (PhysicalGrid.sample quarter index))) =
        (squares last).filter fun index =>
          decide (QuadrantContains quarter square (PhysicalGrid.sample quarter index)) := by
    cases same
    rfl
  exact transport _ _ (Multiplication.twoPow_eq gridDepth)

/-- A closed mesh square contains at most `(G / M + 1)²` original grid samples.

Both depths are independent. Samples on square boundaries remain present in
all incident fibers, and each sample retains its original lower-corner index.
-/
theorem fiber_length_le (quarter : Quadrant) (meshDepth gridDepth : Nat)
    (square : Index (2 ^ meshDepth)) :
    (fiber quarter gridDepth square).length ≤
      (2 ^ gridDepth / 2 ^ meshDepth + 1) * (2 ^ gridDepth / 2 ^ meshDepth + 1) := by
  rw [fiber_eq]
  apply filtered_length_le_of_coordinate_close (Nat.zero_lt_succ _)
  intro first firstMember second secondMember
  have firstInside := of_decide_eq_true (Filter.mem_filter.mp firstMember).2
  have secondInside := of_decide_eq_true (Filter.mem_filter.mp secondMember).2
  change Contains square (Quadrant.unrotate quarter
    (Quadrant.rotate quarter (PhysicalGrid.corner first))) at firstInside
  change Contains square (Quadrant.unrotate quarter
    (Quadrant.rotate quarter (PhysicalGrid.corner second))) at secondInside
  rw [Quadrant.unrotate_rotate] at firstInside secondInside
  exact ⟨coordinate_close (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) square.1 first.1 second.1
      firstInside.2.1 secondInside.1,
    coordinate_close (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) square.2 first.2 second.2
      firstInside.2.2.2 secondInside.2.2.1⟩

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid

end
