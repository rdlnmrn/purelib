module

public import Purelib.Polynomial.Dense.Rational.RootCandidates.CellSearch
public import Purelib.Data.Rat.Interval.Width
import Purelib.Data.Rat.List.Minimum
import Purelib.Data.List.Map
import Purelib.Polynomial.Dense.Arithmetic

/-! Coefficient-derived separation of distinct rational polynomial roots. -/

public section

namespace Purelib.Polynomial.Dense.Rational.RootCandidates

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order.Arithmetic
open Purelib.Data.List.Map (mem_map mem_map_of_mem)
open Purelib.Data.Rat.List.Minimum (positiveMinimum positiveMinimum_le_of_mem positiveMinimum_pos)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Basic.DensePolynomial (isZero_false_of_eval_ne)

/-- A positive lower bound for all displayed values of a positive function. -/
private def minimumAlong (points : List Rational) (f : Rational → Rational) : Rational :=
  positiveMinimum (points.map f)

private theorem minimumAlong_pos (points : List Rational) (f : Rational → Rational)
    (positive : ∀ x, 0 < f x) : 0 < minimumAlong points f := by
  apply positiveMinimum_pos
  intro value member
  obtain ⟨x, _, same⟩ := mem_map.mp member
  exact same ▸ positive x

private theorem minimumAlong_le {points : List Rational} (f : Rational → Rational)
    {x : Rational} (member : x ∈ points) : minimumAlong points f ≤ f x :=
  positiveMinimum_le_of_mem (mem_map_of_mem (f := f) member)

/-- Positive gaps in increasing order, with unit contribution for equal or reversed entries. -/
private def gap (x y : Rational) : Rational := if x < y then y - x else 1

private theorem gap_pos (x y : Rational) : 0 < gap x y := by
  unfold gap
  split
  next h => exact sub_pos_direct h
  next => decide

/-- A positive separation bound computed from the rational root candidates of the original coefficients.
Duplicate candidates and lists with fewer than two roots are admitted. -/
def separation (p : CoordinatePolynomial) : Rational :=
  let roots := candidates p
  minimumAlong roots fun x => minimumAlong roots (gap x)

/-- The computed separation bound is strictly positive for every coefficient list. -/
theorem separation_pos (p : CoordinatePolynomial) : 0 < separation p :=
  minimumAlong_pos _ _ fun x => minimumAlong_pos _ _ (gap_pos x)

/-- The separation bound is at most the distance between any two ordered rational roots. -/
theorem separation_le_sub {p : CoordinatePolynomial} (nonzero : p.isZero = false)
    {x y : Rational} (hx : p.eval x = 0) (hy : p.eval y = 0) (ordered : x < y) :
    separation p ≤ y - x := by
  have first := minimumAlong_le (fun a => minimumAlong (candidates p) (gap a))
    (root_mem_candidates p nonzero x hx)
  have second := minimumAlong_le (gap x) (root_mem_candidates p nonzero y hy)
  exact (first.trans second).trans_eq (ite_eq_left ordered)

/-- Any two rational roots in a closed interval narrower than the computed bound coincide. -/
theorem eq_of_width_lt_separation {p : CoordinatePolynomial} (nonzero : p.isZero = false)
    (cell : Interval.Bounds) (width : cell.width < separation p)
    {x y : Rational} (hx : p.eval x = 0) (hy : p.eval y = 0)
    (insideX : cell.Contains x) (insideY : cell.Contains y) : x = y := by
  have exclude {a b : Rational} (ha : p.eval a = 0) (hb : p.eval b = 0)
      (lower : cell.lower ≤ a) (upper : b ≤ cell.upper) (lt : a < b) : False :=
    (not_lt_of_ge ((separation_le_sub nonzero ha hb lt).trans (sub_le_sub_direct upper lower))) width
  exact le_antisymm (le_of_not_gt (exclude hy hx insideY.1 insideX.2))
    (le_of_not_gt (exclude hx hy insideX.1 insideY.2))

/-- At equality with the separation bound, one regular endpoint still suffices for uniqueness. -/
theorem eq_of_width_le_separation {p : CoordinatePolynomial}
    (cell : Interval.Bounds) (width : cell.width ≤ separation p)
    (clear : p.eval cell.lower ≠ 0 ∨ p.eval cell.upper ≠ 0)
    {x y : Rational} (hx : p.eval x = 0) (hy : p.eval y = 0)
    (insideX : cell.Contains x) (insideY : cell.Contains y) : x = y := by
  have exclude {a b : Rational} (ha : p.eval a = 0) (hb : p.eval b = 0)
      (lower : cell.lower ≤ a) (upper : b ≤ cell.upper) (lt : a < b) : False := by
    have nonzero : p.isZero = false := clear.elim isZero_false_of_eval_ne isZero_false_of_eval_ne
    have bound := width.trans (separation_le_sub nonzero ha hb lt)
    apply (not_lt_of_ge bound)
    rcases clear with first | last
    · have strict := lt_of_le_of_ne lower (fun eq => first (eq.symm ▸ ha))
      exact (sub_lt_sub_left_direct strict b).trans_le (sub_le_sub_right_direct upper cell.lower)
    · have strict := lt_of_le_of_ne upper (fun eq => last (eq ▸ hb))
      exact (sub_lt_sub_right_direct strict a).trans_le (sub_le_sub_left_direct lower cell.upper)
  exact le_antisymm (le_of_not_gt (exclude hy hx insideY.1 insideX.2))
    (le_of_not_gt (exclude hx hy insideX.1 insideY.2))

private theorem CellSearch.point?_eq_some_iff_of_unique {p : CoordinatePolynomial} {cell : Interval.Bounds}
    (result : CellSearch p cell)
    (unique : ∀ {a b : Rational}, p.eval a = 0 → p.eval b = 0 → cell.Contains a → cell.Contains b → a = b)
    (x : Rational) : result.point? = some x ↔ cell.Contains x ∧ p.eval x = 0 := by
  cases result with
  | found y inside root =>
    constructor
    · intro same
      cases Option.some.inj same
      exact ⟨inside, root⟩
    · rintro ⟨other, otherRoot⟩
      exact congrArg some (unique root otherRoot inside other)
  | empty excludes =>
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨inside, root⟩
      exact (excludes x inside root).elim

/-- In a separating cell the readback returns precisely the rational roots lying in the cell. -/
theorem CellSearch.point?_eq_some_iff {p : CoordinatePolynomial} {cell : Interval.Bounds}
    (result : CellSearch p cell) (nonzero : p.isZero = false) (width : cell.width < separation p) (x : Rational) :
    result.point? = some x ↔ cell.Contains x ∧ p.eval x = 0 :=
  result.point?_eq_some_iff_of_unique (eq_of_width_lt_separation nonzero cell width) x

/-- At equality with the separation bound, one regular endpoint still gives exact rational-root readback
without requiring a separate nonvanishing witness. -/
theorem CellSearch.point?_eq_some_iff_le {p : CoordinatePolynomial} {cell : Interval.Bounds}
    (result : CellSearch p cell) (width : cell.width ≤ separation p)
    (clear : p.eval cell.lower ≠ 0 ∨ p.eval cell.upper ≠ 0) (x : Rational) :
    result.point? = some x ↔ cell.Contains x ∧ p.eval x = 0 :=
  result.point?_eq_some_iff_of_unique (eq_of_width_le_separation cell width clear) x

end Purelib.Polynomial.Dense.Rational.RootCandidates

end
