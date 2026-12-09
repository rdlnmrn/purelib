module

public import Purelib.Polynomial.Dense.Rational.RootCandidates
public import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.List.Sort.RationalKey.Basic
import Purelib.Data.List.Map
import Purelib.Data.List.Filter
import Purelib.Data.List.Membership

/-! Canonical increasing rational roots on a closed interval. -/

public section

namespace Purelib.Polynomial.Dense.Rational.RootCandidates

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.List
open Purelib.Data.List.Sort.RationalKey.Basic (sort keys_sort pairwise_sort)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)

/-- Sort rational coordinates and retain one occurrence per value. -/
def orderedPoints (xs : List Rational) : List Rational := sort id xs

/-- Canonicalization preserves precisely the supplied rational coordinates. -/
theorem mem_orderedPoints (xs : List Rational) (x : Rational) : x ∈ orderedPoints xs ↔ x ∈ xs := by
  have keys := keys_sort id xs x
  rw [Map.map_id, Map.map_id] at keys
  exact keys

/-- The canonical coordinates are strictly increasing, including when the inputs repeat. -/
theorem orderedPoints_pairwise (xs : List Rational) : (orderedPoints xs).Pairwise (· < ·) :=
  pairwise_sort id xs

/-- Two strictly increasing rational lists coincide if they have the same members. -/
theorem eq_of_ordered_mem {xs ys : List Rational} (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·))
    (members : ∀ x, x ∈ xs ↔ x ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact (List.not_mem_nil ((members y).mpr (.head _))).elim
  | cons x xs ih =>
    cases ys with
    | nil => exact (List.not_mem_nil ((members x).mp (.head _))).elim
    | cons y ys =>
      have xx := List.pairwise_cons.mp hx
      have yy := List.pairwise_cons.mp hy
      have eq : x = y := by
        rcases Membership.mem_cons.mp ((members x).mp (.head _)) with h | ex
        · exact h
        rcases Membership.mem_cons.mp ((members y).mpr (.head _)) with h | ey
        · exact h.symm
        · exact (lt_asymm (xx.1 y ey) (yy.1 x ex)).elim
      subst y
      apply congrArg (List.cons x)
      apply ih xx.2 yy.2
      intro t
      constructor
      · intro h
        exact (Membership.mem_cons.mp ((members t).mp (.tail _ h))).resolve_left (ne_of_gt (xx.1 t h))
      · intro h
        exact (Membership.mem_cons.mp ((members t).mpr (.tail _ h))).resolve_left (ne_of_gt (yy.1 t h))

/-- The exact increasing rational root coordinates in the given bounds for a nonzero polynomial. -/
def ordered (p : CoordinatePolynomial) (cell : Interval.Bounds) : List Rational :=
  orderedPoints ((candidates p).filter fun x => decide (cell.Contains x))

/-- Root coordinates have strictly increasing order. -/
theorem ordered_pairwise (p : CoordinatePolynomial) (cell : Interval.Bounds) :
    (ordered p cell).Pairwise (· < ·) := orderedPoints_pairwise _

/-- A coordinate is retained exactly when it is in the cell and is a root of the original polynomial. -/
theorem mem_ordered {p : CoordinatePolynomial} (nz : p.isZero = false) (cell : Interval.Bounds) (x : Rational) :
    x ∈ ordered p cell ↔ cell.Contains x ∧ p.eval x = 0 := by
  unfold ordered
  constructor
  · intro member
    obtain ⟨candidate, inside⟩ := Filter.mem_filter.mp ((mem_orderedPoints _ _).mp member)
    exact ⟨of_decide_eq_true inside, eval_eq_zero_of_mem_candidates candidate⟩
  · rintro ⟨inside, root⟩
    exact (mem_orderedPoints _ _).mpr (Filter.mem_filter.mpr ⟨root_mem_candidates _ nz _ root, decide_eq_true inside⟩)

end Purelib.Polynomial.Dense.Rational.RootCandidates

end
