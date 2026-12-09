module

public import Purelib.Polynomial.Dense.Rational.RootCandidates
public import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.List.Search
import Purelib.Polynomial.Dense.Arithmetic
meta import Purelib.Elab.ConstructiveInjectivity

/-! Exact rational root search on a closed interval. -/

public section

namespace Purelib.Polynomial.Dense.Rational.RootCandidates

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.List
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Basic.DensePolynomial (eval_eq_zero_of_isZero)

set_option genInjectivity false in
/-- An exact rational root in a closed cell, or a proof that every rational point in the cell is regular. -/
inductive CellSearch (p : CoordinatePolynomial) (cell : Interval.Bounds) where
  /-- The returned rational parameter belongs to the original cell and evaluates to zero. -/
  | found (point : Rational) (inside : cell.Contains point) (root : p.eval point = 0)
  /-- No rational point of this cell is a root of the polynomial. -/
  | empty (excludes : ∀ x, cell.Contains x → p.eval x ≠ 0)

constructive_injectivity CellSearch

/-- Search closed cells against a shared list of exact candidates. For the zero polynomial return the lower endpoint. -/
def locate (p : CoordinatePolynomial) : (cell : Interval.Bounds) → CellSearch p cell := by
  cases zero : p.isZero with
  | true =>
    exact fun cell => .found cell.lower ⟨le_rfl, cell.valid⟩
      (eval_eq_zero_of_isZero zero _)
  | false =>
    let points := candidates p
    intro cell
    match found : points.find? (fun x => decide (cell.Contains x)) with
    | some x =>
      exact .found x
        (of_decide_eq_true (Search.find?_eq_some_accepts_certificate
          (predicate := fun t => decide (cell.Contains t)) found))
        (eval_eq_zero_of_mem_candidates (Search.find?_eq_some_mem_certificate found))
    | none =>
      refine .empty fun x inside root => ?_
      have rejected := Search.find?_eq_none.mp found x (root_mem_candidates p zero x root)
      exact Bool.noConfusion ((decide_eq_true inside).symm.trans rejected)

/-- Read the selected rational coordinate, when present. -/
@[expose] def CellSearch.point? {p : CoordinatePolynomial} {cell : Interval.Bounds} :
    CellSearch p cell → Option Rational
  | .found x _ _ => some x
  | .empty _ => none

/-- An empty readback is equivalent to absence of rational roots on the entire closed cell at any width. -/
theorem CellSearch.point?_eq_none_iff {p : CoordinatePolynomial} {cell : Interval.Bounds}
    (result : CellSearch p cell) : result.point? = none ↔ ∀ x, cell.Contains x → p.eval x ≠ 0 := by
  cases result with
  | empty excludes => exact ⟨fun _ => excludes, fun _ => rfl⟩
  | found x inside root =>
    constructor
    · intro impossible
      cases impossible
    · intro excludes
      exact (excludes x inside root).elim

end Purelib.Polynomial.Dense.Rational.RootCandidates

end
