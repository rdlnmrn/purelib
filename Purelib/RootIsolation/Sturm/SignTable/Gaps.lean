module

public import Purelib.RootIsolation.Sturm.SignTable.Basic
import Purelib.RootIsolation.Sturm.Count.Localization
import Purelib.Algebra.Galois.Correspondence
import Purelib.Data.List.Fold
import Purelib.RootIsolation.Sturm.Count.Interior

/-! Signs on root-free intervals in finite ordered extensions and simultaneous rational sampling. -/

public section

namespace Purelib.RootIsolation.Sturm

open Purelib.Algebra.Galois
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Polynomial.Dense
open Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Product.List (polynomialProduct)

private theorem positive_iff_left {p q : CoordinatePolynomial} {a b : Rational} (r : RationalOrderedRoot p a b)
    (regular : q.eval a ≠ 0) (empty : ¬ Nonempty (RationalOrderedRoot q a b)) :
    r.order.Pos (evalPolyRing r.embedding.ringMap q r.point) ↔ 0 < q.eval a := by
  constructor
  · intro pos
    rcases lt_trichotomy (q.eval a) 0 with neg | zero | positive
    · have opp := r.order.pos_mul ((r.scalar_neg_lt _).mpr neg) pos
      rw [neg_mul] at opp
      exact (empty (r.exists_root_left_of_crossing opp)).elim
    · exact (regular zero).elim
    · exact positive
  · intro pos
    rcases r.order.trichotomy (evalPolyRing r.embedding.ringMap q r.point) with zero | positive | neg
    · exact (empty ⟨r.of_equation zero⟩).elim
    · exact positive
    · have opp := r.order.pos_mul ((r.scalar_pos_iff _).mpr pos) neg
      rw [mul_neg] at opp
      exact (empty (r.exists_root_left_of_crossing opp)).elim

/-- The lower rational probe gives the exact nonzero sign at any finite ordered point strictly within the gap. -/
theorem SignTable.sign_in_extension {ps : List CoordinatePolynomial} {cell : Interval.Proper.Cell}
    (table : SignTable ps cell) {a b : Rational} (lo : cell.interval.lower ≤ a) (ab : a ≤ b)
    (hi : b ≤ cell.interval.upper) (free : table.RootFree a b) {q : CoordinatePolynomial} (mem : q ∈ ps)
    {p : CoordinatePolynomial} (r : RationalOrderedRoot p a b) :
    evalPolyRing r.embedding.ringMap q r.point ≠ 0 ∧
      (r.order.Pos (evalPolyRing r.embedding.ringMap q r.point) ↔ 0 < q.eval a) := by
  have empty : ¬ Nonempty (RationalOrderedRoot q a b) := by
    rintro ⟨w⟩
    exact table.excludes mem (w.widen lo hi) free (w.order.le_of_lt w.above) (w.order.le_of_lt w.below)
  exact ⟨fun zero => empty ⟨r.of_equation zero⟩,
    positive_iff_left r (table.gap_regular lo hi (le_refl _) ab free mem) empty⟩

/-- Every simultaneous strict sign condition at an algebraic point holds on a single rational neighborhood.

The interval is strictly around the original point in its own field. All rational interior probes work for
the entire family, including when the original point was itself a rational endpoint of another interval. -/
theorem positive_neighborhood {p : CoordinatePolynomial} {cell : Interval.Proper.Cell}
    (r : RationalOrderedRoot p cell.interval.lower cell.interval.upper) (ps : List CoordinatePolynomial)
    (pos : ∀ q ∈ ps, r.order.Pos (evalPolyRing r.embedding.ringMap q r.point)) :
    ∃ c : Interval.Proper.Cell, c.interval.Refines cell.interval ∧
      r.order.Lt (r.embedding.ringMap.toFun c.interval.lower) r.point ∧
      r.order.Lt r.point (r.embedding.ringMap.toFun c.interval.upper) ∧
      ∀ t, c.interval.lower < t → t < c.interval.upper → ∀ q ∈ ps, 0 < q.eval t := by
  let ann := annihilatingPoly r.field r.point
  have annihilates : evalPolyRing r.embedding.ringMap ann.val r.point = 0 := by
    exact (Purelib.Data.List.Fold.foldl_map r.embedding.ringMap.toFun
      (fun a v => a * r.point + v) ann.val.coeffs 0).trans ann.property.2.2
  let w := r.of_equation annihilates
  obtain ⟨c, fits, above, below, _, _, l, u, zero⟩ :=
    Count.exists_clear_subcut cell ann.property.1 w
      (eval_polynomialProduct_ne_zero (r.order.pos_ne_zero r.order.pos_one) r.embedding.ringMap ps r.point
        (fun q m => r.order.pos_ne_zero (pos q m)))
  let s : RationalOrderedRoot p c.interval.lower c.interval.upper := { r with above, below }
  have noProduct := (Count.zero_iff_no_root c l u).mp zero
  refine ⟨c, fits, above, below, ?_⟩
  intro t tl tu q mem
  have empty : ¬ Nonempty (RationalOrderedRoot q c.interval.lower c.interval.upper) := by
    rintro ⟨v⟩
    exact noProduct ⟨v.of_equation (product_zero mem v)⟩
  have lower := Purelib.Polynomial.Dense.Rational.Product.List.eval_ne_zero_of_mem_of_polynomialProduct mem l
  have posL := (positive_iff_left s lower empty).mp (pos q mem)
  let scalar := RationalOrderedRoot.of_rational (0 : CoordinatePolynomial) tl tu (DensePolynomial.eval_zero _)
  have atT := (positive_iff_left scalar lower empty).mpr posL
  rw [show scalar.point = scalar.embedding.ringMap.toFun t from RationalOrderedRoot.of_rational_point _ tl tu _,
    evalPolyRing_at_scalar] at atT
  exact (scalar.scalar_pos_iff _).mp atT

end Purelib.RootIsolation.Sturm

end
