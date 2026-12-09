module

public import Purelib.RootIsolation.Sturm.Count.Basic
public import Purelib.Algebra.Galois.OrderedExtension.RationalRoot
import Purelib.RootIsolation.Sturm.Count.Interior
import Purelib.RootIsolation.Sturm.Count.RationalRoot
import Purelib.Polynomial.Dense.Rational.CauchyIndex.SignQuery.SturmTarski
import Purelib.Polynomial.Dense.Rational.CauchyIndex.SignQuery.Subdivision
import Purelib.Tactic.Ring

/-! Rational isolation of an ordered root away from the zero set of another polynomial. -/

public section

namespace Purelib.RootIsolation.Sturm.Count

open Purelib.Algebra.Galois
open Purelib.Algebra.Field (ExplicitField)
open Purelib.Data.Rat
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.CauchyIndex
open Purelib.RootIsolation.Sturm.Count.Basic (cellCount2)

/-- On a singleton cut a polynomial regular at one ordered realization is regular at every realization.

An integer multiple of its square minus one separates a purported zero from the known nonzero value. -/
theorem regular_at_other_realization {p q : CoordinatePolynomial} {c : Interval.Proper.Cell}
    (full : cellCount2 p c = 2)
    (clear : p.eval c.interval.lower ≠ 0 ∨ p.eval c.interval.upper ≠ 0)
    (a b : RationalOrderedRoot p c.interval.lower c.interval.upper)
    (regular : evalPolyRing a.embedding.ringMap q a.point ≠ 0) :
    evalPolyRing b.embedding.ringMap q b.point ≠ 0 := by
  intro zero
  let x := evalPolyRing a.embedding.ringMap q a.point
  let norm := x * x
  let bound := a.order.archimedean norm⁻¹
  let test := DensePolynomial.scale (bound.val : Fraction.Rational) (q * q) - DensePolynomial.constant 1
  have value (r : RationalOrderedRoot p c.interval.lower c.interval.upper) :
      evalPolyRing r.embedding.ringMap test r.point =
        (bound.val : AlgElem r.field.toFinAlgebra) *
          (evalPolyRing r.embedding.ringMap q r.point * evalPolyRing r.embedding.ringMap q r.point) - 1 := by
    unfold test
    rw [evalPolyRing_sub charZero_rational, evalPolyRing_scale charZero_rational, evalPolyRing_mul charZero_rational,
      evalPolyRing_constant, r.embedding.ringMap.map_one, r.embedding.ringMap.map_natCast]
  have high : a.order.Pos (evalPolyRing a.embedding.ringMap test a.point) := by
    rw [value]
    change a.order.Pos ((bound.val : AlgElem a.field.toFinAlgebra) * norm - 1)
    have h := a.order.pos_mul (a.order.pos_sq regular) bound.property
    change a.order.Pos (norm * ((bound.val : AlgElem a.field.toFinAlgebra) - norm⁻¹)) at h
    rwa [mul_sub, mul_comm norm (bound.val : AlgElem a.field.toFinAlgebra),
      ExplicitField.mul_inv_cancel _ (ExplicitField.mul_ne_zero regular regular)] at h
  have low : b.order.Pos (-(evalPolyRing b.embedding.ringMap test b.point)) := by
    rw [value, zero, zero_mul, mul_zero, zero_sub, neg_neg]
    exact b.order.pos_one
  have queries := (RootSign.singleton_read (queried := test) c.interval full clear).2
  have absurd : (2 : Int) = -2 := ((queries a).1 high).symm.trans ((queries b).2 low)
  cases absurd

/-- A rational subcut around the specified root excludes every root of a polynomial regular there.
Both ends of the subcut are regular for both polynomials. -/
theorem exists_clear_subcut {p q : CoordinatePolynomial} (outer : Interval.Proper.Cell) (nz : p.isZero = false)
    (root : RationalOrderedRoot p outer.interval.lower outer.interval.upper)
    (regular : evalPolyRing root.embedding.ringMap q root.point ≠ 0) :
    ∃ c : Interval.Proper.Cell, c.interval.Refines outer.interval ∧
      root.order.Lt (root.embedding.ringMap.toFun c.interval.lower) root.point ∧
      root.order.Lt root.point (root.embedding.ringMap.toFun c.interval.upper) ∧
      p.eval c.interval.lower ≠ 0 ∧ p.eval c.interval.upper ≠ 0 ∧
      q.eval c.interval.lower ≠ 0 ∧ q.eval c.interval.upper ≠ 0 ∧ cellCount2 q c = 0 := by
  have qnz : q.isZero = false := by
    cases h : q.isZero with
    | false => rfl
    | true =>
      apply False.elim (regular _)
      rw [← evalPolyRing_normalize, DensePolynomial.normalize_eq_zero_of_isZero h]
      rfl
  let joint := p * q
  have jnz : joint.isZero = false := DensePolynomial.isZero_mul_eq_false nz qnz
  let j := root.of_equation (q := joint)
    ((evalPolyRing_mul charZero_rational root.embedding.ringMap p q root.point).trans
      ((congrArg (· * _) root.is_root).trans (zero_mul _)))
  let inner := regularInterior joint jnz outer
  obtain ⟨above, below⟩ := inner.covers j
  let r : RationalOrderedRoot joint inner.cell.interval.lower inner.cell.interval.upper :=
    { j with above := above, below := below }
  let depth := isolationDepth joint jnz inner.cell
  obtain ⟨c, member, l, u⟩ := leaf_with_root jnz depth inner.cell r
  let s : RationalOrderedRoot joint c.interval.lower c.interval.upper := { r with above := l, below := u }
  have fits := EventPartition.Subdivision.build_leaf_refines _ _ jnz depth inner.cell member
  obtain ⟨lc, uc⟩ := query_leaf_clear jnz depth inner.cell member inner.lowerClear inner.upperClear
  have both (t : Fraction.Rational) (ok : joint.eval t ≠ 0) : p.eval t ≠ 0 ∧ q.eval t ≠ 0 := by
    change (p * q).eval t ≠ 0 at ok
    rw [DensePolynomial.eval_mul] at ok
    exact ⟨fun z => ok (by rw [z, zero_mul]), fun z => ok (by rw [z, mul_zero])⟩
  have lower := both _ lc
  have upper := both _ uc
  refine ⟨c, ⟨inner.fits.1.trans fits.1, fits.2.trans inner.fits.2⟩, l, u, lower.1, upper.1, lower.2, upper.2, ?_⟩
  apply (zero_iff_no_root c lower.2 upper.2).mpr
  rintro ⟨other⟩
  let t := other.of_equation (q := joint)
    ((evalPolyRing_mul charZero_rational other.embedding.ringMap p q other.point).trans
      ((congrArg (_ * ·) other.is_root).trans (mul_zero _)))
  rcases resolved inner.cell inner.lowerClear inner.upperClear (Nat.le_refl depth) c member with empty | full
  · exact empty.2 ⟨s⟩
  · exact regular_at_other_realization full.1 (.inl lc) s t regular other.is_root

/-- A rational polynomial nonnegative throughout a rational interval remains nonnegative at an
ordered algebraic point in its interior. A negative value would force a sign-changing subinterval
inside a rational neighborhood certified clear for that polynomial. -/
theorem nonneg_at_root {p q : CoordinatePolynomial} (outer : Interval.Proper.Cell) (nz : p.isZero = false)
    (r : RationalOrderedRoot p outer.interval.lower outer.interval.upper)
    (bound : ∀ t, outer.interval.Contains t → 0 ≤ q.eval t) :
    r.order.Nonneg (evalPolyRing r.embedding.ringMap q r.point) := by
  rcases r.order.trichotomy (evalPolyRing r.embedding.ringMap q r.point) with zero | pos | neg
  · exact .inl zero
  · exact .inr pos
  · have regular : evalPolyRing r.embedding.ringMap q r.point ≠ 0 := by
      intro z
      rw [z, neg_zero] at neg
      exact r.order.not_pos_zero neg
    obtain ⟨c, fits, above, below, _, _, lc, uc, empty⟩ := exists_clear_subcut outer nz r regular
    let s : RationalOrderedRoot p c.interval.lower c.interval.upper := { r with above, below }
    have positive := lt_of_le_of_ne (bound _ ⟨fits.1, c.proper.le.trans fits.2⟩) lc.symm
    have opp := r.order.pos_mul ((r.scalar_pos_iff _).mpr positive) neg
    rw [mul_neg] at opp
    exact ((zero_iff_no_root c lc uc).mp empty (s.exists_root_left_of_crossing opp)).elim

/-- A uniform positive rational floor on the interval gives strict positivity at each ordered realization. -/
theorem pos_at_root_of_floor {p q : CoordinatePolynomial} (outer : Interval.Proper.Cell) (nz : p.isZero = false)
    (r : RationalOrderedRoot p outer.interval.lower outer.interval.upper) {g : Fraction.Rational}
    (positive : 0 < g) (bound : ∀ t, outer.interval.Contains t → g ≤ q.eval t) :
    r.order.Pos (evalPolyRing r.embedding.ringMap q r.point) := by
  have floor := nonneg_at_root (q := q - DensePolynomial.constant g) outer nz r (fun t inside => by
    rw [DensePolynomial.eval_sub, DensePolynomial.eval_constant]
    exact Fraction.Order.Arithmetic.sub_nonneg_direct (bound t inside))
  rw [evalPolyRing_sub charZero_rational, evalPolyRing_constant] at floor
  have result := r.order.pos_add_nonneg ((r.scalar_pos_iff g).mpr positive) floor
  change r.order.Pos (r.embedding.ringMap.toFun g + (_ - r.embedding.ringMap.toFun g)) at result
  rwa [show r.embedding.ringMap.toFun g + (evalPolyRing r.embedding.ringMap q r.point - r.embedding.ringMap.toFun g) =
    evalPolyRing r.embedding.ringMap q r.point by ring1] at result

/-- A rational polynomial nonpositive throughout a rational interval remains nonpositive at an
ordered algebraic point in its interior. -/
theorem nonpos_at_root {p q : CoordinatePolynomial} (outer : Interval.Proper.Cell) (nz : p.isZero = false)
    (r : RationalOrderedRoot p outer.interval.lower outer.interval.upper)
    (bound : ∀ t, outer.interval.Contains t → q.eval t ≤ 0) :
    r.order.Nonneg (-(evalPolyRing r.embedding.ringMap q r.point)) := by
  have h := nonneg_at_root (q := -q) outer nz r (fun t inside => by
    rw [DensePolynomial.eval_neg]
    simpa only [neg_zero] using Fraction.Order.Arithmetic.neg_le_neg_direct (bound t inside))
  rwa [evalPolyRing_neg charZero_rational] at h

/-- A uniform negative rational ceiling on the interval gives strict negativity at each ordered realization. -/
theorem neg_at_root_of_ceiling {p q : CoordinatePolynomial} (outer : Interval.Proper.Cell) (nz : p.isZero = false)
    (r : RationalOrderedRoot p outer.interval.lower outer.interval.upper) {g : Fraction.Rational}
    (negative : g < 0) (bound : ∀ t, outer.interval.Contains t → q.eval t ≤ g) :
    r.order.Pos (-(evalPolyRing r.embedding.ringMap q r.point)) := by
  have negPos : 0 < -g := by
    simpa only [neg_zero] using Fraction.Order.Arithmetic.neg_lt_neg_direct negative
  have h := pos_at_root_of_floor (q := -q) outer nz r negPos (fun t inside => by
    rw [DensePolynomial.eval_neg]
    exact Fraction.Order.Arithmetic.neg_le_neg_direct (bound t inside))
  rwa [evalPolyRing_neg charZero_rational] at h

end Purelib.RootIsolation.Sturm.Count

end
