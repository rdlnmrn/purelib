module

public import Purelib.LinearAlgebra.SpectralFlow.Scalar.Algebraic
import Purelib.RootIsolation.Sturm.Count.Comparison
import Purelib.RootIsolation.Sturm.Count.Localization
import Purelib.Tactic.QuotientFreeOmega

/-! Transport of isolated determinant events across polynomial factors regular at the crossing. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Scalar.AlgebraicEvent

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.Galois
open Purelib.Data.Rat
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.RootIsolation.Sturm.Count
open Purelib.RootIsolation.Sturm.Count.Basic (cellCount2)

private theorem products_over {p q a b : CoordinatePolynomial}
    (same : ∀ t, p.eval t * a.eval t = q.eval t * b.eval t)
    {K : Type*} [CommRing K] (φ : RingMap Fraction.Rational K) (x : K) :
    evalPolyRing φ p x * evalPolyRing φ a x = evalPolyRing φ q x * evalPolyRing φ b x := by
  have id := evalPolyRing_eval_congr charZero_rational φ (p := p * a) (q := q * b) x (fun t => by
    rw [DensePolynomial.eval_mul, DensePolynomial.eval_mul, same t])
  rwa [evalPolyRing_mul charZero_rational, evalPolyRing_mul charZero_rational] at id

private theorem zeros_iff {K : Type*} [ExplicitField K] {x y a b : K} (left : a ≠ 0) (right : b ≠ 0)
    (same : x * a = y * b) : x = 0 ↔ y = 0 := by
  constructor
  · intro z
    apply ExplicitField.eq_zero_of_mul_eq_zero_left right
    rw [mul_comm b, ← same, z, zero_mul]
  · intro z
    apply ExplicitField.eq_zero_of_mul_eq_zero_left left
    rw [mul_comm a, same, z, zero_mul]

private theorem factors_clear {K : Type*} [CommRing K] {a b : K} (clear : a * b ≠ 0) : a ≠ 0 ∧ b ≠ 0 :=
  ⟨fun z => clear (by rw [z, zero_mul]), fun z => clear (by rw [z, mul_zero])⟩

/-- On a cut where both multipliers are regular, replacing one side of a polynomial product identity by
the other preserves the isolating cut and its exact vanishing order. -/
def replaceRegularFactors {p q a b : CoordinatePolynomial} (e : AlgebraicEvent p)
    (same : ∀ t, p.eval t * a.eval t = q.eval t * b.eval t)
    (clear : (a * b).eval e.cell.interval.lower ≠ 0 ∨ (a * b).eval e.cell.interval.upper ≠ 0)
    (empty : cellCount2 (a * b) e.cell = 0) : AlgebraicEvent q := by
  obtain ⟨lo, hi⟩ := endpoints_clear_of_count_zero e.cell.interval empty clear
  have points (x : Fraction.Rational) (inside : e.cell.interval.Contains x) : p.eval x ≠ 0 ↔ q.eval x ≠ 0 := by
    have clear := eval_ne_zero_of_count_zero e.cell.interval lo hi empty inside
    rw [DensePolynomial.eval_mul] at clear
    obtain ⟨left, right⟩ := factors_clear clear
    have iff := zeros_iff left right (same x)
    exact ⟨fun h z => h (iff.mpr z), fun h z => h (iff.mp z)⟩
  have atRoot {f : CoordinatePolynomial} {c : Interval.Proper.Cell} (fits : c.interval.Refines e.cell.interval)
      (r : RationalOrderedRoot f c.interval.lower c.interval.upper) :
      evalPolyRing r.embedding.ringMap a r.point ≠ 0 ∧ evalPolyRing r.embedding.ringMap b r.point ≠ 0 := by
    apply factors_clear
    intro z
    let witness := r.of_equation ((evalPolyRing_mul charZero_rational r.embedding.ringMap a b r.point).trans z)
    exact (zero_iff_no_root e.cell lo hi).mp empty ⟨witness.widen fits.1 fits.2⟩
  have eqRoot {f : CoordinatePolynomial} {c : Interval.Proper.Cell} (fits : c.interval.Refines e.cell.interval)
      (r : RationalOrderedRoot f c.interval.lower c.interval.upper) :
      evalPolyRing r.embedding.ringMap p r.point = 0 ↔ evalPolyRing r.embedding.ringMap q r.point = 0 :=
    zeros_iff (atRoot fits r).1 (atRoot fits r).2 (products_over same _ _)
  have count := count_eq_of_roots_iff e.cell e.lowerClear e.upperClear points (fun c fits =>
    ⟨fun ⟨r⟩ => ⟨r.of_equation ((eqRoot fits r).mp r.is_root)⟩,
     fun ⟨r⟩ => ⟨r.of_equation ((eqRoot fits r).mpr r.is_root)⟩⟩)
  have left := (points _ ⟨le_rfl, e.cell.proper.le⟩).mp e.lowerClear
  have right := (points _ ⟨e.cell.proper.le, le_rfl⟩).mp e.upperClear
  have full := count.symm.trans e.singleton
  refine ⟨e.cell, left, right, full, e.order, ?_⟩
  obtain ⟨r⟩ := e.inhabited
  let s := r.of_equation ((eqRoot ⟨le_rfl, le_rfl⟩ r).mp r.is_root)
  let φ := r.embedding.ringMap
  have reg := atRoot ⟨le_rfl, le_rfl⟩ r
  have pa := (e.factor r).2.2.mul (HasRootOrder.of_ne_zero (p := Map.map φ.toFun a) reg.1)
  have qb := (multiplicity_spec e.cell.interval full (.inl left) s).2.2.mul
    (HasRootOrder.of_ne_zero (p := Map.map φ.toFun b) reg.2)
  obtain ⟨res, ok, fact⟩ := qb
  apply pa.unique r.order.charZero
  refine ⟨res, ok, fun x => ?_⟩
  rw [DensePolynomial.eval_mul]
  exact (products_over same φ x).trans ((DensePolynomial.eval_mul _ _ x).symm.trans (fact x))

/-- Multiplication by a nonzero rational scalar preserves the entire isolating cell and its order,
and multiplies the signed jump by the sign of the scalar. -/
theorem exists_scaled {p q : CoordinatePolynomial} (e : AlgebraicEvent p) {k : Fraction.Rational}
    (nz : k ≠ 0) (same : ∀ t, q.eval t = p.eval t * k) :
    ∃ f : AlgebraicEvent q, f.cell = e.cell ∧ f.order = e.order ∧ f.jump = e.jump * Sign.Basic.sign k := by
  let a : CoordinatePolynomial := DensePolynomial.constant k
  let b : CoordinatePolynomial := DensePolynomial.constant 1
  have identity (t : Fraction.Rational) : p.eval t * a.eval t = q.eval t * b.eval t := by
    unfold a b
    rw [DensePolynomial.eval_constant, DensePolynomial.eval_constant, mul_one, same t]
  have clear (t : Fraction.Rational) : (a * b).eval t ≠ 0 := by
    unfold a b
    rwa [DensePolynomial.eval_mul, DensePolynomial.eval_constant, DensePolynomial.eval_constant, mul_one]
  have empty : cellCount2 (a * b) e.cell = 0 := by
    apply (zero_iff_no_root e.cell (clear _) (clear _)).mpr
    rintro ⟨s⟩
    have z := s.is_root
    change evalPolyRing s.embedding.ringMap (a * b) s.point = 0 at z
    unfold a b at z
    rw [evalPolyRing_mul charZero_rational, evalPolyRing_constant, evalPolyRing_constant,
      s.embedding.ringMap.map_one, mul_one] at z
    exact nz (s.embedding_injective (z.trans s.embedding.ringMap.map_zero.symm))
  let f := e.replaceRegularFactors identity (.inl (clear _)) empty
  refine ⟨f, rfl, rfl, ?_⟩
  have twiceF := f.two_mul_jump
  have twiceE := e.two_mul_jump
  change 2 * f.jump = Sign.Basic.sign (q.eval e.cell.interval.upper) -
    Sign.Basic.sign (q.eval e.cell.interval.lower) at twiceF
  rw [same, same, Sign.Basic.sign_mul, Sign.Basic.sign_mul] at twiceF
  rcases lt_or_gt_of_ne nz with neg | pos
  · rw [Sign.Basic.sign_of_neg neg] at twiceF ⊢
    omega0
  · rw [Sign.Basic.sign_of_pos pos] at twiceF ⊢
    omega0

/-- Shrink an isolated cut around the specified realization until both multipliers are regular, then
transport its root and order. The retained product has zero Sturm count throughout the returned cut. -/
theorem exists_replacement {p q a b : CoordinatePolynomial} (e : AlgebraicEvent p)
    (r : RationalOrderedRoot p e.cell.interval.lower e.cell.interval.upper)
    (same : ∀ t, p.eval t * a.eval t = q.eval t * b.eval t)
    (left : evalPolyRing r.embedding.ringMap a r.point ≠ 0) (right : evalPolyRing r.embedding.ringMap b r.point ≠ 0) :
    ∃ f : AlgebraicEvent q, f.cell.interval.Refines e.cell.interval ∧ cellCount2 p f.cell = 2 ∧ f.order = e.order ∧
      (a * b).eval f.cell.interval.lower ≠ 0 ∧ (a * b).eval f.cell.interval.upper ≠ 0 ∧
      cellCount2 (a * b) f.cell = 0 := by
  have regular : evalPolyRing r.embedding.ringMap (a * b) r.point ≠ 0 := by
    rw [evalPolyRing_mul charZero_rational]
    exact ExplicitField.mul_ne_zero left right
  obtain ⟨c, fits, above, below, _, _, l, u, empty⟩ := exists_clear_subcut e.cell
    (DensePolynomial.isZero_false_of_eval_ne e.lowerClear) r regular
  let inner : RationalOrderedRoot p c.interval.lower c.interval.upper := { r with above, below }
  have two := (singleton_subcell e.singleton (.inl e.lowerClear) fits inner).2.2.1
  let narrowed := e.refine c fits two
  exact ⟨narrowed.replaceRegularFactors same (.inl l) empty, fits, two, rfl, l, u, empty⟩

end Purelib.LinearAlgebra.SpectralFlow.Scalar.AlgebraicEvent

end
