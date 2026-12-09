module

public import Purelib.RootIsolation.Sturm.Count.Basic
public import Purelib.Algebra.Galois.OrderedExtension.RationalRoot
import Purelib.RootIsolation.Sturm.Count.Interior
import Purelib.Polynomial.Dense.Power
import Purelib.Polynomial.Dense.Rational.Roots.Extension
import Purelib.Polynomial.Dense.Rational.CauchyIndex.SignQuery.Subdivision
import Purelib.Tactic.QuotientFreeOmega

/-! Comparison of distinct Sturm counts by ordered root realizations on rational subintervals. -/

public section

namespace Purelib.RootIsolation.Sturm.Count

open Purelib.Algebra.Galois
open Purelib.Algebra.Field (ExplicitField)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.CauchyIndex
open EventPartition (Subdivision)
open Purelib.RootIsolation.Sturm.Count.Basic (sturmRootCount2 cellCount2 sturmRootCount2_refl)

/-- If every interior ordered root of `p` on a rational subcut also yields an interior root of `q`
and `q` is regular wherever `p` is regular on the cell, then `cellCount2 p cell ≤ cellCount2 q cell`. -/
theorem count_le_of_roots {p q : CoordinatePolynomial} (cell : Interval.Proper.Cell)
    (lo : p.eval cell.interval.lower ≠ 0) (hi : p.eval cell.interval.upper ≠ 0)
    (regular : ∀ x, cell.interval.Contains x → p.eval x ≠ 0 → q.eval x ≠ 0)
    (roots : ∀ c : Interval.Proper.Cell, c.interval.Refines cell.interval →
      Nonempty (RationalOrderedRoot p c.interval.lower c.interval.upper) →
      Nonempty (RationalOrderedRoot q c.interval.lower c.interval.upper)) : cellCount2 p cell ≤ cellCount2 q cell := by
  let nz := Purelib.Polynomial.Dense.Basic.DensePolynomial.isZero_false_of_eval_ne lo
  let d := isolationDepth p nz cell
  let leaves := (Subdivision.build (.constant 1) p nz d cell).leaves
  have leafLe (c : Interval.Proper.Cell) (m : c ∈ leaves) : cellCount2 p c ≤ cellCount2 q c := by
    have fits := Subdivision.build_leaf_refines _ _ nz d cell m
    obtain ⟨l, u⟩ := query_leaf_clear nz d cell m lo hi
    have lq := regular _ ⟨fits.1, c.proper.le.trans fits.2⟩ l
    have uq := regular _ ⟨fits.1.trans c.proper.le, fits.2⟩ u
    obtain ⟨k, count, _⟩ := count_and_sign c.proper.le lq uq
    change cellCount2 q c = (k : Int) + k at count
    rcases resolved cell lo hi (Nat.le_refl d) c m with empty | full
    · rw [empty.1, count]
      omega0
    · have positive := (positive_iff_root c lq uq).mpr (roots c fits full.2)
      rw [full.1]
      omega0
  have sumLe (xs : List Interval.Proper.Cell) (each : ∀ c ∈ xs, cellCount2 p c ≤ cellCount2 q c) :
      (xs.map (cellCount2 p)).sum ≤ (xs.map (cellCount2 q)).sum := by
    induction xs with
    | nil => exact Int.le_refl _
    | cons c cs ih =>
      exact Int.add_le_add (each c (.head _)) (ih fun x m => each x (.tail c m))
  have pRead := EventPartition.Index.build_cellIndex2_sum_for (Derivative.derivative p) p (.constant 1) p nz d cell
  have qRead := EventPartition.Index.build_cellIndex2_sum_for (Derivative.derivative q) q (.constant 1) p nz d cell
  calc
    cellCount2 p cell = (leaves.map (cellCount2 p)).sum := pRead
    _ ≤ (leaves.map (cellCount2 q)).sum := sumLe leaves leafLe
    _ = cellCount2 q cell := qRead.symm

/-- Regular polynomials with the same interior roots on all rational subcuts have the same distinct-root count.

The roots on a subcut may be realized in different finite ordered extensions. -/
theorem count_eq_of_roots_iff {p q : CoordinatePolynomial} (cell : Interval.Proper.Cell)
    (lo : p.eval cell.interval.lower ≠ 0) (hi : p.eval cell.interval.upper ≠ 0)
    (regular : ∀ x, cell.interval.Contains x → (p.eval x ≠ 0 ↔ q.eval x ≠ 0))
    (roots : ∀ c : Interval.Proper.Cell, c.interval.Refines cell.interval →
      (Nonempty (RationalOrderedRoot p c.interval.lower c.interval.upper) ↔
       Nonempty (RationalOrderedRoot q c.interval.lower c.interval.upper))) :
    cellCount2 p cell = cellCount2 q cell := by
  apply Int.le_antisymm
  · exact count_le_of_roots cell lo hi (fun x m => (regular x m).mp) (fun c m => (roots c m).mp)
  · exact count_le_of_roots cell ((regular _ ⟨le_rfl, cell.proper.le⟩).mp lo)
      ((regular _ ⟨cell.proper.le, le_rfl⟩).mp hi) (fun x m => (regular x m).mpr) (fun c m => (roots c m).mpr)

/-- Negating a polynomial preserves its distinct interior root count on regular cuts. -/
theorem count_neg {p : CoordinatePolynomial} (cell : Interval.Proper.Cell)
    (lo : p.eval cell.interval.lower ≠ 0) (hi : p.eval cell.interval.upper ≠ 0) :
    cellCount2 p cell = cellCount2 (-p) cell := by
  apply count_eq_of_roots_iff cell lo hi
  · intro x _
    rw [Basic.DensePolynomial.eval_neg]
    exact ⟨fun nz eq => nz (Purelib.Algebra.Group.eq_zero_of_neg_eq_zero eq),
      fun nz eq => nz (by rw [eq, neg_zero])⟩
  · intro c _
    have eq {f : CoordinatePolynomial} (r : RationalOrderedRoot f c.interval.lower c.interval.upper) :
        evalPolyRing r.embedding.ringMap p r.point = 0 ↔ evalPolyRing r.embedding.ringMap (-p) r.point = 0 := by
      rw [evalPolyRing_neg charZero_rational]
      exact ⟨fun z => by rw [z, neg_zero], Purelib.Algebra.Group.eq_zero_of_neg_eq_zero⟩
    exact ⟨fun ⟨r⟩ => ⟨r.of_equation ((eq r).mp r.is_root)⟩,
      fun ⟨r⟩ => ⟨r.of_equation ((eq r).mpr r.is_root)⟩⟩

/-- Raising the values of a polynomial to any positive integer power preserves its distinct interior root count. -/
theorem count_eq_of_eval_pow {p q : CoordinatePolynomial} {k : Nat} (pos : 0 < k)
    (power : ∀ x, q.eval x = (p.eval x) ^ k)
    (cell : Interval.Proper.Cell) (lo : p.eval cell.interval.lower ≠ 0) (hi : p.eval cell.interval.upper ≠ 0) :
    cellCount2 p cell = cellCount2 q cell := by
  apply count_eq_of_roots_iff cell lo hi
  · intro x _
    rw [power]
    exact ⟨fun h => Fraction.Field.pow_ne_zero_direct _ h k, fun h z => by
      rw [z, zero_pow (Nat.ne_of_gt pos)] at h
      exact h rfl⟩
  · intro c _
    have read {f : CoordinatePolynomial} (r : RationalOrderedRoot f c.interval.lower c.interval.upper) :
        evalPolyRing r.embedding.ringMap q r.point =
          (evalPolyRing r.embedding.ringMap p r.point) ^ k := by
      have h := evalPolyRing_eval_congr charZero_rational r.embedding.ringMap (p := q)
        (q := Power.power p k) r.point
        (fun x => (power x).trans (Power.eval_power p k x).symm)
      exact h.trans (Roots.eval_power_over r.embedding.ringMap p r.point k)
    constructor
    · rintro ⟨r⟩
      exact ⟨r.of_equation ((read r).trans ((congrArg (· ^ k) r.is_root).trans (zero_pow (Nat.ne_of_gt pos))))⟩
    · rintro ⟨r⟩
      apply Nonempty.intro
      apply r.of_equation
      by_cases z : evalPolyRing r.embedding.ringMap p r.point = 0
      · exact z
      · exact (ExplicitField.pow_ne_zero_of_ne_zero z k ((read r).symm.trans r.is_root)).elim

/-- Squaring the values of a polynomial preserves its distinct interior root count on regular cuts. -/
theorem count_eq_of_eval_square {p q : CoordinatePolynomial} (square : ∀ x, q.eval x = p.eval x * p.eval x)
    (cell : Interval.Proper.Cell) (lo : p.eval cell.interval.lower ≠ 0) (hi : p.eval cell.interval.upper ≠ 0) :
    cellCount2 p cell = cellCount2 q cell :=
  count_eq_of_eval_pow (k := 2) (by decide) (fun x => (square x).trans (pow_two _).symm) cell lo hi

/-- A polynomial with the same nonzero value at every rational parameter has zero Sturm count on every proper cell. -/
theorem count_zero_of_constant {p : CoordinatePolynomial} (cell : Interval.Proper.Cell) {k : Rational} (hk : k ≠ 0)
    (read : ∀ t, p.eval t = k) : cellCount2 p cell = 0 := by
  apply (zero_iff_no_root cell (fun eq => hk ((read _).symm.trans eq)) (fun eq => hk ((read _).symm.trans eq))).2
  rintro ⟨r⟩
  have eq := evalPolyRing_eval_congr charZero_rational r.embedding.ringMap (p := p)
    (q := .constant k) r.point (fun t => (read t).trans (Basic.DensePolynomial.eval_constant k t).symm)
  rw [evalPolyRing_constant] at eq
  exact hk (r.embedding_injective ((eq.symm.trans r.is_root).trans r.embedding.ringMap.map_zero.symm))

/-- A polynomial whose square is a product of two Sturm-clear polynomials is clear on the same closed cell. -/
theorem clear_of_square_eq_product {p a b : CoordinatePolynomial} (cell : Interval.Proper.Cell)
    (square : ∀ t, p.eval t * p.eval t = a.eval t * b.eval t)
    (aLo : a.eval cell.interval.lower ≠ 0) (aHi : a.eval cell.interval.upper ≠ 0) (aZero : cellCount2 a cell = 0)
    (bLo : b.eval cell.interval.lower ≠ 0) (bHi : b.eval cell.interval.upper ≠ 0) (bZero : cellCount2 b cell = 0) :
    p.eval cell.interval.lower ≠ 0 ∧ p.eval cell.interval.upper ≠ 0 ∧ cellCount2 p cell = 0 := by
  have regular (t : Rational) (na : a.eval t ≠ 0) (nb : b.eval t ≠ 0) : p.eval t ≠ 0 := by
    intro z
    have eq := square t
    rw [z, zero_mul] at eq
    exact ExplicitField.mul_ne_zero na nb eq.symm
  refine ⟨regular _ aLo bLo, regular _ aHi bHi, ?_⟩
  apply (zero_iff_no_root cell (regular _ aLo bLo) (regular _ aHi bHi)).2
  rintro ⟨r⟩
  have over := evalPolyRing_eval_congr charZero_rational r.embedding.ringMap (p := p * p) (q := a * b) r.point
    (fun t => by rw [Basic.DensePolynomial.eval_mul, Basic.DensePolynomial.eval_mul, square])
  have root : evalPolyRing r.embedding.ringMap p r.point = 0 := r.is_root
  rw [evalPolyRing_mul charZero_rational, evalPolyRing_mul charZero_rational, root, zero_mul] at over
  have nonzero (q : CoordinatePolynomial) (lo : q.eval cell.interval.lower ≠ 0) (hi : q.eval cell.interval.upper ≠ 0)
      (noRoots : cellCount2 q cell = 0) : evalPolyRing r.embedding.ringMap q r.point ≠ 0 :=
    fun z => (zero_iff_no_root cell lo hi).1 noRoots ⟨r.of_equation z⟩
  exact ExplicitField.mul_ne_zero (nonzero a aLo aHi aZero) (nonzero b bLo bHi bZero) over.symm

end Purelib.RootIsolation.Sturm.Count

end
