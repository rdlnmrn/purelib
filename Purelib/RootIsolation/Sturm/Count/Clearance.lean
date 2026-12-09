module

public import Purelib.RootIsolation.Sturm.Count.Basic
public import Purelib.Polynomial.Dense.Rational.Squarefree.Decomposition
import Purelib.RootIsolation.Sturm.Count.Interior
import Purelib.Polynomial.Clearance.Pair.Bezout
import Purelib.Polynomial.Dense.Rational.Bounds.Taylor
import Purelib.Polynomial.Dense.Rational.CauchyIndex.EventPartition.Resolution
import Purelib.Data.Rat.Bounds.AccuracyRadius
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order
import Purelib.Data.Rat.List.Minimum
import Purelib.Data.Rat.Sign.Products
import Purelib.Data.List.Map
import Purelib.Tactic.Ring

/-! Finite rational lower bounds on closed intervals with Sturm count zero. -/

public section

namespace Purelib.RootIsolation.Sturm.Count

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order.Arithmetic
open Fraction.Order.Field (div_pos_direct div_lt_iff_pos)
open Bounds.Abs (abs_of_nonpositive abs_of_nonnegative abs_sq_direct abs_pos_direct)
open Bounds.AccuracyRadius (accuracyRadius accuracyRadius_pos accuracyRadius_sq_lt)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds.Taylor
open Purelib.Polynomial.Dense.Rational.CauchyIndex.EventPartition (Subdivision)
open Purelib.Polynomial.Dense.Rational.CauchyIndex.EventPartition.Resolution (build_leaf_width_lt)
open Sign.Basic (sign)
open Purelib.Algebra.Galois
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Squarefree

/-- The sign of a polynomial increment agrees with its linear Taylor term
when the remainder bound is smaller than the squared slope. -/
private theorem oriented_increment (p : CoordinatePolynomial) {span : Interval.Bounds} {x y : Rational}
    (hx : span.Contains x) (hy : span.Contains y) (different : y ≠ x)
    (small : taylorRemainderBound p span * (y - x) ^ 2 < ((Derivative.derivative p).eval x) ^ 2) :
    0 < (p.eval y - p.eval x) * ((Derivative.derivative p).eval x * (y - x)) := by
  have dn : y - x ≠ 0 := fun z => different (Purelib.Algebra.Group.eq_of_sub_eq_zero z)
  apply Sign.Products.mul_pos_of_sub_sq_lt_sq
  calc
    _ ≤ taylorRemainderBound p span * (y - x) ^ 4 := taylor_error_sq_le p hy hx
    _ = (taylorRemainderBound p span * (y - x) ^ 2) * (y - x) ^ 2 := by ring1
    _ < _ := (mul_lt_mul_of_pos_right_direct small (exact_rational_sq_pos dn)).trans_eq (by ring1)

/-- If a point lies between two same-sign values, the smaller endpoint magnitude bounds its magnitude. -/
private theorem abs_of_between {a b x : Rational} (nz : x ≠ 0) (asgn : sign a = sign x) (bsgn : sign b = sign x)
    (between : (a ≤ x ∧ x ≤ b) ∨ (b ≤ x ∧ x ≤ a)) :
    min (Fraction.abs a) (Fraction.abs b) ≤ Fraction.abs x := by
  rcases lt_or_gt_of_ne nz with neg | pos
  · have an := Sign.Basic.sign_eq_neg_one_iff.mp (asgn.trans (Sign.Basic.sign_of_neg neg))
    have bn := Sign.Basic.sign_eq_neg_one_iff.mp (bsgn.trans (Sign.Basic.sign_of_neg neg))
    rw [abs_of_nonpositive an.le, abs_of_nonpositive bn.le, abs_of_nonpositive neg.le]
    cases between with
    | inl h => exact (Fraction.Order.Basic.min_le_right _ _).trans (neg_le_neg_direct h.2)
    | inr h => exact (Fraction.Order.Basic.min_le_left _ _).trans (neg_le_neg_direct h.2)
  · have ap := Sign.Basic.sign_eq_one_iff.mp (asgn.trans (Sign.Basic.sign_of_pos pos))
    have bp := Sign.Basic.sign_eq_one_iff.mp (bsgn.trans (Sign.Basic.sign_of_pos pos))
    rw [abs_of_nonnegative ap.le, abs_of_nonnegative bp.le, abs_of_nonnegative pos.le]
    cases between with
    | inl h => exact (Fraction.Order.Basic.min_le_left _ _).trans h.1
    | inr h => exact (Fraction.Order.Basic.min_le_right _ _).trans h.1

private theorem endpoint_floor (p : CoordinatePolynomial) {span leaf : Interval.Bounds} (fits : leaf.Refines span)
    {x : Rational} (inside : leaf.Contains x) (nz : p.eval x ≠ 0)
    (same : ∀ y, leaf.Contains y → sign (p.eval y) = sign (p.eval x))
    (slope : taylorRemainderBound p span * leaf.width ^ 2 < ((Derivative.derivative p).eval x) ^ 2) :
    min (Fraction.abs (p.eval leaf.lower)) (Fraction.abs (p.eval leaf.upper)) ≤ Fraction.abs (p.eval x) := by
  by_cases left : leaf.lower = x
  · rw [left]; exact Fraction.Order.Basic.min_le_left _ _
  by_cases right : leaf.upper = x
  · rw [right]; exact Fraction.Order.Basic.min_le_right _ _
  have xl := lt_of_le_of_ne inside.1 left
  have xu := lt_of_le_of_ne inside.2 (Ne.symm right)
  have lift {y} (hy : leaf.Contains y) : span.Contains y := ⟨fits.1.trans hy.1, hy.2.trans fits.2⟩
  have oriented {y} (hy : leaf.Contains y) (different : y ≠ x) :=
    oriented_increment p (lift inside) (lift hy) different
      ((mul_le_mul_of_nonneg_left_direct
        (Purelib.Geometry.Rational.Box.Interval.point_sub_center_sq_le_width_sq hy inside)
        (taylorRemainderBound_pos p span).le).trans_lt slope)
  have lo : leaf.Contains leaf.lower := ⟨le_rfl, leaf.valid⟩
  have hi : leaf.Contains leaf.upper := ⟨leaf.valid, le_rfl⟩
  apply abs_of_between nz (same _ lo) (same _ hi)
  rcases lt_trichotomy ((Derivative.derivative p).eval x) 0 with dn | dz | dp
  · exact .inr ⟨(lt_of_sub_neg_direct (negative_of_mul_pos_right_neg (oriented hi right)
      (mul_neg_of_neg_of_pos_direct dn (sub_pos_direct xu)))).le,
      (lt_of_sub_pos_direct (positive_of_mul_pos_right_pos (oriented lo left)
        (mul_pos_of_neg_of_neg_direct dn (sub_neg_direct xl)))).le⟩
  · have impossible := oriented lo left
    rw [dz, zero_mul, mul_zero] at impossible
    exact (lt_irrefl _ impossible).elim
  · exact .inl ⟨(lt_of_sub_neg_direct (negative_of_mul_pos_right_neg (oriented lo left)
      (mul_neg_of_pos_of_neg_direct dp (sub_neg_direct xl)))).le,
      (lt_of_sub_pos_direct (positive_of_mul_pos_right_pos (oriented hi right)
        (mul_pos_direct dp (sub_pos_direct xu)))).le⟩

/-- A positive magnitude floor with its bound on every rational point of the closed interval. -/
abbrev MagnitudeFloor (p : CoordinatePolynomial) (span : Interval.Bounds) :=
  { c : Rational // 0 < c ∧ ∀ x, span.Contains x → c ≤ Fraction.abs (p.eval x) }

/-- Compute a magnitude floor for a squarefree factor from its Bézout clearance and a finite Taylor subdivision.

On each leaf a small value forces a large derivative. Its Taylor increments towards the two
endpoints then have opposite signs, so its magnitude is bounded below by one endpoint magnitude. -/
def squarefreeFloor (f : Purelib.Polynomial.Dense.Rational.Squarefree.Factor) (cell : Interval.Proper.Cell)
    (clear : f.polynomial.eval cell.interval.lower ≠ 0 ∨ f.polynomial.eval cell.interval.upper ≠ 0)
    (zero : Basic.cellCount2 f.polynomial cell = 0) : MagnitudeFloor f.polynomial cell.interval := by
  obtain ⟨lo, hi⟩ := endpoints_clear_of_count_zero cell.interval zero clear
  let p := f.polynomial
  let cert := Purelib.Polynomial.Clearance.Pair.Bezout.certificateOfCoprime f.squarefree cell.interval
  let half := cert.bound / 2
  have hp : 0 < half := div_pos_direct cert.positive (by decide)
  let coeff := taylorRemainderBound p cell.interval
  have cp : 0 < coeff := taylorRemainderBound_pos _ _
  let width := accuracyRadius (half / coeff)
  have wp : 0 < width := accuracyRadius_pos (div_pos_direct hp cp)
  let depth := Geometric.Depth.geometricDepth cell.interval.width (width / 2)
  let guard := Purelib.Polynomial.Dense.Basic.DensePolynomial.constant (1 : Rational)
  let leaves := (Subdivision.build guard p f.nonzero depth cell).leaves
  let mag (x : Rational) := Fraction.abs (p.eval x)
  let read (c : Interval.Proper.Cell) := min (mag c.interval.lower) (mag c.interval.upper)
  let floor := List.Minimum.positiveMinimum (leaves.map read)
  have fits {c} (m : c ∈ leaves) := Subdivision.build_leaf_refines guard p f.nonzero depth cell m
  have clear {x} (hx : cell.interval.Contains x) := eval_ne_zero_of_count_zero cell.interval lo hi zero hx
  refine ⟨min floor (accuracyRadius half), Fraction.Order.Basic.lt_min ?_ (accuracyRadius_pos hp), ?_⟩
  · apply List.Minimum.positiveMinimum_pos
    intro val mem
    obtain ⟨c, m, rfl⟩ := Purelib.Data.List.Map.mem_map.mp mem
    have fit := fits m
    exact Fraction.Order.Basic.lt_min (abs_pos_direct (clear ⟨fit.1, c.interval.valid.trans fit.2⟩))
      (abs_pos_direct (clear ⟨fit.1.trans c.interval.valid, fit.2⟩))
  · intro x hx
    by_cases small : (p.eval x) ^ 2 < half
    · obtain ⟨c, m, xc⟩ := Subdivision.build_leaves_cover guard p f.nonzero depth cell x hx
      have fit := fits m
      have narrow : c.interval.width < width := build_leaf_width_lt guard p f.nonzero cell wp m
      have w2 := mul_le_mul_direct narrow.le narrow.le (Interval.Bounds.width_nonneg _) wp.le
      have paid : coeff * c.interval.width ^ 2 < half := by
        have bound : c.interval.width ^ 2 < half / coeff :=
          (by simpa only [pow_two] using w2 : c.interval.width ^ 2 ≤ width ^ 2).trans_lt
            (accuracyRadius_sq_lt (div_pos_direct hp cp))
        exact (mul_comm _ _).trans_lt ((Fraction.Order.Field.lt_div_iff_pos cp).mp bound)
      have deriv : half ≤ ((Derivative.derivative p).eval x) ^ 2 := by
        apply le_of_add_le_add_right_direct (c := half)
        calc
          half + half = cert.bound := Fraction.half_add_half _
          _ ≤ _ := cert.lower x hx
          _ ≤ _ := (add_le_add_direct small.le (le_refl _)).trans_eq (add_comm _ _)
      have leafFloor := endpoint_floor p fit xc (clear hx) (fun y hy =>
        (sign_at_of_count_zero cell.interval lo hi zero ⟨fit.1.trans hy.1, hy.2.trans fit.2⟩).symm.trans
          (sign_at_of_count_zero cell.interval lo hi zero hx)) (paid.trans_le deriv)
      exact (Fraction.Order.Basic.min_le_left _ _).trans
        ((List.Minimum.positiveMinimum_le_of_mem (Purelib.Data.List.Map.mem_map_of_mem (f := read) m)).trans leafFloor)
    · apply (Fraction.Order.Basic.min_le_right _ _).trans
      apply le_of_sq_le_sq_direct (abs_nonneg_direct _)
      rw [abs_sq_direct]
      exact (accuracyRadius_sq_lt hp).le.trans (le_of_not_gt small)

private def productFloor (span : Interval.Bounds) : (fs : List Factor) →
    (∀ f ∈ fs, MagnitudeFloor f.polynomial span) → MagnitudeFloor (factorProduct fs) span
  | [], _ => ⟨1, by decide, fun x _ => by
      rw [factorProduct, DensePolynomial.eval_constant, abs_of_nonnegative (by decide : (0 : Rational) ≤ 1)]⟩
  | f :: fs, get =>
    let head := get f (.head _)
    let tail := productFloor span fs (fun g m => get g (.tail f m))
    ⟨head.val * tail.val, mul_pos_direct head.property.1 tail.property.1, fun x hx => by
      rw [factorProduct, DensePolynomial.eval_mul, Bounds.Abs.abs_mul_direct]
      exact mul_le_mul_direct (head.property.2 x hx) (tail.property.2 x hx)
        tail.property.1.le (abs_nonneg_direct _)⟩

/-- Compute a positive rational lower bound for the absolute value on a closed Sturm-clear cell.

Positive-degree input is decomposed into its finite squarefree occurrences. Every occurrence
inherits clearance on the same cell, and their individual bounds multiply with full multiplicity. -/
def magnitudeFloorOfCountZero (p : CoordinatePolynomial) (cell : Interval.Proper.Cell)
    (clear : p.eval cell.interval.lower ≠ 0 ∨ p.eval cell.interval.upper ≠ 0)
    (zero : Basic.cellCount2 p cell = 0) : MagnitudeFloor p cell.interval := by
  obtain ⟨lo, hi⟩ := endpoints_clear_of_count_zero cell.interval zero clear
  have nz := DensePolynomial.isZero_false_of_eval_ne lo
  if pos : 0 < p.natDegree then
    let d := decompose p nz pos
    have reads (x : Rational) : p.eval x = (factorProduct d.factors).eval x :=
      (DensePolynomial.eval_normalize p x).symm.trans (d.evalIdentity x)
    let floor := productFloor cell.interval d.factors fun f m => by
      let q := factorCofactor f.polynomial d.factors
      have eqn (x : Rational) : p.eval x = f.polynomial.eval x * q.eval x :=
        (reads x).trans (factorProduct_eval_eq_factor_mul_cofactor f d.factors m x)
      have clear {x} (hx : p.eval x ≠ 0) : f.polynomial.eval x ≠ 0 := fun z =>
        hx ((eqn x).trans (by rw [z, zero_mul]))
      apply squarefreeFloor f cell (.inl (clear lo))
      apply (zero_iff_no_root cell (clear lo) (clear hi)).mpr
      rintro ⟨root⟩
      apply (zero_iff_no_root cell lo hi).mp zero
      refine ⟨{ root with is_root := ?_ }⟩
      have equal := evalPolyRing_eval_congr charZero_rational root.embedding.ringMap
        (p := p) (q := f.polynomial * q) root.point (fun x => (eqn x).trans (DensePolynomial.eval_mul _ _ x).symm)
      change evalPolyRing root.embedding.ringMap p root.point = 0
      have vanishes : evalPolyRing root.embedding.ringMap f.polynomial root.point = 0 := root.is_root
      rw [equal, evalPolyRing_mul charZero_rational, vanishes, zero_mul]
    exact ⟨floor.val, floor.property.1, fun x hx => (reads x) ▸ floor.property.2 x hx⟩
  else
    have constant := DensePolynomial.normalize_eq_constant_leadingCoeff_of_degree_zero nz (Nat.eq_zero_of_not_pos pos)
    have read (x : Rational) : p.eval x = p.leadingCoeff := by
      rw [← DensePolynomial.eval_normalize, constant, DensePolynomial.eval_constant]
    exact ⟨Fraction.abs p.leadingCoeff, abs_pos_direct (DensePolynomial.leadingCoeff_ne_zero nz),
      fun x _ => (read x) ▸ le_rfl⟩

/-- A zero doubled Sturm count and one regular endpoint give uniform positive magnitude throughout the cell. -/
theorem abs_eval_lower_bound_of_count_zero {p : CoordinatePolynomial} (cell : Interval.Proper.Cell)
    (clear : p.eval cell.interval.lower ≠ 0 ∨ p.eval cell.interval.upper ≠ 0)
    (zero : Basic.cellCount2 p cell = 0) :
    ∃ c : Rational, 0 < c ∧ ∀ x, cell.interval.Contains x → c ≤ Fraction.abs (p.eval x) :=
  let floor := magnitudeFloorOfCountZero p cell clear zero
  ⟨floor.val, floor.property⟩

end Purelib.RootIsolation.Sturm.Count

end
