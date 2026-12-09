module

public import Purelib.RootIsolation.Sturm.Cut.Basic
import Purelib.RootIsolation.Sturm.Count.Singleton
import Purelib.LinearAlgebra.SpectralFlow.Scalar.Algebraic.Monotone
public import Purelib.Polynomial.Dense.Rational.Linear.Translated
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! Rational singleton cuts and exact order tests at rational probes. -/

public section

namespace Purelib.RootIsolation.Sturm.Cut.SingletonCut

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order.Arithmetic
open Purelib.Polynomial.Dense.Rational.Linear.Translated
open Purelib.Algebra.Galois

/-- The translated coordinate has doubled count two across a change from negative to positive. -/
theorem affineVariable_count (r : Rational) (cell : Interval.Proper.Cell)
    (lo : (affineVariable r).eval cell.interval.lower < 0) (hi : 0 < (affineVariable r).eval cell.interval.upper) :
    Count.Basic.cellCount2 (affineVariable r) cell = 2 := by
  apply Purelib.LinearAlgebra.SpectralFlow.Scalar.count_two_of_nondecreasing cell lo hi
  intro x y _ _ le
  rw [affineVariable_eval, affineVariable_eval]
  exact sub_le_sub_right_direct le r

/-- Isolate a prescribed rational coordinate by its monic linear polynomial on any enclosing cell. -/
@[expose] def atRational (r : Rational) (cell : Interval.Proper.Cell)
    (above : cell.interval.lower < r) (below : r < cell.interval.upper) : SingletonCut := by
  have lo : (affineVariable r).eval cell.interval.lower < 0 := (affineVariable_eval _ _).trans_lt (sub_neg_direct above)
  have hi : 0 < (affineVariable r).eval cell.interval.upper :=
    (sub_pos_direct below).trans_eq (affineVariable_eval _ _).symm
  exact ⟨affineVariable r, cell, lo.ne, hi.ne', affineVariable_count r cell lo hi⟩

/-- Embed a rational as the unique zero of the translated coordinate on its unit-radius interval. -/
@[expose] def ofRational (r : Rational) : SingletonCut := by
  have positive : (0 : Rational) < 1 := by decide
  have lo : r - 1 < r := (sub_lt_sub_left_direct positive r).trans_eq (by ring1)
  have hi : r < r + 1 := (add_zero r).symm.trans_lt (add_lt_add_left_direct positive r)
  exact atRational r ⟨⟨_, _, (lo.trans hi).le⟩, lo.trans hi⟩ lo hi

/-- Every realization of a rational cut on any enclosing cell has its specified scalar value. -/
theorem atRational_point (r : Rational) (cell : Interval.Proper.Cell)
    (above : cell.interval.lower < r) (below : r < cell.interval.upper)
    (w : (atRational r cell above below).Root) : w.point = w.embedding.ringMap.toFun r :=
  (Count.scalar_root_eq (atRational r cell above below).singleton
    (.inl (atRational r cell above below).lowerClear) w ⟨above.le, below.le⟩
    ((affineVariable_eval r r).trans (sub_self r))).symm

/-- Every realization of a rational cut has its specified scalar value. -/
theorem ofRational_point (r : Rational) (w : (ofRational r).Root) : w.point = w.embedding.ringMap.toFun r := by
  unfold ofRational at w
  exact atRational_point r _ _ _ w

/-- Every rational cut is a simple root of its translated linear polynomial. -/
theorem atRational_multiplicity (r : Rational) (cell : Interval.Proper.Cell)
    (above : cell.interval.lower < r) (below : r < cell.interval.upper) :
    (atRational r cell above below).multiplicity = 1 := by
  have bounds := (atRational r cell above below).multiplicity_bounds
  change 0 < _ ∧ _ ≤ (affineVariable r).natDegree at bounds
  rw [affineVariable_natDegree] at bounds
  exact Nat.le_antisymm bounds.2 bounds.1

/-- The canonical rational cut has multiplicity one. -/
theorem ofRational_multiplicity (r : Rational) : (ofRational r).multiplicity = 1 := by
  unfold ofRational
  exact atRational_multiplicity r _ _ _

variable (c : SingletonCut) (t : Rational) (r : c.Root)

/-- A probe above the root is recognized in both directions. -/
theorem compareRat_lt_iff : c.compareRat t = .lt ↔ r.order.Lt r.point (r.embedding.ringMap.toFun t) := by
  have spec := c.compareRat_spec t r
  cases h : c.compareRat t <;> rw [h] at spec
  · exact ⟨fun _ => spec, fun _ => rfl⟩
  · exact ⟨(fun e => nomatch e), fun lt => (r.order.not_lt_of_le (spec ▸ r.order.le_refl _) lt).elim⟩
  · exact ⟨(fun e => nomatch e), fun lt => (r.order.not_lt_of_le (r.order.le_of_lt spec) lt).elim⟩

/-- A probe below the root is recognized in both directions. -/
theorem compareRat_gt_iff : c.compareRat t = .gt ↔ r.order.Lt (r.embedding.ringMap.toFun t) r.point := by
  have spec := c.compareRat_spec t r
  cases h : c.compareRat t <;> rw [h] at spec
  · exact ⟨(fun e => nomatch e), fun lt => (r.order.not_lt_of_le (r.order.le_of_lt spec) lt).elim⟩
  · exact ⟨(fun e => nomatch e), fun lt => (r.order.not_lt_of_le (spec ▸ r.order.le_refl _) lt).elim⟩
  · exact ⟨fun _ => spec, fun _ => rfl⟩

/-- An exact rational root is recognized in both directions. -/
theorem compareRat_eq_iff : c.compareRat t = .eq ↔ r.point = r.embedding.ringMap.toFun t := by
  have spec := c.compareRat_spec t r
  cases h : c.compareRat t <;> rw [h] at spec
  · exact ⟨(fun e => nomatch e), fun eq => (r.order.not_lt_of_le (eq ▸ r.order.le_refl _) spec).elim⟩
  · exact ⟨fun _ => spec, fun _ => rfl⟩
  · exact ⟨(fun e => nomatch e), fun eq => (r.order.not_lt_of_le (eq ▸ r.order.le_refl _) spec).elim⟩

/-- Comparing a rational cut against a rational probe agrees with the rational strict order. -/
theorem atRational_compareRat_lt_iff (r : Rational) (cell : Interval.Proper.Cell)
    (above : cell.interval.lower < r) (below : r < cell.interval.upper) (t : Rational) :
    (atRational r cell above below).compareRat t = .lt ↔ r < t := by
  obtain ⟨w⟩ := (atRational r cell above below).inhabited
  have h := compareRat_lt_iff (atRational r cell above below) t w
  rw [atRational_point r cell above below w] at h
  exact (h.trans (w.embedding.lt_iff r t)).trans (ArchimedeanOrderedField.rationalArchimedeanOrderedField_lt_iff r t)

/-- Comparing a rational cut against a smaller rational probe agrees with the rational strict order. -/
theorem atRational_compareRat_gt_iff (r : Rational) (cell : Interval.Proper.Cell)
    (above : cell.interval.lower < r) (below : r < cell.interval.upper) (t : Rational) :
    (atRational r cell above below).compareRat t = .gt ↔ t < r := by
  obtain ⟨w⟩ := (atRational r cell above below).inhabited
  have h := compareRat_gt_iff (atRational r cell above below) t w
  rw [atRational_point r cell above below w] at h
  exact (h.trans (w.embedding.lt_iff t r)).trans (ArchimedeanOrderedField.rationalArchimedeanOrderedField_lt_iff t r)

/-- Equality comparison of a rational cut against a rational probe agrees with rational equality. -/
theorem atRational_compareRat_eq_iff (r : Rational) (cell : Interval.Proper.Cell)
    (above : cell.interval.lower < r) (below : r < cell.interval.upper) (t : Rational) :
    (atRational r cell above below).compareRat t = .eq ↔ r = t := by
  obtain ⟨w⟩ := (atRational r cell above below).inhabited
  have h := compareRat_eq_iff (atRational r cell above below) t w
  rw [atRational_point r cell above below w] at h
  exact h.trans ⟨fun eq => w.embedding_injective eq, congrArg w.embedding.ringMap.toFun⟩

/-- A polynomial vanishes at a rational cut precisely when its rational evaluation vanishes. -/
theorem atRational_evalSign_eq_zero_iff (r : Rational) (cell : Interval.Proper.Cell)
    (above : cell.interval.lower < r) (below : r < cell.interval.upper)
    (q : Purelib.Polynomial.Dense.Rational.Basic.CoordinatePolynomial) :
    (atRational r cell above below).evalSign q = .zero ↔ q.eval r = 0 := by
  obtain ⟨w⟩ := (atRational r cell above below).inhabited
  have h := (atRational r cell above below).evalSign_eq_zero_iff q w
  rw [atRational_point r cell above below w] at h
  exact h.trans (evalPolyRing_at_scalar_zero_iff w.embedding.ringMap w.embedding_injective q r)

/-- A polynomial is positive at a rational cut precisely when its rational evaluation is positive. -/
theorem atRational_evalSign_positive_iff (r : Rational) (cell : Interval.Proper.Cell)
    (above : cell.interval.lower < r) (below : r < cell.interval.upper)
    (q : Purelib.Polynomial.Dense.Rational.Basic.CoordinatePolynomial) :
    (atRational r cell above below).evalSign q = .positive ↔ 0 < q.eval r := by
  obtain ⟨w⟩ := (atRational r cell above below).inhabited
  have h := (atRational r cell above below).evalSign_positive_iff q w
  rw [atRational_point r cell above below w, evalPolyRing_at_scalar] at h
  exact h.trans (w.scalar_pos_iff (q.eval r))

/-- A polynomial is negative at a rational cut precisely when its rational evaluation is negative. -/
theorem atRational_evalSign_negative_iff (r : Rational) (cell : Interval.Proper.Cell)
    (above : cell.interval.lower < r) (below : r < cell.interval.upper)
    (q : Purelib.Polynomial.Dense.Rational.Basic.CoordinatePolynomial) :
    (atRational r cell above below).evalSign q = .negative ↔ q.eval r < 0 := by
  obtain ⟨w⟩ := (atRational r cell above below).inhabited
  have h := (atRational r cell above below).evalSign_negative_iff q w
  rw [atRational_point r cell above below w, evalPolyRing_at_scalar, ← w.embedding.ringMap.map_neg] at h
  refine (h.trans (w.scalar_pos_iff (-(q.eval r)))).trans ⟨fun pos => ?_, fun neg => ?_⟩
  · have lt := neg_lt_neg_direct pos
    rwa [neg_neg, neg_zero] at lt
  · have lt := neg_lt_neg_direct neg
    rwa [neg_zero] at lt

end Purelib.RootIsolation.Sturm.Cut.SingletonCut

end
