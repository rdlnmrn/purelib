module

public import Purelib.Algebra.Galois.OrderedExtension.Taylor
public import Purelib.Polynomial.Dense.Bivariate.Basic
import Purelib.Polynomial.Dense.Bivariate.Specialization
import Purelib.Data.Rat.Fraction.Field
import Purelib.Algebra.Group.Basic
import Purelib.Tactic.Ring

/-! Rational samples between ordered extension coordinates and at strict polynomial inequalities. -/

public section

namespace Purelib.Algebra.Galois.ArchimedeanOrderedField

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Bivariate

variable {K : Type*} [ExplicitField K] {ord : ArchimedeanOrderedField K}

private theorem le_of_not_lt {x y : K} (no : ¬ ord.Lt x y) : ord.Le y x := by
  rcases ord.trichotomy (x - y) with zero | pos | neg
  · exact .inl zero
  · exact .inr pos
  · exact (no (by change ord.Pos (y - x); exact (show -(x - y) = y - x by ring1) ▸ neg)).elim

private theorem integer_above {x : K} (pos : ord.Pos x) (n : Nat) (hi : ord.Lt x (n : K)) :
    ∃ k : Nat, ord.Lt x (k : K) ∧ ord.Le (k : K) (x + 1) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero] at hi
    have nn : ord.Le 0 x := by change ord.Nonneg (x - 0); rw [show x - 0 = x by ring1]; exact .inr pos
    exact (ord.not_lt_of_le nn hi).elim
  | succ n ih =>
    let : Decidable (ord.Lt x (n : K)) := ord.decPos _
    by_cases earlier : ord.Lt x (n : K)
    · exact ih earlier
    · refine ⟨n + 1, hi, ?_⟩
      rw [Nat.cast_succ]
      exact ord.add_le_add (le_of_not_lt earlier) (ord.le_refl 1)

/-- Every strict interval in an Archimedean ordered extension of the rationals contains
a rational scalar. A bounded integer search on a grid of mesh smaller than its width
gives the two strict inequalities in the original extension. -/
theorem OrderEmbedding.exists_rational_between (φ : OrderEmbedding rationalArchimedeanOrderedField ord)
    {a b : K} (lt : ord.Lt a b) :
    ∃ q : Rational, ord.Lt a (φ.ringMap.toFun q) ∧ ord.Lt (φ.ringMap.toFun q) b := by
  let width := b - a
  have wpos : ord.Pos width := lt
  let m := (ord.archimedean width⁻¹).val
  have mg : ord.Lt width⁻¹ (m : K) := (ord.archimedean width⁻¹).property
  have mp : ord.Pos (m : K) := by
    have step := ord.pos_add (ord.pos_inv wpos) mg
    change ord.Pos (width⁻¹ + ((m : K) - width⁻¹)) at step
    exact (show width⁻¹ + ((m : K) - width⁻¹) = (m : K) by ring1) ▸ step
  have nz : (m : Rational) ≠ 0 := by
    intro zero
    have eq := congrArg φ.ringMap.toFun zero
    rw [φ.ringMap.map_natCast, φ.ringMap.map_zero] at eq
    exact ord.pos_ne_zero mp eq
  have large := ord.mul_lt_left mg wpos
  rw [ExplicitField.mul_inv_cancel width (ord.pos_ne_zero wpos)] at large
  let offset := (ord.archimedean (-((m : K) * a))).val
  let y := (m : K) * a + (offset : K)
  have yp : ord.Pos y := by
    have off := (ord.archimedean (-((m : K) * a))).property
    exact (show (offset : K) - -((m : K) * a) = y by dsimp only [y]; ring1) ▸ off
  obtain ⟨k, above, upper⟩ := integer_above yp _ (ord.archimedean y).property
  let q := ((k : Rational) - (offset : Rational)) / (m : Rational)
  have scale : (m : K) * φ.ringMap.toFun q = (k : K) - (offset : K) := by
    rw [mul_comm, ← φ.ringMap.map_natCast m, ← φ.ringMap.map_mul, Fraction.Field.div_mul_cancel_of_ne _ _ nz,
      φ.ringMap.map_sub, φ.ringMap.map_natCast, φ.ringMap.map_natCast]
  refine ⟨q, ord.lt_of_mul_lt_left ?_ mp, ord.lt_of_mul_lt_left ?_ mp⟩
  · rw [scale]
    change ord.Pos ((k : K) - y) at above
    change ord.Pos ((k : K) - (offset : K) - (m : K) * a)
    exact (show (k : K) - y = (k : K) - (offset : K) - (m : K) * a by dsimp only [y]; ring1) ▸ above
  · rw [scale]
    have next := ord.pos_add_nonneg large upper
    change ord.Pos ((width * (m : K) - 1) + (y + 1 - (k : K))) at next
    change ord.Pos ((m : K) * b - ((k : K) - (offset : K)))
    exact (show (width * (m : K) - 1) + (y + 1 - (k : K)) = (m : K) * b - ((k : K) - (offset : K))
      by dsimp only [y, width]; ring1) ▸ next

/-- A strict polynomial inequality over the extension has a rational witness in the same open
interval. The polynomial may have arbitrary coefficients in the extension. -/
theorem OrderEmbedding.exists_positive_sample (φ : OrderEmbedding rationalArchimedeanOrderedField ord)
    (p : DensePolynomial K) {a x b : K} (ax : ord.Lt a x) (xb : ord.Lt x b) (pos : ord.Pos (p.eval x)) :
    ∃ q : Rational, ord.Lt a (φ.ringMap.toFun q) ∧ ord.Lt (φ.ringMap.toFun q) b ∧
      ord.Pos (p.eval (φ.ringMap.toFun q)) := by
  let R := bracketRadius ord a b
  let L := (ord.polyBounds p R).2
  let C := 1 + L
  have cp : ord.Pos C := ord.pos_add_nonneg ord.pos_one (ord.polyBounds_nonneg p (bracketRadius_nonneg ord a b)).2
  let δ := p.eval x * C⁻¹
  have dp : ord.Pos δ := ord.pos_mul pos (ord.pos_inv cp)
  have dx : ord.Lt (x - δ) x := by
    change ord.Pos (x - (x - δ))
    exact (show x - (x - δ) = δ by ring1).symm ▸ dp
  obtain ⟨q, lo, close, hi⟩ : ∃ q : Rational, ord.Lt a (φ.ringMap.toFun q) ∧
      ord.Lt (x - δ) (φ.ringMap.toFun q) ∧ ord.Lt (φ.ringMap.toFun q) x := by
    let : Decidable (ord.Lt a (x - δ)) := ord.decPos _
    by_cases farther : ord.Lt a (x - δ)
    · obtain ⟨q, lower, upper⟩ := φ.exists_rational_between dx
      exact ⟨q, ord.lt_trans farther lower, lower, upper⟩
    · obtain ⟨q, lower, upper⟩ := φ.exists_rational_between ax
      exact ⟨q, lower, ord.lt_of_le_of_lt (le_of_not_lt farther) lower, upper⟩
  let t := φ.ringMap.toFun q
  have tb := ord.lt_trans hi xb
  refine ⟨q, lo, tb, ?_⟩
  have lip := ord.polyBounds_lipschitz p (abs_le_bracketRadius ord (ord.le_of_lt ax) (ord.le_of_lt xb))
    (abs_le_bracketRadius ord (ord.le_of_lt lo) (ord.le_of_lt tb))
  change ord.Le (ord.abs (p.eval x - p.eval t)) (L * ord.abs (x - t)) at lip
  rw [ord.abs_of_pos hi] at lip
  have cap : ord.Le L C := by
    change ord.Nonneg (1 + L - L)
    exact (show 1 + L - L = 1 by ring1).symm ▸ Or.inr ord.pos_one
  have small : ord.Lt (x - t) δ := by
    change ord.Pos (δ - (x - t))
    exact (show t - (x - δ) = δ - (x - t) by ring1) ▸ close
  have bounded := ord.le_trans lip (ord.mul_le_mul_of_nonneg_right cap (Or.inr hi))
  have strict := ord.lt_of_le_of_lt (ord.le_trans (ord.le_abs _) bounded) (ord.mul_lt_left small cp)
  have cancel : C * δ = p.eval x := by
    change C * (p.eval x * C⁻¹) = _
    rw [mul_left_comm, ExplicitField.mul_inv_cancel C (ord.pos_ne_zero cp), mul_one]
  rw [cancel] at strict
  change ord.Pos (p.eval x - (p.eval x - p.eval t)) at strict
  exact (show p.eval x - (p.eval x - p.eval t) = p.eval t by ring1) ▸ strict

/-- A strict bivariate polynomial inequality holding in a rectangle has a pair of rational
witnesses in that rectangle. Each specialization retains the other coordinate. -/
theorem OrderEmbedding.exists_positive_pair [DecidableEq K] (φ : OrderEmbedding rationalArchimedeanOrderedField ord)
    (p : Basic.DenseBivariate K) {a x b c y d : K}
    (ax : ord.Lt a x) (xb : ord.Lt x b) (cy : ord.Lt c y) (yd : ord.Lt y d)
    (pos : ord.Pos (Basic.eval p x y)) :
    ∃ s t : Rational, ord.Lt a (φ.ringMap.toFun s) ∧ ord.Lt (φ.ringMap.toFun s) b ∧
      ord.Lt c (φ.ringMap.toFun t) ∧ ord.Lt (φ.ringMap.toFun t) d ∧
      ord.Pos (Basic.eval p (φ.ringMap.toFun s) (φ.ringMap.toFun t)) :=
  open Specialization in by
    obtain ⟨s, sl, su, sp⟩ := φ.exists_positive_sample (atInner y p) ax xb ((eval_atInner p x y).symm ▸ pos)
    have h := (eval_atInner p _ y) ▸ sp
    obtain ⟨t, tl, tu, tp⟩ := φ.exists_positive_sample (atOuter (φ.ringMap.toFun s) p) cy yd
      ((eval_atOuter p _ y).symm ▸ h)
    exact ⟨s, t, sl, su, tl, tu, (eval_atOuter p _ _) ▸ tp⟩

/-- A strict polynomial inequality on a closed rational interval has a rational witness in the same interval.
An endpoint already supplies its own witness, including on a degenerate interval. -/
theorem OrderEmbedding.exists_positive_sample_closed (φ : OrderEmbedding rationalArchimedeanOrderedField ord)
    (p : DensePolynomial K) {a b : Rational} {x : K} (ax : ord.Le (φ.ringMap.toFun a) x)
    (xb : ord.Le x (φ.ringMap.toFun b)) (pos : ord.Pos (p.eval x)) :
    ∃ s : Rational, a ≤ s ∧ s ≤ b ∧ ord.Pos (p.eval (φ.ringMap.toFun s)) := by
  have reflect {s t : Rational} (h : ord.Le (φ.ringMap.toFun s) (φ.ringMap.toFun t)) : s ≤ t :=
    (rationalArchimedeanOrderedField_le_iff s t).mp ((φ.le_iff s t).mp h)
  rcases ax with atLeft | above
  · have eq := Purelib.Algebra.Group.eq_of_sub_eq_zero atLeft
    exact ⟨a, le_rfl, reflect (eq ▸ xb), eq ▸ pos⟩
  rcases xb with atRight | below
  · have eq := Purelib.Algebra.Group.eq_of_sub_eq_zero atRight
    exact ⟨b, reflect (eq.symm ▸ ord.le_of_lt above), le_rfl, eq.symm ▸ pos⟩
  obtain ⟨s, lo, hi, positive⟩ := φ.exists_positive_sample p above below pos
  exact ⟨s, reflect (ord.le_of_lt lo), reflect (ord.le_of_lt hi), positive⟩

/-- A positive bivariate value anywhere on a closed rational rectangle has a rational witness on that rectangle. -/
theorem OrderEmbedding.exists_positive_pair_closed [DecidableEq K]
    (φ : OrderEmbedding rationalArchimedeanOrderedField ord)
    (p : Basic.DenseBivariate K) {a b c d : Rational} {x y : K}
    (ax : ord.Le (φ.ringMap.toFun a) x) (xb : ord.Le x (φ.ringMap.toFun b))
    (cy : ord.Le (φ.ringMap.toFun c) y) (yd : ord.Le y (φ.ringMap.toFun d))
    (pos : ord.Pos (Basic.eval p x y)) :
    ∃ s t : Rational, a ≤ s ∧ s ≤ b ∧ c ≤ t ∧ t ≤ d ∧
      ord.Pos (Basic.eval p (φ.ringMap.toFun s) (φ.ringMap.toFun t)) :=
  open Specialization in by
    obtain ⟨s, sl, su, sp⟩ := φ.exists_positive_sample_closed (atInner y p) ax xb ((eval_atInner p x y).symm ▸ pos)
    have h := (eval_atInner p _ y) ▸ sp
    obtain ⟨t, tl, tu, tp⟩ := φ.exists_positive_sample_closed (atOuter (φ.ringMap.toFun s) p) cy yd
      ((eval_atOuter p _ y).symm ▸ h)
    exact ⟨s, t, sl, su, tl, tu, (eval_atOuter p _ _) ▸ tp⟩

end Purelib.Algebra.Galois.ArchimedeanOrderedField

end
