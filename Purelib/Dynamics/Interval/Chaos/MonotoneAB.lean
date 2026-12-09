module

public import Purelib.Dynamics.Interval.Chaos.NestedPullback
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Interval.Bisection
import Purelib.Dynamics.Interval.Entropy.PrimitiveWords
import Purelib.Polynomial.Dense.Rational.Ascending
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Fast pure-rational monotone `{A, B}` chaotic pullback engine

When a rational polynomial `P` has two strictly disjoint rational intervals
`A = [a0, a1] < B = [b0, b1]` on which `P` is strictly increasing on `A` and strictly
decreasing on `B` with covering `A → B, B → A, B → B`, every nested pullback and
chaotic itinerary bound reduces to pure rational arithmetic (`O(L)` evaluations of `P`,
no algebraic degree growth, millisecond runtime).
-/

public section
namespace Purelib.Dynamics.Interval.Chaos

open Purelib.Data
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Order.Field
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Interval.Bisection
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Polynomial.Ascending.Rational.Iteration
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Dynamics.Interval.Entropy (list_getElem_append_left list_getElem_append_right)

/-- Scalar evaluation shortcut for `Ascending.ofAscending polynomial`. -/
@[expose] def evalAt (polynomial : CoefficientPolynomial) (x : Rational) : Rational :=
  (Ascending.ofAscending polynomial).eval x

/-- Rational `max`. -/
@[expose] def ratMax (x y : Rational) : Rational := if x ≤ y then y else x

/-- Rational `min`. -/
@[expose] def ratMin (x y : Rational) : Rational := if x ≤ y then x else y

private theorem le_ratMax_left (x y : Rational) : x ≤ ratMax x y := by
  unfold ratMax; by_cases h : x ≤ y
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h]

private theorem le_ratMax_right (x y : Rational) : y ≤ ratMax x y := by
  unfold ratMax; by_cases h : x ≤ y
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]; exact (lt_of_not_ge h).le

private theorem ratMax_le {x y z : Rational} (hx : x ≤ z) (hy : y ≤ z) : ratMax x y ≤ z := by
  unfold ratMax; by_cases h : x ≤ y
  · rw [ite_eq_left h]; exact hy
  · rw [ite_eq_right h]; exact hx

private theorem ratMin_le_left (x y : Rational) : ratMin x y ≤ x := by
  unfold ratMin; by_cases h : x ≤ y
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]; exact (lt_of_not_ge h).le

private theorem ratMin_le_right (x y : Rational) : ratMin x y ≤ y := by
  unfold ratMin; by_cases h : x ≤ y
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h]

private theorem le_ratMin {x y z : Rational} (hx : z ≤ x) (hy : z ≤ y) : z ≤ ratMin x y := by
  unfold ratMin; by_cases h : x ≤ y
  · rw [ite_eq_left h]; exact hx
  · rw [ite_eq_right h]; exact hy

/-- Linear Lipschitz inequality from `eval_sub_sq_le` on any rational `Bounds` `sp`:
`|(evalAt P x) - (evalAt P y)| ≤ (denseEvalSqLipschitzBound (ofAscending P) sp + 1) * D`
whenever `x, y ∈ sp`, `0 ≤ D`, and `|x - y| ≤ D`. -/
private theorem evalAt_linear_lip (polynomial : CoefficientPolynomial) (sp : Bounds)
    {x y D : Rational} (hx : sp.Contains x) (hy : sp.Contains y)
    (hD : 0 ≤ D) (h1 : x - y ≤ D) (h2 : y - x ≤ D) :
    let L := denseEvalSqLipschitzBound (Ascending.ofAscending polynomial) sp + 1
    evalAt polynomial x - evalAt polynomial y ≤ L * D ∧
    evalAt polynomial y - evalAt polynomial x ≤ L * D := by
  intro L
  have hLsq : 0 ≤ denseEvalSqLipschitzBound (Ascending.ofAscending polynomial) sp :=
    (denseHornerSqBounds_nonneg (Ascending.ofAscending polynomial) sp).2
  have hLPos : 0 ≤ L := rat_add_nonneg hLsq (by decide)
  have hLsqLe : denseEvalSqLipschitzBound (Ascending.ofAscending polynomial) sp ≤ L ^ 2 := by
    have h0 : 0 ≤ denseEvalSqLipschitzBound (Ascending.ofAscending polynomial) sp ^ 2 +
        denseEvalSqLipschitzBound (Ascending.ofAscending polynomial) sp + 1 :=
      rat_add_nonneg (rat_add_nonneg (sq_nonneg_direct _) hLsq) (by decide)
    have e : L ^ 2 - denseEvalSqLipschitzBound (Ascending.ofAscending polynomial) sp =
        denseEvalSqLipschitzBound (Ascending.ofAscending polynomial) sp ^ 2 +
        denseEvalSqLipschitzBound (Ascending.ofAscending polynomial) sp + 1 := by dsimp only [L]; ring1
    rw [← e] at h0; exact le_of_sub_nonneg_direct h0
  have hDiffSq : (x - y) ^ 2 ≤ D ^ 2 := by
    have hNeg : -D ≤ x - y := by
      have h := sub_le_sub_left_direct h2 0
      have eL : (0 : Rational) - D = -D := by ring1
      have eR : (0 : Rational) - (y - x) = x - y := by ring1
      rw [eL, eR] at h; exact h
    exact sq_le_sq_of_signed hNeg h1
  have hSq : (evalAt polynomial x - evalAt polynomial y) ^ 2 ≤ (L * D) ^ 2 := by
    have hA := eval_sub_sq_le (Ascending.ofAscending polynomial) sp hx hy
    have hB := mul_le_mul_of_nonneg_left_direct hDiffSq hLsq
    have hC := mul_le_mul_of_nonneg_right_direct hLsqLe (sq_nonneg_direct D)
    have eR : L ^ 2 * D ^ 2 = (L * D) ^ 2 := by ring1
    rw [eR] at hC
    exact hA.trans (hB.trans hC)
  have hBnd := Rat.Bounds.Square.signed_bounds_of_sq_le_sq (mul_nonneg_direct hLPos hD) hSq
  refine ⟨hBnd.2, ?_⟩
  have h := sub_le_sub_left_direct hBnd.1 0
  have eL : (0 : Rational) - -(L * D) = L * D := by ring1
  have eR : (0 : Rational) - (evalAt polynomial x - evalAt polynomial y) =
      evalAt polynomial y - evalAt polynomial x := by ring1
  rw [eL, eR] at h; exact h

set_option genInjectivity false in
/-- Monotonicity and endpoint covering laws for a strictly disjoint two-region `{A, B}` system. -/
structure MonotoneABLaws (polynomial : CoefficientPolynomial) (a0 a1 b0 b1 : Rational) : Prop where
  /-- `P` is strictly increasing on `A = [a0, a1]`. -/
  incA : ∀ {x y : Rational}, a0 ≤ x → x < y → y ≤ a1 → evalAt polynomial x < evalAt polynomial y
  /-- `P` is strictly decreasing on `B = [b0, b1]`. -/
  decB : ∀ {x y : Rational}, b0 ≤ x → x < y → y ≤ b1 → evalAt polynomial y < evalAt polynomial x
  /-- Lower covering endpoint `P(a0) ≤ b0` for `A → B`. -/
  cov_a0 : evalAt polynomial a0 ≤ b0
  /-- Upper covering endpoint `b1 ≤ P(a1)` for `A → B`. -/
  cov_a1 : b1 ≤ evalAt polynomial a1
  /-- Lower covering endpoint `P(b1) ≤ a0` for `B → A`. -/
  cov_b1 : evalAt polynomial b1 ≤ a0
  /-- Upper covering endpoint `b1 ≤ P(b0)` for `B → B`. -/
  cov_b0 : b1 ≤ evalAt polynomial b0

set_option genInjectivity false in
/-- Certified strictly disjoint monotone two-region `{A, B}` covering system for a rational
polynomial `polynomial`: `A = [a0, a1] < B = [b0, b1]`, increasing on `A`, decreasing on `B`,
with `P(A) ⊇ B` and `P(B) ⊇ A ∪ B`. -/
structure MonotoneABSystem (polynomial : CoefficientPolynomial) : Type 1 where
  /-- Left endpoint of region `A`. -/
  a0 : Rational
  /-- Right endpoint of region `A`. -/
  a1 : Rational
  /-- Left endpoint of region `B`. -/
  b0 : Rational
  /-- Right endpoint of region `B`. -/
  b1 : Rational
  /-- `a0 < a1`. -/
  a_lt : a0 < a1
  /-- Strict disjoint gap `a1 < b0` separating `A` and `B`. -/
  gap_lt : a1 < b0
  /-- `b0 < b1`. -/
  b_lt : b0 < b1
  /-- Monotonicity and endpoint covering laws for `A` and `B`. -/
  laws : MonotoneABLaws polynomial a0 a1 b0 b1

constructive_injectivity MonotoneABSystem

namespace MonotoneABSystem

variable {polynomial : CoefficientPolynomial} (sys : MonotoneABSystem polynomial)

/-- Lower endpoint of region `sym` (`false = A`, `true = B`). -/
@[expose] def regLo (sym : Bool) : Rational := if sym then sys.b0 else sys.a0

/-- Upper endpoint of region `sym` (`false = A`, `true = B`). -/
@[expose] def regHi (sym : Bool) : Rational := if sym then sys.b1 else sys.a1

/-- Region `A` as a rational `Bounds`. -/
@[expose] def boundsA : Bounds := ⟨sys.a0, sys.a1, sys.a_lt.le⟩

/-- Region `B` as a rational `Bounds`. -/
@[expose] def boundsB : Bounds := ⟨sys.b0, sys.b1, sys.b_lt.le⟩

/-- Convex hull `[a0, b1]` containing both `A` and `B`. -/
@[expose] def boundsHull : Bounds := ⟨sys.a0, sys.b1, sys.a_lt.le.trans (sys.gap_lt.le.trans sys.b_lt.le)⟩

/-- `regLo sym < regHi sym`. -/
theorem reg_lt (sym : Bool) : sys.regLo sym < sys.regHi sym := by
  cases sym
  · exact sys.a_lt
  · exact sys.b_lt

/-- Every point of `region sym` lies in `boundsHull = [a0, b1]`. -/
theorem reg_in_hull (sym : Bool) {x : Rational} (hLo : sys.regLo sym ≤ x) (hHi : x ≤ sys.regHi sym) :
    sys.boundsHull.Contains x := by
  cases sym
  · exact ⟨hLo, hHi.trans (sys.gap_lt.le.trans sys.b_lt.le)⟩
  · exact ⟨(sys.a_lt.le.trans sys.gap_lt.le).trans hLo, hHi⟩

/-- Weak monotonicity of `evalAt` on `A`. -/
theorem incA_le {x y : Rational} (hx : sys.a0 ≤ x) (hxy : x ≤ y) (hy : y ≤ sys.a1) :
    evalAt polynomial x ≤ evalAt polynomial y := by
  by_cases hEq : x = y
  · rw [hEq]
  · exact (sys.laws.incA hx (lt_of_le_of_ne hxy hEq) hy).le

/-- Weak antitone property of `evalAt` on `B`. -/
theorem decB_le {x y : Rational} (hx : sys.b0 ≤ x) (hxy : x ≤ y) (hy : y ≤ sys.b1) :
    evalAt polynomial y ≤ evalAt polynomial x := by
  by_cases hEq : x = y
  · rw [hEq]
  · exact (sys.laws.decB hx (lt_of_le_of_ne hxy hEq) hy).le

/-- Signed kneading classifier for an itinerary `w` with current orientation `flip`. -/
def classifyAux : List Bool → Bool → Rational → Int
  | [], _, _ => 0
  | sym :: rest, flip, x =>
    if x < sys.regLo sym then
      if flip then 1 else -1
    else if sys.regHi sym < x then
      if flip then -1 else 1
    else
      classifyAux rest (xor flip sym) (evalAt polynomial x)

/-- Top-level classifier starting at orientation `flip = false`. -/
@[expose] def classify (w : List Bool) (x : Rational) : Int :=
  sys.classifyAux w false x

/-- Flipping the orientation negates `classifyAux`: `classifyAux w true x = -(classifyAux w false x)`. -/
theorem classifyAux_flip_neg : (w : List Bool) → (flip : Bool) → (x : Rational) →
    sys.classifyAux w (!flip) x = -(sys.classifyAux w flip x)
  | [], _, _ => rfl
  | sym :: rest, flip, x => by
    unfold classifyAux
    by_cases hLo : x < sys.regLo sym
    · rw [ite_eq_left hLo, ite_eq_left hLo]; cases flip <;> rfl
    · rw [ite_eq_right hLo, ite_eq_right hLo]
      by_cases hHi : sys.regHi sym < x
      · rw [ite_eq_left hHi, ite_eq_left hHi]; cases flip <;> rfl
      · rw [ite_eq_right hHi, ite_eq_right hHi]
        have hXor : xor (!flip) sym = !(xor flip sym) := by cases flip <;> cases sym <;> rfl
        rw [hXor]
        exact classifyAux_flip_neg rest (xor flip sym) (evalAt polynomial x)

/-- Nonzero classification is stable under appending any extension `ext`. -/
theorem classifyAux_append_nonzero : (w ext : List Bool) → (flip : Bool) → (x : Rational) →
    sys.classifyAux w flip x ≠ 0 →
    sys.classifyAux (w ++ ext) flip x = sys.classifyAux w flip x
  | [], _, _, _, hNe => False.elim (hNe rfl)
  | sym :: rest, ext, flip, x, hNe => by
    change sys.classifyAux (sym :: (rest ++ ext)) flip x = sys.classifyAux (sym :: rest) flip x
    unfold classifyAux at hNe ⊢
    by_cases hLo : x < sys.regLo sym
    · rw [ite_eq_left hLo, ite_eq_left hLo]
    · rw [ite_eq_right hLo] at hNe
      rw [ite_eq_right hLo, ite_eq_right hLo]
      by_cases hHi : sys.regHi sym < x
      · rw [ite_eq_left hHi, ite_eq_left hHi]
      · rw [ite_eq_right hHi] at hNe
        rw [ite_eq_right hHi, ite_eq_right hHi]
        exact classifyAux_append_nonzero rest ext (xor flip sym) (evalAt polynomial x) hNe

/-- If `classifyAux w flip x = 0`, then at every position `j < w.length`,
`iterateScalar polynomial j x` lies in `[regLo w[j], regHi w[j]]`. -/
theorem classifyAux_zero_visit : (w : List Bool) → (flip : Bool) → (x : Rational) →
    sys.classifyAux w flip x = 0 →
    ∀ (j : Nat) (hj : j < w.length),
      sys.regLo (w[j]'hj) ≤ iterateScalar polynomial j x ∧
      iterateScalar polynomial j x ≤ sys.regHi (w[j]'hj)
  | [], _, _, _, _, hj => False.elim (Nat.not_lt_zero _ hj)
  | sym :: rest, flip, x, hZero, j, hj => by
    unfold classifyAux at hZero
    by_cases hLo : x < sys.regLo sym
    · rw [ite_eq_left hLo] at hZero
      cases flip <;> nomatch hZero
    · rw [ite_eq_right hLo] at hZero
      by_cases hHi : sys.regHi sym < x
      · rw [ite_eq_left hHi] at hZero
        cases flip <;> nomatch hZero
      · rw [ite_eq_right hHi] at hZero
        cases j with
        | zero =>
          exact ⟨le_of_not_gt hLo, le_of_not_gt hHi⟩
        | succ j' =>
          have hStep := classifyAux_zero_visit rest (xor flip sym) (evalAt polynomial x) hZero j'
            (Nat.lt_of_succ_lt_succ hj)
          have hIter : iterateScalar polynomial (j' + 1) x = iterateScalar polynomial j' (evalAt polynomial x) := by
            clear hStep hZero hLo hHi hj
            induction j' with
            | zero => rfl
            | succ m ih =>
              change (Ascending.ofAscending polynomial).eval (iterateScalar polynomial (m + 1) x) =
                (Ascending.ofAscending polynomial).eval (iterateScalar polynomial m (evalAt polynomial x))
              rw [ih]
          rw [hIter]
          exact hStep

/-- Admissibility of a `{A, B}` list: no consecutive `false, false` (`A A`). -/
@[expose] def abAdmissible : List Bool → Bool
  | [] => true
  | [false] => true
  | true :: rest => abAdmissible rest
  | false :: false :: _ => false
  | false :: true :: rest => abAdmissible (true :: rest)

/-- Endpoint sign preservation for `classifyAux`. -/
theorem classifyAux_endpoints : (w : List Bool) → abAdmissible w = true →
    match w with
    | [] => True
    | sym :: _ =>
      (∀ x, x ≤ sys.regLo sym → sys.classifyAux w false x ≤ 0) ∧
      (∀ x, sys.regHi sym ≤ x → sys.classifyAux w true x ≤ 0) ∧
      (∀ x, sys.regHi sym ≤ x → 0 ≤ sys.classifyAux w false x) ∧
      (∀ x, x ≤ sys.regLo sym → 0 ≤ sys.classifyAux w true x)
  | [], _ => trivial
  | [sym], _ => by
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · unfold classifyAux
      by_cases hLo : x < sys.regLo sym
      · rw [ite_eq_left hLo]; decide
      · rw [ite_eq_right hLo]
        have hNotHi : ¬ sys.regHi sym < x := not_lt_of_ge (hx.trans (sys.reg_lt sym).le)
        rw [ite_eq_right hNotHi]; exact Int.le_refl 0
    · unfold classifyAux
      by_cases hLo : x < sys.regLo sym
      · exact False.elim (not_lt_of_ge ((sys.reg_lt sym).le.trans hx) hLo)
      · rw [ite_eq_right hLo]
        by_cases hHi : sys.regHi sym < x
        · rw [ite_eq_left hHi]; decide
        · rw [ite_eq_right hHi]; exact Int.le_refl 0
    · unfold classifyAux
      by_cases hLo : x < sys.regLo sym
      · exact False.elim (not_lt_of_ge ((sys.reg_lt sym).le.trans hx) hLo)
      · rw [ite_eq_right hLo]
        by_cases hHi : sys.regHi sym < x
        · rw [ite_eq_left hHi]; decide
        · rw [ite_eq_right hHi]; exact Int.le_refl 0
    · unfold classifyAux
      by_cases hLo : x < sys.regLo sym
      · rw [ite_eq_left hLo]; decide
      · rw [ite_eq_right hLo]
        have hNotHi : ¬ sys.regHi sym < x := not_lt_of_ge (hx.trans (sys.reg_lt sym).le)
        rw [ite_eq_right hNotHi]; exact Int.le_refl 0
  | sym :: nxt :: rest, hAdm => by
    have hAdmTail : abAdmissible (nxt :: rest) = true := by
      cases sym with
      | false =>
        cases nxt with
        | false => nomatch hAdm
        | true => exact hAdm
      | true => exact hAdm
    have ⟨ih1, ih2, ih3, ih4⟩ := classifyAux_endpoints (nxt :: rest) hAdmTail
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · unfold classifyAux
      by_cases hLo : x < sys.regLo sym
      · rw [ite_eq_left hLo]; decide
      · rw [ite_eq_right hLo]
        have hNotHi : ¬ sys.regHi sym < x := not_lt_of_ge (hx.trans (sys.reg_lt sym).le)
        rw [ite_eq_right hNotHi]
        have hEq : x = sys.regLo sym := le_antisymm hx (le_of_not_gt hLo)
        rw [hEq]
        cases sym with
        | false =>
          cases nxt with
          | false => nomatch hAdm
          | true => exact ih1 (evalAt polynomial sys.a0) sys.laws.cov_a0
        | true =>
          cases nxt with
          | false => exact ih2 (evalAt polynomial sys.b0) ((sys.gap_lt.le.trans sys.b_lt.le).trans sys.laws.cov_b0)
          | true => exact ih2 (evalAt polynomial sys.b0) sys.laws.cov_b0
    · unfold classifyAux
      by_cases hLo : x < sys.regLo sym
      · exact False.elim (not_lt_of_ge ((sys.reg_lt sym).le.trans hx) hLo)
      · rw [ite_eq_right hLo]
        by_cases hHi : sys.regHi sym < x
        · rw [ite_eq_left hHi]; decide
        · rw [ite_eq_right hHi]
          have hEq : x = sys.regHi sym := le_antisymm (le_of_not_gt hHi) hx
          rw [hEq]
          cases sym with
          | false =>
            cases nxt with
            | false => nomatch hAdm
            | true => exact ih2 (evalAt polynomial sys.a1) sys.laws.cov_a1
          | true =>
            cases nxt with
            | false => exact ih1 (evalAt polynomial sys.b1) sys.laws.cov_b1
            | true => exact ih1 (evalAt polynomial sys.b1) (sys.laws.cov_b1.trans (sys.a_lt.le.trans sys.gap_lt.le))
    · unfold classifyAux
      by_cases hLo : x < sys.regLo sym
      · exact False.elim (not_lt_of_ge ((sys.reg_lt sym).le.trans hx) hLo)
      · rw [ite_eq_right hLo]
        by_cases hHi : sys.regHi sym < x
        · rw [ite_eq_left hHi]; decide
        · rw [ite_eq_right hHi]
          have hEq : x = sys.regHi sym := le_antisymm (le_of_not_gt hHi) hx
          rw [hEq]
          cases sym with
          | false =>
            cases nxt with
            | false => nomatch hAdm
            | true => exact ih3 (evalAt polynomial sys.a1) sys.laws.cov_a1
          | true =>
            cases nxt with
            | false => exact ih4 (evalAt polynomial sys.b1) sys.laws.cov_b1
            | true => exact ih4 (evalAt polynomial sys.b1) (sys.laws.cov_b1.trans (sys.a_lt.le.trans sys.gap_lt.le))
    · unfold classifyAux
      by_cases hLo : x < sys.regLo sym
      · rw [ite_eq_left hLo]; decide
      · rw [ite_eq_right hLo]
        have hNotHi : ¬ sys.regHi sym < x := not_lt_of_ge (hx.trans (sys.reg_lt sym).le)
        rw [ite_eq_right hNotHi]
        have hEq : x = sys.regLo sym := le_antisymm hx (le_of_not_gt hLo)
        rw [hEq]
        cases sym with
        | false =>
          cases nxt with
          | false => nomatch hAdm
          | true => exact ih4 (evalAt polynomial sys.a0) sys.laws.cov_a0
        | true =>
          cases nxt with
          | false => exact ih3 (evalAt polynomial sys.b0) ((sys.gap_lt.le.trans sys.b_lt.le).trans sys.laws.cov_b0)
          | true => exact ih3 (evalAt polynomial sys.b0) sys.laws.cov_b0

/-- Monotonicity of `classifyAux` in `x`: increasing when `flip = false`, decreasing when `flip = true`. -/
theorem classifyAux_monotone : (w : List Bool) → (flip : Bool) → {x y : Rational} → x ≤ y →
    match flip with
    | true => sys.classifyAux w true y ≤ sys.classifyAux w true x
    | false => sys.classifyAux w false x ≤ sys.classifyAux w false y
  | [], flip, _, _, _ => by cases flip <;> exact Int.le_refl 0
  | sym :: rest, flip, x, y, hxy => by
    have inRange : ∀ (u : List Bool) (f : Bool) (z : Rational),
        (-1 : Int) ≤ sys.classifyAux u f z ∧ sys.classifyAux u f z ≤ 1 := by
      intro u
      induction u with
      | nil => intro f z; exact ⟨by change (-1 : Int) ≤ 0; decide, by change (0 : Int) ≤ 1; decide⟩
      | cons s r ih =>
        intro f z; unfold classifyAux
        by_cases h1 : z < sys.regLo s
        · rw [ite_eq_left h1]; cases f <;> exact ⟨by decide, by decide⟩
        · rw [ite_eq_right h1]
          by_cases h2 : sys.regHi s < z
          · rw [ite_eq_left h2]; cases f <;> exact ⟨by decide, by decide⟩
          · rw [ite_eq_right h2]; exact ih (xor f s) (evalAt polynomial z)
    cases flip with
    | false =>
      dsimp only
      unfold classifyAux
      by_cases hxLo : x < sys.regLo sym
      · rw [ite_eq_left hxLo]
        exact (inRange (sym :: rest) false y).1
      · rw [ite_eq_right hxLo]
        have hyNotLo : ¬ y < sys.regLo sym := not_lt_of_ge ((le_of_not_gt hxLo).trans hxy)
        rw [ite_eq_right hyNotLo]
        by_cases hyHi : sys.regHi sym < y
        · rw [ite_eq_left hyHi]
          by_cases hxHi : sys.regHi sym < x
          · exact (ite_eq_left hxHi).symm ▸ Int.le_refl 1
          · rw [ite_eq_right hxHi]; exact (inRange rest (xor false sym) (evalAt polynomial x)).2
        · rw [ite_eq_right hyHi]
          have hxNotHi : ¬ sys.regHi sym < x := not_lt_of_ge (hxy.trans (le_of_not_gt hyHi))
          rw [ite_eq_right hxNotHi]
          cases sym with
          | false =>
            have hMon := sys.incA_le (le_of_not_gt hxLo) hxy (le_of_not_gt hyHi)
            exact classifyAux_monotone rest false hMon
          | true =>
            have hDec := sys.decB_le (le_of_not_gt hxLo) hxy (le_of_not_gt hyHi)
            exact classifyAux_monotone rest true hDec
    | true =>
      dsimp only
      unfold classifyAux
      by_cases hxLo : x < sys.regLo sym
      · rw [ite_eq_left hxLo]
        exact (inRange (sym :: rest) true y).2
      · rw [ite_eq_right hxLo]
        have hyNotLo : ¬ y < sys.regLo sym := not_lt_of_ge ((le_of_not_gt hxLo).trans hxy)
        rw [ite_eq_right hyNotLo]
        by_cases hyHi : sys.regHi sym < y
        · rw [ite_eq_left hyHi]
          by_cases hxHi : sys.regHi sym < x
          · exact (ite_eq_left hxHi).symm ▸ Int.le_refl (-1)
          · rw [ite_eq_right hxHi]; exact (inRange rest (xor true sym) (evalAt polynomial x)).1
        · rw [ite_eq_right hyHi]
          have hxNotHi : ¬ sys.regHi sym < x := not_lt_of_ge (hxy.trans (le_of_not_gt hyHi))
          rw [ite_eq_right hxNotHi]
          cases sym with
          | false =>
            have hMon := sys.incA_le (le_of_not_gt hxLo) hxy (le_of_not_gt hyHi)
            exact classifyAux_monotone rest true hMon
          | true =>
            have hDec := sys.decB_le (le_of_not_gt hxLo) hxy (le_of_not_gt hyHi)
            exact classifyAux_monotone rest false hDec

/-- Extension-stable left endpoint safety invariant for `MonotoneABSystem`. -/
def LeftSafe (w : List Bool) (u : Rational) : Prop :=
  u = sys.a0 ∨ sys.classify w u = -1

/-- Extension-stable right endpoint safety invariant for `MonotoneABSystem`. -/
def RightSafe (w : List Bool) (v : Rational) : Prop :=
  v = sys.a1 ∨ sys.classify w v = 1

theorem leftSafe_append {w ext : List Bool} {u : Rational} (h : sys.LeftSafe w u) :
    sys.LeftSafe (w ++ ext) u :=
  match h with
  | .inl h0 => .inl h0
  | .inr hNeg => .inr (by
      unfold classify
      rw [sys.classifyAux_append_nonzero w ext false u (by change sys.classify w u ≠ 0; rw [hNeg]; decide)]
      exact hNeg)

theorem rightSafe_append {w ext : List Bool} {v : Rational} (h : sys.RightSafe w v) :
    sys.RightSafe (w ++ ext) v :=
  match h with
  | .inl h1 => .inl h1
  | .inr hPos => .inr (by
      unfold classify
      rw [sys.classifyAux_append_nonzero w ext false v (by change sys.classify w v ≠ 0; rw [hPos]; decide)]
      exact hPos)

/-- `LeftSafe` implies `classify w u ≤ 0` when `w` is admissible and starts at `false` (`A`). -/
theorem classify_le_zero_of_leftSafe {w : List Bool} {u : Rational}
    (hAdm : abAdmissible w = true) (hStart : ∀ h : 0 < w.length, w[0]'h = false)
    (hSafe : sys.LeftSafe w u) : sys.classify w u ≤ 0 :=
  match hSafe with
  | .inr hNeg => by rw [hNeg]; decide
  | .inl h0 => by
    rw [h0]
    cases w with
    | nil => change (0 : Int) ≤ 0; decide
    | cons s r =>
      have hs : s = false := hStart (Nat.zero_lt_succ _)
      subst hs
      exact (sys.classifyAux_endpoints (false :: r) hAdm).1 sys.a0 (le_refl _)

/-- `RightSafe` implies `0 ≤ classify w v` when `w` is admissible and starts at `false` (`A`). -/
theorem zero_le_classify_of_rightSafe {w : List Bool} {v : Rational}
    (hAdm : abAdmissible w = true) (hStart : ∀ h : 0 < w.length, w[0]'h = false)
    (hSafe : sys.RightSafe w v) : 0 ≤ sys.classify w v :=
  match hSafe with
  | .inr hPos => by rw [hPos]; decide
  | .inl h1 => by
    rw [h1]
    cases w with
    | nil => change (0 : Int) ≤ 0; decide
    | cons s r =>
      have hs : s = false := hStart (Nat.zero_lt_succ _)
      subst hs
      exact (sys.classifyAux_endpoints (false :: r) hAdm).2.2.1 sys.a1 (le_refl _)

/-- Helper: appending an admissible block preserves `abAdmissible` when `w` ends with `true`. -/
private theorem abAdmissible_append (w blk : List Bool)
    (hAdm : abAdmissible w = true)
    (hLast : ∀ h : 0 < w.length, w[w.length - 1]'(by omega0) = true)
    (hBlk : abAdmissible blk = true) :
    abAdmissible (w ++ blk) = true := by
  induction w with
  | nil => exact hBlk
  | cons a rest ih =>
    cases rest with
    | nil =>
      have ha : a = true := hLast (Nat.zero_lt_succ 0)
      subst ha
      exact hBlk
    | cons b tail =>
      have hLastTail : ∀ h : 0 < (b :: tail).length, (b :: tail)[(b :: tail).length - 1]'(by omega0) = true :=
        fun _ => hLast (Nat.zero_lt_succ _)
      cases a with
      | true =>
        change abAdmissible (b :: (tail ++ blk)) = true
        exact ih hAdm hLastTail
      | false =>
        cases b with
        | false => nomatch hAdm
        | true =>
          change abAdmissible (true :: (tail ++ blk)) = true
          exact ih hAdm hLastTail

set_option genInjectivity false in
/-- Pure-rational state of a contracting `{A, B}` itinerary bracket. -/
structure ABState (polynomial : CoefficientPolynomial) (sys : MonotoneABSystem polynomial) : Type 1 where
  /-- Current admissible `{A, B}` itinerary prefix (starts at `A`, ends at `B` when nonempty). -/
  word : List Bool
  /-- Current rational enclosing bracket `[u, v] ⊆ A`. -/
  bracket : Bounds
  /-- `bracket` refines `A = [a0, a1]`. -/
  inA : bracket.Refines sys.boundsA
  /-- `word` is admissible (no consecutive `A A`). -/
  admissible : abAdmissible word = true
  /-- When nonempty, `word[0] = false` (`A`). -/
  startsA : ∀ h : 0 < word.length, word[0]'h = false
  /-- When nonempty, the last symbol of `word` is `true` (`B`). -/
  endsB : ∀ h : 0 < word.length, word[word.length - 1]'(by omega0) = true
  /-- Left endpoint safety invariant. -/
  leftSafe : sys.LeftSafe word bracket.lower
  /-- Right endpoint safety invariant. -/
  rightSafe : sys.RightSafe word bracket.upper

constructive_injectivity ABState

/-- Append any admissible nonempty block `blk` (starting at `A`, ending at `B`) to an `ABState`. -/
def appendBlock (st : ABState polynomial sys) (blk : List Bool)
    (hAdm : abAdmissible blk = true) (hPos : 0 < blk.length)
    (hStart : blk[0]'hPos = false) (hEnd : blk[blk.length - 1]'(by omega0) = true) :
    ABState polynomial sys :=
  { word := st.word ++ blk
    bracket := st.bracket
    inA := st.inA
    admissible := abAdmissible_append st.word blk st.admissible st.endsB hAdm
    startsA := fun h => by
      by_cases hW : 0 < st.word.length
      · rw [list_getElem_append_left st.word blk 0 hW h]; exact st.startsA hW
      · have h0 : st.word.length = 0 := by omega0
        rw [list_getElem_append_right st.word blk 0 (by omega0) h (by omega0)]
        have hIdx : blk[0 - st.word.length]'(by omega0) = blk[0]'hPos := by congr 1; omega0
        rw [hIdx]; exact hStart
    endsB := fun h => by
      have hGe : st.word.length ≤ (st.word ++ blk).length - 1 := by rw [List.length_append]; omega0
      have hR : (st.word ++ blk).length - 1 - st.word.length < blk.length := by rw [List.length_append]; omega0
      rw [list_getElem_append_right st.word blk ((st.word ++ blk).length - 1) hGe (by omega0) hR]
      have hIdx : blk[(st.word ++ blk).length - 1 - st.word.length]'hR = blk[blk.length - 1]'(by omega0) := by
        congr 1; rw [List.length_append]; omega0
      rw [hIdx]; exact hEnd
    leftSafe := sys.leftSafe_append st.leftSafe
    rightSafe := sys.rightSafe_append st.rightSafe }

/-- Halve the rational bracket of an `ABState` in EXACTLY `+4` synchronized steps (`abBlock0` or `abBlock1`),
using ONLY pure rational evaluations of `P`. -/
def halveABState (st : ABState polynomial sys) :
    { next : ABState polynomial sys //
      next.word.length = st.word.length + 4 ∧
      (∃ blk, next.word = st.word ++ blk) ∧
      next.bracket.Refines st.bracket ∧
      next.bracket.upper - next.bracket.lower = (st.bracket.upper - st.bracket.lower) / 2 } := by
  let m := midpoint st.bracket
  let w0 := st.word ++ abBlock0
  let w1 := st.word ++ abBlock1
  let c0 := sys.classify w0 m
  let c1 := sys.classify w1 m
  have hEither : c0 ≠ 0 ∨ c1 ≠ 0 := by
    by_cases h0 : c0 = 0
    · right
      intro h1
      have hLen0 : st.word.length + 2 < w0.length := by
        dsimp only [w0]; rw [List.length_append]; change st.word.length + 2 < st.word.length + 4; omega0
      have hLen1 : st.word.length + 2 < w1.length := by
        dsimp only [w1]; rw [List.length_append]; change st.word.length + 2 < st.word.length + 4; omega0
      have hV0 := sys.classifyAux_zero_visit w0 false m h0 (st.word.length + 2) hLen0
      have hV1 := sys.classifyAux_zero_visit w1 false m h1 (st.word.length + 2) hLen1
      have hSym0 : w0[st.word.length + 2]'hLen0 = false := by
        dsimp only [w0]
        have hR : st.word.length + 2 - st.word.length < abBlock0.length := by
          change st.word.length + 2 - st.word.length < 4; omega0
        rw [list_getElem_append_right st.word abBlock0 (st.word.length + 2) (by omega0) hLen0 hR]
        have hE : abBlock0[st.word.length + 2 - st.word.length]'hR = abBlock0[2]'(by decide) := by
          congr 1; omega0
        rw [hE]; rfl
      have hSym1 : w1[st.word.length + 2]'hLen1 = true := by
        dsimp only [w1]
        have hR : st.word.length + 2 - st.word.length < abBlock1.length := by
          change st.word.length + 2 - st.word.length < 4; omega0
        rw [list_getElem_append_right st.word abBlock1 (st.word.length + 2) (by omega0) hLen1 hR]
        have hE : abBlock1[st.word.length + 2 - st.word.length]'hR = abBlock1[2]'(by decide) := by
          congr 1; omega0
        rw [hE]; rfl
      rw [hSym0] at hV0; rw [hSym1] at hV1
      exact not_lt_of_ge (hV1.1.trans hV0.2) sys.gap_lt
    · left; exact h0
  have classify_cases : ∀ (w : List Bool) (x : Rational),
      sys.classify w x = -1 ∨ sys.classify w x = 0 ∨ sys.classify w x = 1 := by
    intro w x
    have aux : ∀ (u : List Bool) (f : Bool) (z : Rational),
        sys.classifyAux u f z = -1 ∨ sys.classifyAux u f z = 0 ∨ sys.classifyAux u f z = 1 := by
      intro u
      induction u with
      | nil => intro _ _; exact .inr (.inl rfl)
      | cons s r ih =>
        intro f z; unfold classifyAux
        by_cases h1 : z < sys.regLo s
        · rw [ite_eq_left h1]; cases f
          · exact .inl rfl
          · exact .inr (.inr rfl)
        · rw [ite_eq_right h1]
          by_cases h2 : sys.regHi s < z
          · rw [ite_eq_left h2]; cases f
            · exact .inr (.inr rfl)
            · exact .inl rfl
          · rw [ite_eq_right h2]; exact ih (xor f s) (evalAt polynomial z)
    exact aux w false x
  let finish (blk : List Bool) (hLen : blk.length = 4) (hAdm : abAdmissible blk = true)
      (hPos : 0 < blk.length) (hStart : blk[0]'hPos = false)
      (hEnd : blk[blk.length - 1]'(by omega0) = true)
      (hNe : sys.classify (st.word ++ blk) m ≠ 0) :
      { next : ABState polynomial sys //
        next.word.length = st.word.length + 4 ∧
        (∃ b, next.word = st.word ++ b) ∧
        next.bracket.Refines st.bracket ∧
        next.bracket.upper - next.bracket.lower = (st.bracket.upper - st.bracket.lower) / 2 } :=
    let ext := sys.appendBlock st blk hAdm hPos hStart hEnd
    if hNeg : sys.classify (st.word ++ blk) m = -1 then
      ⟨{ word := ext.word
         bracket := rightHalf st.bracket
         inA := ⟨st.inA.1.trans (lower_le_midpoint st.bracket), st.inA.2⟩
         admissible := ext.admissible
         startsA := ext.startsA
         endsB := ext.endsB
         leftSafe := .inr hNeg
         rightSafe := ext.rightSafe },
       by change (st.word ++ blk).length = st.word.length + 4; rw [List.length_append, hLen],
       ⟨blk, rfl⟩,
       ⟨lower_le_midpoint st.bracket, le_refl _⟩,
       rightHalf_width st.bracket⟩
    else
      have hPos1 : sys.classify (st.word ++ blk) m = 1 := by
        rcases classify_cases (st.word ++ blk) m with h | h | h
        · exact False.elim (hNeg h)
        · exact False.elim (hNe h)
        · exact h
      ⟨{ word := ext.word
         bracket := leftHalf st.bracket
         inA := ⟨st.inA.1, (midpoint_le_upper st.bracket).trans st.inA.2⟩
         admissible := ext.admissible
         startsA := ext.startsA
         endsB := ext.endsB
         leftSafe := ext.leftSafe
         rightSafe := .inr hPos1 },
       by change (st.word ++ blk).length = st.word.length + 4; rw [List.length_append, hLen],
       ⟨blk, rfl⟩,
       ⟨le_refl _, midpoint_le_upper st.bracket⟩,
       leftHalf_width st.bracket⟩
  if h0 : c0 ≠ 0 then
    exact finish abBlock0 rfl rfl (by decide) rfl rfl h0
  else
    have h1 : c1 ≠ 0 := match hEither with | .inl hc => False.elim (h0 hc) | .inr hc => hc
    exact finish abBlock1 rfl rfl (by decide) rfl rfl h1

/-- Initial empty `ABState` on `A = [a0, a1]`. -/
def initABState : ABState polynomial sys :=
  { word := []
    bracket := sys.boundsA
    inA := ⟨le_refl _, le_refl _⟩
    admissible := rfl
    startsA := fun h => False.elim (Nat.lt_irrefl 0 h)
    endsB := fun h => False.elim (Nat.lt_irrefl 0 h)
    leftSafe := .inl rfl
    rightSafe := .inl rfl }

/-- Shared approach `ABState` at level `k` (`4 * k` steps, rational bracket width `(a1 - a0) / 2 ^ k`),
independent of the bitstream `σ`. -/
def sharedApproachAB : Nat → ABState polynomial sys
  | 0 => sys.initABState
  | k + 1 => (sys.halveABState (sharedApproachAB k)).val

theorem sharedApproachAB_length : (k : Nat) → (sys.sharedApproachAB k).word.length = 4 * k
  | 0 => rfl
  | k + 1 => by
    dsimp only [sharedApproachAB]
    rw [(sys.halveABState (sys.sharedApproachAB k)).property.1, sharedApproachAB_length k]
    omega0

theorem sharedApproachAB_width : (k : Nat) →
    (sys.sharedApproachAB k).bracket.upper - (sys.sharedApproachAB k).bracket.lower =
      (sys.a1 - sys.a0) / (2 : Rational) ^ k
  | 0 => by
    change sys.a1 - sys.a0 = (sys.a1 - sys.a0) / (2 : Rational) ^ 0
    rw [Fraction.Field.div_eq_mul_inv_direct]
    have h1 : ((2 : Rational) ^ 0)⁻¹ = 1 := by decide
    rw [h1]; ring1
  | k + 1 => by
    dsimp only [sharedApproachAB]
    rw [(sys.halveABState (sys.sharedApproachAB k)).property.2.2.2, sharedApproachAB_width k,
        Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
        Fraction.Field.div_eq_mul_inv_direct, inv_two_pow_succ]
    ring1

private theorem abAvoidBlock_admissible (k : Nat) : abAdmissible (abAvoidBlock k) = true := by
  have rep_adm : ∀ n, abAdmissible (List.replicate (n + 1) true) = true := fun n => by
    induction n with | zero => rfl | succ m ih => exact ih
  exact rep_adm k

private theorem abAvoidBlock_end (k : Nat) :
    (abAvoidBlock k)[(abAvoidBlock k).length - 1]'(by rw [abAvoidBlock_length]; omega0) = true := by
  have rep_last : ∀ n (h : n < (List.replicate (n + 1) true).length),
      (List.replicate (n + 1) true)[n]'h = true := fun n => by
    induction n with
    | zero => intro _; rfl
    | succ m ih => intro h; exact ih (Nat.lt_of_succ_lt_succ h)
  have hSub : (abAvoidBlock k).length - 1 = k + 1 := by rw [abAvoidBlock_length]; omega0
  have hE : (abAvoidBlock k)[(abAvoidBlock k).length - 1]'(by rw [abAvoidBlock_length]; omega0) =
      (abAvoidBlock k)[k + 1]'(by rw [abAvoidBlock_length]; omega0) := by congr 1
  rw [hE]
  exact rep_last k (by rw [List.length_replicate]; omega0)

/-- Synchronized stage-`k` `ABState` for bitstream `σ : Nat → Bool`. -/
def stageABState (σ : Nat → Bool) : Nat → ABState polynomial sys
  | 0 => sys.initABState
  | k + 1 =>
    let st1 := (sys.halveABState (stageABState σ k)).val
    let app := sys.sharedApproachAB (k + 1)
    have hAppPos : 0 < app.word.length := by rw [sys.sharedApproachAB_length (k + 1)]; omega0
    let st2 := sys.appendBlock st1 app.word app.admissible hAppPos (app.startsA hAppPos) (app.endsB hAppPos)
    let divBlk := if σ k then abBlock1 else abBlock0
    have hDivAdm : abAdmissible divBlk = true := by dsimp only [divBlk]; cases σ k <;> rfl
    have hDivPos : 0 < divBlk.length := by dsimp only [divBlk]; cases σ k <;> decide
    have hDivStart : divBlk[0]'hDivPos = false :=
      (show ∀ b : Bool, (if b then abBlock1 else abBlock0)[0]'(by cases b <;> decide) = false from
        fun b => by cases b <;> rfl) (σ k)
    have hDivEnd : divBlk[divBlk.length - 1]'(by omega0) = true :=
      (show ∀ b : Bool,
          (if b then abBlock1 else abBlock0)[(if b then abBlock1 else abBlock0).length - 1]'(by cases b <;> decide) =
            true from
        fun b => by cases b <;> rfl) (σ k)
    let st3 := sys.appendBlock st2 divBlk hDivAdm hDivPos hDivStart hDivEnd
    sys.appendBlock st3 (abAvoidBlock k) (abAvoidBlock_admissible k)
      (by rw [abAvoidBlock_length]; omega0) rfl (abAvoidBlock_end k)

theorem stageABState_length (σ : Nat → Bool) : (k : Nat) → (sys.stageABState σ k).word.length = abStageStart k
  | 0 => rfl
  | k + 1 => by
    dsimp only [stageABState, appendBlock]
    rw [List.length_append, List.length_append, List.length_append,
        (sys.halveABState (sys.stageABState σ k)).property.1,
        stageABState_length σ k, sys.sharedApproachAB_length (k + 1), abAvoidBlock_length]
    have hDivLen : (if σ k then abBlock1 else abBlock0).length = 4 := by cases σ k <;> rfl
    rw [hDivLen]
    change abStageStart k + 4 + 4 * (k + 1) + 4 + (k + 2) = abStageStart k + abStageLen k
    unfold abStageLen
    omega0

theorem stageABState_step_refines (σ : Nat → Bool) (k : Nat) :
    (sys.stageABState σ (k + 1)).bracket.Refines (sys.stageABState σ k).bracket ∧
    (sys.stageABState σ (k + 1)).bracket.upper - (sys.stageABState σ (k + 1)).bracket.lower =
      ((sys.stageABState σ k).bracket.upper - (sys.stageABState σ k).bracket.lower) / 2 :=
  ⟨(sys.halveABState (sys.stageABState σ k)).property.2.2.1,
   (sys.halveABState (sys.stageABState σ k)).property.2.2.2⟩

theorem stageABState_prefix (σ : Nat → Bool) (k : Nat) :
    (d : Nat) → ∃ tail : List Bool, (sys.stageABState σ (k + d)).word = (sys.stageABState σ k).word ++ tail
  | 0 => ⟨[], (List.append_nil _).symm⟩
  | d + 1 => by
    obtain ⟨tail1, h1⟩ := stageABState_prefix σ k d
    obtain ⟨blkH, hH⟩ := (sys.halveABState (sys.stageABState σ (k + d))).property.2.1
    change ∃ tail : List Bool, (sys.stageABState σ ((k + d) + 1)).word = (sys.stageABState σ k).word ++ tail
    dsimp only [stageABState, appendBlock]
    rw [hH, h1, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
    exact ⟨tail1 ++ (blkH ++ ((sys.sharedApproachAB (k + d + 1)).word ++
      ((if σ (k + d) then abBlock1 else abBlock0) ++ abAvoidBlock (k + d)))), rfl⟩

/-- Package `stageABState σ` as a contracting `RationalTower` (100% pure rational arithmetic). -/
def abTower (σ : Nat → Bool) : RationalTower :=
  { initial := sys.boundsA
    bracket := fun k => (sys.stageABState σ k).bracket
    zero_eq := rfl
    nested := fun k => (sys.stageABState_step_refines σ k).1
    width_eq := fun k => by
      induction k with
      | zero =>
        change sys.a1 - sys.a0 = (sys.a1 - sys.a0) / (2 : Rational) ^ 0
        rw [Fraction.Field.div_eq_mul_inv_direct]
        have h1 : ((2 : Rational) ^ 0)⁻¹ = 1 := by decide
        rw [h1]; ring1
      | succ k ih =>
        have hStep := (sys.stageABState_step_refines σ k).2
        rw [hStep, ih, Fraction.Field.div_eq_mul_inv_direct,
            Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct, inv_two_pow_succ]
        ring1 }

/-- The initial bracket of `abTower σ` is `sys.boundsA`. -/
theorem abTower_initial (σ : Nat → Bool) : (sys.abTower σ).initial = sys.boundsA := by rfl

/-! ### Clamped rational tracking + automatic `denseHornerSqBounds` Lipschitz lifting -/

/-- Fixed padded hull `[boundsHull.lower - 1, boundsHull.upper + 1]` containing `boundsHull`
with margin `1` on both sides, avoiding doubly-exponential box growth during tracking. -/
private def paddedHull : Bounds :=
  ⟨sys.boundsHull.lower - 1, sys.boundsHull.upper + 1, by
    have h1 : sys.boundsHull.lower - 1 ≤ sys.boundsHull.lower := by
      have h := sub_le_sub_left_direct (show (0 : Rational) ≤ 1 by decide) sys.boundsHull.lower
      have e : sys.boundsHull.lower - 0 = sys.boundsHull.lower := by ring1
      rwa [e] at h
    have h2 : sys.boundsHull.upper ≤ sys.boundsHull.upper + 1 := by
      have h := rat_add_le_add_left (show (0 : Rational) ≤ 1 by decide) sys.boundsHull.upper
      have e : sys.boundsHull.upper + 0 = sys.boundsHull.upper := by ring1
      rwa [e] at h
    exact h1.trans (sys.boundsHull.valid.trans h2)⟩

private theorem boundsHull_refines_paddedHull : sys.boundsHull.Refines sys.paddedHull := by
  refine ⟨?_, ?_⟩
  · have h := sub_le_sub_left_direct (show (0 : Rational) ≤ 1 by decide) sys.boundsHull.lower
    have e : sys.boundsHull.lower - 0 = sys.boundsHull.lower := by ring1
    rwa [e] at h
  · have h := rat_add_le_add_left (show (0 : Rational) ≤ 1 by decide) sys.boundsHull.upper
    have e : sys.boundsHull.upper + 0 = sys.boundsHull.upper := by ring1
    rwa [e] at h

/-- Fixed one-step Lipschitz factor on `paddedHull`. -/
private def paddedLip : Rational :=
  denseEvalSqLipschitzBound (Ascending.ofAscending polynomial) sys.paddedHull + 1

private theorem paddedLip_ge_one : 1 ≤ sys.paddedLip := by
  unfold paddedLip
  have h := add_le_add_right_direct
    (denseHornerSqBounds_nonneg (Ascending.ofAscending polynomial) sys.paddedHull).2 1
  have e : (0 : Rational) + 1 = 1 := by decide
  rwa [e] at h

/-- Cumulative width factor `C_w(r)` and tracking-error factor `C_d(r)` on the fixed box `paddedHull`. -/
private def trackConstants : Nat → Rational × Rational
  | 0 => (1, 0)
  | r + 1 =>
    let (cw, cd) := trackConstants r
    (sys.paddedLip * cw, sys.paddedLip * (cd + cw))

private theorem trackConstants_nonneg : (r : Nat) →
    0 ≤ (sys.trackConstants r).1 ∧ 0 ≤ (sys.trackConstants r).2
  | 0 => by change 0 ≤ (1 : Rational) ∧ 0 ≤ (0 : Rational); exact ⟨by decide, by decide⟩
  | r + 1 => by
    have ⟨hcw, hcd⟩ := trackConstants_nonneg r
    dsimp only [trackConstants]
    have hL : 0 ≤ sys.paddedLip := (show (0 : Rational) ≤ 1 by decide).trans sys.paddedLip_ge_one
    exact ⟨mul_nonneg_direct hL hcw, mul_nonneg_direct hL (rat_add_nonneg hcd hcw)⟩

private theorem trackConstants_cd_mono (r : Nat) :
    (sys.trackConstants r).2 ≤ (sys.trackConstants (r + 1)).2 := by
  dsimp only [trackConstants]
  have ⟨hcw, hcd⟩ := sys.trackConstants_nonneg r
  have h1 : (sys.trackConstants r).2 ≤ (sys.trackConstants r).2 + (sys.trackConstants r).1 := by
    have h := rat_add_le_add_left hcw (sys.trackConstants r).2
    have e : (sys.trackConstants r).2 + 0 = (sys.trackConstants r).2 := by ring1
    rwa [e] at h
  have h2 := mul_le_mul_of_nonneg_right_direct sys.paddedLip_ge_one (rat_add_nonneg hcd hcw)
  rw [one_mul] at h2
  exact h1.trans h2

/-- Any point within distance `1` of a point `α ∈ boundsHull` lies in `paddedHull`. -/
private theorem paddedHull_contains_of_near {α x : Rational}
    (hα : sys.boundsHull.Contains α) (h1 : x - α ≤ 1) (h2 : α - x ≤ 1) :
    sys.paddedHull.Contains x := by
  refine ⟨?_, ?_⟩
  · have hLo := sub_le_sub_right_direct hα.1 1
    have hA := sub_le_sub_left_direct h2 α
    have e : α - (α - x) = x := by ring1
    rw [e] at hA
    exact hLo.trans hA
  · have hHi := add_le_add_right_direct hα.2 1
    have hA := add_le_add_right_direct h1 α
    have e : x - α + α = x := by ring1
    have eR : (1 : Rational) + α = α + 1 := by ring1
    rw [e, eR] at hA
    exact hA.trans hHi

/-- One clamped forward step from `(α, β, x)` inside `(region w[0], sp)` to `(α1, β1, P(x))` inside
`(region w[1], sp')`. -/
private theorem clampedStep {sym nxt : Bool} {rest : List Bool}
    (hAdm : abAdmissible (sym :: nxt :: rest) = true)
    (sp : Bounds) (hHull : sys.boundsHull.Refines sp)
    {α β x wCur dCur : Rational}
    (hLo : sys.regLo sym ≤ α) (hAB : α ≤ β) (hHi : β ≤ sys.regHi sym)
    (hSign : sys.classifyAux (sym :: nxt :: rest) false α ≤ 0 ∧
             0 ≤ sys.classifyAux (sym :: nxt :: rest) false β)
    (hxSp : sp.Contains x) (hwNonneg : 0 ≤ wCur) (hdNonneg : 0 ≤ dCur)
    (hW : β - α ≤ wCur) (hD1 : x - α ≤ dCur) (hD2 : α - x ≤ dCur) :
    let L := denseEvalSqLipschitzBound (Ascending.ofAscending polynomial) sp + 1
    ∃ α1 β1 : Rational,
      sys.regLo nxt ≤ α1 ∧ α1 ≤ β1 ∧ β1 ≤ sys.regHi nxt ∧
      β1 - α1 ≤ L * wCur ∧
      evalAt polynomial x - α1 ≤ L * (dCur + wCur) ∧
      α1 - evalAt polynomial x ≤ L * (dCur + wCur) ∧
      sys.classifyAux (nxt :: rest) false α1 ≤ 0 ∧
      0 ≤ sys.classifyAux (nxt :: rest) false β1 := by
  intro L
  have hAdmTail : abAdmissible (nxt :: rest) = true := by
    cases sym with
    | false => cases nxt with | false => nomatch hAdm | true => exact hAdm
    | true => exact hAdm
  have hαNotLo : ¬ α < sys.regLo sym := not_lt_of_ge hLo
  have hαNotHi : ¬ sys.regHi sym < α := not_lt_of_ge (hAB.trans hHi)
  have hβNotLo : ¬ β < sys.regLo sym := not_lt_of_ge (hLo.trans hAB)
  have hβNotHi : ¬ sys.regHi sym < β := not_lt_of_ge hHi
  have hRedα : sys.classifyAux (sym :: nxt :: rest) false α =
      sys.classifyAux (nxt :: rest) sym (evalAt polynomial α) := by
    unfold classifyAux; rw [ite_eq_right hαNotLo, ite_eq_right hαNotHi]; cases sym <;> rfl
  have hRedβ : sys.classifyAux (sym :: nxt :: rest) false β =
      sys.classifyAux (nxt :: rest) sym (evalAt polynomial β) := by
    unfold classifyAux; rw [ite_eq_right hβNotLo, ite_eq_right hβNotHi]; cases sym <;> rfl
  let pLo := if sym then evalAt polynomial β else evalAt polynomial α
  let pHi := if sym then evalAt polynomial α else evalAt polynomial β
  have hPLe : pLo ≤ pHi := by
    dsimp only [pLo, pHi]
    cases sym with
    | false => exact sys.incA_le hLo hAB hHi
    | true => exact sys.decB_le hLo hAB hHi
  -- Opposite `classifyAux _ false` signs ALWAYS hold at `(pLo, pHi)` (using `classifyAux_flip_neg` when `sym = true`)!
  have hSignP : sys.classifyAux (nxt :: rest) false pLo ≤ 0 ∧
      0 ≤ sys.classifyAux (nxt :: rest) false pHi := by
    rw [hRedα, hRedβ] at hSign
    dsimp only [pLo, pHi]
    cases sym with
    | false => exact hSign
    | true =>
      have hNegα : sys.classifyAux (nxt :: rest) true (evalAt polynomial α) =
          -(sys.classifyAux (nxt :: rest) false (evalAt polynomial α)) :=
        sys.classifyAux_flip_neg (nxt :: rest) false (evalAt polynomial α)
      have hNegβ : sys.classifyAux (nxt :: rest) true (evalAt polynomial β) =
          -(sys.classifyAux (nxt :: rest) false (evalAt polynomial β)) :=
        sys.classifyAux_flip_neg (nxt :: rest) false (evalAt polynomial β)
      rw [hNegα, hNegβ] at hSign
      exact ⟨Int.le_of_neg_le_neg (by rw [Int.neg_zero]; exact hSign.2),
             Int.le_of_neg_le_neg (by rw [Int.neg_zero]; exact hSign.1)⟩
  have hPLoLeHi : pLo ≤ sys.regHi nxt := by
    by_cases hBad : sys.regHi nxt < pLo
    · exfalso
      have h1 := hSignP.1
      unfold classifyAux at h1
      have hNLo : ¬ pLo < sys.regLo nxt := not_lt_of_ge ((sys.reg_lt nxt).le.trans hBad.le)
      rw [ite_eq_right hNLo, ite_eq_left hBad] at h1
      exact absurd h1 (by decide)
    · exact le_of_not_gt hBad
  have hLoLePHi : sys.regLo nxt ≤ pHi := by
    by_cases hBad : pHi < sys.regLo nxt
    · exfalso
      have h1 := hSignP.2
      unfold classifyAux at h1
      rw [ite_eq_left hBad] at h1
      exact absurd h1 (by decide)
    · exact le_of_not_gt hBad
  let α1 := ratMax pLo (sys.regLo nxt)
  let β1 := ratMin pHi (sys.regHi nxt)
  have hα1Lo : sys.regLo nxt ≤ α1 := le_ratMax_right _ _
  have hβ1Hi : β1 ≤ sys.regHi nxt := ratMin_le_right _ _
  have hα1β1 : α1 ≤ β1 := le_ratMin (ratMax_le hPLe hLoLePHi) (ratMax_le hPLoLeHi (sys.reg_lt nxt).le)
  have hαHull := sys.reg_in_hull sym hLo (hAB.trans hHi)
  have hβHull := sys.reg_in_hull sym (hLo.trans hAB) hHi
  have hαSp : sp.Contains α := ⟨hHull.1.trans hαHull.1, hαHull.2.trans hHull.2⟩
  have hβSp : sp.Contains β := ⟨hHull.1.trans hβHull.1, hβHull.2.trans hHull.2⟩
  have hPLip := evalAt_linear_lip polynomial sp hβSp hαSp hwNonneg hW
    (by
      have h0 : α - β ≤ 0 := by
        have h := sub_le_sub_right_direct hAB β
        have e : β - β = 0 := by ring1
        rw [e] at h; exact h
      exact h0.trans hwNonneg)
  have hPWidth : pHi - pLo ≤ L * wCur := by
    dsimp only [pLo, pHi]
    cases sym with
    | false => exact hPLip.1
    | true => exact hPLip.2
  have hWidth1 : β1 - α1 ≤ L * wCur :=
    (sub_le_sub_direct (ratMin_le_left _ _) (le_ratMax_left _ _)).trans hPWidth
  have hPxα := evalAt_linear_lip polynomial sp hxSp hαSp hdNonneg hD1 hD2
  have hα1InP : pLo ≤ α1 ∧ α1 ≤ pHi := ⟨le_ratMax_left _ _, ratMax_le hPLe hLoLePHi⟩
  have hEvalαInP : pLo ≤ evalAt polynomial α ∧ evalAt polynomial α ≤ pHi := by
    dsimp only [pLo, pHi]; cases sym with | false => exact ⟨le_refl _, hPLe⟩ | true => exact ⟨hPLe, le_refl _⟩
  have hDist1 : evalAt polynomial x - α1 ≤ L * (dCur + wCur) := by
    have hA : evalAt polynomial α - α1 ≤ pHi - pLo := sub_le_sub_direct hEvalαInP.2 hα1InP.1
    have hSum := add_le_add_direct hPxα.1 (hA.trans hPWidth)
    have eL : evalAt polynomial x - evalAt polynomial α + (evalAt polynomial α - α1) =
        evalAt polynomial x - α1 := by ring1
    have eR : L * dCur + L * wCur = L * (dCur + wCur) := by ring1
    rw [eL, eR] at hSum; exact hSum
  have hDist2 : α1 - evalAt polynomial x ≤ L * (dCur + wCur) := by
    have hA : α1 - evalAt polynomial α ≤ pHi - pLo := sub_le_sub_direct hα1InP.2 hEvalαInP.1
    have hSum := add_le_add_direct hPxα.2 (hA.trans hPWidth)
    have eL : evalAt polynomial α - evalAt polynomial x + (α1 - evalAt polynomial α) =
        α1 - evalAt polynomial x := by ring1
    have eR : L * dCur + L * wCur = L * (dCur + wCur) := by ring1
    rw [eL, eR] at hSum; exact hSum
  have hEnd := sys.classifyAux_endpoints (nxt :: rest) hAdmTail
  have hSign1 : sys.classifyAux (nxt :: rest) false α1 ≤ 0 ∧
      0 ≤ sys.classifyAux (nxt :: rest) false β1 := by
    refine ⟨?_, ?_⟩
    · dsimp only [α1, ratMax]
      by_cases h : pLo ≤ sys.regLo nxt
      · rw [ite_eq_left h]; exact hEnd.1 (sys.regLo nxt) (le_refl _)
      · rw [ite_eq_right h]; exact hSignP.1
    · dsimp only [β1, ratMin]
      by_cases h : pHi ≤ sys.regHi nxt
      · rw [ite_eq_left h]; exact hSignP.2
      · rw [ite_eq_right h]; exact hEnd.2.2.1 (sys.regHi nxt) (le_refl _)
  exact ⟨α1, β1, hα1Lo, hα1β1, hβ1Hi, hWidth1, hDist1, hDist2, hSign1.1, hSign1.2⟩

/-- Multi-step clamped forward tracker by induction on `r`:
starting from any `ABState` bracket `[u, v]` (with `w.length > r`), tracks `(α_r, β_r) ⊆ region w[r]`
with `β_r - α_r ≤ C_w(r) * (v - u)`, `|iterateScalar P r u - α_r| ≤ C_d(r) * (v - u)`,
and opposite `classifyAux` signs on `w.drop r`! -/
private theorem clampedTrackAux (u v : Rational) (huLo : sys.a0 ≤ u) (huv : u ≤ v) (hvHi : v ≤ sys.a1)
    (w : List Bool) (hAdm : abAdmissible w = true) (hStart : ∀ h : 0 < w.length, w[0]'h = false)
    (hSign : sys.classify w u ≤ 0 ∧ 0 ≤ sys.classify w v) :
    (r : Nat) → (hr : r < w.length) → (hSmall : (sys.trackConstants r).2 * (v - u) ≤ 1) →
    let (cw, cd) := sys.trackConstants r
    ∃ αr βr : Rational,
      sys.regLo (w[r]'hr) ≤ αr ∧ αr ≤ βr ∧ βr ≤ sys.regHi (w[r]'hr) ∧
      βr - αr ≤ cw * (v - u) ∧
      iterateScalar polynomial r u - αr ≤ cd * (v - u) ∧
      αr - iterateScalar polynomial r u ≤ cd * (v - u) ∧
      sys.classifyAux (w.drop r) false αr ≤ 0 ∧
      0 ≤ sys.classifyAux (w.drop r) false βr
  | 0, hr, _ => by
    have h0 : w[0]'hr = false := hStart hr
    dsimp only [trackConstants, iterateScalar]
    refine ⟨u, v, by rw [h0]; exact huLo, huv, by rw [h0]; exact hvHi, ?_, ?_, ?_, hSign.1, hSign.2⟩
    · have e : (1 : Rational) * (v - u) = v - u := by ring1
      rw [e]
    · have e1 : u - u = 0 := by ring1
      have e2 : (0 : Rational) * (v - u) = 0 := by ring1
      rw [e1, e2]
    · have e1 : u - u = 0 := by ring1
      have e2 : (0 : Rational) * (v - u) = 0 := by ring1
      rw [e1, e2]
  | r + 1, hr, hSmall => by
    have hrPrev : r < w.length := by omega0
    have hvuNonneg : 0 ≤ v - u := sub_nonneg_direct huv
    have hSmallPrev : (sys.trackConstants r).2 * (v - u) ≤ 1 :=
      (mul_le_mul_of_nonneg_right_direct (sys.trackConstants_cd_mono r) hvuNonneg).trans hSmall
    have ⟨αr, βr, hLo, hAB, hHi, hW, hD1, hD2, hS1, hS2⟩ :=
      clampedTrackAux u v huLo huv hvHi w hAdm hStart hSign r hrPrev hSmallPrev
    have hαHull : sys.boundsHull.Contains αr := sys.reg_in_hull (w[r]'hrPrev) hLo (hAB.trans hHi)
    have hxPad : sys.paddedHull.Contains (iterateScalar polynomial r u) :=
      sys.paddedHull_contains_of_near hαHull (hD1.trans hSmallPrev) (hD2.trans hSmallPrev)
    have hDropEq : w.drop r = w[r]'hrPrev :: w[r + 1]'hr :: w.drop (r + 2) := by
      -- Prove `l.drop i = l[i] :: l.drop (i + 1)` by structural helper.
      have drop_cons : ∀ (l : List Bool) (i : Nat) (hi : i < l.length),
          l.drop i = l[i]'hi :: l.drop (i + 1) := fun l => by
        induction l with
        | nil => intro _ hi; exact False.elim (Nat.not_lt_zero _ hi)
        | cons a as ih =>
          intro i hi
          cases i with
          | zero => rfl
          | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)
      rw [drop_cons w r hrPrev, drop_cons w (r + 1) hr]
    have hDropNext : w.drop (r + 1) = w[r + 1]'hr :: w.drop (r + 2) := by
      have drop_cons : ∀ (l : List Bool) (i : Nat) (hi : i < l.length),
          l.drop i = l[i]'hi :: l.drop (i + 1) := fun l => by
        induction l with
        | nil => intro _ hi; exact False.elim (Nat.not_lt_zero _ hi)
        | cons a as ih =>
          intro i hi
          cases i with
          | zero => rfl
          | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)
      exact drop_cons w (r + 1) hr
    have hAdmDrop : abAdmissible (w.drop r) = true := by
      have aux : ∀ (l : List Bool) (i : Nat), abAdmissible l = true → abAdmissible (l.drop i) = true := fun l => by
        induction l with
        | nil => intro i _; cases i <;> rfl
        | cons a as ih =>
          intro i h
          cases i with
          | zero => exact h
          | succ i' =>
            have hTail : abAdmissible as = true := by
              cases a with
              | true => exact h
              | false => cases as with | nil => rfl | cons b bs => cases b with | false => nomatch h | true => exact h
            exact ih i' hTail
      exact aux w r hAdm
    rw [hDropEq] at hAdmDrop hS1 hS2
    have ⟨hcw, hcd⟩ := sys.trackConstants_nonneg r
    have ⟨α1, β1, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      sys.clampedStep hAdmDrop sys.paddedHull sys.boundsHull_refines_paddedHull
        hLo hAB hHi ⟨hS1, hS2⟩ hxPad (mul_nonneg_direct hcw hvuNonneg) (mul_nonneg_direct hcd hvuNonneg)
        hW hD1 hD2
    refine ⟨α1, β1, h1, h2, h3, ?_, ?_, ?_, ?_, ?_⟩
    · have e : sys.paddedLip * ((sys.trackConstants r).1 * (v - u)) =
          (sys.paddedLip * (sys.trackConstants r).1) * (v - u) := by ring1
      rwa [← e]
    · dsimp only [iterateScalar]
      change evalAt polynomial (iterateScalar polynomial r u) - α1 ≤
          (sys.paddedLip * ((sys.trackConstants r).2 + (sys.trackConstants r).1)) * (v - u)
      have e : sys.paddedLip * ((sys.trackConstants r).2 * (v - u) + (sys.trackConstants r).1 * (v - u)) =
          (sys.paddedLip * ((sys.trackConstants r).2 + (sys.trackConstants r).1)) * (v - u) := by ring1
      rwa [← e]
    · dsimp only [iterateScalar]
      change α1 - evalAt polynomial (iterateScalar polynomial r u) ≤
          (sys.paddedLip * ((sys.trackConstants r).2 + (sys.trackConstants r).1)) * (v - u)
      have e : sys.paddedLip * ((sys.trackConstants r).2 * (v - u) + (sys.trackConstants r).1 * (v - u)) =
          (sys.paddedLip * ((sys.trackConstants r).2 + (sys.trackConstants r).1)) * (v - u) := by ring1
      rwa [← e]
    · rw [hDropNext]; exact h7
    · rw [hDropNext]; exact h8

/-- Helper: drop of an appended list when `i = l1.length`. -/
private theorem list_drop_append_length {α : Type} : (l1 l2 : List α) → (l1 ++ l2).drop l1.length = l2
  | [], _ => rfl
  | _ :: xs, l2 => list_drop_append_length xs l2

/-- Helper: drop of an appended list when `l1.length ≤ i`. -/
private theorem list_drop_append_ge {α : Type} : (l1 l2 : List α) → (i : Nat) → l1.length ≤ i →
    (l1 ++ l2).drop i = l2.drop (i - l1.length)
  | [], _, _, _ => rfl
  | _ :: _, _, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | _ :: xs, l2, i + 1, h => by
    change (xs ++ l2).drop i = l2.drop ((i + 1) - (xs.length + 1))
    rw [Nat.succ_sub_succ]
    exact list_drop_append_ge xs l2 i (Nat.le_of_succ_le_succ h)

/-- Helper: index transport across list equality. -/
private theorem list_get_of_eq {α : Type} {l1 l2 : List α} (h : l1 = l2) (i : Nat)
    (h1 : i < l1.length) (h2 : i < l2.length) : l1[i]'h1 = l2[i]'h2 := by
  subst h; rfl

/-- All four stage-`k` `ApproxLe` visit bounds for `(sys.abTower σ).channel`
(100% pure rational arithmetic — NO `PolyIVT`, NO `TotalRealBank`!). -/
def abChannel_visits (σ : Nat → Bool) (k : Nat) :
    let x := (sys.abTower σ).channel
    let appB := (sys.sharedApproachAB (k + 1)).bracket
    (ApproxLe (Coherence.exact (realPoint appB.lower)) (iterateChannel polynomial (abApproachIndex k) x) ×
     ApproxLe (iterateChannel polynomial (abApproachIndex k) x) (Coherence.exact (realPoint appB.upper))) ×
    (ApproxLe (Coherence.exact (realPoint (sys.regLo (σ k)))) (iterateChannel polynomial (abDivergeIndex k) x) ×
     ApproxLe (iterateChannel polynomial (abDivergeIndex k) x) (Coherence.exact (realPoint (sys.regHi (σ k))))) ×
    (ApproxLe (Coherence.exact (realPoint sys.a0)) (iterateChannel polynomial (abAvoidIndex k) x) ×
     ApproxLe (iterateChannel polynomial (abAvoidIndex k) x) (Coherence.exact (realPoint sys.a1))) ×
    (ApproxLe (Coherence.exact (realPoint sys.b0)) (iterateChannel polynomial (abAvoidIndex k + (k + 1)) x) ×
     ApproxLe (iterateChannel polynomial (abAvoidIndex k + (k + 1)) x) (Coherence.exact (realPoint sys.b1))) := by
  let t := sys.abTower σ
  let app := sys.sharedApproachAB (k + 1)
  -- Helper: decompose `(sys.stageABState σ m).word` for any `m ≥ k + 1`!
  have decompWord : ∀ m, k + 1 ≤ m →
      ∃ (blkH tail : List Bool), blkH.length = 4 ∧
        (sys.stageABState σ m).word =
          (sys.stageABState σ k).word ++ blkH ++ app.word ++
            (if σ k then abBlock1 else abBlock0) ++ abAvoidBlock k ++ tail := fun m hm => by
    have hSub : (k + 1) + (m - (k + 1)) = m := Nat.add_sub_of_le hm
    obtain ⟨tail, hTail⟩ := sys.stageABState_prefix σ (k + 1) (m - (k + 1))
    rw [hSub] at hTail
    obtain ⟨blkH, hH⟩ := (sys.halveABState (sys.stageABState σ k)).property.2.1
    have hLenH : blkH.length = 4 := by
      have h1 := (sys.halveABState (sys.stageABState σ k)).property.1
      rw [hH, List.length_append] at h1; omega0
    dsimp only [stageABState, appendBlock] at hTail
    rw [hH] at hTail
    exact ⟨blkH, tail, hLenH, hTail⟩
  -- Helper: stage threshold `Ksmall ≥ k + 1` ensuring `cd * width(m) ≤ 1` for all `m ≥ Ksmall`.
  let smallStage (cd : Rational) : Nat :=
    (k + 1) + (Nat.log2 (Rounding.Floor.ceilNat ((cd * (sys.boundsA.upper - sys.boundsA.lower)) ^ 2)) + 1)
  have smallStage_bound : ∀ (cd : Rational) (m : Nat), smallStage cd ≤ m →
      cd * ((sys.stageABState σ m).bracket.upper - (sys.stageABState σ m).bracket.lower) ≤ 1 := fun cd m hm => by
    let W := sys.boundsA.upper - sys.boundsA.lower
    have hSmall : quarterRadius
        ((cd * W) ^ 2) (smallStage cd) < (1 : Rational) ^ 2 := by
      have h := Approximation.Rational.Geometric.Search.terminal_quarterRadius_lt
        (sq_nonneg_direct (cd * W)) (show (0 : Rational) < 1 ^ 2 by decide) (k + 1)
      have e1 : (cd * W) ^ 2 / (1 : Rational) ^ 2 = (cd * W) ^ 2 := by
        rw [Fraction.Field.div_eq_mul_inv_direct]
        have e : ((1 : Rational) ^ 2)⁻¹ = 1 := by decide
        rw [e, mul_one]
      rwa [e1] at h
    have hSq : (cd * ((sys.stageABState σ m).bracket.upper - (sys.stageABState σ m).bracket.lower)) ^ 2 ≤ 1 ^ 2 := by
      have hW := (sys.abTower σ).width_eq m
      change (sys.stageABState σ m).bracket.upper - (sys.stageABState σ m).bracket.lower = W / (2 : Rational) ^ m at hW
      rw [hW]
      have hEq : (cd * (W / (2 : Rational) ^ m)) ^ 2 = ((cd * W) / (2 : Rational) ^ m) ^ 2 := by
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]; ring1
      rw [hEq, ← quarterRadius_sq_eq (cd * W) m]
      exact (quarterRadius_antitone
        (sq_nonneg_direct (cd * W)) hm).trans hSmall.le
    exact (Rat.Bounds.Square.signed_bounds_of_sq_le_sq (show (0 : Rational) ≤ 1 by decide) hSq).2
  -- Helper: build a symbol-visit `ApproxLe` at any index `r < abStageStart (k + 1)` with known symbol `sym`.
  let visitAt (r : Nat) (hr : r < abStageStart (k + 1)) (sym : Bool)
      (hSym : ∀ m (hm : k + 1 ≤ m) (hrm : r < (sys.stageABState σ m).word.length),
        (sys.stageABState σ m).word[r]'hrm = sym) :
      ApproxLe (Coherence.exact (realPoint (sys.regLo sym))) (iterateChannel polynomial r t.channel) ×
      ApproxLe (iterateChannel polynomial r t.channel) (Coherence.exact (realPoint (sys.regHi sym))) := by
    let cd := (sys.trackConstants r).2
    have hcdNonneg : 0 ≤ cd := (sys.trackConstants_nonneg r).2
    exact approxLe_iterate_of_rational_bounds polynomial t r (smallStage cd)
      (sys.regLo sym) (sys.regHi sym) cd hcdNonneg
      (fun m hmSmall => by
        have hm : k + 1 ≤ m := (Nat.le_add_right (k + 1) _).trans hmSmall
        let st := sys.stageABState σ m
        have hrm : r < st.word.length := by
          rw [sys.stageABState_length σ m]
          have hMono : ∀ a b, a ≤ b → abStageStart a ≤ abStageStart b := fun a b hab => by
            induction b with
            | zero =>
              have h0 : a = 0 := by omega0
              subst h0; exact Nat.le_refl 0
            | succ b' ih =>
              by_cases hEq : a = b' + 1
              · subst hEq; exact Nat.le_refl _
              · have hStep : abStageStart b' ≤ abStageStart (b' + 1) := by
                  change abStageStart b' ≤ abStageStart b' + abStageLen b'; omega0
                exact (ih (by omega0)).trans hStep
          exact Nat.lt_of_lt_of_le hr (hMono (k + 1) m hm)
        have hSign : sys.classify st.word st.bracket.lower ≤ 0 ∧ 0 ≤ sys.classify st.word st.bracket.upper :=
          ⟨sys.classify_le_zero_of_leftSafe st.admissible st.startsA st.leftSafe,
           sys.zero_le_classify_of_rightSafe st.admissible st.startsA st.rightSafe⟩
        have ⟨αr, βr, hLo, hAB, hHi, _, hD1, hD2, _, _⟩ :=
          sys.clampedTrackAux st.bracket.lower st.bracket.upper st.inA.1 st.bracket.valid st.inA.2
            st.word st.admissible st.startsA hSign r hrm (smallStage_bound cd m hmSmall)
        have hS := hSym m hm hrm
        rw [hS] at hLo hHi
        refine ⟨?_, ?_⟩
        · have h1 := sub_le_sub_right_direct hLo (cd * (st.bracket.upper - st.bracket.lower))
          have h2 := add_le_add_right_direct hD2 (iterateScalar polynomial r st.bracket.lower)
          have h3 := sub_le_sub_right_direct h2 (cd * (st.bracket.upper - st.bracket.lower))
          have eL : αr - iterateScalar polynomial r st.bracket.lower + iterateScalar polynomial r st.bracket.lower -
              cd * (st.bracket.upper - st.bracket.lower) = αr - cd * (st.bracket.upper - st.bracket.lower) := by ring1
          have eR : cd * (st.bracket.upper - st.bracket.lower) + iterateScalar polynomial r st.bracket.lower -
              cd * (st.bracket.upper - st.bracket.lower) = iterateScalar polynomial r st.bracket.lower := by ring1
          rw [eL, eR] at h3
          exact h1.trans h3
        · have h1 := add_le_add_right_direct hD1 αr
          have eL : iterateScalar polynomial r st.bracket.lower - αr + αr =
              iterateScalar polynomial r st.bracket.lower := by ring1
          rw [eL] at h1
          have h2 := rat_add_le_add_left (hAB.trans hHi) (cd * (st.bracket.upper - st.bracket.lower))
          have e2 : cd * (st.bracket.upper - st.bracket.lower) + sys.regHi sym =
              sys.regHi sym + cd * (st.bracket.upper - st.bracket.lower) := by ring1
          rw [e2] at h2
          exact h1.trans h2)
  -- 1. Shared approach box at `r = abApproachIndex k`.
  have hApp : ApproxLe (Coherence.exact (realPoint app.bracket.lower))
        (iterateChannel polynomial (abApproachIndex k) t.channel) ×
      ApproxLe (iterateChannel polynomial (abApproachIndex k) t.channel)
        (Coherence.exact (realPoint app.bracket.upper)) := by
    let r := abApproachIndex k
    let cw := (sys.trackConstants r).1
    let cd := (sys.trackConstants r).2
    have hC : 0 ≤ cd + cw := rat_add_nonneg (sys.trackConstants_nonneg r).2 (sys.trackConstants_nonneg r).1
    exact approxLe_iterate_of_rational_bounds polynomial t r (smallStage cd) app.bracket.lower app.bracket.upper
      (cd + cw) hC (fun m hmSmall => by
        have hm : k + 1 ≤ m := (Nat.le_add_right (k + 1) _).trans hmSmall
        let st := sys.stageABState σ m
        obtain ⟨blkH, tail, hLenH, hEqW⟩ := decompWord m hm
        have hrLt : r < st.word.length := by
          rw [hEqW, List.length_append, List.length_append, List.length_append, List.length_append,
              List.length_append, sys.stageABState_length σ k, hLenH, sys.sharedApproachAB_length (k + 1)]
          unfold r abApproachIndex; omega0
        have hSign : sys.classify st.word st.bracket.lower ≤ 0 ∧ 0 ≤ sys.classify st.word st.bracket.upper :=
          ⟨sys.classify_le_zero_of_leftSafe st.admissible st.startsA st.leftSafe,
           sys.zero_le_classify_of_rightSafe st.admissible st.startsA st.rightSafe⟩
        have ⟨αr, βr, hLo, hAB, hHi, hW, hD1, hD2, hS1, hS2⟩ :=
          sys.clampedTrackAux st.bracket.lower st.bracket.upper st.inA.1 st.bracket.valid st.inA.2
            st.word st.admissible st.startsA hSign r hrLt (smallStage_bound cd m hmSmall)
        -- Show `st.word.drop r = app.word ++ restTail`!
        have hDrop : ∃ restTail, st.word.drop r = app.word ++ restTail := by
          have hLenPfx : ((sys.stageABState σ k).word ++ blkH).length = r := by
            rw [List.length_append, sys.stageABState_length σ k, hLenH]; rfl
          have hAssoc : st.word = ((sys.stageABState σ k).word ++ blkH) ++
              (app.word ++ ((if σ k then abBlock1 else abBlock0) ++ (abAvoidBlock k ++ tail))) := by
            rw [hEqW, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
          rw [hAssoc, ← hLenPfx, list_drop_append_length]
          exact ⟨_, rfl⟩
        obtain ⟨restTail, hDropEq⟩ := hDrop
        rw [hDropEq] at hS1 hS2
        -- Also `st.word[r] = false` so `sys.a0 ≤ αr ≤ βr ≤ sys.a1`.
        have hSym0 : st.word[r]'hrLt = false := by
          have hAppPos : 0 < app.word.length := by rw [sys.sharedApproachAB_length (k + 1)]; omega0
          have hDrop0 : (st.word.drop r)[0]'(by rw [hDropEq, List.length_append]; omega0) = st.word[r]'hrLt := by
            have aux : ∀ (l : List Bool) (i : Nat) (hi : i < l.length),
                (l.drop i)[0]'(by rw [List.length_drop]; omega0) = l[i]'hi := fun l => by
              induction l with
              | nil => intro _ hi; exact False.elim (Nat.not_lt_zero _ hi)
              | cons a as ih =>
                intro i hi; cases i with | zero => rfl | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)
            exact aux st.word r hrLt
          rw [← hDrop0]
          have h1 := list_get_of_eq hDropEq 0 (by rw [List.length_drop]; omega0) (by rw [List.length_append]; omega0)
          rw [h1, list_getElem_append_left app.word restTail 0 hAppPos (by rw [List.length_append]; omega0)]
          exact app.startsA hAppPos
        rw [hSym0] at hLo hHi
        -- From `LeftSafe app.word app.bracket.lower` and `0 ≤ classify (app.word ++ restTail) βr`,
        -- deduce `app.bracket.lower ≤ βr`.
        have hAppLoLeβ : app.bracket.lower ≤ βr := by
          cases app.leftSafe with
          | inl h0 => rw [h0]; exact hLo.trans hAB
          | inr hNeg =>
            by_cases hLt : βr < app.bracket.lower
            · exfalso
              have hMon := sys.classifyAux_monotone (app.word ++ restTail) false hLt.le
              have hAppNeg : sys.classifyAux (app.word ++ restTail) false app.bracket.lower = -1 := by
                rw [sys.classifyAux_append_nonzero app.word restTail false app.bracket.lower
                  (by change sys.classify app.word app.bracket.lower ≠ 0; rw [hNeg]; decide)]
                exact hNeg
              rw [hAppNeg] at hMon
              exact absurd (Int.le_trans hS2 hMon) (by decide)
            · exact le_of_not_gt hLt
        -- From `RightSafe app.word app.bracket.upper` and `classify (app.word ++ restTail) αr ≤ 0`,
        -- deduce `αr ≤ app.bracket.upper`.
        have hαLeAppHi : αr ≤ app.bracket.upper := by
          cases app.rightSafe with
          | inl h1 => rw [h1]; exact hAB.trans hHi
          | inr hPos =>
            by_cases hGt : app.bracket.upper < αr
            · exfalso
              have hMon := sys.classifyAux_monotone (app.word ++ restTail) false hGt.le
              have hAppPos : sys.classifyAux (app.word ++ restTail) false app.bracket.upper = 1 := by
                rw [sys.classifyAux_append_nonzero app.word restTail false app.bracket.upper
                  (by change sys.classify app.word app.bracket.upper ≠ 0; rw [hPos]; decide)]
                exact hPos
              rw [hAppPos] at hMon
              exact absurd (Int.le_trans hMon hS1) (by decide)
            · exact le_of_not_gt hGt
        have hwNonneg : 0 ≤ st.bracket.upper - st.bracket.lower := sub_nonneg_direct st.bracket.valid
        refine ⟨?_, ?_⟩
        · -- `app.bracket.lower - (cd + cw) * w ≤ βr - (cw * w + cd * w) ≤ αr - cd * w ≤ iterateScalar`
          have hD2' : αr - iterateScalar polynomial r st.bracket.lower ≤
              cd * (st.bracket.upper - st.bracket.lower) := hD2
          have hW' : βr - αr ≤ cw * (st.bracket.upper - st.bracket.lower) := hW
          have hSum := add_le_add_direct hD2' hW'
          have hShift := add_le_add_right_direct hSum (iterateScalar polynomial r st.bracket.lower)
          have hSub := sub_le_sub_right_direct hShift ((cd + cw) * (st.bracket.upper - st.bracket.lower))
          have eL : αr - iterateScalar polynomial r st.bracket.lower + (βr - αr) +
              iterateScalar polynomial r st.bracket.lower - (cd + cw) * (st.bracket.upper - st.bracket.lower) =
              βr - (cd + cw) * (st.bracket.upper - st.bracket.lower) := by ring1
          have eR : cd * (st.bracket.upper - st.bracket.lower) + cw * (st.bracket.upper - st.bracket.lower) +
              iterateScalar polynomial r st.bracket.lower - (cd + cw) * (st.bracket.upper - st.bracket.lower) =
              iterateScalar polynomial r st.bracket.lower := by ring1
          rw [eL, eR] at hSub
          exact (sub_le_sub_right_direct hAppLoLeβ _).trans hSub
        · -- `iterateScalar ≤ αr + cd * w ≤ app.bracket.upper + (cd + cw) * w`
          have h1 := add_le_add_right_direct hD1 αr
          have eL : iterateScalar polynomial r st.bracket.lower - αr + αr =
              iterateScalar polynomial r st.bracket.lower := by ring1
          rw [eL] at h1
          have hCwW : 0 ≤ cw * (st.bracket.upper - st.bracket.lower) :=
            mul_nonneg_direct (sys.trackConstants_nonneg r).1 hwNonneg
          have h2 := add_le_add_direct (add_le_add_right_direct hαLeAppHi (cd * (st.bracket.upper - st.bracket.lower)))
            hCwW
          have e1 : αr + cd * (st.bracket.upper - st.bracket.lower) + 0 =
              cd * (st.bracket.upper - st.bracket.lower) + αr := by ring1
          have e2 : app.bracket.upper + cd * (st.bracket.upper - st.bracket.lower) +
              cw * (st.bracket.upper - st.bracket.lower) =
              app.bracket.upper + (cd + cw) * (st.bracket.upper - st.bracket.lower) := by ring1
          rw [e1, e2] at h2
          exact h1.trans h2)
  -- 2. Diverging bit visit at `abDivergeIndex k`.
  have hDiv : ApproxLe (Coherence.exact (realPoint (sys.regLo (σ k))))
        (iterateChannel polynomial (abDivergeIndex k) t.channel) ×
      ApproxLe (iterateChannel polynomial (abDivergeIndex k) t.channel)
        (Coherence.exact (realPoint (sys.regHi (σ k)))) :=
    visitAt (abDivergeIndex k) (by unfold abStageStart abStageLen abDivergeIndex; omega0) (σ k) (fun m hm hrm => by
      obtain ⟨blkH, tail, hLenH, hEqW⟩ := decompWord m hm
      let pfx := (sys.stageABState σ k).word ++ blkH ++ app.word
      let divBlk := if σ k then abBlock1 else abBlock0
      have hPfxLen : pfx.length = abStageStart k + 4 + 4 * (k + 1) := by
        dsimp only [pfx]; rw [List.length_append, List.length_append, sys.stageABState_length σ k,
          hLenH, sys.sharedApproachAB_length (k + 1)]
      have hAssoc : (sys.stageABState σ m).word = pfx ++ (divBlk ++ (abAvoidBlock k ++ tail)) := by
        rw [hEqW]; dsimp only [pfx, divBlk]; rw [List.append_assoc, List.append_assoc]
      have hGet := list_get_of_eq hAssoc (abDivergeIndex k) hrm (by rw [← hAssoc]; exact hrm)
      have hDivLen : divBlk.length = 4 := by dsimp only [divBlk]; cases σ k <;> rfl
      have hSub : abDivergeIndex k - pfx.length = 2 := by rw [hPfxLen]; unfold abDivergeIndex; omega0
      have hR : abDivergeIndex k - pfx.length < (divBlk ++ (abAvoidBlock k ++ tail)).length := by
        rw [hSub, List.length_append, hDivLen]; omega0
      rw [hGet, list_getElem_append_right pfx _ (abDivergeIndex k)
        (by rw [hPfxLen]; unfold abDivergeIndex; omega0) _ hR]
      rw [list_getElem_append_left divBlk _ _ (by rw [hSub, hDivLen]; omega0) hR]
      have hE : divBlk[abDivergeIndex k - pfx.length]'(by rw [hSub, hDivLen]; omega0) =
          (if σ k then abBlock1 else abBlock0)[2]'(by cases σ k <;> decide) := by
        dsimp only [divBlk]; congr 1
      rw [hE]
      have hBit : ∀ b : Bool, (if b then abBlock1 else abBlock0)[2]'(by cases b <;> decide) = b :=
        fun b => by cases b <;> rfl
      exact hBit (σ k))
  -- 3. Period-avoiding start `A` at `abAvoidIndex k`.
  have hAv0 : ApproxLe (Coherence.exact (realPoint sys.a0)) (iterateChannel polynomial (abAvoidIndex k) t.channel) ×
      ApproxLe (iterateChannel polynomial (abAvoidIndex k) t.channel) (Coherence.exact (realPoint sys.a1)) :=
    visitAt (abAvoidIndex k) (by unfold abStageStart abStageLen abAvoidIndex; omega0) false (fun m hm hrm => by
      obtain ⟨blkH, tail, hLenH, hEqW⟩ := decompWord m hm
      let pfx := (sys.stageABState σ k).word ++ blkH ++ app.word ++ (if σ k then abBlock1 else abBlock0)
      have hDivLen : (if σ k then abBlock1 else abBlock0).length = 4 := by cases σ k <;> rfl
      have hPfxLen : pfx.length = abAvoidIndex k := by
        dsimp only [pfx]; rw [List.length_append, List.length_append, List.length_append,
          sys.stageABState_length σ k, hLenH, sys.sharedApproachAB_length (k + 1), hDivLen]
        rfl
      have hAssoc : (sys.stageABState σ m).word = pfx ++ (abAvoidBlock k ++ tail) := by
        rw [hEqW]; dsimp only [pfx]; rw [List.append_assoc]
      have hGet := list_get_of_eq hAssoc (abAvoidIndex k) hrm (by rw [← hAssoc]; exact hrm)
      have hSub : abAvoidIndex k - pfx.length = 0 := by rw [hPfxLen]; omega0
      have hR : abAvoidIndex k - pfx.length < (abAvoidBlock k ++ tail).length := by
        rw [hSub, List.length_append, abAvoidBlock_length]; omega0
      rw [hGet, list_getElem_append_right pfx _ (abAvoidIndex k) (by rw [hPfxLen]) _ hR]
      rw [list_getElem_append_left (abAvoidBlock k) tail _ (by rw [hSub, abAvoidBlock_length]; omega0) hR]
      have hE : (abAvoidBlock k)[abAvoidIndex k - pfx.length]'(by rw [hSub, abAvoidBlock_length]; omega0) =
          (abAvoidBlock k)[0]'(by rw [abAvoidBlock_length]; omega0) := by congr 1
      rw [hE]; rfl)
  -- 4. Period-avoiding end `B` at `abAvoidIndex k + (k + 1)`.
  have hAv1 : ApproxLe (Coherence.exact (realPoint sys.b0))
        (iterateChannel polynomial (abAvoidIndex k + (k + 1)) t.channel) ×
      ApproxLe (iterateChannel polynomial (abAvoidIndex k + (k + 1)) t.channel)
        (Coherence.exact (realPoint sys.b1)) :=
    visitAt (abAvoidIndex k + (k + 1)) (by unfold abStageStart abStageLen abAvoidIndex; omega0) true (fun m hm hrm => by
      obtain ⟨blkH, tail, hLenH, hEqW⟩ := decompWord m hm
      let pfx := (sys.stageABState σ k).word ++ blkH ++ app.word ++ (if σ k then abBlock1 else abBlock0)
      have hDivLen : (if σ k then abBlock1 else abBlock0).length = 4 := by cases σ k <;> rfl
      have hPfxLen : pfx.length = abAvoidIndex k := by
        dsimp only [pfx]; rw [List.length_append, List.length_append, List.length_append,
          sys.stageABState_length σ k, hLenH, sys.sharedApproachAB_length (k + 1), hDivLen]
        rfl
      have hAssoc : (sys.stageABState σ m).word = pfx ++ (abAvoidBlock k ++ tail) := by
        rw [hEqW]; dsimp only [pfx]; rw [List.append_assoc]
      have hGet := list_get_of_eq hAssoc (abAvoidIndex k + (k + 1)) hrm (by rw [← hAssoc]; exact hrm)
      have hSub : abAvoidIndex k + (k + 1) - pfx.length = k + 1 := by rw [hPfxLen]; omega0
      have hR : abAvoidIndex k + (k + 1) - pfx.length < (abAvoidBlock k ++ tail).length := by
        rw [hSub, List.length_append, abAvoidBlock_length]; omega0
      rw [hGet, list_getElem_append_right pfx _ (abAvoidIndex k + (k + 1)) (by rw [hPfxLen]; omega0) _ hR]
      rw [list_getElem_append_left (abAvoidBlock k) tail _ (by rw [hSub, abAvoidBlock_length]; omega0) hR]
      have hE : (abAvoidBlock k)[abAvoidIndex k + (k + 1) - pfx.length]'(by rw [hSub, abAvoidBlock_length]; omega0) =
          (abAvoidBlock k)[(abAvoidBlock k).length - 1]'(by rw [abAvoidBlock_length]; omega0) := by
        congr 1; rw [hSub, abAvoidBlock_length]; omega0
      rw [hE]; exact abAvoidBlock_end k)
  exact ⟨hApp, hDiv, hAv0, hAv1⟩

end MonotoneABSystem
end Purelib.Dynamics.Interval.Chaos
end
