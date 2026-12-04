module

public import Purelib.Data.Rat.Interval.Basic
public import Purelib.Data.Rat.Interval.SignBracket
public import Purelib.Data.Rat.Interval.Width
public import Purelib.Dynamics.Rational.Covering
public import Purelib.Polynomial.Dense.Basic
public import Purelib.Polynomial.Dense.Derivative
public import Purelib.Polynomial.Dense.Evaluation
public import Purelib.Polynomial.Dense.Rational.Basic
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic
public import Purelib.Polynomial.Dense.Rational.Enclosure.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Purely rational periodic orbit brackets, sign refinement, and Markov cycles

Defines `RatPeriodicBracket P n` (a certified rational sign bracket for
`P^[n](X) - X` together with constructive exclusion of all lower periods
`0 < d < n`), finite bisection width refinement, rational Sturm root counting
via `Sturm.cauchyIndex2`, universal cycle closing (`closeCycleDec` /
`closeCycleInc`), and purely rational Markov covering graphs (`RatMarkovGraph`).
-/

public section

namespace Purelib.Dynamics.Rational.OrbitBracket

open Purelib.Algebra.Field
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Interval.SignBracket (Bracket)
open Purelib.Dynamics.Rational.Covering
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
  (denseEvalSqLipschitzBound denseHornerSqBounds_nonneg eval_sub_sq_le)
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic
open Purelib.Polynomial.Dense.Rational.Enclosure.Basic (evaluate evaluate_contains)
open Purelib.Polynomial.Dense.Derivative (derivative)

/-! ### Return polynomial, sign changes, and Sturm root count -/

/-- The period-`n` return polynomial `P^[n](X) - X` in `ℚ[X]`. -/
@[expose] def returnPoly (P : CoordinatePolynomial) (n : Nat) : CoordinatePolynomial :=
  iterPoly P n - polyX

/-- Evaluating `returnPoly P n` at `x` gives `(iterPoly P n).eval x - x`. -/
theorem eval_returnPoly (P : CoordinatePolynomial) (n : Nat) (x : Rational) :
    (returnPoly P n).eval x = (iterPoly P n).eval x - x := by
  unfold returnPoly
  rw [DensePolynomial.eval_sub, eval_polyX]

/-- Doubled Sturm root count of `f ∈ ℚ[X]` on `(I.lower, I.upper]` via `Sturm.cauchyIndex2`. -/
@[expose] def sturmCount2 (f : CoordinatePolynomial) (I : Interval.Bounds) : Int :=
  Sturm.cauchyIndex2 (derivative f) f I.lower I.upper

set_option genInjectivity false in
/-- Certified weak opposite signs of a rational polynomial `f` at the endpoints of `I`. -/
inductive SignChange (f : CoordinatePolynomial) (I : Interval.Bounds) where
  /-- `f(I.lower) ≤ 0 ≤ f(I.upper)`. -/
  | up (left : f.eval I.lower ≤ 0) (right : 0 ≤ f.eval I.upper)
  /-- `f(I.upper) ≤ 0 ≤ f(I.lower)`. -/
  | down (left : 0 ≤ f.eval I.lower) (right : f.eval I.upper ≤ 0)

constructive_injectivity SignChange

set_option genInjectivity false in
/-- Output of refining a `SignChange f I` by `k` bisection steps. -/
structure SignRefinement (f : CoordinatePolynomial) (I : Interval.Bounds) (k : Nat) where
  /-- The refined rational subinterval. -/
  sub : Interval.Bounds
  /-- `sub` refines `I`. -/
  refines : sub.Refines I
  /-- The width shrinks by an exact factor of `2^k`. -/
  widthEq : sub.width * ((2 : Rational) ^ k) = I.width
  /-- The certified sign change is preserved on `sub`. -/
  signChange : SignChange f sub

constructive_injectivity SignRefinement

namespace SignChange

/-- Convert an upward `SignChange` into a `SignBracket.Bracket f.eval`. -/
@[expose] def toUpBracket {f : CoordinatePolynomial} {I : Interval.Bounds}
    (hl : f.eval I.lower ≤ 0) (hr : 0 ≤ f.eval I.upper) : Bracket f.eval :=
  ⟨I, hl, hr⟩

/-- Convert a downward `SignChange` into a `SignBracket.Bracket (-f).eval`. -/
def toDownBracket {f : CoordinatePolynomial} {I : Interval.Bounds}
    (hl : 0 ≤ f.eval I.lower) (hr : f.eval I.upper ≤ 0) : Bracket (-f).eval :=
  ⟨I,
    by
      rw [DensePolynomial.eval_neg]
      have h := Arithmetic.neg_le_neg_direct hl
      simpa only [neg_zero] using h,
    by
      rw [DensePolynomial.eval_neg]
      have h := Arithmetic.neg_le_neg_direct hr
      simpa only [neg_zero] using h⟩

/-- Bisect a `SignChange f I` once via `SignBracket.Bracket.bisect`, halving the width. -/
def bisect {f : CoordinatePolynomial} {I : Interval.Bounds} (sc : SignChange f I) :
    SignRefinement f I 1 :=
  match sc with
  | .up hl hr =>
      let b : Bracket f.eval := ⟨I, hl, hr⟩
      let b' := b.bisect
      ⟨b'.interval, b.bisect_refines,
        by
          have h2ne : (2 : Rational) ≠ 0 := by decide
          have h1 : (2 : Rational) ^ 1 = 2 := by ring1
          rw [h1, b.bisect_width]
          exact Fraction.Field.div_mul_cancel_of_ne I.width 2 h2ne,
        .up b'.left b'.right⟩
  | .down hl hr =>
      let b : Bracket (-f).eval := toDownBracket hl hr
      let b' := b.bisect
      ⟨b'.interval, b.bisect_refines,
        by
          have h2ne : (2 : Rational) ≠ 0 := by decide
          have h1 : (2 : Rational) ^ 1 = 2 := by ring1
          rw [h1, b.bisect_width]
          exact Fraction.Field.div_mul_cancel_of_ne I.width 2 h2ne,
        .down
          (by
            have h := b'.left
            rw [DensePolynomial.eval_neg] at h
            have h1 := Arithmetic.neg_le_neg_direct h
            have h2 : - -f.eval b'.interval.lower = f.eval b'.interval.lower := by ring1
            rw [h2] at h1
            simpa only [neg_zero] using h1)
          (by
            have h := b'.right
            rw [DensePolynomial.eval_neg] at h
            have h1 := Arithmetic.neg_le_neg_direct h
            have h2 : - -f.eval b'.interval.upper = f.eval b'.interval.upper := by ring1
            rw [h2] at h1
            simpa only [neg_zero] using h1)⟩

/-- Iterate bisection `k` times on a `SignChange`, refining the bracket and dividing width by `2^k`. -/
def refineSteps {f : CoordinatePolynomial} :
    (k : Nat) → {I : Interval.Bounds} → SignChange f I → SignRefinement f I k
  | 0, I, sc =>
      ⟨I, ⟨le_rfl, le_rfl⟩, by change I.width * 1 = I.width; ring1, sc⟩
  | k + 1, I, sc =>
      let step := sc.bisect
      let rest := refineSteps k step.signChange
      ⟨rest.sub,
        ⟨step.refines.1.trans rest.refines.1, rest.refines.2.trans step.refines.2⟩,
        by
          have hpow : (2 : Rational) ^ (k + 1) = (2 : Rational) ^ k * 2 := by ring1
          have h1 : (2 : Rational) ^ 1 = 2 := by ring1
          calc
            rest.sub.width * (2 : Rational) ^ (k + 1)
                = (rest.sub.width * (2 : Rational) ^ k) * 2 := by rw [hpow]; ring1
            _ = step.sub.width * 2 := by rw [rest.widthEq]
            _ = step.sub.width * (2 : Rational) ^ 1 := by rw [h1]
            _ = I.width := step.widthEq,
        rest.signChange⟩

end SignChange

/-! ### Nonzero polynomial certification via rational interval enclosure -/

/-- If the rational Horner enclosure of `f` on `I` stays strictly positive or strictly negative,
then `f.eval x ≠ 0` for every rational `x ∈ I`. -/
theorem eval_ne_zero_of_enclosure {f : CoordinatePolynomial} {I : Interval.Bounds}
    (hclear : 0 < (evaluate f I).lower ∨ (evaluate f I).upper < 0) :
    ∀ x : Rational, I.Contains x → f.eval x ≠ 0 := by
  intro x hx hzero
  have hmem := evaluate_contains f I hx
  rw [hzero] at hmem
  cases hclear with
  | inl hpos => exact lt_irrefl (0 : Rational) (lt_of_lt_of_le hpos hmem.1)
  | inr hneg => exact lt_irrefl (0 : Rational) (lt_of_le_of_lt hmem.2 hneg)

/-- Two disjoint rational intervals cannot both contain the same point. -/
theorem disjoint_ne {I J : Interval.Bounds}
    (hdisj : I.upper < J.lower ∨ J.upper < I.lower)
    {x y : Rational} (hx : I.Contains x) (hy : J.Contains y) :
    x ≠ y := by
  intro hxy
  rw [hxy] at hx
  cases hdisj with
  | inl h => exact lt_irrefl y (lt_of_le_of_lt hx.2 (lt_of_lt_of_le h hy.1))
  | inr h => exact lt_irrefl y (lt_of_le_of_lt hy.2 (lt_of_lt_of_le h hx.1))

/-- Strict interior points of touching-only intervals `[a, b]` and `[b, c]` are distinct. -/
theorem strict_disjoint_ne {I J : Interval.Bounds}
    (hdisj : I.upper ≤ J.lower ∨ J.upper ≤ I.lower)
    {x y : Rational}
    (hx : I.lower < x ∧ x < I.upper) (hy : J.lower < y ∧ y < J.upper) :
    x ≠ y := by
  intro hxy
  rw [hxy] at hx
  cases hdisj with
  | inl h => exact lt_irrefl y (hx.2.trans (lt_of_le_of_lt h hy.1))
  | inr h => exact lt_irrefl y (hy.2.trans (lt_of_le_of_lt h hx.1))

/-! ### Certified rational periodic orbit brackets -/

set_option genInjectivity false in
/-- A purely rational periodic-orbit bracket for `P ∈ ℚ[X]` of exact minimal period `n ≥ 1`.

Retains a closed rational interval `bracket`, a certified sign change of
`P^[n](X) - X` on `bracket`, and a proof that no rational point of `bracket`
is fixed by any positive lower iterate `P^[d]` (`0 < d < n`). -/
structure RatPeriodicBracket (P : CoordinatePolynomial) (n : Nat) where
  /-- Positivity of the period `n`. -/
  nPos : 0 < n
  /-- The isolating rational interval `I₀`. -/
  bracket : Interval.Bounds
  /-- Certified sign change of `P^[n](X) - X` on `bracket`. -/
  signChange : SignChange (returnPoly P n) bracket
  /-- No rational point in `bracket` is fixed by any lower iterate `0 < d < n`. -/
  minimalPeriod : ∀ d : Nat, 0 < d → d < n →
    ∀ x : Rational, bracket.Contains x → (iterPoly P d).eval x ≠ x

constructive_injectivity RatPeriodicBracket

set_option genInjectivity false in
/-- Output of refining a `RatPeriodicBracket P n` by `k` bisection steps. -/
structure OrbitRefinement (P : CoordinatePolynomial) (n : Nat)
    (orb : RatPeriodicBracket P n) (k : Nat) where
  /-- The refined periodic-orbit bracket. -/
  refined : RatPeriodicBracket P n
  /-- The refined interval refines the original bracket. -/
  refines : refined.bracket.Refines orb.bracket
  /-- The width shrinks by an exact factor of `2^k`. -/
  widthEq : refined.bracket.width * ((2 : Rational) ^ k) = orb.bracket.width

constructive_injectivity OrbitRefinement

namespace RatPeriodicBracket

/-- Construct a singleton `RatPeriodicBracket` from an exact rational period-`n` point `x ∈ ℚ`. -/
def ofExactPoint {P : CoordinatePolynomial} {n : Nat} (nPos : 0 < n) (x : Rational)
    (hret : (iterPoly P n).eval x = x)
    (hmin : ∀ d : Nat, 0 < d → d < n → (iterPoly P d).eval x ≠ x) :
    RatPeriodicBracket P n where
  nPos := nPos
  bracket := ⟨x, x, le_rfl⟩
  signChange := .up
    (by
      change (returnPoly P n).eval x ≤ 0
      rw [eval_returnPoly, hret]
      have h : x - x = 0 := by ring1
      rw [h])
    (by
      change 0 ≤ (returnPoly P n).eval x
      rw [eval_returnPoly, hret]
      have h : x - x = 0 := by ring1
      rw [h])
  minimalPeriod := fun d hd hlt y hy => by
    have hyx : y = x := Basic.le_antisymm y x hy.2 hy.1
    rw [hyx]
    exact hmin d hd hlt

/-- The bracket of `ofExactPoint` is the singleton `[x, x]`. -/
@[simp] theorem ofExactPoint_bracket {P : CoordinatePolynomial} {n : Nat} (nPos : 0 < n) (x : Rational)
    (hret : (iterPoly P n).eval x = x)
    (hmin : ∀ d : Nat, 0 < d → d < n → (iterPoly P d).eval x ≠ x) :
    (ofExactPoint nPos x hret hmin).bracket = ⟨x, x, le_rfl⟩ := by rfl

/-- Refine a `RatPeriodicBracket` by `k` bisection steps, dividing its width by `2^k`. -/
def refineSteps {P : CoordinatePolynomial} {n : Nat} (orb : RatPeriodicBracket P n) (k : Nat) :
    OrbitRefinement P n orb k :=
  let res := orb.signChange.refineSteps k
  ⟨⟨orb.nPos, res.sub, res.signChange, fun d hd hlt x hx =>
      orb.minimalPeriod d hd hlt x ⟨res.refines.1.trans hx.1, hx.2.trans res.refines.2⟩⟩,
    res.refines, res.widthEq⟩

/-- Every rational point in `orb.bracket` is a non-root of `returnPoly P d` for `0 < d < n`. -/
theorem eval_returnPoly_ne_zero {P : CoordinatePolynomial} {n : Nat}
    (orb : RatPeriodicBracket P n) {d : Nat} (hd : 0 < d) (hlt : d < n)
    {x : Rational} (hx : orb.bracket.Contains x) :
    (returnPoly P d).eval x ≠ 0 := by
  intro hzero
  rw [eval_returnPoly] at hzero
  have hfix : (iterPoly P d).eval x = x := by
    calc
      (iterPoly P d).eval x = ((iterPoly P d).eval x - x) + x := by ring1
      _ = 0 + x := by rw [hzero]
      _ = x := by ring1
  exact orb.minimalPeriod d hd hlt x hx hfix

end RatPeriodicBracket

/-! ### Universal cycle-closing theorems (decreasing & increasing) -/

set_option genInjectivity false in
/-- Output of closing a covering cycle `I₀ → … → I₀` into a certified `SignChange` subinterval. -/
structure ClosedCycle {P : CoordinatePolynomial} {n : Nat} {I₀ : Interval.Bounds}
    {o : Orientation} (chain : CoverChain P n I₀ I₀ o) where
  /-- The closed-cycle rational subinterval strictly inside `I₀`. -/
  sub : Interval.Bounds
  /-- `sub` lies strictly inside `I₀` with positive width. -/
  interior : InteriorSub I₀ sub
  /-- Certified sign change of `P^[n](X) - X` on `sub`. -/
  signChange : SignChange (returnPoly P n) sub
  /-- Every rational point of `sub` stays strictly inside every intermediate region `I_s`. -/
  mapsInto : ∀ x : Rational, sub.Contains x →
    ∀ s : Nat, s ≤ n →
      (chain.region s).lower < (iterPoly P s).eval x ∧
        (iterPoly P s).eval x < (chain.region s).upper

constructive_injectivity ClosedCycle

/-- Compute a small positive margin `δ` with `4 * δ ≤ w`, `L * δ^2 < eta^2`, and `δ < cap`. -/
private def smallMargin (L w eta cap : Rational)
    (hw : 0 < w) (heta : 0 < eta) (hcap : 0 < cap) :
    { delta : Rational //
        0 < delta ∧ delta + delta < w ∧
        delta + delta + delta + delta ≤ w ∧
        delta < cap ∧ L * delta ^ 2 < eta ^ 2 } := by
  let N := gridCountForLipschitz L w eta + 4
  have hGge2 : 2 ≤ gridCountForLipschitz L w eta := gridCountForLipschitz_ge_two L w eta
  have hNge6 : 6 ≤ N := Nat.add_le_add_right hGge2 4
  have hNpos : 0 < N := Nat.lt_of_lt_of_le (by decide : 0 < 6) hNge6
  have hNrat : (0 : Rational) < (N : Rational) := Fraction.Cast.Order.natCast_pos_direct hNpos
  let d1 := w / Fraction.Cast.fromInt (N : Int)
  have hd1Eq : d1 = w / (N : Rational) := by
    dsimp only [d1]; rw [← Fraction.Cast.natCast_eq_fromInt N]
  have hd1_pos : 0 < d1 := hd1Eq ▸ Field.div_pos_direct hw hNrat
  let capHalf := cap / 2
  have hcapHalf_pos : 0 < capHalf := Field.div_pos_direct hcap (by decide)
  let delta := min d1 capHalf
  have hdelta_pos : 0 < delta := Basic.lt_min hd1_pos hcapHalf_pos
  have hdelta_le_d1 : delta ≤ d1 := Basic.min_le_left d1 capHalf
  have hdelta_le_capHalf : delta ≤ capHalf := Basic.min_le_right d1 capHalf
  have hd1_4 : d1 + d1 + d1 + d1 ≤ w := by
    have hsum : d1 + d1 + d1 + d1 = (4 * w) / (N : Rational) := by
      rw [hd1Eq]
      simp only [ExplicitField.div_eq_mul_inv]
      ring1
    rw [hsum]
    apply (Field.div_le_iff_pos hNrat).mpr
    have h4leN : (4 : Rational) ≤ (N : Rational) :=
      Fraction.Cast.Order.natCast_le_direct (Nat.le_trans (by decide : 4 ≤ 6) hNge6)
    have hmul := Arithmetic.mul_le_mul_of_nonneg_right_direct h4leN hw.le
    have hr : (N : Rational) * w = w * (N : Rational) := by ring1
    rw [hr] at hmul
    exact hmul
  have hd1_2 : d1 + d1 < w := by
    have hsum : d1 + d1 = (2 * w) / (N : Rational) := by
      rw [hd1Eq]
      simp only [ExplicitField.div_eq_mul_inv]
      ring1
    rw [hsum]
    apply (Field.div_lt_iff_pos hNrat).mpr
    have h2ltN : (2 : Rational) < (N : Rational) :=
      Fraction.Cast.Order.natCast_lt_direct (Nat.lt_of_lt_of_le (by decide : 2 < 6) hNge6)
    have hmul := Arithmetic.mul_lt_mul_of_pos_right_direct h2ltN hw
    have hr : (N : Rational) * w = w * (N : Rational) := by ring1
    rw [hr] at hmul
    exact hmul
  have hdelta_4 : delta + delta + delta + delta ≤ w :=
    (Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct hdelta_le_d1 hdelta_le_d1)
        hdelta_le_d1)
      hdelta_le_d1).trans hd1_4
  have hdelta_2 : delta + delta < w :=
    lt_of_le_of_lt (Arithmetic.add_le_add_direct hdelta_le_d1 hdelta_le_d1) hd1_2
  have hdelta_cap : delta < cap :=
    lt_of_le_of_lt hdelta_le_capHalf (Field.half_lt_self hcap)
  have hGpos : 0 < gridCountForLipschitz L w eta :=
    Nat.lt_of_lt_of_le (by decide : 0 < 2) hGge2
  have hGrat : (0 : Rational) < (gridCountForLipschitz L w eta : Rational) :=
    Fraction.Cast.Order.natCast_pos_direct hGpos
  have hd1_le_G : d1 ≤ w / (gridCountForLipschitz L w eta : Rational) := by
    rw [hd1Eq]
    exact Field.div_le_div_of_nonneg_left_direct hw.le hGrat
      (Fraction.Cast.Order.natCast_le_direct (Nat.le_add_right _ 4))
  have hdelta_le_G : delta ≤ w / (gridCountForLipschitz L w eta : Rational) :=
    hdelta_le_d1.trans hd1_le_G
  have hGdiv_nonneg : 0 ≤ w / (gridCountForLipschitz L w eta : Rational) :=
    (Field.div_pos_direct hw hGrat).le
  have hsq : delta ^ 2 ≤ (w / (gridCountForLipschitz L w eta : Rational)) ^ 2 := by
    have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct hdelta_le_G hdelta_pos.le
    have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct hdelta_le_G hGdiv_nonneg
    have s1 : delta ^ 2 = delta * delta := by ring1
    have s2 : (w / (gridCountForLipschitz L w eta : Rational)) ^ 2 =
        (w / (gridCountForLipschitz L w eta : Rational)) *
          (w / (gridCountForLipschitz L w eta : Rational)) := by ring1
    rw [s1, s2]
    exact h1.trans h2
  have hLsq : L * delta ^ 2 < eta ^ 2 := by
    by_cases hL : 0 ≤ L
    · exact lt_of_le_of_lt (Arithmetic.mul_le_mul_of_nonneg_left_direct hsq hL)
        (gridCountForLipschitz_spec hL hw heta)
    · have hLneg : L < 0 := lt_of_not_ge hL
      have hdsqPos : 0 < delta ^ 2 := Arithmetic.pow_pos_direct hdelta_pos 2
      have hmulNeg : L * delta ^ 2 < 0 := by
        have h := Arithmetic.mul_lt_mul_of_pos_right_direct hLneg hdsqPos
        simpa only [zero_mul] using h
      exact hmulNeg.trans (Arithmetic.pow_pos_direct heta 2)
  exact ⟨delta, hdelta_pos, hdelta_2, hdelta_4, hdelta_cap, hLsq⟩

/-- Unconditional cycle closing for a decreasing closed covering chain `I₀ → … → I₀`. -/
def closeCycleDec {P : CoordinatePolynomial} {n : Nat} {I₀ : Interval.Bounds}
    (hI0 : 0 < I₀.width) (chain : CoverChain P n I₀ I₀ .dec) :
    ClosedCycle chain := by
  let Pn := iterPoly P n
  let Ln := denseEvalSqLipschitzBound Pn I₀
  have hLn : 0 ≤ Ln := (denseHornerSqBounds_nonneg Pn I₀).2
  have hhalf : 0 < I₀.width / 2 := Field.div_pos_direct hI0 (by decide)
  let m := smallMargin Ln I₀.width (I₀.width / 2) I₀.width hI0 hhalf hI0
  let delta := m.1
  let K := shrinkInterval I₀ delta m.2.1 m.2.2.1
  have hK : InteriorSub I₀ K := shrinkInterval_interior I₀ delta m.2.1 m.2.2.1
  let w := pullbackWalk chain K hK
  have hwSub : w.sub.Refines I₀ := w.interior.refines
  have hwidth_ge_delta : delta ≤ w.sub.width := by
    by_cases hlt : w.sub.width < delta
    · exfalso
      have hgap : I₀.width / 2 ≤ Pn.eval w.sub.lower - Pn.eval w.sub.upper := by
        have h1 : I₀.upper - delta ≤ Pn.eval w.sub.lower := w.cover.2
        have h2 : Pn.eval w.sub.upper ≤ I₀.lower + delta := w.cover.1
        have hsub := Arithmetic.add_le_add_direct h1 (Arithmetic.neg_le_neg_direct h2)
        have hr : Pn.eval w.sub.lower + -Pn.eval w.sub.upper =
            Pn.eval w.sub.lower - Pn.eval w.sub.upper := by ring1
        rw [hr] at hsub
        have h4 : delta + delta + delta + delta ≤ I₀.width := m.2.2.2.1
        have h2d : delta + delta ≤ I₀.width / 2 := by
          apply (Field.le_div_iff_pos (by decide : (0 : Rational) < 2)).mpr
          have heq : (delta + delta) * 2 = delta + delta + delta + delta := by ring1
          rw [heq]; exact h4
        have hlow : I₀.width / 2 ≤ I₀.upper - delta + -(I₀.lower + delta) := by
          have hl : I₀.upper - delta + -(I₀.lower + delta) = I₀.width - (delta + delta) := by
            unfold Interval.Bounds.width; ring1
          rw [hl]
          have ha := Arithmetic.add_le_add_right_direct (Arithmetic.neg_le_neg_direct h2d) I₀.width
          have heq1 : -(I₀.width / 2) + I₀.width = I₀.width / 2 := by
            simp only [ExplicitField.div_eq_mul_inv]
            have hhalf1 : -(2 : Rational)⁻¹ + 1 = (2 : Rational)⁻¹ := by decide
            calc
              -(I₀.width * (2 : Rational)⁻¹) + I₀.width = I₀.width * (-(2 : Rational)⁻¹ + 1) := by ring1
              _ = I₀.width * (2 : Rational)⁻¹ := by rw [hhalf1]
          have heq2 : -(delta + delta) + I₀.width = I₀.width - (delta + delta) := by ring1
          rw [heq1, heq2] at ha
          exact ha
        exact hlow.trans hsub
      have hsq_left : (I₀.width / 2) ^ 2 ≤ (Pn.eval w.sub.lower - Pn.eval w.sub.upper) ^ 2 := by
        have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct hgap hhalf.le
        have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct hgap (hhalf.le.trans hgap)
        have s1 : (I₀.width / 2) ^ 2 = (I₀.width / 2) * (I₀.width / 2) := by ring1
        have s2 : (Pn.eval w.sub.lower - Pn.eval w.sub.upper) ^ 2 =
            (Pn.eval w.sub.lower - Pn.eval w.sub.upper) *
              (Pn.eval w.sub.lower - Pn.eval w.sub.upper) := by ring1
        rw [s1, s2]
        exact h1.trans h2
      have hlip := eval_sub_sq_le Pn I₀
        ⟨hwSub.1, w.sub.valid.trans hwSub.2⟩ ⟨hwSub.1.trans w.sub.valid, hwSub.2⟩
      have hdiff_sq : (w.sub.lower - w.sub.upper) ^ 2 = w.sub.width ^ 2 := by
        unfold Interval.Bounds.width; ring1
      rw [hdiff_sq] at hlip
      have hw_sq : w.sub.width ^ 2 ≤ delta ^ 2 := by
        have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct hlt.le w.sub.width_nonneg
        have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct hlt.le m.2.1.le
        have s1 : w.sub.width ^ 2 = w.sub.width * w.sub.width := by ring1
        have s2 : delta ^ 2 = delta * delta := by ring1
        rw [s1, s2]
        exact h1.trans h2
      have hbad : (I₀.width / 2) ^ 2 < (I₀.width / 2) ^ 2 :=
        lt_of_le_of_lt (hsq_left.trans (hlip.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct hw_sq hLn)))
          m.2.2.2.2.2
      exact lt_irrefl _ hbad
    · exact le_of_not_gt hlt
  have hlow_le : w.sub.lower ≤ I₀.upper - delta := by
    have h1 : w.sub.lower + delta ≤ w.sub.lower + w.sub.width :=
      Arithmetic.add_le_add_direct le_rfl hwidth_ge_delta
    have hsum : w.sub.lower + w.sub.width = w.sub.upper := by
      unfold Interval.Bounds.width; ring1
    rw [hsum] at h1
    have h2 : w.sub.lower + delta ≤ I₀.upper := h1.trans hwSub.2
    have h3 := Arithmetic.add_le_add_right_direct h2 (-delta)
    have hl : w.sub.lower + delta + -delta = w.sub.lower := by ring1
    have hr : I₀.upper + -delta = I₀.upper - delta := by ring1
    rw [hl, hr] at h3
    exact h3
  have hhigh_ge : I₀.lower + delta ≤ w.sub.upper := by
    have h1 : I₀.lower + delta ≤ w.sub.lower + w.sub.width :=
      Arithmetic.add_le_add_direct hwSub.1 hwidth_ge_delta
    have hsum : w.sub.lower + w.sub.width = w.sub.upper := by
      unfold Interval.Bounds.width; ring1
    rw [hsum] at h1
    exact h1
  refine ⟨w.sub, w.interior, .down ?_ ?_, w.mapsInto⟩
  · rw [eval_returnPoly]
    exact Arithmetic.sub_nonneg_direct (hlow_le.trans w.cover.2)
  · rw [eval_returnPoly]
    have hle : Pn.eval w.sub.upper ≤ w.sub.upper := w.cover.1.trans hhigh_ge
    have h := Arithmetic.add_le_add_right_direct hle (-w.sub.upper)
    have hl : Pn.eval w.sub.upper + -w.sub.upper = Pn.eval w.sub.upper - w.sub.upper := by ring1
    have hr : w.sub.upper + -w.sub.upper = 0 := by ring1
    rw [hl, hr] at h
    exact h

set_option genInjectivity false in
/-- Positive clearance preventing an endpoint `e` of `I₀` from trapping an increasing
covering cycle `chain`: either `P^[n](e) ≠ e` directly, or some intermediate iterate
`P^[s](e)` (`s ≤ n`) lies strictly outside `chain.region s`. -/
inductive EndpointClearance {P : CoordinatePolynomial} {n : Nat} {I₀ : Interval.Bounds}
    (chain : CoverChain P n I₀ I₀ .inc) (e : Rational) where
  /-- The endpoint is not fixed by `P^[n]`. -/
  | notFixed (hne : (iterPoly P n).eval e ≠ e)
  /-- Some step `s ≤ n` maps `e` strictly below `(chain.region s).lower`. -/
  | escapesBelow (s : Nat) (hs : s ≤ n) (hlt : (iterPoly P s).eval e < (chain.region s).lower)
  /-- Some step `s ≤ n` maps `e` strictly above `(chain.region s).upper`. -/
  | escapesAbove (s : Nat) (hs : s ≤ n) (hgt : (chain.region s).upper < (iterPoly P s).eval e)

constructive_injectivity EndpointClearance

/-- Algebraic midpoint identity `(e - p) / 2 + p = e - (e - p) / 2`. -/
private theorem midpoint_sub_eq (e p : Rational) :
    (e - p) / 2 + p = e - (e - p) / 2 := by
  simp only [ExplicitField.div_eq_mul_inv]
  have h2 : (2 : Rational)⁻¹ + (2 : Rational)⁻¹ = 1 := by decide
  calc
    (e - p) * (2 : Rational)⁻¹ + p
        = e - (e - p) * (2 : Rational)⁻¹ + (e - p) * ((2 : Rational)⁻¹ + (2 : Rational)⁻¹) - (e - p) := by ring1
    _ = e - (e - p) * (2 : Rational)⁻¹ + (e - p) * 1 - (e - p) := by rw [h2]
    _ = e - (e - p) * (2 : Rational)⁻¹ := by ring1

/-- Algebraic midpoint identity `e + (p - e) / 2 = -((p - e) / 2) + p`. -/
private theorem midpoint_add_eq (e p : Rational) :
    e + (p - e) / 2 = -((p - e) / 2) + p := by
  simp only [ExplicitField.div_eq_mul_inv]
  have h2 : (2 : Rational)⁻¹ + (2 : Rational)⁻¹ = 1 := by decide
  calc
    e + (p - e) * (2 : Rational)⁻¹
        = -((p - e) * (2 : Rational)⁻¹) + e + (p - e) * ((2 : Rational)⁻¹ + (2 : Rational)⁻¹) := by ring1
    _ = -((p - e) * (2 : Rational)⁻¹) + e + (p - e) * 1 := by rw [h2]
    _ = -((p - e) * (2 : Rational)⁻¹) + p := by ring1

/-- Positive distance floor `δ > 0` enforced by an `EndpointClearance` for any `y ∈ I₀`
satisfying the chain's itinerary. -/
private def clearanceMargin {P : CoordinatePolynomial} {n : Nat} {I₀ : Interval.Bounds}
    (hI0 : 0 < I₀.width) (chain : CoverChain P n I₀ I₀ .inc)
    (e : Rational) (he : I₀.Contains e) (clr : EndpointClearance chain e) :
    { delta : Rational //
        0 < delta ∧
        ∀ y : Rational, I₀.Contains y →
          (∀ s : Nat, s ≤ n →
            (chain.region s).lower < (iterPoly P s).eval y ∧
              (iterPoly P s).eval y < (chain.region s).upper) →
          (e = I₀.lower → (iterPoly P n).eval y ≤ I₀.lower + delta → (iterPoly P n).eval y ≤ y) ∧
          (e = I₀.upper → I₀.upper - delta ≤ (iterPoly P n).eval y → y ≤ (iterPoly P n).eval y) } :=
  match clr with
  | .notFixed hne => by
      let Pn := iterPoly P n
      let Ln := denseEvalSqLipschitzBound Pn I₀
      have hLn : 0 ≤ Ln := (denseHornerSqBounds_nonneg Pn I₀).2
      let gap := if e < Pn.eval e then Pn.eval e - e else e - Pn.eval e
      have hgap : 0 < gap := by
        dsimp only [gap]
        by_cases hlt : e < Pn.eval e
        · rw [ite_eq_left hlt]; exact (Basic.lt_iff_zero_lt_sub _ _).mp hlt
        · rw [ite_eq_right hlt]
          have hgt : Pn.eval e < e :=
            ⟨le_of_not_gt hlt, fun h => hne (Basic.le_antisymm _ _ (le_of_not_gt hlt) h)⟩
          exact (Basic.lt_iff_zero_lt_sub _ _).mp hgt
      have hhalf : 0 < gap / 2 := Field.div_pos_direct hgap (by decide)
      let m := smallMargin Ln I₀.width (gap / 2) (gap / 2) hI0 hhalf hhalf
      let delta := m.1
      refine ⟨delta, m.2.1, ?_⟩
      intro y hy _
      have near_eval : ∀ (hdist : (y - e) ^ 2 ≤ delta ^ 2),
          Pn.eval y - Pn.eval e < gap / 2 ∧ -(gap / 2) < Pn.eval y - Pn.eval e := by
        intro hdist
        have hlip := eval_sub_sq_le Pn I₀ hy he
        exact abs_lt_of_sq_lt_sq hhalf
          (lt_of_le_of_lt (hlip.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct hdist hLn))
            m.2.2.2.2.2)
      constructor
      · intro heqL hPy_le
        by_cases hy_ge : I₀.lower + delta ≤ y
        · exact hPy_le.trans hy_ge
        · have hy_lt : y < I₀.lower + delta := lt_of_not_ge hy_ge
          have hye_nonneg : 0 ≤ y - e := by rw [heqL]; exact Arithmetic.sub_nonneg_direct hy.1
          have hye_lt : y - e < delta := by
            rw [heqL]
            have h := Arithmetic.add_lt_add_right_direct hy_lt (-I₀.lower)
            have hl : y + -I₀.lower = y - I₀.lower := by ring1
            have hr : I₀.lower + delta + -I₀.lower = delta := by ring1
            rw [hl, hr] at h; exact h
          have hsq : (y - e) ^ 2 ≤ delta ^ 2 := by
            have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct hye_lt.le hye_nonneg
            have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct hye_lt.le m.2.1.le
            have s1 : (y - e) ^ 2 = (y - e) * (y - e) := by ring1
            have s2 : delta ^ 2 = delta * delta := by ring1
            rw [s1, s2]; exact h1.trans h2
          have hnd := near_eval hsq
          by_cases hlt : e < Pn.eval e
          · exfalso
            have hgapEq : gap = Pn.eval e - e := by dsimp only [gap]; rw [ite_eq_left hlt]
            have h1 : -(gap / 2) < Pn.eval y - Pn.eval e := hnd.2
            have h2 := Arithmetic.add_lt_add_right_direct h1 (Pn.eval e)
            have hr : Pn.eval y - Pn.eval e + Pn.eval e = Pn.eval y := by ring1
            rw [hr] at h2
            have hleft : e + gap / 2 = -(gap / 2) + Pn.eval e := by
              rw [hgapEq]; exact midpoint_add_eq e (Pn.eval e)
            rw [← hleft] at h2
            have h3 : I₀.lower + delta < e + gap / 2 := by
              rw [heqL]; exact Arithmetic.add_lt_add_left_direct m.2.2.2.2.1 I₀.lower
            exact lt_irrefl (Pn.eval y) (lt_of_le_of_lt hPy_le (h3.trans h2))
          · have hgapEq : gap = e - Pn.eval e := by dsimp only [gap]; rw [ite_eq_right hlt]
            have h1 : Pn.eval y - Pn.eval e < gap / 2 := hnd.1
            have h2 := Arithmetic.add_lt_add_right_direct h1 (Pn.eval e)
            have hl : Pn.eval y - Pn.eval e + Pn.eval e = Pn.eval y := by ring1
            rw [hl] at h2
            have hright : gap / 2 + Pn.eval e = e - gap / 2 := by
              rw [hgapEq]; exact midpoint_sub_eq e (Pn.eval e)
            rw [hright] at h2
            have h3 : e - gap / 2 < e := by
              apply (Basic.lt_iff_zero_lt_sub _ _).mpr
              have heq : e - (e - gap / 2) = gap / 2 := by ring1
              rw [heq]; exact hhalf
            have h4 : Pn.eval y < y := lt_of_lt_of_le (h2.trans h3) (by rw [heqL]; exact hy.1)
            exact h4.le
      · intro heqU hPy_ge
        by_cases hy_le : y ≤ I₀.upper - delta
        · exact hy_le.trans hPy_ge
        · have hy_gt : I₀.upper - delta < y := lt_of_not_ge hy_le
          have hey_nonneg : 0 ≤ e - y := by rw [heqU]; exact Arithmetic.sub_nonneg_direct hy.2
          have hey_lt : e - y < delta := by
            rw [heqU]
            have h := Arithmetic.add_lt_add_right_direct hy_gt (delta - y)
            have hl : I₀.upper - delta + (delta - y) = I₀.upper - y := by ring1
            have hr : y + (delta - y) = delta := by ring1
            rw [hl, hr] at h; exact h
          have hsq : (y - e) ^ 2 ≤ delta ^ 2 := by
            have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct hey_lt.le hey_nonneg
            have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct hey_lt.le m.2.1.le
            have s1 : (y - e) ^ 2 = (e - y) * (e - y) := by ring1
            have s2 : delta ^ 2 = delta * delta := by ring1
            rw [s1, s2]; exact h1.trans h2
          have hnd := near_eval hsq
          by_cases hlt : e < Pn.eval e
          · have hgapEq : gap = Pn.eval e - e := by dsimp only [gap]; rw [ite_eq_left hlt]
            have h1 : -(gap / 2) < Pn.eval y - Pn.eval e := hnd.2
            have h2 := Arithmetic.add_lt_add_right_direct h1 (Pn.eval e)
            have hr : Pn.eval y - Pn.eval e + Pn.eval e = Pn.eval y := by ring1
            rw [hr] at h2
            have hleft : e + gap / 2 = -(gap / 2) + Pn.eval e := by
              rw [hgapEq]; exact midpoint_add_eq e (Pn.eval e)
            rw [← hleft] at h2
            have hye : y ≤ e := by rw [heqU]; exact hy.2
            have he_lt : e < e + gap / 2 := by
              have h := Arithmetic.add_lt_add_left_direct hhalf e
              simpa only [add_zero] using h
            exact (lt_of_le_of_lt hye he_lt |>.trans h2).le
          · exfalso
            have hgapEq : gap = e - Pn.eval e := by dsimp only [gap]; rw [ite_eq_right hlt]
            have h1 : Pn.eval y - Pn.eval e < gap / 2 := hnd.1
            have h2 := Arithmetic.add_lt_add_right_direct h1 (Pn.eval e)
            have hl : Pn.eval y - Pn.eval e + Pn.eval e = Pn.eval y := by ring1
            rw [hl] at h2
            have hright : gap / 2 + Pn.eval e = e - gap / 2 := by
              rw [hgapEq]; exact midpoint_sub_eq e (Pn.eval e)
            rw [hright] at h2
            have h3 : e - gap / 2 < I₀.upper - delta := by
              rw [heqU]
              apply (Basic.lt_iff_zero_lt_sub _ _).mpr
              have heq : (I₀.upper - delta) - (I₀.upper - gap / 2) = gap / 2 - delta := by ring1
              rw [heq]
              exact (Basic.lt_iff_zero_lt_sub _ _).mp m.2.2.2.2.1
            exact lt_irrefl (Pn.eval y) (lt_of_lt_of_le (h2.trans h3) hPy_ge)
  | .escapesBelow s hs hlt => by
      let Ps := iterPoly P s
      let Ls := denseEvalSqLipschitzBound Ps I₀
      have hLs : 0 ≤ Ls := (denseHornerSqBounds_nonneg Ps I₀).2
      let gap := (chain.region s).lower - Ps.eval e
      have hgap : 0 < gap := (Basic.lt_iff_zero_lt_sub _ _).mp hlt
      let m := smallMargin Ls I₀.width gap I₀.width hI0 hgap hI0
      let delta := m.1
      refine ⟨delta, m.2.1, ?_⟩
      intro y hy hmaps
      have hPsi := (hmaps s hs).1
      have hdiff_gt : gap < Ps.eval y - Ps.eval e := by
        have h := Arithmetic.add_lt_add_right_direct hPsi (-Ps.eval e)
        have hl : (chain.region s).lower + -Ps.eval e = gap := by dsimp only [gap]; ring1
        have hr : Ps.eval y + -Ps.eval e = Ps.eval y - Ps.eval e := by ring1
        rw [hl, hr] at h; exact h
      have hnot_near : ¬ (y - e) ^ 2 ≤ delta ^ 2 := by
        intro hsq
        have hlip := eval_sub_sq_le Ps I₀ hy he
        have hbd := abs_lt_of_sq_lt_sq hgap
          (lt_of_le_of_lt (hlip.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct hsq hLs))
            m.2.2.2.2.2)
        exact lt_irrefl gap (hdiff_gt.trans hbd.1)
      constructor
      · intro heqL hPy_le
        by_cases hy_ge : I₀.lower + delta ≤ y
        · exact hPy_le.trans hy_ge
        · exfalso
          have hy_lt : y < I₀.lower + delta := lt_of_not_ge hy_ge
          have hye_nonneg : 0 ≤ y - e := by rw [heqL]; exact Arithmetic.sub_nonneg_direct hy.1
          have hye_lt : y - e < delta := by
            rw [heqL]
            have h := Arithmetic.add_lt_add_right_direct hy_lt (-I₀.lower)
            have hl : y + -I₀.lower = y - I₀.lower := by ring1
            have hr : I₀.lower + delta + -I₀.lower = delta := by ring1
            rw [hl, hr] at h; exact h
          apply hnot_near
          have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct hye_lt.le hye_nonneg
          have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct hye_lt.le m.2.1.le
          have s1 : (y - e) ^ 2 = (y - e) * (y - e) := by ring1
          have s2 : delta ^ 2 = delta * delta := by ring1
          rw [s1, s2]; exact h1.trans h2
      · intro heqU hPy_ge
        by_cases hy_le : y ≤ I₀.upper - delta
        · exact hy_le.trans hPy_ge
        · exfalso
          have hy_gt : I₀.upper - delta < y := lt_of_not_ge hy_le
          have hey_nonneg : 0 ≤ e - y := by rw [heqU]; exact Arithmetic.sub_nonneg_direct hy.2
          have hey_lt : e - y < delta := by
            rw [heqU]
            have h := Arithmetic.add_lt_add_right_direct hy_gt (delta - y)
            have hl : I₀.upper - delta + (delta - y) = I₀.upper - y := by ring1
            have hr : y + (delta - y) = delta := by ring1
            rw [hl, hr] at h; exact h
          apply hnot_near
          have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct hey_lt.le hey_nonneg
          have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct hey_lt.le m.2.1.le
          have s1 : (y - e) ^ 2 = (e - y) * (e - y) := by ring1
          have s2 : delta ^ 2 = delta * delta := by ring1
          rw [s1, s2]; exact h1.trans h2
  | .escapesAbove s hs hgt => by
      let Ps := iterPoly P s
      let Ls := denseEvalSqLipschitzBound Ps I₀
      have hLs : 0 ≤ Ls := (denseHornerSqBounds_nonneg Ps I₀).2
      let gap := Ps.eval e - (chain.region s).upper
      have hgap : 0 < gap := (Basic.lt_iff_zero_lt_sub _ _).mp hgt
      let m := smallMargin Ls I₀.width gap I₀.width hI0 hgap hI0
      let delta := m.1
      refine ⟨delta, m.2.1, ?_⟩
      intro y hy hmaps
      have hPsi := (hmaps s hs).2
      have hdiff_gt : gap < Ps.eval e - Ps.eval y := by
        have h := Arithmetic.add_lt_add_left_direct (Arithmetic.neg_lt_neg_direct hPsi) (Ps.eval e)
        have hl : Ps.eval e + -(chain.region s).upper = gap := by dsimp only [gap]; ring1
        have hr : Ps.eval e + -Ps.eval y = Ps.eval e - Ps.eval y := by ring1
        rw [hl, hr] at h; exact h
      have hnot_near : ¬ (y - e) ^ 2 ≤ delta ^ 2 := by
        intro hsq
        have hlip := eval_sub_sq_le Ps I₀ he hy
        have hsq' : (e - y) ^ 2 ≤ delta ^ 2 := by
          have heq : (e - y) ^ 2 = (y - e) ^ 2 := by ring1
          rw [heq]; exact hsq
        have hbd := abs_lt_of_sq_lt_sq hgap
          (lt_of_le_of_lt (hlip.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct hsq' hLs))
            m.2.2.2.2.2)
        exact lt_irrefl gap (hdiff_gt.trans hbd.1)
      constructor
      · intro heqL hPy_le
        by_cases hy_ge : I₀.lower + delta ≤ y
        · exact hPy_le.trans hy_ge
        · exfalso
          have hy_lt : y < I₀.lower + delta := lt_of_not_ge hy_ge
          have hye_nonneg : 0 ≤ y - e := by rw [heqL]; exact Arithmetic.sub_nonneg_direct hy.1
          have hye_lt : y - e < delta := by
            rw [heqL]
            have h := Arithmetic.add_lt_add_right_direct hy_lt (-I₀.lower)
            have hl : y + -I₀.lower = y - I₀.lower := by ring1
            have hr : I₀.lower + delta + -I₀.lower = delta := by ring1
            rw [hl, hr] at h; exact h
          apply hnot_near
          have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct hye_lt.le hye_nonneg
          have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct hye_lt.le m.2.1.le
          have s1 : (y - e) ^ 2 = (y - e) * (y - e) := by ring1
          have s2 : delta ^ 2 = delta * delta := by ring1
          rw [s1, s2]; exact h1.trans h2
      · intro heqU hPy_ge
        by_cases hy_le : y ≤ I₀.upper - delta
        · exact hy_le.trans hPy_ge
        · exfalso
          have hy_gt : I₀.upper - delta < y := lt_of_not_ge hy_le
          have hey_nonneg : 0 ≤ e - y := by rw [heqU]; exact Arithmetic.sub_nonneg_direct hy.2
          have hey_lt : e - y < delta := by
            rw [heqU]
            have h := Arithmetic.add_lt_add_right_direct hy_gt (delta - y)
            have hl : I₀.upper - delta + (delta - y) = I₀.upper - y := by ring1
            have hr : y + (delta - y) = delta := by ring1
            rw [hl, hr] at h; exact h
          apply hnot_near
          have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct hey_lt.le hey_nonneg
          have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct hey_lt.le m.2.1.le
          have s1 : (y - e) ^ 2 = (e - y) * (e - y) := by ring1
          have s2 : delta ^ 2 = delta * delta := by ring1
          rw [s1, s2]; exact h1.trans h2

/-- Close an increasing covering cycle `I₀ → … → I₀` given positive endpoint clearances
for both `I₀.lower` and `I₀.upper`. -/
def closeCycleInc {P : CoordinatePolynomial} {n : Nat} {I₀ : Interval.Bounds}
    (hI0 : 0 < I₀.width) (chain : CoverChain P n I₀ I₀ .inc)
    (clrL : EndpointClearance chain I₀.lower)
    (clrU : EndpointClearance chain I₀.upper) :
    ClosedCycle chain := by
  let mL := clearanceMargin hI0 chain I₀.lower ⟨le_rfl, I₀.valid⟩ clrL
  let mU := clearanceMargin hI0 chain I₀.upper ⟨I₀.valid, le_rfl⟩ clrU
  let d4 := I₀.width / 4
  have hd4 : 0 < d4 := Field.div_pos_direct hI0 (by decide)
  let delta := min d4 (min mL.1 mU.1)
  have hdelta_pos : 0 < delta := Basic.lt_min hd4 (Basic.lt_min mL.2.1 mU.2.1)
  have hdelta_le_d4 : delta ≤ d4 := Basic.min_le_left _ _
  have hdelta_le_L : delta ≤ mL.1 := (Basic.min_le_right _ _).trans (Basic.min_le_left _ _)
  have hdelta_le_U : delta ≤ mU.1 := (Basic.min_le_right _ _).trans (Basic.min_le_right _ _)
  have h2delta : delta + delta < I₀.width := by
    have hle : delta + delta ≤ d4 + d4 := Arithmetic.add_le_add_direct hdelta_le_d4 hdelta_le_d4
    have heq : d4 + d4 = I₀.width / 2 := by
      dsimp only [d4]
      simp only [ExplicitField.div_eq_mul_inv]
      have hinv : (4 : Rational)⁻¹ + (4 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide
      calc
        I₀.width * (4 : Rational)⁻¹ + I₀.width * (4 : Rational)⁻¹
            = I₀.width * ((4 : Rational)⁻¹ + (4 : Rational)⁻¹) := by ring1
        _ = I₀.width * (2 : Rational)⁻¹ := by rw [hinv]
    rw [heq] at hle
    exact lt_of_le_of_lt hle (Field.half_lt_self hI0)
  let K := shrinkInterval I₀ delta hdelta_pos h2delta
  have hK : InteriorSub I₀ K := shrinkInterval_interior I₀ delta hdelta_pos h2delta
  let w := pullbackWalk chain K hK
  have hl_in : I₀.Contains w.sub.lower :=
    ⟨w.interior.1.le, (w.interior.2.1.trans w.interior.2.2).le⟩
  have hu_in : I₀.Contains w.sub.upper :=
    ⟨(w.interior.1.trans w.interior.2.1).le, w.interior.2.2.le⟩
  have hleft_le : (iterPoly P n).eval w.sub.lower ≤ w.sub.lower :=
    (mL.2.2 w.sub.lower hl_in (w.mapsInto w.sub.lower ⟨le_rfl, w.sub.valid⟩)).1 rfl
      (w.cover.1.trans (Arithmetic.add_le_add_direct le_rfl hdelta_le_L))
  have hright_ge : w.sub.upper ≤ (iterPoly P n).eval w.sub.upper :=
    (mU.2.2 w.sub.upper hu_in (w.mapsInto w.sub.upper ⟨w.sub.valid, le_rfl⟩)).2 rfl
      ((Arithmetic.add_le_add_direct le_rfl (Arithmetic.neg_le_neg_direct hdelta_le_U)).trans
        w.cover.2)
  refine ⟨w.sub, w.interior, .up ?_ ?_, w.mapsInto⟩
  · rw [eval_returnPoly]
    have h := Arithmetic.add_le_add_right_direct hleft_le (-w.sub.lower)
    have hl : (iterPoly P n).eval w.sub.lower + -w.sub.lower =
        (iterPoly P n).eval w.sub.lower - w.sub.lower := by ring1
    have hr : w.sub.lower + -w.sub.lower = 0 := by ring1
    rw [hl, hr] at h
    exact h
  · rw [eval_returnPoly]
    exact Arithmetic.sub_nonneg_direct hright_ge

/-! ### Purely rational Markov covering graphs -/

set_option genInjectivity false in
/-- A finite purely rational Markov covering graph for `P ∈ ℚ[X]` on `m` proper rational regions. -/
structure RatMarkovGraph (P : CoordinatePolynomial) (m : Nat) where
  /-- The `m` rational intervals (vertices of the covering graph). -/
  regions : Fin m → Interval.Bounds
  /-- Every region has strictly positive width. -/
  regionPos : ∀ i : Fin m, 0 < (regions i).width
  /-- Oriented covering edge table (`some o` certifies `RatCover P o (regions i) (regions j)`). -/
  edge : Fin m → Fin m → Option Orientation
  /-- Soundness of every covering edge. -/
  edgeSound : ∀ {i j : Fin m} {o : Orientation},
    edge i j = some o → RatCover P o (regions i) (regions j)

constructive_injectivity RatMarkovGraph

namespace RatMarkovGraph

/-- The terminal vertex of a non-empty walk starting at `v` followed by `rest`. -/
@[expose] def walkEnd {m : Nat} (v : Fin m) : List (Fin m) → Fin m
  | [] => v
  | w :: ws => walkEnd w ws

/-- Predicate certifying every adjacent step in `u :: v :: rest` is a covering edge of `G`. -/
@[expose] def ValidWalk {P : CoordinatePolynomial} {m : Nat} (G : RatMarkovGraph P m) :
    Fin m → Fin m → List (Fin m) → Prop
  | u, v, [] => (G.edge u v).isSome = true
  | u, v, w :: ws => (G.edge u v).isSome = true ∧ ValidWalk G v w ws

/-- Convert any valid finite walk `u → v → rest` in `G` into a certified `CoverChain`. -/
def buildChain {P : CoordinatePolynomial} {m : Nat} (G : RatMarkovGraph P m) :
    (u v : Fin m) → (rest : List (Fin m)) → ValidWalk G u v rest →
    Sigma (fun o : Orientation =>
      CoverChain P (rest.length + 1) (G.regions u) (G.regions (walkEnd v rest)) o)
  | u, v, [], hstep =>
      match he : G.edge u v with
      | some o => ⟨o, .single (G.regionPos u) (G.edgeSound he)⟩
      | none => by
          change (G.edge u v).isSome = true at hstep
          rw [he] at hstep
          cases hstep
  | u, v, w :: ws, hvalid =>
      match he : G.edge u v with
      | some o1 =>
          let tail := buildChain G v w ws hvalid.2
          ⟨o1.mul tail.1, .cons (G.regionPos u) (G.edgeSound he) tail.2⟩
      | none => by have h1 := hvalid.1; rw [he] at h1; cases h1

/-- Check whether two regions of `G` have disjoint open interiors (`upper ≤ lower` or vice versa). -/
@[expose] def interiorDisjoint {P : CoordinatePolynomial} {m : Nat}
    (G : RatMarkovGraph P m) (i j : Fin m) : Prop :=
  (G.regions i).upper ≤ (G.regions j).lower ∨ (G.regions j).upper ≤ (G.regions i).lower

end RatMarkovGraph

end Purelib.Dynamics.Rational.OrbitBracket

end
