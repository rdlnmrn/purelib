module

public import Purelib.Data.Rat.Interval.Basic
public import Purelib.Data.Rat.Interval.Width
public import Purelib.Dynamics.Rational.BracketCycle
public import Purelib.Dynamics.Rational.Covering
public import Purelib.Dynamics.Rational.OrbitBracket
public import Purelib.Polynomial.Dense.Derivative
public import Purelib.Polynomial.Dense.Rational.Basic
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic
public import Purelib.Polynomial.Dense.Rational.Enclosure.Basic
import Purelib.Algebra.NatCast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Rounding.Floor
import Purelib.Data.Rat.Sign.Basic
import Purelib.Data.Rat.Sign.Jump
import Purelib.Polynomial.Clearance.Pair.Basic
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Rational.CauchyIndex.HalfPlane
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Purely rational hyperbolic stability, Sturm uniqueness, and persistence

Certifies attracting (`|(P^[n])'| ≤ 1 - γ`) and repelling (`|(P^[n])'| ≥ 1 + γ`)
periodic-orbit brackets purely via rational polynomial enclosures of formal
derivatives `(P^[n])' ∈ ℚ[X]`. Proves strict monotonicity on the bracket via an
elementary rational Horner Taylor remainder bound, derives both rational-root
uniqueness and exact doubled Sturm Cauchy index `Sturm.cauchyIndex2 = 2` (unique
root in `I₀` purely in `ℚ[X]`), and proves rational persistence of hyperbolic
periodic brackets under explicit rational polynomial perturbations without any
real completions or Gaussian approximations.
-/

public section

namespace Purelib.Dynamics.Rational.Stability

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Dynamics.Rational.BracketCycle
  (absDiff absDiff_comm absDiff_nonneg absDiff_triangle sub_le_absDiff)
open Purelib.Dynamics.Rational.Covering
open Purelib.Dynamics.Rational.OrbitBracket
  (RatPeriodicBracket SignChange returnPoly eval_returnPoly)
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Derivative (derivative derivativeStep derivativeState)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic
open Purelib.Polynomial.Dense.Rational.CauchyIndex.HalfPlane
  (formula_of_positive_real formula_of_negative_real)
open Purelib.Polynomial.Dense.Rational.Enclosure.Basic (evaluate evaluate_contains)

/-! ### Basic derivative and absolute-value helpers -/

/-- Rational absolute value `|x| = absDiff x 0`. -/
@[expose] def ratAbs (x : Rational) : Rational :=
  absDiff x 0

private theorem ratAbs_nonneg (x : Rational) : 0 ≤ ratAbs x :=
  absDiff_nonneg x 0

private theorem neg_nonneg_of_nonpos {x : Rational} (hx : x ≤ 0) : 0 ≤ -x := by
  have h := Arithmetic.neg_le_neg_direct hx
  have hl : -(0 : Rational) = 0 := by ring1
  rw [hl] at h; exact h

private theorem neg_pos_of_neg {x : Rational} (hx : x < 0) : 0 < -x := by
  have h := Arithmetic.neg_lt_neg_direct hx
  have hl : -(0 : Rational) = 0 := by ring1
  rw [hl] at h; exact h

private theorem add_nonneg_rat {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := Arithmetic.add_le_add_direct ha hb
  have hl : (0 : Rational) + 0 = 0 := by ring1
  rw [hl] at h; exact h

private theorem ratAbs_eq_of_nonneg {x : Rational} (hx : 0 ≤ x) : ratAbs x = x := by
  unfold ratAbs absDiff
  by_cases h : x ≤ 0
  · rw [ite_eq_left h]
    have h0 : x = 0 := Basic.le_antisymm x 0 h hx
    rw [h0]; ring1
  · rw [ite_eq_right h]; ring1

private theorem ratAbs_eq_of_nonpos {x : Rational} (hx : x ≤ 0) : ratAbs x = -x := by
  unfold ratAbs absDiff
  rw [ite_eq_left hx]; ring1

private theorem neg_ratAbs_le (x : Rational) : -ratAbs x ≤ x := by
  unfold ratAbs absDiff
  by_cases h : x ≤ 0
  · rw [ite_eq_left h]
    have heq : -(0 - x) = x := by ring1
    rw [heq]
  · rw [ite_eq_right h]
    have hx : 0 ≤ x := (lt_of_not_ge h).le
    have hneg : -x ≤ 0 := by
      have ha := Arithmetic.add_le_add_right_direct hx (-x)
      have hl : 0 + -x = -x := by ring1
      have hr : x + -x = 0 := by ring1
      rw [hl, hr] at ha; exact ha
    have heq : -(x - 0) = -x := by ring1
    rw [heq]; exact hneg.trans hx

private theorem le_ratAbs (x : Rational) : x ≤ ratAbs x := by
  have h := sub_le_absDiff x 0
  have heq : x - 0 = x := by ring1
  rw [heq] at h; exact h

private theorem ratAbs_sub_eq_absDiff (x y : Rational) : ratAbs (x - y) = absDiff x y := by
  unfold ratAbs absDiff
  by_cases h : x ≤ y
  · have h0 : x - y ≤ 0 := by
      have ha := Arithmetic.add_le_add_right_direct h (-y)
      have hl : x + -y = x - y := by ring1
      have hr : y + -y = 0 := by ring1
      rw [hl, hr] at ha; exact ha
    rw [ite_eq_left h, ite_eq_left h0]; ring1
  · have h0 : ¬ (x - y ≤ 0) := fun hle => by
      have ha := Arithmetic.add_le_add_right_direct hle y
      have hl : x - y + y = x := by ring1
      have hr : 0 + y = y := by ring1
      rw [hl, hr] at ha; exact h ha
    rw [ite_eq_right h, ite_eq_right h0]; ring1

private theorem ratAbs_add_le (x y : Rational) : ratAbs (x + y) ≤ ratAbs x + ratAbs y := by
  unfold ratAbs absDiff
  by_cases h : x + y ≤ 0
  · rw [ite_eq_left h]
    have h1 : -x ≤ ratAbs x := by
      have ha := Arithmetic.neg_le_neg_direct (neg_ratAbs_le x)
      have hl : -(-ratAbs x) = ratAbs x := by ring1
      rw [hl] at ha; exact ha
    have h2 : -y ≤ ratAbs y := by
      have ha := Arithmetic.neg_le_neg_direct (neg_ratAbs_le y)
      have hl : -(-ratAbs y) = ratAbs y := by ring1
      rw [hl] at ha; exact ha
    have hs := Arithmetic.add_le_add_direct h1 h2
    have hl : 0 - (x + y) = -x + -y := by ring1
    rw [hl]; exact hs
  · rw [ite_eq_right h]
    have hs := Arithmetic.add_le_add_direct (le_ratAbs x) (le_ratAbs y)
    have hl : x + y - 0 = x + y := by ring1
    rw [hl]; exact hs

private theorem ratAbs_mul (x y : Rational) : ratAbs (x * y) = ratAbs x * ratAbs y := by
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · rw [ratAbs_eq_of_nonneg hx, ratAbs_eq_of_nonneg hy,
          ratAbs_eq_of_nonneg (Arithmetic.mul_nonneg_direct hx hy)]
    · have hyn : y ≤ 0 := (lt_of_not_ge hy).le
      have hmn : x * y ≤ 0 := by
        have h1 := Arithmetic.mul_nonneg_direct hx (neg_nonneg_of_nonpos hyn)
        have ha := Arithmetic.add_le_add_right_direct h1 (x * y)
        have hl : 0 + x * y = x * y := by ring1
        have hr : x * -y + x * y = 0 := by ring1
        rw [hl, hr] at ha; exact ha
      rw [ratAbs_eq_of_nonneg hx, ratAbs_eq_of_nonpos hyn, ratAbs_eq_of_nonpos hmn]; ring1
  · have hxn : x ≤ 0 := (lt_of_not_ge hx).le
    by_cases hy : 0 ≤ y
    · have hmn : x * y ≤ 0 := by
        have h1 := Arithmetic.mul_nonneg_direct (neg_nonneg_of_nonpos hxn) hy
        have ha := Arithmetic.add_le_add_right_direct h1 (x * y)
        have hl : 0 + x * y = x * y := by ring1
        have hr : -x * y + x * y = 0 := by ring1
        rw [hl, hr] at ha; exact ha
      rw [ratAbs_eq_of_nonpos hxn, ratAbs_eq_of_nonneg hy, ratAbs_eq_of_nonpos hmn]; ring1
    · have hyn : y ≤ 0 := (lt_of_not_ge hy).le
      have hmp : 0 ≤ x * y := by
        have h1 := Arithmetic.mul_nonneg_direct
          (neg_nonneg_of_nonpos hxn) (neg_nonneg_of_nonpos hyn)
        have hr : -x * -y = x * y := by ring1
        rw [hr] at h1; exact h1
      rw [ratAbs_eq_of_nonpos hxn, ratAbs_eq_of_nonpos hyn, ratAbs_eq_of_nonneg hmp]; ring1

private theorem ratAbs_le_of_contains {I : Interval.Bounds} {x : Rational} (hx : I.Contains x) :
    ratAbs x ≤ max (ratAbs I.lower) (ratAbs I.upper) := by
  by_cases h : 0 ≤ x
  · rw [ratAbs_eq_of_nonneg h]
    exact (hx.2.trans (le_ratAbs I.upper)).trans (Basic.le_max_right _ _)
  · have hxn : x ≤ 0 := (lt_of_not_ge h).le
    rw [ratAbs_eq_of_nonpos hxn]
    have h1 : -x ≤ -I.lower := Arithmetic.neg_le_neg_direct hx.1
    have h2 : -I.lower ≤ ratAbs I.lower := by
      have ha := Arithmetic.neg_le_neg_direct (neg_ratAbs_le I.lower)
      have hl : -(-ratAbs I.lower) = ratAbs I.lower := by ring1
      rw [hl] at ha; exact ha
    exact (h1.trans h2).trans (Basic.le_max_left _ _)

/-- Evaluation of the derivative of `polyX`: `(derivative polyX).eval x = 1`. -/
theorem eval_derivative_polyX (x : Rational) : (derivative polyX).eval x = 1 := by
  change (0 : Rational) * x + 1 = 1
  ring1

/-- Evaluation of the derivative of `returnPoly P n`:
`(derivative (returnPoly P n)).eval x = (derivative (iterPoly P n)).eval x - 1`. -/
theorem eval_derivative_returnPoly (P : CoordinatePolynomial) (n : Nat) (x : Rational) :
    (derivative (returnPoly P n)).eval x = (derivative (iterPoly P n)).eval x - 1 := by
  unfold returnPoly
  rw [Purelib.Polynomial.Dense.Derivative.eval_derivative_sub, eval_derivative_polyX]

/-! ### Elementary rational Horner quadratic Taylor bound and strict monotonicity -/

/-- State bounds `(V, L, M)` tracking value magnitude, Lipschitz constant, and quadratic
Taylor remainder constant along the Horner derivative fold over `[-B, B]`. -/
private def taylorBoundsStep (B : Rational) (st : Rational × Rational × Rational) (c : Rational) :
    Rational × Rational × Rational :=
  let (V, L, M) := st
  (V * B + ratAbs c, L * B + V, M * B + L)

private theorem taylorBounds_fold (B : Rational) (hBnn : 0 ≤ B) :
    ∀ (cs : List Rational) (p d : CoordinatePolynomial) (V L M : Rational),
      0 ≤ V → 0 ≤ L → 0 ≤ M →
      (∀ x : Rational, ratAbs x ≤ B → ratAbs (p.eval x) ≤ V) →
      (∀ x y : Rational, ratAbs x ≤ B → ratAbs y ≤ B →
        ratAbs (p.eval y - p.eval x) ≤ L * ratAbs (y - x)) →
      (∀ x y : Rational, ratAbs x ≤ B → ratAbs y ≤ B →
        ratAbs (p.eval y - p.eval x - (y - x) * d.eval x) ≤ M * (y - x) ^ 2) →
      let res := cs.foldl derivativeStep (p, d)
      let bnd := cs.foldl (taylorBoundsStep B) (V, L, M)
      0 ≤ bnd.2.2 ∧
      ∀ x y : Rational, ratAbs x ≤ B → ratAbs y ≤ B →
        ratAbs (res.1.eval y - res.1.eval x - (y - x) * res.2.eval x) ≤ bnd.2.2 * (y - x) ^ 2
  | [], _, _, _, _, _, _, _, hMnn, _, _, hM => ⟨hMnn, hM⟩
  | c :: rest, p, d, V, L, M, hVnn, hLnn, hMnn, hV, hL, hM => by
      dsimp only [List.foldl, derivativeStep, taylorBoundsStep]
      have hV'nn : 0 ≤ V * B + ratAbs c :=
        add_nonneg_rat (Arithmetic.mul_nonneg_direct hVnn hBnn) (ratAbs_nonneg c)
      have hL'nn : 0 ≤ L * B + V :=
        add_nonneg_rat (Arithmetic.mul_nonneg_direct hLnn hBnn) hVnn
      have hM'nn : 0 ≤ M * B + L :=
        add_nonneg_rat (Arithmetic.mul_nonneg_direct hMnn hBnn) hLnn
      have hEval1 : ∀ z : Rational,
          (DensePolynomial.shift 1 p + DensePolynomial.constant c).eval z = p.eval z * z + c :=
        fun z => by
          rw [DensePolynomial.eval_add, DensePolynomial.eval_shift, DensePolynomial.eval_constant]
          have h1 : z ^ 1 = z := by ring1
          rw [h1]
      have hEval2 : ∀ z : Rational,
          (DensePolynomial.shift 1 d + p).eval z = d.eval z * z + p.eval z :=
        fun z => by
          rw [DensePolynomial.eval_add, DensePolynomial.eval_shift]
          have h1 : z ^ 1 = z := by ring1
          rw [h1]
      have hV' : ∀ x : Rational, ratAbs x ≤ B →
          ratAbs ((DensePolynomial.shift 1 p + DensePolynomial.constant c).eval x) ≤ V * B + ratAbs c :=
        fun x hx => by
          rw [hEval1]
          have h1 := ratAbs_add_le (p.eval x * x) c
          rw [ratAbs_mul] at h1
          have h2 : ratAbs (p.eval x) * ratAbs x ≤ V * B :=
            (Arithmetic.mul_le_mul_of_nonneg_right_direct (hV x hx) (ratAbs_nonneg x)).trans
              (Arithmetic.mul_le_mul_of_nonneg_left_direct hx hVnn)
          exact h1.trans (Arithmetic.add_le_add_right_direct h2 (ratAbs c))
      have hL' : ∀ x y : Rational, ratAbs x ≤ B → ratAbs y ≤ B →
          ratAbs ((DensePolynomial.shift 1 p + DensePolynomial.constant c).eval y -
            (DensePolynomial.shift 1 p + DensePolynomial.constant c).eval x) ≤
            (L * B + V) * ratAbs (y - x) := fun x y hx hy => by
        rw [hEval1, hEval1]
        have hid : (p.eval y * y + c) - (p.eval x * x + c) =
            (p.eval y - p.eval x) * x + p.eval y * (y - x) := by ring1
        rw [hid]
        have h1 := ratAbs_add_le ((p.eval y - p.eval x) * x) (p.eval y * (y - x))
        rw [ratAbs_mul, ratAbs_mul] at h1
        have h2 : ratAbs (p.eval y - p.eval x) * ratAbs x ≤ L * B * ratAbs (y - x) := by
          have ha := Arithmetic.mul_le_mul_of_nonneg_right_direct (hL x y hx hy) (ratAbs_nonneg x)
          have hb := Arithmetic.mul_le_mul_of_nonneg_left_direct hx
            (Arithmetic.mul_nonneg_direct hLnn (ratAbs_nonneg (y - x)))
          have hr : L * ratAbs (y - x) * B = L * B * ratAbs (y - x) := by ring1
          rw [hr] at hb
          exact ha.trans hb
        have h3 : ratAbs (p.eval y) * ratAbs (y - x) ≤ V * ratAbs (y - x) :=
          Arithmetic.mul_le_mul_of_nonneg_right_direct (hV y hy) (ratAbs_nonneg (y - x))
        have hsum := h1.trans (Arithmetic.add_le_add_direct h2 h3)
        have hr : L * B * ratAbs (y - x) + V * ratAbs (y - x) = (L * B + V) * ratAbs (y - x) := by
          ring1
        rw [hr] at hsum; exact hsum
      have hM' : ∀ x y : Rational, ratAbs x ≤ B → ratAbs y ≤ B →
          ratAbs ((DensePolynomial.shift 1 p + DensePolynomial.constant c).eval y -
            (DensePolynomial.shift 1 p + DensePolynomial.constant c).eval x -
            (y - x) * (DensePolynomial.shift 1 d + p).eval x) ≤
            (M * B + L) * (y - x) ^ 2 := fun x y hx hy => by
        rw [hEval1, hEval1, hEval2]
        have hid : (p.eval y * y + c) - (p.eval x * x + c) - (y - x) * (d.eval x * x + p.eval x) =
            (p.eval y - p.eval x - (y - x) * d.eval x) * x + (p.eval y - p.eval x) * (y - x) := by
          ring1
        rw [hid]
        have h1 := ratAbs_add_le
          ((p.eval y - p.eval x - (y - x) * d.eval x) * x) ((p.eval y - p.eval x) * (y - x))
        rw [ratAbs_mul, ratAbs_mul] at h1
        have hsq : ratAbs (y - x) * ratAbs (y - x) = (y - x) ^ 2 := by
          rw [← ratAbs_mul, ratAbs_eq_of_nonneg]
          · ring1
          · have h2 : (y - x) * (y - x) = (y - x) ^ 2 := by ring1
            rw [h2]; exact Arithmetic.sq_nonneg_direct (y - x)
        have h2 : ratAbs (p.eval y - p.eval x - (y - x) * d.eval x) * ratAbs x ≤
            M * B * (y - x) ^ 2 := by
          have ha := Arithmetic.mul_le_mul_of_nonneg_right_direct (hM x y hx hy) (ratAbs_nonneg x)
          have hb := Arithmetic.mul_le_mul_of_nonneg_left_direct hx
            (Arithmetic.mul_nonneg_direct hMnn (Arithmetic.sq_nonneg_direct (y - x)))
          have hr : M * (y - x) ^ 2 * B = M * B * (y - x) ^ 2 := by ring1
          rw [hr] at hb
          exact ha.trans hb
        have h3 : ratAbs (p.eval y - p.eval x) * ratAbs (y - x) ≤ L * (y - x) ^ 2 := by
          have ha := Arithmetic.mul_le_mul_of_nonneg_right_direct (hL x y hx hy) (ratAbs_nonneg (y - x))
          have hr : L * ratAbs (y - x) * ratAbs (y - x) = L * (ratAbs (y - x) * ratAbs (y - x)) := by
            ring1
          rw [hr, hsq] at ha; exact ha
        have hsum := h1.trans (Arithmetic.add_le_add_direct h2 h3)
        have hr : M * B * (y - x) ^ 2 + L * (y - x) ^ 2 = (M * B + L) * (y - x) ^ 2 := by ring1
        rw [hr] at hsum; exact hsum
      exact taylorBounds_fold B hBnn rest _ _ _ _ _ hV'nn hL'nn hM'nn hV' hL' hM'

private theorem eval_derivativeState_fst (f : CoordinatePolynomial) (x : Rational) :
    (derivativeState f.coeffs).1.eval x = f.eval x := by
  have hfold : ∀ (cs : List Rational) (p d : CoordinatePolynomial),
      (cs.foldl derivativeStep (p, d)).1.eval x =
        cs.foldl (fun acc c => acc * x + c) (p.eval x) := by
    intro cs
    induction cs with
    | nil => intro p d; rfl
    | cons c rest ih =>
        intro p d
        dsimp only [List.foldl, derivativeStep]
        rw [ih]
        congr 1
        rw [DensePolynomial.eval_add, DensePolynomial.eval_shift, DensePolynomial.eval_constant]
        have h1 : x ^ 1 = x := by ring1
        rw [h1]
  unfold derivativeState
  rw [hfold, DensePolynomial.eval_zero]
  rfl

/-- Explicit rational quadratic Taylor remainder bound for any dense polynomial `f` on `I`. -/
theorem exists_quadratic_taylor_bound (f : CoordinatePolynomial) (I : Interval.Bounds) :
    ∃ M : Rational, 0 ≤ M ∧
      ∀ x y : Rational, I.Contains x → I.Contains y →
        ratAbs (f.eval y - f.eval x - (y - x) * (derivative f).eval x) ≤ M * (y - x) ^ 2 := by
  let B := max (ratAbs I.lower) (ratAbs I.upper)
  have hBnn : 0 ≤ B := (ratAbs_nonneg I.lower).trans (Basic.le_max_left _ _)
  have hfold := taylorBounds_fold B hBnn f.coeffs 0 0 0 0 0 le_rfl le_rfl le_rfl
    (fun x _ => by rw [DensePolynomial.eval_zero, ratAbs_eq_of_nonneg le_rfl])
    (fun x y _ _ => by
      rw [DensePolynomial.eval_zero, DensePolynomial.eval_zero]
      have h0 : (0 : Rational) - 0 = 0 := by ring1
      rw [h0, ratAbs_eq_of_nonneg le_rfl]
      have hr : (0 : Rational) * ratAbs (y - x) = 0 := by ring1
      rw [hr])
    (fun x y _ _ => by
      rw [DensePolynomial.eval_zero, DensePolynomial.eval_zero]
      have h0 : (0 : Rational) - 0 - (y - x) * 0 = 0 := by ring1
      rw [h0, ratAbs_eq_of_nonneg le_rfl]
      have hr : (0 : Rational) * (y - x) ^ 2 = 0 := by ring1
      rw [hr])
  refine ⟨(f.coeffs.foldl (taylorBoundsStep B) (0, 0, 0)).2.2, hfold.1, fun x y hx hy => ?_⟩
  have h := hfold.2 x y (ratAbs_le_of_contains hx) (ratAbs_le_of_contains hy)
  change ratAbs ((derivativeState f.coeffs).1.eval y - (derivativeState f.coeffs).1.eval x -
    (y - x) * (derivative f).eval x) ≤ _ at h
  rw [eval_derivativeState_fst f y, eval_derivativeState_fst f x] at h
  exact h

/-- **Purely Rational Strict Monotonicity (Positive Derivative):**
If `(derivative f).eval x ≥ gamma > 0` for all `x ∈ I`, then `f` is strictly increasing on `I`. -/
theorem strictMono_of_deriv_lower {f : CoordinatePolynomial} {I : Interval.Bounds}
    {gamma : Rational} (hGamma : 0 < gamma)
    (hDeriv : ∀ x : Rational, I.Contains x → gamma ≤ (derivative f).eval x)
    {a b : Rational} (ha : I.Contains a) (hb : I.Contains b) (hab : a < b) :
    f.eval a < f.eval b := by
  obtain ⟨M, hMnn, hTaylor⟩ := exists_quadratic_taylor_bound f I
  have hbaPos : 0 < b - a := Arithmetic.sub_pos_direct hab
  let M1 := M + 1
  have hM1Pos : 0 < M1 := by
    have h := Arithmetic.add_le_add_right_direct hMnn (1 : Rational)
    have hl : (0 : Rational) + 1 = 1 := by ring1
    rw [hl] at h
    exact lt_of_lt_of_le (by decide : (0 : Rational) < 1) h
  let thresh : Rational := 2 * M1 * (b - a) / gamma
  have hThreshPos : 0 < thresh :=
    Field.div_pos_direct (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct (by decide) hM1Pos) hbaPos) hGamma
  let N : Nat := Rounding.Floor.ceilNat thresh + 1
  have hNPos : 0 < N := Nat.succ_pos _
  have hNratPos : (0 : Rational) < (N : Rational) := Fraction.Cast.Order.natCast_pos_direct hNPos
  have hNne : (N : Rational) ≠ 0 := ne_of_gt hNratPos
  have hThreshLtN : thresh < (N : Rational) :=
    lt_of_le_of_lt (Rounding.Floor.le_natCast_ceilNat_of_nonneg (source := thresh) hThreshPos.le)
      (Fraction.Cast.Order.natCast_lt_direct (Nat.lt_succ_self _))
  let h : Rational := (b - a) / (N : Rational)
  have hhPos : 0 < h := Field.div_pos_direct hbaPos hNratPos
  have hMhLt : M * h < gamma / 2 := by
    have hM1hLt : M1 * h < gamma / 2 := by
      have hmul := Arithmetic.mul_lt_mul_of_pos_right_direct hThreshLtN hGamma
      have hGne : gamma ≠ 0 := ne_of_gt hGamma
      have hl : thresh * gamma = 2 * M1 * (b - a) := by
        dsimp only [thresh]
        rw [ExplicitField.div_eq_mul_inv]
        calc
          2 * M1 * (b - a) * gamma⁻¹ * gamma = 2 * M1 * (b - a) * (gamma * gamma⁻¹) := by ring1
          _ = 2 * M1 * (b - a) * 1 := by rw [ExplicitField.mul_inv_cancel gamma hGne]
          _ = 2 * M1 * (b - a) := by ring1
      rw [hl] at hmul
      have h2Npos : (0 : Rational) < 2 * (N : Rational) := Arithmetic.mul_pos_direct (by decide) hNratPos
      have h2Nne : 2 * (N : Rational) ≠ 0 := ne_of_gt h2Npos
      have h2ne : (2 : Rational) ≠ 0 := by decide
      have hmul2 : (M1 * h) * (2 * (N : Rational)) < (gamma / 2) * (2 * (N : Rational)) := by
        have hl2 : M1 * h * (2 * (N : Rational)) = 2 * M1 * (b - a) := by
          dsimp only [h]
          rw [ExplicitField.div_eq_mul_inv]
          calc
            M1 * ((b - a) * (N : Rational)⁻¹) * (2 * (N : Rational))
                = 2 * M1 * (b - a) * ((N : Rational) * (N : Rational)⁻¹) := by ring1
            _ = 2 * M1 * (b - a) * 1 := by rw [ExplicitField.mul_inv_cancel _ hNne]
            _ = 2 * M1 * (b - a) := by ring1
        have hr2 : (gamma / 2) * (2 * (N : Rational)) = (N : Rational) * gamma := by
          rw [ExplicitField.div_eq_mul_inv]
          calc
            gamma * (2 : Rational)⁻¹ * (2 * (N : Rational))
                = (N : Rational) * gamma * (2 * (2 : Rational)⁻¹) := by ring1
            _ = (N : Rational) * gamma * 1 := by rw [ExplicitField.mul_inv_cancel (2 : Rational) h2ne]
            _ = (N : Rational) * gamma := by ring1
        rw [hl2, hr2]; exact hmul
      by_cases hge : gamma / 2 ≤ M1 * h
      · exfalso
        exact lt_irrefl _ (lt_of_le_of_lt
          (Arithmetic.mul_le_mul_of_nonneg_right_direct hge h2Npos.le) hmul2)
      · exact lt_of_not_ge hge
    have hMle : M ≤ M1 := by
      dsimp only [M1]
      have ha1 := Arithmetic.add_le_add_direct (le_refl M) (by decide : (0 : Rational) ≤ 1)
      have hl : M + 0 = M := by ring1
      rw [hl] at ha1; exact ha1
    exact lt_of_le_of_lt (Arithmetic.mul_le_mul_of_nonneg_right_direct hMle hhPos.le) hM1hLt
  let pt (k : Nat) : Rational := a + (k : Rational) * h
  have hPtInI : ∀ k : Nat, k ≤ N → I.Contains (pt k) := fun k hk => by
    have hkLe : (k : Rational) ≤ (N : Rational) := Fraction.Cast.Order.natCast_le_direct hk
    have hknn : (0 : Rational) ≤ (k : Rational) :=
      Fraction.Cast.Order.natCast_le_direct (Nat.zero_le k)
    refine ⟨?_, ?_⟩
    · have h1 := Arithmetic.add_le_add_direct (le_refl a) (Arithmetic.mul_nonneg_direct hknn hhPos.le)
      have hl : a + 0 = a := by ring1
      rw [hl] at h1; exact ha.1.trans h1
    · have h1 : (k : Rational) * h ≤ (N : Rational) * h :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct hkLe hhPos.le
      have hNh : (N : Rational) * h = b - a := by
        dsimp only [h]
        rw [ExplicitField.div_eq_mul_inv]
        calc
          (N : Rational) * ((b - a) * (N : Rational)⁻¹)
              = (b - a) * ((N : Rational) * (N : Rational)⁻¹) := by ring1
          _ = (b - a) * 1 := by rw [ExplicitField.mul_inv_cancel _ hNne]
          _ = b - a := by ring1
      rw [hNh] at h1
      have h2 := Arithmetic.add_le_add_direct (le_refl a) h1
      have hr : a + (b - a) = b := by ring1
      rw [hr] at h2; exact h2.trans hb.2
  have hStepPos : ∀ k : Nat, k < N → f.eval (pt k) < f.eval (pt (k + 1)) := fun k hk => by
    have hxk := hPtInI k hk.le
    have hxk1 := hPtInI (k + 1) hk
    have hDiff : pt (k + 1) - pt k = h := by
      dsimp only [pt]
      rw [Purelib.Algebra.NatCast.add]
      change a + ((k : Rational) + (1 : Rational)) * h - (a + (k : Rational) * h) = h
      ring1
    have hTay := hTaylor (pt k) (pt (k + 1)) hxk hxk1
    rw [hDiff] at hTay
    have hRem : -M * h ^ 2 ≤ f.eval (pt (k + 1)) - f.eval (pt k) - h * (derivative f).eval (pt k) := by
      have h1 := Arithmetic.neg_le_neg_direct hTay
      have hl : -(M * h ^ 2) = -M * h ^ 2 := by ring1
      rw [hl] at h1
      exact h1.trans (neg_ratAbs_le _)
    have hDer := hDeriv (pt k) hxk
    have hLin : h * gamma ≤ h * (derivative f).eval (pt k) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct hDer hhPos.le
    have hLow : h * (gamma - M * h) ≤ f.eval (pt (k + 1)) - f.eval (pt k) := by
      have hsum := Arithmetic.add_le_add_direct hRem hLin
      have hl : -M * h ^ 2 + h * gamma = h * (gamma - M * h) := by ring1
      have hr : f.eval (pt (k + 1)) - f.eval (pt k) - h * (derivative f).eval (pt k) +
          h * (derivative f).eval (pt k) = f.eval (pt (k + 1)) - f.eval (pt k) := by ring1
      rw [hl, hr] at hsum; exact hsum
    have hGmPos : 0 < gamma - M * h := by
      have h2ne : (2 : Rational) ≠ 0 := by decide
      have h2pos : (0 : Rational) < 2 := by decide
      have hhalfLt : gamma / 2 < gamma := by
        have hmul : (gamma / 2) * 2 < gamma * 2 := by
          rw [ExplicitField.div_eq_mul_inv]
          have hl : gamma * (2 : Rational)⁻¹ * 2 = gamma := by
            calc
              gamma * (2 : Rational)⁻¹ * 2 = gamma * (2 * (2 : Rational)⁻¹) := by ring1
              _ = gamma * 1 := by rw [ExplicitField.mul_inv_cancel (2 : Rational) h2ne]
              _ = gamma := by ring1
          rw [hl]
          have h12 : (1 : Rational) < 2 := by decide
          have h1 := Arithmetic.mul_lt_mul_of_pos_left_direct hGamma h12
          have hl1 : gamma * 1 = gamma := by ring1
          rw [hl1] at h1; exact h1
        by_cases hge : gamma ≤ gamma / 2
        · exfalso
          exact lt_irrefl _ (lt_of_le_of_lt (Arithmetic.mul_le_mul_of_nonneg_right_direct hge h2pos.le) hmul)
        · exact lt_of_not_ge hge
      exact Arithmetic.sub_pos_direct (hMhLt.trans hhalfLt)
    have hPos := lt_of_lt_of_le (Arithmetic.mul_pos_direct hhPos hGmPos) hLow
    have h1 := Arithmetic.add_lt_add_right_direct hPos (f.eval (pt k))
    have hl : 0 + f.eval (pt k) = f.eval (pt k) := by ring1
    have hr : f.eval (pt (k + 1)) - f.eval (pt k) + f.eval (pt k) = f.eval (pt (k + 1)) := by ring1
    rw [hl, hr] at h1; exact h1
  have hChain : ∀ k : Nat, k ≤ N → 0 < k → f.eval (pt 0) < f.eval (pt k) := by
    intro k
    induction k with
    | zero => intro _ h0; exact (Nat.lt_irrefl 0 h0).elim
    | succ k ih =>
        intro hk _
        cases k with
        | zero => exact hStepPos 0 hk
        | succ k' =>
            exact (ih (Nat.le_of_succ_le hk) (Nat.succ_pos k')).trans (hStepPos (k' + 1) hk)
  have h0 : pt 0 = a := by dsimp only [pt]; change a + (0 : Rational) * h = a; ring1
  have hN : pt N = b := by
    dsimp only [pt, h]
    rw [ExplicitField.div_eq_mul_inv]
    calc
      a + (N : Rational) * ((b - a) * (N : Rational)⁻¹)
          = a + (b - a) * ((N : Rational) * (N : Rational)⁻¹) := by ring1
      _ = a + (b - a) * 1 := by rw [ExplicitField.mul_inv_cancel _ hNne]
      _ = b := by ring1
  have hRes := hChain N (Nat.le_refl N) hNPos
  rw [h0, hN] at hRes
  exact hRes

/-- **Purely Rational Strict Antitonicity (Negative Derivative):**
If `(derivative f).eval x ≤ -gamma < 0` for all `x ∈ I`, then `f` is strictly decreasing on `I`. -/
theorem strictAnti_of_deriv_upper {f : CoordinatePolynomial} {I : Interval.Bounds}
    {gamma : Rational} (hGamma : 0 < gamma)
    (hDeriv : ∀ x : Rational, I.Contains x → (derivative f).eval x ≤ -gamma)
    {a b : Rational} (ha : I.Contains a) (hb : I.Contains b) (hab : a < b) :
    f.eval b < f.eval a := by
  have hNegDeriv : ∀ x : Rational, I.Contains x → gamma ≤ (derivative (-f)).eval x := fun x hx => by
    rw [Purelib.Polynomial.Dense.Derivative.derivative_neg, DensePolynomial.eval_neg]
    have h := Arithmetic.neg_le_neg_direct (hDeriv x hx)
    have hl : -(-gamma) = gamma := by ring1
    rw [hl] at h; exact h
  have hMono := strictMono_of_deriv_lower hGamma hNegDeriv ha hb hab
  rw [DensePolynomial.eval_neg, DensePolynomial.eval_neg] at hMono
  have h := Arithmetic.neg_lt_neg_direct hMono
  have hl : -(-f.eval b) = f.eval b := by ring1
  have hr : -(-f.eval a) = f.eval a := by ring1
  rw [hl, hr] at h; exact h

/-! ### Exact doubled Sturm Cauchy index `= 2` from signed derivative clearance -/

/-- Build a `Certificate (derivative f) f I` from a positive lower bound on `|(derivative f).eval x|`. -/
private def derivClearance {f : CoordinatePolynomial} {I : Interval.Bounds}
    {gamma : Rational} (hGamma : 0 < gamma)
    (hBound : ∀ x : Rational, I.Contains x → gamma ≤ ratAbs ((derivative f).eval x)) :
    Certificate (derivative f) f I :=
  { bound := gamma ^ 2
    positive := Arithmetic.pow_pos_direct hGamma 2
    lower := fun x hx => by
      have h1 := hBound x hx
      have hsq : gamma ^ 2 ≤ (derivative f).eval x ^ 2 := by
        have h2 : gamma ^ 2 ≤ ratAbs ((derivative f).eval x) ^ 2 := by
          have ha := Arithmetic.mul_le_mul_of_nonneg_right_direct h1 hGamma.le
          have hb := Arithmetic.mul_le_mul_of_nonneg_left_direct h1
            (ratAbs_nonneg ((derivative f).eval x))
          have s1 : gamma * gamma = gamma ^ 2 := by ring1
          have s2 : ratAbs ((derivative f).eval x) * ratAbs ((derivative f).eval x) =
              ratAbs ((derivative f).eval x) ^ 2 := by ring1
          rw [s1] at ha; rw [s2] at hb
          exact ha.trans hb
        have heq : ratAbs ((derivative f).eval x) ^ 2 = (derivative f).eval x ^ 2 := by
          have h3 : ratAbs ((derivative f).eval x) * ratAbs ((derivative f).eval x) =
              ratAbs ((derivative f).eval x) ^ 2 := by ring1
          rw [← h3, ← ratAbs_mul, ratAbs_eq_of_nonneg]
          · ring1
          · have h4 : (derivative f).eval x * (derivative f).eval x = (derivative f).eval x ^ 2 := by
              ring1
            rw [h4]; exact Arithmetic.sq_nonneg_direct _
        rw [heq] at h2; exact h2
      have hfnn := Arithmetic.sq_nonneg_direct (f.eval x)
      have ha := Arithmetic.add_le_add_direct (le_refl ((derivative f).eval x ^ 2)) hfnn
      have hl : (derivative f).eval x ^ 2 + 0 = (derivative f).eval x ^ 2 := by ring1
      rw [hl] at ha
      exact hsq.trans ha }

private theorem signJump_one_of_neg {x : Rational} (hx : x < 0) :
    Sign.Jump.signJump 1 x = 2 := by
  unfold Sign.Jump.signJump
  rw [Sign.Basic.sign_of_pos (by decide : (0 : Rational) < 1), Sign.Basic.sign_of_neg hx]
  decide

private theorem signJump_one_of_pos {x : Rational} (hx : 0 < x) :
    Sign.Jump.signJump 1 x = 0 := by
  unfold Sign.Jump.signJump
  rw [Sign.Basic.sign_of_pos (by decide : (0 : Rational) < 1), Sign.Basic.sign_of_pos hx]
  decide

/-- Positive derivative clearance + strict sign change certifies `Sturm.cauchyIndex2 (derivative f) f a b = 2`. -/
theorem cauchyIndex2_eq_two_of_deriv_pos {f : CoordinatePolynomial} {I : Interval.Bounds}
    (hProper : I.lower < I.upper) {gamma : Rational} (hGamma : 0 < gamma)
    (hDeriv : ∀ x : Rational, I.Contains x → gamma ≤ (derivative f).eval x)
    (hLo : f.eval I.lower < 0) (hHi : 0 < f.eval I.upper) :
    Sturm.cauchyIndex2 (derivative f) f I.lower I.upper = 2 := by
  have hPos : ∀ x : Rational, I.Contains x → 0 < (derivative f).eval x :=
    fun x hx => lt_of_lt_of_le hGamma (hDeriv x hx)
  let cert := derivClearance hGamma (fun x hx => by
    rw [ratAbs_eq_of_nonneg (hPos x hx).le]; exact hDeriv x hx)
  have hForm := formula_of_positive_real cert hProper hPos
  unfold Purelib.Polynomial.Dense.Rational.CauchyIndex.HalfPlane.Formula at hForm
  have hProdLo : (derivative f).eval I.lower * f.eval I.lower < 0 := by
    have hp := Arithmetic.mul_pos_direct (hPos I.lower ⟨le_rfl, I.valid⟩)
      (neg_pos_of_neg hLo)
    have h1 := Arithmetic.add_lt_add_right_direct hp ((derivative f).eval I.lower * f.eval I.lower)
    have hl : 0 + (derivative f).eval I.lower * f.eval I.lower =
        (derivative f).eval I.lower * f.eval I.lower := by ring1
    have hr : (derivative f).eval I.lower * -f.eval I.lower +
        (derivative f).eval I.lower * f.eval I.lower = 0 := by ring1
    rw [hl, hr] at h1; exact h1
  have hProdHi : 0 < (derivative f).eval I.upper * f.eval I.upper :=
    Arithmetic.mul_pos_direct (hPos I.upper ⟨I.valid, le_rfl⟩) hHi
  rw [signJump_one_of_neg hProdLo, signJump_one_of_pos hProdHi] at hForm
  exact hForm

/-- Negative derivative clearance + strict sign change certifies `Sturm.cauchyIndex2 (derivative f) f a b = 2`. -/
theorem cauchyIndex2_eq_two_of_deriv_neg {f : CoordinatePolynomial} {I : Interval.Bounds}
    (hProper : I.lower < I.upper) {gamma : Rational} (hGamma : 0 < gamma)
    (hDeriv : ∀ x : Rational, I.Contains x → (derivative f).eval x ≤ -gamma)
    (hLo : 0 < f.eval I.lower) (hHi : f.eval I.upper < 0) :
    Sturm.cauchyIndex2 (derivative f) f I.lower I.upper = 2 := by
  have hNeg : ∀ x : Rational, I.Contains x → (derivative f).eval x < 0 := fun x hx => by
    have hng : -gamma < 0 := by
      have ha := Arithmetic.add_lt_add_right_direct hGamma (-gamma)
      have hl : 0 + -gamma = -gamma := by ring1
      have hr : gamma + -gamma = 0 := by ring1
      rw [hl, hr] at ha; exact ha
    exact lt_of_le_of_lt (hDeriv x hx) hng
  let cert := derivClearance hGamma (fun x hx => by
    rw [ratAbs_eq_of_nonpos (hNeg x hx).le]
    have h := Arithmetic.neg_le_neg_direct (hDeriv x hx)
    have hl : -(-gamma) = gamma := by ring1
    rw [hl] at h; exact h)
  have hForm := formula_of_negative_real cert hProper hNeg
  unfold Purelib.Polynomial.Dense.Rational.CauchyIndex.HalfPlane.Formula at hForm
  have hProdLo : (derivative f).eval I.lower * f.eval I.lower < 0 := by
    have hp := Arithmetic.mul_pos_direct
      (neg_pos_of_neg (hNeg I.lower ⟨le_rfl, I.valid⟩)) hLo
    have h1 := Arithmetic.add_lt_add_right_direct hp ((derivative f).eval I.lower * f.eval I.lower)
    have hl : 0 + (derivative f).eval I.lower * f.eval I.lower =
        (derivative f).eval I.lower * f.eval I.lower := by ring1
    have hr : -(derivative f).eval I.lower * f.eval I.lower +
        (derivative f).eval I.lower * f.eval I.lower = 0 := by ring1
    rw [hl, hr] at h1; exact h1
  have hProdHi : 0 < (derivative f).eval I.upper * f.eval I.upper := by
    have hp := Arithmetic.mul_pos_direct
      (neg_pos_of_neg (hNeg I.upper ⟨I.valid, le_rfl⟩))
      (neg_pos_of_neg hHi)
    have hr : -(derivative f).eval I.upper * -f.eval I.upper =
        (derivative f).eval I.upper * f.eval I.upper := by ring1
    rw [hr] at hp; exact hp
  rw [signJump_one_of_neg hProdLo, signJump_one_of_pos hProdHi] at hForm
  exact hForm

/-! ### Hyperbolic periodic brackets: classification, uniqueness, and persistence -/

set_option genInjectivity false in
/-- Hyperbolic stability classification of a periodic bracket. -/
inductive HyperbolicKind where
  /-- Strictly attracting: `-(1 - γ) ≤ (P^[n])'(x) ≤ 1 - γ` on `I₀`. -/
  | attracting
  /-- Orientation-preserving repelling: `1 + γ ≤ (P^[n])'(x)` on `I₀`. -/
  | posRepelling
  /-- Orientation-reversing repelling: `(P^[n])'(x) ≤ -(1 + γ)` on `I₀`. -/
  | negRepelling
  deriving DecidableEq, Repr

constructive_injectivity HyperbolicKind

set_option genInjectivity false in
/-- A certified hyperbolic periodic-orbit bracket for `P ∈ ℚ[X]` of period `n ≥ 1`.

Retains the periodic bracket `orb`, strict properness `I₀.lower < I₀.upper`,
hyperbolic margin `gamma > 0`, stability kind (`attracting`, `posRepelling`, or
`negRepelling`), uniform pointwise derivative bound on `I₀`, and strict nonzero
return-polynomial endpoints. -/
structure HyperbolicBracket (P : CoordinatePolynomial) (n : Nat) where
  /-- Underlying certified periodic-orbit bracket. -/
  orb : RatPeriodicBracket P n
  /-- Proper isolating interval `lower < upper`. -/
  proper : orb.bracket.lower < orb.bracket.upper
  /-- Hyperbolic derivative clearance `gamma > 0`. -/
  gamma : Rational
  /-- Positivity of `gamma`. -/
  gammaPos : 0 < gamma
  /-- Hyperbolic classification. -/
  kind : HyperbolicKind
  /-- Pointwise derivative bound on `orb.bracket`. -/
  derivBound : ∀ x : Rational, orb.bracket.Contains x →
    match kind with
    | .attracting => -(1 - gamma) ≤ (derivative (iterPoly P n)).eval x ∧
        (derivative (iterPoly P n)).eval x ≤ 1 - gamma
    | .posRepelling => 1 + gamma ≤ (derivative (iterPoly P n)).eval x
    | .negRepelling => (derivative (iterPoly P n)).eval x ≤ -(1 + gamma)
  /-- Nonzero return polynomial at the left endpoint. -/
  lowerNe : (returnPoly P n).eval orb.bracket.lower ≠ 0
  /-- Nonzero return polynomial at the right endpoint. -/
  upperNe : (returnPoly P n).eval orb.bracket.upper ≠ 0

constructive_injectivity HyperbolicBracket

/-- Construct a `HyperbolicBracket P n` directly from the rational polynomial enclosure
`evaluate (derivative (iterPoly P n)) orb.bracket`. -/
def HyperbolicBracket.ofDerivEnclosure {P : CoordinatePolynomial} {n : Nat}
    (orb : RatPeriodicBracket P n) (hProper : orb.bracket.lower < orb.bracket.upper)
    (gamma : Rational) (hGamma : 0 < gamma) (kind : HyperbolicKind)
    (hEnc :
      let enc := evaluate (derivative (iterPoly P n)) orb.bracket
      match kind with
      | .attracting => -(1 - gamma) ≤ enc.lower ∧ enc.upper ≤ 1 - gamma
      | .posRepelling => 1 + gamma ≤ enc.lower
      | .negRepelling => enc.upper ≤ -(1 + gamma))
    (hLoNe : (returnPoly P n).eval orb.bracket.lower ≠ 0)
    (hHiNe : (returnPoly P n).eval orb.bracket.upper ≠ 0) :
    HyperbolicBracket P n :=
  { orb := orb
    proper := hProper
    gamma := gamma
    gammaPos := hGamma
    kind := kind
    derivBound := fun x hx => by
      have hm := evaluate_contains (derivative (iterPoly P n)) orb.bracket hx
      cases kind with
      | attracting => exact ⟨hEnc.1.trans hm.1, hm.2.trans hEnc.2⟩
      | posRepelling => exact hEnc.trans hm.1
      | negRepelling => exact hm.2.trans hEnc
    lowerNe := hLoNe
    upperNe := hHiNe }

/-- Derivative of `returnPoly P n` is bounded away from `0` by `gamma` on a `HyperbolicBracket`. -/
theorem HyperbolicBracket.returnDeriv_signed {P : CoordinatePolynomial} {n : Nat}
    (hb : HyperbolicBracket P n) :
    match hb.kind with
    | .posRepelling => ∀ x : Rational, hb.orb.bracket.Contains x →
        hb.gamma ≤ (derivative (returnPoly P n)).eval x
    | .attracting | .negRepelling => ∀ x : Rational, hb.orb.bracket.Contains x →
        (derivative (returnPoly P n)).eval x ≤ -hb.gamma := by
  cases hk : hb.kind with
  | posRepelling =>
      intro x hx
      rw [eval_derivative_returnPoly]
      have hd := hb.derivBound x hx
      rw [hk] at hd
      have h1 := Arithmetic.add_le_add_right_direct hd (-1)
      have hl : 1 + hb.gamma + -1 = hb.gamma := by ring1
      have hr : (derivative (iterPoly P n)).eval x + -1 =
          (derivative (iterPoly P n)).eval x - 1 := by ring1
      rw [hl, hr] at h1; exact h1
  | attracting =>
      intro x hx
      rw [eval_derivative_returnPoly]
      have hd := hb.derivBound x hx
      rw [hk] at hd
      have h1 := Arithmetic.add_le_add_right_direct hd.2 (-1)
      have hl : (derivative (iterPoly P n)).eval x + -1 =
          (derivative (iterPoly P n)).eval x - 1 := by ring1
      have hr : 1 - hb.gamma + -1 = -hb.gamma := by ring1
      rw [hl, hr] at h1; exact h1
  | negRepelling =>
      intro x hx
      rw [eval_derivative_returnPoly]
      have hd := hb.derivBound x hx
      rw [hk] at hd
      have h1 := Arithmetic.add_le_add_right_direct hd (-1)
      have hl : (derivative (iterPoly P n)).eval x + -1 =
          (derivative (iterPoly P n)).eval x - 1 := by ring1
      have hr : -(1 + hb.gamma) + -1 = -2 - hb.gamma := by ring1
      rw [hl, hr] at h1
      have h2 : -2 - hb.gamma ≤ -hb.gamma := by
        have ha := Arithmetic.add_le_add_right_direct (by decide : (-2 : Rational) ≤ 0) (-hb.gamma)
        have hl2 : -2 + -hb.gamma = -2 - hb.gamma := by ring1
        have hr2 : 0 + -hb.gamma = -hb.gamma := by ring1
        rw [hl2, hr2] at ha; exact ha
      exact h1.trans h2

/-- **Purely Rational Root Uniqueness Inside a Hyperbolic Bracket:**
At most one rational point inside `hb.orb.bracket` is fixed by `P^[n]`. -/
theorem HyperbolicBracket.unique_rat_root {P : CoordinatePolynomial} {n : Nat}
    (hb : HyperbolicBracket P n) {r1 r2 : Rational}
    (h1 : hb.orb.bracket.Contains r1) (h2 : hb.orb.bracket.Contains r2)
    (hf1 : (returnPoly P n).eval r1 = 0) (hf2 : (returnPoly P n).eval r2 = 0) :
    r1 = r2 := by
  have hSigned := hb.returnDeriv_signed
  by_cases hlt : r1 < r2
  · exfalso
    cases hk : hb.kind with
    | posRepelling =>
        rw [hk] at hSigned
        have hm := strictMono_of_deriv_lower hb.gammaPos hSigned h1 h2 hlt
        rw [hf1, hf2] at hm; exact lt_irrefl _ hm
    | attracting =>
        rw [hk] at hSigned
        have hm := strictAnti_of_deriv_upper hb.gammaPos hSigned h1 h2 hlt
        rw [hf1, hf2] at hm; exact lt_irrefl _ hm
    | negRepelling =>
        rw [hk] at hSigned
        have hm := strictAnti_of_deriv_upper hb.gammaPos hSigned h1 h2 hlt
        rw [hf1, hf2] at hm; exact lt_irrefl _ hm
  · by_cases hgt : r2 < r1
    · exfalso
      cases hk : hb.kind with
      | posRepelling =>
          rw [hk] at hSigned
          have hm := strictMono_of_deriv_lower hb.gammaPos hSigned h2 h1 hgt
          rw [hf1, hf2] at hm; exact lt_irrefl _ hm
      | attracting =>
          rw [hk] at hSigned
          have hm := strictAnti_of_deriv_upper hb.gammaPos hSigned h2 h1 hgt
          rw [hf1, hf2] at hm; exact lt_irrefl _ hm
      | negRepelling =>
          rw [hk] at hSigned
          have hm := strictAnti_of_deriv_upper hb.gammaPos hSigned h2 h1 hgt
          rw [hf1, hf2] at hm; exact lt_irrefl _ hm
    · exact Basic.le_antisymm r1 r2 (le_of_not_gt hgt) (le_of_not_gt hlt)

/-- **Purely Rational Sturm Root-Count Uniqueness (`cauchyIndex2 = 2`):**
Every `HyperbolicBracket P n` has exact doubled Sturm Cauchy index `2` (unique root in
the open isolating interval `(I₀.lower, I₀.upper)`, certified purely in `ℚ[X]`). -/
theorem HyperbolicBracket.cauchyIndex2_eq_two {P : CoordinatePolynomial} {n : Nat}
    (hb : HyperbolicBracket P n) :
    Sturm.cauchyIndex2 (derivative (returnPoly P n)) (returnPoly P n)
      hb.orb.bracket.lower hb.orb.bracket.upper = 2 := by
  have hSigned := hb.returnDeriv_signed
  have hLoIn : hb.orb.bracket.Contains hb.orb.bracket.lower := ⟨le_rfl, hb.orb.bracket.valid⟩
  have hHiIn : hb.orb.bracket.Contains hb.orb.bracket.upper := ⟨hb.orb.bracket.valid, le_rfl⟩
  cases hk : hb.kind with
  | posRepelling =>
      rw [hk] at hSigned
      have hInc := strictMono_of_deriv_lower hb.gammaPos hSigned hLoIn hHiIn hb.proper
      cases hsc : hb.orb.signChange with
      | up hLo hHi =>
          exact cauchyIndex2_eq_two_of_deriv_pos hb.proper hb.gammaPos hSigned
            (lt_of_le_of_ne hLo hb.lowerNe) (lt_of_le_of_ne hHi hb.upperNe.symm)
      | down hLo hHi =>
          exfalso; exact lt_irrefl _ (lt_of_lt_of_le hInc (hHi.trans hLo))
  | attracting =>
      rw [hk] at hSigned
      have hDec := strictAnti_of_deriv_upper hb.gammaPos hSigned hLoIn hHiIn hb.proper
      cases hsc : hb.orb.signChange with
      | up hLo hHi =>
          exfalso; exact lt_irrefl _ (lt_of_lt_of_le hDec (hLo.trans hHi))
      | down hLo hHi =>
          exact cauchyIndex2_eq_two_of_deriv_neg hb.proper hb.gammaPos hSigned
            (lt_of_le_of_ne hLo hb.lowerNe.symm) (lt_of_le_of_ne hHi hb.upperNe)
  | negRepelling =>
      rw [hk] at hSigned
      have hDec := strictAnti_of_deriv_upper hb.gammaPos hSigned hLoIn hHiIn hb.proper
      cases hsc : hb.orb.signChange with
      | up hLo hHi =>
          exfalso; exact lt_irrefl _ (lt_of_lt_of_le hDec (hLo.trans hHi))
      | down hLo hHi =>
          exact cauchyIndex2_eq_two_of_deriv_neg hb.proper hb.gammaPos hSigned
            (lt_of_le_of_ne hLo hb.lowerNe.symm) (lt_of_le_of_ne hHi hb.upperNe)

/-- **Purely Rational Hyperbolic Persistence Theorem:**
Given a `HyperbolicBracket P n` on `I₀`, derivative clearance `deltaD < hb.gamma`, and
lower-period clearance `eta`, any perturbation `Ptilde ∈ ℚ[X]` strictly within the exact
endpoint clearances `|Q_n(lo)|`, `|Q_n(hi)|`, derivative clearance `deltaD`, and lower-period
floor `eta` inherits a certified `HyperbolicBracket Ptilde n` of the **exact same stability
kind** on the **exact same isolating interval `I₀`**, with unique Sturm root count
(`cauchyIndex2 = 2`). -/
def HyperbolicBracket.persist {P Ptilde : CoordinatePolynomial} {n : Nat}
    (hb : HyperbolicBracket P n)
    (deltaD eta : Rational)
    (hDeltaLt : deltaD < hb.gamma)
    (hPertLo : absDiff ((iterPoly Ptilde n).eval hb.orb.bracket.lower)
      ((iterPoly P n).eval hb.orb.bracket.lower) <
        ratAbs ((returnPoly P n).eval hb.orb.bracket.lower))
    (hPertHi : absDiff ((iterPoly Ptilde n).eval hb.orb.bracket.upper)
      ((iterPoly P n).eval hb.orb.bracket.upper) <
        ratAbs ((returnPoly P n).eval hb.orb.bracket.upper))
    (hPertDeriv : ∀ x : Rational, hb.orb.bracket.Contains x →
      absDiff ((derivative (iterPoly Ptilde n)).eval x)
        ((derivative (iterPoly P n)).eval x) ≤ deltaD)
    (hLowerFloor : ∀ d : Nat, 0 < d → d < n → ∀ x : Rational, hb.orb.bracket.Contains x →
      eta ≤ ratAbs ((returnPoly P d).eval x))
    (hPertLower : ∀ d : Nat, 0 < d → d < n → ∀ x : Rational, hb.orb.bracket.Contains x →
      absDiff ((iterPoly Ptilde d).eval x) ((iterPoly P d).eval x) < eta) :
    { persisted : HyperbolicBracket Ptilde n //
        persisted.orb.bracket = hb.orb.bracket ∧
        persisted.kind = hb.kind ∧
        persisted.gamma = hb.gamma - deltaD } := by
  have hRetDiff : ∀ (k : Nat) (x : Rational),
      absDiff ((returnPoly Ptilde k).eval x) ((returnPoly P k).eval x) =
      absDiff ((iterPoly Ptilde k).eval x) ((iterPoly P k).eval x) := fun k x => by
    rw [eval_returnPoly, eval_returnPoly, ← ratAbs_sub_eq_absDiff, ← ratAbs_sub_eq_absDiff]
    have heq : ((iterPoly Ptilde k).eval x - x) - ((iterPoly P k).eval x - x) =
        (iterPoly Ptilde k).eval x - (iterPoly P k).eval x := by ring1
    rw [heq]
  -- Sign preservation at an endpoint `x` when `|g(x) - f(x)| < |f(x)|`.
  have hKeepNeg : ∀ {u v : Rational}, u ≤ 0 → absDiff v u < ratAbs u → v < 0 :=
    fun {u v} hu hvu => by
      rw [ratAbs_eq_of_nonpos hu] at hvu
      have h1 : v - u < -u := lt_of_le_of_lt (sub_le_absDiff v u) hvu
      have h2 := Arithmetic.add_lt_add_right_direct h1 u
      have hl : v - u + u = v := by ring1
      have hr : -u + u = 0 := by ring1
      rw [hl, hr] at h2; exact h2
  have hKeepPos : ∀ {u v : Rational}, 0 ≤ u → absDiff v u < ratAbs u → 0 < v :=
    fun {u v} hu hvu => by
      rw [ratAbs_eq_of_nonneg hu] at hvu
      rw [absDiff_comm] at hvu
      have h1 : u - v < u := lt_of_le_of_lt (sub_le_absDiff u v) hvu
      have h2 := Arithmetic.add_lt_add_right_direct h1 (v - u)
      have hl : u - v + (v - u) = 0 := by ring1
      have hr : u + (v - u) = v := by ring1
      rw [hl, hr] at h2; exact h2
  rw [← hRetDiff n hb.orb.bracket.lower] at hPertLo
  rw [← hRetDiff n hb.orb.bracket.upper] at hPertHi
  let scData :
      (SignChange (returnPoly Ptilde n) hb.orb.bracket) ×
      PLift ((returnPoly Ptilde n).eval hb.orb.bracket.lower ≠ 0 ∧
             (returnPoly Ptilde n).eval hb.orb.bracket.upper ≠ 0) :=
    match hb.orb.signChange with
    | .up hLo hHi =>
        have hLo' := hKeepNeg hLo hPertLo
        have hHi' := hKeepPos hHi hPertHi
        ⟨.up hLo'.le hHi'.le, ⟨ne_of_lt hLo', ne_of_gt hHi'⟩⟩
    | .down hLo hHi =>
        have hLo' := hKeepPos hLo hPertLo
        have hHi' := hKeepNeg hHi hPertHi
        ⟨.down hLo'.le hHi'.le, ⟨ne_of_gt hLo', ne_of_lt hHi'⟩⟩
  have hMinPer : ∀ d : Nat, 0 < d → d < n → ∀ x : Rational, hb.orb.bracket.Contains x →
      (iterPoly Ptilde d).eval x ≠ x := fun d hd1 hd2 x hx hFix => by
    have hfl := hLowerFloor d hd1 hd2 x hx
    have hpt := hPertLower d hd1 hd2 x hx
    rw [← hRetDiff d x] at hpt
    have h0 : (returnPoly Ptilde d).eval x = 0 := by
      rw [eval_returnPoly, hFix]; ring1
    rw [h0, absDiff_comm] at hpt
    exact lt_irrefl _ (lt_of_le_of_lt hfl hpt)
  let orb' : RatPeriodicBracket Ptilde n :=
    { nPos := hb.orb.nPos
      bracket := hb.orb.bracket
      signChange := scData.1
      minimalPeriod := hMinPer }
  have hGamma' : 0 < hb.gamma - deltaD := Arithmetic.sub_pos_direct hDeltaLt
  have hDeriv' : ∀ x : Rational, orb'.bracket.Contains x →
      match hb.kind with
      | .attracting => -(1 - (hb.gamma - deltaD)) ≤ (derivative (iterPoly Ptilde n)).eval x ∧
          (derivative (iterPoly Ptilde n)).eval x ≤ 1 - (hb.gamma - deltaD)
      | .posRepelling => 1 + (hb.gamma - deltaD) ≤ (derivative (iterPoly Ptilde n)).eval x
      | .negRepelling => (derivative (iterPoly Ptilde n)).eval x ≤ -(1 + (hb.gamma - deltaD)) := by
    intro x hx
    have hpd := hPertDeriv x hx
    have hUp : (derivative (iterPoly Ptilde n)).eval x ≤
        (derivative (iterPoly P n)).eval x + deltaD := by
      have h1 := (sub_le_absDiff _ _).trans hpd
      have h2 := Arithmetic.add_le_add_right_direct h1 ((derivative (iterPoly P n)).eval x)
      have hl : (derivative (iterPoly Ptilde n)).eval x - (derivative (iterPoly P n)).eval x +
          (derivative (iterPoly P n)).eval x = (derivative (iterPoly Ptilde n)).eval x := by ring1
      have hr : deltaD + (derivative (iterPoly P n)).eval x =
          (derivative (iterPoly P n)).eval x + deltaD := by ring1
      rw [hl, hr] at h2; exact h2
    have hLo : (derivative (iterPoly P n)).eval x - deltaD ≤
        (derivative (iterPoly Ptilde n)).eval x := by
      rw [absDiff_comm] at hpd
      have h1 := (sub_le_absDiff _ _).trans hpd
      have h2 := Arithmetic.add_le_add_right_direct h1
        ((derivative (iterPoly Ptilde n)).eval x - deltaD)
      have hl : (derivative (iterPoly P n)).eval x - (derivative (iterPoly Ptilde n)).eval x +
          ((derivative (iterPoly Ptilde n)).eval x - deltaD) =
          (derivative (iterPoly P n)).eval x - deltaD := by ring1
      have hr : deltaD + ((derivative (iterPoly Ptilde n)).eval x - deltaD) =
          (derivative (iterPoly Ptilde n)).eval x := by ring1
      rw [hl, hr] at h2; exact h2
    have hd := hb.derivBound x hx
    cases hk : hb.kind with
    | attracting =>
        rw [hk] at hd
        constructor
        · have h1 := Arithmetic.add_le_add_right_direct hd.1 (-deltaD)
          have hl : -(1 - hb.gamma) + -deltaD = -(1 - (hb.gamma - deltaD)) := by ring1
          have hr : (derivative (iterPoly P n)).eval x + -deltaD =
              (derivative (iterPoly P n)).eval x - deltaD := by ring1
          rw [hl, hr] at h1; exact h1.trans hLo
        · have h1 := Arithmetic.add_le_add_right_direct hd.2 deltaD
          have hr : 1 - hb.gamma + deltaD = 1 - (hb.gamma - deltaD) := by ring1
          rw [hr] at h1; exact hUp.trans h1
    | posRepelling =>
        rw [hk] at hd
        have h1 := Arithmetic.add_le_add_right_direct hd (-deltaD)
        have hl : 1 + hb.gamma + -deltaD = 1 + (hb.gamma - deltaD) := by ring1
        have hr : (derivative (iterPoly P n)).eval x + -deltaD =
            (derivative (iterPoly P n)).eval x - deltaD := by ring1
        rw [hl, hr] at h1; exact h1.trans hLo
    | negRepelling =>
        rw [hk] at hd
        have h1 := Arithmetic.add_le_add_right_direct hd deltaD
        have hr : -(1 + hb.gamma) + deltaD = -(1 + (hb.gamma - deltaD)) := by ring1
        rw [hr] at h1; exact hUp.trans h1
  exact
    ⟨{ orb := orb'
       proper := hb.proper
       gamma := hb.gamma - deltaD
       gammaPos := hGamma'
       kind := hb.kind
       derivBound := hDeriv'
       lowerNe := scData.2.down.1
       upperNe := scData.2.down.2 },
     rfl, rfl, rfl⟩

end Purelib.Dynamics.Rational.Stability

end
