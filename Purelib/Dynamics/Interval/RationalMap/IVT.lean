module

public import Purelib.Dynamics.Interval.EndpointCover
import Purelib.Dynamics.Interval.PolyIVT
import Purelib.Approximation.Gaussian.Provenance.Algebraic.RealComparisonOrder
public import Purelib.Dynamics.Interval.RationalMap.Iterate
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Conjugation
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
import Purelib.Approximation.Gaussian.Name.Coherent.RealProjection
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.List.Map
import Purelib.Data.List.Nodup
import Purelib.Data.List.Range.Basic
import Purelib.Data.List.Range.Nodup
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Basic
import Purelib.Polynomial.Approximation.CoherentEvaluation
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Multiplication.Basic
import Purelib.Polynomial.Dense.Power
import Purelib.Polynomial.Dense.RootBound
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
import Purelib.Polynomial.Dense.Rational.Map.Gaussian
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Rat.Geometric.QuarterRadius

/-!
# Constructive rational-map IVT and homogenized annihilator residuals

Constructs homogenized Gaussian-annihilator evaluation and quantitative residuals,
finite non-vanishing certificates for `homogSubst`, enclosing rational spans, and
constructive bisection preimages for pole-clear rational maps against algebraic targets.
-/

public section
namespace Purelib.Dynamics.Interval.RationalMap

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Coordinates
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Order.Field
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Power (power eval_power)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
open Purelib.Polynomial.Dense.Rational.Map.Gaussian (gaussianPolynomial eval_gaussianPolynomial)
open Purelib.Polynomial.Approximation
open Purelib.Polynomial.Approximation.Gaussian (Residual)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent Equivalent)
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (Strict WeakThenWeak)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence (coherentMul_respects)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Approximation.Gaussian.Provenance.Rational.Basic (RationalSidecar)
open Purelib.Dynamics.Interval.EndpointCover (Weak)

/-! ### Constructive order and helper utilities -/

private theorem nat_le_max_left (a b : Nat) : a ≤ Nat.max a b := by
  change a ≤ if a ≤ b then b else a
  split
  · assumption
  · exact Nat.le_refl a

private theorem nat_le_max_right (a b : Nat) : b ≤ Nat.max a b := by
  change b ≤ if a ≤ b then b else a
  split
  · exact Nat.le_refl b
  · omega0

private theorem add_nonneg_rat {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add_direct ha hb
  have e : (0 : Rational) + 0 = 0 := by decide
  rwa [e] at h

private theorem add_le_add_left_rat {a b : Rational} (h : a ≤ b) (c : Rational) : c + a ≤ c + b :=
  add_le_add_direct (le_refl c) h

private theorem sub_nonneg_rat {a b : Rational} (h : a ≤ b) : 0 ≤ b - a := by
  have h1 := sub_le_sub_right_direct h a
  have e : a - a = 0 := by ring1
  rwa [e] at h1

private theorem neg_nonpos_rat {a : Rational} (h : 0 ≤ a) : -a ≤ 0 := by
  have h1 := neg_le_neg_direct h
  have e : -(0 : Rational) = 0 := by decide
  rw [e] at h1; exact h1

private theorem min_rat_lt {a b : Rational} (ha : 0 < a) (hb : 0 < b) : 0 < min a b := by
  change 0 < if a ≤ b then a else b
  split
  · exact ha
  · exact hb

private theorem min_rat_le_left (a b : Rational) : min a b ≤ a := by
  change (if a ≤ b then a else b) ≤ a
  split
  · exact le_refl a
  · exact (lt_of_not_ge ‹¬ a ≤ b›).le

private theorem min_rat_le_right (a b : Rational) : min a b ≤ b := by
  change (if a ≤ b then a else b) ≤ b
  split
  · assumption
  · exact le_refl b

private theorem sq_le_sq_of_signed_bounds {x b : Rational} (hLo : -b ≤ x) (hHi : x ≤ b) :
    x ^ 2 ≤ b ^ 2 := by
  have h1 : 0 ≤ b - x := sub_nonneg_rat hHi
  have h2 : 0 ≤ b + x := by
    have h := sub_nonneg_rat hLo
    have e : x - -b = b + x := by ring1
    rwa [e] at h
  have hProd := mul_nonneg_direct h1 h2
  have e : (b - x) * (b + x) = b ^ 2 - x ^ 2 := by ring1
  rw [e] at hProd
  exact le_of_sub_nonneg_direct hProd

private theorem re_sq_le_normSq (z : Canonical) : z.re ^ 2 ≤ normSq z := by
  change z.re ^ 2 ≤ z.re ^ 2 + z.im ^ 2
  have h := add_le_add_direct (le_refl (z.re ^ 2)) (sq_nonneg_direct z.im)
  have e : z.re ^ 2 + 0 = z.re ^ 2 := by ring1
  rwa [e] at h

private theorem eq_zero_of_normSq_eq_zero {z : Canonical} (h : normSq z = 0) : z = 0 := by
  have hRe0 : z.re ^ 2 = 0 := le_antisymm (h ▸ re_sq_le_normSq z) (sq_nonneg_direct z.re)
  have hImSqLe : z.im ^ 2 ≤ normSq z := by
    change z.im ^ 2 ≤ z.re ^ 2 + z.im ^ 2
    have h1 := add_le_add_direct (sq_nonneg_direct z.re) (le_refl (z.im ^ 2))
    have e : (0 : Rational) + z.im ^ 2 = z.im ^ 2 := by ring1
    rwa [e] at h1
  have hIm0 : z.im ^ 2 = 0 := le_antisymm (h ▸ hImSqLe) (sq_nonneg_direct z.im)
  have sqZero : ∀ q : Rational, q ^ 2 = 0 → q = 0 := fun q hq => by
    cases hD : decide (q = 0) with
    | true => exact of_decide_eq_true hD
    | false =>
      have hNe : q ≠ 0 := of_decide_eq_false hD
      have hSqNe : q * q ≠ 0 := Fraction.Field.mul_ne_zero_direct hNe hNe
      have e : q * q = q ^ 2 := by ring1
      exact False.elim (hSqNe (e.trans hq))
  apply Gaussian.Basic.ext
  · exact sqZero z.re hRe0
  · exact sqZero z.im hIm0

private theorem normSq_sub_le_two_mul_add (a b c : Canonical) :
    normSq (a - c) ≤ 2 * (normSq (a - b) + normSq (b - c)) := by
  have hRe : 0 ≤ ((a.re - b.re) - (b.re - c.re)) ^ 2 := sq_nonneg_direct _
  have hIm : 0 ≤ ((a.im - b.im) - (b.im - c.im)) ^ 2 := sq_nonneg_direct _
  have hSum := add_nonneg_rat hRe hIm
  have e : ((a.re - b.re) - (b.re - c.re)) ^ 2 + ((a.im - b.im) - (b.im - c.im)) ^ 2 =
      2 * (((a.re - b.re) ^ 2 + (a.im - b.im) ^ 2) + ((b.re - c.re) ^ 2 + (b.im - c.im) ^ 2)) -
      ((a.re - c.re) ^ 2 + (a.im - c.im) ^ 2) := by ring1
  rw [e] at hSum
  exact le_of_sub_nonneg_direct hSum

private theorem eval_gaussianPolynomial_real (P : CoordinatePolynomial) (r : Rational) :
    (gaussianPolynomial P).eval (realPoint r) = realPoint (P.eval r) :=
  eval_gaussianPolynomial P r

private theorem abs_le_sq_add_one (u : Rational) : -(u ^ 2 + 1) ≤ u ∧ u ≤ u ^ 2 + 1 := by
  have hUpper : ∀ x : Rational, x ≤ x ^ 2 + 1 := fun x => by
    have h1 : 0 ≤ (x - 1) ^ 2 := sq_nonneg_direct (x - 1)
    have h2 : 0 ≤ x ^ 2 + 1 := add_nonneg_rat (sq_nonneg_direct x) (by decide)
    have hSum := add_le_add_direct h1 h2
    have eL : (0 : Rational) + 0 = 0 := by decide
    have eR : (x - 1) ^ 2 + (x ^ 2 + 1) = 2 * ((x ^ 2 + 1) - x) := by ring1
    rw [eL, eR] at hSum
    have hH := mul_le_mul_of_nonneg_left_direct hSum (show (0 : Rational) ≤ (2 : Rational)⁻¹ by decide)
    have e1 : (2 : Rational)⁻¹ * 0 = 0 := by decide
    have e2 : (2 : Rational)⁻¹ * (2 * ((x ^ 2 + 1) - x)) = (x ^ 2 + 1) - x := by
      have h2 : (2 : Rational)⁻¹ * 2 = 1 := by decide
      calc (2 : Rational)⁻¹ * (2 * ((x ^ 2 + 1) - x))
          = ((2 : Rational)⁻¹ * 2) * ((x ^ 2 + 1) - x) := by ring1
        _ = 1 * ((x ^ 2 + 1) - x) := by rw [h2]
        _ = (x ^ 2 + 1) - x := by ring1
    rw [e1, e2] at hH
    exact le_of_sub_nonneg_direct hH
  refine ⟨?_, hUpper u⟩
  have hNeg := hUpper (-u)
  have eSq : (-u) ^ 2 + 1 = u ^ 2 + 1 := by ring1
  rw [eSq] at hNeg
  have hN := neg_le_neg_direct hNeg
  have eNN : -(-u) = u := by ring1
  rwa [eNN] at hN

/-- Compose two weak real-order bounds. -/
def weakTrans {x y z : CoherentNamed} (h1 : Weak x y) (h2 : Weak y z) : Weak x z :=
  (WeakThenWeak.build h1 h2).bound

/-- A strict real order excludes operational equivalence. -/
theorem strict_not_equiv {x y : CoherentNamed} (lt : Strict x y)
    (eq : NamedEquivalent x.name y.name) : False :=
  (lt.replaceSecond eq.symm).2.val.false_of_self

/-- A weak real order excludes strict order in the reverse direction. -/
theorem weak_not_strict_rev {x y : CoherentNamed} (w : Weak x y) (lt : Strict y x) : False :=
  match w with
  | .inl h => h.not_reverse ⟨lt⟩
  | .inr eq => strict_not_equiv lt eq.symm

/-- Compose a weak bound followed by a strict bound into a strict bound. -/
def strict_of_weak_strict {x y z : CoherentNamed} (w : Weak x y) (lt : Strict y z) : Strict x z :=
  match w with
  | .inl h => h.trans lt
  | .inr eq => (lt.replaceFirst eq.symm).2.val

/-- Compose a strict bound followed by a weak bound into a strict bound. -/
def strict_of_strict_weak {x y z : CoherentNamed} (lt : Strict x y) (w : Weak y z) : Strict x z :=
  match w with
  | .inl h => lt.trans h
  | .inr eq => (lt.replaceSecond eq).2.val

/-- Replace both endpoints of a strict order across operational equivalences. -/
def strict_replace_both {a a' b b' : CoherentNamed} (lt : Strict a b)
    (ea : NamedEquivalent a.name a'.name) (eb : NamedEquivalent b.name b'.name) :
    Strict a' b' :=
  ((lt.replaceFirst ea).2.val.replaceSecond eb).2.val

private def exactStrict {a b : Rational} (h : a < b) :
    Strict (Coherence.exact (realPoint a)) (Coherence.exact (realPoint b)) :=
  { firstState := (Coherence.exact (realPoint a)).name.state
    firstPersists := fun hv => hv
    secondState := (Coherence.exact (realPoint b)).name.state
    secondPersists := fun hv => hv
    gap := b - a
    positive := by
      have h1 := sub_lt_sub_right_direct h a
      have e : a - a = 0 := by ring1
      rwa [e] at h1
    lower := fun {x y} hx hy => by
      have hxEq : x = realPoint a := hx
      have hyEq : y = realPoint b := hy
      rw [hxEq, hyEq]
      exact le_refl _ }

/-! ### Homogenized Gaussian substitution, `residualOfZero`, and non-vanishing -/

/-- Coherent evaluation of `homogSubst M d A B` for ANY Gaussian polynomial `M` and Gaussian
polynomials `A, B`: whenever `A(x) ≃ y · B(x)` and `M.coeffs.length ≤ d + 1`,
`(homogSubst M d A B)(x) ≃ M(y) · B(x)^d`. -/
def homogSubst_gaussian_eval (M : CoefficientPolynomial) (d : Nat)
    (A B : CoefficientPolynomial) (hDeg : M.coeffs.length ≤ d + 1)
    {x y : CoherentNamed}
    (hRel : NamedEquivalent (Horner.polynomialEval A x).name
      (y.mul (Horner.polynomialEval B x)).name) :
    NamedEquivalent (Horner.polynomialEval (homogSubst M d A B) x).name
      ((Horner.polynomialEval M y).mul
        (Name.Coherent.Power.namedPower (Horner.polynomialEval B x) d)).name := by
  let sx := GeometricApproximation.ofNamed x.name
  let sy := GeometricApproximation.ofNamed y.name
  have eqX := CoherentEvaluation.named_agrees x
  have eqY := CoherentEvaluation.named_agrees y
  have evalAdd : ∀ (P Q : CoefficientPolynomial),
      NamedEquivalent (Horner.polynomialEval (P + Q) x).name
        ((Horner.polynomialEval P x).add (Horner.polynomialEval Q x)).name := fun P Q => by
    let eAdd := Evaluation.evaluate (P + Q) sx
    let eP := Evaluation.evaluate P sx
    let eQ := Evaluation.evaluate Q sx
    have hS : ∀ k, eAdd.sample k = (eP.add eQ).sample k := fun k => by
      change (P + Q).eval (sx.sample k) = P.eval (sx.sample k) + Q.eval (sx.sample k)
      exact DensePolynomial.eval_add P Q (sx.sample k)
    exact (CoherentEvaluation.evaluate_agrees (P + Q) x sx eqX).trans
      ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
        eAdd.toApproximation (eP.add eQ).toApproximation hS).toNamed.trans
        (CoherentEvaluation.add_agrees _ _ eP eQ
          (CoherentEvaluation.evaluate_agrees P x sx eqX)
          (CoherentEvaluation.evaluate_agrees Q x sx eqX)).symm)
  have evalMul : ∀ (P Q : CoefficientPolynomial),
      NamedEquivalent (Horner.polynomialEval (P * Q) x).name
        ((Horner.polynomialEval P x).mul (Horner.polynomialEval Q x)).name := fun P Q => by
    let eMul := Evaluation.evaluate (P * Q) sx
    let eP := Evaluation.evaluate P sx
    let eQ := Evaluation.evaluate Q sx
    have hS : ∀ k, eMul.sample k = (eP.mul eQ).sample k := fun k => by
      change (P * Q).eval (sx.sample k) = P.eval (sx.sample k) * Q.eval (sx.sample k)
      exact DensePolynomial.eval_mul P Q (sx.sample k)
    exact (CoherentEvaluation.evaluate_agrees (P * Q) x sx eqX).trans
      ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
        eMul.toApproximation (eP.mul eQ).toApproximation hS).toNamed.trans
        (CoherentEvaluation.mul_agrees _ _ eP eQ
          (CoherentEvaluation.evaluate_agrees P x sx eqX)
          (CoherentEvaluation.evaluate_agrees Q x sx eqX)).symm)
  have evalScale : ∀ (c : Canonical) (P : CoefficientPolynomial),
      NamedEquivalent (Horner.polynomialEval (DensePolynomial.scale c P) x).name
        ((Coherence.exact c).mul (Horner.polynomialEval P x)).name := fun c P => by
    let eSc := Evaluation.evaluate (DensePolynomial.scale c P) sx
    let eP := Evaluation.evaluate P sx
    have hS : ∀ k, eSc.sample k = ((GeometricApproximation.exact c).mul eP).sample k := fun k => by
      change (DensePolynomial.scale c P).eval (sx.sample k) = c * P.eval (sx.sample k)
      exact DensePolynomial.eval_scale c P (sx.sample k)
    exact (CoherentEvaluation.evaluate_agrees _ x sx eqX).trans
      ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
        eSc.toApproximation ((GeometricApproximation.exact c).mul eP).toApproximation hS).toNamed.trans
        (CoherentEvaluation.mul_agrees _ _ (GeometricApproximation.exact c) eP
          (CoherentEvaluation.exact_agrees c)
          (CoherentEvaluation.evaluate_agrees P x sx eqX)).symm)
  have evalConst : ∀ (c : Canonical),
      NamedEquivalent (Horner.polynomialEval (DensePolynomial.constant c) x).name
        (Coherence.exact c).name := fun c => by
    let eC := Evaluation.evaluate (DensePolynomial.constant c) sx
    have hS : ∀ k, eC.sample k = (GeometricApproximation.exact c).sample k := fun k => by
      change (DensePolynomial.constant c).eval (sx.sample k) = c
      exact DensePolynomial.eval_constant c (sx.sample k)
    exact (CoherentEvaluation.evaluate_agrees _ x sx eqX).trans
      ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
        eC.toApproximation (GeometricApproximation.exact c).toApproximation hS).toNamed.trans
        (CoherentEvaluation.exact_agrees c).symm)
  have evalPow : ∀ n,
      NamedEquivalent (Horner.polynomialEval (power B n) x).name
        (Name.Coherent.Power.namedPower (Horner.polynomialEval B x) n).name := fun n => by
    induction n with
    | zero => exact evalConst 1
    | succ m ih =>
      exact (evalMul (power B m) B).trans
        (coherentMul_respects _ _ _ _ ih (NamedEquivalent.refl _))
  have stepAlg : ∀ (v b : CoherentNamed) (j : Nat) (c : Canonical),
      NamedEquivalent
        (((v.mul (Name.Coherent.Power.namedPower b j)).mul (y.mul b)).add
          ((Coherence.exact c).mul (Name.Coherent.Power.namedPower b (j + 1)))).name
        (((v.mul y).add (Coherence.exact c)).mul
          (Name.Coherent.Power.namedPower b (j + 1))).name := fun v b j c => by
    let sv := GeometricApproximation.ofNamed v.name
    let sb := GeometricApproximation.ofNamed b.name
    have ev := CoherentEvaluation.named_agrees v
    have eb := CoherentEvaluation.named_agrees b
    have hPowAg : ∀ n, NamedEquivalent (Name.Coherent.Power.namedPower b n).name
        (CoherentEvaluation.powerSource sb n).toApproximation.toNamed := fun n => by
      induction n with
      | zero => exact CoherentEvaluation.exact_agrees 1
      | succ m ih => exact CoherentEvaluation.mul_agrees _ _ _ _ ih eb
    let pbj := CoherentEvaluation.powerSource sb j
    let pbj1 := CoherentEvaluation.powerSource sb (j + 1)
    let lhsSrc := ((sv.mul pbj).mul (sy.mul sb)).add ((GeometricApproximation.exact c).mul pbj1)
    let rhsSrc := ((sv.mul sy).add (GeometricApproximation.exact c)).mul pbj1
    have hLhs := CoherentEvaluation.add_agrees _ _ _ _
      (CoherentEvaluation.mul_agrees _ _ _ _
        (CoherentEvaluation.mul_agrees _ _ _ _ ev (hPowAg j))
        (CoherentEvaluation.mul_agrees _ _ _ _ eqY eb))
      (CoherentEvaluation.mul_agrees _ _ _ _ (CoherentEvaluation.exact_agrees c) (hPowAg (j + 1)))
    have hRhs := CoherentEvaluation.mul_agrees _ _ _ _
      (CoherentEvaluation.add_agrees _ _ _ _
        (CoherentEvaluation.mul_agrees _ _ _ _ ev eqY)
        (CoherentEvaluation.exact_agrees c))
      (hPowAg (j + 1))
    have hS : ∀ k, lhsSrc.sample k = rhsSrc.sample k := fun k => by
      dsimp only [lhsSrc, rhsSrc, pbj, pbj1]
      rw [GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
          GeometricApproximation.mul_sample, GeometricApproximation.mul_sample,
          GeometricApproximation.mul_sample, GeometricApproximation.mul_sample,
          GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
          GeometricApproximation.exact_sample, CoherentEvaluation.powerSource_sample,
          CoherentEvaluation.powerSource_sample, pow_succ]
      ring1
    exact hLhs.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
      lhsSrc.toApproximation rhsSrc.toApproximation hS).toNamed.trans hRhs.symm)
  have hornerEq : ∀ (cs : List Canonical) (acc powB : CoefficientPolynomial) (v : CoherentNamed) (j : Nat),
      NamedEquivalent (Horner.polynomialEval acc x).name
        (v.mul (Name.Coherent.Power.namedPower (Horner.polynomialEval B x) j)).name →
      NamedEquivalent (Horner.polynomialEval powB x).name
        (Name.Coherent.Power.namedPower (Horner.polynomialEval B x) (j + 1)).name →
      NamedEquivalent (Horner.polynomialEval (homogHorner A B acc powB cs) x).name
        ((Horner.horner y v cs).mul
          (Name.Coherent.Power.namedPower (Horner.polynomialEval B x) (j + cs.length))).name := by
    intro cs
    induction cs with
    | nil =>
      intro acc _ v j hAcc _
      change NamedEquivalent (Horner.polynomialEval acc x).name
        (v.mul (Name.Coherent.Power.namedPower (Horner.polynomialEval B x) (j + 0))).name
      rw [Nat.add_zero]; exact hAcc
    | cons c rest ih =>
      intro acc powB v j hAcc hPow
      dsimp only [homogHorner, Horner.horner]
      let bCh := Horner.polynomialEval B x
      let v' := (v.mul y).add (Coherence.exact c)
      have hL : NamedEquivalent (Horner.polynomialEval (acc * A) x).name
          ((v.mul (Name.Coherent.Power.namedPower bCh j)).mul (y.mul bCh)).name :=
        (evalMul acc A).trans (coherentMul_respects _ _ _ _ hAcc hRel)
      have hR : NamedEquivalent (Horner.polynomialEval (DensePolynomial.scale c powB) x).name
          ((Coherence.exact c).mul (Name.Coherent.Power.namedPower bCh (j + 1))).name :=
        (evalScale c powB).trans (coherentMul_respects _ _ _ _ (NamedEquivalent.refl _) hPow)
      have hAcc' : NamedEquivalent (Horner.polynomialEval (acc * A + DensePolynomial.scale c powB) x).name
          (v'.mul (Name.Coherent.Power.namedPower bCh (j + 1))).name :=
        ((evalAdd (acc * A) (DensePolynomial.scale c powB)).trans
          (coherentAdd_respects _ _ _ _ hL hR)).trans (stepAlg v bCh j c)
      have hPow' : NamedEquivalent (Horner.polynomialEval (powB * B) x).name
          (Name.Coherent.Power.namedPower bCh (j + 1 + 1)).name :=
        (evalMul powB B).trans (coherentMul_respects _ _ _ _ hPow (NamedEquivalent.refl _))
      have hStep := ih _ _ v' (j + 1) hAcc' hPow'
      have hLen : j + 1 + rest.length = j + (c :: rest).length := by
        change j + 1 + rest.length = j + (rest.length + 1); omega0
      rw [hLen] at hStep
      exact hStep
  unfold homogSubst
  cases hC : M.coeffs with
  | nil =>
    have hZeroL : NamedEquivalent (Horner.polynomialEval 0 x).name (Coherence.exact 0).name :=
      NamedEquivalent.refl _
    have hZeroR : NamedEquivalent (Horner.polynomialEval M y).name (Coherence.exact 0).name := by
      unfold Horner.polynomialEval; rw [hC]; exact NamedEquivalent.refl _
    let sb := GeometricApproximation.ofNamed (Name.Coherent.Power.namedPower (Horner.polynomialEval B x) d).name
    have hMul0 : NamedEquivalent
        ((Coherence.exact 0).mul (Name.Coherent.Power.namedPower (Horner.polynomialEval B x) d)).name
        (Coherence.exact 0).name := by
      have hAg := CoherentEvaluation.mul_agrees _ _ (GeometricApproximation.exact 0) sb
        (CoherentEvaluation.exact_agrees 0) (CoherentEvaluation.named_agrees _)
      have hS : ∀ k, ((GeometricApproximation.exact 0).mul sb).sample k =
          (GeometricApproximation.exact 0).sample k := fun k => by
        rw [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample, zero_mul]
      exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
        (CoherentEvaluation.exact_agrees 0).symm)
    exact hZeroL.trans (hMul0.symm.trans (coherentMul_respects _ _ _ _ hZeroR.symm (NamedEquivalent.refl _)))
  | cons c cs =>
    rw [hC] at hDeg
    have hCsLe : cs.length ≤ d := by change cs.length + 1 ≤ d + 1 at hDeg; omega0
    have hAcc0 : NamedEquivalent (Horner.polynomialEval (DensePolynomial.constant c) x).name
        ((Coherence.exact c).mul (Name.Coherent.Power.namedPower (Horner.polynomialEval B x) 0)).name := by
      have hMul1 : NamedEquivalent ((Coherence.exact c).mul (Coherence.exact 1)).name
          (Coherence.exact c).name := by
        have hAg := CoherentEvaluation.mul_agrees _ _ (GeometricApproximation.exact c)
          (GeometricApproximation.exact 1) (CoherentEvaluation.exact_agrees c) (CoherentEvaluation.exact_agrees 1)
        have hS : ∀ k, ((GeometricApproximation.exact c).mul (GeometricApproximation.exact 1)).sample k =
            (GeometricApproximation.exact c).sample k := fun k => by
          rw [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample,
              GeometricApproximation.exact_sample, mul_one]
        exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
          (CoherentEvaluation.exact_agrees c).symm)
      exact (evalConst c).trans hMul1.symm
    have hPow0 : NamedEquivalent (Horner.polynomialEval B x).name
        (Name.Coherent.Power.namedPower (Horner.polynomialEval B x) 1).name := by
      change NamedEquivalent (Horner.polynomialEval B x).name
        ((Coherence.exact 1).mul (Horner.polynomialEval B x)).name
      let sb := GeometricApproximation.ofNamed (Horner.polynomialEval B x).name
      have eb := CoherentEvaluation.named_agrees (Horner.polynomialEval B x)
      have hAg := CoherentEvaluation.mul_agrees _ _ (GeometricApproximation.exact 1) sb
        (CoherentEvaluation.exact_agrees 1) eb
      have hS : ∀ k, ((GeometricApproximation.exact 1).mul sb).sample k = sb.sample k := fun k => by
        rw [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample, one_mul]
      exact eb.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.symm.trans hAg.symm)
    have hRaw := hornerEq cs (DensePolynomial.constant c) B (Coherence.exact c) 0 hAcc0 hPow0
    rw [Nat.zero_add] at hRaw
    have hFirst : NamedEquivalent (Horner.horner y (Coherence.exact c) cs).name
        (Horner.polynomialEval M y).name := by
      have h0c : NamedEquivalent (Coherence.exact c).name
          (((Coherence.exact 0).mul y).add (Coherence.exact c)).name := by
        have hAg := CoherentEvaluation.add_agrees _ _ _ _
          (CoherentEvaluation.mul_agrees _ _ (GeometricApproximation.exact 0) sy
            (CoherentEvaluation.exact_agrees 0) eqY)
          (CoherentEvaluation.exact_agrees c)
        have hS : ∀ k, (((GeometricApproximation.exact 0).mul sy).add
            (GeometricApproximation.exact c)).sample k =
            (GeometricApproximation.exact c).sample k := fun k => by
          rw [GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
              GeometricApproximation.exact_sample, GeometricApproximation.exact_sample, zero_mul, zero_add]
        exact (CoherentEvaluation.exact_agrees c).trans
          ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.symm.trans hAg.symm)
      have hornerAcc : ∀ (ls : List Canonical) (a1 a2 : CoherentNamed),
          NamedEquivalent a1.name a2.name →
          NamedEquivalent (Horner.horner y a1 ls).name (Horner.horner y a2 ls).name := by
        intro ls
        induction ls with
        | nil => intro _ _ h; exact h
        | cons z zs ih =>
          intro a1 a2 hA
          exact ih _ _ (coherentAdd_respects _ _ _ _
            (coherentMul_respects a1 a2 y y hA (NamedEquivalent.refl _)) (NamedEquivalent.refl _))
      have hM : Horner.polynomialEval M y =
          Horner.horner y (((Coherence.exact 0).mul y).add (Coherence.exact c)) cs := by
        unfold Horner.polynomialEval; rw [hC]; rfl
      rw [hM]
      exact hornerAcc cs _ _ h0c
    have hRawM : NamedEquivalent (Horner.polynomialEval (homogHorner A B (DensePolynomial.constant c) B cs) x).name
        ((Horner.polynomialEval M y).mul (Name.Coherent.Power.namedPower (Horner.polynomialEval B x) cs.length)).name :=
      hRaw.trans (coherentMul_respects _ _ _ _ hFirst (NamedEquivalent.refl _))
    have hMul : NamedEquivalent
        (Horner.polynomialEval (homogHorner A B (DensePolynomial.constant c) B cs * power B (d - cs.length)) x).name
        (((Horner.polynomialEval M y).mul
          (Name.Coherent.Power.namedPower (Horner.polynomialEval B x) cs.length)).mul
          (Name.Coherent.Power.namedPower (Horner.polynomialEval B x) (d - cs.length))).name :=
      (evalMul _ (power B (d - cs.length))).trans
        (coherentMul_respects _ _ _ _ hRawM (evalPow (d - cs.length)))
    let sr := GeometricApproximation.ofNamed (Horner.polynomialEval M y).name
    let sb := GeometricApproximation.ofNamed (Horner.polynomialEval B x).name
    have hPowAg : ∀ n, NamedEquivalent (Name.Coherent.Power.namedPower (Horner.polynomialEval B x) n).name
        (CoherentEvaluation.powerSource sb n).toApproximation.toNamed := fun n => by
      induction n with
      | zero => exact CoherentEvaluation.exact_agrees 1
      | succ m ih => exact CoherentEvaluation.mul_agrees _ _ _ _ ih (CoherentEvaluation.named_agrees _)
    have hLhs := CoherentEvaluation.mul_agrees _ _ _ _
      (CoherentEvaluation.mul_agrees (Horner.polynomialEval M y) _ sr _
        (CoherentEvaluation.named_agrees (Horner.polynomialEval M y)) (hPowAg cs.length))
      (hPowAg (d - cs.length))
    have hRhs := CoherentEvaluation.mul_agrees (Horner.polynomialEval M y) _ sr _
      (CoherentEvaluation.named_agrees (Horner.polynomialEval M y)) (hPowAg d)
    have hS : ∀ k, ((sr.mul (CoherentEvaluation.powerSource sb cs.length)).mul
        (CoherentEvaluation.powerSource sb (d - cs.length))).sample k =
        (sr.mul (CoherentEvaluation.powerSource sb d)).sample k := fun k => by
      rw [GeometricApproximation.mul_sample, GeometricApproximation.mul_sample,
          GeometricApproximation.mul_sample, CoherentEvaluation.powerSource_sample,
          CoherentEvaluation.powerSource_sample, CoherentEvaluation.powerSource_sample,
          mul_assoc, ← pow_add, Nat.add_sub_of_le hCsLe]
    exact hMul.trans (hLhs.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
      hRhs.symm))

/-- Build a quantitative `Residual H r` from ANY operational vanishing proof `H(r) ≃ 0`
and positive degree `0 < H.natDegree`. -/
def residualOfZero (H : CoefficientPolynomial) (degPos : 0 < H.natDegree)
    {r : CoherentNamed}
    (hZero : NamedEquivalent (Horner.polynomialEval H r).name (Coherence.exact 0).name) :
    Residual H r := by
  let src := GeometricApproximation.ofNamed r.name
  have srcEq := CoherentEvaluation.named_agrees r
  let evalSrc := Evaluation.evaluate H src
  have evalAg := CoherentEvaluation.evaluate_agrees H r src srcEq
  let eqZero : Equivalent evalSrc.toApproximation (GeometricApproximation.exact 0).toApproximation :=
    Equivalent.trans (Equivalent.toNamed_sampling evalSrc.toApproximation).symm
      (Equivalent.trans (evalAg.symm.trans (hZero.trans (CoherentEvaluation.exact_agrees 0)))
        (Equivalent.toNamed_sampling (GeometricApproximation.exact 0).toApproximation))
  let cmp (idx : Nat) := eqZero.compare idx idx (quarterRadius 1 idx) (quarterRadius_pos (by decide) idx)
  have errNonneg : 0 ≤ 4 * src.errorScale := mul_nonneg_direct (by decide) src.errorScale_nonneg
  let picked : GeometricApproximation :=
    { sample := fun idx => src.sample (cmp idx).leftIndex
      errorScale := 4 * src.errorScale
      errorScale_nonneg := errNonneg
      later_close := fun {i j} hij => by
        have h1 := src.later_close (cmp i).left_ge
        have h2 := src.later_close (Nat.le_trans hij (cmp j).left_ge)
        have hTri := normSq_sub_le_two_mul_add
          (src.sample (cmp j).leftIndex) (src.sample i) (src.sample (cmp i).leftIndex)
        have hSym : normSq (src.sample i - src.sample (cmp i).leftIndex) =
            normSq (src.sample (cmp i).leftIndex - src.sample i) := by
          have e : src.sample i - src.sample (cmp i).leftIndex =
              -(src.sample (cmp i).leftIndex - src.sample i) := by ring1
          rw [e]; exact Gaussian.Norm.Basic.normSq_neg _
        rw [hSym] at hTri
        have hSum := mul_le_mul_of_nonneg_left_direct (add_le_add_direct h2 h1) (by decide : (0 : Rational) ≤ 2)
        have hEq : 2 * (quarterRadius src.errorScale i + quarterRadius src.errorScale i) =
            quarterRadius (4 * src.errorScale) i := by
          rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]; ring1
        exact hTri.trans (hEq ▸ hSum)
      centerBound := src.centerBound
      centerBound_nonneg := src.centerBound_nonneg
      sample_bounded := fun idx => src.sample_bounded (cmp idx).leftIndex }
  have pickedEq : NamedEquivalent r.name picked.toApproximation.toNamed := by
    have eqSub : Equivalent src.toApproximation picked.toApproximation :=
      { compare := fun l rStart eps epsPos => by
          let k := Nat.max l (Nat.max rStart (src.toApproximation.refineIndex 0 (eps / 4)
            (div_pos_direct epsPos (by decide))))
          exact
            { leftIndex := k
              rightIndex := k
              left_ge := nat_le_max_left _ _
              right_ge := Nat.le_trans (nat_le_max_left _ _) (nat_le_max_right _ _)
              close := fun {i j} hi hj => by
                have hRefLe : src.toApproximation.refineIndex 0 (eps / 4)
                    (div_pos_direct epsPos (by decide)) ≤ k :=
                  Nat.le_trans (nat_le_max_right _ _) (nat_le_max_right _ _)
                have hQ : quarterRadius src.errorScale k < eps / 4 :=
                  (quarterRadius_antitone src.errorScale_nonneg hRefLe).trans_lt
                    (src.toApproximation.refineIndex_accurate 0 (eps / 4) (div_pos_direct epsPos (by decide)))
                have h1 := src.later_close hi
                have h2 := src.later_close (Nat.le_trans hj (cmp j).left_ge)
                have hTri := normSq_sub_le_two_mul_add
                  (src.sample i) (src.sample k) (src.sample (cmp j).leftIndex)
                have hSym : normSq (src.sample k - src.sample (cmp j).leftIndex) =
                    normSq (src.sample (cmp j).leftIndex - src.sample k) := by
                  have e : src.sample k - src.sample (cmp j).leftIndex =
                      -(src.sample (cmp j).leftIndex - src.sample k) := by ring1
                  rw [e]; exact Gaussian.Norm.Basic.normSq_neg _
                rw [hSym] at hTri
                have hSum := mul_le_mul_of_nonneg_left_direct (add_le_add_direct h1 h2)
                  (by decide : (0 : Rational) ≤ 2)
                have hLt : 2 * (quarterRadius src.errorScale k + quarterRadius src.errorScale k) < eps := by
                  have hS := add_lt_add_direct hQ hQ
                  have hM := mul_lt_mul_of_pos_left_direct (by decide : (0 : Rational) < 2) hS
                  have eR : 2 * (eps / 4 + eps / 4) = eps := by
                    rw [Fraction.Field.div_eq_mul_inv_direct]
                    have h4 : (2 : Rational) * ((4 : Rational)⁻¹ + (4 : Rational)⁻¹) = 1 := by decide
                    calc 2 * (eps * (4 : Rational)⁻¹ + eps * (4 : Rational)⁻¹)
                        = eps * (2 * ((4 : Rational)⁻¹ + (4 : Rational)⁻¹)) := by ring1
                      _ = eps * 1 := by rw [h4]
                      _ = eps := by ring1
                  rwa [eR] at hM
                exact (hTri.trans hSum).trans_lt hLt } }
    exact srcEq.trans eqSub.toNamed
  exact Residual.ofGeometric degPos picked pickedEq 1 (by decide) (fun idx => by
    have hClose := (cmp idx).close (Nat.le_refl _) (Nat.le_refl _)
    have hEvalClose : normSq (H.eval (src.sample (cmp idx).leftIndex) - 0) < quarterRadius 1 idx := hClose
    have e : H.eval (src.sample (cmp idx).leftIndex) - 0 = H.eval (picked.sample idx) := by
      change H.eval (src.sample (cmp idx).leftIndex) - 0 = H.eval (src.sample (cmp idx).leftIndex)
      ring1
    rw [e] at hEvalClose
    exact hEvalClose.le)

/-- Construct a rational `Bounds` strictly enclosing two operationally real channels `u` and `v`. -/
def enclosingSpan {u v : CoherentNamed}
    (uReal : NamedEquivalent u.name u.conj.name)
    (vReal : NamedEquivalent v.name v.conj.name) :
    Σ (span : Bounds),
      Strict (Coherence.exact (realPoint span.lower)) u ×
      Strict v (Coherence.exact (realPoint span.upper)) := by
  let su := RealProjection.source u
  let sv := RealProjection.source v
  let eqU := RealProjection.equivalent u uReal
  let eqV := RealProjection.equivalent v vReal
  let R := su.centerBound + sv.centerBound + 3
  have hRPos : 0 < R :=
    add_pos_of_nonneg_of_pos_direct (add_nonneg_rat su.centerBound_nonneg sv.centerBound_nonneg) (by decide)
  have hLoLeHi : -R ≤ R := by
    have hNeg := neg_lt_neg_direct hRPos
    have e0 : -(0 : Rational) = 0 := by decide
    rw [e0] at hNeg
    exact hNeg.le.trans hRPos.le
  let span : Bounds := ⟨-R, R, hLoLeHi⟩
  have hLoStrict : Strict (Coherence.exact (realPoint (-R)))
      (CoherentNamed.ofApproximation su.toApproximation) :=
    { firstState := (Coherence.exact (realPoint (-R))).name.state
      firstPersists := fun hv => hv
      secondState := (0 : Nat)
      secondPersists := fun hv => hv
      gap := 1
      positive := by decide
      lower := fun {a b} ha hb => by
        have haEq : a = realPoint (-R) := ha
        obtain ⟨m, _, hbEq⟩ := hb
        have hSq : (su.sample m).re ^ 2 ≤ su.centerBound :=
          (re_sq_le_normSq (su.sample m)).trans (su.sample_bounded m)
        have hLow : -(su.centerBound + 1) ≤ (su.sample m).re :=
          (neg_le_neg_direct (add_le_add_right_direct hSq 1)).trans (abs_le_sq_add_one (su.sample m).re).1
        rw [haEq, hbEq]
        change 1 ≤ (su.sample m).re - (-R)
        have h1 : 1 ≤ -(su.centerBound + 1) - (-R) := by
          have e : -(su.centerBound + 1) - (-R) = sv.centerBound + 2 := by dsimp only [R]; ring1
          rw [e]
          have h := add_le_add_direct sv.centerBound_nonneg (show (1 : Rational) ≤ 2 by decide)
          have eL : (0 : Rational) + 1 = 1 := by decide
          rwa [eL] at h
        exact h1.trans (sub_le_sub_right_direct hLow (-R)) }
  have hHiStrict : Strict (CoherentNamed.ofApproximation sv.toApproximation)
      (Coherence.exact (realPoint R)) :=
    { firstState := (0 : Nat)
      firstPersists := fun hv => hv
      secondState := (Coherence.exact (realPoint R)).name.state
      secondPersists := fun hv => hv
      gap := 1
      positive := by decide
      lower := fun {a b} ha hb => by
        obtain ⟨m, _, haEq⟩ := ha
        have hbEq : b = realPoint R := hb
        have hSq : (sv.sample m).re ^ 2 ≤ sv.centerBound :=
          (re_sq_le_normSq (sv.sample m)).trans (sv.sample_bounded m)
        have hUp : (sv.sample m).re ≤ sv.centerBound + 1 :=
          (abs_le_sq_add_one (sv.sample m).re).2.trans (add_le_add_right_direct hSq 1)
        rw [haEq, hbEq]
        change 1 ≤ R - (sv.sample m).re
        have h1 : 1 ≤ R - (sv.centerBound + 1) := by
          have e : R - (sv.centerBound + 1) = su.centerBound + 2 := by dsimp only [R]; ring1
          rw [e]
          have h := add_le_add_direct su.centerBound_nonneg (show (1 : Rational) ≤ 2 by decide)
          have eL : (0 : Rational) + 1 = 1 := by decide
          rwa [eL] at h
        exact h1.trans (sub_le_sub_left_direct hUp R) }
  exact ⟨span, (hLoStrict.replaceSecond eqU.symm).2.val, (hHiStrict.replaceFirst eqV.symm).2.val⟩

/-- Extract a rational point `q` strictly between two operationally real channels `a < b`. -/
private def rationalBetween {a b : CoherentNamed}
    (aReal : NamedEquivalent a.name a.conj.name)
    (bReal : NamedEquivalent b.name b.conj.name)
    (ab : Strict a b) :
    Σ (q : Rational),
      Strict a (Coherence.exact (realPoint q)) ×
      Strict (Coherence.exact (realPoint q)) b := by
  let sa := RealProjection.source a
  let sb := RealProjection.source b
  let eqA := RealProjection.equivalent a aReal
  let eqB := RealProjection.equivalent b bReal
  let ab1 := (ab.replaceFirst (target := CoherentNamed.ofApproximation sa.toApproximation) eqA).2.val
  let abP := (ab1.replaceSecond (target := CoherentNamed.ofApproximation sb.toApproximation) eqB).2.val
  let g := abP.gap
  have gPos : 0 < g := abP.positive
  have ePos : 0 < g / 8 := div_pos_direct gPos (by decide)
  let tol := (g / 8) ^ 2
  have tolPos : 0 < tol := pow_pos_direct ePos 2
  let kA := sa.toApproximation.refineIndex 0 tol tolPos
  let kB := sb.toApproximation.refineIndex 0 tol tolPos
  let k0 : Nat := Nat.max (Nat.max (show Nat from abP.firstState) (show Nat from abP.secondState))
    (Nat.max kA kB)
  let ra := (sa.sample k0).re
  let rb := (sb.sample k0).re
  let q := (ra + rb) / 2
  have hDiff : g ≤ rb - ra := by
    have h := abP.lower ⟨k0, Nat.le_trans (nat_le_max_left _ _) (nat_le_max_left _ _), rfl⟩
      ⟨k0, Nat.le_trans (nat_le_max_right _ _) (nat_le_max_left _ _), rfl⟩
    exact h
  have hKALe : kA ≤ k0 := Nat.le_trans (nat_le_max_left kA kB) (nat_le_max_right _ _)
  have hKBLe : kB ≤ k0 := Nat.le_trans (nat_le_max_right kA kB) (nat_le_max_right _ _)
  have hAProj : Strict (CoherentNamed.ofApproximation sa.toApproximation) (Coherence.exact (realPoint q)) :=
    { firstState := k0
      firstPersists := fun ⟨m, _, hm⟩ => ⟨m, Nat.zero_le m, hm⟩
      secondState := (Coherence.exact (realPoint q)).name.state
      secondPersists := fun hv => hv
      gap := g / 4
      positive := div_pos_direct gPos (by decide)
      lower := fun {vx vy} hvx hvy => by
        obtain ⟨m, hm, hvxEq⟩ := hvx
        have hvyEq : vy = realPoint q := hvy
        have hQ : quarterRadius sa.errorScale k0 < tol :=
          (quarterRadius_antitone sa.errorScale_nonneg hKALe).trans_lt
            (sa.toApproximation.refineIndex_accurate 0 tol tolPos)
        have hSq : ((sa.sample m).re - ra) ^ 2 ≤ (g / 8) ^ 2 :=
          (re_sub_sq_le_basic_normSq (sa.sample m) (sa.sample k0)).trans ((sa.later_close hm).trans hQ.le)
        have hErr : (sa.sample m).re - ra ≤ g / 8 :=
          (Rat.Bounds.Square.signed_bounds_of_sq_le_sq ePos.le hSq).2
        rw [hvxEq, hvyEq]
        change g / 4 ≤ q - (sa.sample m).re
        have hHalf : g / 2 ≤ q - ra := by
          have hMul := mul_le_mul_of_nonneg_right_direct hDiff (show (0 : Rational) ≤ (2 : Rational)⁻¹ by decide)
          have eL : g * (2 : Rational)⁻¹ = g / 2 := (Fraction.Field.div_eq_mul_inv_direct g 2).symm
          have eR : (rb - ra) * (2 : Rational)⁻¹ = q - ra := by
            dsimp only [q]; rw [Fraction.Field.div_eq_mul_inv_direct]
            have h2 : (2 : Rational)⁻¹ + (2 : Rational)⁻¹ = 1 := by decide
            calc (rb - ra) * (2 : Rational)⁻¹
                = (ra + rb) * (2 : Rational)⁻¹ - ra * ((2 : Rational)⁻¹ + (2 : Rational)⁻¹) := by ring1
              _ = (ra + rb) * (2 : Rational)⁻¹ - ra * 1 := by rw [h2]
              _ = (ra + rb) * (2 : Rational)⁻¹ - ra := by ring1
          rwa [eL, eR] at hMul
        have hSub := sub_le_sub_direct hHalf hErr
        have hGe : g / 4 ≤ g / 2 - g / 8 := by
          rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
              Fraction.Field.div_eq_mul_inv_direct]
          have hC : (4 : Rational)⁻¹ ≤ (2 : Rational)⁻¹ - (8 : Rational)⁻¹ := by decide
          have hM := mul_le_mul_of_nonneg_left_direct hC gPos.le
          have eR : g * ((2 : Rational)⁻¹ - (8 : Rational)⁻¹) = g * (2 : Rational)⁻¹ - g * (8 : Rational)⁻¹ := by ring1
          rwa [eR] at hM
        have eR : (q - ra) - ((sa.sample m).re - ra) = q - (sa.sample m).re := by ring1
        rw [eR] at hSub
        exact hGe.trans hSub }
  have hBProj : Strict (Coherence.exact (realPoint q)) (CoherentNamed.ofApproximation sb.toApproximation) :=
    { firstState := (Coherence.exact (realPoint q)).name.state
      firstPersists := fun hv => hv
      secondState := k0
      secondPersists := fun ⟨m, _, hm⟩ => ⟨m, Nat.zero_le m, hm⟩
      gap := g / 4
      positive := div_pos_direct gPos (by decide)
      lower := fun {vx vy} hvx hvy => by
        have hvxEq : vx = realPoint q := hvx
        obtain ⟨m, hm, hvyEq⟩ := hvy
        have hQ : quarterRadius sb.errorScale k0 < tol :=
          (quarterRadius_antitone sb.errorScale_nonneg hKBLe).trans_lt
            (sb.toApproximation.refineIndex_accurate 0 tol tolPos)
        have hSq : (rb - (sb.sample m).re) ^ 2 ≤ (g / 8) ^ 2 := by
          have hSym : (rb - (sb.sample m).re) ^ 2 = ((sb.sample m).re - rb) ^ 2 := by ring1
          rw [hSym]
          exact (re_sub_sq_le_basic_normSq (sb.sample m) (sb.sample k0)).trans ((sb.later_close hm).trans hQ.le)
        have hErr : rb - (sb.sample m).re ≤ g / 8 :=
          (Rat.Bounds.Square.signed_bounds_of_sq_le_sq ePos.le hSq).2
        rw [hvxEq, hvyEq]
        change g / 4 ≤ (sb.sample m).re - q
        have hHalf : g / 2 ≤ rb - q := by
          have hMul := mul_le_mul_of_nonneg_right_direct hDiff (show (0 : Rational) ≤ (2 : Rational)⁻¹ by decide)
          have eL : g * (2 : Rational)⁻¹ = g / 2 := (Fraction.Field.div_eq_mul_inv_direct g 2).symm
          have eR : (rb - ra) * (2 : Rational)⁻¹ = rb - q := by
            dsimp only [q]; rw [Fraction.Field.div_eq_mul_inv_direct]
            have h2 : (2 : Rational)⁻¹ + (2 : Rational)⁻¹ = 1 := by decide
            calc (rb - ra) * (2 : Rational)⁻¹
                = rb * ((2 : Rational)⁻¹ + (2 : Rational)⁻¹) - (ra + rb) * (2 : Rational)⁻¹ := by ring1
              _ = rb * 1 - (ra + rb) * (2 : Rational)⁻¹ := by rw [h2]
              _ = rb - (ra + rb) * (2 : Rational)⁻¹ := by ring1
          rwa [eL, eR] at hMul
        have hSub := sub_le_sub_direct hHalf hErr
        have hGe : g / 4 ≤ g / 2 - g / 8 := by
          rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
              Fraction.Field.div_eq_mul_inv_direct]
          have hC : (4 : Rational)⁻¹ ≤ (2 : Rational)⁻¹ - (8 : Rational)⁻¹ := by decide
          have hM := mul_le_mul_of_nonneg_left_direct hC gPos.le
          have eR : g * ((2 : Rational)⁻¹ - (8 : Rational)⁻¹) = g * (2 : Rational)⁻¹ - g * (8 : Rational)⁻¹ := by ring1
          rwa [eR] at hM
        have eR : (rb - q) - (rb - (sb.sample m).re) = (sb.sample m).re - q := by ring1
        rw [eR] at hSub
        exact hGe.trans hSub }
  exact ⟨q, (hAProj.replaceFirst eqA.symm).2.val, (hBProj.replaceSecond eqB.symm).2.val⟩

/-- Scan `0 .. k - 1` for a grid point where `M` does not vanish. -/
private def scanGrid (M : CoefficientPolynomial) (gridPt : Nat → Rational) :
    (k : Nat) → Option (Σ (j : Nat), PLift (j < k ∧ M.eval (realPoint (gridPt j)) ≠ 0))
  | 0 => none
  | k + 1 =>
    if hNe : M.eval (realPoint (gridPt k)) ≠ 0 then
      some ⟨k, ⟨⟨Nat.lt_succ_self k, hNe⟩⟩⟩
    else
      match scanGrid M gridPt k with
      | some ⟨j, ⟨hj, hJNe⟩⟩ => some ⟨j, ⟨⟨Nat.lt_succ_of_lt hj, hJNe⟩⟩⟩
      | none => none

private theorem scanGrid_none_all (M : CoefficientPolynomial) (gridPt : Nat → Rational) :
    ∀ k, scanGrid M gridPt k = none → ∀ j, j < k → M.eval (realPoint (gridPt j)) = 0
  | 0, _, j, hj => False.elim (Nat.not_lt_zero j hj)
  | m + 1, hNone, j, hj => by
    dsimp only [scanGrid] at hNone
    split at hNone
    · cases hNone
    · rename_i hZero
      have hEqM : M.eval (realPoint (gridPt m)) = 0 := by
        cases hD : decide (M.eval (realPoint (gridPt m)) = 0) with
        | true => exact of_decide_eq_true hD
        | false => exact False.elim (hZero (of_decide_eq_false hD))
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with
      | inl hJ => rw [hJ]; exact hEqM
      | inr hLt =>
        cases hPrev : scanGrid M gridPt m with
        | some p => rw [hPrev] at hNone; cases hNone
        | none => exact scanGrid_none_all M gridPt m hPrev j hLt

/-- Find a rational `y0` strictly between `a < b` where a nonzero Gaussian polynomial `M` does not vanish. -/
private def findNonrootInOpen (M : CoefficientPolynomial) (hNz : M.isZero = false)
    {a b : CoherentNamed} (aReal : NamedEquivalent a.name a.conj.name)
    (bReal : NamedEquivalent b.name b.conj.name) (ab : Strict a b) :
    Σ (q : Rational),
      Strict a (Coherence.exact (realPoint q)) ×
      Strict (Coherence.exact (realPoint q)) b ×
      PLift (M.eval (realPoint q) ≠ 0) := by
  let ⟨q1, aLtQ1, q1LtB⟩ := rationalBetween aReal bReal ab
  let ⟨q2, q1LtQ2, q2LtB⟩ := rationalBetween (exactReal q1) bReal q1LtB
  have hQ1LtQ2 : q1 < q2 := by
    have h := q1LtQ2.lower (by change _ = _; rfl) (by change _ = _; rfl)
    change q1LtQ2.gap ≤ q2 - q1 at h
    have hPos : 0 < q2 - q1 := q1LtQ2.positive.trans_le h
    have hA := add_lt_add_right_direct hPos q1
    have eL : (0 : Rational) + q1 = q1 := by ring1
    have eR : (q2 - q1) + q1 = q2 := by ring1
    rwa [eL, eR] at hA
  let N : Nat := M.degreeCount
  let step : Rational := (q2 - q1) / ((N + 1 : Nat) : Rational)
  have hDiffPos : 0 < q2 - q1 := by
    have h := sub_lt_sub_right_direct hQ1LtQ2 q1
    have e : q1 - q1 = 0 := by ring1
    rwa [e] at h
  have hDenPos : (0 : Rational) < ((N + 1 : Nat) : Rational) :=
    Fraction.Cast.Order.natCast_pos_direct (Nat.succ_pos N)
  have hStepPos : 0 < step := div_pos_direct hDiffPos hDenPos
  let gridPt (j : Nat) : Rational := q1 + ((j + 1 : Nat) : Rational) * step
  match hScan : scanGrid M gridPt N with
  | some ⟨j, ⟨hjLt, hNe⟩⟩ =>
    have hJPos : (0 : Rational) < ((j + 1 : Nat) : Rational) :=
      Fraction.Cast.Order.natCast_pos_direct (Nat.succ_pos j)
    have hJLtDen : ((j + 1 : Nat) : Rational) < ((N + 1 : Nat) : Rational) :=
      Fraction.Cast.Order.natCast_lt_direct (Nat.succ_lt_succ hjLt)
    have hQ1Lt : q1 < gridPt j := by
      have h := add_lt_add_left_direct (mul_pos_direct hJPos hStepPos) q1
      have e : q1 + 0 = q1 := by ring1
      rwa [e] at h
    have hLtQ2 : gridPt j < q2 := by
      have hMul := mul_lt_mul_of_pos_right_direct hJLtDen hStepPos
      have hCancel : ((N + 1 : Nat) : Rational) * step = q2 - q1 := by
        dsimp only [step]
        rw [Fraction.Field.div_eq_mul_inv_direct]
        calc ((N + 1 : Nat) : Rational) * ((q2 - q1) * ((N + 1 : Nat) : Rational)⁻¹)
            = (q2 - q1) * (((N + 1 : Nat) : Rational) * ((N + 1 : Nat) : Rational)⁻¹) := by ring1
          _ = (q2 - q1) * 1 := by rw [Fraction.Field.mul_inv_cancel _ hDenPos.ne']
          _ = q2 - q1 := by ring1
      rw [hCancel] at hMul
      have hA := add_lt_add_left_direct hMul q1
      have e : q1 + (q2 - q1) = q2 := by ring1
      rwa [e] at hA
    exact ⟨gridPt j, aLtQ1.trans (exactStrict hQ1Lt), (exactStrict hLtQ2).trans q2LtB, ⟨hNe⟩⟩
  | none =>
    exact False.elim (by
      have hAllZero := scanGrid_none_all M gridPt N hScan
      let pts : List Canonical := (List.range N).map (fun j => realPoint (gridPt j))
      have hLen : pts.length = N :=
        (Data.List.Map.length_map _ (List.range N)).trans (Data.List.Range.Basic.length_range N)
      have hInj : ∀ i j : Nat, realPoint (gridPt i) = realPoint (gridPt j) → i = j := by
        intro i j hEq
        have hRe : gridPt i = gridPt j := congrArg Canonical.re hEq
        dsimp only [gridPt] at hRe
        have hMulEq : ((i + 1 : Nat) : Rational) * step = ((j + 1 : Nat) : Rational) * step := by
          have h := congrArg (fun x => x - q1) hRe
          have e1 : q1 + ((i + 1 : Nat) : Rational) * step - q1 = ((i + 1 : Nat) : Rational) * step := by ring1
          have e2 : q1 + ((j + 1 : Nat) : Rational) * step - q1 = ((j + 1 : Nat) : Rational) * step := by ring1
          rwa [e1, e2] at h
        have hCastEq : ((i + 1 : Nat) : Rational) = ((j + 1 : Nat) : Rational) := by
          have h := congrArg (fun x => x * step⁻¹) hMulEq
          have e1 : ((i + 1 : Nat) : Rational) * step * step⁻¹ = ((i + 1 : Nat) : Rational) := by
            rw [mul_assoc, Fraction.Field.mul_inv_cancel _ hStepPos.ne', mul_one]
          have e2 : ((j + 1 : Nat) : Rational) * step * step⁻¹ = ((j + 1 : Nat) : Rational) := by
            rw [mul_assoc, Fraction.Field.mul_inv_cancel _ hStepPos.ne', mul_one]
          rwa [e1, e2] at h
        have hSucc := Fraction.Cast.Compatibility.natCast_injective_direct hCastEq
        omega0
      have hNodup : pts.Nodup :=
        Data.List.Nodup.nodup_map_of_injective (fun _ _ h => hInj _ _ h) (Data.List.Range.Nodup.range_nodup N)
      have hZeros : ∀ p ∈ pts, M.eval p = 0 := by
        intro p hp
        obtain ⟨j, hjMem, rfl⟩ := Data.List.Map.mem_map.mp hp
        exact hAllZero j (Data.List.Range.Basic.mem_range.mp hjMem)
      have hLt := Dense.RootBound.Extensionality.nodup_zeros_length_lt_degreeCount M hNz pts hNodup hZeros
      rw [hLen] at hLt
      exact Nat.lt_irrefl N hLt)

/-- Prove that `H = homogSubst M d (gaussianPolynomial f.num) (gaussianPolynomial f.den)` is
nonzero (and has positive degree whenever it has a root) as soon as `f(u) ≠ f(v)` on `[u, v]`. -/
theorem homogSubst_nonzero_of_imageDiff (f : Map) (M : CoefficientPolynomial)
    (hMNz : M.isZero = false) (d : Nat) (hDeg : M.coeffs.length ≤ d + 1)
    {u v : CoherentNamed}
    (uReal : NamedEquivalent u.name u.conj.name)
    (vReal : NamedEquivalent v.name v.conj.name)
    (uv : Strict u v) (pos : PositiveOn f.den u v)
    (hDiff :
      Strict (f.eval u (pos.strictZeroLt uReal (.inr (NamedEquivalent.refl _)) (.inl uv)))
             (f.eval v (pos.strictZeroLt vReal (.inl uv) (.inr (NamedEquivalent.refl _)))) ⊕
      Strict (f.eval v (pos.strictZeroLt vReal (.inl uv) (.inr (NamedEquivalent.refl _))))
             (f.eval u (pos.strictZeroLt uReal (.inr (NamedEquivalent.refl _)) (.inl uv)))) :
    let H := homogSubst M d (gaussianPolynomial f.num) (gaussianPolynomial f.den)
    H.isZero = false ∧
    (∀ {r : CoherentNamed},
      NamedEquivalent (Horner.polynomialEval H r).name (Coherence.exact 0).name →
      0 < H.natDegree) := by
  intro H
  let huPos := pos.strictZeroLt uReal (.inr (NamedEquivalent.refl _)) (.inl uv)
  let hvPos := pos.strictZeroLt vReal (.inl uv) (.inr (NamedEquivalent.refl _))
  let fu := f.eval u huPos
  let fv := f.eval v hvPos
  have fuReal := f.eval_real uReal huPos
  have fvReal := f.eval_real vReal hvPos
  let ⟨y0, hSigns⟩ : Σ (y0 : Rational),
      ((Strict fu (Coherence.exact (realPoint y0)) × Strict (Coherence.exact (realPoint y0)) fv) ⊕
       (Strict (Coherence.exact (realPoint y0)) fu × Strict fv (Coherence.exact (realPoint y0)))) ×
      PLift (M.eval (realPoint y0) ≠ 0) :=
    match hDiff with
    | .inl hLt =>
      let ⟨q, h1, h2, hNe⟩ := findNonrootInOpen M hMNz fuReal fvReal hLt
      ⟨q, .inl ⟨h1, h2⟩, hNe⟩
    | .inr hGt =>
      let ⟨q, h1, h2, hNe⟩ := findNonrootInOpen M hMNz fvReal fuReal hGt
      ⟨q, .inr ⟨h2, h1⟩, hNe⟩
  -- Solve `G(x) = P(x) - y0 * Q(x) = 0` on `[u, v]` via `PolyIVT.rootOfSignChange`!
  let G : CoordinatePolynomial := DensePolynomial.sub f.num (DensePolynomial.scale y0 f.den)
  have evalG : ∀ {w : CoherentNamed} (wReal : NamedEquivalent w.name w.conj.name),
      NamedEquivalent (polyEval G w).name
        ((polyEval f.num w).sub ((Coherence.exact (realPoint y0)).mul (polyEval f.den w))).name := fun {w} wReal => by
    let sw := RealProjection.source w
    have eqW := RealProjection.equivalent w wReal
    let eG := Evaluation.evaluate (gaussianPolynomial G) sw
    let eP := Evaluation.evaluate (gaussianPolynomial f.num) sw
    let eQ := Evaluation.evaluate (gaussianPolynomial f.den) sw
    let eR := eP.sub ((GeometricApproximation.exact (realPoint y0)).mul eQ)
    have hS : ∀ k, eG.sample k = eR.sample k := fun k => by
      have hSrc : sw.sample k = realPoint (sw.sample k).re := by
        apply Gaussian.Basic.ext
        · rfl
        · exact RealProjection.source_sample_im w k
      change (gaussianPolynomial G).eval (sw.sample k) =
        (gaussianPolynomial f.num).eval (sw.sample k) -
          realPoint y0 * (gaussianPolynomial f.den).eval (sw.sample k)
      rw [hSrc, eval_gaussianPolynomial_real, eval_gaussianPolynomial_real, eval_gaussianPolynomial_real]
      change realPoint ((f.num - DensePolynomial.scale y0 f.den).eval (sw.sample k).re) =
        realPoint (f.num.eval (sw.sample k).re) - realPoint y0 * realPoint (f.den.eval (sw.sample k).re)
      rw [DensePolynomial.eval_sub, DensePolynomial.eval_scale]
      apply Gaussian.Basic.ext
      · change f.num.eval (sw.sample k).re - y0 * f.den.eval (sw.sample k).re =
          f.num.eval (sw.sample k).re - (y0 * f.den.eval (sw.sample k).re - 0 * 0); ring1
      · change (0 : Rational) = 0 - (y0 * 0 + 0 * f.den.eval (sw.sample k).re); ring1
    have hSubAg : NamedEquivalent
        ((polyEval f.num w).sub ((Coherence.exact (realPoint y0)).mul (polyEval f.den w))).name
        eR.toApproximation.toNamed :=
      (CoherentEvaluation.add_agrees _ _ eP ((GeometricApproximation.exact (realPoint y0)).mul eQ).neg
        (CoherentEvaluation.evaluate_agrees _ w sw eqW)
        (CoherentEvaluation.neg_agrees _ _
          (CoherentEvaluation.mul_agrees _ _ _ _ (CoherentEvaluation.exact_agrees (realPoint y0))
            (CoherentEvaluation.evaluate_agrees _ w sw eqW)))).trans
        (Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ (fun k => by
          change (eP.add ((GeometricApproximation.exact (realPoint y0)).mul eQ).neg).sample k = eR.sample k
          rw [GeometricApproximation.add_sample, GeometricApproximation.neg_sample,
              GeometricApproximation.sub_sample]
          ring1)).toNamed
    exact (CoherentEvaluation.evaluate_agrees _ w sw eqW).trans
      ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans hSubAg.symm)
  have signFlip : ∀ {w : CoherentNamed} (wReal : NamedEquivalent w.name w.conj.name)
      (hwPos : Strict (Coherence.exact 0) (polyEval f.den w)),
      (Strict (f.eval w hwPos) (Coherence.exact (realPoint y0)) →
        Strict (polyEval G w) (Coherence.exact 0)) ×
      (Strict (Coherence.exact (realPoint y0)) (f.eval w hwPos) →
        Strict (Coherence.exact 0) (polyEval G w)) := fun {w} wReal hwPos => by
    let fw := f.eval w hwPos
    have fwReal := f.eval_real wReal hwPos
    have qReal := polyEval_real f.den wReal
    have pReal := polyEval_real f.num wReal
    have hMulEq : NamedEquivalent (fw.mul (polyEval f.den w)).name (polyEval f.num w).name :=
      f.eval_mul_den w hwPos
    refine ⟨fun hLt => ?_, fun hGt => ?_⟩
    · have h1 := strict_mul_pos hLt hwPos fwReal (exactReal y0) qReal
      have h2 := (h1.replaceFirst hMulEq).2.val
      -- `P(w) < y0 * Q(w)` → `P(w) - y0 * Q(w) < 0`!
      let sw := RealProjection.source (polyEval f.num w)
      let st := RealProjection.source ((Coherence.exact (realPoint y0)).mul (polyEval f.den w))
      have hLtNeg : Strict (Coherence.exact 0)
          (((Coherence.exact (realPoint y0)).mul (polyEval f.den w)).sub (polyEval f.num w)) := by
        let s1 := GeometricApproximation.ofNamed (polyEval f.num w).name
        let s2 := GeometricApproximation.ofNamed ((Coherence.exact (realPoint y0)).mul (polyEval f.den w)).name
        have e1 := CoherentEvaluation.named_agrees (polyEval f.num w)
        have e2 := CoherentEvaluation.named_agrees ((Coherence.exact (realPoint y0)).mul (polyEval f.den w))
        let hA := (h2.replaceFirst (target := CoherentNamed.ofApproximation s1.toApproximation) e1).2.val
        let hB := (hA.replaceSecond (target := CoherentNamed.ofApproximation s2.toApproximation) e2).2.val
        let k0 := Nat.max (show Nat from hB.firstState) (show Nat from hB.secondState)
        have hSub : Strict (Coherence.exact 0) (CoherentNamed.ofApproximation (s2.sub s1).toApproximation) :=
          { firstState := (Coherence.exact 0).name.state
            firstPersists := fun hv => hv
            secondState := k0
            secondPersists := fun ⟨m, _, hm⟩ => ⟨m, Nat.zero_le m, hm⟩
            gap := hB.gap
            positive := hB.positive
            lower := fun {a b} ha hb => by
              have haEq : a = 0 := ha; obtain ⟨m, hm, hbEq⟩ := hb
              have h := hB.lower ⟨m, Nat.le_trans (nat_le_max_left _ _) hm, rfl⟩
                ⟨m, Nat.le_trans (nat_le_max_right _ _) hm, rfl⟩
              rw [haEq, hbEq]; change hB.gap ≤ ((s2.sub s1).sample m).re - 0
              rw [GeometricApproximation.sub_sample]
              change hB.gap ≤ ((s2.sample m).re - (s1.sample m).re) - 0
              have e : (s2.sample m).re - (s1.sample m).re - 0 = (s2.sample m).re - (s1.sample m).re := by ring1
              rw [e]; exact h }
        have hSubAg := (CoherentEvaluation.add_agrees _ _ s2 s1.neg e2 (CoherentEvaluation.neg_agrees _ _ e1)).trans
          (Sequence.Equivalence.approximationEquivalentOfSamplesEq (s2.add s1.neg).toApproximation
            (s2.sub s1).toApproximation (fun k => by
              change (s2.add s1.neg).sample k = (s2.sub s1).sample k
              rw [GeometricApproximation.add_sample, GeometricApproximation.neg_sample,
                  GeometricApproximation.sub_sample]; ring1)).toNamed
        exact (hSub.replaceSecond hSubAg.symm).2.val
      -- Negate `0 < y0*Q - P` into `P - y0*Q < 0`!
      let sN := GeometricApproximation.ofNamed
        (((Coherence.exact (realPoint y0)).mul (polyEval f.den w)).sub (polyEval f.num w)).name
      have eqNeg : NamedEquivalent (polyEval G w).name
          ((((Coherence.exact (realPoint y0)).mul (polyEval f.den w)).sub (polyEval f.num w)).neg).name := by
        let s1 := GeometricApproximation.ofNamed (polyEval f.num w).name
        let s2 := GeometricApproximation.ofNamed ((Coherence.exact (realPoint y0)).mul (polyEval f.den w)).name
        have e1 := CoherentEvaluation.named_agrees (polyEval f.num w)
        have e2 := CoherentEvaluation.named_agrees ((Coherence.exact (realPoint y0)).mul (polyEval f.den w))
        have hL := (CoherentEvaluation.add_agrees _ _ s1 s2.neg e1 (CoherentEvaluation.neg_agrees _ _ e2))
        have hR := CoherentEvaluation.neg_agrees _ _
          (CoherentEvaluation.add_agrees _ _ s2 s1.neg e2 (CoherentEvaluation.neg_agrees _ _ e1))
        have hS : ∀ k, (s1.add s2.neg).sample k = (s2.add s1.neg).neg.sample k := fun k => by
          rw [GeometricApproximation.add_sample, GeometricApproximation.neg_sample,
              GeometricApproximation.neg_sample, GeometricApproximation.add_sample,
              GeometricApproximation.neg_sample]; ring1
        exact (evalG wReal).trans (hL.trans
          ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans hR.symm))
      let hP' := (hLtNeg.replaceSecond (target := CoherentNamed.ofApproximation sN.toApproximation)
        (CoherentEvaluation.named_agrees _)).2.val
      have hNegLt : Strict (CoherentNamed.ofApproximation sN.neg.toApproximation) (Coherence.exact 0) :=
        { firstState := hP'.secondState
          firstPersists := fun ⟨m, _, hm⟩ => ⟨m, Nat.zero_le m, hm⟩
          secondState := (Coherence.exact 0).name.state
          secondPersists := fun hv => hv
          gap := hP'.gap
          positive := hP'.positive
          lower := fun {a b} ha hb => by
            obtain ⟨m, hm, haEq⟩ := ha; have hbEq : b = 0 := hb
            have h := hP'.lower (by change _ = _; rfl) ⟨m, hm, rfl⟩
            change hP'.gap ≤ (sN.sample m).re - 0 at h
            rw [haEq, hbEq]; change hP'.gap ≤ 0 - (sN.neg.sample m).re
            rw [GeometricApproximation.neg_sample]
            change hP'.gap ≤ (0 : Rational) - -(sN.sample m).re
            have e : (0 : Rational) - -(sN.sample m).re = (sN.sample m).re - 0 := by ring1
            rwa [e] }
      have hNegEq := CoherentEvaluation.neg_agrees
        (((Coherence.exact (realPoint y0)).mul (polyEval f.den w)).sub (polyEval f.num w)) sN
        (CoherentEvaluation.named_agrees _)
      exact (hNegLt.replaceFirst (hNegEq.symm.trans eqNeg.symm)).2.val
    · have h1 := strict_mul_pos hGt hwPos (exactReal y0) fwReal qReal
      have h2 := (h1.replaceSecond hMulEq).2.val
      let s1 := GeometricApproximation.ofNamed ((Coherence.exact (realPoint y0)).mul (polyEval f.den w)).name
      let s2 := GeometricApproximation.ofNamed (polyEval f.num w).name
      have e1 := CoherentEvaluation.named_agrees ((Coherence.exact (realPoint y0)).mul (polyEval f.den w))
      have e2 := CoherentEvaluation.named_agrees (polyEval f.num w)
      let hA := (h2.replaceFirst (target := CoherentNamed.ofApproximation s1.toApproximation) e1).2.val
      let hB := (hA.replaceSecond (target := CoherentNamed.ofApproximation s2.toApproximation) e2).2.val
      let k0 := Nat.max (show Nat from hB.firstState) (show Nat from hB.secondState)
      have hSub : Strict (Coherence.exact 0) (CoherentNamed.ofApproximation (s2.sub s1).toApproximation) :=
        { firstState := (Coherence.exact 0).name.state
          firstPersists := fun hv => hv
          secondState := k0
          secondPersists := fun ⟨m, _, hm⟩ => ⟨m, Nat.zero_le m, hm⟩
          gap := hB.gap
          positive := hB.positive
          lower := fun {a b} ha hb => by
            have haEq : a = 0 := ha; obtain ⟨m, hm, hbEq⟩ := hb
            have h := hB.lower ⟨m, Nat.le_trans (nat_le_max_left _ _) hm, rfl⟩
              ⟨m, Nat.le_trans (nat_le_max_right _ _) hm, rfl⟩
            rw [haEq, hbEq]; change hB.gap ≤ ((s2.sub s1).sample m).re - 0
            rw [GeometricApproximation.sub_sample]
            change hB.gap ≤ ((s2.sample m).re - (s1.sample m).re) - 0
            have e : (s2.sample m).re - (s1.sample m).re - 0 = (s2.sample m).re - (s1.sample m).re := by ring1
            rw [e]; exact h }
      have hSubAg := (CoherentEvaluation.add_agrees _ _ s2 s1.neg e2 (CoherentEvaluation.neg_agrees _ _ e1)).trans
        (Sequence.Equivalence.approximationEquivalentOfSamplesEq (s2.add s1.neg).toApproximation
          (s2.sub s1).toApproximation (fun k => by
            change (s2.add s1.neg).sample k = (s2.sub s1).sample k
            rw [GeometricApproximation.add_sample, GeometricApproximation.neg_sample,
                GeometricApproximation.sub_sample]; ring1)).toNamed
      exact (hSub.replaceSecond (hSubAg.symm.trans (evalG wReal).symm)).2.val
  let gSigns :
      (Strict (polyEval G u) (Coherence.exact 0) × Strict (Coherence.exact 0) (polyEval G v)) ⊕
      (Strict (Coherence.exact 0) (polyEval G u) × Strict (polyEval G v) (Coherence.exact 0)) :=
    match hSigns.1 with
    | .inl ⟨hU, hV⟩ => .inl ⟨(signFlip uReal huPos).1 hU, (signFlip vReal hvPos).2 hV⟩
    | .inr ⟨hU, hV⟩ => .inr ⟨(signFlip uReal huPos).2 hU, (signFlip vReal hvPos).1 hV⟩
  let rootRes := PolyIVT.rootOfSignChange G uReal vReal uv gSigns
  let x0 := rootRes.root
  have x0Real := rootRes.rootReal
  have x0QPos : Strict (Coherence.exact 0) (polyEval f.den x0) :=
    pos.strictZeroLt x0Real (.inl rootRes.lowerStrict) (.inl rootRes.upperStrict)
  -- From `G(x0) ≃ 0`, we get `P(x0) ≃ y0 * Q(x0)`!
  have hRelX0 : NamedEquivalent (polyEval f.num x0).name
      ((Coherence.exact (realPoint y0)).mul (polyEval f.den x0)).name := by
    let pX := polyEval f.num x0
    let yqX := (Coherence.exact (realPoint y0)).mul (polyEval f.den x0)
    have hDiff0 : NamedEquivalent (pX.sub yqX).name (Coherence.exact 0).name :=
      (evalG x0Real).symm.trans rootRes.imageEq
    let sp := GeometricApproximation.ofNamed pX.name
    let sq := GeometricApproximation.ofNamed yqX.name
    have ep := CoherentEvaluation.named_agrees pX
    have eq := CoherentEvaluation.named_agrees yqX
    have hAddSub : NamedEquivalent ((pX.sub yqX).add yqX).name pX.name := by
      have hL := CoherentEvaluation.add_agrees _ _ (sp.add sq.neg) sq
        (CoherentEvaluation.add_agrees _ _ sp sq.neg ep (CoherentEvaluation.neg_agrees _ _ eq)) eq
      have hS : ∀ k, ((sp.add sq.neg).add sq).sample k = sp.sample k := fun k => by
        rw [GeometricApproximation.add_sample, GeometricApproximation.add_sample,
            GeometricApproximation.neg_sample]; ring1
      exact hL.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans ep.symm)
    have h0Add : NamedEquivalent ((Coherence.exact 0).add yqX).name yqX.name := by
      have hL := CoherentEvaluation.add_agrees _ _ (GeometricApproximation.exact 0) sq
        (CoherentEvaluation.exact_agrees 0) eq
      have hS : ∀ k, ((GeometricApproximation.exact 0).add sq).sample k = sq.sample k := fun k => by
        rw [GeometricApproximation.add_sample, GeometricApproximation.exact_sample, zero_add]
      exact hL.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans eq.symm)
    exact hAddSub.symm.trans ((coherentAdd_respects _ _ _ _ hDiff0 (NamedEquivalent.refl _)).trans h0Add)
  -- Therefore `H(x0) ≃ exact (M.eval (realPoint y0)) * Q(x0)^d`!
  have hHX0 : NamedEquivalent (Horner.polynomialEval H x0).name
      ((Coherence.exact (M.eval (realPoint y0))).mul
        (Name.Coherent.Power.namedPower (polyEval f.den x0) d)).name := by
    have hEvalM : NamedEquivalent (Horner.polynomialEval M (Coherence.exact (realPoint y0))).name
        (Coherence.exact (M.eval (realPoint y0))).name := by
      let eM := Evaluation.evaluate M (GeometricApproximation.exact (realPoint y0))
      have hS : ∀ k, eM.sample k = (GeometricApproximation.exact (M.eval (realPoint y0))).sample k := fun k => rfl
      exact (CoherentEvaluation.evaluate_agrees M _ (GeometricApproximation.exact (realPoint y0))
        (CoherentEvaluation.exact_agrees (realPoint y0))).trans
        ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
          (CoherentEvaluation.exact_agrees _).symm)
    exact (homogSubst_gaussian_eval M d (gaussianPolynomial f.num) (gaussianPolynomial f.den) hDeg hRelX0).trans
      (coherentMul_respects _ _ _ _ hEvalM (NamedEquivalent.refl _))
  have hNotZeroX0 : NamedEquivalent (Horner.polynomialEval H x0).name (Coherence.exact 0).name → False := by
    intro hZ
    have hPowPos : Strict (Coherence.exact 0) (Name.Coherent.Power.namedPower (polyEval f.den x0) d) :=
      strict_pos_pow x0QPos (polyEval_real f.den x0Real) d
    have hZeroMul : NamedEquivalent
        ((Coherence.exact 0).mul (Name.Coherent.Power.namedPower (polyEval f.den x0) d)).name
        (Coherence.exact 0).name := by
      let sp := GeometricApproximation.ofNamed (Name.Coherent.Power.namedPower (polyEval f.den x0) d).name
      have hAg := CoherentEvaluation.mul_agrees _ _ (GeometricApproximation.exact 0) sp
        (CoherentEvaluation.exact_agrees 0) (CoherentEvaluation.named_agrees _)
      have hS : ∀ k, ((GeometricApproximation.exact 0).mul sp).sample k =
          (GeometricApproximation.exact 0).sample k := fun k => by
        rw [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample, zero_mul]
      exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
        (CoherentEvaluation.exact_agrees 0).symm)
    have hEqC : NamedEquivalent (Coherence.exact (M.eval (realPoint y0))).name (Coherence.exact 0).name :=
      equiv_of_mul_equiv_pos hPowPos (hHX0.symm.trans (hZ.trans hZeroMul.symm))
    have hC0 : M.eval (realPoint y0) = 0 := by
      have hNorm0 : normSq (M.eval (realPoint y0) - 0) = 0 := by
        cases hD : decide (normSq (M.eval (realPoint y0) - 0) = 0) with
        | true => exact of_decide_eq_true hD
        | false =>
          have hPos : 0 < normSq (M.eval (realPoint y0) - 0) :=
            lt_of_le_of_ne (Gaussian.Norm.Basic.normSq_nonneg _)
              (Ne.symm (of_decide_eq_false hD))
          let half := normSq (M.eval (realPoint y0) - 0) / 2
          have hHalfPos : 0 < half := div_pos_direct hPos (by decide)
          let cmp := hEqC.compare 0 0 half hHalfPos
          have hClose := cmp.close (Nat.le_refl _) (Nat.le_refl _)
          have hLt : half < normSq (M.eval (realPoint y0) - 0) := by
            dsimp only [half]
            rw [Fraction.Field.div_eq_mul_inv_direct]
            have hHalfLt : (2 : Rational)⁻¹ < 1 := by decide
            have hM := mul_lt_mul_of_pos_left_direct hPos hHalfLt
            have e : normSq (M.eval (realPoint y0) - 0) * 1 = normSq (M.eval (realPoint y0) - 0) := by ring1
            rwa [e] at hM
          exact False.elim (not_lt_of_ge hClose.le hLt)
      have hSub0 := eq_zero_of_normSq_eq_zero hNorm0
      have e : M.eval (realPoint y0) - 0 = M.eval (realPoint y0) := by ring1
      rwa [e] at hSub0
    exact hSigns.2.down hC0
  have hHNz : H.isZero = false := by
    cases hZ : H.isZero with
    | false => rfl
    | true =>
      exact False.elim (hNotZeroX0 (by
        let sx0 := GeometricApproximation.ofNamed x0.name
        let eH := Evaluation.evaluate H sx0
        have hS : ∀ k, eH.sample k = (GeometricApproximation.exact 0).sample k := fun k => by
          change H.eval (sx0.sample k) = 0
          exact DensePolynomial.eval_eq_zero_of_isZero hZ (sx0.sample k)
        exact (CoherentEvaluation.evaluate_agrees H x0 sx0 (CoherentEvaluation.named_agrees x0)).trans
          ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
            (CoherentEvaluation.exact_agrees 0).symm)))
  refine ⟨hHNz, fun {r} hHrZero => ?_⟩
  cases hDegH : H.natDegree with
  | succ k => exact Nat.succ_pos k
  | zero =>
    exact False.elim (by
      have hNorm := DensePolynomial.normalize_eq_constant_leadingCoeff_of_degree_zero hHNz hDegH
      have evalConstH : ∀ (w : CoherentNamed),
          NamedEquivalent (Horner.polynomialEval H w).name (Coherence.exact H.leadingCoeff).name := fun w => by
        let sw := GeometricApproximation.ofNamed w.name
        let eH := Evaluation.evaluate H sw
        have hS : ∀ k, eH.sample k = (GeometricApproximation.exact H.leadingCoeff).sample k := fun k => by
          change H.eval (sw.sample k) = H.leadingCoeff
          rw [← DensePolynomial.eval_normalize H (sw.sample k), hNorm, DensePolynomial.eval_constant]
        exact (CoherentEvaluation.evaluate_agrees H w sw (CoherentEvaluation.named_agrees w)).trans
          ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
            (CoherentEvaluation.exact_agrees _).symm)
      exact hNotZeroX0 ((evalConstH x0).trans ((evalConstH r).symm.trans hHrZero)))

/-! ### Constructive rational-map IVT for algebraic targets -/

/-- Opposite strict signs of `f.evalScalar` against an algebraic target `t` on a rational interval. -/
private abbrev RatSignPair (f : Map) (t : CoherentNamed) (span : Bounds) : Type :=
  (Strict (Coherence.exact (realPoint (f.evalScalar span.lower))) t ×
   Strict t (Coherence.exact (realPoint (f.evalScalar span.upper)))) ⊕
  (Strict t (Coherence.exact (realPoint (f.evalScalar span.lower))) ×
   Strict (Coherence.exact (realPoint (f.evalScalar span.upper))) t)

/-- Find a strict interior rational bracket `[a, b] ⊂ (u, v)` preserving opposite signs of `f - t`. -/
private def findRationalInnerBracket (f : Map) {u v t : CoherentNamed}
    (uReal : NamedEquivalent u.name u.conj.name)
    (vReal : NamedEquivalent v.name v.conj.name)
    (tReal : NamedEquivalent t.name t.conj.name)
    (uv : Strict u v) (pos : PositiveOn f.den u v)
    (signs :
      (Strict (f.eval u (pos.strictZeroLt uReal (.inr (NamedEquivalent.refl _)) (.inl uv))) t ×
       Strict t (f.eval v (pos.strictZeroLt vReal (.inl uv) (.inr (NamedEquivalent.refl _))))) ⊕
      (Strict t (f.eval u (pos.strictZeroLt uReal (.inr (NamedEquivalent.refl _)) (.inl uv))) ×
       Strict (f.eval v (pos.strictZeroLt vReal (.inl uv) (.inr (NamedEquivalent.refl _)))) t)) :
    Σ (span : Bounds),
      Strict u (Coherence.exact (realPoint span.lower)) ×
      Strict (Coherence.exact (realPoint span.upper)) v ×
      RatSignPair f t span := by
  let su := RealProjection.source u
  let sv := RealProjection.source v
  let st := RealProjection.source t
  have eqU := RealProjection.equivalent u uReal
  have eqV := RealProjection.equivalent v vReal
  have eqT := RealProjection.equivalent t tReal
  let uv1 := (uv.replaceFirst (target := CoherentNamed.ofApproximation su.toApproximation) eqU).2.val
  let uvP := (uv1.replaceSecond (target := CoherentNamed.ofApproximation sv.toApproximation) eqV).2.val
  let δMax := uvP.gap / 4
  have δMaxPos : 0 < δMax := div_pos_direct uvP.positive (by decide)
  let R := su.centerBound + sv.centerBound + δMax + 2
  have RPos : 0 < R :=
    add_pos_of_nonneg_of_pos_direct
      (add_nonneg_rat (add_nonneg_rat su.centerBound_nonneg sv.centerBound_nonneg) δMaxPos.le)
      (by decide)
  have hNegRLeR : -R ≤ R := by
    have h := neg_lt_neg_direct RPos
    have e0 : -(0 : Rational) = 0 := by decide
    rw [e0] at h
    exact h.le.trans RPos.le
  let boxSpan : Bounds := ⟨-R, R, hNegRLeR⟩
  let LP := denseEvalSqLipschitzBound f.num boxSpan
  let LQ := denseEvalSqLipschitzBound f.den boxSpan
  have LPNonneg : 0 ≤ LP := (denseHornerSqBounds_nonneg f.num boxSpan).2
  have LQNonneg : 0 ≤ LQ := (denseHornerSqBounds_nonneg f.den boxSpan).2
  let T : Rational := st.centerBound + 1
  have TPos : 0 < T := add_pos_of_nonneg_of_pos_direct st.centerBound_nonneg (by decide)
  let L : Rational := 2 * (LP + T ^ 2 * LQ)
  have LNonneg : 0 ≤ L :=
    mul_nonneg_direct (by decide) (add_nonneg_rat LPNonneg (mul_nonneg_direct (sq_nonneg_direct T) LQNonneg))
  -- Squared Lipschitz bound for `x ↦ P(x) - ty * Q(x)` for any `ty` with `ty^2 ≤ T^2`!
  have hLipDiff : ∀ (x y ty : Rational),
      boxSpan.Contains x → boxSpan.Contains y → ty ^ 2 ≤ T ^ 2 →
      ((f.num.eval x - ty * f.den.eval x) - (f.num.eval y - ty * f.den.eval y)) ^ 2 ≤
        L * (x - y) ^ 2 := fun x y ty hx hy hTy => by
    have hP : (f.num.eval x - f.num.eval y) ^ 2 ≤ LP * (x - y) ^ 2 :=
      eval_sub_sq_le f.num boxSpan hx hy
    have hQ : (f.den.eval x - f.den.eval y) ^ 2 ≤ LQ * (x - y) ^ 2 :=
      eval_sub_sq_le f.den boxSpan hx hy
    have hSplit : ∀ a b : Rational, (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b => by
      have h : 0 ≤ (a + b) ^ 2 := sq_nonneg_direct (a + b)
      have e : (a + b) ^ 2 = 2 * (a ^ 2 + b ^ 2) - (a - b) ^ 2 := by ring1
      rw [e] at h; exact le_of_sub_nonneg_direct h
    have eRewrite : (f.num.eval x - ty * f.den.eval x) - (f.num.eval y - ty * f.den.eval y) =
        (f.num.eval x - f.num.eval y) - ty * (f.den.eval x - f.den.eval y) := by ring1
    rw [eRewrite]
    have h1 := hSplit (f.num.eval x - f.num.eval y) (ty * (f.den.eval x - f.den.eval y))
    have eMulSq : (ty * (f.den.eval x - f.den.eval y)) ^ 2 = ty ^ 2 * (f.den.eval x - f.den.eval y) ^ 2 := by ring1
    rw [eMulSq] at h1
    have h2 : ty ^ 2 * (f.den.eval x - f.den.eval y) ^ 2 ≤ T ^ 2 * (LQ * (x - y) ^ 2) :=
      (mul_le_mul_of_nonneg_right_direct hTy (sq_nonneg_direct _)).trans
        (mul_le_mul_of_nonneg_left_direct hQ (sq_nonneg_direct T))
    have h3 := mul_le_mul_of_nonneg_left_direct (add_le_add_direct hP h2) (by decide : (0 : Rational) ≤ 2)
    have eR : 2 * (LP * (x - y) ^ 2 + T ^ 2 * (LQ * (x - y) ^ 2)) = L * (x - y) ^ 2 := by
      dsimp only [L]; ring1
    rw [eR] at h3
    exact h1.trans h3
  have hStepSq : ∀ (g : Rational), 0 < g →
      L * (2 * (g / (4 * (L + 1)))) ^ 2 ≤ (g / 2) ^ 2 := fun g gPos => by
    have hL1Pos : 0 < L + 1 := add_pos_of_nonneg_of_pos_direct LNonneg (by decide)
    have hLe : L ≤ (L + 1) ^ 2 := by
      have h : 0 ≤ L ^ 2 + L + 1 := add_nonneg_rat (add_nonneg_rat (sq_nonneg_direct L) LNonneg) (by decide)
      have e : L ^ 2 + L + 1 = (L + 1) ^ 2 - L := by ring1
      rw [e] at h; exact le_of_sub_nonneg_direct h
    have hG2Nonneg : 0 ≤ (g / 2) ^ 2 := sq_nonneg_direct _
    have h1 := mul_le_mul_of_nonneg_right_direct hLe
      (mul_nonneg_direct hG2Nonneg (sq_nonneg_direct (L + 1)⁻¹))
    have eL : L * ((g / 2) ^ 2 * ((L + 1)⁻¹) ^ 2) = L * (2 * (g / (4 * (L + 1)))) ^ 2 := by
      rw [Fraction.Field.div_eq_mul_inv_direct g 2, Fraction.Field.div_eq_mul_inv_direct g (4 * (L + 1))]
      have h4Ne : (4 : Rational) ≠ 0 := by decide
      have hInv : (4 * (L + 1))⁻¹ = (4 : Rational)⁻¹ * (L + 1)⁻¹ := by
        have hP : (4 * (L + 1)) * ((4 : Rational)⁻¹ * (L + 1)⁻¹) = 1 := by
          calc (4 * (L + 1)) * ((4 : Rational)⁻¹ * (L + 1)⁻¹)
              = (4 * (4 : Rational)⁻¹) * ((L + 1) * (L + 1)⁻¹) := by ring1
            _ = 1 * 1 := by rw [Fraction.Field.mul_inv_cancel _ h4Ne, Fraction.Field.mul_inv_cancel _ hL1Pos.ne']
            _ = 1 := by decide
        have hMul := congrArg (fun z => (4 * (L + 1))⁻¹ * z) hP
        have e1 : (4 * (L + 1))⁻¹ * (4 * (L + 1) * ((4 : Rational)⁻¹ * (L + 1)⁻¹)) =
            ((4 * (L + 1))⁻¹ * (4 * (L + 1))) * ((4 : Rational)⁻¹ * (L + 1)⁻¹) := by ring1
        rw [e1, mul_comm (4 * (L + 1))⁻¹ _, Fraction.Field.mul_inv_cancel _
          (Fraction.Field.mul_ne_zero_direct h4Ne hL1Pos.ne'), one_mul, mul_one] at hMul
        exact hMul.symm
      rw [hInv]
      have h24 : (2 : Rational) * (4 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide
      calc L * ((g * (2 : Rational)⁻¹) ^ 2 * ((L + 1)⁻¹) ^ 2)
          = L * (g * ((2 : Rational) * (4 : Rational)⁻¹) * (L + 1)⁻¹) ^ 2 := by rw [h24]; ring1
        _ = L * (2 * (g * ((4 : Rational)⁻¹ * (L + 1)⁻¹))) ^ 2 := by ring1
    have eR : (L + 1) ^ 2 * ((g / 2) ^ 2 * ((L + 1)⁻¹) ^ 2) = (g / 2) ^ 2 := by
      calc (L + 1) ^ 2 * ((g / 2) ^ 2 * ((L + 1)⁻¹) ^ 2)
          = (g / 2) ^ 2 * (((L + 1) * (L + 1)⁻¹) ^ 2) := by ring1
        _ = (g / 2) ^ 2 * 1 ^ 2 := by rw [Fraction.Field.mul_inv_cancel _ hL1Pos.ne']
        _ = (g / 2) ^ 2 := by ring1
    rwa [eL, eR] at h1
  have hTBound : ∀ k, (st.sample k).re ^ 2 ≤ T ^ 2 := fun k => by
    have hB : (st.sample k).re ^ 2 ≤ st.centerBound := (re_sq_le_normSq _).trans (st.sample_bounded k)
    have hLe : st.centerBound ≤ T ^ 2 := by
      have h : 0 ≤ st.centerBound ^ 2 + st.centerBound + 1 :=
        add_nonneg_rat (add_nonneg_rat (sq_nonneg_direct _) st.centerBound_nonneg) (by decide)
      have e : st.centerBound ^ 2 + st.centerBound + 1 = T ^ 2 - st.centerBound := by dsimp only [T]; ring1
      rw [e] at h; exact le_of_sub_nonneg_direct h
    exact hB.trans hLe
  have hSubHalf : ∀ x : Rational, x - x / 2 = x / 2 := fun x => by
    rw [Fraction.Field.div_eq_mul_inv_direct]
    have h2 : (1 : Rational) - (2 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide
    calc x - x * (2 : Rational)⁻¹ = x * (1 - (2 : Rational)⁻¹) := by ring1
      _ = x * (2 : Rational)⁻¹ := by rw [h2]
  have hBoxU : ∀ (k : Nat) (δ : Rational), 0 < δ → δ ≤ δMax →
      boxSpan.Contains (su.sample k).re ∧ boxSpan.Contains ((su.sample k).re + δ) := fun k δ dPos hd => by
    have hB : (su.sample k).re ^ 2 ≤ su.centerBound := (re_sq_le_normSq _).trans (su.sample_bounded k)
    have hAbs := abs_le_sq_add_one (su.sample k).re
    have hHi0 : (su.sample k).re ≤ su.centerBound + 1 := hAbs.2.trans (add_le_add_right_direct hB 1)
    have hLo0 : -(su.centerBound + 1) ≤ (su.sample k).re :=
      (neg_le_neg_direct (add_le_add_right_direct hB 1)).trans hAbs.1
    have hLoR : -R ≤ -(su.centerBound + 1) := by
      have h : su.centerBound + 1 ≤ R := by
        have h1 : 0 ≤ sv.centerBound + δMax + 1 :=
          add_nonneg_rat (add_nonneg_rat sv.centerBound_nonneg δMaxPos.le) (by decide)
        have h2 := add_le_add_left_rat h1 (su.centerBound + 1)
        have eL : su.centerBound + 1 + 0 = su.centerBound + 1 := by ring1
        have eR : su.centerBound + 1 + (sv.centerBound + δMax + 1) = R := by dsimp only [R]; ring1
        rwa [eL, eR] at h2
      exact neg_le_neg_direct h
    have hHiR : su.centerBound + 1 + δMax ≤ R := by
      have h1 : 0 ≤ sv.centerBound + 1 := add_nonneg_rat sv.centerBound_nonneg (by decide)
      have h2 := add_le_add_left_rat h1 (su.centerBound + 1 + δMax)
      have eL : su.centerBound + 1 + δMax + 0 = su.centerBound + 1 + δMax := by ring1
      have eR : su.centerBound + 1 + δMax + (sv.centerBound + 1) = R := by dsimp only [R]; ring1
      rwa [eL, eR] at h2
    have hHi0R : su.centerBound + 1 ≤ R := by
      have h := add_le_add_left_rat δMaxPos.le (su.centerBound + 1)
      have e : su.centerBound + 1 + 0 = su.centerBound + 1 := by ring1
      rw [e] at h; exact h.trans hHiR
    refine ⟨⟨hLoR.trans hLo0, hHi0.trans hHi0R⟩,
      ⟨hLoR.trans (hLo0.trans (by
        have h := add_le_add_left_rat dPos.le (su.sample k).re
        have e : (su.sample k).re + 0 = (su.sample k).re := by ring1
        rw [e] at h; exact h)),
       (add_le_add_direct hHi0 hd).trans hHiR⟩⟩
  have hBoxV : ∀ (k : Nat) (δ : Rational), 0 < δ → δ ≤ δMax →
      boxSpan.Contains (sv.sample k).re ∧ boxSpan.Contains ((sv.sample k).re - δ) := fun k δ dPos hd => by
    have hB : (sv.sample k).re ^ 2 ≤ sv.centerBound := (re_sq_le_normSq _).trans (sv.sample_bounded k)
    have hAbs := abs_le_sq_add_one (sv.sample k).re
    have hHi0 : (sv.sample k).re ≤ sv.centerBound + 1 := hAbs.2.trans (add_le_add_right_direct hB 1)
    have hLo0 : -(sv.centerBound + 1) ≤ (sv.sample k).re :=
      (neg_le_neg_direct (add_le_add_right_direct hB 1)).trans hAbs.1
    have hLoR : -R ≤ -(sv.centerBound + 1 + δMax) := by
      have h : sv.centerBound + 1 + δMax ≤ R := by
        have h1 : 0 ≤ su.centerBound + 1 := add_nonneg_rat su.centerBound_nonneg (by decide)
        have h2 := add_le_add_left_rat h1 (sv.centerBound + 1 + δMax)
        have eL : sv.centerBound + 1 + δMax + 0 = sv.centerBound + 1 + δMax := by ring1
        have eR : sv.centerBound + 1 + δMax + (su.centerBound + 1) = R := by dsimp only [R]; ring1
        rwa [eL, eR] at h2
      exact neg_le_neg_direct h
    have hHiR : sv.centerBound + 1 ≤ R := by
      have h1 : 0 ≤ su.centerBound + δMax + 1 :=
        add_nonneg_rat (add_nonneg_rat su.centerBound_nonneg δMaxPos.le) (by decide)
      have h2 := add_le_add_left_rat h1 (sv.centerBound + 1)
      have eL : sv.centerBound + 1 + 0 = sv.centerBound + 1 := by ring1
      have eR : sv.centerBound + 1 + (su.centerBound + δMax + 1) = R := by dsimp only [R]; ring1
      rwa [eL, eR] at h2
    refine ⟨⟨hLoR.trans ((neg_le_neg_direct (by
        have h := add_le_add_left_rat δMaxPos.le (sv.centerBound + 1)
        have e : sv.centerBound + 1 + 0 = sv.centerBound + 1 := by ring1
        rw [e] at h; exact h)).trans hLo0),
      hHi0.trans hHiR⟩,
      ⟨hLoR.trans (by
        have h := sub_le_sub_direct hLo0 hd
        have e : -(sv.centerBound + 1) - δMax = -(sv.centerBound + 1 + δMax) := by ring1
        rwa [e] at h),
       (by
        have h := sub_le_sub_left_direct dPos.le (sv.sample k).re
        have e : (sv.sample k).re - 0 = (sv.sample k).re := by ring1
        rw [e] at h; exact h.trans (hHi0.trans hHiR))⟩⟩
  -- Unified endpoint nudger: nudges `w` (`isRight = false` → `+δ`, `isRight = true` → `-δ`) while
  -- preserving strict sign (`ltTarget = true` → `P < t*Q`, `ltTarget = false` → `t*Q < P`).
  let nudge {w : CoherentNamed} (wReal : NamedEquivalent w.name w.conj.name)
      (isRight ltTarget : Bool) (minIdx : Nat)
      (hBox : ∀ (k : Nat) (δ : Rational), 0 < δ → δ ≤ δMax →
        boxSpan.Contains ((RealProjection.source w).sample k).re ∧
        boxSpan.Contains (if isRight then ((RealProjection.source w).sample k).re - δ
                          else ((RealProjection.source w).sample k).re + δ))
      (hSign : if ltTarget
               then Strict (polyEval f.num w) (t.mul (polyEval f.den w))
               else Strict (t.mul (polyEval f.den w)) (polyEval f.num w)) :
      Σ (c : Rational),
        (if isRight then Strict (Coherence.exact (realPoint c)) w
         else Strict w (Coherence.exact (realPoint c))) ×
        (Σ (m : Nat), PLift (minIdx ≤ m ∧
          (if isRight then ((RealProjection.source w).sample m).re - c ≤ δMax
           else c - ((RealProjection.source w).sample m).re ≤ δMax))) ×
        (if ltTarget
         then Strict (Coherence.exact (realPoint (f.num.eval c)))
                (t.mul (Coherence.exact (realPoint (f.den.eval c))))
         else Strict (t.mul (Coherence.exact (realPoint (f.den.eval c))))
                (Coherence.exact (realPoint (f.num.eval c)))) := by
    let sw := RealProjection.source w
    have eqW := RealProjection.equivalent w wReal
    let ePw := Evaluation.evaluate (gaussianPolynomial f.num) sw
    let eQw := Evaluation.evaluate (gaussianPolynomial f.den) sw
    have eqPw := CoherentEvaluation.evaluate_agrees (gaussianPolynomial f.num) w sw eqW
    have eqTQw := CoherentEvaluation.mul_agrees t (polyEval f.den w) st eQw eqT
      (CoherentEvaluation.evaluate_agrees (gaussianPolynomial f.den) w sw eqW)
    have hSampleP : ∀ k, (ePw.sample k).re = f.num.eval (sw.sample k).re := fun k => by
      have hSrc : sw.sample k = realPoint (sw.sample k).re := by
        apply Gaussian.Basic.ext
        · rfl
        · exact RealProjection.source_sample_im w k
      change ((gaussianPolynomial f.num).eval (sw.sample k)).re = _
      rw [hSrc, eval_gaussianPolynomial_real]; rfl
    have hSampleTQ : ∀ k, ((st.mul eQw).sample k).re = (st.sample k).re * f.den.eval (sw.sample k).re := fun k => by
      have hSrc : sw.sample k = realPoint (sw.sample k).re := by
        apply Gaussian.Basic.ext
        · rfl
        · exact RealProjection.source_sample_im w k
      rw [GeometricApproximation.mul_sample]
      change ((st.sample k) * (gaussianPolynomial f.den).eval (sw.sample k)).re =
        (st.sample k).re * f.den.eval (sw.sample k).re
      rw [hSrc, eval_gaussianPolynomial_real]
      change (st.sample k).re * f.den.eval (sw.sample k).re - (st.sample k).im * 0 =
        (st.sample k).re * f.den.eval (sw.sample k).re
      ring1
    -- Extract gap and starting index from `hSign` regardless of `ltTarget`.
    let ⟨gSign, gSignPos, idxSign, hSignBound⟩ :
        Σ (g : Rational), PLift (0 < g) × (m0 : Nat) ×
          PLift (∀ k, m0 ≤ k →
            if ltTarget
            then g ≤ (st.sample k).re * f.den.eval (sw.sample k).re - f.num.eval (sw.sample k).re
            else g ≤ f.num.eval (sw.sample k).re - (st.sample k).re * f.den.eval (sw.sample k).re) := by
      cases ltTarget with
      | true =>
        let h1 := (hSign.replaceFirst (target := CoherentNamed.ofApproximation ePw.toApproximation) eqPw).2.val
        let h2 := (h1.replaceSecond (target := CoherentNamed.ofApproximation (st.mul eQw).toApproximation) eqTQw).2.val
        let m0 := Nat.max (show Nat from h2.firstState) (show Nat from h2.secondState)
        refine ⟨h2.gap, ⟨h2.positive⟩, m0, ⟨fun k hk => ?_⟩⟩
        have h := h2.lower ⟨k, Nat.le_trans (nat_le_max_left _ _) hk, rfl⟩
          ⟨k, Nat.le_trans (nat_le_max_right _ _) hk, rfl⟩
        change h2.gap ≤ ((st.mul eQw).sample k).re - (ePw.sample k).re at h
        rw [hSampleP k, hSampleTQ k] at h; exact h
      | false =>
        let h1 := (hSign.replaceFirst
          (target := CoherentNamed.ofApproximation (st.mul eQw).toApproximation) eqTQw).2.val
        let h2 := (h1.replaceSecond (target := CoherentNamed.ofApproximation ePw.toApproximation) eqPw).2.val
        let m0 := Nat.max (show Nat from h2.firstState) (show Nat from h2.secondState)
        refine ⟨h2.gap, ⟨h2.positive⟩, m0, ⟨fun k hk => ?_⟩⟩
        have h := h2.lower ⟨k, Nat.le_trans (nat_le_max_left _ _) hk, rfl⟩
          ⟨k, Nat.le_trans (nat_le_max_right _ _) hk, rfl⟩
        change h2.gap ≤ (ePw.sample k).re - ((st.mul eQw).sample k).re at h
        rw [hSampleP k, hSampleTQ k] at h; exact h
    let δ := min δMax (gSign / (4 * (L + 1)))
    have δPos : 0 < δ :=
      min_rat_lt δMaxPos (div_pos_direct gSignPos.down
        (mul_pos_direct (by decide) (add_pos_of_nonneg_of_pos_direct LNonneg (by decide))))
    have δLeMax : δ ≤ δMax := min_rat_le_left _ _
    have δLeStep : δ ≤ gSign / (4 * (L + 1)) := min_rat_le_right _ _
    have δ2Pos : 0 < δ / 2 := div_pos_direct δPos (by decide)
    let kW := sw.toApproximation.refineIndex 0 ((δ / 2) ^ 2) (pow_pos_direct δ2Pos 2)
    let m : Nat := Nat.max (Nat.max minIdx kW) idxSign
    let c : Rational := if isRight then (sw.sample m).re - δ else (sw.sample m).re + δ
    have hKWLe : kW ≤ m := Nat.le_trans (nat_le_max_right _ _) (nat_le_max_left _ _)
    have hSampleClose : ∀ {k : Nat}, m ≤ k →
        -(δ / 2) ≤ (sw.sample k).re - (sw.sample m).re ∧ (sw.sample k).re - (sw.sample m).re ≤ δ / 2 := fun {k} hk => by
      have hQ : quarterRadius sw.errorScale m < (δ / 2) ^ 2 :=
        (quarterRadius_antitone sw.errorScale_nonneg hKWLe).trans_lt
          (sw.toApproximation.refineIndex_accurate 0 ((δ / 2) ^ 2) (pow_pos_direct δ2Pos 2))
      have hSq : ((sw.sample k).re - (sw.sample m).re) ^ 2 ≤ (δ / 2) ^ 2 :=
        (re_sub_sq_le_basic_normSq (sw.sample k) (sw.sample m)).trans ((sw.later_close hk).trans hQ.le)
      exact Rat.Bounds.Square.signed_bounds_of_sq_le_sq δ2Pos.le hSq
    have hDiffSq : ∀ {k : Nat}, m ≤ k → (c - (sw.sample k).re) ^ 2 ≤ (2 * δ) ^ 2 := fun {k} hk => by
      have ⟨hLo, hHi⟩ := hSampleClose hk
      have hBound2 : -(2 * δ) ≤ c - (sw.sample k).re ∧ c - (sw.sample k).re ≤ 2 * δ := by
        cases isRight with
        | false =>
          dsimp only [c]
          have hUp : (sw.sample m).re + δ - (sw.sample k).re ≤ δ + δ / 2 := by
            have h1 := neg_le_neg_direct hLo
            have h2 := add_le_add_left_rat h1 δ
            have eL : δ + -((sw.sample k).re - (sw.sample m).re) = (sw.sample m).re + δ - (sw.sample k).re := by ring1
            have eR : δ + -( -(δ / 2)) = δ + δ / 2 := by ring1
            rwa [eL, eR] at h2
          have hLow : 0 ≤ (sw.sample m).re + δ - (sw.sample k).re := by
            have h1 := sub_le_sub_left_direct hHi δ
            have eL : δ - δ / 2 = δ / 2 := hSubHalf δ
            have eR : δ - ((sw.sample k).re - (sw.sample m).re) = (sw.sample m).re + δ - (sw.sample k).re := by ring1
            rw [eL, eR] at h1; exact δ2Pos.le.trans h1
          have h2δPos : 0 ≤ 2 * δ := mul_nonneg_direct (by decide) δPos.le
          have hNegLe0 : -(2 * δ) ≤ 0 := neg_nonpos_rat h2δPos
          have hLe2δ : δ + δ / 2 ≤ 2 * δ := by
            have hHalfLe : δ / 2 ≤ δ := by
              have h1 := sub_le_sub_left_direct δ2Pos.le δ
              rw [hSubHalf] at h1
              have e : δ - 0 = δ := by ring1
              rw [e] at h1; exact h1
            have h := add_le_add_left_rat hHalfLe δ
            have eR : δ + δ = 2 * δ := by ring1
            rw [eR] at h; exact h
          exact ⟨hNegLe0.trans hLow, hUp.trans hLe2δ⟩
        | true =>
          dsimp only [c]
          have hLow : -(δ + δ / 2) ≤ (sw.sample m).re - δ - (sw.sample k).re := by
            have h1 := neg_le_neg_direct hHi
            have h2 := add_le_add_left_rat h1 (-δ)
            have eL : -δ + -(δ / 2) = -(δ + δ / 2) := by ring1
            have eR : -δ + -((sw.sample k).re - (sw.sample m).re) = (sw.sample m).re - δ - (sw.sample k).re := by ring1
            rwa [eL, eR] at h2
          have hUp : (sw.sample m).re - δ - (sw.sample k).re ≤ 0 := by
            have h1 := neg_le_neg_direct hLo
            have h2 := add_le_add_left_rat h1 (-δ)
            have eL : -δ + -((sw.sample k).re - (sw.sample m).re) = (sw.sample m).re - δ - (sw.sample k).re := by ring1
            have eR : -δ + -(-(δ / 2)) = -(δ / 2) := by
              have e1 : -δ + -(-(δ / 2)) = -(δ - δ / 2) := by ring1
              rw [e1, hSubHalf]
            rw [eL, eR] at h2
            exact h2.trans (neg_nonpos_rat δ2Pos.le)
          have h2δPos : 0 ≤ 2 * δ := mul_nonneg_direct (by decide) δPos.le
          have hLe2δ : δ + δ / 2 ≤ 2 * δ := by
            have hHalfLe : δ / 2 ≤ δ := by
              have h1 := sub_le_sub_left_direct δ2Pos.le δ
              rw [hSubHalf] at h1
              have e : δ - 0 = δ := by ring1
              rw [e] at h1; exact h1
            have h := add_le_add_left_rat hHalfLe δ
            have eR : δ + δ = 2 * δ := by ring1
            rw [eR] at h; exact h
          exact ⟨(neg_le_neg_direct hLe2δ).trans hLow, hUp.trans h2δPos⟩
      exact sq_le_sq_of_signed_bounds hBound2.1 hBound2.2
    have hErrBound : ∀ {k : Nat}, m ≤ k →
        let err := (f.num.eval c - (st.sample k).re * f.den.eval c) -
          (f.num.eval (sw.sample k).re - (st.sample k).re * f.den.eval (sw.sample k).re);
        -(gSign / 2) ≤ err ∧ err ≤ gSign / 2 := fun {k} hk => by
      have hInC : boxSpan.Contains c := (hBox m δ δPos δLeMax).2
      have hInK : boxSpan.Contains (sw.sample k).re := (hBox k δ δPos δLeMax).1
      have hLip := hLipDiff c (sw.sample k).re (st.sample k).re hInC hInK (hTBound k)
      have h2δLe : (2 * δ) ^ 2 ≤ (2 * (gSign / (4 * (L + 1)))) ^ 2 :=
        pow_le_pow_direct (mul_nonneg_direct (by decide) δPos.le)
          (mul_le_mul_of_nonneg_left_direct δLeStep (by decide)) 2
      have hSqLe : ((f.num.eval c - (st.sample k).re * f.den.eval c) -
          (f.num.eval (sw.sample k).re - (st.sample k).re * f.den.eval (sw.sample k).re)) ^ 2 ≤ (gSign / 2) ^ 2 :=
        hLip.trans ((mul_le_mul_of_nonneg_left_direct ((hDiffSq hk).trans h2δLe) LNonneg).trans
          (hStepSq gSign gSignPos.down))
      exact Rat.Bounds.Square.signed_bounds_of_sq_le_sq (div_pos_direct gSignPos.down (by decide)).le hSqLe
    have hOrder : if isRight then Strict (Coherence.exact (realPoint c)) w
                  else Strict w (Coherence.exact (realPoint c)) := by
      cases isRight with
      | false =>
        dsimp only [c]
        have hProj : Strict (CoherentNamed.ofApproximation sw.toApproximation)
            (Coherence.exact (realPoint ((sw.sample m).re + δ))) :=
          { firstState := m
            firstPersists := fun ⟨k, _, hk⟩ => ⟨k, Nat.zero_le k, hk⟩
            secondState := (Coherence.exact (realPoint ((sw.sample m).re + δ))).name.state
            secondPersists := fun hv => hv
            gap := δ / 2
            positive := δ2Pos
            lower := fun {vx vy} hvx hvy => by
              obtain ⟨k, hk, hvxEq⟩ := hvx; have hvyEq : vy = realPoint ((sw.sample m).re + δ) := hvy
              have hSub := sub_le_sub_left_direct (hSampleClose hk).2 δ
              rw [hSubHalf] at hSub
              have eR : δ - ((sw.sample k).re - (sw.sample m).re) =
                  ((sw.sample m).re + δ) - (sw.sample k).re := by ring1
              rw [eR] at hSub; rw [hvxEq, hvyEq]; exact hSub }
        exact (hProj.replaceFirst eqW.symm).2.val
      | true =>
        dsimp only [c]
        have hProj : Strict (Coherence.exact (realPoint ((sw.sample m).re - δ)))
            (CoherentNamed.ofApproximation sw.toApproximation) :=
          { firstState := (Coherence.exact (realPoint ((sw.sample m).re - δ))).name.state
            firstPersists := fun hv => hv
            secondState := m
            secondPersists := fun ⟨k, _, hk⟩ => ⟨k, Nat.zero_le k, hk⟩
            gap := δ / 2
            positive := δ2Pos
            lower := fun {vx vy} hvx hvy => by
              have hvxEq : vx = realPoint ((sw.sample m).re - δ) := hvx; obtain ⟨k, hk, hvyEq⟩ := hvy
              have hAdd := add_le_add_left_rat (hSampleClose hk).1 δ
              have eL : δ + -(δ / 2) = δ / 2 := by
                have e : δ + -(δ / 2) = δ - δ / 2 := by ring1
                rw [e, hSubHalf]
              have eR : δ + ((sw.sample k).re - (sw.sample m).re) =
                  (sw.sample k).re - ((sw.sample m).re - δ) := by ring1
              rw [eL, eR] at hAdd; rw [hvxEq, hvyEq]; exact hAdd }
        exact (hProj.replaceSecond eqW.symm).2.val
    let hCloseM : Σ (m' : Nat), PLift (minIdx ≤ m' ∧
        (if isRight then (sw.sample m').re - c ≤ δMax else c - (sw.sample m').re ≤ δMax)) :=
      ⟨m, ⟨Nat.le_trans (nat_le_max_left _ _) (nat_le_max_left _ _), by
        cases isRight with
        | false =>
          change (sw.sample m).re + δ - (sw.sample m).re ≤ δMax
          have e : (sw.sample m).re + δ - (sw.sample m).re = δ := by ring1
          rw [e]; exact δLeMax
        | true =>
          change (sw.sample m).re - ((sw.sample m).re - δ) ≤ δMax
          have e : (sw.sample m).re - ((sw.sample m).re - δ) = δ := by ring1
          rw [e]; exact δLeMax⟩⟩
    let qC := GeometricApproximation.exact (realPoint (f.den.eval c))
    have hAgC := CoherentEvaluation.mul_agrees t (Coherence.exact (realPoint (f.den.eval c))) st qC eqT
      (CoherentEvaluation.exact_agrees _)
    have hQSample : ∀ k, ((st.mul qC).sample k).re = (st.sample k).re * f.den.eval c := fun k => by
      rw [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample]
      change (st.sample k).re * f.den.eval c - (st.sample k).im * 0 = (st.sample k).re * f.den.eval c
      ring1
    have hSignC : if ltTarget
        then Strict (Coherence.exact (realPoint (f.num.eval c)))
               (t.mul (Coherence.exact (realPoint (f.den.eval c))))
        else Strict (t.mul (Coherence.exact (realPoint (f.den.eval c))))
               (Coherence.exact (realPoint (f.num.eval c))) := by
      cases ltTarget with
      | true =>
        have hSt : Strict (Coherence.exact (realPoint (f.num.eval c)))
            (CoherentNamed.ofApproximation (st.mul qC).toApproximation) :=
          { firstState := (Coherence.exact (realPoint (f.num.eval c))).name.state
            firstPersists := fun hv => hv
            secondState := m
            secondPersists := fun ⟨k, _, hk⟩ => ⟨k, Nat.zero_le k, hk⟩
            gap := gSign / 2
            positive := div_pos_direct gSignPos.down (by decide)
            lower := fun {vx vy} hvx hvy => by
              have hvxEq : vx = realPoint (f.num.eval c) := hvx; obtain ⟨k, hk, hvyEq⟩ := hvy
              have hGap := hSignBound.down k (Nat.le_trans (nat_le_max_right _ _) hk)
              have hErr := (hErrBound hk).2
              have hSub := sub_le_sub_direct hGap hErr
              rw [hSubHalf] at hSub
              have eR : ((st.sample k).re * f.den.eval (sw.sample k).re - f.num.eval (sw.sample k).re) -
                  ((f.num.eval c - (st.sample k).re * f.den.eval c) -
                    (f.num.eval (sw.sample k).re - (st.sample k).re * f.den.eval (sw.sample k).re)) =
                  (st.sample k).re * f.den.eval c - f.num.eval c := by ring1
              rw [eR] at hSub; rw [hvxEq, hvyEq]; change gSign / 2 ≤ ((st.mul qC).sample k).re - f.num.eval c
              rw [hQSample k]; exact hSub }
        exact (hSt.replaceSecond hAgC.symm).2.val
      | false =>
        have hSt : Strict (CoherentNamed.ofApproximation (st.mul qC).toApproximation)
            (Coherence.exact (realPoint (f.num.eval c))) :=
          { firstState := m
            firstPersists := fun ⟨k, _, hk⟩ => ⟨k, Nat.zero_le k, hk⟩
            secondState := (Coherence.exact (realPoint (f.num.eval c))).name.state
            secondPersists := fun hv => hv
            gap := gSign / 2
            positive := div_pos_direct gSignPos.down (by decide)
            lower := fun {vx vy} hvx hvy => by
              obtain ⟨k, hk, hvxEq⟩ := hvx; have hvyEq : vy = realPoint (f.num.eval c) := hvy
              have hGap := hSignBound.down k (Nat.le_trans (nat_le_max_right _ _) hk)
              have hErr := (hErrBound hk).1
              have hAdd := add_le_add_direct hGap hErr
              have eL : gSign + -(gSign / 2) = gSign / 2 := by
                have e : gSign + -(gSign / 2) = gSign - gSign / 2 := by ring1
                rw [e, hSubHalf]
              have eR : (f.num.eval (sw.sample k).re - (st.sample k).re * f.den.eval (sw.sample k).re) +
                  ((f.num.eval c - (st.sample k).re * f.den.eval c) -
                    (f.num.eval (sw.sample k).re - (st.sample k).re * f.den.eval (sw.sample k).re)) =
                  f.num.eval c - (st.sample k).re * f.den.eval c := by ring1
              rw [eL, eR] at hAdd; rw [hvxEq, hvyEq]; change gSign / 2 ≤ f.num.eval c - ((st.mul qC).sample k).re
              rw [hQSample k]; exact hAdd }
        exact (hSt.replaceFirst hAgC.symm).2.val
    exact ⟨c, hOrder, hCloseM, hSignC⟩
  -- Helper: turn `P(c) < t * Q(c)` (with `0 < Q(c)` at rational `c ∈ (u, v)`) into `f.evalScalar c < t`!
  let ratDivSign (c : Rational) (hUC : Strict u (Coherence.exact (realPoint c)))
      (hCV : Strict (Coherence.exact (realPoint c)) v) :
      (Strict (Coherence.exact (realPoint (f.num.eval c)))
         (t.mul (Coherence.exact (realPoint (f.den.eval c)))) →
        Strict (Coherence.exact (realPoint (f.evalScalar c))) t) ×
      (Strict (t.mul (Coherence.exact (realPoint (f.den.eval c))))
         (Coherence.exact (realPoint (f.num.eval c))) →
        Strict t (Coherence.exact (realPoint (f.evalScalar c)))) := by
    have hQPos := pos.strictZeroLt (exactReal c) (.inl hUC) (.inl hCV)
    have hQEq : NamedEquivalent (polyEval f.den (Coherence.exact (realPoint c))).name
        (Coherence.exact (realPoint (f.den.eval c))).name := by
      let eQ := Evaluation.evaluate (gaussianPolynomial f.den) (GeometricApproximation.exact (realPoint c))
      have hS : ∀ k, eQ.sample k = (GeometricApproximation.exact (realPoint (f.den.eval c))).sample k := fun k => by
        change (gaussianPolynomial f.den).eval (realPoint c) = realPoint (f.den.eval c)
        exact eval_gaussianPolynomial_real f.den c
      exact (CoherentEvaluation.evaluate_agrees _ _ _ (CoherentEvaluation.exact_agrees _)).trans
        ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
          (CoherentEvaluation.exact_agrees _).symm)
    have hQC : Strict (Coherence.exact 0) (Coherence.exact (realPoint (f.den.eval c))) :=
      (hQPos.replaceSecond hQEq).2.val
    have hQScalarPos : 0 < f.den.eval c := by
      have h := hQC.lower (by change _ = _; rfl) (by change _ = _; rfl)
      change hQC.gap ≤ f.den.eval c - 0 at h
      have e : f.den.eval c - 0 = f.den.eval c := by ring1
      rw [e] at h; exact hQC.positive.trans_le h
    have hDivEq : NamedEquivalent
        (divOfStrictPos (Coherence.exact (realPoint (f.num.eval c)))
          (Coherence.exact (realPoint (f.den.eval c))) hQC).name
        (Coherence.exact (realPoint (f.evalScalar c))).name := by
      have hMul : NamedEquivalent
          ((Coherence.exact (realPoint (f.evalScalar c))).mul
            (Coherence.exact (realPoint (f.den.eval c)))).name
          (Coherence.exact (realPoint (f.num.eval c))).name := by
        have hAg := CoherentEvaluation.mul_agrees _ _
          (GeometricApproximation.exact (realPoint (f.evalScalar c)))
          (GeometricApproximation.exact (realPoint (f.den.eval c)))
          (CoherentEvaluation.exact_agrees _) (CoherentEvaluation.exact_agrees _)
        have hS : ∀ k, ((GeometricApproximation.exact (realPoint (f.evalScalar c))).mul
            (GeometricApproximation.exact (realPoint (f.den.eval c)))).sample k =
            (GeometricApproximation.exact (realPoint (f.num.eval c))).sample k := fun k => by
          rw [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample,
              GeometricApproximation.exact_sample, GeometricApproximation.exact_sample]
          apply Gaussian.Basic.ext
          · change (f.num.eval c / f.den.eval c) * f.den.eval c - 0 * 0 = f.num.eval c
            rw [Fraction.Field.div_eq_mul_inv_direct, mul_assoc,
                mul_comm (f.den.eval c)⁻¹ _, Fraction.Field.mul_inv_cancel _ hQScalarPos.ne']
            ring1
          · change (f.num.eval c / f.den.eval c) * 0 + 0 * f.den.eval c = 0; ring1
        exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
          (CoherentEvaluation.exact_agrees _).symm)
      exact equiv_of_mul_equiv_pos hQC ((divOfStrictPos_mul _ _ hQC).trans hMul.symm)
    refine ⟨fun hLt => ?_, fun hGt => ?_⟩
    · exact ((strict_div_lt hQC (exactReal _) tReal (exactReal _) hLt).replaceFirst hDivEq).2.val
    · exact ((strict_lt_div hQC (exactReal _) tReal (exactReal _) hGt).replaceSecond hDivEq).2.val
  -- Helper: from `a - su.sample mU ≤ δMax` and `sv.sample mV - b ≤ δMax`, deduce `a < b`!
  have hALtB : ∀ {a b : Rational} {mU mV : Nat},
      (show Nat from uvP.firstState) ≤ mU → (show Nat from uvP.secondState) ≤ mV →
      a - (su.sample mU).re ≤ δMax → (sv.sample mV).re - b ≤ δMax → a < b := fun {a b mU mV} hU hV hA hB => by
    have hGap := uvP.lower ⟨mU, hU, rfl⟩ ⟨mV, hV, rfl⟩
    change uvP.gap ≤ (sv.sample mV).re - (su.sample mU).re at hGap
    have hSub := sub_le_sub_direct hGap (add_le_add_direct hA hB)
    have eR : ((sv.sample mV).re - (su.sample mU).re) - ((a - (su.sample mU).re) + ((sv.sample mV).re - b)) =
        b - a := by ring1
    have hPos : 0 < uvP.gap - (δMax + δMax) := by
      dsimp only [δMax]; rw [Fraction.Field.div_eq_mul_inv_direct]
      have hC : (0 : Rational) < 1 - ((4 : Rational)⁻¹ + (4 : Rational)⁻¹) := by decide
      have hM := mul_pos_direct uvP.positive hC
      have e : uvP.gap * (1 - ((4 : Rational)⁻¹ + (4 : Rational)⁻¹)) =
          uvP.gap - (uvP.gap * (4 : Rational)⁻¹ + uvP.gap * (4 : Rational)⁻¹) := by ring1
      rwa [e] at hM
    rw [eR] at hSub
    have hBA := hPos.trans_le hSub
    have hAdd := add_lt_add_right_direct hBA a
    have eL : (0 : Rational) + a = a := by ring1
    have eR2 : (b - a) + a = b := by ring1
    rwa [eL, eR2] at hAdd
  let huPos := pos.strictZeroLt uReal (.inr (NamedEquivalent.refl _)) (.inl uv)
  let hvPos := pos.strictZeroLt vReal (.inl uv) (.inr (NamedEquivalent.refl _))
  match signs with
  | .inl ⟨hULt, hVGt⟩ =>
    have hP_U : Strict (polyEval f.num u) (t.mul (polyEval f.den u)) :=
      ((strict_mul_pos hULt huPos (f.eval_real uReal huPos) tReal (polyEval_real f.den uReal)).replaceFirst
        (f.eval_mul_den u huPos)).2.val
    have hP_V : Strict (t.mul (polyEval f.den v)) (polyEval f.num v) :=
      ((strict_mul_pos hVGt hvPos tReal (f.eval_real vReal hvPos) (polyEval_real f.den vReal)).replaceSecond
        (f.eval_mul_den v hvPos)).2.val
    let ⟨a, hULtA, ⟨mU, ⟨hmU, hAClose⟩⟩, hSignA⟩ := nudge uReal false true uvP.firstState hBoxU hP_U
    let ⟨b, hBLtV, ⟨mV, ⟨hmV, hBClose⟩⟩, hSignB⟩ := nudge vReal true false uvP.secondState hBoxV hP_V
    have hAB : a < b := hALtB hmU hmV hAClose hBClose
    have hALtV : Strict (Coherence.exact (realPoint a)) v := (exactStrict hAB).trans hBLtV
    have hULtB : Strict u (Coherence.exact (realPoint b)) := hULtA.trans (exactStrict hAB)
    exact ⟨⟨a, b, hAB.le⟩, hULtA, hBLtV,
      .inl ⟨(ratDivSign a hULtA hALtV).1 hSignA, (ratDivSign b hULtB hBLtV).2 hSignB⟩⟩
  | .inr ⟨hUGt, hVLt⟩ =>
    have hP_U : Strict (t.mul (polyEval f.den u)) (polyEval f.num u) :=
      ((strict_mul_pos hUGt huPos tReal (f.eval_real uReal huPos) (polyEval_real f.den uReal)).replaceSecond
        (f.eval_mul_den u huPos)).2.val
    have hP_V : Strict (polyEval f.num v) (t.mul (polyEval f.den v)) :=
      ((strict_mul_pos hVLt hvPos (f.eval_real vReal hvPos) tReal (polyEval_real f.den vReal)).replaceFirst
        (f.eval_mul_den v hvPos)).2.val
    let ⟨a, hULtA, ⟨mU, ⟨hmU, hAClose⟩⟩, hSignA⟩ := nudge uReal false false uvP.firstState hBoxU hP_U
    let ⟨b, hBLtV, ⟨mV, ⟨hmV, hBClose⟩⟩, hSignB⟩ := nudge vReal true true uvP.secondState hBoxV hP_V
    have hAB : a < b := hALtB hmU hmV hAClose hBClose
    have hALtV : Strict (Coherence.exact (realPoint a)) v := (exactStrict hAB).trans hBLtV
    have hULtB : Strict u (Coherence.exact (realPoint b)) := hULtA.trans (exactStrict hAB)
    exact ⟨⟨a, b, hAB.le⟩, hULtA, hBLtV,
      .inr ⟨(ratDivSign a hULtA hALtV).2 hSignA, (ratDivSign b hULtB hBLtV).1 hSignB⟩⟩

set_option genInjectivity false in
/-- State of constructive bisection for `f(x) = t` inside a rational bracket `orig`. -/
private inductive RatBisectState (f : Map) (t : CoherentNamed) (orig : Bounds) : Type where
  | exact (point : Rational) (contained : orig.Contains point)
      (hit : NamedEquivalent (Coherence.exact (realPoint (f.evalScalar point))).name t.name) :
      RatBisectState f t orig
  | bracket (span : Bounds) (sub : orig.lower ≤ span.lower ∧ span.upper ≤ orig.upper)
      (signs : RatSignPair f t span) :
      RatBisectState f t orig

constructive_injectivity RatBisectState

private def RatBisectState.point {f : Map} {t : CoherentNamed} {orig : Bounds} :
    RatBisectState f t orig → Rational
  | .exact q _ _ => q
  | .bracket s _ _ => s.lower

private theorem RatBisectState.point_in {f : Map} {t : CoherentNamed} {orig : Bounds}
    (st : RatBisectState f t orig) : orig.Contains st.point :=
  match st with
  | .exact _ hc _ => hc
  | .bracket s sub _ => ⟨sub.1, s.valid.trans sub.2⟩

private def ratBisectStep (f : Map) {t : CoherentNamed} (tOwner : Sidecar t)
    (tReal : NamedEquivalent t.name t.conj.name) {orig : Bounds}
    (st : RatBisectState f t orig) : RatBisectState f t orig :=
  match st with
  | .exact q hc hit => .exact q hc hit
  | .bracket s sub signs =>
    let mid := (s.lower + s.upper) / 2
    have hLoLeMid : s.lower ≤ mid := by
      have h := add_le_add_left_rat s.valid s.lower
      have hM := mul_le_mul_of_nonneg_right_direct h (show (0 : Rational) ≤ (2 : Rational)⁻¹ by decide)
      have eL : (s.lower + s.lower) * (2 : Rational)⁻¹ = s.lower := by
        have h2 : (2 : Rational) * (2 : Rational)⁻¹ = 1 := by decide
        calc (s.lower + s.lower) * (2 : Rational)⁻¹ = s.lower * (2 * (2 : Rational)⁻¹) := by ring1
          _ = s.lower * 1 := by rw [h2]
          _ = s.lower := by ring1
      have eR : (s.lower + s.upper) * (2 : Rational)⁻¹ = mid := (Fraction.Field.div_eq_mul_inv_direct _ 2).symm
      rwa [eL, eR] at hM
    have hMidLeHi : mid ≤ s.upper := by
      have h := add_le_add_right_direct s.valid s.upper
      have hM := mul_le_mul_of_nonneg_right_direct h (show (0 : Rational) ≤ (2 : Rational)⁻¹ by decide)
      have eL : (s.lower + s.upper) * (2 : Rational)⁻¹ = mid := (Fraction.Field.div_eq_mul_inv_direct _ 2).symm
      have eR : (s.upper + s.upper) * (2 : Rational)⁻¹ = s.upper := by
        have h2 : (2 : Rational) * (2 : Rational)⁻¹ = 1 := by decide
        calc (s.upper + s.upper) * (2 : Rational)⁻¹ = s.upper * (2 * (2 : Rational)⁻¹) := by ring1
          _ = s.upper * 1 := by rw [h2]
          _ = s.upper := by ring1
      rwa [eL, eR] at hM
    let val := f.evalScalar mid
    let valOwner : Sidecar (Coherence.exact (realPoint val)) :=
      Sidecar.ofRational (RationalSidecar.exact (realPoint val))
    match (Sidecar.compareOrder valOwner tOwner (exactReal val) tReal).order with
    | .inl eq => .exact mid ⟨sub.1.trans hLoLeMid, hMidLeHi.trans sub.2⟩ eq
    | .inr (.inl lt) =>
      match signs with
      | .inl ⟨_, hiGt⟩ => .bracket ⟨mid, s.upper, hMidLeHi⟩ ⟨sub.1.trans hLoLeMid, sub.2⟩ (.inl ⟨lt, hiGt⟩)
      | .inr ⟨loGt, _⟩ => .bracket ⟨s.lower, mid, hLoLeMid⟩ ⟨sub.1, hMidLeHi.trans sub.2⟩ (.inr ⟨loGt, lt⟩)
    | .inr (.inr gt) =>
      match signs with
      | .inl ⟨loLt, _⟩ => .bracket ⟨s.lower, mid, hLoLeMid⟩ ⟨sub.1, hMidLeHi.trans sub.2⟩ (.inl ⟨loLt, gt⟩)
      | .inr ⟨_, hiLt⟩ => .bracket ⟨mid, s.upper, hMidLeHi⟩ ⟨sub.1.trans hLoLeMid, sub.2⟩ (.inr ⟨gt, hiLt⟩)

private def ratBisectIter (f : Map) {t : CoherentNamed} (tOwner : Sidecar t)
    (tReal : NamedEquivalent t.name t.conj.name) {orig : Bounds}
    (init : RatBisectState f t orig) : Nat → RatBisectState f t orig
  | 0 => init
  | k + 1 => ratBisectStep f tOwner tReal (ratBisectIter f tOwner tReal init k)

private def RatBisectState.width {f : Map} {t : CoherentNamed} {orig : Bounds} :
    RatBisectState f t orig → Rational
  | .exact _ _ _ => 0
  | .bracket s _ _ => s.upper - s.lower

private theorem ratBisectStep_contains_later {f : Map} {t : CoherentNamed}
    (tOwner : Sidecar t) (tReal : NamedEquivalent t.name t.conj.name) {orig : Bounds}
    (st : RatBisectState f t orig) :
    match st with
    | .exact q _ _ => (ratBisectStep f tOwner tReal st).point = q ∧ (ratBisectStep f tOwner tReal st).width = 0
    | .bracket s _ _ =>
      let st' := ratBisectStep f tOwner tReal st
      s.Contains st'.point ∧
      st'.width ≤ (s.upper - s.lower) / 2 ∧
      (match st' with
       | .exact _ _ _ => True
       | .bracket s' _ _ => s.lower ≤ s'.lower ∧ s'.upper ≤ s.upper) := by
  cases st with
  | exact q hc hit => exact ⟨rfl, rfl⟩
  | bracket s sub signs =>
    dsimp only [ratBisectStep]
    have hHalf : (s.upper - (s.lower + s.upper) / 2) = (s.upper - s.lower) / 2 ∧
        ((s.lower + s.upper) / 2 - s.lower) = (s.upper - s.lower) / 2 := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      have h2 : (2 : Rational)⁻¹ + (2 : Rational)⁻¹ = 1 := by decide
      constructor
      · calc s.upper - (s.lower + s.upper) * (2 : Rational)⁻¹
            = s.upper * ((2 : Rational)⁻¹ + (2 : Rational)⁻¹) - (s.lower + s.upper) * (2 : Rational)⁻¹ := by
              rw [h2]; ring1
          _ = (s.upper - s.lower) * (2 : Rational)⁻¹ := by ring1
      · calc (s.lower + s.upper) * (2 : Rational)⁻¹ - s.lower
            = (s.lower + s.upper) * (2 : Rational)⁻¹ - s.lower * ((2 : Rational)⁻¹ + (2 : Rational)⁻¹) := by
              rw [h2]; ring1
          _ = (s.upper - s.lower) * (2 : Rational)⁻¹ := by ring1
    have hWidthNonneg : 0 ≤ (s.upper - s.lower) / 2 :=
      div_nonneg_direct (sub_nonneg_rat s.valid) (by decide)
    have hLoLeMid : s.lower ≤ (s.lower + s.upper) / 2 := by
      have h := add_le_add_left_rat hWidthNonneg s.lower
      have eL : s.lower + 0 = s.lower := by ring1
      have eR : s.lower + (s.upper - s.lower) / 2 = (s.lower + s.upper) / 2 := by
        rw [← hHalf.2]; ring1
      rwa [eL, eR] at h
    have hMidLeHi : (s.lower + s.upper) / 2 ≤ s.upper := by
      have h := sub_le_sub_left_direct hWidthNonneg s.upper
      have eR : s.upper - 0 = s.upper := by ring1
      have eL : s.upper - (s.upper - s.lower) / 2 = (s.lower + s.upper) / 2 := by
        rw [← hHalf.1]; ring1
      rwa [eL, eR] at h
    let midVal := f.evalScalar ((s.lower + s.upper) / 2)
    cases hCmp : (Sidecar.compareOrder (Sidecar.ofRational (RationalSidecar.exact (realPoint midVal)))
      tOwner (exactReal midVal) tReal).order with
    | inl eq =>
      exact ⟨⟨hLoLeMid, hMidLeHi⟩, hWidthNonneg, trivial⟩
    | inr dir =>
      cases dir with
      | inl lt =>
        cases signs with
        | inl p =>
          refine ⟨⟨hLoLeMid, hMidLeHi⟩, ?_, hLoLeMid, le_refl _⟩
          change s.upper - (s.lower + s.upper) / 2 ≤ (s.upper - s.lower) / 2
          rw [hHalf.1]
        | inr p =>
          refine ⟨⟨le_refl _, s.valid⟩, ?_, le_refl _, hMidLeHi⟩
          change (s.lower + s.upper) / 2 - s.lower ≤ (s.upper - s.lower) / 2
          rw [hHalf.2]
      | inr gt =>
        cases signs with
        | inl p =>
          refine ⟨⟨le_refl _, s.valid⟩, ?_, le_refl _, hMidLeHi⟩
          change (s.lower + s.upper) / 2 - s.lower ≤ (s.upper - s.lower) / 2
          rw [hHalf.2]
        | inr p =>
          refine ⟨⟨hLoLeMid, hMidLeHi⟩, ?_, hLoLeMid, le_refl _⟩
          change s.upper - (s.lower + s.upper) / 2 ≤ (s.upper - s.lower) / 2
          rw [hHalf.1]

set_option genInjectivity false in
/-- Certified output of constructive rational-map IVT `f(root) ≃ t` on `(u, v)`. -/
structure RatPreimageResult (f : Map) (u v t : CoherentNamed) : Type 2 where
  /-- Constructed operationally real preimage channel strictly inside `(u, v)`. -/
  root : CoherentNamed
  /-- Operational realness of `root`. -/
  rootReal : NamedEquivalent root.name root.conj.name
  /-- Strict lower containment `u < root`. -/
  leftStrict : Strict u root
  /-- Strict upper containment `root < v`. -/
  rightStrict : Strict root v
  /-- Denominator positivity `0 < Q(root)`. -/
  denPos : Strict (Coherence.exact 0) (polyEval f.den root)
  /-- Exact rational-map preimage equation `f(root) ≃ t`. -/
  imageEq : NamedEquivalent (f.eval root denPos).name t.name
  /-- Cleared-denominator preimage equation `P(root) ≃ t · Q(root)`. -/
  mulEq : NamedEquivalent (polyEval f.num root).name (t.mul (polyEval f.den root)).name

constructive_injectivity RatPreimageResult

private theorem ratBisectIter_invariants (f : Map) {t : CoherentNamed} (tOwner : Sidecar t)
    (tReal : NamedEquivalent t.name t.conj.name) {orig : Bounds}
    (init : RatBisectState f t orig) :
    ∀ k : Nat,
      (∀ j, k ≤ j →
        ((ratBisectIter f tOwner tReal init j).point - (ratBisectIter f tOwner tReal init k).point) ^ 2 ≤
          quarterRadius (init.width ^ 2) k) ∧
      (ratBisectIter f tOwner tReal init k).width ^ 2 ≤ quarterRadius (init.width ^ 2) k := by
  have hContains : ∀ (j : Nat) (st : RatBisectState f t orig),
      match st with
      | .exact q _ _ => (ratBisectIter f tOwner tReal st j).point = q
      | .bracket s _ _ => s.Contains (ratBisectIter f tOwner tReal st j).point := by
    intro j
    induction j with
    | zero =>
      intro st
      cases st with
      | exact q _ _ => rfl
      | bracket s _ _ => exact ⟨le_refl _, s.valid⟩
    | succ m ih =>
      intro st
      have hShift : ∀ n (s0 : RatBisectState f t orig),
          ratBisectIter f tOwner tReal s0 (n + 1) =
            ratBisectIter f tOwner tReal (ratBisectStep f tOwner tReal s0) n := by
        intro n
        induction n with
        | zero => intro s0; rfl
        | succ p ihp =>
          intro s0
          change ratBisectStep f tOwner tReal (ratBisectIter f tOwner tReal s0 (p + 1)) =
            ratBisectStep f tOwner tReal (ratBisectIter f tOwner tReal (ratBisectStep f tOwner tReal s0) p)
          rw [ihp s0]
      rw [hShift m st]
      have hStep := ratBisectStep_contains_later tOwner tReal st
      cases st with
      | exact q hc hit =>
        exact ih (.exact q hc hit)
      | bracket s sub signs =>
        dsimp only at hStep
        have hIh := ih (ratBisectStep f tOwner tReal (.bracket s sub signs))
        cases hNext : ratBisectStep f tOwner tReal (.bracket s sub signs) with
        | exact q' hc' hit' =>
          rw [hNext] at hStep hIh
          rw [hIh]; exact hStep.1
        | bracket s' sub' signs' =>
          rw [hNext] at hStep hIh
          exact ⟨hStep.2.2.1.trans hIh.1, hIh.2.trans hStep.2.2.2⟩
  have hWidth : ∀ (k : Nat) (st : RatBisectState f t orig),
      (ratBisectIter f tOwner tReal st k).width ^ 2 ≤ quarterRadius (st.width ^ 2) k := by
    intro k
    induction k with
    | zero =>
      intro st
      change st.width ^ 2 ≤ quarterRadius (st.width ^ 2) 0
      rw [quarterRadius_eq_mul_pow, pow_zero, mul_one]
    | succ m ih =>
      intro st
      have hStep := ratBisectStep_contains_later tOwner tReal (ratBisectIter f tOwner tReal st m)
      have hWLe : (ratBisectIter f tOwner tReal st (m + 1)).width ^ 2 ≤
          ((ratBisectIter f tOwner tReal st m).width / 2) ^ 2 := by
        change (ratBisectStep f tOwner tReal (ratBisectIter f tOwner tReal st m)).width ^ 2 ≤ _
        cases hM : ratBisectIter f tOwner tReal st m with
        | exact q hc hit =>
          rw [hM] at hStep
          rw [hStep.2]
          change (0 : Rational) ^ 2 ≤ ((0 : Rational) / 2) ^ 2
          decide +kernel
        | bracket s sub signs =>
          rw [hM] at hStep
          have hNonneg : 0 ≤ (ratBisectStep f tOwner tReal (.bracket s sub signs)).width := by
            cases ratBisectStep f tOwner tReal (.bracket s sub signs) with
            | exact _ _ _ => exact le_refl _
            | bracket s' _ _ => exact sub_nonneg_rat s'.valid
          exact pow_le_pow_direct hNonneg hStep.2.1 2
      have eQuarter : ((ratBisectIter f tOwner tReal st m).width / 2) ^ 2 =
          (ratBisectIter f tOwner tReal st m).width ^ 2 / 4 := by
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
        have h24 : (2 : Rational)⁻¹ ^ 2 = (4 : Rational)⁻¹ := by decide
        calc ((ratBisectIter f tOwner tReal st m).width * (2 : Rational)⁻¹) ^ 2
            = (ratBisectIter f tOwner tReal st m).width ^ 2 * (2 : Rational)⁻¹ ^ 2 := by ring1
          _ = (ratBisectIter f tOwner tReal st m).width ^ 2 * (4 : Rational)⁻¹ := by rw [h24]
      rw [eQuarter] at hWLe
      have hPrev : (ratBisectIter f tOwner tReal st m).width ^ 2 / 4 ≤ quarterRadius (st.width ^ 2) m / 4 := by
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
        exact mul_le_mul_of_nonneg_right_direct (ih st) (by decide : (0 : Rational) ≤ (4 : Rational)⁻¹)
      have hQSucc : quarterRadius (st.width ^ 2) m / 4 = quarterRadius (st.width ^ 2) (m + 1) := by
        rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, Fraction.Field.div_eq_mul_inv_direct, pow_succ]
        have hInv : ((1 : Rational) / 4) = (4 : Rational)⁻¹ := by decide
        rw [hInv]; ring1
      rw [hQSucc] at hPrev
      exact hWLe.trans hPrev
  intro k
  refine ⟨fun j hkj => ?_, hWidth k init⟩
  have hAdd : ratBisectIter f tOwner tReal init j =
      ratBisectIter f tOwner tReal (ratBisectIter f tOwner tReal init k) (j - k) := by
    have hGen : ∀ d, ratBisectIter f tOwner tReal init (k + d) =
        ratBisectIter f tOwner tReal (ratBisectIter f tOwner tReal init k) d := by
      intro d
      induction d with
      | zero => rfl
      | succ p ihp =>
        change ratBisectStep f tOwner tReal (ratBisectIter f tOwner tReal init (k + p)) =
          ratBisectStep f tOwner tReal (ratBisectIter f tOwner tReal (ratBisectIter f tOwner tReal init k) p)
        rw [ihp]
    have hEq : k + (j - k) = j := Nat.add_sub_of_le hkj
    have hG := hGen (j - k)
    rw [hEq] at hG
    exact hG
  rw [hAdd]
  have hCont := hContains (j - k) (ratBisectIter f tOwner tReal init k)
  have hW := hWidth k init
  cases hSt : ratBisectIter f tOwner tReal init k with
  | exact q hc hit =>
    rw [hSt] at hCont
    change ((ratBisectIter f tOwner tReal (.exact q hc hit) (j - k)).point - q) ^ 2 ≤ _
    rw [hCont]
    have e0 : (q - q) ^ 2 = 0 := by ring1
    rw [e0]
    exact quarterRadius_nonneg (sq_nonneg_direct init.width) k
  | bracket s sub signs =>
    rw [hSt] at hCont hW
    change ((ratBisectIter f tOwner tReal (.bracket s sub signs) (j - k)).point - s.lower) ^ 2 ≤ _
    have hNonneg : 0 ≤ (ratBisectIter f tOwner tReal (.bracket s sub signs) (j - k)).point - s.lower :=
      sub_nonneg_rat hCont.1
    have hLeW : (ratBisectIter f tOwner tReal (.bracket s sub signs) (j - k)).point - s.lower ≤ s.upper - s.lower :=
      sub_le_sub_right_direct hCont.2 s.lower
    exact (pow_le_pow_direct hNonneg hLeW 2).trans hW

/-- Construct the geometric approximation stream of bisection points inside `span`. -/
private def ratBisectSource (f : Map) {t : CoherentNamed} (tOwner : Sidecar t)
    (tReal : NamedEquivalent t.name t.conj.name) (span : Bounds)
    (innerSigns : RatSignPair f t span) : GeometricApproximation :=
  let init : RatBisectState f t span := .bracket span ⟨le_refl _, le_refl _⟩ innerSigns
  let seq (k : Nat) : RatBisectState f t span := ratBisectIter f tOwner tReal init k
  have hInv := ratBisectIter_invariants f tOwner tReal init
  let cBound : Rational := span.lower ^ 2 + span.upper ^ 2 + 1
  have cBoundNonneg : 0 ≤ cBound :=
    add_nonneg_rat (add_nonneg_rat (sq_nonneg_direct _) (sq_nonneg_direct _)) (by decide)
  have hPtBound : ∀ k, normSq (realPoint (seq k).point) ≤ cBound := fun k => by
    have ⟨hLo, hHi⟩ := (seq k).point_in
    have hSq : (seq k).point ^ 2 ≤ span.lower ^ 2 + span.upper ^ 2 := by
      cases hSign : decide ((0 : Rational) ≤ (seq k).point) with
      | true =>
        have h0 : 0 ≤ (seq k).point := of_decide_eq_true hSign
        have h1 : (seq k).point ^ 2 ≤ span.upper ^ 2 := pow_le_pow_direct h0 hHi 2
        have h2 := add_le_add_direct (sq_nonneg_direct span.lower) h1
        have e : (0 : Rational) + (seq k).point ^ 2 = (seq k).point ^ 2 := by ring1
        rwa [e] at h2
      | false =>
        have h0 : (seq k).point < 0 := lt_of_not_ge (of_decide_eq_false hSign)
        have hNeg0 : 0 ≤ -(seq k).point := by
          have h := neg_le_neg_direct h0.le
          have e : -(0 : Rational) = 0 := by decide
          rw [e] at h; exact h
        have hNegLe : -(seq k).point ≤ -span.lower := neg_le_neg_direct hLo
        have h1 : (-(seq k).point) ^ 2 ≤ (-span.lower) ^ 2 := pow_le_pow_direct hNeg0 hNegLe 2
        have e1 : (-(seq k).point) ^ 2 = (seq k).point ^ 2 := by ring1
        have e2 : (-span.lower) ^ 2 = span.lower ^ 2 := by ring1
        rw [e1, e2] at h1
        have h2 := add_le_add_direct h1 (sq_nonneg_direct span.upper)
        have e : (seq k).point ^ 2 + 0 = (seq k).point ^ 2 := by ring1
        rwa [e] at h2
    change (seq k).point ^ 2 + 0 ^ 2 ≤ cBound
    have e0 : (seq k).point ^ 2 + (0 : Rational) ^ 2 = (seq k).point ^ 2 := by ring1
    rw [e0]
    have h1 := add_le_add_direct hSq (show (0 : Rational) ≤ 1 by decide)
    have e : (seq k).point ^ 2 + 0 = (seq k).point ^ 2 := by ring1
    rwa [e] at h1
  { sample := fun k => realPoint (seq k).point
    errorScale := init.width ^ 2
    errorScale_nonneg := sq_nonneg_direct _
    later_close := fun {i j} hij => by
      change ((seq j).point - (seq i).point) ^ 2 + ((0 : Rational) - 0) ^ 2 ≤
        quarterRadius (init.width ^ 2) i
      have e : ((seq j).point - (seq i).point) ^ 2 + ((0 : Rational) - 0) ^ 2 =
          ((seq j).point - (seq i).point) ^ 2 := by ring1
      rw [e]
      exact (hInv i).1 j hij
    centerBound := cBound
    centerBound_nonneg := cBoundNonneg
    sample_bounded := hPtBound }

/-- Prove `P(r) ≃ t · Q(r)` for the bisection limit `r = ofApproximation (ratBisectSource ...)`. -/
private def ratBisectMulEq (f : Map) {u v t : CoherentNamed}
    (tOwner : Sidecar t) (tReal : NamedEquivalent t.name t.conj.name)
    (pos : PositiveOn f.den u v) (span : Bounds)
    (uLtLo : Strict u (Coherence.exact (realPoint span.lower)))
    (hiLtV : Strict (Coherence.exact (realPoint span.upper)) v)
    (innerSigns : RatSignPair f t span) :
    let r := CoherentNamed.ofApproximation (ratBisectSource f tOwner tReal span innerSigns).toApproximation
    NamedEquivalent (polyEval f.num r).name (t.mul (polyEval f.den r)).name := by
  intro r
  let init : RatBisectState f t span := .bracket span ⟨le_refl _, le_refl _⟩ innerSigns
  let seq (k : Nat) : RatBisectState f t span := ratBisectIter f tOwner tReal init k
  have hInv := ratBisectIter_invariants f tOwner tReal init
  let src := ratBisectSource f tOwner tReal span innerSigns
  let st := RealProjection.source t
  have eqT := RealProjection.equivalent t tReal
  let eP := Evaluation.evaluate (gaussianPolynomial f.num) src
  let eQ := Evaluation.evaluate (gaussianPolynomial f.den) src
  have eqP := CoherentEvaluation.evaluate_agrees (gaussianPolynomial f.num) r src (NamedEquivalent.refl _)
  have eqTQ := CoherentEvaluation.mul_agrees t (polyEval f.den r) st eQ eqT
    (CoherentEvaluation.evaluate_agrees (gaussianPolynomial f.den) r src (NamedEquivalent.refl _))
  let LP := denseEvalSqLipschitzBound f.num span
  let LQ := denseEvalSqLipschitzBound f.den span
  have LPNonneg : 0 ≤ LP := (denseHornerSqBounds_nonneg f.num span).2
  have LQNonneg : 0 ≤ LQ := (denseHornerSqBounds_nonneg f.den span).2
  let T : Rational := st.centerBound + 1
  let L : Rational := 2 * (LP + T ^ 2 * LQ)
  have LNonneg : 0 ≤ L :=
    mul_nonneg_direct (by decide) (add_nonneg_rat LPNonneg (mul_nonneg_direct (sq_nonneg_direct T) LQNonneg))
  have hTBound : ∀ k, (st.sample k).re ^ 2 ≤ T ^ 2 := fun k => by
    have hB : (st.sample k).re ^ 2 ≤ st.centerBound := (re_sq_le_normSq _).trans (st.sample_bounded k)
    have hLe : st.centerBound ≤ T ^ 2 := by
      have h : 0 ≤ st.centerBound ^ 2 + st.centerBound + 1 :=
        add_nonneg_rat (add_nonneg_rat (sq_nonneg_direct _) st.centerBound_nonneg) (by decide)
      have e : st.centerBound ^ 2 + st.centerBound + 1 = T ^ 2 - st.centerBound := by dsimp only [T]; ring1
      rw [e] at h; exact le_of_sub_nonneg_direct h
    exact hB.trans hLe
  have hQPosInSpan : ∀ x : Rational, span.Contains x → 0 < f.den.eval x := fun x hx => by
    have hULtX : Strict u (Coherence.exact (realPoint x)) :=
      { firstState := uLtLo.firstState
        firstPersists := uLtLo.firstPersists
        secondState := (Coherence.exact (realPoint x)).name.state
        secondPersists := fun hv => hv
        gap := uLtLo.gap
        positive := uLtLo.positive
        lower := fun {a b} ha hb => by
          have hbEq : b = realPoint x := hb
          have h := uLtLo.lower ha (by change _ = _; rfl)
          change uLtLo.gap ≤ span.lower - a.re at h
          rw [hbEq]; change uLtLo.gap ≤ x - a.re
          exact h.trans (sub_le_sub_right_direct hx.1 a.re) }
    have hXLtV : Strict (Coherence.exact (realPoint x)) v :=
      { firstState := (Coherence.exact (realPoint x)).name.state
        firstPersists := fun hv => hv
        secondState := hiLtV.secondState
        secondPersists := hiLtV.secondPersists
        gap := hiLtV.gap
        positive := hiLtV.positive
        lower := fun {a b} ha hb => by
          have haEq : a = realPoint x := ha
          have h := hiLtV.lower (by change _ = _; rfl) hb
          change hiLtV.gap ≤ b.re - span.upper at h
          rw [haEq]; change hiLtV.gap ≤ b.re - x
          exact h.trans (sub_le_sub_left_direct hx.2 b.re) }
    have hQPos := pos.strictZeroLt (exactReal x) (.inl hULtX) (.inl hXLtV)
    have hQEq : NamedEquivalent (polyEval f.den (Coherence.exact (realPoint x))).name
        (Coherence.exact (realPoint (f.den.eval x))).name := by
      let eQx := Evaluation.evaluate (gaussianPolynomial f.den) (GeometricApproximation.exact (realPoint x))
      have hS : ∀ k, eQx.sample k = (GeometricApproximation.exact (realPoint (f.den.eval x))).sample k := fun k => by
        change (gaussianPolynomial f.den).eval (realPoint x) = realPoint (f.den.eval x)
        exact eval_gaussianPolynomial_real f.den x
      exact (CoherentEvaluation.evaluate_agrees _ _ _ (CoherentEvaluation.exact_agrees _)).trans
        ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
          (CoherentEvaluation.exact_agrees _).symm)
    have hQC := (hQPos.replaceSecond hQEq).2.val
    have h := hQC.lower (by change _ = _; rfl) (by change _ = _; rfl)
    change hQC.gap ≤ f.den.eval x - 0 at h
    have e : f.den.eval x - 0 = f.den.eval x := by ring1
    rw [e] at h; exact hQC.positive.trans_le h
  have hSampleDiff : ∀ m : Nat,
      normSq (eP.sample m - (st.mul eQ).sample m) =
        (f.num.eval (seq m).point - (st.sample m).re * f.den.eval (seq m).point) ^ 2 := fun m => by
    change normSq ((gaussianPolynomial f.num).eval (realPoint (seq m).point) -
      st.sample m * (gaussianPolynomial f.den).eval (realPoint (seq m).point)) = _
    rw [eval_gaussianPolynomial_real, eval_gaussianPolynomial_real]
    have hIm : (st.sample m).im = 0 := RealProjection.source_sample_im t m
    change (f.num.eval (seq m).point - ((st.sample m).re * f.den.eval (seq m).point - (st.sample m).im * 0)) ^ 2 +
      (0 - ((st.sample m).re * 0 + (st.sample m).im * f.den.eval (seq m).point)) ^ 2 = _
    rw [hIm]; ring1
  have hLipSpan : ∀ (x y ty : Rational),
      span.Contains x → span.Contains y → ty ^ 2 ≤ T ^ 2 →
      ((f.num.eval x - ty * f.den.eval x) - (f.num.eval y - ty * f.den.eval y)) ^ 2 ≤
        L * (x - y) ^ 2 := fun x y ty hx hy hTy => by
    have hP : (f.num.eval x - f.num.eval y) ^ 2 ≤ LP * (x - y) ^ 2 := eval_sub_sq_le f.num span hx hy
    have hQ : (f.den.eval x - f.den.eval y) ^ 2 ≤ LQ * (x - y) ^ 2 := eval_sub_sq_le f.den span hx hy
    have hSplit : ∀ a b : Rational, (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b => by
      have h : 0 ≤ (a + b) ^ 2 := sq_nonneg_direct (a + b)
      have e : (a + b) ^ 2 = 2 * (a ^ 2 + b ^ 2) - (a - b) ^ 2 := by ring1
      rw [e] at h; exact le_of_sub_nonneg_direct h
    have eR : (f.num.eval x - ty * f.den.eval x) - (f.num.eval y - ty * f.den.eval y) =
        (f.num.eval x - f.num.eval y) - ty * (f.den.eval x - f.den.eval y) := by ring1
    rw [eR]
    have h1 := hSplit (f.num.eval x - f.num.eval y) (ty * (f.den.eval x - f.den.eval y))
    have eM : (ty * (f.den.eval x - f.den.eval y)) ^ 2 = ty ^ 2 * (f.den.eval x - f.den.eval y) ^ 2 := by ring1
    rw [eM] at h1
    have h2 : ty ^ 2 * (f.den.eval x - f.den.eval y) ^ 2 ≤ T ^ 2 * (LQ * (x - y) ^ 2) :=
      (mul_le_mul_of_nonneg_right_direct hTy (sq_nonneg_direct _)).trans
        (mul_le_mul_of_nonneg_left_direct hQ (sq_nonneg_direct T))
    have h3 := mul_le_mul_of_nonneg_left_direct (add_le_add_direct hP h2) (by decide : (0 : Rational) ≤ 2)
    have eL : 2 * (LP * (x - y) ^ 2 + T ^ 2 * (LQ * (x - y) ^ 2)) = L * (x - y) ^ 2 := by
      dsimp only [L]; ring1
    rw [eL] at h3; exact h1.trans h3
  have hEquiv : Equivalent eP.toApproximation (st.mul eQ).toApproximation :=
    { compare := fun lStart rStart eps epsPos => by
        let scale : Rational := (4 * L + 1) * init.width ^ 2
        have scaleNonneg : 0 ≤ scale :=
          mul_nonneg_direct (add_nonneg_rat (mul_nonneg_direct (by decide) LNonneg) (by decide))
            (sq_nonneg_direct _)
        have eps8Pos : 0 < eps / 8 := div_pos_direct epsPos (by decide)
        have eps32Pos : 0 < eps / 32 := div_pos_direct epsPos (by decide)
        let kW := Approximation.Rational.Geometric.Search.firstQuarterBelow scale 0 (eps / 8)
        let kEP := eP.toApproximation.refineIndex 0 (eps / 32) eps32Pos
        let kTQ := (st.mul eQ).toApproximation.refineIndex 0 (eps / 32) eps32Pos
        let k0 : Nat := Nat.max (Nat.max lStart rStart) (Nat.max kW (Nat.max kEP kTQ))
        have hKWLe : kW ≤ k0 := Nat.le_trans (nat_le_max_left _ _) (nat_le_max_right _ _)
        have hKEPLe : kEP ≤ k0 :=
          Nat.le_trans (nat_le_max_left _ _) (Nat.le_trans (nat_le_max_right _ _) (nat_le_max_right _ _))
        have hKTQLe : kTQ ≤ k0 :=
          Nat.le_trans (nat_le_max_right _ _) (Nat.le_trans (nat_le_max_right _ _) (nat_le_max_right _ _))
        let hStepClose : Σ (m : Nat), PLift (k0 ≤ m ∧
            normSq (eP.sample m - (st.mul eQ).sample m) ≤ eps / 8) := by
          cases hSeq : seq k0 with
          | exact q hc hit =>
            have hPosQ : 0 < f.den.eval q := hQPosInSpan q hc
            let eqHit : Equivalent (GeometricApproximation.exact (realPoint (f.evalScalar q))).toApproximation
                st.toApproximation :=
              Equivalent.trans (Equivalent.toNamed_sampling _).symm
                (Equivalent.trans ((CoherentEvaluation.exact_agrees _).symm.trans (hit.trans eqT))
                  (Equivalent.toNamed_sampling _))
            let denSq : Rational := f.den.eval q ^ 2 + 1
            have denSqPos : 0 < denSq := add_pos_of_nonneg_of_pos_direct (sq_nonneg_direct _) (by decide)
            let tol := (eps / 8) / denSq
            have tolPos : 0 < tol := div_pos_direct eps8Pos denSqPos
            let cmp := eqHit.compare k0 k0 tol tolPos
            let m := cmp.rightIndex
            have hSeqM : (seq m).point = q := by
              have hAdd : seq m = ratBisectIter f tOwner tReal (seq k0) (m - k0) := by
                have hGen : ∀ d, ratBisectIter f tOwner tReal init (k0 + d) =
                    ratBisectIter f tOwner tReal (ratBisectIter f tOwner tReal init k0) d := by
                  intro d; induction d with
                  | zero => rfl
                  | succ p ihp =>
                    change ratBisectStep f tOwner tReal (ratBisectIter f tOwner tReal init (k0 + p)) =
                      ratBisectStep f tOwner tReal (ratBisectIter f tOwner tReal (seq k0) p)
                    rw [ihp]
                have hEq : k0 + (m - k0) = m := Nat.add_sub_of_le cmp.right_ge
                have hG := hGen (m - k0)
                rw [hEq] at hG
                exact hG
              rw [hAdd, hSeq]
              have hEqEx : ∀ n, ratBisectIter f tOwner tReal (.exact q hc hit) n = .exact q hc hit := by
                intro n; induction n with
                | zero => rfl
                | succ j ihj =>
                  change ratBisectStep f tOwner tReal (ratBisectIter f tOwner tReal (.exact q hc hit) j) = _
                  rw [ihj]; rfl
              rw [hEqEx (m - k0)]; rfl
            refine ⟨m, ⟨cmp.right_ge, ?_⟩⟩
            rw [hSampleDiff m, hSeqM]
            have hClose := cmp.close (Nat.le_refl _) (Nat.le_refl _)
            have hSqDiff : (f.evalScalar q - (st.sample m).re) ^ 2 ≤ tol :=
              (re_sub_sq_le_basic_normSq (realPoint (f.evalScalar q)) (st.sample m)).trans hClose.le
            have hMulSq := mul_le_mul_of_nonneg_right_direct hSqDiff (sq_nonneg_direct (f.den.eval q))
            have eL : (f.evalScalar q - (st.sample m).re) ^ 2 * f.den.eval q ^ 2 =
                (f.num.eval q - (st.sample m).re * f.den.eval q) ^ 2 := by
              have hCancel : f.evalScalar q * f.den.eval q = f.num.eval q := by
                change (f.num.eval q / f.den.eval q) * f.den.eval q = f.num.eval q
                rw [Fraction.Field.div_eq_mul_inv_direct, mul_assoc,
                    mul_comm (f.den.eval q)⁻¹ _, Fraction.Field.mul_inv_cancel _ hPosQ.ne', mul_one]
              calc (f.evalScalar q - (st.sample m).re) ^ 2 * f.den.eval q ^ 2
                  = (f.evalScalar q * f.den.eval q - (st.sample m).re * f.den.eval q) ^ 2 := by ring1
                _ = (f.num.eval q - (st.sample m).re * f.den.eval q) ^ 2 := by rw [hCancel]
            rw [eL] at hMulSq
            have hQLe : f.den.eval q ^ 2 ≤ denSq := by
              have h := add_le_add_left_rat (show (0 : Rational) ≤ 1 by decide) (f.den.eval q ^ 2)
              have e : f.den.eval q ^ 2 + 0 = f.den.eval q ^ 2 := by ring1
              rw [e] at h; exact h
            have hR : tol * f.den.eval q ^ 2 ≤ eps / 8 := by
              have h1 := mul_le_mul_of_nonneg_left_direct hQLe tolPos.le
              have hCancel : tol * denSq = eps / 8 := by
                dsimp only [tol]
                rw [Fraction.Field.div_eq_mul_inv_direct, mul_assoc,
                    mul_comm denSq⁻¹ _, Fraction.Field.mul_inv_cancel _ denSqPos.ne', mul_one]
              rwa [hCancel] at h1
            exact hMulSq.trans hR
          | bracket s sub sSigns =>
            have hQPosLo : 0 < f.den.eval s.lower := hQPosInSpan s.lower ⟨sub.1, s.valid.trans sub.2⟩
            have hQPosHi : 0 < f.den.eval s.upper := hQPosInSpan s.upper ⟨sub.1.trans s.valid, sub.2⟩
            let ⟨m, hmGe, hBracketSign⟩ :
                Σ (m : Nat), PLift (k0 ≤ m) ×
                  PLift ((f.num.eval s.lower - (st.sample m).re * f.den.eval s.lower) *
                         (f.num.eval s.upper - (st.sample m).re * f.den.eval s.upper) ≤ 0) := by
              cases sSigns with
              | inl p =>
                let h1 := (p.1.replaceSecond (target := CoherentNamed.ofApproximation st.toApproximation) eqT).2.val
                let h2 := (p.2.replaceFirst (target := CoherentNamed.ofApproximation st.toApproximation) eqT).2.val
                let m := Nat.max k0 (Nat.max (show Nat from h1.secondState) (show Nat from h2.firstState))
                refine ⟨m, ⟨nat_le_max_left _ _⟩, ⟨?_⟩⟩
                have hLo := h1.lower (by change _ = _; rfl)
                  ⟨m, Nat.le_trans (nat_le_max_left _ _) (nat_le_max_right _ _), rfl⟩
                have hHi := h2.lower
                  ⟨m, Nat.le_trans (nat_le_max_right _ _) (nat_le_max_right _ _), rfl⟩
                  (by change _ = _; rfl)
                change h1.gap ≤ (st.sample m).re - f.evalScalar s.lower at hLo
                change h2.gap ≤ f.evalScalar s.upper - (st.sample m).re at hHi
                have hLoNonneg : 0 ≤ (st.sample m).re - f.evalScalar s.lower := h1.positive.le.trans hLo
                have hHiNonneg : 0 ≤ f.evalScalar s.upper - (st.sample m).re := h2.positive.le.trans hHi
                have hA : f.num.eval s.lower - (st.sample m).re * f.den.eval s.lower ≤ 0 := by
                  have hM := mul_le_mul_of_nonneg_right_direct hLoNonneg hQPosLo.le
                  have eL : (0 : Rational) * f.den.eval s.lower = 0 := by ring1
                  have hCancel : f.evalScalar s.lower * f.den.eval s.lower = f.num.eval s.lower := by
                    change (f.num.eval s.lower / f.den.eval s.lower) * f.den.eval s.lower = f.num.eval s.lower
                    rw [Fraction.Field.div_eq_mul_inv_direct, mul_assoc,
                        mul_comm (f.den.eval s.lower)⁻¹ _, Fraction.Field.mul_inv_cancel _ hQPosLo.ne', mul_one]
                  have eR : ((st.sample m).re - f.evalScalar s.lower) * f.den.eval s.lower =
                      -((f.num.eval s.lower - (st.sample m).re * f.den.eval s.lower)) := by
                    calc ((st.sample m).re - f.evalScalar s.lower) * f.den.eval s.lower
                        = (st.sample m).re * f.den.eval s.lower - f.evalScalar s.lower * f.den.eval s.lower := by ring1
                      _ = (st.sample m).re * f.den.eval s.lower - f.num.eval s.lower := by rw [hCancel]
                      _ = -(f.num.eval s.lower - (st.sample m).re * f.den.eval s.lower) := by ring1
                  rw [eL, eR] at hM
                  have hN := neg_nonpos_rat hM
                  have e1 : -(-(f.num.eval s.lower - (st.sample m).re * f.den.eval s.lower)) =
                      f.num.eval s.lower - (st.sample m).re * f.den.eval s.lower := by ring1
                  rwa [e1] at hN
                have hB : 0 ≤ f.num.eval s.upper - (st.sample m).re * f.den.eval s.upper := by
                  have hM := mul_le_mul_of_nonneg_right_direct hHiNonneg hQPosHi.le
                  have eL : (0 : Rational) * f.den.eval s.upper = 0 := by ring1
                  have hCancel : f.evalScalar s.upper * f.den.eval s.upper = f.num.eval s.upper := by
                    change (f.num.eval s.upper / f.den.eval s.upper) * f.den.eval s.upper = f.num.eval s.upper
                    rw [Fraction.Field.div_eq_mul_inv_direct, mul_assoc,
                        mul_comm (f.den.eval s.upper)⁻¹ _, Fraction.Field.mul_inv_cancel _ hQPosHi.ne', mul_one]
                  have eR : (f.evalScalar s.upper - (st.sample m).re) * f.den.eval s.upper =
                      f.num.eval s.upper - (st.sample m).re * f.den.eval s.upper := by
                    calc (f.evalScalar s.upper - (st.sample m).re) * f.den.eval s.upper
                        = f.evalScalar s.upper * f.den.eval s.upper - (st.sample m).re * f.den.eval s.upper := by ring1
                      _ = f.num.eval s.upper - (st.sample m).re * f.den.eval s.upper := by rw [hCancel]
                  rwa [eL, eR] at hM
                have hMul := mul_le_mul_of_nonneg_right_direct hA hB
                have eR : (0 : Rational) * (f.num.eval s.upper - (st.sample m).re * f.den.eval s.upper) = 0 := by ring1
                rwa [eR] at hMul
              | inr p =>
                let h1 := (p.1.replaceFirst (target := CoherentNamed.ofApproximation st.toApproximation) eqT).2.val
                let h2 := (p.2.replaceSecond (target := CoherentNamed.ofApproximation st.toApproximation) eqT).2.val
                let m := Nat.max k0 (Nat.max (show Nat from h1.firstState) (show Nat from h2.secondState))
                refine ⟨m, ⟨nat_le_max_left _ _⟩, ⟨?_⟩⟩
                have hLo := h1.lower ⟨m, Nat.le_trans (nat_le_max_left _ _) (nat_le_max_right _ _), rfl⟩
                  (by change _ = _; rfl)
                have hHi := h2.lower (by change _ = _; rfl)
                  ⟨m, Nat.le_trans (nat_le_max_right _ _) (nat_le_max_right _ _), rfl⟩
                change h1.gap ≤ f.evalScalar s.lower - (st.sample m).re at hLo
                change h2.gap ≤ (st.sample m).re - f.evalScalar s.upper at hHi
                have hLoNonneg : 0 ≤ f.evalScalar s.lower - (st.sample m).re := h1.positive.le.trans hLo
                have hHiNonneg : 0 ≤ (st.sample m).re - f.evalScalar s.upper := h2.positive.le.trans hHi
                have hA : 0 ≤ f.num.eval s.lower - (st.sample m).re * f.den.eval s.lower := by
                  have hM := mul_le_mul_of_nonneg_right_direct hLoNonneg hQPosLo.le
                  have eL : (0 : Rational) * f.den.eval s.lower = 0 := by ring1
                  have hCancel : f.evalScalar s.lower * f.den.eval s.lower = f.num.eval s.lower := by
                    change (f.num.eval s.lower / f.den.eval s.lower) * f.den.eval s.lower = f.num.eval s.lower
                    rw [Fraction.Field.div_eq_mul_inv_direct, mul_assoc,
                        mul_comm (f.den.eval s.lower)⁻¹ _, Fraction.Field.mul_inv_cancel _ hQPosLo.ne', mul_one]
                  have eR : (f.evalScalar s.lower - (st.sample m).re) * f.den.eval s.lower =
                      f.num.eval s.lower - (st.sample m).re * f.den.eval s.lower := by
                    calc (f.evalScalar s.lower - (st.sample m).re) * f.den.eval s.lower
                        = f.evalScalar s.lower * f.den.eval s.lower - (st.sample m).re * f.den.eval s.lower := by ring1
                      _ = f.num.eval s.lower - (st.sample m).re * f.den.eval s.lower := by rw [hCancel]
                  rwa [eL, eR] at hM
                have hB : f.num.eval s.upper - (st.sample m).re * f.den.eval s.upper ≤ 0 := by
                  have hM := mul_le_mul_of_nonneg_right_direct hHiNonneg hQPosHi.le
                  have eL : (0 : Rational) * f.den.eval s.upper = 0 := by ring1
                  have hCancel : f.evalScalar s.upper * f.den.eval s.upper = f.num.eval s.upper := by
                    change (f.num.eval s.upper / f.den.eval s.upper) * f.den.eval s.upper = f.num.eval s.upper
                    rw [Fraction.Field.div_eq_mul_inv_direct, mul_assoc,
                        mul_comm (f.den.eval s.upper)⁻¹ _, Fraction.Field.mul_inv_cancel _ hQPosHi.ne', mul_one]
                  have eR : ((st.sample m).re - f.evalScalar s.upper) * f.den.eval s.upper =
                      -(f.num.eval s.upper - (st.sample m).re * f.den.eval s.upper) := by
                    calc ((st.sample m).re - f.evalScalar s.upper) * f.den.eval s.upper
                        = (st.sample m).re * f.den.eval s.upper - f.evalScalar s.upper * f.den.eval s.upper := by ring1
                      _ = (st.sample m).re * f.den.eval s.upper - f.num.eval s.upper := by rw [hCancel]
                      _ = -(f.num.eval s.upper - (st.sample m).re * f.den.eval s.upper) := by ring1
                  rw [eL, eR] at hM
                  have hN := neg_nonpos_rat hM
                  have e1 : -(-(f.num.eval s.upper - (st.sample m).re * f.den.eval s.upper)) =
                      f.num.eval s.upper - (st.sample m).re * f.den.eval s.upper := by ring1
                  rwa [e1] at hN
                have hMul := mul_le_mul_of_nonneg_left_direct hB hA
                have eR : (f.num.eval s.lower - (st.sample m).re * f.den.eval s.lower) * 0 = 0 := by ring1
                rwa [eR] at hMul
            refine ⟨m, ⟨hmGe.down, ?_⟩⟩
            rw [hSampleDiff m]
            have hDist : ((seq m).point - s.lower) ^ 2 ≤ quarterRadius (init.width ^ 2) k0 := by
              have h := (hInv k0).1 m hmGe.down
              change ((seq m).point - (seq k0).point) ^ 2 ≤ _ at h
              rw [hSeq] at h; exact h
            have hW : (s.upper - s.lower) ^ 2 ≤ quarterRadius (init.width ^ 2) k0 := by
              have h := (hInv k0).2
              change (seq k0).width ^ 2 ≤ _ at h
              rw [hSeq] at h; exact h
            have hInLo : span.Contains s.lower := ⟨sub.1, s.valid.trans sub.2⟩
            have hInHi : span.Contains s.upper := ⟨sub.1.trans s.valid, sub.2⟩
            have hInM : span.Contains (seq m).point := (seq m).point_in
            let gLo := f.num.eval s.lower - (st.sample m).re * f.den.eval s.lower
            let gHi := f.num.eval s.upper - (st.sample m).re * f.den.eval s.upper
            let gM := f.num.eval (seq m).point - (st.sample m).re * f.den.eval (seq m).point
            have hGLoSq : gLo ^ 2 ≤ (gHi - gLo) ^ 2 := by
              have h1 : 0 ≤ gHi ^ 2 := sq_nonneg_direct gHi
              have h2 : 0 ≤ -(2 * (gLo * gHi)) := by
                have h := neg_le_neg_direct
                  (mul_le_mul_of_nonneg_left_direct hBracketSign.down (by decide : (0 : Rational) ≤ 2))
                have e : -(2 * (0 : Rational)) = 0 := by decide
                rw [e] at h; exact h
              have hSum := add_le_add_direct h1 h2
              have eL : (0 : Rational) + 0 = 0 := by decide
              have eR : gHi ^ 2 + -(2 * (gLo * gHi)) = (gHi - gLo) ^ 2 - gLo ^ 2 := by ring1
              rw [eL, eR] at hSum; exact le_of_sub_nonneg_direct hSum
            have hDiff1 : (gHi - gLo) ^ 2 ≤ L * quarterRadius (init.width ^ 2) k0 :=
              (hLipSpan s.upper s.lower (st.sample m).re hInHi hInLo (hTBound m)).trans
                (mul_le_mul_of_nonneg_left_direct hW LNonneg)
            have hDiff2 : (gM - gLo) ^ 2 ≤ L * quarterRadius (init.width ^ 2) k0 :=
              (hLipSpan (seq m).point s.lower (st.sample m).re hInM hInLo (hTBound m)).trans
                (mul_le_mul_of_nonneg_left_direct hDist LNonneg)
            have hSqSplit : gM ^ 2 ≤ 2 * ((gM - gLo) ^ 2 + gLo ^ 2) := by
              have h : 0 ≤ (gM - 2 * gLo) ^ 2 := sq_nonneg_direct _
              have e : (gM - 2 * gLo) ^ 2 = 2 * ((gM - gLo) ^ 2 + gLo ^ 2) - gM ^ 2 := by ring1
              rw [e] at h; exact le_of_sub_nonneg_direct h
            have hBound1 := hSqSplit.trans (mul_le_mul_of_nonneg_left_direct
              (add_le_add_direct hDiff2 (hGLoSq.trans hDiff1)) (by decide : (0 : Rational) ≤ 2))
            have hBound2 : 2 * (L * quarterRadius (init.width ^ 2) k0 + L * quarterRadius (init.width ^ 2) k0) ≤
                quarterRadius scale k0 := by
              rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
              have hLe : 4 * L ≤ 4 * L + 1 := by
                have h := add_le_add_left_rat (show (0 : Rational) ≤ 1 by decide) (4 * L)
                have e : 4 * L + 0 = 4 * L := by ring1
                rw [e] at h; exact h
              have hMul := mul_le_mul_of_nonneg_right_direct hLe
                (mul_nonneg_direct (sq_nonneg_direct init.width)
                  (pow_nonneg_direct (by decide : (0 : Rational) ≤ (4 : Rational)⁻¹) k0))
              have eL : 4 * L * (init.width ^ 2 * (4 : Rational)⁻¹ ^ k0) =
                  2 * (L * (init.width ^ 2 * (4 : Rational)⁻¹ ^ k0) +
                       L * (init.width ^ 2 * (4 : Rational)⁻¹ ^ k0)) := by ring1
              have eR : (4 * L + 1) * (init.width ^ 2 * (4 : Rational)⁻¹ ^ k0) =
                  scale * (4 : Rational)⁻¹ ^ k0 := by dsimp only [scale]; ring1
              rwa [eL, eR] at hMul
            have hQ : quarterRadius scale k0 < eps / 8 :=
              (quarterRadius_antitone scaleNonneg hKWLe).trans_lt
                (Approximation.Rational.Geometric.Search.firstQuarterBelow_accurate
                  scale scaleNonneg 0 (eps / 8) eps8Pos)
            exact (hBound1.trans hBound2).trans hQ.le
        let ⟨m, hm⟩ := hStepClose
        exact
          { leftIndex := m
            rightIndex := m
            left_ge := Nat.le_trans (Nat.le_trans (nat_le_max_left _ _) (nat_le_max_left _ _)) hm.down.1
            right_ge := Nat.le_trans (Nat.le_trans (nat_le_max_right _ _) (nat_le_max_left _ _)) hm.down.1
            close := fun {i j} hi hj => by
              have hQEP : quarterRadius eP.errorScale m < eps / 32 :=
                (quarterRadius_antitone eP.errorScale_nonneg (Nat.le_trans hKEPLe hm.down.1)).trans_lt
                  (eP.toApproximation.refineIndex_accurate 0 (eps / 32) eps32Pos)
              have hQTQ : quarterRadius (st.mul eQ).errorScale m < eps / 32 :=
                (quarterRadius_antitone (st.mul eQ).errorScale_nonneg (Nat.le_trans hKTQLe hm.down.1)).trans_lt
                  ((st.mul eQ).toApproximation.refineIndex_accurate 0 (eps / 32) eps32Pos)
              have h1 : normSq (eP.sample i - eP.sample m) ≤ eps / 32 := (eP.later_close hi).trans hQEP.le
              have h2 : normSq (eP.sample m - (st.mul eQ).sample m) ≤ eps / 8 := hm.down.2
              have h3 : normSq ((st.mul eQ).sample m - (st.mul eQ).sample j) ≤ eps / 32 := by
                have hSym : normSq ((st.mul eQ).sample m - (st.mul eQ).sample j) =
                    normSq ((st.mul eQ).sample j - (st.mul eQ).sample m) := by
                  have e : (st.mul eQ).sample m - (st.mul eQ).sample j =
                      -((st.mul eQ).sample j - (st.mul eQ).sample m) := by ring1
                  rw [e]; exact Gaussian.Norm.Basic.normSq_neg _
                rw [hSym]; exact ((st.mul eQ).later_close hj).trans hQTQ.le
              have hTri1 := normSq_sub_le_two_mul_add
                (eP.sample i) (eP.sample m) ((st.mul eQ).sample j)
              have hTri2 := normSq_sub_le_two_mul_add
                (eP.sample m) ((st.mul eQ).sample m) ((st.mul eQ).sample j)
              have hMid := hTri2.trans (mul_le_mul_of_nonneg_left_direct
                (add_le_add_direct h2 h3) (by decide : (0 : Rational) ≤ 2))
              have hFull := hTri1.trans (mul_le_mul_of_nonneg_left_direct
                (add_le_add_direct h1 hMid) (by decide : (0 : Rational) ≤ 2))
              have hSumLt : 2 * (eps / 32 + 2 * (eps / 8 + eps / 32)) < eps := by
                rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
                have hC : (2 : Rational) * ((32 : Rational)⁻¹ + 2 * ((8 : Rational)⁻¹ + (32 : Rational)⁻¹)) < 1 := by
                  decide +kernel
                have hM := mul_lt_mul_of_pos_left_direct epsPos hC
                have eL : eps * (2 * ((32 : Rational)⁻¹ + 2 * ((8 : Rational)⁻¹ + (32 : Rational)⁻¹))) =
                    2 * (eps * (32 : Rational)⁻¹ + 2 * (eps * (8 : Rational)⁻¹ + eps * (32 : Rational)⁻¹)) := by ring1
                have eR : eps * 1 = eps := by ring1
                rwa [eL, eR] at hM
              exact hFull.trans_lt hSumLt } }
  exact eqP.trans (hEquiv.toNamed.trans eqTQ.symm)

/-- Constructive rational-map IVT: given `f : Map`, `PositiveOn f.den u v`, `u < v` operationally
real, algebraic real target `t` (`tOwner : Sidecar t`), and strict opposite signs of `f(u) - t` and
`f(v) - t`, constructs an operationally real `r ∈ (u, v)` with `f(r) ≃ t`. -/
def rationalPreimageOfSignChange (f : Map) {u v t : CoherentNamed}
    (uReal : NamedEquivalent u.name u.conj.name)
    (vReal : NamedEquivalent v.name v.conj.name)
    (tOwner : Sidecar t) (tReal : NamedEquivalent t.name t.conj.name)
    (uv : Strict u v) (pos : PositiveOn f.den u v)
    (signs :
      (Strict (f.eval u (pos.strictZeroLt uReal (.inr (NamedEquivalent.refl _)) (.inl uv))) t ×
       Strict t (f.eval v (pos.strictZeroLt vReal (.inl uv) (.inr (NamedEquivalent.refl _))))) ⊕
      (Strict t (f.eval u (pos.strictZeroLt uReal (.inr (NamedEquivalent.refl _)) (.inl uv))) ×
       Strict (f.eval v (pos.strictZeroLt vReal (.inl uv) (.inr (NamedEquivalent.refl _)))) t)) :
    RatPreimageResult f u v t := by
  let ⟨span, uLtLo, hiLtV, innerSigns⟩ := findRationalInnerBracket f uReal vReal tReal uv pos signs
  let src := ratBisectSource f tOwner tReal span innerSigns
  let r := CoherentNamed.ofApproximation src.toApproximation
  have rReal : NamedEquivalent r.name r.conj.name :=
    (CoherentNamed.conj_geometricWith src src (NamedEquivalent.refl _) (fun k => by
      rw [Gaussian.Basic.conj_eq_canonical]
      apply Gaussian.Basic.ext
      · rfl
      · change (0 : Rational) = -0; decide)).symm
  have uLtR : Strict u r :=
    { firstState := uLtLo.firstState
      firstPersists := uLtLo.firstPersists
      secondState := (0 : Nat)
      secondPersists := fun hv => hv
      gap := uLtLo.gap
      positive := uLtLo.positive
      lower := fun {vx vy} hvx hvy => by
        obtain ⟨k, _, hvyEq⟩ := hvy
        have hLo := uLtLo.lower hvx (by change _ = _; rfl)
        change uLtLo.gap ≤ span.lower - vx.re at hLo
        rw [hvyEq]
        change uLtLo.gap ≤
          (ratBisectIter f tOwner tReal (.bracket span ⟨le_refl _, le_refl _⟩ innerSigns) k).point - vx.re
        exact hLo.trans (sub_le_sub_right_direct
          (ratBisectIter f tOwner tReal (.bracket span ⟨le_refl _, le_refl _⟩ innerSigns) k).point_in.1 vx.re) }
  have rLtV : Strict r v :=
    { firstState := (0 : Nat)
      firstPersists := fun hv => hv
      secondState := hiLtV.secondState
      secondPersists := hiLtV.secondPersists
      gap := hiLtV.gap
      positive := hiLtV.positive
      lower := fun {vx vy} hvx hvy => by
        obtain ⟨k, _, hvxEq⟩ := hvx
        have hHi := hiLtV.lower (by change _ = _; rfl) hvy
        change hiLtV.gap ≤ vy.re - span.upper at hHi
        rw [hvxEq]
        change hiLtV.gap ≤
          vy.re - (ratBisectIter f tOwner tReal (.bracket span ⟨le_refl _, le_refl _⟩ innerSigns) k).point
        exact hHi.trans (sub_le_sub_left_direct
          (ratBisectIter f tOwner tReal (.bracket span ⟨le_refl _, le_refl _⟩ innerSigns) k).point_in.2 vy.re) }
  have denPos : Strict (Coherence.exact 0) (polyEval f.den r) :=
    pos.strictZeroLt rReal (.inl uLtR) (.inl rLtV)
  have mulEq : NamedEquivalent (polyEval f.num r).name (t.mul (polyEval f.den r)).name :=
    ratBisectMulEq f tOwner tReal pos span uLtLo hiLtV innerSigns
  have imageEq : NamedEquivalent (f.eval r denPos).name t.name :=
    equiv_of_mul_equiv_pos denPos ((f.eval_mul_den r denPos).trans mulEq)
  exact ⟨r, rReal, uLtR, rLtV, denPos, imageEq, mulEq⟩

end Purelib.Dynamics.Interval.RationalMap
end
