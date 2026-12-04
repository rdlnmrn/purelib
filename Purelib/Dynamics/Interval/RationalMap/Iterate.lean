module

public import Purelib.Approximation.Gaussian.Division.Prepared.Denominator
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
public import Purelib.Approximation.Gaussian.Name.Coherent.Conjugation
public import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder
public import Purelib.Dynamics.Interval.EndpointCover
public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
public import Purelib.Polynomial.Dense.Arithmetic
public import Purelib.Polynomial.Dense.Multiplication.Basic
public import Purelib.Polynomial.Dense.Power
public import Purelib.Polynomial.Dense.Rational.Ascending
public import Purelib.Polynomial.Dense.Rational.Basic
public import Purelib.Polynomial.Dense.Rational.Map.Gaussian
import Purelib.Approximation.Gaussian.Division.Cancellation
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Based
import Purelib.Approximation.Gaussian.Name.Coherent.Law.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
import Purelib.Approximation.Gaussian.Name.Coherent.RealProjection
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Approximation.CoherentEvaluation
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Homogenized rational-map iteration and pole-clear coherent division

Given a rational map `f(x) = P(x) / Q(x)` with dense rational polynomials `P, Q`
and a certified positive denominator bound `Q(x) ≥ c > 0` on an interval `[lo, hi]`,
constructs exact homogenized polynomial iterates `(P_n, Q_n)` with
`P_n(x) / Q_n(x) ≃ f^[n](x)`, the return numerator `R_n(x) = P_n(x) - x · Q_n(x)`,
and apartness-certified coherent evaluation `f.eval`.
-/

public section
namespace Purelib.Dynamics.Interval.RationalMap

open Purelib.Algebra.Field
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
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Power (power eval_power)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Ascending (ofAscending)
open Purelib.Polynomial.Dense.Rational.Map.Gaussian (gaussianPolynomial eval_gaussianPolynomial)
open Purelib.Polynomial.Approximation
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Dynamics.Interval.EndpointCover (Weak)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent Equivalent)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (Strict WeakThenWeak)
open Purelib.Approximation.Gaussian.Process.Apart.Possible (PossibleApart)
open Purelib.Approximation.Gaussian.Division.Prepared (DenominatorPreparation)
open Purelib.Approximation.Gaussian.Division.Cancellation (coherentDiv_mul_cancel)
open Purelib.Approximation.Gaussian.Name.Coherent.Division.Equivalence (coherentDiv_respects)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence (coherentMul_respects)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Approximation.Gaussian.Name.Coherent.Law.Arithmetic (subtraction_respects)

/-! ### Homogenized polynomial substitution over any `ExplicitField` -/

section HomogSubst

variable {K : Type*} [ExplicitField K] [DecidableEq K]

/-- Descending Horner step for homogenized substitution `A / B` into a coefficient tail. -/
@[expose] def homogHorner (A B : DensePolynomial K) :
    DensePolynomial K → DensePolynomial K → List K → DensePolynomial K
  | acc, _, [] => acc
  | acc, powB, c :: cs =>
    homogHorner A B (acc * A + DensePolynomial.scale c powB) (powB * B) cs

/-- Exact homogenized substitution `R(A / B) · B ^ d` (valid whenever `R.coeffs.length ≤ d + 1`). -/
@[expose] def homogSubst (R : DensePolynomial K) (d : Nat)
    (A B : DensePolynomial K) : DensePolynomial K :=
  match R.coeffs with
  | [] => (0 : DensePolynomial K)
  | c :: cs =>
    let raw := homogHorner A B (DensePolynomial.constant c) B cs
    raw * power B (d - cs.length)

private theorem eval_homogHorner (A B : DensePolynomial K) {x y : K}
    (hRel : A.eval x = y * B.eval x) :
    ∀ (cs : List K) (acc powB : DensePolynomial K) (v : K) (j : Nat),
      acc.eval x = v * (B.eval x) ^ j →
      powB.eval x = (B.eval x) ^ (j + 1) →
      (homogHorner A B acc powB cs).eval x =
        cs.foldl (fun a c => a * y + c) v * (B.eval x) ^ (j + cs.length)
  | [], acc, _, v, j, hAcc, _ => by
    change acc.eval x = v * (B.eval x) ^ (j + 0)
    rw [Nat.add_zero]
    exact hAcc
  | c :: cs, acc, powB, v, j, hAcc, hPow => by
    dsimp only [homogHorner, List.foldl]
    have hAcc' : (acc * A + DensePolynomial.scale c powB).eval x =
        (v * y + c) * (B.eval x) ^ (j + 1) := by
      rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_scale,
          hAcc, hRel, hPow, pow_succ]
      ring1
    have hPow' : (powB * B).eval x = (B.eval x) ^ (j + 1 + 1) := by
      rw [DensePolynomial.eval_mul, hPow, ← pow_succ]
    have ih := eval_homogHorner A B hRel cs _ (powB * B) (v * y + c) (j + 1) hAcc' hPow'
    have hLen : j + 1 + cs.length = j + (c :: cs).length := by
      change j + 1 + cs.length = j + (cs.length + 1); omega0
    rw [hLen] at ih
    exact ih

/-- Exact scalar evaluation law for `homogSubst`: when `A(x) = y · B(x)` and `R.coeffs.length ≤ d + 1`,
`(homogSubst R d A B)(x) = R(y) · B(x)^d`. -/
theorem eval_homogSubst (R : DensePolynomial K) (d : Nat) (A B : DensePolynomial K)
    (hDeg : R.coeffs.length ≤ d + 1) {x y : K} (hRel : A.eval x = y * B.eval x) :
    (homogSubst R d A B).eval x = R.eval y * (B.eval x) ^ d := by
  unfold homogSubst
  cases hC : R.coeffs with
  | nil =>
    have hR : R.eval y = 0 := by unfold DensePolynomial.eval DensePolynomial.evalCoeffs; rw [hC]; rfl
    rw [hR, DensePolynomial.eval_zero, zero_mul]
  | cons c cs =>
    rw [hC] at hDeg
    have hCsLe : cs.length ≤ d := by
      change cs.length + 1 ≤ d + 1 at hDeg; omega0
    have hAcc0 : (DensePolynomial.constant c).eval x = c * (B.eval x) ^ 0 := by
      rw [DensePolynomial.eval_constant, pow_zero, mul_one]
    have hPow0 : B.eval x = (B.eval x) ^ 1 := by rw [pow_one]
    have hRaw := eval_homogHorner A B hRel cs (DensePolynomial.constant c) B c 0 hAcc0 hPow0
    rw [Nat.zero_add] at hRaw
    have hEvalR : R.eval y = cs.foldl (fun a b => a * y + b) c := by
      unfold DensePolynomial.eval DensePolynomial.evalCoeffs
      rw [hC]; dsimp only [List.foldl]; rw [zero_mul, zero_add]
    rw [DensePolynomial.eval_mul, hRaw, ← hEvalR, eval_power, mul_assoc, ← pow_add,
        Nat.add_sub_of_le hCsLe]

end HomogSubst

/-! ### Rational map structure and homogenized iterates -/

/-- The dense indeterminate `X` over `Rational`. -/
@[expose] def denseX : CoordinatePolynomial := ⟨[1, 0]⟩

/-- Scalar evaluation of `denseX`. -/
theorem eval_denseX (x : Rational) : denseX.eval x = x := by
  change (0 * x + 1) * x + 0 = x; ring1

set_option genInjectivity false in
/-- A rational map `f(x) = num(x) / den(x)` given by two dense rational polynomials. -/
structure Map where
  /-- Numerator polynomial `P(X)`. -/
  num : CoordinatePolynomial
  /-- Denominator polynomial `Q(X)`. -/
  den : CoordinatePolynomial

constructive_injectivity Map

namespace Map

/-- Build a rational `Map` from ascending rational coefficient tables. -/
@[expose] def ofAscending (num den : CoefficientPolynomial) : Map :=
  ⟨Purelib.Polynomial.Dense.Rational.Ascending.ofAscending num,
   Purelib.Polynomial.Dense.Rational.Ascending.ofAscending den⟩

/-- Common homogenization degree bound `d = max num.coeffs.length den.coeffs.length`. -/
@[expose] def degBound (f : Map) : Nat :=
  Nat.max f.num.coeffs.length f.den.coeffs.length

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

theorem num_length_le (f : Map) : f.num.coeffs.length ≤ f.degBound + 1 :=
  Nat.le_trans (nat_le_max_left _ _) (Nat.le_succ _)

theorem den_length_le (f : Map) : f.den.coeffs.length ≤ f.degBound + 1 :=
  Nat.le_trans (nat_le_max_right _ _) (Nat.le_succ _)

/-- Exact homogenized `n`-th iterate pair `(P_n, Q_n)` with `f^[n](x) = P_n(x) / Q_n(x)`. -/
@[expose] def iteratePair (f : Map) : Nat → CoordinatePolynomial × CoordinatePolynomial
  | 0 => (denseX, DensePolynomial.constant 1)
  | n + 1 =>
    let (pn, qn) := f.iteratePair n
    (homogSubst f.num f.degBound pn qn, homogSubst f.den f.degBound pn qn)

/-- Exact polynomial return numerator `R_n(X) = P_n(X) - X · Q_n(X)`:
when `Q_n(x) ≠ 0`, `R_n(x) = 0 ⟺ f^[n](x) = x`. -/
@[expose] def returnNumerator (f : Map) (n : Nat) : CoordinatePolynomial :=
  let (pn, qn) := f.iteratePair n
  DensePolynomial.sub pn (denseX * qn)

/-- Scalar rational iterate `f^[n](x)` (evaluating `P(x) / Q(x)` directly). -/
@[expose] def evalScalar (f : Map) (x : Rational) : Rational :=
  f.num.eval x / f.den.eval x

/-- Iterated scalar rational evaluation `f^[n](x)`. -/
@[expose] def iterateScalar (f : Map) : Nat → Rational → Rational
  | 0, x => x
  | n + 1, x => f.evalScalar (f.iterateScalar n x)

/-- Exact scalar relation for `iteratePair`: if `Q(f^[j](x)) ≠ 0` for all `j < n`, then
`Q_n(x) ≠ 0` and `P_n(x) = f^[n](x) · Q_n(x)`. -/
theorem iteratePair_evalScalar (f : Map) (x : Rational) :
    (n : Nat) →
    (∀ j, j < n → f.den.eval (f.iterateScalar j x) ≠ 0) →
    (f.iteratePair n).2.eval x ≠ 0 ∧
    (f.iteratePair n).1.eval x = f.iterateScalar n x * (f.iteratePair n).2.eval x
  | 0, _ => by
    change (DensePolynomial.constant 1).eval x ≠ 0 ∧ denseX.eval x = x * (DensePolynomial.constant 1).eval x
    rw [DensePolynomial.eval_constant, eval_denseX, mul_one]
    exact ⟨by decide, rfl⟩
  | n + 1, hNe => by
    have ⟨hQnNe, hPnEq⟩ := f.iteratePair_evalScalar x n (fun j hj => hNe j (Nat.lt_succ_of_lt hj))
    have hDenNe : f.den.eval (f.iterateScalar n x) ≠ 0 := hNe n (Nat.lt_succ_self n)
    have hPowNe : ((f.iteratePair n).2.eval x) ^ f.degBound ≠ 0 := by
      clear hPnEq hDenNe hNe
      induction f.degBound with
      | zero => rw [pow_zero]; decide
      | succ d ih =>
        rw [pow_succ]
        exact Fraction.Field.mul_ne_zero_direct ih hQnNe
    have hNumEval : (f.iteratePair (n + 1)).1.eval x =
        f.num.eval (f.iterateScalar n x) * ((f.iteratePair n).2.eval x) ^ f.degBound :=
      eval_homogSubst f.num f.degBound (f.iteratePair n).1 (f.iteratePair n).2 f.num_length_le hPnEq
    have hDenEval : (f.iteratePair (n + 1)).2.eval x =
        f.den.eval (f.iterateScalar n x) * ((f.iteratePair n).2.eval x) ^ f.degBound :=
      eval_homogSubst f.den f.degBound (f.iteratePair n).1 (f.iteratePair n).2 f.den_length_le hPnEq
    refine ⟨?_, ?_⟩
    · rw [hDenEval]
      exact Fraction.Field.mul_ne_zero_direct hDenNe hPowNe
    · rw [hNumEval, hDenEval]
      change f.num.eval (f.iterateScalar n x) * ((f.iteratePair n).2.eval x) ^ f.degBound =
        (f.num.eval (f.iterateScalar n x) / f.den.eval (f.iterateScalar n x)) *
          (f.den.eval (f.iterateScalar n x) * ((f.iteratePair n).2.eval x) ^ f.degBound)
      rw [Fraction.Field.div_eq_mul_inv_direct]
      have hCancel : (f.den.eval (f.iterateScalar n x))⁻¹ * f.den.eval (f.iterateScalar n x) = 1 := by
        rw [mul_comm]; exact Fraction.Field.mul_inv_cancel _ hDenNe
      calc f.num.eval (f.iterateScalar n x) * ((f.iteratePair n).2.eval x) ^ f.degBound
          = f.num.eval (f.iterateScalar n x) * 1 * ((f.iteratePair n).2.eval x) ^ f.degBound := by ring1
        _ = f.num.eval (f.iterateScalar n x) *
              ((f.den.eval (f.iterateScalar n x))⁻¹ * f.den.eval (f.iterateScalar n x)) *
              ((f.iteratePair n).2.eval x) ^ f.degBound := by rw [hCancel]
        _ = f.num.eval (f.iterateScalar n x) * (f.den.eval (f.iterateScalar n x))⁻¹ *
              (f.den.eval (f.iterateScalar n x) * ((f.iteratePair n).2.eval x) ^ f.degBound) := by ring1

end Map

/-! ### Coherent polynomial evaluation and strict-positive division -/

private theorem eval_gaussianPolynomial_real (P : CoordinatePolynomial) (r : Rational) :
    (gaussianPolynomial P).eval (realPoint r) = realPoint (P.eval r) :=
  eval_gaussianPolynomial P r

private def sub_agrees (left right : CoherentNamed) (first second : GeometricApproximation)
    (leftEq : NamedEquivalent left.name first.toApproximation.toNamed)
    (rightEq : NamedEquivalent right.name second.toApproximation.toNamed) :
    NamedEquivalent (left.sub right).name (first.sub second).toApproximation.toNamed :=
  (CoherentEvaluation.add_agrees left right.neg first second.neg leftEq
    (CoherentEvaluation.neg_agrees right second rightEq)).trans
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq
      (first.add second.neg).toApproximation (first.sub second).toApproximation (fun k => by
        change (first.add second.neg).sample k = (first.sub second).sample k
        rw [GeometricApproximation.add_sample, GeometricApproximation.neg_sample,
            GeometricApproximation.sub_sample]
        ring1)).toNamed

private def conj_self_of_real_samples (src : GeometricApproximation)
    (hReal : ∀ k, src.sample k = Canonical.conj (src.sample k)) :
    NamedEquivalent (CoherentNamed.ofApproximation src.toApproximation).name
      (CoherentNamed.ofApproximation src.toApproximation).conj.name :=
  (CoherentNamed.conj_geometricWith src src (NamedEquivalent.refl _) (fun k => by
    rw [Gaussian.Basic.conj_eq_canonical]; exact hReal k)).symm

/-- Coherent Horner evaluation of a dense rational polynomial at any coherent channel `x`. -/
@[expose] def polyEval (P : CoordinatePolynomial) (x : CoherentNamed) : CoherentNamed :=
  Horner.polynomialEval (gaussianPolynomial P) x

/-- Operational realness of `Coherence.exact (realPoint q)`. -/
def exactReal (q : Rational) :
    NamedEquivalent (Coherence.exact (realPoint q)).name
      (Coherence.exact (realPoint q)).conj.name := by
  have hConj : Canonical.conj (realPoint q) = realPoint q := by
    apply Gaussian.Basic.ext
    · rfl
    · change -(0 : Rational) = 0; decide
  exact (hConj ▸ (CoherentNamed.conj_exact (realPoint q))).symm

/-- Operational realness of `polyEval P x` when `x` is operationally real. -/
def polyEval_real (P : CoordinatePolynomial) {x : CoherentNamed}
    (xReal : NamedEquivalent x.name x.conj.name) :
    NamedEquivalent (polyEval P x).name (polyEval P x).conj.name := by
  let src := RealProjection.source x
  let srcEq := RealProjection.equivalent x xReal
  let evalSrc := Evaluation.evaluate (gaussianPolynomial P) src
  let eq1 : NamedEquivalent (polyEval P x).name (CoherentNamed.ofApproximation evalSrc.toApproximation).name :=
    CoherentEvaluation.evaluate_agrees (gaussianPolynomial P) x src srcEq
  have hSampleReal : ∀ k, evalSrc.sample k = Canonical.conj (evalSrc.sample k) := fun k => by
    have hSrc : src.sample k = realPoint (src.sample k).re := by
      apply Gaussian.Basic.ext
      · rfl
      · exact RealProjection.source_sample_im x k
    change (gaussianPolynomial P).eval (src.sample k) =
      Canonical.conj ((gaussianPolynomial P).eval (src.sample k))
    rw [hSrc, eval_gaussianPolynomial_real]
    apply Gaussian.Basic.ext
    · rfl
    · change (0 : Rational) = -0; decide
  exact eq1.trans ((conj_self_of_real_samples evalSrc hSampleReal).trans
    (CoherentNamed.conj_respects eq1.symm))

/-- Congruence of `polyEval P` with respect to `NamedEquivalent`. -/
def polyEval_congr (P : CoordinatePolynomial) {x y : CoherentNamed}
    (hEq : NamedEquivalent x.name y.name) :
    NamedEquivalent (polyEval P x).name (polyEval P y).name := by
  have aux : ∀ (cs : List Canonical) (acc1 acc2 : CoherentNamed),
      NamedEquivalent acc1.name acc2.name →
      NamedEquivalent (Horner.horner x acc1 cs).name (Horner.horner y acc2 cs).name := by
    intro cs
    induction cs with
    | nil => intro _ _ h; exact h
    | cons c rest ih =>
      intro acc1 acc2 hAcc
      exact ih _ _ (coherentAdd_respects _ _ _ _
        (coherentMul_respects acc1 acc2 x y hAcc hEq) (NamedEquivalent.refl _))
  exact aux (gaussianPolynomial P).coeffs (Coherence.exact 0) (Coherence.exact 0) (NamedEquivalent.refl _)

/-- Coherent evaluation of `denseX` agrees operationally with `x`. -/
def polyEval_denseX (x : CoherentNamed) (xReal : NamedEquivalent x.name x.conj.name) :
    NamedEquivalent (polyEval denseX x).name x.name := by
  let src := RealProjection.source x
  let srcEq := RealProjection.equivalent x xReal
  let evalSrc := Evaluation.evaluate (gaussianPolynomial denseX) src
  have hSamples : ∀ k, evalSrc.sample k = src.sample k := fun k => by
    have hSrc : src.sample k = realPoint (src.sample k).re := by
      apply Gaussian.Basic.ext
      · rfl
      · exact RealProjection.source_sample_im x k
    change (gaussianPolynomial denseX).eval (src.sample k) = src.sample k
    rw [hSrc, eval_gaussianPolynomial_real, eval_denseX]
  exact (CoherentEvaluation.evaluate_agrees (gaussianPolynomial denseX) x src srcEq).trans
    ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
      evalSrc.toApproximation src.toApproximation hSamples).toNamed.trans srcEq.symm)

/-- Coherent evaluation of `DensePolynomial.constant c` agrees operationally with `exact (realPoint c)`. -/
def polyEval_constant (c : Rational) (x : CoherentNamed) (xReal : NamedEquivalent x.name x.conj.name) :
    NamedEquivalent (polyEval (DensePolynomial.constant c) x).name (Coherence.exact (realPoint c)).name := by
  let src := RealProjection.source x
  let srcEq := RealProjection.equivalent x xReal
  let evalSrc := Evaluation.evaluate (gaussianPolynomial (DensePolynomial.constant c)) src
  have hSamples : ∀ k, evalSrc.sample k = (GeometricApproximation.exact (realPoint c)).sample k := fun k => by
    have hSrc : src.sample k = realPoint (src.sample k).re := by
      apply Gaussian.Basic.ext
      · rfl
      · exact RealProjection.source_sample_im x k
    change (gaussianPolynomial (DensePolynomial.constant c)).eval (src.sample k) = realPoint c
    rw [hSrc, eval_gaussianPolynomial_real, DensePolynomial.eval_constant]
  exact (CoherentEvaluation.evaluate_agrees _ x src srcEq).trans
    ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
      evalSrc.toApproximation (GeometricApproximation.exact (realPoint c)).toApproximation hSamples).toNamed.trans
      (CoherentEvaluation.exact_agrees (realPoint c)).symm)

/-- Coherent evaluation of `P - Q` agrees operationally with `(polyEval P x).sub (polyEval Q x)`. -/
def polyEval_sub (P Q : CoordinatePolynomial) (x : CoherentNamed)
    (xReal : NamedEquivalent x.name x.conj.name) :
    NamedEquivalent (polyEval (DensePolynomial.sub P Q) x).name
      ((polyEval P x).sub (polyEval Q x)).name := by
  let src := RealProjection.source x
  let srcEq := RealProjection.equivalent x xReal
  let eSub := Evaluation.evaluate (gaussianPolynomial (DensePolynomial.sub P Q)) src
  let eP := Evaluation.evaluate (gaussianPolynomial P) src
  let eQ := Evaluation.evaluate (gaussianPolynomial Q) src
  have hSamples : ∀ k, eSub.sample k = (eP.sub eQ).sample k := fun k => by
    have hSrc : src.sample k = realPoint (src.sample k).re := by
      apply Gaussian.Basic.ext
      · rfl
      · exact RealProjection.source_sample_im x k
    change (gaussianPolynomial (DensePolynomial.sub P Q)).eval (src.sample k) =
      (gaussianPolynomial P).eval (src.sample k) - (gaussianPolynomial Q).eval (src.sample k)
    rw [hSrc, eval_gaussianPolynomial_real, eval_gaussianPolynomial_real, eval_gaussianPolynomial_real]
    change realPoint ((P - Q).eval (src.sample k).re) =
      realPoint (P.eval (src.sample k).re) - realPoint (Q.eval (src.sample k).re)
    rw [DensePolynomial.eval_sub]
    apply Gaussian.Basic.ext
    · rfl
    · change (0 : Rational) = 0 - 0; decide
  exact (CoherentEvaluation.evaluate_agrees _ x src srcEq).trans
    ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
      eSub.toApproximation (eP.sub eQ).toApproximation hSamples).toNamed.trans
      (sub_agrees _ _ eP eQ
        (CoherentEvaluation.evaluate_agrees _ x src srcEq)
        (CoherentEvaluation.evaluate_agrees _ x src srcEq)).symm)

/-- Coherent evaluation of `P * Q` agrees operationally with `(polyEval P x).mul (polyEval Q x)`. -/
def polyEval_mul (P Q : CoordinatePolynomial) (x : CoherentNamed)
    (xReal : NamedEquivalent x.name x.conj.name) :
    NamedEquivalent (polyEval (P * Q) x).name ((polyEval P x).mul (polyEval Q x)).name := by
  let src := RealProjection.source x
  let srcEq := RealProjection.equivalent x xReal
  let eMul := Evaluation.evaluate (gaussianPolynomial (P * Q)) src
  let eP := Evaluation.evaluate (gaussianPolynomial P) src
  let eQ := Evaluation.evaluate (gaussianPolynomial Q) src
  have hSamples : ∀ k, eMul.sample k = (eP.mul eQ).sample k := fun k => by
    have hSrc : src.sample k = realPoint (src.sample k).re := by
      apply Gaussian.Basic.ext
      · rfl
      · exact RealProjection.source_sample_im x k
    change (gaussianPolynomial (P * Q)).eval (src.sample k) =
      (gaussianPolynomial P).eval (src.sample k) * (gaussianPolynomial Q).eval (src.sample k)
    rw [hSrc, eval_gaussianPolynomial_real, eval_gaussianPolynomial_real, eval_gaussianPolynomial_real,
        DensePolynomial.eval_mul]
    apply Gaussian.Basic.ext
    · change P.eval (src.sample k).re * Q.eval (src.sample k).re =
        P.eval (src.sample k).re * Q.eval (src.sample k).re - 0 * 0
      ring1
    · change (0 : Rational) = P.eval (src.sample k).re * 0 + 0 * Q.eval (src.sample k).re
      ring1
  exact (CoherentEvaluation.evaluate_agrees _ x src srcEq).trans
    ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
      eMul.toApproximation (eP.mul eQ).toApproximation hSamples).toNamed.trans
      (CoherentEvaluation.mul_agrees _ _ eP eQ
        (CoherentEvaluation.evaluate_agrees _ x src srcEq)
        (CoherentEvaluation.evaluate_agrees _ x src srcEq)).symm)

/-- Coherent evaluation of `power P d` agrees operationally with `Name.Coherent.Power.namedPower (polyEval P x) d`. -/
def polyEval_power (P : CoordinatePolynomial) (x : CoherentNamed)
    (xReal : NamedEquivalent x.name x.conj.name) :
    (d : Nat) →
    NamedEquivalent (polyEval (power P d) x).name
      (Name.Coherent.Power.namedPower (polyEval P x) d).name
  | 0 => polyEval_constant 1 x xReal
  | d + 1 =>
    (polyEval_mul (power P d) P x xReal).trans
      (coherentMul_respects _ _ _ _ (polyEval_power P x xReal d) (NamedEquivalent.refl _))

/-- Coherent evaluation of `homogSubst R d A B` at operationally real `x`:
when `A(x) ≃ y · B(x)` and `R.coeffs.length ≤ d + 1`,
`(homogSubst R d A B)(x) ≃ R(y) · B(x)^d`. -/
def polyEval_homogSubst (R : CoordinatePolynomial) (d : Nat) (A B : CoordinatePolynomial)
    (hDeg : R.coeffs.length ≤ d + 1) {x y : CoherentNamed}
    (xReal : NamedEquivalent x.name x.conj.name)
    (yReal : NamedEquivalent y.name y.conj.name)
    (hRel : NamedEquivalent (polyEval A x).name (y.mul (polyEval B x)).name) :
    NamedEquivalent (polyEval (homogSubst R d A B) x).name
      ((polyEval R y).mul (polyEval (power B d) x)).name := by
  -- Prove structurally along `homogHorner` directly using coherent `add`/`mul`/`scale`!
  have evalAdd : ∀ (P Q : CoordinatePolynomial),
      NamedEquivalent (polyEval (P + Q) x).name
        ((polyEval P x).add (polyEval Q x)).name := fun P Q => by
    let src := RealProjection.source x
    let srcEq := RealProjection.equivalent x xReal
    let eAdd := Evaluation.evaluate (gaussianPolynomial (P + Q)) src
    let eP := Evaluation.evaluate (gaussianPolynomial P) src
    let eQ := Evaluation.evaluate (gaussianPolynomial Q) src
    have hS : ∀ k, eAdd.sample k = (eP.add eQ).sample k := fun k => by
      have hSrc : src.sample k = realPoint (src.sample k).re := by
        apply Gaussian.Basic.ext
        · rfl
        · exact RealProjection.source_sample_im x k
      change (gaussianPolynomial (P + Q)).eval (src.sample k) =
        (gaussianPolynomial P).eval (src.sample k) + (gaussianPolynomial Q).eval (src.sample k)
      rw [hSrc, eval_gaussianPolynomial_real, eval_gaussianPolynomial_real, eval_gaussianPolynomial_real,
          DensePolynomial.eval_add]
      apply Gaussian.Basic.ext
      · rfl
      · change (0 : Rational) = 0 + 0; decide
    exact (CoherentEvaluation.evaluate_agrees _ x src srcEq).trans
      ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
        eAdd.toApproximation (eP.add eQ).toApproximation hS).toNamed.trans
        (CoherentEvaluation.add_agrees _ _ eP eQ
          (CoherentEvaluation.evaluate_agrees _ x src srcEq)
          (CoherentEvaluation.evaluate_agrees _ x src srcEq)).symm)
  have evalScale : ∀ (c : Rational) (P : CoordinatePolynomial),
      NamedEquivalent (polyEval (DensePolynomial.scale c P) x).name
        ((Coherence.exact (realPoint c)).mul (polyEval P x)).name := fun c P => by
    let src := RealProjection.source x
    let srcEq := RealProjection.equivalent x xReal
    let eSc := Evaluation.evaluate (gaussianPolynomial (DensePolynomial.scale c P)) src
    let eP := Evaluation.evaluate (gaussianPolynomial P) src
    have hS : ∀ k, eSc.sample k = ((GeometricApproximation.exact (realPoint c)).mul eP).sample k := fun k => by
      have hSrc : src.sample k = realPoint (src.sample k).re := by
        apply Gaussian.Basic.ext
        · rfl
        · exact RealProjection.source_sample_im x k
      change (gaussianPolynomial (DensePolynomial.scale c P)).eval (src.sample k) =
        realPoint c * (gaussianPolynomial P).eval (src.sample k)
      rw [hSrc, eval_gaussianPolynomial_real, eval_gaussianPolynomial_real, DensePolynomial.eval_scale]
      apply Gaussian.Basic.ext
      · change c * P.eval (src.sample k).re = c * P.eval (src.sample k).re - 0 * 0; ring1
      · change (0 : Rational) = c * 0 + 0 * P.eval (src.sample k).re; ring1
    exact (CoherentEvaluation.evaluate_agrees _ x src srcEq).trans
      ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
        eSc.toApproximation ((GeometricApproximation.exact (realPoint c)).mul eP).toApproximation hS).toNamed.trans
        (CoherentEvaluation.mul_agrees _ _ (GeometricApproximation.exact (realPoint c)) eP
          (CoherentEvaluation.exact_agrees (realPoint c))
          (CoherentEvaluation.evaluate_agrees _ x src srcEq)).symm)
  -- Helper: `(v * b^j) * (y * b) + c * b^(j+1) ≃ (v * y + c) * b^(j+1)` via `RealProjection` samples.
  have stepAlg : ∀ (v b : CoherentNamed),
      NamedEquivalent v.name v.conj.name → NamedEquivalent b.name b.conj.name →
      ∀ (j : Nat) (c : Rational),
      NamedEquivalent
        (((v.mul (Name.Coherent.Power.namedPower b j)).mul (y.mul b)).add
          ((Coherence.exact (realPoint c)).mul (Name.Coherent.Power.namedPower b (j + 1)))).name
        (((v.mul y).add (Coherence.exact (realPoint c))).mul
          (Name.Coherent.Power.namedPower b (j + 1))).name := fun v b vR bR j c => by
    let sv := RealProjection.source v
    let sy := RealProjection.source y
    let sb := RealProjection.source b
    let ev := RealProjection.equivalent v vR
    let ey := RealProjection.equivalent y yReal
    let eb := RealProjection.equivalent b bR
    let pbj := CoherentEvaluation.powerSource sb j
    let pbj1 := CoherentEvaluation.powerSource sb (j + 1)
    have hPowAg : ∀ n, NamedEquivalent (Name.Coherent.Power.namedPower b n).name
        (CoherentEvaluation.powerSource sb n).toApproximation.toNamed := fun n => by
      induction n with
      | zero => exact CoherentEvaluation.exact_agrees 1
      | succ m ih => exact CoherentEvaluation.mul_agrees _ _ _ _ ih eb
    let lhsSrc := ((sv.mul pbj).mul (sy.mul sb)).add ((GeometricApproximation.exact (realPoint c)).mul pbj1)
    let rhsSrc := ((sv.mul sy).add (GeometricApproximation.exact (realPoint c))).mul pbj1
    have hLhs := CoherentEvaluation.add_agrees _ _ _ _
      (CoherentEvaluation.mul_agrees _ _ _ _
        (CoherentEvaluation.mul_agrees _ _ _ _ ev (hPowAg j))
        (CoherentEvaluation.mul_agrees _ _ _ _ ey eb))
      (CoherentEvaluation.mul_agrees _ _ _ _ (CoherentEvaluation.exact_agrees (realPoint c)) (hPowAg (j + 1)))
    have hRhs := CoherentEvaluation.mul_agrees _ _ _ _
      (CoherentEvaluation.add_agrees _ _ _ _
        (CoherentEvaluation.mul_agrees _ _ _ _ ev ey)
        (CoherentEvaluation.exact_agrees (realPoint c)))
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
  -- Now prove the Horner step invariant for `homogHorner A B`.
  have hornerEq : ∀ (cs : List Rational) (acc powB : CoordinatePolynomial) (v : CoherentNamed) (j : Nat),
      NamedEquivalent v.name v.conj.name →
      NamedEquivalent (polyEval acc x).name (v.mul (Name.Coherent.Power.namedPower (polyEval B x) j)).name →
      NamedEquivalent (polyEval powB x).name (Name.Coherent.Power.namedPower (polyEval B x) (j + 1)).name →
      NamedEquivalent (polyEval (homogHorner A B acc powB cs) x).name
        ((Horner.horner y v (cs.map realPoint)).mul
          (Name.Coherent.Power.namedPower (polyEval B x) (j + cs.length))).name := by
    intro cs
    induction cs with
    | nil =>
      intro acc _ v j _ hAcc _
      change NamedEquivalent (polyEval acc x).name
        (v.mul (Name.Coherent.Power.namedPower (polyEval B x) (j + 0))).name
      rw [Nat.add_zero]; exact hAcc
    | cons c rest ih =>
      intro acc powB v j vR hAcc hPow
      dsimp only [homogHorner, List.map, Horner.horner]
      let bCh := polyEval B x
      have bR := polyEval_real B xReal
      let v' := (v.mul y).add (Coherence.exact (realPoint c))
      have v'R : NamedEquivalent v'.name v'.conj.name := by
        let sv := RealProjection.source v
        let sy := RealProjection.source y
        let srcV' := (sv.mul sy).add (GeometricApproximation.exact (realPoint c))
        have hAg := CoherentEvaluation.add_agrees _ _ _ _
          (CoherentEvaluation.mul_agrees _ _ _ _ (RealProjection.equivalent v vR) (RealProjection.equivalent y yReal))
          (CoherentEvaluation.exact_agrees (realPoint c))
        have hRealS : ∀ k, srcV'.sample k = Canonical.conj (srcV'.sample k) := fun k => by
          dsimp only [srcV']
          rw [GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
              GeometricApproximation.exact_sample]
          have hvIm := RealProjection.source_sample_im v k
          have hyIm := RealProjection.source_sample_im y k
          apply Gaussian.Basic.ext
          · rfl
          · change ((sv.sample k).re * (sy.sample k).im + (sv.sample k).im * (sy.sample k).re) + 0 =
              -(((sv.sample k).re * (sy.sample k).im + (sv.sample k).im * (sy.sample k).re) + 0)
            rw [hvIm, hyIm]; ring1
        exact hAg.trans ((conj_self_of_real_samples srcV' hRealS).trans
          (CoherentNamed.conj_respects hAg.symm))
      have hAcc' : NamedEquivalent (polyEval (acc * A + DensePolynomial.scale c powB) x).name
          (v'.mul (Name.Coherent.Power.namedPower bCh (j + 1))).name := by
        have hL : NamedEquivalent (polyEval (acc * A) x).name
            ((v.mul (Name.Coherent.Power.namedPower bCh j)).mul (y.mul bCh)).name :=
          (polyEval_mul acc A x xReal).trans (coherentMul_respects _ _ _ _ hAcc hRel)
        have hR : NamedEquivalent (polyEval (DensePolynomial.scale c powB) x).name
            ((Coherence.exact (realPoint c)).mul (Name.Coherent.Power.namedPower bCh (j + 1))).name :=
          (evalScale c powB).trans (coherentMul_respects _ _ _ _ (NamedEquivalent.refl _) hPow)
        have h1 := (evalAdd (acc * A) (DensePolynomial.scale c powB)).trans
          (coherentAdd_respects _ _ _ _ hL hR)
        exact h1.trans (stepAlg v bCh vR bR j c)
      have hPow' : NamedEquivalent (polyEval (powB * B) x).name
          (Name.Coherent.Power.namedPower bCh (j + 1 + 1)).name :=
        (polyEval_mul powB B x xReal).trans (coherentMul_respects _ _ _ _ hPow (NamedEquivalent.refl _))
      have hStep := ih _ _ v' (j + 1) v'R hAcc' hPow'
      have hLen : j + 1 + rest.length = j + (c :: rest).length := by
        change j + 1 + rest.length = j + (rest.length + 1); omega0
      rw [hLen] at hStep
      exact hStep
  -- Finish by matching `R.coeffs`.
  unfold homogSubst
  cases hC : R.coeffs with
  | nil =>
    have hZeroL : NamedEquivalent (polyEval 0 x).name (Coherence.exact 0).name := by
      change NamedEquivalent (Horner.horner x (Coherence.exact 0) []).name (Coherence.exact 0).name
      exact NamedEquivalent.refl _
    have hZeroR : NamedEquivalent (polyEval R y).name (Coherence.exact 0).name := by
      unfold polyEval Horner.polynomialEval gaussianPolynomial
      rw [hC]; exact NamedEquivalent.refl _
    let sb := RealProjection.source (polyEval (power B d) x)
    have hMul0 : NamedEquivalent ((Coherence.exact 0).mul (polyEval (power B d) x)).name
        (Coherence.exact 0).name := by
      have hAg := CoherentEvaluation.mul_agrees _ _ (GeometricApproximation.exact 0) sb
        (CoherentEvaluation.exact_agrees 0)
        (RealProjection.equivalent _ (polyEval_real (power B d) xReal))
      have hS : ∀ k, ((GeometricApproximation.exact 0).mul sb).sample k =
          (GeometricApproximation.exact 0).sample k := fun k => by
        rw [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample, zero_mul]
      exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
        (CoherentEvaluation.exact_agrees 0).symm)
    exact hZeroL.trans (hMul0.symm.trans (coherentMul_respects _ _ _ _ hZeroR.symm (NamedEquivalent.refl _)))
  | cons c cs =>
    rw [hC] at hDeg
    have hCsLe : cs.length ≤ d := by change cs.length + 1 ≤ d + 1 at hDeg; omega0
    have hAcc0 : NamedEquivalent (polyEval (DensePolynomial.constant c) x).name
        ((Coherence.exact (realPoint c)).mul (Name.Coherent.Power.namedPower (polyEval B x) 0)).name := by
      have h1 := polyEval_constant c x xReal
      have hMul1 : NamedEquivalent ((Coherence.exact (realPoint c)).mul (Coherence.exact 1)).name
          (Coherence.exact (realPoint c)).name := by
        have hAg := CoherentEvaluation.mul_agrees _ _ (GeometricApproximation.exact (realPoint c))
          (GeometricApproximation.exact 1) (CoherentEvaluation.exact_agrees _) (CoherentEvaluation.exact_agrees _)
        have hS : ∀ k, ((GeometricApproximation.exact (realPoint c)).mul
            (GeometricApproximation.exact 1)).sample k =
            (GeometricApproximation.exact (realPoint c)).sample k := fun k => by
          rw [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample,
              GeometricApproximation.exact_sample, mul_one]
        exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
          (CoherentEvaluation.exact_agrees _).symm)
      exact h1.trans hMul1.symm
    have hPow0 : NamedEquivalent (polyEval B x).name
        (Name.Coherent.Power.namedPower (polyEval B x) 1).name := by
      change NamedEquivalent (polyEval B x).name ((Coherence.exact 1).mul (polyEval B x)).name
      let sb := RealProjection.source (polyEval B x)
      have hAg := CoherentEvaluation.mul_agrees _ _ (GeometricApproximation.exact 1) sb
        (CoherentEvaluation.exact_agrees 1) (RealProjection.equivalent _ (polyEval_real B xReal))
      have hS : ∀ k, ((GeometricApproximation.exact 1).mul sb).sample k = sb.sample k := fun k => by
        rw [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample, one_mul]
      exact (RealProjection.equivalent _ (polyEval_real B xReal)).trans
        ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.symm.trans hAg.symm)
    have hRaw := hornerEq cs (DensePolynomial.constant c) B (Coherence.exact (realPoint c)) 0
      (exactReal c) hAcc0 hPow0
    rw [Nat.zero_add] at hRaw
    -- Relate `Horner.horner y (exact (realPoint c)) (cs.map realPoint)` to `polyEval R y`.
    have hFirst : NamedEquivalent (Horner.horner y (Coherence.exact (realPoint c)) (cs.map realPoint)).name
        (polyEval R y).name := by
      have h0c : NamedEquivalent (Coherence.exact (realPoint c)).name
          (((Coherence.exact 0).mul y).add (Coherence.exact (realPoint c))).name := by
        let sy := RealProjection.source y
        have hAg := CoherentEvaluation.add_agrees _ _ _ _
          (CoherentEvaluation.mul_agrees _ _ (GeometricApproximation.exact 0) sy
            (CoherentEvaluation.exact_agrees 0) (RealProjection.equivalent y yReal))
          (CoherentEvaluation.exact_agrees (realPoint c))
        have hS : ∀ k, (((GeometricApproximation.exact 0).mul sy).add
            (GeometricApproximation.exact (realPoint c))).sample k =
            (GeometricApproximation.exact (realPoint c)).sample k := fun k => by
          rw [GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
              GeometricApproximation.exact_sample, GeometricApproximation.exact_sample, zero_mul, zero_add]
        exact (CoherentEvaluation.exact_agrees (realPoint c)).trans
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
      have hR : polyEval R y = Horner.horner y (((Coherence.exact 0).mul y).add (Coherence.exact (realPoint c)))
          (cs.map realPoint) := by
        unfold polyEval Horner.polynomialEval gaussianPolynomial
        rw [hC]; rfl
      rw [hR]
      exact hornerAcc (cs.map realPoint) _ _ h0c
    have hRawR : NamedEquivalent (polyEval (homogHorner A B (DensePolynomial.constant c) B cs) x).name
        ((polyEval R y).mul (Name.Coherent.Power.namedPower (polyEval B x) cs.length)).name :=
      hRaw.trans (coherentMul_respects _ _ _ _ hFirst (NamedEquivalent.refl _))
    have hMul : NamedEquivalent (polyEval (homogHorner A B (DensePolynomial.constant c) B cs *
        power B (d - cs.length)) x).name
        (((polyEval R y).mul (Name.Coherent.Power.namedPower (polyEval B x) cs.length)).mul
          (Name.Coherent.Power.namedPower (polyEval B x) (d - cs.length))).name :=
      (polyEval_mul _ (power B (d - cs.length)) x xReal).trans
        (coherentMul_respects _ _ _ _ hRawR (polyEval_power B x xReal (d - cs.length)))
    -- Reassociate `(R(y) * b^cs.length) * b^(d - cs.length) ≃ R(y) * b^d ≃ R(y) * (power B d)(x)`.
    let sr := RealProjection.source (polyEval R y)
    let sb := RealProjection.source (polyEval B x)
    have hPowAg : ∀ n, NamedEquivalent (Name.Coherent.Power.namedPower (polyEval B x) n).name
        (CoherentEvaluation.powerSource sb n).toApproximation.toNamed := fun n => by
      induction n with
      | zero => exact CoherentEvaluation.exact_agrees 1
      | succ m ih =>
        exact CoherentEvaluation.mul_agrees _ _ _ _ ih (RealProjection.equivalent _ (polyEval_real B xReal))
    have hLhs := CoherentEvaluation.mul_agrees _ _ _ _
      (CoherentEvaluation.mul_agrees _ _ _ _
        (RealProjection.equivalent _ (polyEval_real R yReal)) (hPowAg cs.length))
      (hPowAg (d - cs.length))
    have hRhs := CoherentEvaluation.mul_agrees _ _ _ _
      (RealProjection.equivalent _ (polyEval_real R yReal)) (hPowAg d)
    have hS : ∀ k, ((sr.mul (CoherentEvaluation.powerSource sb cs.length)).mul
        (CoherentEvaluation.powerSource sb (d - cs.length))).sample k =
        (sr.mul (CoherentEvaluation.powerSource sb d)).sample k := fun k => by
      rw [GeometricApproximation.mul_sample, GeometricApproximation.mul_sample,
          GeometricApproximation.mul_sample, CoherentEvaluation.powerSource_sample,
          CoherentEvaluation.powerSource_sample, CoherentEvaluation.powerSource_sample,
          mul_assoc, ← pow_add, Nat.add_sub_of_le hCsLe]
    exact hMul.trans (hLhs.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
      (hRhs.symm.trans (coherentMul_respects _ _ _ _ (NamedEquivalent.refl _)
        (polyEval_power B x xReal d).symm))))

/-! ### Apartness preparation and strict-positive division -/

/-- Build a `DenominatorPreparation` from a strict positivity witness `0 < y`. -/
def prepareOfStrictPos {y : CoherentNamed} (hPos : Strict (Coherence.exact 0) y) :
    DenominatorPreparation y :=
  let yBase := CoherentNamed.based y hPos.secondState
  let pApart : PossibleApart yBase.name.process :=
    { lowerSq := hPos.gap ^ 2
      positive := pow_pos_direct hPos.positive 2
      lower := fun st {v} hv => by
        have hvBase : y.name.process.Possible hPos.secondState v := st.persists hv
        have hGe : hPos.gap ≤ v.re := by
          have h := hPos.lower (by change _ = _; rfl) hvBase
          have e : v.re - (0 : Canonical).re = v.re := by change v.re - 0 = v.re; ring1
          rwa [e] at h
        have hSq : hPos.gap ^ 2 ≤ v.re ^ 2 := pow_le_pow_direct hPos.positive.le hGe 2
        have hNorm : v.re ^ 2 ≤ normSq v := by
          change v.re ^ 2 ≤ v.re ^ 2 + v.im ^ 2
          have h := add_le_add_direct (le_refl (v.re ^ 2)) (sq_nonneg_direct v.im)
          have e : v.re ^ 2 + 0 = v.re ^ 2 := by ring1
          rwa [e] at h
        exact hSq.trans hNorm }
  let dp := DenominatorPreparation.ofPossibleApart yBase pApart
  { prepared := dp.prepared
    apart := dp.apart
    equivalent := (CoherentNamed.basedEquivalent y hPos.secondState).trans dp.equivalent }

/-- Apartness-certified coherent division `num / den` for any strictly positive denominator `0 < den`. -/
def divOfStrictPos (num den : CoherentNamed) (hPos : Strict (Coherence.exact 0) den) :
    CoherentNamed :=
  let dp := prepareOfStrictPos hPos
  CoherentNamed.div num dp.prepared dp.apart

/-- Exact cancellation `(divOfStrictPos num den hPos) * den ≃ num`. -/
def divOfStrictPos_mul (num den : CoherentNamed) (hPos : Strict (Coherence.exact 0) den) :
    NamedEquivalent ((divOfStrictPos num den hPos).mul den).name num.name :=
  let dp := prepareOfStrictPos hPos
  (coherentMul_respects _ _ _ _ (NamedEquivalent.refl _) dp.equivalent).trans
    (coherentDiv_mul_cancel num dp.prepared dp.apart)

/-- Congruence of `divOfStrictPos` in both numerator and denominator. -/
def divOfStrictPos_congr {n1 n2 d1 d2 : CoherentNamed}
    (h1 : Strict (Coherence.exact 0) d1) (h2 : Strict (Coherence.exact 0) d2)
    (hn : NamedEquivalent n1.name n2.name) (hd : NamedEquivalent d1.name d2.name) :
    NamedEquivalent (divOfStrictPos n1 d1 h1).name (divOfStrictPos n2 d2 h2).name :=
  let dp1 := prepareOfStrictPos h1
  let dp2 := prepareOfStrictPos h2
  coherentDiv_respects n1 n2 dp1.prepared dp2.prepared dp1.apart dp2.apart hn
    (dp1.equivalent.symm.trans (hd.trans dp2.equivalent))

private def mul_exact_one (z : CoherentNamed) :
    NamedEquivalent (z.mul (Coherence.exact 1)).name z.name := by
  let sz := GeometricApproximation.ofNamed z.name
  have hZ := CoherentEvaluation.named_agrees z
  have hAg := CoherentEvaluation.mul_agrees z (Coherence.exact 1) sz
    (GeometricApproximation.exact 1) hZ (CoherentEvaluation.exact_agrees 1)
  have hS : ∀ k, (sz.mul (GeometricApproximation.exact 1)).sample k = sz.sample k := fun k => by
    rw [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample, mul_one]
  exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans hZ.symm)

/-- Operational realness of `divOfStrictPos num den hPos` when `num` and `den` are operationally real. -/
def divOfStrictPos_real {num den : CoherentNamed} (hPos : Strict (Coherence.exact 0) den)
    (nReal : NamedEquivalent num.name num.conj.name)
    (dReal : NamedEquivalent den.name den.conj.name) :
    NamedEquivalent (divOfStrictPos num den hPos).name (divOfStrictPos num den hPos).conj.name := by
  let q := divOfStrictPos num den hPos
  let dp := prepareOfStrictPos hPos
  have hQMul : NamedEquivalent (q.mul dp.prepared).name num.name :=
    coherentDiv_mul_cancel num dp.prepared dp.apart
  have hPrepReal : NamedEquivalent dp.prepared.name dp.prepared.conj.name :=
    dp.equivalent.symm.trans (dReal.trans (CoherentNamed.conj_respects dp.equivalent))
  have conj_mul : ∀ (a b : CoherentNamed),
      NamedEquivalent (a.mul b).conj.name (a.conj.mul b.conj).name := fun a b => by
    let sa := GeometricApproximation.ofNamed a.name
    let sb := GeometricApproximation.ofNamed b.name
    have ea := CoherentEvaluation.named_agrees a
    have eb := CoherentEvaluation.named_agrees b
    have hL := CoherentNamed.conj_geometric (sa.mul sb) (CoherentEvaluation.mul_agrees a b sa sb ea eb)
    have hR := CoherentEvaluation.mul_agrees a.conj b.conj sa.conj sb.conj
      (CoherentNamed.conj_geometric sa ea) (CoherentNamed.conj_geometric sb eb)
    have hS : ∀ k, (sa.mul sb).conj.sample k = (sa.conj.mul sb.conj).sample k := fun k => by
      change Gaussian.Basic.conj (sa.sample k * sb.sample k) =
        Gaussian.Basic.conj (sa.sample k) * Gaussian.Basic.conj (sb.sample k)
      rw [Gaussian.Basic.conj_eq_canonical, Gaussian.Basic.conj_eq_canonical,
          Gaussian.Basic.conj_eq_canonical]
      apply Gaussian.Basic.ext
      · change (sa.sample k).re * (sb.sample k).re - (sa.sample k).im * (sb.sample k).im =
          (sa.sample k).re * (sb.sample k).re - (-(sa.sample k).im) * (-(sb.sample k).im)
        ring1
      · change -((sa.sample k).re * (sb.sample k).im + (sa.sample k).im * (sb.sample k).re) =
          (sa.sample k).re * (-(sb.sample k).im) + (-(sa.sample k).im) * (sb.sample k).re
        ring1
    exact hL.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans hR.symm)
  have hEqProd : NamedEquivalent (q.mul dp.prepared).name (q.conj.mul dp.prepared).name :=
    hQMul.trans (nReal.trans ((CoherentNamed.conj_respects hQMul.symm).trans
      ((conj_mul q dp.prepared).trans
        (coherentMul_respects _ _ _ _ (NamedEquivalent.refl _) hPrepReal.symm))))
  let inv := CoherentNamed.div (Coherence.exact 1) dp.prepared dp.apart
  have hInvCancel : NamedEquivalent (dp.prepared.mul inv).name (Coherence.exact 1).name :=
    (coherentMul_comm dp.prepared inv).trans
      (Division.Cancellation.reciprocal_mul_cancel dp.prepared dp.apart)
  have hLeft : NamedEquivalent q.name ((q.mul dp.prepared).mul inv).name :=
    (mul_exact_one q).symm.trans
      ((coherentMul_respects _ _ _ _ (NamedEquivalent.refl _) hInvCancel.symm).trans
        (coherentMul_assoc q dp.prepared inv).symm)
  have hRight : NamedEquivalent ((q.conj.mul dp.prepared).mul inv).name q.conj.name :=
    (coherentMul_assoc q.conj dp.prepared inv).trans
      ((coherentMul_respects _ _ _ _ (NamedEquivalent.refl _) hInvCancel).trans (mul_exact_one q.conj))
  exact hLeft.trans ((coherentMul_respects _ _ _ _ hEqProd (NamedEquivalent.refl _)).trans hRight)

/-! ### Order and multiplication lemmas on strictly positive reals -/

/-- Product of two strictly positive operationally real channels is strictly positive. -/
def strict_pos_mul_pos {a b : CoherentNamed}
    (ha : Strict (Coherence.exact 0) a) (hb : Strict (Coherence.exact 0) b)
    (aReal : NamedEquivalent a.name a.conj.name) (bReal : NamedEquivalent b.name b.conj.name) :
    Strict (Coherence.exact 0) (a.mul b) := by
  -- Use `RealProjection` samples so `.im = 0` everywhere, then transport back!
  let sa := RealProjection.source a
  let sb := RealProjection.source b
  have eqA := RealProjection.equivalent a aReal
  have eqB := RealProjection.equivalent b bReal
  let ha' := (ha.replaceSecond (target := CoherentNamed.ofApproximation sa.toApproximation) eqA).2.val
  let hb' := (hb.replaceSecond (target := CoherentNamed.ofApproximation sb.toApproximation) eqB).2.val
  let k0 : Nat := Nat.max (show Nat from ha'.secondState) (show Nat from hb'.secondState)
  have hPos : Strict (Coherence.exact 0) (CoherentNamed.ofApproximation (sa.mul sb).toApproximation) :=
    { firstState := (Coherence.exact 0).name.state
      firstPersists := fun hv => hv
      secondState := k0
      secondPersists := fun {v} hv => let ⟨m, _, hm⟩ := hv; ⟨m, Nat.zero_le m, hm⟩
      gap := ha'.gap * hb'.gap
      positive := mul_pos_direct ha'.positive hb'.positive
      lower := fun {x y} hx hy => by
        obtain ⟨m, hm, hyEq⟩ := hy
        have hxEq : x = 0 := hx
        have haM : ha'.gap ≤ (sa.sample m).re := by
          have h := ha'.lower (by change _ = _; rfl) ⟨m, Nat.le_trans (Map.nat_le_max_left _ _) hm, rfl⟩
          change ha'.gap ≤ (sa.sample m).re - 0 at h
          have e : (sa.sample m).re - 0 = (sa.sample m).re := by ring1
          rwa [e] at h
        have hbM : hb'.gap ≤ (sb.sample m).re := by
          have h := hb'.lower (by change _ = _; rfl) ⟨m, Nat.le_trans (Map.nat_le_max_right _ _) hm, rfl⟩
          change hb'.gap ≤ (sb.sample m).re - 0 at h
          have e : (sb.sample m).re - 0 = (sb.sample m).re := by ring1
          rwa [e] at h
        have hMul : ha'.gap * hb'.gap ≤ (sa.sample m).re * (sb.sample m).re :=
          (mul_le_mul_of_nonneg_right_direct haM hb'.positive.le).trans
            (mul_le_mul_of_nonneg_left_direct hbM (ha'.positive.le.trans haM))
        rw [hxEq, hyEq]
        change ha'.gap * hb'.gap ≤ ((sa.sample m).re * (sb.sample m).re -
          (sa.sample m).im * (sb.sample m).im) - 0
        rw [RealProjection.source_sample_im a m, RealProjection.source_sample_im b m]
        have e : (sa.sample m).re * (sb.sample m).re - 0 * 0 - 0 =
            (sa.sample m).re * (sb.sample m).re := by ring1
        rw [e]; exact hMul }
  exact (hPos.replaceSecond (CoherentEvaluation.mul_agrees a b sa sb eqA eqB).symm).2.val

/-- Natural power of a strictly positive operationally real channel is strictly positive. -/
def strict_pos_pow {a : CoherentNamed} (ha : Strict (Coherence.exact 0) a)
    (aReal : NamedEquivalent a.name a.conj.name) :
    (d : Nat) → Strict (Coherence.exact 0) (Name.Coherent.Power.namedPower a d)
  | 0 =>
    { firstState := (Coherence.exact 0).name.state
      firstPersists := fun hv => hv
      secondState := (Coherence.exact 1).name.state
      secondPersists := fun hv => hv
      gap := 1
      positive := by decide
      lower := fun {x y} hx hy => by
        have hxEq : x = 0 := hx
        have hyEq : y = 1 := hy
        rw [hxEq, hyEq]; decide }
  | d + 1 => by
    have ih := strict_pos_pow ha aReal d
    have hPowReal : NamedEquivalent (Name.Coherent.Power.namedPower a d).name
        (Name.Coherent.Power.namedPower a d).conj.name := by
      let sa := RealProjection.source a
      have eqA := RealProjection.equivalent a aReal
      have hPowAg : ∀ n, NamedEquivalent (Name.Coherent.Power.namedPower a n).name
          (CoherentEvaluation.powerSource sa n).toApproximation.toNamed := fun n => by
        induction n with
        | zero => exact CoherentEvaluation.exact_agrees 1
        | succ m hm => exact CoherentEvaluation.mul_agrees _ _ _ _ hm eqA
      have hS : ∀ k, (CoherentEvaluation.powerSource sa d).sample k =
          Canonical.conj ((CoherentEvaluation.powerSource sa d).sample k) := fun k => by
        rw [CoherentEvaluation.powerSource_sample]
        have hRealK : sa.sample k = realPoint (sa.sample k).re := by
          apply Gaussian.Basic.ext
          · rfl
          · exact RealProjection.source_sample_im a k
        rw [hRealK]
        clear hPowAg eqA ih
        have hR : ∀ n, (realPoint (sa.sample k).re) ^ n = realPoint ((sa.sample k).re ^ n) := fun n => by
          induction n with
          | zero => rw [pow_zero, pow_zero]; rfl
          | succ j hj =>
            rw [pow_succ, pow_succ, hj]
            apply Gaussian.Basic.ext
            · change (sa.sample k).re ^ j * (sa.sample k).re - 0 * 0 = (sa.sample k).re ^ j * (sa.sample k).re
              ring1
            · change (sa.sample k).re ^ j * 0 + 0 * (sa.sample k).re = 0; ring1
        rw [hR d]
        apply Gaussian.Basic.ext
        · rfl
        · change (0 : Rational) = -0; decide
      exact (hPowAg d).trans ((conj_self_of_real_samples _ hS).trans
        (CoherentNamed.conj_respects (hPowAg d).symm))
    exact strict_pos_mul_pos ih ha hPowReal aReal

private def sub_pos_of_strict {x y : CoherentNamed} (hLt : Strict x y) :
    Strict (Coherence.exact 0) (y.sub x) := by
  let sx := GeometricApproximation.ofNamed x.name
  let sy := GeometricApproximation.ofNamed y.name
  have eqX := CoherentEvaluation.named_agrees x
  have eqY := CoherentEvaluation.named_agrees y
  let h1 := (hLt.replaceFirst (target := CoherentNamed.ofApproximation sx.toApproximation) eqX).2.val
  let h2 := (h1.replaceSecond (target := CoherentNamed.ofApproximation sy.toApproximation) eqY).2.val
  let k0 : Nat := Nat.max (show Nat from h2.firstState) (show Nat from h2.secondState)
  have hSub : Strict (Coherence.exact 0)
      (CoherentNamed.ofApproximation (sy.sub sx).toApproximation) :=
    { firstState := (Coherence.exact 0).name.state
      firstPersists := fun hv => hv
      secondState := k0
      secondPersists := fun {v} hv => let ⟨m, _, hm⟩ := hv; ⟨m, Nat.zero_le m, hm⟩
      gap := h2.gap
      positive := h2.positive
      lower := fun {a b} ha hb => by
        have haEq : a = 0 := ha
        obtain ⟨m, hm, hbEq⟩ := hb
        have h := h2.lower ⟨m, Nat.le_trans (Map.nat_le_max_left _ _) hm, rfl⟩
          ⟨m, Nat.le_trans (Map.nat_le_max_right _ _) hm, rfl⟩
        rw [haEq, hbEq]
        change h2.gap ≤ ((sy.sub sx).sample m).re - 0
        rw [GeometricApproximation.sub_sample]
        change h2.gap ≤ ((sy.sample m).re - (sx.sample m).re) - 0
        have e : (sy.sample m).re - (sx.sample m).re - 0 = (sy.sample m).re - (sx.sample m).re := by ring1
        rw [e]; exact h }
  exact (hSub.replaceSecond (sub_agrees y x sy sx eqY eqX).symm).2.val

/-- Recover `Strict x y` from `Strict (exact 0) (y.sub x)`. -/
def strict_of_sub_pos {x y : CoherentNamed} (hPos : Strict (Coherence.exact 0) (y.sub x)) :
    Strict x y := by
  let sx := GeometricApproximation.ofNamed x.name
  let sy := GeometricApproximation.ofNamed y.name
  have eqX := CoherentEvaluation.named_agrees x
  have eqY := CoherentEvaluation.named_agrees y
  let hPos' := (hPos.replaceSecond (target := CoherentNamed.ofApproximation (sy.sub sx).toApproximation)
    (sub_agrees y x sy sx eqY eqX)).2.val
  let g := hPos'.gap
  have gPos : 0 < g := hPos'.positive
  have ePos : 0 < g / 4 := div_pos_direct gPos (by decide)
  let target := (g / 4) ^ 2
  have targetPos : 0 < target := pow_pos_direct ePos 2
  let kX := sx.toApproximation.refineIndex 0 target targetPos
  let kY := sy.toApproximation.refineIndex 0 target targetPos
  let k0 : Nat := Nat.max (show Nat from hPos'.secondState) (Nat.max kX kY)
  let hStrict : Strict (CoherentNamed.ofApproximation sx.toApproximation)
      (CoherentNamed.ofApproximation sy.toApproximation) :=
    { firstState := k0
      firstPersists := fun {v} hv => let ⟨m, _, hm⟩ := hv; ⟨m, Nat.zero_le m, hm⟩
      secondState := k0
      secondPersists := fun {v} hv => let ⟨m, _, hm⟩ := hv; ⟨m, Nat.zero_le m, hm⟩
      gap := g / 2
      positive := div_pos_direct gPos (by decide)
      lower := fun {vx vy} hvx hvy => by
        obtain ⟨mx, hmx, hvxEq⟩ := hvx
        obtain ⟨my, hmy, hvyEq⟩ := hvy
        have h0 : g ≤ (sy.sample k0).re - (sx.sample k0).re := by
          have h := hPos'.lower (by change _ = _; rfl) ⟨k0, Map.nat_le_max_left _ _, rfl⟩
          change g ≤ ((sy.sub sx).sample k0).re - 0 at h
          rw [GeometricApproximation.sub_sample] at h
          change g ≤ ((sy.sample k0).re - (sx.sample k0).re) - 0 at h
          have e : (sy.sample k0).re - (sx.sample k0).re - 0 = (sy.sample k0).re - (sx.sample k0).re := by ring1
          rwa [e] at h
        have hKXLe : kX ≤ k0 := Nat.le_trans (Map.nat_le_max_left kX kY) (Map.nat_le_max_right _ _)
        have hKYLe : kY ≤ k0 := Nat.le_trans (Map.nat_le_max_right kX kY) (Map.nat_le_max_right _ _)
        have hXSq : ((sx.sample mx).re - (sx.sample k0).re) ^ 2 ≤ (g / 4) ^ 2 := by
          have hC := sx.later_close hmx
          have hQ : quarterRadius sx.errorScale k0 < target :=
            (quarterRadius_antitone sx.errorScale_nonneg hKXLe).trans_lt
              (sx.toApproximation.refineIndex_accurate 0 target targetPos)
          exact (re_sub_sq_le_basic_normSq (sx.sample mx) (sx.sample k0)).trans (hC.trans hQ.le)
        have hYSq : ((sy.sample k0).re - (sy.sample my).re) ^ 2 ≤ (g / 4) ^ 2 := by
          have hC := sy.later_close hmy
          have hSym : normSq (sy.sample k0 - sy.sample my) = normSq (sy.sample my - sy.sample k0) := by
            have e : sy.sample k0 - sy.sample my = -(sy.sample my - sy.sample k0) := by ring1
            rw [e]; exact Gaussian.Norm.Basic.normSq_neg _
          have hQ : quarterRadius sy.errorScale k0 < target :=
            (quarterRadius_antitone sy.errorScale_nonneg hKYLe).trans_lt
              (sy.toApproximation.refineIndex_accurate 0 target targetPos)
          exact (re_sub_sq_le_basic_normSq (sy.sample k0) (sy.sample my)).trans
            (hSym ▸ (hC.trans hQ.le))
        have hX := (Rat.Bounds.Square.signed_bounds_of_sq_le_sq ePos.le hXSq).2
        have hY := (Rat.Bounds.Square.signed_bounds_of_sq_le_sq ePos.le hYSq).2
        have hSub := sub_le_sub_direct h0 (add_le_add_direct hX hY)
        have eL : g - (g / 4 + g / 4) = g / 2 := by
          rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
          have h4 : (1 : Rational) - ((4 : Rational)⁻¹ + (4 : Rational)⁻¹) = (2 : Rational)⁻¹ := by decide
          calc g - (g * (4 : Rational)⁻¹ + g * (4 : Rational)⁻¹)
              = g * (1 - ((4 : Rational)⁻¹ + (4 : Rational)⁻¹)) := by ring1
            _ = g * (2 : Rational)⁻¹ := by rw [h4]
        have eR : ((sy.sample k0).re - (sx.sample k0).re) -
            (((sx.sample mx).re - (sx.sample k0).re) + ((sy.sample k0).re - (sy.sample my).re)) =
            (sy.sample my).re - (sx.sample mx).re := by ring1
        rw [eL, eR] at hSub
        rw [hvxEq, hvyEq]
        exact hSub }
  exact ((hStrict.replaceFirst eqX.symm).2.val.replaceSecond eqY.symm).2.val

/-- Multiplying a strict inequality `a < b` by a strictly positive operationally real channel `0 < d`
preserves strict order: `a * d < b * d`. -/
def strict_mul_pos {a b d : CoherentNamed} (hab : Strict a b)
    (hd : Strict (Coherence.exact 0) d)
    (aReal : NamedEquivalent a.name a.conj.name)
    (bReal : NamedEquivalent b.name b.conj.name)
    (dReal : NamedEquivalent d.name d.conj.name) :
    Strict (a.mul d) (b.mul d) := by
  let sa := RealProjection.source a
  let sb := RealProjection.source b
  let sd := RealProjection.source d
  have eqA := RealProjection.equivalent a aReal
  have eqB := RealProjection.equivalent b bReal
  have eqD := RealProjection.equivalent d dReal
  have hSubPos : Strict (Coherence.exact 0) (b.sub a) := sub_pos_of_strict hab
  have hSubReal : NamedEquivalent (b.sub a).name (b.sub a).conj.name := by
    let src := sb.sub sa
    have hAg := sub_agrees b a sb sa eqB eqA
    have hS : ∀ k, src.sample k = Canonical.conj (src.sample k) := fun k => by
      dsimp only [src]
      rw [GeometricApproximation.sub_sample]
      apply Gaussian.Basic.ext
      · rfl
      · change (sb.sample k).im - (sa.sample k).im = -((sb.sample k).im - (sa.sample k).im)
        rw [RealProjection.source_sample_im b k, RealProjection.source_sample_im a k]; decide
    exact hAg.trans ((conj_self_of_real_samples src hS).trans
      (CoherentNamed.conj_respects hAg.symm))
  have hProdPos : Strict (Coherence.exact 0) ((b.sub a).mul d) :=
    strict_pos_mul_pos hSubPos hd hSubReal dReal
  have hDist : NamedEquivalent ((b.sub a).mul d).name ((b.mul d).sub (a.mul d)).name := by
    have hL := CoherentEvaluation.mul_agrees (b.sub a) d (sb.sub sa) sd
      (sub_agrees b a sb sa eqB eqA) eqD
    have hR := sub_agrees (b.mul d) (a.mul d) (sb.mul sd) (sa.mul sd)
      (CoherentEvaluation.mul_agrees b d sb sd eqB eqD)
      (CoherentEvaluation.mul_agrees a d sa sd eqA eqD)
    have hS : ∀ k, ((sb.sub sa).mul sd).sample k = ((sb.mul sd).sub (sa.mul sd)).sample k := fun k => by
      rw [GeometricApproximation.mul_sample, GeometricApproximation.sub_sample,
          GeometricApproximation.sub_sample, GeometricApproximation.mul_sample,
          GeometricApproximation.mul_sample]
      ring1
    exact hL.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans hR.symm)
  exact strict_of_sub_pos (hProdPos.replaceSecond hDist).2.val

/-- If `0 < d` and `0 < x * d` (for operationally real `x, d`), then `0 < x`. -/
def strict_pos_of_mul_pos {x d : CoherentNamed}
    (hd : Strict (Coherence.exact 0) d) (hxd : Strict (Coherence.exact 0) (x.mul d))
    (xReal : NamedEquivalent x.name x.conj.name)
    (dReal : NamedEquivalent d.name d.conj.name) :
    Strict (Coherence.exact 0) x := by
  let sx := RealProjection.source x
  let sd := RealProjection.source d
  have eqX := RealProjection.equivalent x xReal
  have eqD := RealProjection.equivalent d dReal
  let hd' := (hd.replaceSecond (target := CoherentNamed.ofApproximation sd.toApproximation) eqD).2.val
  let hxd' := (hxd.replaceSecond (target := CoherentNamed.ofApproximation (sx.mul sd).toApproximation)
    (CoherentEvaluation.mul_agrees x d sx sd eqX eqD)).2.val
  let k0 : Nat := Nat.max (show Nat from hd'.secondState) (show Nat from hxd'.secondState)
  have hDiffBound : ∀ {m : Nat}, k0 ≤ m →
      (sd.sample m).re ≤ sd.centerBound + 1 := fun {m} _ => by
    have hSq : (sd.sample m).re ^ 2 ≤ sd.centerBound := by
      have hB := sd.sample_bounded m
      have hNorm : (sd.sample m).re ^ 2 ≤ normSq (sd.sample m) := by
        change (sd.sample m).re ^ 2 ≤ (sd.sample m).re ^ 2 + (sd.sample m).im ^ 2
        have h := add_le_add_direct (le_refl ((sd.sample m).re ^ 2)) (sq_nonneg_direct (sd.sample m).im)
        have e : (sd.sample m).re ^ 2 + 0 = (sd.sample m).re ^ 2 := by ring1
        rwa [e] at h
      exact hNorm.trans hB
    have hLin : ∀ u : Rational, u ≤ u ^ 2 + 1 := fun u => by
      have h1 : 0 ≤ (u - 1) ^ 2 := sq_nonneg_direct (u - 1)
      have h2 : 0 ≤ u ^ 2 + 1 := by
        have h := add_le_add_direct (sq_nonneg_direct u) (show (0 : Rational) ≤ 1 by decide)
        have e : (0 : Rational) + 0 = 0 := by decide
        rwa [e] at h
      have hSum := add_le_add_direct h1 h2
      have eL : (0 : Rational) + 0 = 0 := by decide
      have eR : (u - 1) ^ 2 + (u ^ 2 + 1) = 2 * ((u ^ 2 + 1) - u) := by ring1
      rw [eL, eR] at hSum
      have hH := mul_le_mul_of_nonneg_left_direct hSum (show (0 : Rational) ≤ (2 : Rational)⁻¹ by decide)
      have e1 : (2 : Rational)⁻¹ * 0 = 0 := by decide
      have e2 : (2 : Rational)⁻¹ * (2 * ((u ^ 2 + 1) - u)) = (u ^ 2 + 1) - u := by
        have h2 : (2 : Rational)⁻¹ * 2 = 1 := by decide
        calc (2 : Rational)⁻¹ * (2 * ((u ^ 2 + 1) - u))
            = ((2 : Rational)⁻¹ * 2) * ((u ^ 2 + 1) - u) := by ring1
          _ = 1 * ((u ^ 2 + 1) - u) := by rw [h2]
          _ = (u ^ 2 + 1) - u := by ring1
      rw [e1, e2] at hH
      exact le_of_sub_nonneg_direct hH
    exact (hLin (sd.sample m).re).trans (add_le_add_right_direct hSq 1)
  let M : Rational := sd.centerBound + 1
  have hMPos : 0 < M :=
    add_pos_of_nonneg_of_pos_direct sd.centerBound_nonneg (by decide)
  have hStrictX : Strict (Coherence.exact 0) (CoherentNamed.ofApproximation sx.toApproximation) :=
    { firstState := (Coherence.exact 0).name.state
      firstPersists := fun hv => hv
      secondState := k0
      secondPersists := fun {v} hv => let ⟨m, _, hm⟩ := hv; ⟨m, Nat.zero_le m, hm⟩
      gap := hxd'.gap / M
      positive := div_pos_direct hxd'.positive hMPos
      lower := fun {a b} ha hb => by
        have haEq : a = 0 := ha
        obtain ⟨m, hm, hbEq⟩ := hb
        have hdPosM : 0 < (sd.sample m).re := by
          have h := hd'.lower (by change _ = _; rfl) ⟨m, Nat.le_trans (Map.nat_le_max_left _ _) hm, rfl⟩
          change hd'.gap ≤ (sd.sample m).re - 0 at h
          have e : (sd.sample m).re - 0 = (sd.sample m).re := by ring1
          rw [e] at h; exact hd'.positive.trans_le h
        have hdLeM : (sd.sample m).re ≤ M := hDiffBound hm
        have hProdGe : hxd'.gap ≤ (sx.sample m).re * (sd.sample m).re := by
          have h := hxd'.lower (by change _ = _; rfl) ⟨m, Nat.le_trans (Map.nat_le_max_right _ _) hm, rfl⟩
          change hxd'.gap ≤ ((sx.sample m).re * (sd.sample m).re - (sx.sample m).im * (sd.sample m).im) - 0 at h
          rw [RealProjection.source_sample_im x m, RealProjection.source_sample_im d m] at h
          have e : (sx.sample m).re * (sd.sample m).re - 0 * 0 - 0 = (sx.sample m).re * (sd.sample m).re := by ring1
          rwa [e] at h
        rw [haEq, hbEq]
        change hxd'.gap / M ≤ (sx.sample m).re - 0
        have e : (sx.sample m).re - 0 = (sx.sample m).re := by ring1
        rw [e, Fraction.Field.div_eq_mul_inv_direct]
        have hInvDPos : 0 < ((sd.sample m).re)⁻¹ := inv_pos_direct hdPosM
        have hInvMPos : 0 < M⁻¹ := inv_pos_direct hMPos
        have hInvLe : M⁻¹ ≤ ((sd.sample m).re)⁻¹ := by
          have hScaled := mul_le_mul_of_nonneg_right_direct hdLeM
            (mul_pos_direct hInvMPos hInvDPos).le
          have eL : (sd.sample m).re * (M⁻¹ * ((sd.sample m).re)⁻¹) = M⁻¹ := by
            calc (sd.sample m).re * (M⁻¹ * ((sd.sample m).re)⁻¹)
                = ((sd.sample m).re * ((sd.sample m).re)⁻¹) * M⁻¹ := by ring1
              _ = 1 * M⁻¹ := by rw [Fraction.Field.mul_inv_cancel _ hdPosM.ne']
              _ = M⁻¹ := by ring1
          have eR : M * (M⁻¹ * ((sd.sample m).re)⁻¹) = ((sd.sample m).re)⁻¹ := by
            calc M * (M⁻¹ * ((sd.sample m).re)⁻¹)
                = (M * M⁻¹) * ((sd.sample m).re)⁻¹ := by ring1
              _ = 1 * ((sd.sample m).re)⁻¹ := by rw [Fraction.Field.mul_inv_cancel _ hMPos.ne']
              _ = ((sd.sample m).re)⁻¹ := by ring1
          rwa [eL, eR] at hScaled
        have h1 : hxd'.gap * M⁻¹ ≤ hxd'.gap * ((sd.sample m).re)⁻¹ :=
          mul_le_mul_of_nonneg_left_direct hInvLe hxd'.positive.le
        have h2 : hxd'.gap * ((sd.sample m).re)⁻¹ ≤ ((sx.sample m).re * (sd.sample m).re) * ((sd.sample m).re)⁻¹ :=
          mul_le_mul_of_nonneg_right_direct hProdGe hInvDPos.le
        have eR : ((sx.sample m).re * (sd.sample m).re) * ((sd.sample m).re)⁻¹ = (sx.sample m).re := by
          rw [mul_assoc, Fraction.Field.mul_inv_cancel _ hdPosM.ne', mul_one]
        rw [eR] at h2
        exact h1.trans h2 }
  exact (hStrictX.replaceSecond eqX.symm).2.val

/-- Cancellation of a strictly positive factor from `NamedEquivalent`:
if `0 < d` and `a * d ≃ b * d`, then `a ≃ b`. -/
def equiv_of_mul_equiv_pos {a b d : CoherentNamed}
    (hd : Strict (Coherence.exact 0) d)
    (hEq : NamedEquivalent (a.mul d).name (b.mul d).name) :
    NamedEquivalent a.name b.name := by
  let dp := prepareOfStrictPos hd
  let inv := CoherentNamed.div (Coherence.exact 1) dp.prepared dp.apart
  have hInvCancel : NamedEquivalent (d.mul inv).name (Coherence.exact 1).name :=
    (coherentMul_respects _ _ _ _ dp.equivalent (NamedEquivalent.refl _)).trans
      ((coherentMul_comm dp.prepared inv).trans
        (Division.Cancellation.reciprocal_mul_cancel dp.prepared dp.apart))
  have hL : NamedEquivalent a.name ((a.mul d).mul inv).name :=
    (mul_exact_one a).symm.trans
      ((coherentMul_respects _ _ _ _ (NamedEquivalent.refl _) hInvCancel.symm).trans
        (coherentMul_assoc a d inv).symm)
  have hR : NamedEquivalent ((b.mul d).mul inv).name b.name :=
    (coherentMul_assoc b d inv).trans
      ((coherentMul_respects _ _ _ _ (NamedEquivalent.refl _) hInvCancel).trans (mul_exact_one b))
  exact hL.trans ((coherentMul_respects _ _ _ _ hEq (NamedEquivalent.refl _)).trans hR)

/-- If `0 < d`, `a < b * d` implies `divOfStrictPos a d < b`, and `b * d < a` implies `b < divOfStrictPos a d`. -/
def strict_div_lt {a b d : CoherentNamed} (hd : Strict (Coherence.exact 0) d)
    (aReal : NamedEquivalent a.name a.conj.name)
    (bReal : NamedEquivalent b.name b.conj.name)
    (dReal : NamedEquivalent d.name d.conj.name)
    (hLt : Strict a (b.mul d)) :
    Strict (divOfStrictPos a d hd) b := by
  let q := divOfStrictPos a d hd
  have qReal := divOfStrictPos_real hd aReal dReal
  have hSubPos : Strict (Coherence.exact 0) ((b.mul d).sub a) := sub_pos_of_strict hLt
  have hEq : NamedEquivalent ((b.mul d).sub a).name ((b.sub q).mul d).name := by
    let sb := RealProjection.source b
    let sq := RealProjection.source q
    let sd := RealProjection.source d
    have eqB := RealProjection.equivalent b bReal
    have eqQ := RealProjection.equivalent q qReal
    have eqD := RealProjection.equivalent d dReal
    have hSub : NamedEquivalent ((b.mul d).sub a).name ((b.mul d).sub (q.mul d)).name :=
      (subtraction_respects _ _ _ _ (NamedEquivalent.refl _) (divOfStrictPos_mul a d hd).symm).equivalent
    have hDist : NamedEquivalent ((b.mul d).sub (q.mul d)).name ((b.sub q).mul d).name := by
      have h1 := sub_agrees (b.mul d) (q.mul d) (sb.mul sd) (sq.mul sd)
        (CoherentEvaluation.mul_agrees b d sb sd eqB eqD)
        (CoherentEvaluation.mul_agrees q d sq sd eqQ eqD)
      have h2 := CoherentEvaluation.mul_agrees (b.sub q) d (sb.sub sq) sd
        (sub_agrees b q sb sq eqB eqQ) eqD
      have hS : ∀ k, ((sb.mul sd).sub (sq.mul sd)).sample k = ((sb.sub sq).mul sd).sample k := fun k => by
        rw [GeometricApproximation.sub_sample, GeometricApproximation.mul_sample,
            GeometricApproximation.mul_sample, GeometricApproximation.mul_sample,
            GeometricApproximation.sub_sample]
        ring1
      exact h1.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans h2.symm)
    exact hSub.trans hDist
  have hBQReal : NamedEquivalent (b.sub q).name (b.sub q).conj.name := by
    let sb := RealProjection.source b
    let sq := RealProjection.source q
    have hAg := sub_agrees b q sb sq (RealProjection.equivalent b bReal)
      (RealProjection.equivalent q qReal)
    have hS : ∀ k, (sb.sub sq).sample k = Canonical.conj ((sb.sub sq).sample k) := fun k => by
      rw [GeometricApproximation.sub_sample]
      apply Gaussian.Basic.ext
      · rfl
      · change (sb.sample k).im - (sq.sample k).im = -((sb.sample k).im - (sq.sample k).im)
        rw [RealProjection.source_sample_im b k, RealProjection.source_sample_im q k]; decide
    exact hAg.trans ((conj_self_of_real_samples _ hS).trans
      (CoherentNamed.conj_respects hAg.symm))
  exact strict_of_sub_pos (strict_pos_of_mul_pos hd (hSubPos.replaceSecond hEq).2.val hBQReal dReal)

/-- Symmetric direction: if `0 < d` and `b * d < a`, then `b < divOfStrictPos a d`. -/
def strict_lt_div {a b d : CoherentNamed} (hd : Strict (Coherence.exact 0) d)
    (aReal : NamedEquivalent a.name a.conj.name)
    (bReal : NamedEquivalent b.name b.conj.name)
    (dReal : NamedEquivalent d.name d.conj.name)
    (hLt : Strict (b.mul d) a) :
    Strict b (divOfStrictPos a d hd) := by
  let q := divOfStrictPos a d hd
  have qReal := divOfStrictPos_real hd aReal dReal
  have hSubPos : Strict (Coherence.exact 0) (a.sub (b.mul d)) := sub_pos_of_strict hLt
  have hEq : NamedEquivalent (a.sub (b.mul d)).name ((q.sub b).mul d).name := by
    let sb := RealProjection.source b
    let sq := RealProjection.source q
    let sd := RealProjection.source d
    have eqB := RealProjection.equivalent b bReal
    have eqQ := RealProjection.equivalent q qReal
    have eqD := RealProjection.equivalent d dReal
    have hSub : NamedEquivalent (a.sub (b.mul d)).name ((q.mul d).sub (b.mul d)).name :=
      (subtraction_respects _ _ _ _ (divOfStrictPos_mul a d hd).symm (NamedEquivalent.refl _)).equivalent
    have hDist : NamedEquivalent ((q.mul d).sub (b.mul d)).name ((q.sub b).mul d).name := by
      have h1 := sub_agrees (q.mul d) (b.mul d) (sq.mul sd) (sb.mul sd)
        (CoherentEvaluation.mul_agrees q d sq sd eqQ eqD)
        (CoherentEvaluation.mul_agrees b d sb sd eqB eqD)
      have h2 := CoherentEvaluation.mul_agrees (q.sub b) d (sq.sub sb) sd
        (sub_agrees q b sq sb eqQ eqB) eqD
      have hS : ∀ k, ((sq.mul sd).sub (sb.mul sd)).sample k = ((sq.sub sb).mul sd).sample k := fun k => by
        rw [GeometricApproximation.sub_sample, GeometricApproximation.mul_sample,
            GeometricApproximation.mul_sample, GeometricApproximation.mul_sample,
            GeometricApproximation.sub_sample]
        ring1
      exact h1.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans h2.symm)
    exact hSub.trans hDist
  have hQBReal : NamedEquivalent (q.sub b).name (q.sub b).conj.name := by
    let sb := RealProjection.source b
    let sq := RealProjection.source q
    have hAg := sub_agrees q b sq sb (RealProjection.equivalent q qReal)
      (RealProjection.equivalent b bReal)
    have hS : ∀ k, (sq.sub sb).sample k = Canonical.conj ((sq.sub sb).sample k) := fun k => by
      rw [GeometricApproximation.sub_sample]
      apply Gaussian.Basic.ext
      · rfl
      · change (sq.sample k).im - (sb.sample k).im = -((sq.sample k).im - (sb.sample k).im)
        rw [RealProjection.source_sample_im q k, RealProjection.source_sample_im b k]; decide
    exact hAg.trans ((conj_self_of_real_samples _ hS).trans
      (CoherentNamed.conj_respects hAg.symm))
  exact strict_of_sub_pos (strict_pos_of_mul_pos hd (hSubPos.replaceSecond hEq).2.val hQBReal dReal)

/-! ### Certified denominator positivity on `[lo, hi]` -/

set_option genInjectivity false in
/-- Certified strict positivity `Q(x) ≥ clearance > 0` for every operationally real `x ∈ [lo, hi]`. -/
structure PositiveOn (Q : CoordinatePolynomial) (lo hi : CoherentNamed) : Type 2 where
  /-- Uniform positive rational lower bound on `Q(x)` across `[lo, hi]`. -/
  clearance : Rational
  /-- Strict positivity of `clearance`. -/
  clearancePos : 0 < clearance
  /-- Pointwise strict lower bound `clearance < Q(x)` for every operationally real `x ∈ [lo, hi]`. -/
  posAt : ∀ {x : CoherentNamed},
    NamedEquivalent x.name x.conj.name →
    Weak lo x → Weak x hi →
    Strict (Coherence.exact (realPoint clearance)) (polyEval Q x)

constructive_injectivity PositiveOn

namespace PositiveOn

/-- Extract `0 < Q(x)` from `PositiveOn Q lo hi`. -/
def strictZeroLt {Q : CoordinatePolynomial} {lo hi : CoherentNamed}
    (pos : PositiveOn Q lo hi) {x : CoherentNamed}
    (xReal : NamedEquivalent x.name x.conj.name) (hLo : Weak lo x) (hHi : Weak x hi) :
    Strict (Coherence.exact 0) (polyEval Q x) :=
  let h0c : Strict (Coherence.exact 0) (Coherence.exact (realPoint pos.clearance)) :=
    { firstState := (Coherence.exact 0).name.state
      firstPersists := fun hv => hv
      secondState := (Coherence.exact (realPoint pos.clearance)).name.state
      secondPersists := fun hv => hv
      gap := pos.clearance
      positive := pos.clearancePos
      lower := fun {a b} ha hb => by
        have haEq : a = 0 := ha
        have hbEq : b = realPoint pos.clearance := hb
        rw [haEq, hbEq]
        change pos.clearance ≤ pos.clearance - 0
        have e : pos.clearance - 0 = pos.clearance := by ring1
        rw [e] }
  h0c.trans (pos.posAt xReal hLo hHi)

/-- Restrict `PositiveOn Q lo hi` to any subinterval `[u, v] ⊆ [lo, hi]`. -/
def restrict {Q : CoordinatePolynomial} {lo hi u v : CoherentNamed}
    (pos : PositiveOn Q lo hi) (hu : Weak lo u) (hv : Weak v hi) :
    PositiveOn Q u v :=
  { clearance := pos.clearance
    clearancePos := pos.clearancePos
    posAt := fun xReal hUx hXv =>
      pos.posAt xReal (WeakThenWeak.build hu hUx).bound (WeakThenWeak.build hXv hv).bound }

/-- Fast direct process-ball verifier for `Strict (Coherence.exact (realPoint q)) y` without
`RealProjection` or `Strict.replaceSecond` overhead. -/
private def tryStrictGtExact (q : Rational) (y : CoherentNamed) :
    (target : Rational) → 0 < target → Nat → Option (Strict (Coherence.exact (realPoint q)) y)
  | _, _, 0 => none
  | target, hTarget, fuel + 1 =>
    let st := y.name.process.refine y.name.state target hTarget
    let b := y.name.process.ball st
    let d := b.center.re - q
    let err := b.radiusSq
    let half : Rational := 1 / 2
    if hPos : 0 < d ∧ 4 * err < d * d then
      have hHalfPos : 0 < half := by decide
      some
        { firstState := (Coherence.exact (realPoint q)).name.state
          firstPersists := fun hv => hv
          secondState := st
          secondPersists := fun hz => y.name.process.refine_persists y.name.state target hTarget hz
          gap := half * d
          positive := mul_pos_direct hHalfPos hPos.1
          lower := fun {vq vm} hvq hvm => by
            have hvqEq : vq = realPoint q := hvq
            rw [hvqEq]
            have hClose : (vm.re - b.center.re) ^ 2 ≤ err :=
              (re_sub_sq_le_basic_normSq vm b.center).trans (y.name.process.possible_inside hvm)
            change half * d ≤ vm.re - q
            if hLt : vm.re - q < half * d then
              have hHdPos : 0 < half * d := mul_pos_direct hHalfPos hPos.1
              have h1m : (1 : Rational) - half = half := by decide
              have hDiff : half * d < b.center.re - vm.re := by
                have hSub := sub_lt_sub_left_direct hLt d
                have eL : d - (vm.re - q) = b.center.re - vm.re := by dsimp only [d]; ring1
                have eR : d - half * d = ((1 : Rational) - half) * d := by ring1
                rw [eL, eR, h1m] at hSub
                exact hSub
              have hDiffPos : 0 < b.center.re - vm.re := hHdPos.trans hDiff
              have hSqLt : (half * d) * (half * d) < (b.center.re - vm.re) * (b.center.re - vm.re) :=
                (mul_lt_mul_of_pos_left_direct hHdPos hDiff).trans
                  (mul_lt_mul_of_pos_right_direct hDiff hDiffPos)
              have eSq : (b.center.re - vm.re) * (b.center.re - vm.re) = (vm.re - b.center.re) ^ 2 := by ring1
              rw [eSq] at hSqLt
              have hErrLt : (half * d) * (half * d) < err := hSqLt.trans_le hClose
              have h4 := mul_lt_mul_of_pos_left_direct (by decide : (0 : Rational) < 4) hErrLt
              have h4h : (4 : Rational) * (half * half) = 1 := by decide
              have e4 : 4 * ((half * d) * (half * d)) = (4 * (half * half)) * (d * d) := by ring1
              rw [e4, h4h, one_mul] at h4
              exact False.elim (lt_irrefl _ (h4.trans hPos.2))
            else
              exact not_lt.mp hLt }
    else tryStrictGtExact q y ((1 / 16 : Rational) * target) (mul_pos_direct (by decide) hTarget) fuel

/-- Universal positivity certificate for `Q(X) = X^2 + c` (`⟨[1, 0, c]⟩`) with `0 < c`,
valid on ANY interval `[lo, hi]` with clearance `c / 2`! -/
def ofConstantPlusSq (c : Rational) (hc : 0 < c) (lo hi : CoherentNamed) :
    PositiveOn ⟨[1, 0, c]⟩ lo hi :=
  { clearance := c / 2
    clearancePos := div_pos_direct hc (by decide)
    posAt := fun {x} xReal _ _ => by
      let Q : CoordinatePolynomial := ⟨[1, 0, c]⟩
      match tryStrictGtExact (c / 2) (polyEval Q x)
          (c * c / 16) (div_pos_direct (mul_pos_direct hc hc) (by decide)) 8 with
      | some hDirect => exact hDirect
      | none =>
      let src := RealProjection.source x
      let srcEq := RealProjection.equivalent x xReal
      let evalSrc := Evaluation.evaluate (gaussianPolynomial Q) src
      have eqEval := CoherentEvaluation.evaluate_agrees (gaussianPolynomial Q) x src srcEq
      have hStrict : Strict (Coherence.exact (realPoint (c / 2)))
          (CoherentNamed.ofApproximation evalSrc.toApproximation) :=
        { firstState := (Coherence.exact (realPoint (c / 2))).name.state
          firstPersists := fun hv => hv
          secondState := (0 : Nat)
          secondPersists := fun {v} hv => hv
          gap := c / 2
          positive := div_pos_direct hc (by decide)
          lower := fun {a b} ha hb => by
            have haEq : a = realPoint (c / 2) := ha
            obtain ⟨m, _, hbEq⟩ := hb
            have hSrc : src.sample m = realPoint (src.sample m).re := by
              apply Gaussian.Basic.ext
              · rfl
              · exact RealProjection.source_sample_im x m
            have hEval : evalSrc.sample m = realPoint ((src.sample m).re ^ 2 + c) := by
              change (gaussianPolynomial Q).eval (src.sample m) = realPoint ((src.sample m).re ^ 2 + c)
              rw [hSrc, eval_gaussianPolynomial_real]
              have eQ : Q.eval (src.sample m).re = (src.sample m).re ^ 2 + c := by
                change ((0 * (src.sample m).re + 1) * (src.sample m).re + 0) * (src.sample m).re + c = _
                ring1
              rw [eQ]; rfl
            rw [haEq, hbEq]
            change c / 2 ≤ (evalSrc.sample m).re - (realPoint (c / 2)).re
            rw [hEval]
            change c / 2 ≤ ((src.sample m).re ^ 2 + c) - c / 2
            have hSq : 0 ≤ (src.sample m).re ^ 2 := sq_nonneg_direct _
            have hAdd := add_le_add_right_direct hSq (c / 2)
            have eL : (0 : Rational) + c / 2 = c / 2 := by ring1
            have eR : (src.sample m).re ^ 2 + c / 2 = ((src.sample m).re ^ 2 + c) - c / 2 := by
              rw [Fraction.Field.div_eq_mul_inv_direct]
              have h2 : (2 : Rational)⁻¹ + (2 : Rational)⁻¹ = 1 := by decide
              calc (src.sample m).re ^ 2 + c * (2 : Rational)⁻¹
                  = (src.sample m).re ^ 2 + c * 1 - c * (2 : Rational)⁻¹ := by
                    rw [← h2]; ring1
                _ = ((src.sample m).re ^ 2 + c) - c * (2 : Rational)⁻¹ := by ring1
            rw [eL, eR] at hAdd
            exact hAdd }
      exact (hStrict.replaceSecond eqEval.symm).2.val }

end PositiveOn

/-! ### Coherent evaluation and iteration of a rational `Map` -/

namespace Map

/-- Coherent evaluation `f(x) = P(x) / Q(x)` for any `x` with `0 < Q(x)`. -/
def eval (f : Map) (x : CoherentNamed)
    (hPos : Strict (Coherence.exact 0) (polyEval f.den x)) : CoherentNamed :=
  divOfStrictPos (polyEval f.num x) (polyEval f.den x) hPos

/-- Exact defining equation `f(x) · Q(x) ≃ P(x)`. -/
def eval_mul_den (f : Map) (x : CoherentNamed)
    (hPos : Strict (Coherence.exact 0) (polyEval f.den x)) :
    NamedEquivalent ((f.eval x hPos).mul (polyEval f.den x)).name (polyEval f.num x).name :=
  divOfStrictPos_mul (polyEval f.num x) (polyEval f.den x) hPos

/-- Operational realness of `f.eval x hPos` when `x` is operationally real. -/
def eval_real (f : Map) {x : CoherentNamed}
    (xReal : NamedEquivalent x.name x.conj.name)
    (hPos : Strict (Coherence.exact 0) (polyEval f.den x)) :
    NamedEquivalent (f.eval x hPos).name (f.eval x hPos).conj.name :=
  divOfStrictPos_real hPos (polyEval_real f.num xReal) (polyEval_real f.den xReal)

/-- Congruence of `f.eval` under `NamedEquivalent`. -/
def eval_congr (f : Map) {x y : CoherentNamed}
    (hx : Strict (Coherence.exact 0) (polyEval f.den x))
    (hy : Strict (Coherence.exact 0) (polyEval f.den y))
    (hEq : NamedEquivalent x.name y.name) :
    NamedEquivalent (f.eval x hx).name (f.eval y hy).name :=
  divOfStrictPos_congr hx hy (polyEval_congr f.num hEq) (polyEval_congr f.den hEq)

/-- Coherent propagation of `iteratePair` along any finite orbit trajectory `orb : Nat → CoherentNamed`
where each step satisfies `0 < Q(orb k)` and `orb (k+1) ≃ f(orb k)`:
certifies `0 < Q_n(orb 0)` and `P_n(orb 0) ≃ orb n · Q_n(orb 0)`. -/
def iteratePair_coherent (f : Map) (orb : Nat → CoherentNamed)
    (orbReal : ∀ k, NamedEquivalent (orb k).name (orb k).conj.name) :
    (n : Nat) →
    (∀ k, k < n →
      (hPos : Strict (Coherence.exact 0) (polyEval f.den (orb k))) ×
      NamedEquivalent (orb (k + 1)).name (f.eval (orb k) hPos).name) →
    Strict (Coherence.exact 0) (polyEval (f.iteratePair n).2 (orb 0)) ×
    NamedEquivalent (polyEval (f.iteratePair n).1 (orb 0)).name
      ((orb n).mul (polyEval (f.iteratePair n).2 (orb 0))).name
  | 0, _ => by
    have hQ0 : NamedEquivalent (polyEval (DensePolynomial.constant 1) (orb 0)).name (Coherence.exact 1).name :=
      polyEval_constant 1 (orb 0) (orbReal 0)
    have h1Pos : Strict (Coherence.exact 0) (Coherence.exact 1) :=
      { firstState := (Coherence.exact 0).name.state
        firstPersists := fun hv => hv
        secondState := (Coherence.exact 1).name.state
        secondPersists := fun hv => hv
        gap := 1
        positive := by decide
        lower := fun {a b} ha hb => by
          have haEq : a = 0 := ha; have hbEq : b = 1 := hb
          rw [haEq, hbEq]; decide }
    have hPos0 : Strict (Coherence.exact 0) (polyEval (DensePolynomial.constant 1) (orb 0)) :=
      (h1Pos.replaceSecond hQ0.symm).2.val
    exact ⟨hPos0, (polyEval_denseX (orb 0) (orbReal 0)).trans
      ((mul_exact_one (orb 0)).symm.trans (coherentMul_respects _ _ _ _ (NamedEquivalent.refl _) hQ0.symm))⟩
  | n + 1, hSteps => by
    have ⟨hQnPos, hPnEq⟩ := f.iteratePair_coherent orb orbReal n (fun k hk => hSteps k (Nat.lt_succ_of_lt hk))
    let ⟨hDenPos, hNextEq⟩ := hSteps n (Nat.lt_succ_self n)
    have hNumSub := polyEval_homogSubst f.num f.degBound (f.iteratePair n).1 (f.iteratePair n).2
      f.num_length_le (orbReal 0) (orbReal n) hPnEq
    have hDenSub := polyEval_homogSubst f.den f.degBound (f.iteratePair n).1 (f.iteratePair n).2
      f.den_length_le (orbReal 0) (orbReal n) hPnEq
    have hPowPos : Strict (Coherence.exact 0) (polyEval (power (f.iteratePair n).2 f.degBound) (orb 0)) :=
      ((strict_pos_pow hQnPos (polyEval_real _ (orbReal 0)) f.degBound).replaceSecond
        (polyEval_power (f.iteratePair n).2 (orb 0) (orbReal 0) f.degBound).symm).2.val
    have hDenNextPos : Strict (Coherence.exact 0) (polyEval (f.iteratePair (n + 1)).2 (orb 0)) :=
      ((strict_pos_mul_pos hDenPos hPowPos (polyEval_real f.den (orbReal n))
        (polyEval_real _ (orbReal 0))).replaceSecond hDenSub.symm).2.val
    have hStepMul : NamedEquivalent (polyEval f.num (orb n)).name
        ((orb (n + 1)).mul (polyEval f.den (orb n))).name :=
      (f.eval_mul_den (orb n) hDenPos).symm.trans
        (coherentMul_respects _ _ _ _ hNextEq.symm (NamedEquivalent.refl _))
    have hNumEq : NamedEquivalent (polyEval (f.iteratePair (n + 1)).1 (orb 0)).name
        ((orb (n + 1)).mul (polyEval (f.iteratePair (n + 1)).2 (orb 0))).name :=
      hNumSub.trans
        ((coherentMul_respects _ _ _ _ hStepMul (NamedEquivalent.refl _)).trans
          ((coherentMul_assoc (orb (n + 1))
            (polyEval f.den (orb n)) (polyEval (power (f.iteratePair n).2 f.degBound) (orb 0))).trans
            (coherentMul_respects _ _ _ _ (NamedEquivalent.refl _) hDenSub.symm)))
    exact ⟨hDenNextPos, hNumEq⟩

/-- Return numerator identity: when `P_n(x) ≃ y · Q_n(x)`,
`R_n(x) ≃ (y - x) · Q_n(x)`, so `R_n(x) ≃ 0 ⟺ y ≃ x`! -/
def returnNumerator_coherent_eq (f : Map) (n : Nat) {x y : CoherentNamed}
    (xReal : NamedEquivalent x.name x.conj.name)
    (yReal : NamedEquivalent y.name y.conj.name)
    (hPnEq : NamedEquivalent (polyEval (f.iteratePair n).1 x).name
      (y.mul (polyEval (f.iteratePair n).2 x)).name) :
    NamedEquivalent (polyEval (f.returnNumerator n) x).name
      ((y.sub x).mul (polyEval (f.iteratePair n).2 x)).name := by
  let qn := (f.iteratePair n).2
  have hSub := polyEval_sub (f.iteratePair n).1 (denseX * qn) x xReal
  have hXQn : NamedEquivalent (polyEval (denseX * qn) x).name (x.mul (polyEval qn x)).name :=
    (polyEval_mul denseX qn x xReal).trans
      (coherentMul_respects _ _ _ _ (polyEval_denseX x xReal) (NamedEquivalent.refl _))
  have hStep : NamedEquivalent (polyEval (f.returnNumerator n) x).name
      ((y.mul (polyEval qn x)).sub (x.mul (polyEval qn x))).name :=
    hSub.trans (subtraction_respects _ _ _ _ hPnEq hXQn).equivalent
  let sy := RealProjection.source y
  let sx := RealProjection.source x
  let sq := RealProjection.source (polyEval qn x)
  have eqY := RealProjection.equivalent y yReal
  have eqX := RealProjection.equivalent x xReal
  have eqQ := RealProjection.equivalent (polyEval qn x) (polyEval_real qn xReal)
  have hL := sub_agrees (y.mul (polyEval qn x)) (x.mul (polyEval qn x))
    (sy.mul sq) (sx.mul sq) (CoherentEvaluation.mul_agrees _ _ _ _ eqY eqQ)
    (CoherentEvaluation.mul_agrees _ _ _ _ eqX eqQ)
  have hR := CoherentEvaluation.mul_agrees (y.sub x) (polyEval qn x) (sy.sub sx) sq
    (sub_agrees _ _ _ _ eqY eqX) eqQ
  have hS : ∀ k, ((sy.mul sq).sub (sx.mul sq)).sample k = ((sy.sub sx).mul sq).sample k := fun k => by
    rw [GeometricApproximation.sub_sample, GeometricApproximation.mul_sample,
        GeometricApproximation.mul_sample, GeometricApproximation.mul_sample,
        GeometricApproximation.sub_sample]
    ring1
  exact hStep.trans (hL.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans hR.symm))

/-- From `R_n(x) ≃ 0` and `0 < Q_n(x)` and `P_n(x) ≃ y · Q_n(x)`, deduce `y ≃ x`! -/
def eq_of_returnNumerator_zero (f : Map) (n : Nat) {x y : CoherentNamed}
    (xReal : NamedEquivalent x.name x.conj.name)
    (yReal : NamedEquivalent y.name y.conj.name)
    (hQnPos : Strict (Coherence.exact 0) (polyEval (f.iteratePair n).2 x))
    (hPnEq : NamedEquivalent (polyEval (f.iteratePair n).1 x).name
      (y.mul (polyEval (f.iteratePair n).2 x)).name)
    (hRnZero : NamedEquivalent (polyEval (f.returnNumerator n) x).name (Coherence.exact 0).name) :
    NamedEquivalent y.name x.name := by
  let qn := polyEval (f.iteratePair n).2 x
  have hSubMul : NamedEquivalent ((y.sub x).mul qn).name (Coherence.exact 0).name :=
    (f.returnNumerator_coherent_eq n xReal yReal hPnEq).symm.trans hRnZero
  have hZeroMul : NamedEquivalent ((Coherence.exact 0).mul qn).name (Coherence.exact 0).name := by
    let sq := RealProjection.source qn
    have hAg := CoherentEvaluation.mul_agrees (Coherence.exact 0) qn (GeometricApproximation.exact 0) sq
      (CoherentEvaluation.exact_agrees 0) (RealProjection.equivalent qn (polyEval_real _ xReal))
    have hS : ∀ k, ((GeometricApproximation.exact 0).mul sq).sample k =
        (GeometricApproximation.exact 0).sample k := fun k => by
      rw [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample, zero_mul]
    exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
      (CoherentEvaluation.exact_agrees 0).symm)
  have hSubZero : NamedEquivalent (y.sub x).name (Coherence.exact 0).name :=
    equiv_of_mul_equiv_pos hQnPos (hSubMul.trans hZeroMul.symm)
  let sy := RealProjection.source y
  let sx := RealProjection.source x
  have eqY := RealProjection.equivalent y yReal
  have eqX := RealProjection.equivalent x xReal
  have hAddSub : NamedEquivalent ((y.sub x).add x).name y.name := by
    have hAg := CoherentEvaluation.add_agrees (y.sub x) x (sy.sub sx) sx
      (sub_agrees y x sy sx eqY eqX) eqX
    have hS : ∀ k, ((sy.sub sx).add sx).sample k = sy.sample k := fun k => by
      rw [GeometricApproximation.add_sample, GeometricApproximation.sub_sample]; ring1
    exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans eqY.symm)
  have hZeroAdd : NamedEquivalent ((Coherence.exact 0).add x).name x.name := by
    have hAg := CoherentEvaluation.add_agrees (Coherence.exact 0) x (GeometricApproximation.exact 0) sx
      (CoherentEvaluation.exact_agrees 0) eqX
    have hS : ∀ k, ((GeometricApproximation.exact 0).add sx).sample k = sx.sample k := fun k => by
      rw [GeometricApproximation.add_sample, GeometricApproximation.exact_sample, zero_add]
    exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans eqX.symm)
  exact hAddSub.symm.trans ((coherentAdd_respects _ _ _ _ hSubZero (NamedEquivalent.refl _)).trans hZeroAdd)

end Map

end Purelib.Dynamics.Interval.RationalMap
end
