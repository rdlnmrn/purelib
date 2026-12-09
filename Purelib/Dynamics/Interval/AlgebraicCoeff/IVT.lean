module

import Purelib.Data.CCL.Name.RealBracket.Bisection
public import Purelib.Data.CCL.Name.RealBracket

public import Purelib.Dynamics.Interval.AlgebraicCoeff.QuadField
import Purelib.Dynamics.Interval.RationalMap.IVT
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Conjugation
import Purelib.Approximation.Gaussian.Geometric.Coordinates
import Purelib.Data.Rat.Bounds.AccuracyRadius
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Between
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Interval
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
import Purelib.Approximation.Gaussian.Name.Coherent.RealProjection
import Purelib.Approximation.Gaussian.Provenance.Rational.Basic
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.List.Map
import Purelib.Data.List.Nodup
import Purelib.Data.List.Range.Basic
import Purelib.Data.List.Range.Nodup
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Basic
import Purelib.Polynomial.Approximation.CoherentEvaluation
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.RootBound
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
import Purelib.Polynomial.Dense.Rational.Map.Gaussian
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Approximation.Gaussian.Provenance.Algebraic.RealComparisonOrder

/-!
# Constructive IVT and Galois-norm non-vanishing for quadratic-field polynomials

Proves the constructive real intermediate value theorem for polynomials `F ∈ ℚ(√d)[X]`
against algebraic real targets via pure-rational bisection, Lipschitz separation of
preimages from distinct images, and finite non-vanishing of `QuadPoly.gaussNormPoly`.
-/

public section
namespace Purelib.Dynamics.Interval.AlgebraicCoeff

open Purelib.Data
open Purelib.Data.Nat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Coordinates
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.Rat
open Purelib.Data.Rat.Bounds.AccuracyRadius
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Order.Field
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
open Purelib.Polynomial.Dense.Rational.Map.Gaussian (gaussianPolynomial eval_gaussianPolynomial)
open Purelib.Polynomial.Approximation
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent Equivalent)
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (Strict)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence (coherentMul_respects)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Approximation.Gaussian.Provenance.Rational.Basic (RationalSidecar)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_antitone
  quarterRadius_eq_mul_pow quarterRadius_nonneg)
open Purelib.Dynamics.Interval.RationalMap (weakTrans strict_not_equiv weak_not_strict_rev
  strict_of_weak_strict strict_of_strict_weak strict_replace_both enclosingSpan residualOfZero)

/-! ### Local order and arithmetic utilities -/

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

private theorem re_sq_le_normSq (z : Canonical) : z.re ^ 2 ≤ normSq z := by
  change z.re ^ 2 ≤ z.re ^ 2 + z.im ^ 2
  have h := add_le_add_direct (le_refl (z.re ^ 2)) (sq_nonneg_direct z.im)
  have e : z.re ^ 2 + 0 = z.re ^ 2 := by ring1
  rwa [e] at h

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

private def exactReal (q : Rational) :
    NamedEquivalent (Coherence.exact (realPoint q)).name (Coherence.exact (realPoint q)).conj.name := by
  have hEq := CoherentNamed.conj_exact (realPoint q)
  have hConj : (realPoint q).conj = realPoint q := by
    apply Gaussian.Basic.ext
    · rfl
    · change -(0 : Rational) = 0; decide
  rw [hConj] at hEq
  exact hEq.symm

private theorem normSq_pos_of_ne_zero {z : Canonical} (hz : z ≠ 0) : 0 < normSq z := by
  cases hZ : decide (normSq z = 0) with
  | true =>
    have hN0 : normSq z = 0 := of_decide_eq_true hZ
    have hRe0 : z.re ^ 2 = 0 := le_antisymm (hN0 ▸ re_sq_le_normSq z) (sq_nonneg_direct z.re)
    have hImSqLe : z.im ^ 2 ≤ normSq z := by
      change z.im ^ 2 ≤ z.re ^ 2 + z.im ^ 2
      have h1 := add_le_add_direct (sq_nonneg_direct z.re) (le_refl (z.im ^ 2))
      have e : (0 : Rational) + z.im ^ 2 = z.im ^ 2 := by ring1
      rwa [e] at h1
    have hIm0 : z.im ^ 2 = 0 := le_antisymm (hN0 ▸ hImSqLe) (sq_nonneg_direct z.im)
    have sqZ : ∀ q : Rational, q ^ 2 = 0 → q = 0 := fun q hq => by
      cases hQ : decide (q = 0) with
      | true => exact of_decide_eq_true hQ
      | false =>
        have hNe := of_decide_eq_false hQ
        have e : q * q = q ^ 2 := by ring1
        exact False.elim (Fraction.Field.mul_ne_zero_direct hNe hNe (e.trans hq))
    exact False.elim (hz (Gaussian.Basic.ext (sqZ z.re hRe0) (sqZ z.im hIm0)))
  | false =>
    exact lt_of_le_of_ne (add_nonneg_rat (sq_nonneg_direct z.re) (sq_nonneg_direct z.im))
      (fun h0 => of_decide_eq_false hZ h0.symm)

private def strict_replace_approx {a b : CoherentNamed} (ga gb : GeometricApproximation)
    (lt : Strict a b)
    (ea : NamedEquivalent a.name ga.toApproximation.toNamed)
    (eb : NamedEquivalent b.name gb.toApproximation.toNamed) :
    Strict (CoherentNamed.ofApproximation ga.toApproximation)
      (CoherentNamed.ofApproximation gb.toApproximation) :=
  ((lt.replaceFirst (target := CoherentNamed.ofApproximation ga.toApproximation) ea).2.val.replaceSecond
    (target := CoherentNamed.ofApproximation gb.toApproximation) eb).2.val

private def evalCoherent_ofRat (spec : QuadSpec) (F : QuadPoly) (q : Rational) :
    NamedEquivalent (F.evalCoherent spec.sqrtD (Coherence.exact (realPoint q))).name
      ((F.evalQuad spec.d (QuadRat.ofRat q)).toCoherent spec.sqrtD).name :=
  (F.evalCoherent_congr spec (QuadRat.toCoherent_ofRat spec q).symm).trans
    (F.evalCoherent_evalQuad spec (QuadRat.ofRat q))

/-- Evaluate `F.evalCoherent spec.sqrtD x` via `RealProjection` streams. -/
private theorem quadEvalStream_sample (spec : QuadSpec) (F : QuadPoly)
    (sx : GeometricApproximation) (hSxIm : ∀ k, (sx.sample k).im = 0) (k : Nat) :
    let sd := RealProjection.source spec.sqrtD
    let eFa := Evaluation.evaluate (gaussianPolynomial F.realPart) sx
    let eFb := Evaluation.evaluate (gaussianPolynomial F.sqrtPart) sx
    ((eFa.add (sd.mul eFb)).sample k).re =
      F.realPart.eval (sx.sample k).re + (sd.sample k).re * F.sqrtPart.eval (sx.sample k).re ∧
    ((eFa.add (sd.mul eFb)).sample k).im = 0 := by
  dsimp only
  let sd := RealProjection.source spec.sqrtD
  let eFa := Evaluation.evaluate (gaussianPolynomial F.realPart) sx
  let eFb := Evaluation.evaluate (gaussianPolynomial F.sqrtPart) sx
  have hSx : sx.sample k = realPoint (sx.sample k).re := by
    apply Gaussian.Basic.ext
    · rfl
    · exact hSxIm k
  have hSdIm : (sd.sample k).im = 0 := RealProjection.source_sample_im spec.sqrtD k
  have hFa : eFa.sample k = realPoint (F.realPart.eval (sx.sample k).re) := by
    change (gaussianPolynomial F.realPart).eval (sx.sample k) = _
    rw [hSx]; exact eval_gaussianPolynomial F.realPart (sx.sample k).re
  have hFb : eFb.sample k = realPoint (F.sqrtPart.eval (sx.sample k).re) := by
    change (gaussianPolynomial F.sqrtPart).eval (sx.sample k) = _
    rw [hSx]; exact eval_gaussianPolynomial F.sqrtPart (sx.sample k).re
  change ((eFa.add (sd.mul eFb)).sample k).re = _ ∧ ((eFa.add (sd.mul eFb)).sample k).im = 0
  rw [GeometricApproximation.add_sample, GeometricApproximation.mul_sample, hFa, hFb]
  constructor
  · change F.realPart.eval (sx.sample k).re +
        ((sd.sample k).re * F.sqrtPart.eval (sx.sample k).re - (sd.sample k).im * 0) = _
    rw [hSdIm]; ring1
  · change (0 : Rational) +
        ((sd.sample k).re * 0 + (sd.sample k).im * F.sqrtPart.eval (sx.sample k).re) = 0
    rw [hSdIm]; ring1

private def quadEvalStream_agrees (spec : QuadSpec) (F : QuadPoly) {x : CoherentNamed}
    (sx : GeometricApproximation) (eqX : NamedEquivalent x.name sx.toApproximation.toNamed) :
    let sd := RealProjection.source spec.sqrtD
    let eFa := Evaluation.evaluate (gaussianPolynomial F.realPart) sx
    let eFb := Evaluation.evaluate (gaussianPolynomial F.sqrtPart) sx
    NamedEquivalent (F.evalCoherent spec.sqrtD x).name (eFa.add (sd.mul eFb)).toApproximation.toNamed := by
  let sd := RealProjection.source spec.sqrtD
  let eFa := Evaluation.evaluate (gaussianPolynomial F.realPart) sx
  let eFb := Evaluation.evaluate (gaussianPolynomial F.sqrtPart) sx
  have hParts := F.evalCoherent_eq_parts spec x
  have hAg := CoherentEvaluation.add_agrees _ _ eFa (sd.mul eFb)
    (CoherentEvaluation.evaluate_agrees (gaussianPolynomial F.realPart) x sx eqX)
    (CoherentEvaluation.mul_agrees spec.sqrtD _ sd eFb
      (RealProjection.equivalent spec.sqrtD spec.sqrtDReal)
      (CoherentEvaluation.evaluate_agrees (gaussianPolynomial F.sqrtPart) x sx eqX))
  exact hParts.trans hAg

/-! ### Constructive bisection IVT for `QuadPoly` -/

open Purelib.Data.CCL.Name.RealBracket

/-- The coherent evaluation at a rational bisection sample. -/
private abbrev pointValue (spec : QuadSpec) (F : QuadPoly) (x : Rational) : CoherentNamed :=
  (F.evalQuad spec.d (QuadRat.ofRat x)).toCoherent spec.sqrtD

/-- Opposite strict signs of `F(span.lower)` and `F(span.upper)` relative to `t`. -/
private abbrev QuadSignPair (spec : QuadSpec) (F : QuadPoly) (t : CoherentNamed) (span : Bounds) : Type :=
  Bisection.Signs (pointValue spec F) t span

/-- The original finite evaluation at each input sample with the same-index square-root coefficient. -/
private def sampledEval (spec : QuadSpec) (F : QuadPoly) (src : GeometricApproximation) : GeometricApproximation :=
  (Evaluation.evaluate (gaussianPolynomial F.realPart) src).add ((RealProjection.source spec.sqrtD).mul
    (Evaluation.evaluate (gaussianPolynomial F.sqrtPart) src))

/-- The coefficient process supplies its squared bound directly to the two polynomial Lipschitz estimates. -/
private def sensitivity (spec : QuadSpec) (F : QuadPoly) (span : Bounds) : Rational :=
  2 * (denseEvalSqLipschitzBound F.realPart span +
    (RealProjection.source spec.sqrtD).centerBound * denseEvalSqLipschitzBound F.sqrtPart span)

private theorem sensitivity_nonneg (spec : QuadSpec) (F : QuadPoly) (span : Bounds) :
    0 ≤ sensitivity spec F span :=
  mul_nonneg_direct (by decide) (add_nonneg_rat (denseHornerSqBounds_nonneg F.realPart span).2
    (mul_nonneg_direct (RealProjection.source spec.sqrtD).centerBound_nonneg
      (denseHornerSqBounds_nonneg F.sqrtPart span).2))

/-- A nearby rational input preserves the sampled quadratic evaluation to half the original sign gap. -/
private theorem sampledEval_close (spec : QuadSpec) (F : QuadPoly) (w : CoherentNamed) {gap : Rational}
    (positive : 0 < gap) (i : Nat) (q : Rational)
    (near : (((RealProjection.source w).sample i).re - q) ^ 2 ≤
      (sensitivityRadius
        (sensitivity spec F (RealProjection.source w).paddedRealInterval) (gap / 2)) ^ 2) :
    (((sampledEval spec F (RealProjection.source w)).sample i).re -
      ((sampledEval spec F (GeometricApproximation.exact (realPoint q))).sample i).re) ^ 2 ≤ (gap / 2) ^ 2 := by
  let sw := RealProjection.source w
  let sd := RealProjection.source spec.sqrtD
  have factor := sensitivity_nonneg spec F sw.paddedRealInterval
  have halfPos := div_pos_direct positive (by decide : (0 : Rational) < 2)
  have radiusPos := sensitivityRadius_pos factor halfPos
  have inside := sw.paddedRealInterval_contains i (near.trans (pow_le_pow_direct radiusPos.le (Basic.min_le_left ..) 2))
  have lip := eval_add_scaled_sub_sq_le F.realPart F.sqrtPart sw.paddedRealInterval inside.1 inside.2
    ((re_sq_le_normSq (sd.sample i)).trans (sd.sample_bounded i))
  have atSource := (quadEvalStream_sample spec F sw (RealProjection.source_sample_im w) i).1
  have atPoint := (quadEvalStream_sample spec F (GeometricApproximation.exact (realPoint q)) (fun _ => rfl) i).1
  unfold sampledEval
  rw [atSource, atPoint]
  exact lip.trans ((mul_le_mul_of_nonneg_left_direct near factor).trans
    (sensitivityRadius_paid factor halfPos))

/-- Transfer a sampled endpoint comparison to the evaluation at the nearby rational input. -/
private def belowAt (spec : QuadSpec) (F : QuadPoly) {w t : CoherentNamed}
    (sign : Strict (CoherentNamed.ofApproximation (sampledEval spec F (RealProjection.source w)).toApproximation) t)
    (q : Rational) (floor : Nat) (near : ∀ i, floor ≤ i → (((RealProjection.source w).sample i).re - q) ^ 2 ≤
      (sensitivityRadius
        (sensitivity spec F (RealProjection.source w).paddedRealInterval) (sign.gap / 2)) ^ 2) :
    Strict (pointValue spec F q) t := by
  let input := GeometricApproximation.exact (realPoint q)
  let model := CoherentNamed.ofApproximation (sampledEval spec F input).toApproximation
  have same := (evalCoherent_ofRat spec F q).symm.trans
    (quadEvalStream_agrees spec F input (CoherentEvaluation.exact_agrees _))
  have paid : Strict model t := by
    refine sign.replaceFirstWithin (Nat.max floor sign.firstState) ?_
      (Fraction.Order.Field.half_lt_self sign.positive) ?_
    · rintro _ ⟨i, _, rfl⟩
      exact ⟨i, Nat.zero_le _, rfl⟩
    · rintro _ ⟨i, later, rfl⟩
      refine ⟨_, ⟨i, (Order.le_max_right ..).trans later, rfl⟩, ?_⟩
      have move := (Data.Rat.Bounds.Square.signed_bounds_of_sq_le_sq (div_pos_direct sign.positive (by decide)).le
        (sampledEval_close spec F w sign.positive i q (near i ((Order.le_max_left ..).trans later)))).1
      let a := ((sampledEval spec F input).sample i).re
      let b := ((sampledEval spec F (RealProjection.source w)).sample i).re
      exact (by ring1 : a - b = -(b - a)).trans_le ((neg_le_neg_direct move).trans_eq (neg_neg _))
  exact (paid.replaceFirst same.symm).2.val

/-- Transfer the opposite sampled comparison while keeping the original target state. -/
private def aboveAt (spec : QuadSpec) (F : QuadPoly) {w t : CoherentNamed}
    (sign : Strict t (CoherentNamed.ofApproximation (sampledEval spec F (RealProjection.source w)).toApproximation))
    (q : Rational) (floor : Nat) (near : ∀ i, floor ≤ i → (((RealProjection.source w).sample i).re - q) ^ 2 ≤
      (sensitivityRadius
        (sensitivity spec F (RealProjection.source w).paddedRealInterval) (sign.gap / 2)) ^ 2) :
    Strict t (pointValue spec F q) := by
  let input := GeometricApproximation.exact (realPoint q)
  let model := CoherentNamed.ofApproximation (sampledEval spec F input).toApproximation
  have same := (evalCoherent_ofRat spec F q).symm.trans
    (quadEvalStream_agrees spec F input (CoherentEvaluation.exact_agrees _))
  have paid : Strict t model := by
    refine sign.replaceSecondWithin (Nat.max floor sign.secondState) ?_
      (Fraction.Order.Field.half_lt_self sign.positive) ?_
    · rintro _ ⟨i, _, rfl⟩
      exact ⟨i, Nat.zero_le _, rfl⟩
    · rintro _ ⟨i, later, rfl⟩
      exact ⟨_, ⟨i, (Order.le_max_right ..).trans later, rfl⟩,
        (Data.Rat.Bounds.Square.signed_bounds_of_sq_le_sq (div_pos_direct sign.positive (by decide)).le
          (sampledEval_close spec F w sign.positive i q (near i ((Order.le_max_left ..).trans later)))).2⟩
  exact (paid.replaceSecond same.symm).2.val

/-- Shrink the open interval by two paid CCL observations, preserving both strict quadratic evaluation signs. -/
private def shrinkQuadBracket (spec : QuadSpec) (F : QuadPoly) {u v t : CoherentNamed}
    (uReal : NamedEquivalent u.name u.conj.name) (vReal : NamedEquivalent v.name v.conj.name)
    (uv : Strict u v)
    (signs : (Strict (F.evalCoherent spec.sqrtD u) t × Strict t (F.evalCoherent spec.sqrtD v)) ⊕
      (Strict t (F.evalCoherent spec.sqrtD u) × Strict (F.evalCoherent spec.sqrtD v) t)) :
    Σ (s : Bounds), Strict u (Coherence.exact (realPoint s.lower)) ×
      Strict (Coherence.exact (realPoint s.upper)) v × QuadSignPair spec F t s := by
  let su := RealProjection.source u
  let sv := RealProjection.source v
  let eu := RealProjection.equivalent u uReal
  let ev := RealProjection.equivalent v vReal
  let order := strict_replace_approx su sv uv eu ev
  let U := CoherentNamed.ofApproximation (sampledEval spec F su).toApproximation
  let V := CoherentNamed.ofApproximation (sampledEval spec F sv).toApproximation
  have lowModel := quadEvalStream_agrees spec F su eu
  have highModel := quadEvalStream_agrees spec F sv ev
  let radiusPos (s : GeometricApproximation) {g : Rational} (positive : 0 < g) :
      0 < sensitivityRadius (sensitivity spec F s.paddedRealInterval) (g / 2) :=
    sensitivityRadius_pos (sensitivity_nonneg spec F s.paddedRealInterval)
      (div_pos_direct positive (by decide : (0 : Rational) < 2))
  let finish {l r : Rational} (inside : Strict.InteriorBracket
      (CoherentNamed.ofApproximation su.toApproximation) (CoherentNamed.ofApproximation sv.toApproximation) l r)
      (paid : QuadSignPair spec F t inside.span) :=
    Sigma.mk (β := fun s : Bounds => Strict u (Coherence.exact (realPoint s.lower)) ×
      Strict (Coherence.exact (realPoint s.upper)) v × QuadSignPair spec F t s) inside.span
      ((inside.left.replaceFirst eu.symm).2.val, (inside.right.replaceSecond ev.symm).2.val, paid)
  match signs with
  | .inl ⟨low, high⟩ =>
    let a := (low.replaceFirst (target := U) lowModel).2.val
    let b := (high.replaceSecond (target := V) highModel).2.val
    let inside := order.interiorBracket (radiusPos su a.positive) (radiusPos sv b.positive)
    exact finish inside (.inl ⟨belowAt spec F (w := u) a _ inside.left.firstState
      (fun i hi => inside.lower_close ⟨i, hi, rfl⟩), aboveAt spec F (w := v) b _ inside.right.secondState
      (fun i hi => inside.upper_close ⟨i, hi, rfl⟩)⟩)
  | .inr ⟨low, high⟩ =>
    let a := (low.replaceSecond (target := U) lowModel).2.val
    let b := (high.replaceFirst (target := V) highModel).2.val
    let inside := order.interiorBracket (radiusPos su a.positive) (radiusPos sv b.positive)
    exact finish inside (.inr ⟨aboveAt spec F (w := u) a _ inside.left.firstState
      (fun i hi => inside.lower_close ⟨i, hi, rfl⟩), belowAt spec F (w := v) b _ inside.right.secondState
      (fun i hi => inside.upper_close ⟨i, hi, rfl⟩)⟩)

/-- Compare the original midpoint evaluation with the algebraic target, retaining equality or strict order. -/
private def comparePoint (spec : QuadSpec) (F : QuadPoly) {t : CoherentNamed} (tOwner : Sidecar t)
    (tReal : NamedEquivalent t.name t.conj.name) : Bisection.Comparison (pointValue spec F) t := fun x =>
  let midVal := F.evalQuad spec.d (QuadRat.ofRat x)
  (Sidecar.compareOrder (midVal.toSidecar spec.sqrtDOwner) tOwner (midVal.toCoherent_real spec) tReal).order

/-- Prove `F.evalCoherent spec.sqrtD r ≃ t` for the bisection limit `r`. -/
private def quadBisectImageEq (spec : QuadSpec) (F : QuadPoly) {t : CoherentNamed}
    (tOwner : Sidecar t) (tReal : NamedEquivalent t.name t.conj.name) (span : Bounds)
    (innerSigns : QuadSignPair spec F t span) :
    let r := ((Bisection.start innerSigns).tower (comparePoint spec F tOwner tReal)).channel
    NamedEquivalent (F.evalCoherent spec.sqrtD r).name t.name := by
  intro r
  let seq := (Bisection.start innerSigns).advance (comparePoint spec F tOwner tReal)
  let bracket := (Bisection.start innerSigns).tower (comparePoint spec F tOwner tReal)
  let src := bracket.source
  let sd := RealProjection.source spec.sqrtD
  let st := RealProjection.source t
  have eqT := RealProjection.equivalent t tReal
  let eFa := Evaluation.evaluate (gaussianPolynomial F.realPart) src
  let eFb := Evaluation.evaluate (gaussianPolynomial F.sqrtPart) src
  let eF := eFa.add (sd.mul eFb)
  have eqFR : NamedEquivalent (F.evalCoherent spec.sqrtD r).name eF.toApproximation.toNamed :=
    quadEvalStream_agrees spec F src (NamedEquivalent.refl _)
  let L := sensitivity spec F span
  have LNonneg := sensitivity_nonneg spec F span
  have hSampleDiff : ∀ m : Nat,
      normSq (eF.sample m - st.sample m) =
        (F.realPart.eval (seq m).point + (sd.sample m).re * F.sqrtPart.eval (seq m).point -
          (st.sample m).re) ^ 2 := fun m => by
    have hEF := quadEvalStream_sample spec F src (fun _ => rfl) m
    have hTIm : (st.sample m).im = 0 := RealProjection.source_sample_im t m
    change ((eF.sample m).re - (st.sample m).re) ^ 2 + ((eF.sample m).im - (st.sample m).im) ^ 2 = _
    rw [hEF.1, hEF.2, hTIm]
    change (F.realPart.eval (seq m).point + (sd.sample m).re * F.sqrtPart.eval (seq m).point -
        (st.sample m).re) ^ 2 + ((0 : Rational) - 0) ^ 2 = _
    ring1
  have hEquiv : Equivalent eF.toApproximation st.toApproximation :=
    Sequence.Equivalence.equivalent_of_cofinal_samples _ _ fun start target positive => by
      let paid := bracket.stageForSquaredWidth L LNonneg start target positive
      let k0 := paid.val
      have close : ∃ m, k0 ≤ m ∧ normSq (eF.sample m - st.sample m) ≤ target := by
        cases hSeq : seq k0 with
        | hit q hc hit =>
          let sq := GeometricApproximation.exact (realPoint q)
          let eFaQ := Evaluation.evaluate (gaussianPolynomial F.realPart) sq
          let eFbQ := Evaluation.evaluate (gaussianPolynomial F.sqrtPart) sq
          let eFQ := eFaQ.add (sd.mul eFbQ)
          have eqFQ : NamedEquivalent ((F.evalQuad spec.d (QuadRat.ofRat q)).toCoherent spec.sqrtD).name
              eFQ.toApproximation.toNamed :=
            (evalCoherent_ofRat spec F q).symm.trans
              (quadEvalStream_agrees spec F sq (CoherentEvaluation.exact_agrees _))
          let eqHit : Equivalent eFQ.toApproximation st.toApproximation :=
            Equivalent.trans (Equivalent.toNamed_sampling _).symm
              (Equivalent.trans (eqFQ.symm.trans (hit.trans eqT)) (Equivalent.toNamed_sampling _))
          let cmp := eqHit.compare k0 k0 target positive
          let m := Nat.max cmp.leftIndex cmp.rightIndex
          have hMGe : k0 ≤ m := Nat.le_trans cmp.left_ge (Order.le_max_left _ _)
          have hSeqM := (Bisection.start innerSigns).point_of_hit (comparePoint spec F tOwner tReal) hSeq hMGe
          refine ⟨m, hMGe, ?_⟩
          have hClose := cmp.close (Order.le_max_left cmp.leftIndex cmp.rightIndex)
            (Order.le_max_right cmp.leftIndex cmp.rightIndex)
          have hEqSample : eF.sample m = eFQ.sample m := by
            have h1 := quadEvalStream_sample spec F src (fun _ => rfl) m
            have h2 := quadEvalStream_sample spec F sq (fun _ => rfl) m
            apply Gaussian.Basic.ext
            · rw [h1.1, h2.1]
              change F.realPart.eval (seq m).point + (sd.sample m).re * F.sqrtPart.eval (seq m).point =
                F.realPart.eval q + (sd.sample m).re * F.sqrtPart.eval q
              rw [hSeqM]
            · rw [h1.2, h2.2]
          rw [hEqSample]; exact hClose.le
        | bracket s sub sSigns =>
          let evalAt (q : Rational) :=
            (Evaluation.evaluate (gaussianPolynomial F.realPart) (GeometricApproximation.exact (realPoint q))).add
              (sd.mul (Evaluation.evaluate (gaussianPolynomial F.sqrtPart)
                (GeometricApproximation.exact (realPoint q))))
          have eqAt : ∀ q : Rational,
              NamedEquivalent ((F.evalQuad spec.d (QuadRat.ofRat q)).toCoherent spec.sqrtD).name
                (evalAt q).toApproximation.toNamed := fun q =>
            (evalCoherent_ofRat spec F q).symm.trans
              (quadEvalStream_agrees spec F (GeometricApproximation.exact (realPoint q))
                (CoherentEvaluation.exact_agrees _))
          obtain ⟨floor, after⟩ := Strict.IntervalSampler.betweenSampleFloor
            (evalAt s.lower).toApproximation st.toApproximation (evalAt s.upper).toApproximation
            (eqAt s.lower) eqT (eqAt s.upper) sSigns
          let m := Nat.max k0 floor
          have hmGe : k0 ≤ m := Order.le_max_left ..
          have later : floor ≤ m := Order.le_max_right ..
          have between := after later later later
          change ((evalAt s.lower).sample m).re < (st.sample m).re ∧ (st.sample m).re < ((evalAt s.upper).sample m).re ∨
            ((evalAt s.upper).sample m).re < (st.sample m).re ∧ (st.sample m).re < ((evalAt s.lower).sample m).re
            at between
          have endpoint (q : Rational) : ((evalAt q).sample m).re =
              F.realPart.eval q + (sd.sample m).re * F.sqrtPart.eval q :=
            (quadEvalStream_sample spec F (GeometricApproximation.exact (realPoint q)) (fun _ => rfl) m).1
          rw [endpoint, endpoint] at between
          have signs := between.imp
            (fun h => And.intro (Fraction.Order.Boundary.sub_nonpositive_iff.mpr h.1.le) (sub_nonneg_direct h.2.le))
            (fun h => And.intro (Fraction.Order.Boundary.sub_nonpositive_iff.mpr h.1.le) (sub_nonneg_direct h.2.le))
          refine ⟨m, hmGe, ?_⟩
          rw [hSampleDiff m]
          have hInS : s.Contains (seq m).point := by
            have inside := bracket.sample_inside hmGe
            change (seq k0).enclosure.Contains (seq m).point at inside
            rwa [hSeq] at inside
          let g (x : Rational) := F.realPart.eval x + (sd.sample m).re * F.sqrtPart.eval x - (st.sample m).re
          have residual := Data.Rat.Interval.residual_sq_le_of_endpoint_signs s g hInS LNonneg (by
            intro y hy
            have lip := eval_add_scaled_sub_sq_le F.realPart F.sqrtPart span ⟨sub.1.trans hy.1, hy.2.trans sub.2⟩
              ⟨sub.1.trans hInS.1, hInS.2.trans sub.2⟩ ((re_sq_le_normSq _).trans (sd.sample_bounded m))
            exact (by dsimp only [g]; ring1 : (g y - g (seq m).point) ^ 2 =
              ((F.realPart.eval y + (sd.sample m).re * F.sqrtPart.eval y) -
               (F.realPart.eval (seq m).point + (sd.sample m).re * F.sqrtPart.eval (seq m).point)) ^ 2).trans_le lip)
            signs
          have width := paid.property.2
          change L * (seq k0).enclosure.width ^ 2 < target at width
          rw [hSeq] at width
          exact residual.trans width.le
      obtain ⟨m, later, residual⟩ := close
      exact ⟨m, m, paid.property.1.trans later, paid.property.1.trans later, residual⟩
  exact eqFR.trans (hEquiv.toNamed.trans eqT.symm)

/-- Certified output of constructive IVT `F(root) ≃ t` on `(u, v)` for `F ∈ ℚ(√d)[X]`. -/
structure QuadPreimageResult (spec : QuadSpec) (F : QuadPoly) (u v t : CoherentNamed) : Type 2 where
  /-- Constructed operationally real preimage channel strictly inside `(u, v)`. -/
  root : CoherentNamed
  /-- Operational realness of `root`. -/
  rootReal : NamedEquivalent root.name root.conj.name
  /-- Strict lower containment `u < root`. -/
  leftStrict : Strict u root
  /-- Strict upper containment `root < v`. -/
  rightStrict : Strict root v
  /-- Exact preimage equation `F(root) ≃ t`. -/
  imageEq : NamedEquivalent (F.evalCoherent spec.sqrtD root).name t.name

constructive_injectivity QuadPreimageResult

/-- Construct the interior preimage and retain the rational intervals that compute its channel. -/
def quadPreimageOfSignChangeWithBracket (spec : QuadSpec) (F : QuadPoly) {u v t : CoherentNamed}
    (uReal : NamedEquivalent u.name u.conj.name)
    (vReal : NamedEquivalent v.name v.conj.name)
    (tOwner : Sidecar t) (tReal : NamedEquivalent t.name t.conj.name)
    (uv : Strict u v)
    (signs :
      (Strict (F.evalCoherent spec.sqrtD u) t × Strict t (F.evalCoherent spec.sqrtD v)) ⊕
      (Strict t (F.evalCoherent spec.sqrtD u) × Strict (F.evalCoherent spec.sqrtD v) t)) :
    Data.CCL.Name.RealBracket.Realization (QuadPreimageResult spec F u v t) QuadPreimageResult.root := by
  let ⟨span, uLtLo, hiLtV, innerSigns⟩ := shrinkQuadBracket spec F uReal vReal uv signs
  let bracket := (Bisection.start innerSigns).tower (comparePoint spec F tOwner tReal)
  let src := bracket.source
  let r := CoherentNamed.ofApproximation src.toApproximation
  have rReal : NamedEquivalent r.name r.conj.name := bracket.isReal
  have uLtR : Strict u r := bracket.strictLower uLtLo
  have rLtV : Strict r v := bracket.strictUpper hiLtV
  exact ⟨⟨r, rReal, uLtR, rLtV, quadBisectImageEq spec F tOwner tReal span innerSigns⟩, bracket, rfl⟩

/-- Constructive real intermediate value theorem for `F ∈ ℚ(√d)[X]` against an algebraic real target `t`. -/
def quadPreimageOfSignChange (spec : QuadSpec) (F : QuadPoly) {u v t : CoherentNamed}
    (uReal : NamedEquivalent u.name u.conj.name)
    (vReal : NamedEquivalent v.name v.conj.name)
    (tOwner : Sidecar t) (tReal : NamedEquivalent t.name t.conj.name)
    (uv : Strict u v)
    (signs :
      (Strict (F.evalCoherent spec.sqrtD u) t × Strict t (F.evalCoherent spec.sqrtD v)) ⊕
      (Strict t (F.evalCoherent spec.sqrtD u) × Strict (F.evalCoherent spec.sqrtD v) t)) :
    QuadPreimageResult spec F u v t :=
  (quadPreimageOfSignChangeWithBracket spec F uReal vReal tOwner tReal uv signs).result

/-! ### Lipschitz separation from distinct images -/

/-- If two operationally real channels `r, s` have strictly ordered `F`-images
`F(s) < F(r)` or `F(r) < F(s)`, then `r` and `s` are strictly ordered (`r < s ⊕ s < r`). -/
def strictOrOfQuadEvalStrict (spec : QuadSpec) (F : QuadPoly) {r s : CoherentNamed}
    (rReal : NamedEquivalent r.name r.conj.name)
    (sReal : NamedEquivalent s.name s.conj.name)
    (hSep : Strict (F.evalCoherent spec.sqrtD s) (F.evalCoherent spec.sqrtD r) ⊕
            Strict (F.evalCoherent spec.sqrtD r) (F.evalCoherent spec.sqrtD s)) :
    Strict r s ⊕ Strict s r := by
  let sr := RealProjection.source r
  let ss := RealProjection.source s
  let sd := RealProjection.source spec.sqrtD
  have eqR := RealProjection.equivalent r rReal
  have eqS := RealProjection.equivalent s sReal
  let eFR := (Evaluation.evaluate (gaussianPolynomial F.realPart) sr).add
    (sd.mul (Evaluation.evaluate (gaussianPolynomial F.sqrtPart) sr))
  let eFS := (Evaluation.evaluate (gaussianPolynomial F.realPart) ss).add
    (sd.mul (Evaluation.evaluate (gaussianPolynomial F.sqrtPart) ss))
  have eqFR := quadEvalStream_agrees spec F sr eqR
  have eqFS := quadEvalStream_agrees spec F ss eqS
  let ⟨g, gPos, m0, hGapBound⟩ :
      Σ (g : Rational), PLift (0 < g) × (m0 : Nat) ×
        PLift (∀ k, m0 ≤ k →
          g ^ 2 ≤ ((F.realPart.eval (sr.sample k).re + (sd.sample k).re * F.sqrtPart.eval (sr.sample k).re) -
                   (F.realPart.eval (ss.sample k).re + (sd.sample k).re * F.sqrtPart.eval (ss.sample k).re)) ^ 2) := by
    cases hSep with
    | inl hLt =>
      let h1 := strict_replace_approx eFS eFR hLt eqFS eqFR
      let m0 := Nat.max (show Nat from h1.firstState) (show Nat from h1.secondState)
      refine ⟨h1.gap, ⟨h1.positive⟩, m0, ⟨fun k hk => ?_⟩⟩
      have h := h1.gap_le_sample_sub ((Order.le_max_left ..).trans hk) ((Order.le_max_right ..).trans hk)
      change h1.gap ≤ (eFR.sample k).re - (eFS.sample k).re at h
      rw [(quadEvalStream_sample spec F sr (RealProjection.source_sample_im r) k).1,
          (quadEvalStream_sample spec F ss (RealProjection.source_sample_im s) k).1] at h
      exact pow_le_pow_direct h1.positive.le h 2
    | inr hGt =>
      let h1 := strict_replace_approx eFR eFS hGt eqFR eqFS
      let m0 := Nat.max (show Nat from h1.firstState) (show Nat from h1.secondState)
      refine ⟨h1.gap, ⟨h1.positive⟩, m0, ⟨fun k hk => ?_⟩⟩
      have h := h1.gap_le_sample_sub ((Order.le_max_left ..).trans hk) ((Order.le_max_right ..).trans hk)
      change h1.gap ≤ (eFS.sample k).re - (eFR.sample k).re at h
      rw [(quadEvalStream_sample spec F sr (RealProjection.source_sample_im r) k).1,
          (quadEvalStream_sample spec F ss (RealProjection.source_sample_im s) k).1] at h
      have hSq := pow_le_pow_direct h1.positive.le h 2
      have eSym : ((F.realPart.eval (ss.sample k).re + (sd.sample k).re * F.sqrtPart.eval (ss.sample k).re) -
          (F.realPart.eval (sr.sample k).re + (sd.sample k).re * F.sqrtPart.eval (sr.sample k).re)) ^ 2 =
          ((F.realPart.eval (sr.sample k).re + (sd.sample k).re * F.sqrtPart.eval (sr.sample k).re) -
          (F.realPart.eval (ss.sample k).re + (sd.sample k).re * F.sqrtPart.eval (ss.sample k).re)) ^ 2 := by ring1
      rwa [eSym] at hSq
  let R : Rational := sr.centerBound + ss.centerBound + 2
  have RPos : 0 < R :=
    add_pos_of_nonneg_of_pos_direct (add_nonneg_rat sr.centerBound_nonneg ss.centerBound_nonneg) (by decide)
  have hNegR : -R ≤ R := by
    have h := neg_lt_neg_direct RPos
    have e0 : -(0 : Rational) = 0 := by decide
    rw [e0] at h
    exact h.le.trans RPos.le
  let boxSpan : Bounds := ⟨-R, R, hNegR⟩
  have hInBox : ∀ k, boxSpan.Contains (sr.sample k).re ∧ boxSpan.Contains (ss.sample k).re := fun k => by
    have hR1 : sr.centerBound + 1 ≤ R := by
      have h := add_le_add_direct (le_refl (sr.centerBound + 1))
        (add_nonneg_rat ss.centerBound_nonneg (by decide : (0 : Rational) ≤ 1))
      have eL : sr.centerBound + 1 + 0 = sr.centerBound + 1 := by ring1
      have eR : sr.centerBound + 1 + (ss.centerBound + 1) = R := by dsimp only [R]; ring1
      rwa [eL, eR] at h
    have hS1 : ss.centerBound + 1 ≤ R := by
      have h := add_le_add_direct (le_refl (ss.centerBound + 1))
        (add_nonneg_rat sr.centerBound_nonneg (by decide : (0 : Rational) ≤ 1))
      have eL : ss.centerBound + 1 + 0 = ss.centerBound + 1 := by ring1
      have eR : ss.centerBound + 1 + (sr.centerBound + 1) = R := by dsimp only [R]; ring1
      rwa [eL, eR] at h
    have hBR : (sr.sample k).re ^ 2 ≤ sr.centerBound := (re_sq_le_normSq _).trans (sr.sample_bounded k)
    have hBS : (ss.sample k).re ^ 2 ≤ ss.centerBound := (re_sq_le_normSq _).trans (ss.sample_bounded k)
    have hAR := abs_le_sq_add_one (sr.sample k).re
    have hAS := abs_le_sq_add_one (ss.sample k).re
    exact ⟨⟨(neg_le_neg_direct hR1).trans ((neg_le_neg_direct (add_le_add_right_direct hBR 1)).trans hAR.1),
            (hAR.2.trans (add_le_add_right_direct hBR 1)).trans hR1⟩,
           ⟨(neg_le_neg_direct hS1).trans ((neg_le_neg_direct (add_le_add_right_direct hBS 1)).trans hAS.1),
            (hAS.2.trans (add_le_add_right_direct hBS 1)).trans hS1⟩⟩
  let C := sensitivity spec F boxSpan + 1
  have CPos : 0 < C := add_pos_of_nonneg_of_pos_direct (sensitivity_nonneg spec F boxSpan) (by decide)
  let δ : Rational := g / (C + 1)
  have δPos : 0 < δ := div_pos_direct gPos.down (add_pos_of_nonneg_of_pos_direct CPos.le (by decide))
  have δ4Pos : 0 < δ / 4 := div_pos_direct δPos (by decide)
  let kR := sr.toApproximation.refineIndex 0 ((δ / 4) ^ 2) (pow_pos_direct δ4Pos 2)
  let kS := ss.toApproximation.refineIndex 0 ((δ / 4) ^ 2) (pow_pos_direct δ4Pos 2)
  let m : Nat := Nat.max m0 (Nat.max kR kS)
  have hKRLe : kR ≤ m := Nat.le_trans (Order.le_max_left kR kS) (Order.le_max_right m0 _)
  have hKSLe : kS ≤ m := Nat.le_trans (Order.le_max_right kR kS) (Order.le_max_right m0 _)
  have hSepSq : δ ^ 2 ≤ ((sr.sample m).re - (ss.sample m).re) ^ 2 := by
    have hG := hGapBound.down m (Order.le_max_left _ _)
    have ⟨hInR, hInS⟩ := hInBox m
    have hLip := eval_add_scaled_sub_sq_le F.realPart F.sqrtPart boxSpan hInR hInS
      ((re_sq_le_normSq _).trans (sd.sample_bounded m))
    have hCLe : sensitivity spec F boxSpan ≤ C :=
      (add_zero _).symm.trans_le (add_le_add_left_rat (by decide : (0 : Rational) ≤ 1) _)
    have hGe : g ^ 2 ≤ C * ((sr.sample m).re - (ss.sample m).re) ^ 2 :=
      hG.trans (hLip.trans (mul_le_mul_of_nonneg_right_direct hCLe (sq_nonneg_direct _)))
    have hCLt : C ≤ (C + 1) ^ 2 := by
      have h : 0 ≤ C ^ 2 + C + 1 := add_nonneg_rat (add_nonneg_rat (sq_nonneg_direct C) CPos.le) (by decide)
      have e : C ^ 2 + C + 1 = (C + 1) ^ 2 - C := by ring1
      rw [e] at h; exact le_of_sub_nonneg_direct h
    have hGe2 := hGe.trans (mul_le_mul_of_nonneg_right_direct hCLt (sq_nonneg_direct _))
    have hC1Pos : 0 < C + 1 := add_pos_of_nonneg_of_pos_direct CPos.le (by decide)
    have hMul := mul_le_mul_of_nonneg_left_direct hGe2 (sq_nonneg_direct (C + 1)⁻¹)
    have eL : (C + 1)⁻¹ ^ 2 * g ^ 2 = δ ^ 2 := by
      dsimp only [δ]; rw [Fraction.Field.div_eq_mul_inv_direct]; ring1
    have eR : (C + 1)⁻¹ ^ 2 * ((C + 1) ^ 2 * ((sr.sample m).re - (ss.sample m).re) ^ 2) =
        ((sr.sample m).re - (ss.sample m).re) ^ 2 := by
      calc (C + 1)⁻¹ ^ 2 * ((C + 1) ^ 2 * ((sr.sample m).re - (ss.sample m).re) ^ 2)
          = ((C + 1) * (C + 1)⁻¹) ^ 2 * ((sr.sample m).re - (ss.sample m).re) ^ 2 := by ring1
        _ = 1 ^ 2 * ((sr.sample m).re - (ss.sample m).re) ^ 2 := by rw [Fraction.Field.mul_inv_cancel _ hC1Pos.ne']
        _ = ((sr.sample m).re - (ss.sample m).re) ^ 2 := by ring1
    rwa [eL, eR] at hMul
  have hCloseR : ∀ {k : Nat}, m ≤ k →
      -(δ / 4) ≤ (sr.sample k).re - (sr.sample m).re ∧ (sr.sample k).re - (sr.sample m).re ≤ δ / 4 := fun {k} hk => by
    have hQ : quarterRadius sr.errorScale m < (δ / 4) ^ 2 :=
      (quarterRadius_antitone sr.errorScale_nonneg hKRLe).trans_lt
        (sr.toApproximation.refineIndex_accurate 0 ((δ / 4) ^ 2) (pow_pos_direct δ4Pos 2))
    exact Rat.Bounds.Square.signed_bounds_of_sq_le_sq δ4Pos.le
      ((re_sub_sq_le_basic_normSq (sr.sample k) (sr.sample m)).trans ((sr.later_close hk).trans hQ.le))
  have hCloseS : ∀ {k : Nat}, m ≤ k →
      -(δ / 4) ≤ (ss.sample k).re - (ss.sample m).re ∧ (ss.sample k).re - (ss.sample m).re ≤ δ / 4 := fun {k} hk => by
    have hQ : quarterRadius ss.errorScale m < (δ / 4) ^ 2 :=
      (quarterRadius_antitone ss.errorScale_nonneg hKSLe).trans_lt
        (ss.toApproximation.refineIndex_accurate 0 ((δ / 4) ^ 2) (pow_pos_direct δ4Pos 2))
    exact Rat.Bounds.Square.signed_bounds_of_sq_le_sq δ4Pos.le
      ((re_sub_sq_le_basic_normSq (ss.sample k) (ss.sample m)).trans ((ss.later_close hk).trans hQ.le))
  have hHalfSub : δ - (δ / 4 + δ / 4) = δ / 2 := by
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    have hC : (1 : Rational) - ((4 : Rational)⁻¹ + (4 : Rational)⁻¹) = (2 : Rational)⁻¹ := by decide
    calc δ - (δ * (4 : Rational)⁻¹ + δ * (4 : Rational)⁻¹)
        = δ * (1 - ((4 : Rational)⁻¹ + (4 : Rational)⁻¹)) := by ring1
      _ = δ * (2 : Rational)⁻¹ := by rw [hC]
  cases hCmp : decide ((sr.sample m).re < (ss.sample m).re) with
  | true =>
    have hLt : (sr.sample m).re < (ss.sample m).re := of_decide_eq_true hCmp
    have hDiffPos : 0 < (ss.sample m).re - (sr.sample m).re := by
      have h := sub_lt_sub_right_direct hLt (sr.sample m).re
      have e : (sr.sample m).re - (sr.sample m).re = 0 := by ring1
      rwa [e] at h
    have hGapM : δ ≤ (ss.sample m).re - (sr.sample m).re := by
      cases hD : decide (δ ≤ (ss.sample m).re - (sr.sample m).re) with
      | true => exact of_decide_eq_true hD
      | false =>
        have hBad : (ss.sample m).re - (sr.sample m).re < δ := lt_of_not_ge (of_decide_eq_false hD)
        have hSqLt : ((ss.sample m).re - (sr.sample m).re) ^ 2 < δ ^ 2 := by
          have h3 := (mul_lt_mul_of_pos_right_direct hBad hDiffPos).trans (mul_lt_mul_of_pos_left_direct δPos hBad)
          have e1 : ((ss.sample m).re - (sr.sample m).re) * ((ss.sample m).re - (sr.sample m).re) =
              ((ss.sample m).re - (sr.sample m).re) ^ 2 := by ring1
          have e2 : δ * δ = δ ^ 2 := by ring1
          rwa [e1, e2] at h3
        have eSym : ((ss.sample m).re - (sr.sample m).re) ^ 2 = ((sr.sample m).re - (ss.sample m).re) ^ 2 := by ring1
        rw [eSym] at hSqLt
        exact False.elim (not_lt_of_ge hSepSq hSqLt)
    have hStrict : Strict (CoherentNamed.ofApproximation sr.toApproximation)
        (CoherentNamed.ofApproximation ss.toApproximation) :=
      { firstState := m
        firstPersists := fun ⟨k, _, hk⟩ => ⟨k, Nat.zero_le k, hk⟩
        secondState := m
        secondPersists := fun ⟨k, _, hk⟩ => ⟨k, Nat.zero_le k, hk⟩
        gap := δ / 2
        positive := div_pos_direct δPos (by decide)
        lower := fun {vx vy} hvx hvy => by
          obtain ⟨kr, hkr, hvxEq⟩ := hvx; obtain ⟨ks, hks, hvyEq⟩ := hvy
          have hErrR := (hCloseR hkr).2
          have hErrS : (ss.sample m).re - (ss.sample ks).re ≤ δ / 4 := by
            have h := neg_le_neg_direct (hCloseS hks).1
            have eL : -((ss.sample ks).re - (ss.sample m).re) = (ss.sample m).re - (ss.sample ks).re := by ring1
            have eR : -(-(δ / 4)) = δ / 4 := by ring1
            rwa [eL, eR] at h
          have hSub := sub_le_sub_direct hGapM (add_le_add_direct hErrR hErrS)
          rw [hHalfSub] at hSub
          have eR : ((ss.sample m).re - (sr.sample m).re) -
              (((sr.sample kr).re - (sr.sample m).re) + ((ss.sample m).re - (ss.sample ks).re)) =
              (ss.sample ks).re - (sr.sample kr).re := by ring1
          rw [eR] at hSub; rw [hvxEq, hvyEq]; exact hSub }
    exact .inl (strict_replace_both hStrict eqR.symm eqS.symm)
  | false =>
    have hGe : (ss.sample m).re ≤ (sr.sample m).re := le_of_not_gt (of_decide_eq_false hCmp)
    have hDiffNonneg : 0 ≤ (sr.sample m).re - (ss.sample m).re := sub_nonneg_rat hGe
    have hGapM : δ ≤ (sr.sample m).re - (ss.sample m).re := by
      cases hD : decide (δ ≤ (sr.sample m).re - (ss.sample m).re) with
      | true => exact of_decide_eq_true hD
      | false =>
        have hBad : (sr.sample m).re - (ss.sample m).re < δ := lt_of_not_ge (of_decide_eq_false hD)
        have hSqLt : ((sr.sample m).re - (ss.sample m).re) ^ 2 < δ ^ 2 := by
          have h3 := (mul_le_mul_of_nonneg_right_direct hBad.le hDiffNonneg).trans_lt
            (mul_lt_mul_of_pos_left_direct δPos hBad)
          have e1 : ((sr.sample m).re - (ss.sample m).re) * ((sr.sample m).re - (ss.sample m).re) =
              ((sr.sample m).re - (ss.sample m).re) ^ 2 := by ring1
          have e2 : δ * δ = δ ^ 2 := by ring1
          rwa [e1, e2] at h3
        exact False.elim (not_lt_of_ge hSepSq hSqLt)
    have hStrict : Strict (CoherentNamed.ofApproximation ss.toApproximation)
        (CoherentNamed.ofApproximation sr.toApproximation) :=
      { firstState := m
        firstPersists := fun ⟨k, _, hk⟩ => ⟨k, Nat.zero_le k, hk⟩
        secondState := m
        secondPersists := fun ⟨k, _, hk⟩ => ⟨k, Nat.zero_le k, hk⟩
        gap := δ / 2
        positive := div_pos_direct δPos (by decide)
        lower := fun {vx vy} hvx hvy => by
          obtain ⟨ks, hks, hvxEq⟩ := hvx; obtain ⟨kr, hkr, hvyEq⟩ := hvy
          have hErrS := (hCloseS hks).2
          have hErrR : (sr.sample m).re - (sr.sample kr).re ≤ δ / 4 := by
            have h := neg_le_neg_direct (hCloseR hkr).1
            have eL : -((sr.sample kr).re - (sr.sample m).re) = (sr.sample m).re - (sr.sample kr).re := by ring1
            have eR : -(-(δ / 4)) = δ / 4 := by ring1
            rwa [eL, eR] at h
          have hSub := sub_le_sub_direct hGapM (add_le_add_direct hErrS hErrR)
          rw [hHalfSub] at hSub
          have eR : ((sr.sample m).re - (ss.sample m).re) -
              (((ss.sample ks).re - (ss.sample m).re) + ((sr.sample m).re - (sr.sample kr).re)) =
              (sr.sample kr).re - (ss.sample ks).re := by ring1
          rw [eR] at hSub; rw [hvxEq, hvyEq]; exact hSub }
    exact .inr (strict_replace_both hStrict eqS.symm eqR.symm)

/-! ### Finite non-vanishing of `QuadPoly.gaussNormPoly` -/

/-- A positive rational non-square `d` is also a non-square in the Gaussian rationals `ℚ(i)`. -/
private theorem canonical_nonSquare (spec : QuadSpec) (z : Canonical) :
    z * z ≠ realPoint spec.d := by
  intro hEq
  have hRe : z.re * z.re - z.im * z.im = spec.d := congrArg Canonical.re hEq
  have hIm : z.re * z.im + z.im * z.re = 0 := congrArg Canonical.im hEq
  have hProd0 : z.re * z.im = 0 := by
    have h2 : 2 * (z.re * z.im) = 0 := by
      have e : 2 * (z.re * z.im) = z.re * z.im + z.im * z.re := by ring1
      rw [e]; exact hIm
    have hMul := congrArg (fun x => (2 : Rational)⁻¹ * x) h2
    have eL : (2 : Rational)⁻¹ * (2 * (z.re * z.im)) = z.re * z.im := by
      have h2i : (2 : Rational)⁻¹ * 2 = 1 := by decide
      calc (2 : Rational)⁻¹ * (2 * (z.re * z.im))
          = ((2 : Rational)⁻¹ * 2) * (z.re * z.im) := by ring1
        _ = 1 * (z.re * z.im) := by rw [h2i]
        _ = z.re * z.im := by ring1
    have eR : (2 : Rational)⁻¹ * 0 = 0 := by decide
    rwa [eL, eR] at hMul
  cases hD : decide (z.im = 0) with
  | true =>
    have hIm0 : z.im = 0 := of_decide_eq_true hD
    rw [hIm0] at hRe
    have hSq : z.re ^ 2 = spec.d := by
      have e : z.re ^ 2 = z.re * z.re - 0 * 0 := by ring1
      rw [e]; exact hRe
    exact spec.nonSquare z.re hSq
  | false =>
    have hImNe : z.im ≠ 0 := of_decide_eq_false hD
    have hRe0 : z.re = 0 := by
      cases hR : decide (z.re = 0) with
      | true => exact of_decide_eq_true hR
      | false => exact False.elim (Fraction.Field.mul_ne_zero_direct (of_decide_eq_false hR) hImNe hProd0)
    rw [hRe0] at hRe
    have hNegD : -(z.im ^ 2) = spec.d := by
      have e : -(z.im ^ 2) = 0 * 0 - z.im * z.im := by ring1
      rw [e]; exact hRe
    have hLe0 : spec.d ≤ 0 := by
      rw [← hNegD]
      have h := neg_le_neg_direct (sq_nonneg_direct z.im)
      have e0 : -(0 : Rational) = 0 := by decide
      rwa [e0] at h
    exact not_lt_of_ge hLe0 spec.dPos

/-- From `a^2 = realPoint spec.d * b^2` in `Canonical`, deduce `a = 0 ∧ b = 0`. -/
private theorem canonical_sq_eq_d_mul_sq_zero (spec : QuadSpec) {a b : Canonical}
    (h : a * a = realPoint spec.d * (b * b)) : a = 0 ∧ b = 0 := by
  have hb0 : b = 0 := by
    cases hD : decide (b = 0) with
    | true => exact of_decide_eq_true hD
    | false =>
      have hbNe : b ≠ 0 := of_decide_eq_false hD
      have hNormPos : 0 < normSq b := by
        cases hZ : decide (normSq b = 0) with
        | true =>
          have hN0 : normSq b = 0 := of_decide_eq_true hZ
          have hRe0 : b.re ^ 2 = 0 := le_antisymm (hN0 ▸ re_sq_le_normSq b) (sq_nonneg_direct b.re)
          have hImSqLe : b.im ^ 2 ≤ normSq b := by
            change b.im ^ 2 ≤ b.re ^ 2 + b.im ^ 2
            have h1 := add_le_add_direct (sq_nonneg_direct b.re) (le_refl (b.im ^ 2))
            have e : (0 : Rational) + b.im ^ 2 = b.im ^ 2 := by ring1
            rwa [e] at h1
          have hIm0 : b.im ^ 2 = 0 := le_antisymm (hN0 ▸ hImSqLe) (sq_nonneg_direct b.im)
          have sqZ : ∀ q : Rational, q ^ 2 = 0 → q = 0 := fun q hq => by
            cases hQ : decide (q = 0) with
            | true => exact of_decide_eq_true hQ
            | false =>
              have hNe := of_decide_eq_false hQ
              have e : q * q = q ^ 2 := by ring1
              exact False.elim (Fraction.Field.mul_ne_zero_direct hNe hNe (e.trans hq))
          exact False.elim (hbNe (Gaussian.Basic.ext (sqZ b.re hRe0) (sqZ b.im hIm0)))
        | false =>
          have hNe : normSq b ≠ 0 := of_decide_eq_false hZ
          have hNn : 0 ≤ normSq b := add_nonneg_rat (sq_nonneg_direct b.re) (sq_nonneg_direct b.im)
          exact lt_of_le_of_ne hNn (fun h0 => hNe h0.symm)
      let w : Canonical := a * Gaussian.Basic.conj b
      let n : Rational := normSq b
      let q : Canonical := ⟨w.re * n⁻¹, w.im * n⁻¹⟩
      have hW2 : w * w = realPoint spec.d * realPoint (n * n) := by
        have hBC : b * Gaussian.Basic.conj b = realPoint n := by
          rw [Gaussian.Basic.conj_eq_canonical]
          apply Gaussian.Basic.ext
          · change b.re * b.re - b.im * (-b.im) = b.re ^ 2 + b.im ^ 2; ring1
          · change b.re * (-b.im) + b.im * b.re = 0; ring1
        calc w * w
            = (a * a) * (Gaussian.Basic.conj b * Gaussian.Basic.conj b) := by dsimp only [w]; ring1
          _ = (realPoint spec.d * (b * b)) * (Gaussian.Basic.conj b * Gaussian.Basic.conj b) := by rw [h]
          _ = realPoint spec.d * ((b * Gaussian.Basic.conj b) * (b * Gaussian.Basic.conj b)) := by ring1
          _ = realPoint spec.d * (realPoint n * realPoint n) := by rw [hBC]
          _ = realPoint spec.d * realPoint (n * n) := by
              congr 1; apply Gaussian.Basic.ext
              · change n * n - 0 * 0 = n * n; ring1
              · change n * 0 + 0 * n = 0; ring1
      have hQ2 : q * q = realPoint spec.d := by
        have hReW : w.re * w.re - w.im * w.im = spec.d * (n * n) := by
          have h1 := congrArg Canonical.re hW2
          change w.re * w.re - w.im * w.im = spec.d * (n * n) - 0 * 0 at h1
          have e : spec.d * (n * n) - 0 * 0 = spec.d * (n * n) := by ring1
          rwa [e] at h1
        have hImW : w.re * w.im + w.im * w.re = 0 := by
          have h1 := congrArg Canonical.im hW2
          change w.re * w.im + w.im * w.re = spec.d * 0 + 0 * (n * n) at h1
          have e : spec.d * 0 + 0 * (n * n) = 0 := by ring1
          rwa [e] at h1
        apply Gaussian.Basic.ext
        · change (w.re * n⁻¹) * (w.re * n⁻¹) - (w.im * n⁻¹) * (w.im * n⁻¹) = spec.d
          calc (w.re * n⁻¹) * (w.re * n⁻¹) - (w.im * n⁻¹) * (w.im * n⁻¹)
              = (w.re * w.re - w.im * w.im) * (n⁻¹ * n⁻¹) := by ring1
            _ = (spec.d * (n * n)) * (n⁻¹ * n⁻¹) := by rw [hReW]
            _ = spec.d * ((n * n⁻¹) * (n * n⁻¹)) := by ring1
            _ = spec.d * (1 * 1) := by rw [Fraction.Field.mul_inv_cancel _ hNormPos.ne']
            _ = spec.d := by ring1
        · change (w.re * n⁻¹) * (w.im * n⁻¹) + (w.im * n⁻¹) * (w.re * n⁻¹) = 0
          calc (w.re * n⁻¹) * (w.im * n⁻¹) + (w.im * n⁻¹) * (w.re * n⁻¹)
              = (w.re * w.im + w.im * w.re) * (n⁻¹ * n⁻¹) := by ring1
            _ = 0 * (n⁻¹ * n⁻¹) := by rw [hImW]
            _ = 0 := by ring1
      exact False.elim (canonical_nonSquare spec q hQ2)
  refine ⟨?_, hb0⟩
  rw [hb0] at h
  have hA2 : a * a = 0 := by
    have e : realPoint spec.d * ((0 : Canonical) * 0) = 0 := by ring1
    rwa [e] at h
  have hNorm0 : normSq a * normSq a = 0 := by
    have hMul := Gaussian.Norm.Basic.normSq_mul a a
    rw [hA2] at hMul
    have h0 : normSq (0 : Canonical) = 0 := by decide
    rw [h0] at hMul
    exact hMul.symm
  have hN0 : normSq a = 0 := by
    cases hD : decide (normSq a = 0) with
    | true => exact of_decide_eq_true hD
    | false =>
      exact False.elim
        (Fraction.Field.mul_ne_zero_direct (of_decide_eq_false hD) (of_decide_eq_false hD) hNorm0)
  have hRe0 : a.re ^ 2 = 0 := le_antisymm (hN0 ▸ re_sq_le_normSq a) (sq_nonneg_direct a.re)
  have hImSqLe : a.im ^ 2 ≤ normSq a := by
    change a.im ^ 2 ≤ a.re ^ 2 + a.im ^ 2
    have h1 := add_le_add_direct (sq_nonneg_direct a.re) (le_refl (a.im ^ 2))
    have e : (0 : Rational) + a.im ^ 2 = a.im ^ 2 := by ring1
    rwa [e] at h1
  have hIm0 : a.im ^ 2 = 0 := le_antisymm (hN0 ▸ hImSqLe) (sq_nonneg_direct a.im)
  have sqZ : ∀ q : Rational, q ^ 2 = 0 → q = 0 := fun q hq => by
    cases hQ : decide (q = 0) with
    | true => exact of_decide_eq_true hQ
    | false =>
      have hNe := of_decide_eq_false hQ
      have e : q * q = q ^ 2 := by ring1
      exact False.elim (Fraction.Field.mul_ne_zero_direct hNe hNe (e.trans hq))
  exact Gaussian.Basic.ext (sqZ a.re hRe0) (sqZ a.im hIm0)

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
  let abP := strict_replace_approx sa sb ab eqA eqB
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
  have hDiff : g ≤ rb - ra :=
    abP.lower ⟨k0, Nat.le_trans (Order.le_max_left _ _) (Order.le_max_left _ _), rfl⟩
      ⟨k0, Nat.le_trans (Order.le_max_right _ _) (Order.le_max_left _ _), rfl⟩
  have hKALe : kA ≤ k0 := Nat.le_trans (Order.le_max_left kA kB) (Order.le_max_right _ _)
  have hKBLe : kB ≤ k0 := Nat.le_trans (Order.le_max_right kA kB) (Order.le_max_right _ _)
  have hGe : g / 4 ≤ g / 2 - g / 8 := by
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
        Fraction.Field.div_eq_mul_inv_direct]
    have hC : (4 : Rational)⁻¹ ≤ (2 : Rational)⁻¹ - (8 : Rational)⁻¹ := by decide
    have hM := mul_le_mul_of_nonneg_left_direct hC gPos.le
    have eR : g * ((2 : Rational)⁻¹ - (8 : Rational)⁻¹) = g * (2 : Rational)⁻¹ - g * (8 : Rational)⁻¹ := by ring1
    rwa [eR] at hM
  have hAProj : Strict (CoherentNamed.ofApproximation sa.toApproximation) (Coherence.exact (realPoint q)) :=
    { firstState := k0
      firstPersists := fun ⟨m, _, hm⟩ => ⟨m, Nat.zero_le m, hm⟩
      secondState := (Coherence.exact (realPoint q)).name.state
      secondPersists := fun hv => hv
      gap := g / 4
      positive := div_pos_direct gPos (by decide)
      lower := fun {vx vy} hvx hvy => by
        obtain ⟨m, hm, hvxEq⟩ := hvx; have hvyEq : vy = realPoint q := hvy
        have hQ : quarterRadius sa.errorScale k0 < tol :=
          (quarterRadius_antitone sa.errorScale_nonneg hKALe).trans_lt
            (sa.toApproximation.refineIndex_accurate 0 tol tolPos)
        have hErr : (sa.sample m).re - ra ≤ g / 8 :=
          (Rat.Bounds.Square.signed_bounds_of_sq_le_sq ePos.le
            ((re_sub_sq_le_basic_normSq (sa.sample m) (sa.sample k0)).trans ((sa.later_close hm).trans hQ.le))).2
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
        have eR : (q - ra) - ((sa.sample m).re - ra) = q - (sa.sample m).re := by ring1
        rw [eR] at hSub; rw [hvxEq, hvyEq]; exact hGe.trans hSub }
  have hBProj : Strict (Coherence.exact (realPoint q)) (CoherentNamed.ofApproximation sb.toApproximation) :=
    { firstState := (Coherence.exact (realPoint q)).name.state
      firstPersists := fun hv => hv
      secondState := k0
      secondPersists := fun ⟨m, _, hm⟩ => ⟨m, Nat.zero_le m, hm⟩
      gap := g / 4
      positive := div_pos_direct gPos (by decide)
      lower := fun {vx vy} hvx hvy => by
        have hvxEq : vx = realPoint q := hvx; obtain ⟨m, hm, hvyEq⟩ := hvy
        have hQ : quarterRadius sb.errorScale k0 < tol :=
          (quarterRadius_antitone sb.errorScale_nonneg hKBLe).trans_lt
            (sb.toApproximation.refineIndex_accurate 0 tol tolPos)
        have hSq : (rb - (sb.sample m).re) ^ 2 ≤ (g / 8) ^ 2 := by
          have eSym : (rb - (sb.sample m).re) ^ 2 = ((sb.sample m).re - rb) ^ 2 := by ring1
          rw [eSym]
          exact (re_sub_sq_le_basic_normSq (sb.sample m) (sb.sample k0)).trans ((sb.later_close hm).trans hQ.le)
        have hErr : rb - (sb.sample m).re ≤ g / 8 :=
          (Rat.Bounds.Square.signed_bounds_of_sq_le_sq ePos.le hSq).2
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
        have eR : (rb - q) - (rb - (sb.sample m).re) = (sb.sample m).re - q := by ring1
        rw [eR] at hSub; rw [hvxEq, hvyEq]; exact hGe.trans hSub }
  exact ⟨q, (hAProj.replaceFirst eqA.symm).2.val, (hBProj.replaceSecond eqB.symm).2.val⟩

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
    have hAdd := add_lt_add_right_direct (q1LtQ2.positive.trans_le h) q1
    have eL : (0 : Rational) + q1 = q1 := by ring1
    have eR : (q2 - q1) + q1 = q2 := by ring1
    rwa [eL, eR] at hAdd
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
        dsimp only [step]; rw [Fraction.Field.div_eq_mul_inv_direct]
        calc ((N + 1 : Nat) : Rational) * ((q2 - q1) * ((N + 1 : Nat) : Rational)⁻¹)
            = (q2 - q1) * (((N + 1 : Nat) : Rational) * ((N + 1 : Nat) : Rational)⁻¹) := by ring1
          _ = (q2 - q1) * 1 := by rw [Fraction.Field.mul_inv_cancel _ hDenPos.ne']
          _ = q2 - q1 := by ring1
      rw [hCancel] at hMul
      have hA := add_lt_add_left_direct hMul q1
      have e : q1 + (q2 - q1) = q2 := by ring1
      rwa [e] at hA
    exact ⟨gridPt j, aLtQ1.trans (exactRatStrict hQ1Lt), (exactRatStrict hLtQ2).trans q2LtB, ⟨hNe⟩⟩
  | none =>
    exact False.elim (by
      have hAllZero := scanGrid_none_all M gridPt N hScan
      let pts : List Canonical := (List.range N).map (fun j => realPoint (gridPt j))
      have hLen : pts.length = N := by
        dsimp only [pts]
        exact (Data.List.Map.length_map _ (List.range N)).trans (Data.List.Range.Basic.length_range N)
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

/-- Any `P : CoefficientPolynomial` vanishing at every `realPoint (j : Rational)` has `P.isZero = true`. -/
private theorem isZero_of_vanishes_on_nat (P : CoefficientPolynomial)
    (hZero : ∀ j : Nat, P.eval (realPoint (j : Rational)) = 0) : P.isZero = true := by
  cases hZ : P.isZero with
  | true => rfl
  | false =>
    exact False.elim (by
      let N := P.degreeCount
      let pts : List Canonical := (List.range N).map (fun j : Nat => realPoint (j : Rational))
      have hLen : pts.length = N := by
        dsimp only [pts]
        exact (Data.List.Map.length_map _ (List.range N)).trans (Data.List.Range.Basic.length_range N)
      have hInj : ∀ i j : Nat, realPoint (i : Rational) = realPoint (j : Rational) → i = j := fun i j h =>
        Fraction.Cast.Compatibility.natCast_injective_direct (congrArg Canonical.re h)
      have hNodup : pts.Nodup :=
        Data.List.Nodup.nodup_map_of_injective (fun _ _ h => hInj _ _ h) (Data.List.Range.Nodup.range_nodup N)
      have hAll : ∀ p ∈ pts, P.eval p = 0 := by
        intro p hp
        obtain ⟨j, _, rfl⟩ := Data.List.Map.mem_map.mp hp
        exact hZero j
      have hLt := Dense.RootBound.Extensionality.nodup_zeros_length_lt_degreeCount P hZ pts hNodup hAll
      rw [hLen] at hLt
      exact Nat.lt_irrefl N hLt)

/-- Prove that `H = QuadPoly.gaussNormPoly spec.d M F` is nonzero (and has positive degree
whenever it has a root) as soon as `M` is nonzero and `F(u) ≠ F(v)` on `[u, v]`. -/
theorem gaussNormPoly_nonzero_of_imageDiff (spec : QuadSpec) (F : QuadPoly) (M : CoefficientPolynomial)
    (hMNz : M.isZero = false) {u v : CoherentNamed}
    (uReal : NamedEquivalent u.name u.conj.name)
    (vReal : NamedEquivalent v.name v.conj.name)
    (uv : Strict u v)
    (hDiff : Strict (F.evalCoherent spec.sqrtD u) (F.evalCoherent spec.sqrtD v) ⊕
             Strict (F.evalCoherent spec.sqrtD v) (F.evalCoherent spec.sqrtD u)) :
    (QuadPoly.gaussNormPoly spec.d M F).isZero = false ∧
    (∀ {r : CoherentNamed},
      NamedEquivalent (Horner.polynomialEval (QuadPoly.gaussNormPoly spec.d M F) r).name
        (Coherence.exact 0).name →
      0 < (QuadPoly.gaussNormPoly spec.d M F).natDegree) := by
  let H := QuadPoly.gaussNormPoly spec.d M F
  let A := (QuadPoly.gaussSubstPair spec.d M F).1
  let B := (QuadPoly.gaussSubstPair spec.d M F).2
  have hRefuteIdentZero : (∀ z : Canonical, H.eval z = 0) → False := fun hHZero => by
    have hABZero : ∀ q : Rational, A.eval (realPoint q) = 0 ∧ B.eval (realPoint q) = 0 := fun q => by
      have hHq : H.eval (realPoint q) = 0 := hHZero (realPoint q)
      have hEvalH : H.eval (realPoint q) =
          A.eval (realPoint q) * A.eval (realPoint q) -
          realPoint spec.d * (B.eval (realPoint q) * B.eval (realPoint q)) := by
        change (A * A - DensePolynomial.constant (realPoint spec.d) * (B * B)).eval (realPoint q) = _
        rw [DensePolynomial.eval_sub, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
            DensePolynomial.eval_constant, DensePolynomial.eval_mul]
      rw [hEvalH] at hHq
      have hSq : A.eval (realPoint q) * A.eval (realPoint q) =
          realPoint spec.d * (B.eval (realPoint q) * B.eval (realPoint q)) := by
        have h := congrArg (fun x => x + realPoint spec.d * (B.eval (realPoint q) * B.eval (realPoint q))) hHq
        have eL : A.eval (realPoint q) * A.eval (realPoint q) -
            realPoint spec.d * (B.eval (realPoint q) * B.eval (realPoint q)) +
            realPoint spec.d * (B.eval (realPoint q) * B.eval (realPoint q)) =
            A.eval (realPoint q) * A.eval (realPoint q) := by ring1
        have eR : (0 : Canonical) + realPoint spec.d * (B.eval (realPoint q) * B.eval (realPoint q)) =
            realPoint spec.d * (B.eval (realPoint q) * B.eval (realPoint q)) := by ring1
        rwa [eL, eR] at h
      exact canonical_sq_eq_d_mul_sq_zero spec hSq
    have hAZero : A.isZero = true := isZero_of_vanishes_on_nat A (fun j => (hABZero (j : Rational)).1)
    have hBZero : B.isZero = true := isZero_of_vanishes_on_nat B (fun j => (hABZero (j : Rational)).2)
    have hEvalZeroOfIsZero : ∀ (P : CoefficientPolynomial), P.isZero = true → ∀ x : CoherentNamed,
        NamedEquivalent (Horner.polynomialEval P x).name (Coherence.exact 0).name := fun P hPZ x => by
      have hNorm : P.normalize.coeffs = [] := by
        unfold DensePolynomial.isZero at hPZ
        cases hC : P.normalize.coeffs with
        | nil => rfl
        | cons _ _ => rw [hC] at hPZ; cases hPZ
      let sx := GeometricApproximation.ofNamed x.name
      have hAg := CoherentEvaluation.evaluate_agrees P x sx (CoherentEvaluation.named_agrees x)
      have hS : ∀ k, (Evaluation.evaluate P sx).sample k = (GeometricApproximation.exact 0).sample k := fun k => by
        change P.eval (sx.sample k) = 0
        rw [← DensePolynomial.eval_normalize]
        change DensePolynomial.evalCoeffs (sx.sample k) P.normalize.coeffs = 0
        rw [hNorm]; rfl
      exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
        (CoherentEvaluation.exact_agrees 0).symm)
    -- Pick a rational `q*` strictly between `F(u)` and `F(v)` where `M.eval (realPoint q*) ≠ 0`.
    let ⟨qStar, hSignStar, hMNe⟩ :
        Σ (q : Rational),
          ((Strict (F.evalCoherent spec.sqrtD u) (Coherence.exact (realPoint q)) ×
            Strict (Coherence.exact (realPoint q)) (F.evalCoherent spec.sqrtD v)) ⊕
           (Strict (Coherence.exact (realPoint q)) (F.evalCoherent spec.sqrtD u) ×
            Strict (F.evalCoherent spec.sqrtD v) (Coherence.exact (realPoint q)))) ×
          PLift (M.eval (realPoint q) ≠ 0) := by
      cases hDiff with
      | inl hLt =>
        let ⟨q, h1, h2, hNe⟩ := findNonrootInOpen M hMNz
          (F.evalCoherent_real spec uReal) (F.evalCoherent_real spec vReal) hLt
        exact ⟨q, .inl ⟨h1, h2⟩, hNe⟩
      | inr hGt =>
        let ⟨q, h1, h2, hNe⟩ := findNonrootInOpen M hMNz
          (F.evalCoherent_real spec vReal) (F.evalCoherent_real spec uReal) hGt
        exact ⟨q, .inr ⟨h2, h1⟩, hNe⟩
    let res := quadPreimageOfSignChange spec F uReal vReal
      (Sidecar.ofRational (RationalSidecar.exact (realPoint qStar))) (exactReal qStar) uv hSignStar
    -- Evaluate `M(F(res.root))` both via `res.imageEq` (`≃ M(qStar)`) and via `eval_gaussNormPoly` (`≃ 0`)!
    have hMFZero : NamedEquivalent (Horner.polynomialEval M (F.evalCoherent spec.sqrtD res.root)).name
        (Coherence.exact 0).name := by
      have hPair := (QuadPoly.eval_gaussNormPoly spec M F res.root).1
      have hA0 := hEvalZeroOfIsZero A hAZero res.root
      have hB0 := hEvalZeroOfIsZero B hBZero res.root
      have h0Add : NamedEquivalent ((Coherence.exact 0).add (spec.sqrtD.mul (Coherence.exact 0))).name
          (Coherence.exact 0).name := by
        let sd := GeometricApproximation.ofNamed spec.sqrtD.name
        have hAg := CoherentEvaluation.add_agrees _ _ (GeometricApproximation.exact 0)
          (sd.mul (GeometricApproximation.exact 0)) (CoherentEvaluation.exact_agrees 0)
          (CoherentEvaluation.mul_agrees _ _ sd (GeometricApproximation.exact 0)
            (CoherentEvaluation.named_agrees _) (CoherentEvaluation.exact_agrees 0))
        have hS : ∀ k, ((GeometricApproximation.exact 0).add (sd.mul (GeometricApproximation.exact 0))).sample k =
            (GeometricApproximation.exact 0).sample k := fun k => by
          rw [GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
              GeometricApproximation.exact_sample, mul_zero, add_zero]
        exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
          (CoherentEvaluation.exact_agrees 0).symm)
      exact hPair.trans ((coherentAdd_respects _ _ _ _ hA0
        (coherentMul_respects spec.sqrtD spec.sqrtD _ _ (NamedEquivalent.refl _) hB0)).trans h0Add)
    have hMQ : NamedEquivalent (Horner.polynomialEval M (F.evalCoherent spec.sqrtD res.root)).name
        (Coherence.exact (M.eval (realPoint qStar))).name := by
      have hAg := CoherentEvaluation.evaluate_agrees M (F.evalCoherent spec.sqrtD res.root)
        (GeometricApproximation.exact (realPoint qStar))
        (res.imageEq.trans (CoherentEvaluation.exact_agrees (realPoint qStar)))
      have hS : ∀ k, (Evaluation.evaluate M (GeometricApproximation.exact (realPoint qStar))).sample k =
          (GeometricApproximation.exact (M.eval (realPoint qStar))).sample k := fun _ => rfl
      exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
        (CoherentEvaluation.exact_agrees _).symm)
    have hExact0 : NamedEquivalent (Coherence.exact (M.eval (realPoint qStar))).name (Coherence.exact 0).name :=
      hMQ.symm.trans hMFZero
    have hNormPos : 0 < normSq (M.eval (realPoint qStar)) := normSq_pos_of_ne_zero hMNe.down
    have hEqApprox : Equivalent (GeometricApproximation.exact (M.eval (realPoint qStar))).toApproximation
        (GeometricApproximation.exact 0).toApproximation :=
      Equivalent.trans (Equivalent.toNamed_sampling _).symm
        (Equivalent.trans ((CoherentEvaluation.exact_agrees _).symm.trans
          (hExact0.trans (CoherentEvaluation.exact_agrees 0))) (Equivalent.toNamed_sampling _))
    let cmp := hEqApprox.compare 0 0 (normSq (M.eval (realPoint qStar))) hNormPos
    have hClose := cmp.close (Nat.le_refl _) (Nat.le_refl _)
    change normSq (M.eval (realPoint qStar) - 0) < normSq (M.eval (realPoint qStar)) at hClose
    have e0 : M.eval (realPoint qStar) - 0 = M.eval (realPoint qStar) := by ring1
    rw [e0] at hClose
    exact lt_irrefl _ hClose
  constructor
  · cases hZ : H.isZero with
    | false => rfl
    | true =>
      exact False.elim (hRefuteIdentZero (fun z => by
        have hNorm : H.normalize.coeffs = [] := by
          unfold DensePolynomial.isZero at hZ
          cases hC : H.normalize.coeffs with
          | nil => rfl
          | cons _ _ => rw [hC] at hZ; cases hZ
        rw [← DensePolynomial.eval_normalize]
        change DensePolynomial.evalCoeffs z H.normalize.coeffs = 0
        rw [hNorm]; rfl))
  · intro r hRZero
    cases hD : H.natDegree with
    | succ _ => exact Nat.succ_pos _
    | zero =>
      exact False.elim (by
        have hLen : H.normalize.coeffs.length ≤ 1 := by
          unfold DensePolynomial.natDegree DensePolynomial.degreeCount at hD; omega0
        cases hC : H.normalize.coeffs with
        | nil =>
          exact hRefuteIdentZero (fun z => by
            rw [← DensePolynomial.eval_normalize]
            change DensePolynomial.evalCoeffs z H.normalize.coeffs = 0
            rw [hC]; rfl)
        | cons c cs =>
          cases cs with
          | cons _ _ =>
            rw [hC] at hLen
            exact Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hLen)
          | nil =>
            have hConst : ∀ z : Canonical, H.eval z = c := fun z => by
              rw [← DensePolynomial.eval_normalize]
              change DensePolynomial.evalCoeffs z H.normalize.coeffs = c
              rw [hC]; change 0 * z + c = c; ring1
            have hC0 : c = 0 := by
              cases hD0 : decide (c = 0) with
              | true => exact of_decide_eq_true hD0
              | false =>
                have hNormPos : 0 < normSq c := normSq_pos_of_ne_zero (of_decide_eq_false hD0)
                let sr := GeometricApproximation.ofNamed r.name
                have hEvalC : NamedEquivalent (Horner.polynomialEval H r).name (Coherence.exact c).name := by
                  have hAg := CoherentEvaluation.evaluate_agrees H r sr (CoherentEvaluation.named_agrees r)
                  have hS : ∀ k, (Evaluation.evaluate H sr).sample k = (GeometricApproximation.exact c).sample k :=
                    fun k => hConst (sr.sample k)
                  exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
                    (CoherentEvaluation.exact_agrees c).symm)
                have hEqApprox : Equivalent (GeometricApproximation.exact c).toApproximation
                    (GeometricApproximation.exact 0).toApproximation :=
                  Equivalent.trans (Equivalent.toNamed_sampling _).symm
                    (Equivalent.trans ((CoherentEvaluation.exact_agrees c).symm.trans
                      ((hEvalC.symm.trans hRZero).trans (CoherentEvaluation.exact_agrees 0)))
                      (Equivalent.toNamed_sampling _))
                let cmp := hEqApprox.compare 0 0 (normSq c) hNormPos
                have hClose := cmp.close (Nat.le_refl _) (Nat.le_refl _)
                change normSq (c - 0) < normSq c at hClose
                have e0 : c - 0 = c := by ring1
                rw [e0] at hClose
                exact False.elim (lt_irrefl _ hClose)
            exact hRefuteIdentZero (fun z => (hConst z).trans hC0))

end Purelib.Dynamics.Interval.AlgebraicCoeff
end
