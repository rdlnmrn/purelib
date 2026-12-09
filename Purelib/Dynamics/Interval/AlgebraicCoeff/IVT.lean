module

public import Purelib.Dynamics.Interval.AlgebraicCoeff.QuadField
import Purelib.Dynamics.Interval.RationalMap.IVT
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Conjugation
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
import Purelib.Approximation.Gaussian.Name.Coherent.RealProjection
import Purelib.Approximation.Gaussian.Provenance.Rational.Basic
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

/-- Squared Lipschitz bound for `x ↦ F_a(x) + sd * F_b(x)` on `span` whenever `sd^2 ≤ D^2`. -/
private theorem quadEval_lip_sq (F : QuadPoly) (span : Bounds) {D x y sd : Rational}
    (hx : span.Contains x) (hy : span.Contains y) (hSd : sd ^ 2 ≤ D ^ 2) :
    ((F.realPart.eval x + sd * F.sqrtPart.eval x) -
     (F.realPart.eval y + sd * F.sqrtPart.eval y)) ^ 2 ≤
      2 * (denseEvalSqLipschitzBound F.realPart span +
           D ^ 2 * denseEvalSqLipschitzBound F.sqrtPart span) * (x - y) ^ 2 := by
  let La := denseEvalSqLipschitzBound F.realPart span
  let Lb := denseEvalSqLipschitzBound F.sqrtPart span
  have hPa : (F.realPart.eval x - F.realPart.eval y) ^ 2 ≤ La * (x - y) ^ 2 :=
    eval_sub_sq_le F.realPart span hx hy
  have hPb : (F.sqrtPart.eval x - F.sqrtPart.eval y) ^ 2 ≤ Lb * (x - y) ^ 2 :=
    eval_sub_sq_le F.sqrtPart span hx hy
  have hSplit : ∀ a b : Rational, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b => by
    have h : 0 ≤ (a - b) ^ 2 := sq_nonneg_direct (a - b)
    have e : (a - b) ^ 2 = 2 * (a ^ 2 + b ^ 2) - (a + b) ^ 2 := by ring1
    rw [e] at h; exact le_of_sub_nonneg_direct h
  have eR : (F.realPart.eval x + sd * F.sqrtPart.eval x) -
      (F.realPart.eval y + sd * F.sqrtPart.eval y) =
      (F.realPart.eval x - F.realPart.eval y) + sd * (F.sqrtPart.eval x - F.sqrtPart.eval y) := by ring1
  rw [eR]
  have h1 := hSplit (F.realPart.eval x - F.realPart.eval y) (sd * (F.sqrtPart.eval x - F.sqrtPart.eval y))
  have eM : (sd * (F.sqrtPart.eval x - F.sqrtPart.eval y)) ^ 2 =
      sd ^ 2 * (F.sqrtPart.eval x - F.sqrtPart.eval y) ^ 2 := by ring1
  rw [eM] at h1
  have h2 : sd ^ 2 * (F.sqrtPart.eval x - F.sqrtPart.eval y) ^ 2 ≤ D ^ 2 * (Lb * (x - y) ^ 2) :=
    (mul_le_mul_of_nonneg_right_direct hSd (sq_nonneg_direct _)).trans
      (mul_le_mul_of_nonneg_left_direct hPb (sq_nonneg_direct D))
  have h3 := mul_le_mul_of_nonneg_left_direct (add_le_add_direct hPa h2) (by decide : (0 : Rational) ≤ 2)
  have eL : 2 * (La * (x - y) ^ 2 + D ^ 2 * (Lb * (x - y) ^ 2)) =
      2 * (La + D ^ 2 * Lb) * (x - y) ^ 2 := by ring1
  rw [eL] at h3
  exact h1.trans h3

/-! ### Constructive bisection IVT for `QuadPoly` -/

/-- Opposite strict signs of `F(span.lower)` and `F(span.upper)` relative to `t`. -/
private abbrev QuadSignPair (spec : QuadSpec) (F : QuadPoly) (t : CoherentNamed) (span : Bounds) : Type :=
  (Strict ((F.evalQuad spec.d (QuadRat.ofRat span.lower)).toCoherent spec.sqrtD) t ×
   Strict t ((F.evalQuad spec.d (QuadRat.ofRat span.upper)).toCoherent spec.sqrtD)) ⊕
  (Strict t ((F.evalQuad spec.d (QuadRat.ofRat span.lower)).toCoherent spec.sqrtD) ×
   Strict ((F.evalQuad spec.d (QuadRat.ofRat span.upper)).toCoherent spec.sqrtD) t)

/-- Shrink an open interval `(u, v)` with opposite strict signs of `F - t` to an interior
rational bracket `span = [a, b] ⊂ (u, v)` preserving the opposite strict signs. -/
private def shrinkQuadBracket (spec : QuadSpec) (F : QuadPoly) {u v t : CoherentNamed}
    (uReal : NamedEquivalent u.name u.conj.name)
    (vReal : NamedEquivalent v.name v.conj.name)
    (tReal : NamedEquivalent t.name t.conj.name)
    (uv : Strict u v)
    (signs :
      (Strict (F.evalCoherent spec.sqrtD u) t × Strict t (F.evalCoherent spec.sqrtD v)) ⊕
      (Strict t (F.evalCoherent spec.sqrtD u) × Strict (F.evalCoherent spec.sqrtD v) t)) :
    Σ (span : Bounds),
      Strict u (Coherence.exact (realPoint span.lower)) ×
      Strict (Coherence.exact (realPoint span.upper)) v ×
      QuadSignPair spec F t span := by
  let su := RealProjection.source u
  let sv := RealProjection.source v
  let st := RealProjection.source t
  let sd := RealProjection.source spec.sqrtD
  have eqU := RealProjection.equivalent u uReal
  have eqV := RealProjection.equivalent v vReal
  have eqT := RealProjection.equivalent t tReal
  let uvP := strict_replace_approx su sv uv eqU eqV
  let δMax : Rational := uvP.gap / 4
  have δMaxPos : 0 < δMax := div_pos_direct uvP.positive (by decide)
  let R : Rational := su.centerBound + sv.centerBound + δMax + 3
  have hRPos : 0 < R :=
    add_pos_of_nonneg_of_pos_direct
      (add_nonneg_rat (add_nonneg_rat su.centerBound_nonneg sv.centerBound_nonneg) δMaxPos.le) (by decide)
  have hNegR : -R ≤ R := by
    have h := neg_lt_neg_direct hRPos
    have e0 : -(0 : Rational) = 0 := by decide
    rw [e0] at h
    exact h.le.trans hRPos.le
  let boxSpan : Bounds := ⟨-R, R, hNegR⟩
  have hBoxGen : ∀ (sw : GeometricApproximation), sw.centerBound ≤ su.centerBound + sv.centerBound →
      ∀ (k : Nat) (δ : Rational), 0 < δ → δ ≤ δMax →
      boxSpan.Contains (sw.sample k).re ∧
      boxSpan.Contains ((sw.sample k).re + δ) ∧
      boxSpan.Contains ((sw.sample k).re - δ) := fun sw hCb k δ hδPos hδLe => by
    have hSq : (sw.sample k).re ^ 2 ≤ sw.centerBound := (re_sq_le_normSq _).trans (sw.sample_bounded k)
    have hAbs := abs_le_sq_add_one (sw.sample k).re
    have hLo : -(sw.centerBound + 1) ≤ (sw.sample k).re :=
      (neg_le_neg_direct (add_le_add_right_direct hSq 1)).trans hAbs.1
    have hHi : (sw.sample k).re ≤ sw.centerBound + 1 :=
      hAbs.2.trans (add_le_add_right_direct hSq 1)
    have hCb1 : sw.centerBound + 1 + δMax ≤ R := by
      have h1 := add_le_add_right_direct (add_le_add_right_direct hCb 1) δMax
      have h2 := add_le_add_direct h1 (show (0 : Rational) ≤ 2 by decide)
      have eL : sw.centerBound + 1 + δMax + 0 = sw.centerBound + 1 + δMax := by ring1
      have eR : su.centerBound + sv.centerBound + 1 + δMax + 2 = R := by dsimp only [R]; ring1
      rwa [eL, eR] at h2
    have hCb0 : sw.centerBound + 1 ≤ R := by
      have h1 := add_le_add_direct (le_refl (sw.centerBound + 1)) δMaxPos.le
      have eL : sw.centerBound + 1 + 0 = sw.centerBound + 1 := by ring1
      rw [eL] at h1
      exact h1.trans hCb1
    refine ⟨⟨(neg_le_neg_direct hCb0).trans hLo, hHi.trans hCb0⟩, ?_, ?_⟩
    · refine ⟨?_, (add_le_add_direct hHi hδLe).trans hCb1⟩
      have h1 := add_le_add_direct hLo hδPos.le
      have e : -(sw.centerBound + 1) + 0 = -(sw.centerBound + 1) := by ring1
      rw [e] at h1
      exact (neg_le_neg_direct hCb0).trans h1
    · refine ⟨?_, ?_⟩
      · have h1 := sub_le_sub_direct hLo hδLe
        have e : -(sw.centerBound + 1) - δMax = -(sw.centerBound + 1 + δMax) := by ring1
        rw [e] at h1
        exact (neg_le_neg_direct hCb1).trans h1
      · have h1 := sub_le_sub_direct hHi hδPos.le
        have e : sw.centerBound + 1 - 0 = sw.centerBound + 1 := by ring1
        rw [e] at h1
        exact h1.trans hCb0
  have hCbU : su.centerBound ≤ su.centerBound + sv.centerBound := by
    have h := add_le_add_left_rat sv.centerBound_nonneg su.centerBound
    have e : su.centerBound + 0 = su.centerBound := by ring1
    rwa [e] at h
  have hCbV : sv.centerBound ≤ su.centerBound + sv.centerBound := by
    have h := add_le_add_right_direct su.centerBound_nonneg sv.centerBound
    have e : (0 : Rational) + sv.centerBound = sv.centerBound := by ring1
    rwa [e] at h
  let D : Rational := sd.centerBound + 1
  have hDBound : ∀ k, (sd.sample k).re ^ 2 ≤ D ^ 2 := fun k => by
    have hB : (sd.sample k).re ^ 2 ≤ sd.centerBound := (re_sq_le_normSq _).trans (sd.sample_bounded k)
    have hLe : sd.centerBound ≤ D ^ 2 := by
      have h : 0 ≤ sd.centerBound ^ 2 + sd.centerBound + 1 :=
        add_nonneg_rat (add_nonneg_rat (sq_nonneg_direct _) sd.centerBound_nonneg) (by decide)
      have e : sd.centerBound ^ 2 + sd.centerBound + 1 = D ^ 2 - sd.centerBound := by dsimp only [D]; ring1
      rw [e] at h; exact le_of_sub_nonneg_direct h
    exact hB.trans hLe
  let La := denseEvalSqLipschitzBound F.realPart boxSpan
  let Lb := denseEvalSqLipschitzBound F.sqrtPart boxSpan
  have LaNonneg : 0 ≤ La := (denseHornerSqBounds_nonneg F.realPart boxSpan).2
  have LbNonneg : 0 ≤ Lb := (denseHornerSqBounds_nonneg F.sqrtPart boxSpan).2
  let L : Rational := 2 * (La + D ^ 2 * Lb)
  have LNonneg : 0 ≤ L :=
    mul_nonneg_direct (by decide) (add_nonneg_rat LaNonneg (mul_nonneg_direct (sq_nonneg_direct D) LbNonneg))
  have hStepSq : ∀ g : Rational, 0 < g → L * (2 * (g / (4 * (L + 1)))) ^ 2 ≤ (g / 2) ^ 2 := fun g hg => by
    have hL1Pos : 0 < L + 1 := add_pos_of_nonneg_of_pos_direct LNonneg (by decide)
    have hLLe : L ≤ (L + 1) ^ 2 := by
      have h : 0 ≤ L ^ 2 + L + 1 := add_nonneg_rat (add_nonneg_rat (sq_nonneg_direct L) LNonneg) (by decide)
      have e : L ^ 2 + L + 1 = (L + 1) ^ 2 - L := by ring1
      rw [e] at h; exact le_of_sub_nonneg_direct h
    have h1 := mul_le_mul_of_nonneg_right_direct hLLe (sq_nonneg_direct (2 * (g / (4 * (L + 1)))))
    have eR : (L + 1) ^ 2 * (2 * (g / (4 * (L + 1)))) ^ 2 = (g / 2) ^ 2 := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      have h4Inv : (4 * (L + 1))⁻¹ = (4 : Rational)⁻¹ * (L + 1)⁻¹ :=
        Fraction.Field.inv_mul_direct 4 (L + 1)
      rw [h4Inv]
      have h24 : (2 : Rational) ^ 2 * (4 : Rational)⁻¹ ^ 2 = (2 : Rational)⁻¹ ^ 2 := by decide
      calc (L + 1) ^ 2 * (2 * (g * ((4 : Rational)⁻¹ * (L + 1)⁻¹))) ^ 2
          = ((L + 1) * (L + 1)⁻¹) ^ 2 * (2 ^ 2 * (4 : Rational)⁻¹ ^ 2) * g ^ 2 := by ring1
        _ = 1 ^ 2 * (2 : Rational)⁻¹ ^ 2 * g ^ 2 := by
            rw [Fraction.Field.mul_inv_cancel _ hL1Pos.ne', h24]
        _ = (g * (2 : Rational)⁻¹) ^ 2 := by ring1
    rwa [eR] at h1
  let nudge {w : CoherentNamed} (wReal : NamedEquivalent w.name w.conj.name)
      (isRight ltTarget : Bool) (minIdx : Nat)
      (hCb : (RealProjection.source w).centerBound ≤ su.centerBound + sv.centerBound)
      (hSign : if ltTarget then Strict (F.evalCoherent spec.sqrtD w) t
               else Strict t (F.evalCoherent spec.sqrtD w)) :
      Σ (c : Rational),
        (if isRight then Strict (Coherence.exact (realPoint c)) w
         else Strict w (Coherence.exact (realPoint c))) ×
        (Σ (m : Nat), PLift (minIdx ≤ m ∧
          (if isRight then ((RealProjection.source w).sample m).re - c ≤ δMax
           else c - ((RealProjection.source w).sample m).re ≤ δMax))) ×
        (if ltTarget then Strict ((F.evalQuad spec.d (QuadRat.ofRat c)).toCoherent spec.sqrtD) t
         else Strict t ((F.evalQuad spec.d (QuadRat.ofRat c)).toCoherent spec.sqrtD)) := by
    let sw := RealProjection.source w
    have eqW := RealProjection.equivalent w wReal
    let eFaW := Evaluation.evaluate (gaussianPolynomial F.realPart) sw
    let eFbW := Evaluation.evaluate (gaussianPolynomial F.sqrtPart) sw
    have eqFW : NamedEquivalent (F.evalCoherent spec.sqrtD w).name
        (eFaW.add (sd.mul eFbW)).toApproximation.toNamed :=
      quadEvalStream_agrees spec F sw eqW
    let ⟨gSign, gSignPos, idxF, idxT, hSignBound⟩ :
        Σ (g : Rational), PLift (0 < g) × (idxF : Nat) × (idxT : Nat) ×
          PLift (∀ k1 k2, idxF ≤ k1 → idxT ≤ k2 →
            if ltTarget then g ≤ (st.sample k2).re -
              (F.realPart.eval (sw.sample k1).re + (sd.sample k1).re * F.sqrtPart.eval (sw.sample k1).re)
            else g ≤ (F.realPart.eval (sw.sample k1).re + (sd.sample k1).re * F.sqrtPart.eval (sw.sample k1).re) -
              (st.sample k2).re) := by
      cases ltTarget with
      | true =>
        let h1 := strict_replace_approx (eFaW.add (sd.mul eFbW)) st hSign eqFW eqT
        refine ⟨h1.gap, ⟨h1.positive⟩, h1.firstState, h1.secondState, ⟨fun k1 k2 hk1 hk2 => ?_⟩⟩
        have h := h1.lower ⟨k1, hk1, rfl⟩ ⟨k2, hk2, rfl⟩
        change h1.gap ≤ (st.sample k2).re - ((eFaW.add (sd.mul eFbW)).sample k1).re at h
        rw [(quadEvalStream_sample spec F sw (RealProjection.source_sample_im w) k1).1] at h
        exact h
      | false =>
        let h1 := strict_replace_approx st (eFaW.add (sd.mul eFbW)) hSign eqT eqFW
        refine ⟨h1.gap, ⟨h1.positive⟩, h1.secondState, h1.firstState, ⟨fun k1 k2 hk1 hk2 => ?_⟩⟩
        have h := h1.lower ⟨k2, hk2, rfl⟩ ⟨k1, hk1, rfl⟩
        change h1.gap ≤ ((eFaW.add (sd.mul eFbW)).sample k1).re - (st.sample k2).re at h
        rw [(quadEvalStream_sample spec F sw (RealProjection.source_sample_im w) k1).1] at h
        exact h
    let stepG : Rational := gSign / (4 * (L + 1))
    have stepGPos : 0 < stepG :=
      div_pos_direct gSignPos.down (mul_pos_direct (by decide) (add_pos_of_nonneg_of_pos_direct LNonneg (by decide)))
    let δ : Rational := min δMax stepG
    have δPos : 0 < δ := min_rat_lt δMaxPos stepGPos
    have δLeMax : δ ≤ δMax := min_rat_le_left δMax stepG
    have δLeStep : δ ≤ stepG := min_rat_le_right δMax stepG
    have δ2Pos : 0 < δ / 2 := div_pos_direct δPos (by decide)
    let kRef := sw.toApproximation.refineIndex 0 ((δ / 2) ^ 2) (pow_pos_direct δ2Pos 2)
    let m : Nat := Nat.max (Nat.max minIdx kRef) (Nat.max idxF idxT)
    have hKRefLe : kRef ≤ m := Nat.le_trans (nat_le_max_right minIdx kRef) (nat_le_max_left _ _)
    have hIdxFLe : idxF ≤ m := Nat.le_trans (nat_le_max_left idxF idxT) (nat_le_max_right _ _)
    have hIdxTLe : idxT ≤ m := Nat.le_trans (nat_le_max_right idxF idxT) (nat_le_max_right _ _)
    let c : Rational := if isRight then (sw.sample m).re - δ else (sw.sample m).re + δ
    have hSubHalf : ∀ x : Rational, x - x / 2 = x / 2 := fun x => by
      rw [Fraction.Field.div_eq_mul_inv_direct]
      have h2 : (2 : Rational)⁻¹ + (2 : Rational)⁻¹ = 1 := by decide
      calc x - x * (2 : Rational)⁻¹
          = x * ((2 : Rational)⁻¹ + (2 : Rational)⁻¹) - x * (2 : Rational)⁻¹ := by rw [h2]; ring1
        _ = x * (2 : Rational)⁻¹ := by ring1
    have hSampleClose : ∀ {k : Nat}, m ≤ k →
        -(δ / 2) ≤ (sw.sample k).re - (sw.sample m).re ∧ (sw.sample k).re - (sw.sample m).re ≤ δ / 2 := fun {k} hk => by
      have hQ : quarterRadius sw.errorScale m < (δ / 2) ^ 2 :=
        (quarterRadius_antitone sw.errorScale_nonneg hKRefLe).trans_lt
          (sw.toApproximation.refineIndex_accurate 0 ((δ / 2) ^ 2) (pow_pos_direct δ2Pos 2))
      exact Rat.Bounds.Square.signed_bounds_of_sq_le_sq δ2Pos.le
        ((re_sub_sq_le_basic_normSq (sw.sample k) (sw.sample m)).trans ((sw.later_close hk).trans hQ.le))
    have hDiffSq : ∀ {k : Nat}, m ≤ k → (c - (sw.sample k).re) ^ 2 ≤ (2 * δ) ^ 2 := fun {k} hk => by
      have ⟨hLo, hHi⟩ := hSampleClose hk
      have hHalfLe : δ / 2 ≤ δ := by
        have h1 := sub_le_sub_left_direct δ2Pos.le δ
        rw [hSubHalf] at h1
        have e : δ - 0 = δ := by ring1
        rw [e] at h1; exact h1
      have hLe2δ : δ + δ / 2 ≤ 2 * δ := by
        have h := add_le_add_left_rat hHalfLe δ
        have eR : δ + δ = 2 * δ := by ring1
        rw [eR] at h; exact h
      have hBound2 : -(2 * δ) ≤ c - (sw.sample k).re ∧ c - (sw.sample k).re ≤ 2 * δ := by
        cases isRight with
        | false =>
          dsimp only [c]
          have hLow : -(2 * δ) ≤ ((sw.sample m).re + δ) - (sw.sample k).re := by
            have h1 := sub_le_sub_left_direct hHi δ
            rw [hSubHalf] at h1
            have e : δ - ((sw.sample k).re - (sw.sample m).re) = ((sw.sample m).re + δ) - (sw.sample k).re := by ring1
            rw [e] at h1
            have hNeg : -(2 * δ) ≤ 0 := by
              have h := neg_le_neg_direct (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) δPos.le)
              have e0 : -(0 : Rational) = 0 := by decide
              rwa [e0] at h
            exact (hNeg.trans δ2Pos.le).trans h1
          have hUp : ((sw.sample m).re + δ) - (sw.sample k).re ≤ 2 * δ := by
            have h1 := sub_le_sub_left_direct hLo δ
            have eL : δ - ((sw.sample k).re - (sw.sample m).re) = ((sw.sample m).re + δ) - (sw.sample k).re := by ring1
            have eR : δ - -(δ / 2) = δ + δ / 2 := by ring1
            rw [eL, eR] at h1
            exact h1.trans hLe2δ
          exact ⟨hLow, hUp⟩
        | true =>
          dsimp only [c]
          have hLow : -(2 * δ) ≤ ((sw.sample m).re - δ) - (sw.sample k).re := by
            have h1 := sub_le_sub_right_direct (neg_le_neg_direct hHi) δ
            have eL : -(δ / 2) - δ = -(δ + δ / 2) := by ring1
            have eR : -((sw.sample k).re - (sw.sample m).re) - δ = ((sw.sample m).re - δ) - (sw.sample k).re := by ring1
            rw [eL, eR] at h1
            exact (neg_le_neg_direct hLe2δ).trans h1
          have hUp : ((sw.sample m).re - δ) - (sw.sample k).re ≤ 2 * δ := by
            have h1 := sub_le_sub_right_direct (neg_le_neg_direct hLo) δ
            have eL : -((sw.sample k).re - (sw.sample m).re) - δ = ((sw.sample m).re - δ) - (sw.sample k).re := by ring1
            have eR : -(-(δ / 2)) - δ = -(δ / 2) := by
              have e : -(-(δ / 2)) - δ = -(δ - δ / 2) := by ring1
              rw [e, hSubHalf]
            rw [eL, eR] at h1
            have hNeg : -(δ / 2) ≤ 0 := by
              have h := neg_le_neg_direct δ2Pos.le
              have e0 : -(0 : Rational) = 0 := by decide
              rwa [e0] at h
            exact (h1.trans hNeg).trans (mul_nonneg_direct (by decide) δPos.le)
          exact ⟨hLow, hUp⟩
      exact sq_le_sq_of_signed_bounds hBound2.1 hBound2.2
    have hInBoxC : boxSpan.Contains c := by
      have hB := hBoxGen sw hCb m δ δPos δLeMax
      cases isRight with
      | false => exact hB.2.1
      | true => exact hB.2.2
    have hErrBound : ∀ {k : Nat}, m ≤ k →
        let err := (F.realPart.eval c + (sd.sample k).re * F.sqrtPart.eval c) -
          (F.realPart.eval (sw.sample k).re + (sd.sample k).re * F.sqrtPart.eval (sw.sample k).re);
        -(gSign / 2) ≤ err ∧ err ≤ gSign / 2 := fun {k} hk => by
      have hInK : boxSpan.Contains (sw.sample k).re := (hBoxGen sw hCb k δ δPos δLeMax).1
      have hLip := quadEval_lip_sq F boxSpan hInBoxC hInK (hDBound k)
      have h2δLe : (2 * δ) ^ 2 ≤ (2 * (gSign / (4 * (L + 1)))) ^ 2 :=
        pow_le_pow_direct (mul_nonneg_direct (by decide) δPos.le)
          (mul_le_mul_of_nonneg_left_direct δLeStep (by decide)) 2
      have hSqLe := hLip.trans ((mul_le_mul_of_nonneg_left_direct ((hDiffSq hk).trans h2δLe) LNonneg).trans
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
    let sc := GeometricApproximation.exact (realPoint c)
    let eFaC := Evaluation.evaluate (gaussianPolynomial F.realPart) sc
    let eFbC := Evaluation.evaluate (gaussianPolynomial F.sqrtPart) sc
    have eqFC : NamedEquivalent ((F.evalQuad spec.d (QuadRat.ofRat c)).toCoherent spec.sqrtD).name
        (eFaC.add (sd.mul eFbC)).toApproximation.toNamed :=
      (evalCoherent_ofRat spec F c).symm.trans
        (quadEvalStream_agrees spec F sc (CoherentEvaluation.exact_agrees _))
    have hCSample : ∀ k, ((eFaC.add (sd.mul eFbC)).sample k).re =
        F.realPart.eval c + (sd.sample k).re * F.sqrtPart.eval c := fun k =>
      (quadEvalStream_sample spec F sc (fun _ => rfl) k).1
    have hSignC : if ltTarget then Strict ((F.evalQuad spec.d (QuadRat.ofRat c)).toCoherent spec.sqrtD) t
                  else Strict t ((F.evalQuad spec.d (QuadRat.ofRat c)).toCoherent spec.sqrtD) := by
      cases ltTarget with
      | true =>
        have hSt : Strict (CoherentNamed.ofApproximation (eFaC.add (sd.mul eFbC)).toApproximation)
            (CoherentNamed.ofApproximation st.toApproximation) :=
          { firstState := m
            firstPersists := fun ⟨k, _, hk⟩ => ⟨k, Nat.zero_le k, hk⟩
            secondState := m
            secondPersists := fun ⟨k, _, hk⟩ => ⟨k, Nat.zero_le k, hk⟩
            gap := gSign / 2
            positive := div_pos_direct gSignPos.down (by decide)
            lower := fun {vx vy} hvx hvy => by
              obtain ⟨k1, hk1, hvxEq⟩ := hvx; obtain ⟨k2, hk2, hvyEq⟩ := hvy
              have hGap := hSignBound.down k1 k2 (Nat.le_trans hIdxFLe hk1) (Nat.le_trans hIdxTLe hk2)
              have hErr := (hErrBound hk1).2
              have hSub := sub_le_sub_direct hGap hErr
              rw [hSubHalf] at hSub
              have eR : ((st.sample k2).re -
                  (F.realPart.eval (sw.sample k1).re + (sd.sample k1).re * F.sqrtPart.eval (sw.sample k1).re)) -
                  ((F.realPart.eval c + (sd.sample k1).re * F.sqrtPart.eval c) -
                    (F.realPart.eval (sw.sample k1).re + (sd.sample k1).re * F.sqrtPart.eval (sw.sample k1).re)) =
                  (st.sample k2).re - (F.realPart.eval c + (sd.sample k1).re * F.sqrtPart.eval c) := by ring1
              rw [eR] at hSub; rw [hvxEq, hvyEq]
              change gSign / 2 ≤ (st.sample k2).re - ((eFaC.add (sd.mul eFbC)).sample k1).re
              rw [hCSample k1]; exact hSub }
        exact strict_replace_both hSt eqFC.symm eqT.symm
      | false =>
        have hSt : Strict (CoherentNamed.ofApproximation st.toApproximation)
            (CoherentNamed.ofApproximation (eFaC.add (sd.mul eFbC)).toApproximation) :=
          { firstState := m
            firstPersists := fun ⟨k, _, hk⟩ => ⟨k, Nat.zero_le k, hk⟩
            secondState := m
            secondPersists := fun ⟨k, _, hk⟩ => ⟨k, Nat.zero_le k, hk⟩
            gap := gSign / 2
            positive := div_pos_direct gSignPos.down (by decide)
            lower := fun {vx vy} hvx hvy => by
              obtain ⟨k2, hk2, hvxEq⟩ := hvx; obtain ⟨k1, hk1, hvyEq⟩ := hvy
              have hGap := hSignBound.down k1 k2 (Nat.le_trans hIdxFLe hk1) (Nat.le_trans hIdxTLe hk2)
              have hErr := (hErrBound hk1).1
              have hAdd := add_le_add_direct hGap hErr
              have eL : gSign + -(gSign / 2) = gSign / 2 := by
                have e : gSign + -(gSign / 2) = gSign - gSign / 2 := by ring1
                rw [e, hSubHalf]
              have eR : ((F.realPart.eval (sw.sample k1).re + (sd.sample k1).re * F.sqrtPart.eval (sw.sample k1).re) -
                  (st.sample k2).re) +
                  ((F.realPart.eval c + (sd.sample k1).re * F.sqrtPart.eval c) -
                    (F.realPart.eval (sw.sample k1).re + (sd.sample k1).re * F.sqrtPart.eval (sw.sample k1).re)) =
                  (F.realPart.eval c + (sd.sample k1).re * F.sqrtPart.eval c) - (st.sample k2).re := by ring1
              rw [eL, eR] at hAdd; rw [hvxEq, hvyEq]
              change gSign / 2 ≤ ((eFaC.add (sd.mul eFbC)).sample k1).re - (st.sample k2).re
              rw [hCSample k1]; exact hAdd }
        exact strict_replace_both hSt eqT.symm eqFC.symm
    exact ⟨c, hOrder, hCloseM, hSignC⟩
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
  match signs with
  | .inl ⟨hULt, hVGt⟩ =>
    let ⟨a, hULtA, ⟨mU, ⟨hmU, hAClose⟩⟩, hSignA⟩ := nudge uReal false true uvP.firstState hCbU hULt
    let ⟨b, hBLtV, ⟨mV, ⟨hmV, hBClose⟩⟩, hSignB⟩ := nudge vReal true false uvP.secondState hCbV hVGt
    have hAB : a < b := hALtB hmU hmV hAClose hBClose
    exact ⟨⟨a, b, hAB.le⟩, hULtA, hBLtV, .inl ⟨hSignA, hSignB⟩⟩
  | .inr ⟨hUGt, hVLt⟩ =>
    let ⟨a, hULtA, ⟨mU, ⟨hmU, hAClose⟩⟩, hSignA⟩ := nudge uReal false false uvP.firstState hCbU hUGt
    let ⟨b, hBLtV, ⟨mV, ⟨hmV, hBClose⟩⟩, hSignB⟩ := nudge vReal true true uvP.secondState hCbV hVLt
    have hAB : a < b := hALtB hmU hmV hAClose hBClose
    exact ⟨⟨a, b, hAB.le⟩, hULtA, hBLtV, .inr ⟨hSignA, hSignB⟩⟩

set_option genInjectivity false in
/-- State of constructive bisection for `F(x) ≃ t` inside a rational bracket `orig`. -/
private inductive QuadBisectState (spec : QuadSpec) (F : QuadPoly) (t : CoherentNamed) (orig : Bounds) : Type where
  | exact (point : Rational) (contained : orig.Contains point)
      (hit : NamedEquivalent ((F.evalQuad spec.d (QuadRat.ofRat point)).toCoherent spec.sqrtD).name t.name) :
      QuadBisectState spec F t orig
  | bracket (span : Bounds) (sub : orig.lower ≤ span.lower ∧ span.upper ≤ orig.upper)
      (signs : QuadSignPair spec F t span) :
      QuadBisectState spec F t orig

constructive_injectivity QuadBisectState

private def QuadBisectState.point {spec : QuadSpec} {F : QuadPoly} {t : CoherentNamed} {orig : Bounds} :
    QuadBisectState spec F t orig → Rational
  | .exact q _ _ => q
  | .bracket s _ _ => s.lower

private theorem QuadBisectState.point_in {spec : QuadSpec} {F : QuadPoly} {t : CoherentNamed} {orig : Bounds}
    (st : QuadBisectState spec F t orig) : orig.Contains st.point := by
  cases st with
  | exact _ h _ => exact h
  | bracket s sub _ => exact ⟨sub.1, s.valid.trans sub.2⟩

private def QuadBisectState.width {spec : QuadSpec} {F : QuadPoly} {t : CoherentNamed} {orig : Bounds} :
    QuadBisectState spec F t orig → Rational
  | .exact _ _ _ => 0
  | .bracket s _ _ => s.upper - s.lower

private def quadBisectStep (spec : QuadSpec) (F : QuadPoly) {t : CoherentNamed}
    (tOwner : Sidecar t) (tReal : NamedEquivalent t.name t.conj.name) {orig : Bounds} :
    QuadBisectState spec F t orig → QuadBisectState spec F t orig
  | .exact q h hit => .exact q h hit
  | .bracket s sub signs =>
    let mid : Rational := (s.lower + s.upper) / 2
    have hHalf : (s.upper - mid) = (s.upper - s.lower) / 2 ∧ (mid - s.lower) = (s.upper - s.lower) / 2 := by
      dsimp only [mid]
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
    have hWNonneg : 0 ≤ (s.upper - s.lower) / 2 := div_nonneg_direct (sub_nonneg_rat s.valid) (by decide)
    have hLoLeMid : s.lower ≤ mid := by
      have h := add_le_add_left_rat hWNonneg s.lower
      have eL : s.lower + 0 = s.lower := by ring1
      have eR : s.lower + (s.upper - s.lower) / 2 = mid := by rw [← hHalf.2]; ring1
      rwa [eL, eR] at h
    have hMidLeHi : mid ≤ s.upper := by
      have h := sub_le_sub_left_direct hWNonneg s.upper
      have eR : s.upper - 0 = s.upper := by ring1
      have eL : s.upper - (s.upper - s.lower) / 2 = mid := by rw [← hHalf.1]; ring1
      rwa [eL, eR] at h
    let midVal := F.evalQuad spec.d (QuadRat.ofRat mid)
    match (Sidecar.compareOrder (midVal.toSidecar spec.sqrtDOwner) tOwner
      (midVal.toCoherent_real spec) tReal).order with
    | .inl eq => .exact mid ⟨sub.1.trans hLoLeMid, hMidLeHi.trans sub.2⟩ eq
    | .inr (.inl lt) =>
      match signs with
      | .inl ⟨_, hiGt⟩ => .bracket ⟨mid, s.upper, hMidLeHi⟩ ⟨sub.1.trans hLoLeMid, sub.2⟩ (.inl ⟨lt, hiGt⟩)
      | .inr ⟨loGt, _⟩ => .bracket ⟨s.lower, mid, hLoLeMid⟩ ⟨sub.1, hMidLeHi.trans sub.2⟩ (.inr ⟨loGt, lt⟩)
    | .inr (.inr gt) =>
      match signs with
      | .inl ⟨loLt, _⟩ => .bracket ⟨s.lower, mid, hLoLeMid⟩ ⟨sub.1, hMidLeHi.trans sub.2⟩ (.inl ⟨loLt, gt⟩)
      | .inr ⟨_, hiLt⟩ => .bracket ⟨mid, s.upper, hMidLeHi⟩ ⟨sub.1.trans hLoLeMid, sub.2⟩ (.inr ⟨gt, hiLt⟩)

private def quadBisectIter (spec : QuadSpec) (F : QuadPoly) {t : CoherentNamed}
    (tOwner : Sidecar t) (tReal : NamedEquivalent t.name t.conj.name) {orig : Bounds}
    (init : QuadBisectState spec F t orig) : Nat → QuadBisectState spec F t orig
  | 0 => init
  | k + 1 => quadBisectStep spec F tOwner tReal (quadBisectIter spec F tOwner tReal init k)

private theorem quadBisectStep_contains_later (spec : QuadSpec) (F : QuadPoly) {t : CoherentNamed}
    (tOwner : Sidecar t) (tReal : NamedEquivalent t.name t.conj.name) {orig : Bounds}
    (st : QuadBisectState spec F t orig) :
    match st with
    | .exact q _ _ => (quadBisectStep spec F tOwner tReal st).point = q ∧
        (quadBisectStep spec F tOwner tReal st).width = 0
    | .bracket s _ _ =>
      let st' := quadBisectStep spec F tOwner tReal st
      s.Contains st'.point ∧
      st'.width ≤ (s.upper - s.lower) / 2 ∧
      (match st' with
       | .exact _ _ _ => True
       | .bracket s' _ _ => s.lower ≤ s'.lower ∧ s'.upper ≤ s.upper) := by
  cases st with
  | exact q hc hit => exact ⟨rfl, rfl⟩
  | bracket s sub signs =>
    dsimp only [quadBisectStep]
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
    have hWNonneg : 0 ≤ (s.upper - s.lower) / 2 := div_nonneg_direct (sub_nonneg_rat s.valid) (by decide)
    have hLoLeMid : s.lower ≤ (s.lower + s.upper) / 2 := by
      have h := add_le_add_left_rat hWNonneg s.lower
      have eL : s.lower + 0 = s.lower := by ring1
      have eR : s.lower + (s.upper - s.lower) / 2 = (s.lower + s.upper) / 2 := by rw [← hHalf.2]; ring1
      rwa [eL, eR] at h
    have hMidLeHi : (s.lower + s.upper) / 2 ≤ s.upper := by
      have h := sub_le_sub_left_direct hWNonneg s.upper
      have eR : s.upper - 0 = s.upper := by ring1
      have eL : s.upper - (s.upper - s.lower) / 2 = (s.lower + s.upper) / 2 := by rw [← hHalf.1]; ring1
      rwa [eL, eR] at h
    let midVal := F.evalQuad spec.d (QuadRat.ofRat ((s.lower + s.upper) / 2))
    cases hCmp : (Sidecar.compareOrder (midVal.toSidecar spec.sqrtDOwner) tOwner
      (midVal.toCoherent_real spec) tReal).order with
    | inl eq => exact ⟨⟨hLoLeMid, hMidLeHi⟩, hWNonneg, trivial⟩
    | inr dir =>
      cases dir with
      | inl lt =>
        cases signs with
        | inl _ =>
          refine ⟨⟨hLoLeMid, hMidLeHi⟩, ?_, hLoLeMid, le_refl _⟩
          change s.upper - (s.lower + s.upper) / 2 ≤ (s.upper - s.lower) / 2; rw [hHalf.1]
        | inr _ =>
          refine ⟨⟨le_refl _, s.valid⟩, ?_, le_refl _, hMidLeHi⟩
          change (s.lower + s.upper) / 2 - s.lower ≤ (s.upper - s.lower) / 2; rw [hHalf.2]
      | inr gt =>
        cases signs with
        | inl _ =>
          refine ⟨⟨le_refl _, s.valid⟩, ?_, le_refl _, hMidLeHi⟩
          change (s.lower + s.upper) / 2 - s.lower ≤ (s.upper - s.lower) / 2; rw [hHalf.2]
        | inr _ =>
          refine ⟨⟨hLoLeMid, hMidLeHi⟩, ?_, hLoLeMid, le_refl _⟩
          change s.upper - (s.lower + s.upper) / 2 ≤ (s.upper - s.lower) / 2; rw [hHalf.1]

private theorem quadBisectIter_invariants (spec : QuadSpec) (F : QuadPoly) {t : CoherentNamed}
    (tOwner : Sidecar t) (tReal : NamedEquivalent t.name t.conj.name) {orig : Bounds}
    (init : QuadBisectState spec F t orig) :
    ∀ k : Nat,
      (∀ j, k ≤ j →
        ((quadBisectIter spec F tOwner tReal init j).point -
         (quadBisectIter spec F tOwner tReal init k).point) ^ 2 ≤
          quarterRadius (init.width ^ 2) k) ∧
      (quadBisectIter spec F tOwner tReal init k).width ^ 2 ≤ quarterRadius (init.width ^ 2) k ∧
      (∀ j, k ≤ j → match quadBisectIter spec F tOwner tReal init k with
        | .exact q _ _ => (quadBisectIter spec F tOwner tReal init j).point = q
        | .bracket s _ _ => s.Contains (quadBisectIter spec F tOwner tReal init j).point) := by
  have hShift : ∀ (n : Nat) (s0 : QuadBisectState spec F t orig),
      quadBisectIter spec F tOwner tReal s0 (n + 1) =
        quadBisectIter spec F tOwner tReal (quadBisectStep spec F tOwner tReal s0) n := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ p ih =>
      intro s0
      change quadBisectStep spec F tOwner tReal (quadBisectIter spec F tOwner tReal s0 (p + 1)) =
        quadBisectStep spec F tOwner tReal
          (quadBisectIter spec F tOwner tReal (quadBisectStep spec F tOwner tReal s0) p)
      rw [ih s0]
  have hAddIter : ∀ (k d : Nat) (s0 : QuadBisectState spec F t orig),
      quadBisectIter spec F tOwner tReal s0 (k + d) =
        quadBisectIter spec F tOwner tReal (quadBisectIter spec F tOwner tReal s0 k) d := by
    intro k d s0; induction d with
    | zero => rfl
    | succ p ih =>
      change quadBisectStep spec F tOwner tReal (quadBisectIter spec F tOwner tReal s0 (k + p)) =
        quadBisectStep spec F tOwner tReal
          (quadBisectIter spec F tOwner tReal (quadBisectIter spec F tOwner tReal s0 k) p)
      rw [ih]
  have hContains : ∀ (j : Nat) (st : QuadBisectState spec F t orig),
      match st with
      | .exact q _ _ => (quadBisectIter spec F tOwner tReal st j).point = q
      | .bracket s _ _ => s.Contains (quadBisectIter spec F tOwner tReal st j).point := by
    intro j; induction j with
    | zero =>
      intro st; cases st with
      | exact _ _ _ => rfl
      | bracket s _ _ => exact ⟨le_refl _, s.valid⟩
    | succ m ih =>
      intro st
      rw [hShift m st]
      have hStep := quadBisectStep_contains_later spec F tOwner tReal st
      cases st with
      | exact q hc hit => exact ih (.exact q hc hit)
      | bracket s sub signs =>
        dsimp only at hStep
        have hIh := ih (quadBisectStep spec F tOwner tReal (.bracket s sub signs))
        cases hNext : quadBisectStep spec F tOwner tReal (.bracket s sub signs) with
        | exact q' hc' hit' => rw [hNext] at hStep hIh; rw [hIh]; exact hStep.1
        | bracket s' sub' signs' => rw [hNext] at hStep hIh; exact ⟨hStep.2.2.1.trans hIh.1, hIh.2.trans hStep.2.2.2⟩
  have hWidth : ∀ (k : Nat) (st : QuadBisectState spec F t orig),
      (quadBisectIter spec F tOwner tReal st k).width ^ 2 ≤ quarterRadius (st.width ^ 2) k := by
    intro k; induction k with
    | zero =>
      intro st
      change st.width ^ 2 ≤ quarterRadius (st.width ^ 2) 0
      rw [quarterRadius_eq_mul_pow, pow_zero, mul_one]
    | succ m ih =>
      intro st
      have hStep := quadBisectStep_contains_later spec F tOwner tReal (quadBisectIter spec F tOwner tReal st m)
      have hWLe : (quadBisectIter spec F tOwner tReal st (m + 1)).width ^ 2 ≤
          ((quadBisectIter spec F tOwner tReal st m).width / 2) ^ 2 := by
        change (quadBisectStep spec F tOwner tReal (quadBisectIter spec F tOwner tReal st m)).width ^ 2 ≤ _
        cases hM : quadBisectIter spec F tOwner tReal st m with
        | exact _ _ _ =>
          rw [hM] at hStep; rw [hStep.2]
          change (0 : Rational) ^ 2 ≤ ((0 : Rational) / 2) ^ 2; decide +kernel
        | bracket s sub signs =>
          rw [hM] at hStep
          have hNonneg : 0 ≤ (quadBisectStep spec F tOwner tReal (.bracket s sub signs)).width := by
            cases quadBisectStep spec F tOwner tReal (.bracket s sub signs) with
            | exact _ _ _ => exact le_refl _
            | bracket s' _ _ => exact sub_nonneg_rat s'.valid
          exact pow_le_pow_direct hNonneg hStep.2.1 2
      have eQuarter : ((quadBisectIter spec F tOwner tReal st m).width / 2) ^ 2 =
          (quadBisectIter spec F tOwner tReal st m).width ^ 2 / 4 := by
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
        have h24 : (2 : Rational)⁻¹ ^ 2 = (4 : Rational)⁻¹ := by decide
        calc ((quadBisectIter spec F tOwner tReal st m).width * (2 : Rational)⁻¹) ^ 2
            = (quadBisectIter spec F tOwner tReal st m).width ^ 2 * (2 : Rational)⁻¹ ^ 2 := by ring1
          _ = (quadBisectIter spec F tOwner tReal st m).width ^ 2 * (4 : Rational)⁻¹ := by rw [h24]
      rw [eQuarter] at hWLe
      have hPrev : (quadBisectIter spec F tOwner tReal st m).width ^ 2 / 4 ≤ quarterRadius (st.width ^ 2) m / 4 := by
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
        exact mul_le_mul_of_nonneg_right_direct (ih st) (by decide : (0 : Rational) ≤ (4 : Rational)⁻¹)
      have hQSucc : quarterRadius (st.width ^ 2) m / 4 = quarterRadius (st.width ^ 2) (m + 1) := by
        rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, Fraction.Field.div_eq_mul_inv_direct, pow_succ]
        have hInv : ((1 : Rational) / 4) = (4 : Rational)⁻¹ := by decide
        rw [hInv]; ring1
      rw [hQSucc] at hPrev
      exact hWLe.trans hPrev
  intro k
  have hContJ : ∀ j, k ≤ j → match quadBisectIter spec F tOwner tReal init k with
      | .exact q _ _ => (quadBisectIter spec F tOwner tReal init j).point = q
      | .bracket s _ _ => s.Contains (quadBisectIter spec F tOwner tReal init j).point := fun j hkj => by
    have hEq : k + (j - k) = j := Nat.add_sub_of_le hkj
    have hA := hAddIter k (j - k) init
    rw [hEq] at hA
    rw [hA]
    exact hContains (j - k) (quadBisectIter spec F tOwner tReal init k)
  refine ⟨fun j hkj => ?_, hWidth k init, hContJ⟩
  have hC := hContJ j hkj
  have hW := hWidth k init
  cases hSt : quadBisectIter spec F tOwner tReal init k with
  | exact q hc hit =>
    rw [hSt] at hC
    change ((quadBisectIter spec F tOwner tReal init j).point - q) ^ 2 ≤ _
    rw [hC]
    have e0 : (q - q) ^ 2 = 0 := by ring1
    rw [e0]; exact quarterRadius_nonneg (sq_nonneg_direct init.width) k
  | bracket s sub signs =>
    rw [hSt] at hC hW
    change ((quadBisectIter spec F tOwner tReal init j).point - s.lower) ^ 2 ≤ _
    have hNonneg : 0 ≤ (quadBisectIter spec F tOwner tReal init j).point - s.lower := sub_nonneg_rat hC.1
    have hLeW : (quadBisectIter spec F tOwner tReal init j).point - s.lower ≤ s.upper - s.lower :=
      sub_le_sub_right_direct hC.2 s.lower
    exact (pow_le_pow_direct hNonneg hLeW 2).trans hW

private def quadBisectSource (spec : QuadSpec) (F : QuadPoly) {t : CoherentNamed}
    (tOwner : Sidecar t) (tReal : NamedEquivalent t.name t.conj.name) (span : Bounds)
    (innerSigns : QuadSignPair spec F t span) : GeometricApproximation :=
  let init : QuadBisectState spec F t span := .bracket span ⟨le_refl _, le_refl _⟩ innerSigns
  let seq (k : Nat) : QuadBisectState spec F t span := quadBisectIter spec F tOwner tReal init k
  have hInv := quadBisectIter_invariants spec F tOwner tReal init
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
      rw [e]; exact (hInv i).1 j hij
    centerBound := cBound
    centerBound_nonneg := cBoundNonneg
    sample_bounded := hPtBound }

/-- Prove `F.evalCoherent spec.sqrtD r ≃ t` for the bisection limit `r`. -/
private def quadBisectImageEq (spec : QuadSpec) (F : QuadPoly) {t : CoherentNamed}
    (tOwner : Sidecar t) (tReal : NamedEquivalent t.name t.conj.name) (span : Bounds)
    (innerSigns : QuadSignPair spec F t span) :
    let r := CoherentNamed.ofApproximation (quadBisectSource spec F tOwner tReal span innerSigns).toApproximation
    NamedEquivalent (F.evalCoherent spec.sqrtD r).name t.name := by
  intro r
  let init : QuadBisectState spec F t span := .bracket span ⟨le_refl _, le_refl _⟩ innerSigns
  let seq (k : Nat) : QuadBisectState spec F t span := quadBisectIter spec F tOwner tReal init k
  have hInv := quadBisectIter_invariants spec F tOwner tReal init
  let src := quadBisectSource spec F tOwner tReal span innerSigns
  let sd := RealProjection.source spec.sqrtD
  let st := RealProjection.source t
  have eqT := RealProjection.equivalent t tReal
  let eFa := Evaluation.evaluate (gaussianPolynomial F.realPart) src
  let eFb := Evaluation.evaluate (gaussianPolynomial F.sqrtPart) src
  let eF := eFa.add (sd.mul eFb)
  have eqFR : NamedEquivalent (F.evalCoherent spec.sqrtD r).name eF.toApproximation.toNamed :=
    quadEvalStream_agrees spec F src (NamedEquivalent.refl _)
  let D : Rational := sd.centerBound + 1
  have hDBound : ∀ k, (sd.sample k).re ^ 2 ≤ D ^ 2 := fun k => by
    have hB : (sd.sample k).re ^ 2 ≤ sd.centerBound := (re_sq_le_normSq _).trans (sd.sample_bounded k)
    have hLe : sd.centerBound ≤ D ^ 2 := by
      have h : 0 ≤ sd.centerBound ^ 2 + sd.centerBound + 1 :=
        add_nonneg_rat (add_nonneg_rat (sq_nonneg_direct _) sd.centerBound_nonneg) (by decide)
      have e : sd.centerBound ^ 2 + sd.centerBound + 1 = D ^ 2 - sd.centerBound := by dsimp only [D]; ring1
      rw [e] at h; exact le_of_sub_nonneg_direct h
    exact hB.trans hLe
  let La := denseEvalSqLipschitzBound F.realPart span
  let Lb := denseEvalSqLipschitzBound F.sqrtPart span
  have LaNonneg : 0 ≤ La := (denseHornerSqBounds_nonneg F.realPart span).2
  have LbNonneg : 0 ≤ Lb := (denseHornerSqBounds_nonneg F.sqrtPart span).2
  let L : Rational := 2 * (La + D ^ 2 * Lb)
  have LNonneg : 0 ≤ L :=
    mul_nonneg_direct (by decide) (add_nonneg_rat LaNonneg (mul_nonneg_direct (sq_nonneg_direct D) LbNonneg))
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
    { compare := fun lStart rStart eps epsPos => by
        let scale : Rational := (L + 1) * init.width ^ 2
        have scaleNonneg : 0 ≤ scale :=
          mul_nonneg_direct (add_nonneg_rat LNonneg (by decide)) (sq_nonneg_direct _)
        have eps8Pos : 0 < eps / 8 := div_pos_direct epsPos (by decide)
        have eps32Pos : 0 < eps / 32 := div_pos_direct epsPos (by decide)
        let kW := Approximation.Rational.Geometric.Search.firstQuarterBelow scale 0 (eps / 8)
        let kEF := eF.toApproximation.refineIndex 0 (eps / 32) eps32Pos
        let kT := st.toApproximation.refineIndex 0 (eps / 32) eps32Pos
        let k0 : Nat := Nat.max (Nat.max lStart rStart) (Nat.max kW (Nat.max kEF kT))
        have hKWLe : kW ≤ k0 := Nat.le_trans (nat_le_max_left _ _) (nat_le_max_right _ _)
        have hKEFLe : kEF ≤ k0 :=
          Nat.le_trans (nat_le_max_left _ _) (Nat.le_trans (nat_le_max_right _ _) (nat_le_max_right _ _))
        have hKTLe : kT ≤ k0 :=
          Nat.le_trans (nat_le_max_right _ _) (Nat.le_trans (nat_le_max_right _ _) (nat_le_max_right _ _))
        let ⟨m, hmGe, hCloseM⟩ :
            Σ (m : Nat), PLift (k0 ≤ m) × PLift (normSq (eF.sample m - st.sample m) ≤ eps / 8) := by
          cases hSeq : seq k0 with
          | exact q hc hit =>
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
            let cmp := eqHit.compare k0 k0 (eps / 8) eps8Pos
            let m := Nat.max cmp.leftIndex cmp.rightIndex
            have hMGe : k0 ≤ m := Nat.le_trans cmp.left_ge (nat_le_max_left _ _)
            have hSeqM : (seq m).point = q := by
              have hC := (hInv k0).2.2 m hMGe
              dsimp only [seq] at hSeq
              rw [hSeq] at hC; exact hC
            refine ⟨m, ⟨hMGe⟩, ⟨?_⟩⟩
            have hClose := cmp.close (nat_le_max_left cmp.leftIndex cmp.rightIndex)
              (nat_le_max_right cmp.leftIndex cmp.rightIndex)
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
            let ⟨m, hmGe, hSignPair⟩ :
                Σ (m : Nat), PLift (k0 ≤ m) ×
                  PLift (let fLo := F.realPart.eval s.lower +
                           (sd.sample m).re * F.sqrtPart.eval s.lower - (st.sample m).re
                         let fHi := F.realPart.eval s.upper +
                           (sd.sample m).re * F.sqrtPart.eval s.upper - (st.sample m).re
                         (fLo ≤ 0 ∧ 0 ≤ fHi) ∨ (fHi ≤ 0 ∧ 0 ≤ fLo)) := by
              cases sSigns with
              | inl p =>
                let h1 := strict_replace_approx (evalAt s.lower) st p.1 (eqAt s.lower) eqT
                let h2 := strict_replace_approx st (evalAt s.upper) p.2 eqT (eqAt s.upper)
                let m12 := Nat.max (Nat.max h1.firstState h1.secondState) (Nat.max h2.firstState h2.secondState)
                let m := Nat.max k0 m12
                have hm1 : Nat.max h1.firstState h1.secondState ≤ m :=
                  Nat.le_trans (nat_le_max_left _ _) (nat_le_max_right _ _)
                have hm2 : Nat.max h2.firstState h2.secondState ≤ m :=
                  Nat.le_trans (nat_le_max_right _ _) (nat_le_max_right _ _)
                refine ⟨m, ⟨nat_le_max_left _ _⟩, ⟨Or.inl ⟨?_, ?_⟩⟩⟩
                · have h := h1.lower
                    ⟨m, Nat.le_trans (nat_le_max_left _ _) hm1, rfl⟩
                    ⟨m, Nat.le_trans (nat_le_max_right _ _) hm1, rfl⟩
                  change h1.gap ≤ (st.sample m).re - ((evalAt s.lower).sample m).re at h
                  have hSamp := (quadEvalStream_sample spec F
                    (GeometricApproximation.exact (realPoint s.lower)) (fun _ => rfl) m).1
                  rw [hSamp] at h
                  have hPos := h1.positive.le.trans h
                  have hNeg := neg_le_neg_direct hPos
                  change -((st.sample m).re -
                    (F.realPart.eval s.lower + (sd.sample m).re * F.sqrtPart.eval s.lower)) ≤ -(0 : Rational) at hNeg
                  have e0 : -(0 : Rational) = 0 := by decide
                  have eR : -((st.sample m).re -
                      (F.realPart.eval s.lower + (sd.sample m).re * F.sqrtPart.eval s.lower)) =
                      F.realPart.eval s.lower +
                        (sd.sample m).re * F.sqrtPart.eval s.lower - (st.sample m).re := by ring1
                  rwa [e0, eR] at hNeg
                · have h := h2.lower
                    ⟨m, Nat.le_trans (nat_le_max_left _ _) hm2, rfl⟩
                    ⟨m, Nat.le_trans (nat_le_max_right _ _) hm2, rfl⟩
                  change h2.gap ≤ ((evalAt s.upper).sample m).re - (st.sample m).re at h
                  have hSamp := (quadEvalStream_sample spec F
                    (GeometricApproximation.exact (realPoint s.upper)) (fun _ => rfl) m).1
                  rw [hSamp] at h
                  exact h2.positive.le.trans h
              | inr p =>
                let h1 := strict_replace_approx st (evalAt s.lower) p.1 eqT (eqAt s.lower)
                let h2 := strict_replace_approx (evalAt s.upper) st p.2 (eqAt s.upper) eqT
                let m12 := Nat.max (Nat.max h1.firstState h1.secondState) (Nat.max h2.firstState h2.secondState)
                let m := Nat.max k0 m12
                have hm1 : Nat.max h1.firstState h1.secondState ≤ m :=
                  Nat.le_trans (nat_le_max_left _ _) (nat_le_max_right _ _)
                have hm2 : Nat.max h2.firstState h2.secondState ≤ m :=
                  Nat.le_trans (nat_le_max_right _ _) (nat_le_max_right _ _)
                refine ⟨m, ⟨nat_le_max_left _ _⟩, ⟨Or.inr ⟨?_, ?_⟩⟩⟩
                · have h := h2.lower
                    ⟨m, Nat.le_trans (nat_le_max_left _ _) hm2, rfl⟩
                    ⟨m, Nat.le_trans (nat_le_max_right _ _) hm2, rfl⟩
                  change h2.gap ≤ (st.sample m).re - ((evalAt s.upper).sample m).re at h
                  have hSamp := (quadEvalStream_sample spec F
                    (GeometricApproximation.exact (realPoint s.upper)) (fun _ => rfl) m).1
                  rw [hSamp] at h
                  have hPos := h2.positive.le.trans h
                  have hNeg := neg_le_neg_direct hPos
                  change -((st.sample m).re -
                    (F.realPart.eval s.upper + (sd.sample m).re * F.sqrtPart.eval s.upper)) ≤ -(0 : Rational) at hNeg
                  have e0 : -(0 : Rational) = 0 := by decide
                  have eR : -((st.sample m).re -
                      (F.realPart.eval s.upper + (sd.sample m).re * F.sqrtPart.eval s.upper)) =
                      F.realPart.eval s.upper +
                        (sd.sample m).re * F.sqrtPart.eval s.upper - (st.sample m).re := by ring1
                  rwa [e0, eR] at hNeg
                · have h := h1.lower
                    ⟨m, Nat.le_trans (nat_le_max_left _ _) hm1, rfl⟩
                    ⟨m, Nat.le_trans (nat_le_max_right _ _) hm1, rfl⟩
                  change h1.gap ≤ ((evalAt s.lower).sample m).re - (st.sample m).re at h
                  have hSamp := (quadEvalStream_sample spec F
                    (GeometricApproximation.exact (realPoint s.lower)) (fun _ => rfl) m).1
                  rw [hSamp] at h
                  exact h1.positive.le.trans h
            refine ⟨m, hmGe, ⟨?_⟩⟩
            rw [hSampleDiff m]
            have hInS : s.Contains (seq m).point := by
              have hC := (hInv k0).2.2 m hmGe.down
              dsimp only [seq] at hSeq
              rw [hSeq] at hC; exact hC
            have hInSpanM : span.Contains (seq m).point := ⟨sub.1.trans hInS.1, hInS.2.trans sub.2⟩
            have hInSpanLo : span.Contains s.lower := ⟨sub.1, s.valid.trans sub.2⟩
            have hInSpanHi : span.Contains s.upper := ⟨sub.1.trans s.valid, sub.2⟩
            have hWBound : L * (s.upper - s.lower) ^ 2 ≤ eps / 8 := by
              have hW := (hInv k0).2.1
              dsimp only [seq] at hSeq
              rw [hSeq] at hW
              change (s.upper - s.lower) ^ 2 ≤ quarterRadius (init.width ^ 2) k0 at hW
              have hQ : quarterRadius scale k0 < eps / 8 :=
                (quarterRadius_antitone scaleNonneg hKWLe).trans_lt
                  (Approximation.Rational.Geometric.Search.firstQuarterBelow_accurate scale scaleNonneg 0 (eps / 8)
                    eps8Pos)
              have hLLe : L * (s.upper - s.lower) ^ 2 ≤ (L + 1) * quarterRadius (init.width ^ 2) k0 := by
                have h1 := mul_le_mul_of_nonneg_left_direct hW LNonneg
                have h2 : L ≤ L + 1 := by
                  have h := add_le_add_left_rat (show (0 : Rational) ≤ 1 by decide) L
                  have e : L + 0 = L := by ring1
                  rwa [e] at h
                exact h1.trans (mul_le_mul_of_nonneg_right_direct h2
                  (quarterRadius_nonneg (sq_nonneg_direct _) k0))
              have eScale : (L + 1) * quarterRadius (init.width ^ 2) k0 = quarterRadius scale k0 := by
                rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
                dsimp only [scale]; ring1
              rw [eScale] at hLLe
              exact hLLe.trans hQ.le
            let gVal (x : Rational) : Rational :=
              F.realPart.eval x + (sd.sample m).re * F.sqrtPart.eval x - (st.sample m).re
            have hDistLo : (gVal (seq m).point - gVal s.lower) ^ 2 ≤ L * (s.upper - s.lower) ^ 2 := by
              have hLip := quadEval_lip_sq F span hInSpanM hInSpanLo (hDBound m)
              have eD : gVal (seq m).point - gVal s.lower =
                  (F.realPart.eval (seq m).point + (sd.sample m).re * F.sqrtPart.eval (seq m).point) -
                  (F.realPart.eval s.lower + (sd.sample m).re * F.sqrtPart.eval s.lower) := by dsimp only [gVal]; ring1
              rw [eD]
              have hDx : ((seq m).point - s.lower) ^ 2 ≤ (s.upper - s.lower) ^ 2 :=
                pow_le_pow_direct (sub_nonneg_rat hInS.1) (sub_le_sub_right_direct hInS.2 s.lower) 2
              exact hLip.trans (mul_le_mul_of_nonneg_left_direct hDx LNonneg)
            have hDistHi : (gVal (seq m).point - gVal s.upper) ^ 2 ≤ L * (s.upper - s.lower) ^ 2 := by
              have hLip := quadEval_lip_sq F span hInSpanM hInSpanHi (hDBound m)
              have eD : gVal (seq m).point - gVal s.upper =
                  (F.realPart.eval (seq m).point + (sd.sample m).re * F.sqrtPart.eval (seq m).point) -
                  (F.realPart.eval s.upper + (sd.sample m).re * F.sqrtPart.eval s.upper) := by dsimp only [gVal]; ring1
              rw [eD]
              have hDx : ((seq m).point - s.upper) ^ 2 ≤ (s.upper - s.lower) ^ 2 := by
                have eSym : ((seq m).point - s.upper) ^ 2 = (s.upper - (seq m).point) ^ 2 := by ring1
                rw [eSym]
                exact pow_le_pow_direct (sub_nonneg_rat hInS.2) (sub_le_sub_left_direct hInS.1 s.upper) 2
              exact hLip.trans (mul_le_mul_of_nonneg_left_direct hDx LNonneg)
            have hBetween : ∀ a b v : Rational, a ≤ 0 → 0 ≤ b →
                (v - a) ^ 2 ≤ L * (s.upper - s.lower) ^ 2 →
                (v - b) ^ 2 ≤ L * (s.upper - s.lower) ^ 2 →
                v ^ 2 ≤ L * (s.upper - s.lower) ^ 2 := fun a b v ha hb hVa hVb => by
              cases hSign : decide ((0 : Rational) ≤ v) with
              | true =>
                have h0 : 0 ≤ v := of_decide_eq_true hSign
                have hLe : v ≤ v - a := by
                  have h := sub_le_sub_left_direct ha v
                  have e : v - 0 = v := by ring1
                  rwa [e] at h
                exact (pow_le_pow_direct h0 hLe 2).trans hVa
              | false =>
                have h0 : v < 0 := lt_of_not_ge (of_decide_eq_false hSign)
                have hNeg0 : 0 ≤ -v := by
                  have h := neg_le_neg_direct h0.le
                  have e : -(0 : Rational) = 0 := by decide
                  rwa [e] at h
                have hLe : -v ≤ b - v := by
                  have h := sub_le_sub_right_direct hb v
                  have e : (0 : Rational) - v = -v := by ring1
                  rwa [e] at h
                have hSq := pow_le_pow_direct hNeg0 hLe 2
                have e1 : (-v) ^ 2 = v ^ 2 := by ring1
                have e2 : (b - v) ^ 2 = (v - b) ^ 2 := by ring1
                rw [e1, e2] at hSq
                exact hSq.trans hVb
            cases hSignPair.down with
            | inl h =>
              exact (hBetween (gVal s.lower) (gVal s.upper) (gVal (seq m).point) h.1 h.2 hDistLo hDistHi).trans hWBound
            | inr h =>
              exact (hBetween (gVal s.upper) (gVal s.lower) (gVal (seq m).point) h.1 h.2 hDistHi hDistLo).trans hWBound
        exact
          { leftIndex := m
            rightIndex := m
            left_ge := Nat.le_trans (Nat.le_trans (nat_le_max_left _ _) (nat_le_max_left _ _)) hmGe.down
            right_ge := Nat.le_trans (Nat.le_trans (nat_le_max_right _ _) (nat_le_max_left _ _)) hmGe.down
            close := fun {i j} hi hj => by
              have hQF : quarterRadius eF.errorScale m < eps / 32 :=
                (quarterRadius_antitone eF.errorScale_nonneg (Nat.le_trans hKEFLe hmGe.down)).trans_lt
                  (eF.toApproximation.refineIndex_accurate 0 (eps / 32) eps32Pos)
              have hQT : quarterRadius st.errorScale m < eps / 32 :=
                (quarterRadius_antitone st.errorScale_nonneg (Nat.le_trans hKTLe hmGe.down)).trans_lt
                  (st.toApproximation.refineIndex_accurate 0 (eps / 32) eps32Pos)
              have h1 : normSq (eF.sample i - eF.sample m) < eps / 32 := (eF.later_close hi).trans_lt hQF
              have h2 : normSq (st.sample m - st.sample j) < eps / 32 := by
                have eSym : normSq (st.sample m - st.sample j) = normSq (st.sample j - st.sample m) := by
                  have e : st.sample m - st.sample j = -(st.sample j - st.sample m) := by ring1
                  rw [e]; exact Gaussian.Norm.Basic.normSq_neg _
                rw [eSym]; exact (st.later_close hj).trans_lt hQT
              have hTri1 := normSq_sub_le_two_mul_add (eF.sample i) (eF.sample m) (st.sample j)
              have hTri2 := normSq_sub_le_two_mul_add (eF.sample m) (st.sample m) (st.sample j)
              have hMid : normSq (eF.sample m - st.sample j) ≤ 2 * (eps / 8 + eps / 32) :=
                hTri2.trans (mul_le_mul_of_nonneg_left_direct
                  (add_le_add_direct hCloseM.down h2.le) (by decide : (0 : Rational) ≤ 2))
              have hSumLt : normSq (eF.sample i - eF.sample m) + normSq (eF.sample m - st.sample j) <
                  eps / 32 + 2 * (eps / 8 + eps / 32) :=
                (add_lt_add_right_direct h1 _).trans_le (add_le_add_left_rat hMid (eps / 32))
              have hAll : normSq (eF.sample i - st.sample j) < 2 * (eps / 32 + 2 * (eps / 8 + eps / 32)) :=
                hTri1.trans_lt (mul_lt_mul_of_pos_left_direct (by decide : (0 : Rational) < 2) hSumLt)
              have hFrac : 2 * (eps / 32 + 2 * (eps / 8 + eps / 32)) < eps := by
                rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
                have hC : (2 : Rational) * ((32 : Rational)⁻¹ + 2 * ((8 : Rational)⁻¹ + (32 : Rational)⁻¹)) < 1 := by
                  decide +kernel
                have hM := mul_lt_mul_of_pos_left_direct epsPos hC
                have eL : eps * (2 * ((32 : Rational)⁻¹ + 2 * ((8 : Rational)⁻¹ + (32 : Rational)⁻¹))) =
                    2 * (eps * (32 : Rational)⁻¹ + 2 * (eps * (8 : Rational)⁻¹ + eps * (32 : Rational)⁻¹)) := by ring1
                have eR : eps * 1 = eps := by ring1
                rwa [eL, eR] at hM
              exact hAll.trans hFrac } }
  exact eqFR.trans (hEquiv.toNamed.trans eqT.symm)

set_option genInjectivity false in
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

/-- Constructive real intermediate value theorem for `F ∈ ℚ(√d)[X]` against an algebraic real target `t`. -/
def quadPreimageOfSignChange (spec : QuadSpec) (F : QuadPoly) {u v t : CoherentNamed}
    (uReal : NamedEquivalent u.name u.conj.name)
    (vReal : NamedEquivalent v.name v.conj.name)
    (tOwner : Sidecar t) (tReal : NamedEquivalent t.name t.conj.name)
    (uv : Strict u v)
    (signs :
      (Strict (F.evalCoherent spec.sqrtD u) t × Strict t (F.evalCoherent spec.sqrtD v)) ⊕
      (Strict t (F.evalCoherent spec.sqrtD u) × Strict (F.evalCoherent spec.sqrtD v) t)) :
    QuadPreimageResult spec F u v t := by
  let ⟨span, uLtLo, hiLtV, innerSigns⟩ := shrinkQuadBracket spec F uReal vReal tReal uv signs
  let src := quadBisectSource spec F tOwner tReal span innerSigns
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
      lower := fun {a b} ha hb => by
        obtain ⟨k, _, hbEq⟩ := hb
        have h := uLtLo.lower ha (by change _ = _; rfl)
        change uLtLo.gap ≤ span.lower - a.re at h
        have hIn := (quadBisectIter spec F tOwner tReal (.bracket span ⟨le_refl _, le_refl _⟩ innerSigns) k).point_in
        rw [hbEq]; change uLtLo.gap ≤ _ - a.re
        exact h.trans (sub_le_sub_right_direct hIn.1 a.re) }
  have rLtV : Strict r v :=
    { firstState := (0 : Nat)
      firstPersists := fun hv => hv
      secondState := hiLtV.secondState
      secondPersists := hiLtV.secondPersists
      gap := hiLtV.gap
      positive := hiLtV.positive
      lower := fun {a b} ha hb => by
        obtain ⟨k, _, haEq⟩ := ha
        have h := hiLtV.lower (by change _ = _; rfl) hb
        change hiLtV.gap ≤ b.re - span.upper at h
        have hIn := (quadBisectIter spec F tOwner tReal (.bracket span ⟨le_refl _, le_refl _⟩ innerSigns) k).point_in
        rw [haEq]; change hiLtV.gap ≤ b.re - _
        exact h.trans (sub_le_sub_left_direct hIn.2 b.re) }
  exact ⟨r, rReal, uLtR, rLtV, quadBisectImageEq spec F tOwner tReal span innerSigns⟩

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
      have h := h1.lower ⟨k, Nat.le_trans (nat_le_max_left _ _) hk, rfl⟩
        ⟨k, Nat.le_trans (nat_le_max_right _ _) hk, rfl⟩
      change h1.gap ≤ (eFR.sample k).re - (eFS.sample k).re at h
      rw [(quadEvalStream_sample spec F sr (RealProjection.source_sample_im r) k).1,
          (quadEvalStream_sample spec F ss (RealProjection.source_sample_im s) k).1] at h
      exact pow_le_pow_direct h1.positive.le h 2
    | inr hGt =>
      let h1 := strict_replace_approx eFR eFS hGt eqFR eqFS
      let m0 := Nat.max (show Nat from h1.firstState) (show Nat from h1.secondState)
      refine ⟨h1.gap, ⟨h1.positive⟩, m0, ⟨fun k hk => ?_⟩⟩
      have h := h1.lower ⟨k, Nat.le_trans (nat_le_max_left _ _) hk, rfl⟩
        ⟨k, Nat.le_trans (nat_le_max_right _ _) hk, rfl⟩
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
  let D : Rational := sd.centerBound + 1
  have hDBound : ∀ k, (sd.sample k).re ^ 2 ≤ D ^ 2 := fun k => by
    have hB : (sd.sample k).re ^ 2 ≤ sd.centerBound := (re_sq_le_normSq _).trans (sd.sample_bounded k)
    have hLe : sd.centerBound ≤ D ^ 2 := by
      have h : 0 ≤ sd.centerBound ^ 2 + sd.centerBound + 1 :=
        add_nonneg_rat (add_nonneg_rat (sq_nonneg_direct _) sd.centerBound_nonneg) (by decide)
      have e : sd.centerBound ^ 2 + sd.centerBound + 1 = D ^ 2 - sd.centerBound := by dsimp only [D]; ring1
      rw [e] at h; exact le_of_sub_nonneg_direct h
    exact hB.trans hLe
  let La := denseEvalSqLipschitzBound F.realPart boxSpan
  let Lb := denseEvalSqLipschitzBound F.sqrtPart boxSpan
  let C : Rational := 2 * (La + D ^ 2 * Lb) + 1
  have CPos : 0 < C := add_pos_of_nonneg_of_pos_direct
    (mul_nonneg_direct (by decide) (add_nonneg_rat (denseHornerSqBounds_nonneg F.realPart boxSpan).2
      (mul_nonneg_direct (sq_nonneg_direct D) (denseHornerSqBounds_nonneg F.sqrtPart boxSpan).2))) (by decide)
  let δ : Rational := g / (C + 1)
  have δPos : 0 < δ := div_pos_direct gPos.down (add_pos_of_nonneg_of_pos_direct CPos.le (by decide))
  have δ4Pos : 0 < δ / 4 := div_pos_direct δPos (by decide)
  let kR := sr.toApproximation.refineIndex 0 ((δ / 4) ^ 2) (pow_pos_direct δ4Pos 2)
  let kS := ss.toApproximation.refineIndex 0 ((δ / 4) ^ 2) (pow_pos_direct δ4Pos 2)
  let m : Nat := Nat.max m0 (Nat.max kR kS)
  have hKRLe : kR ≤ m := Nat.le_trans (nat_le_max_left kR kS) (nat_le_max_right m0 _)
  have hKSLe : kS ≤ m := Nat.le_trans (nat_le_max_right kR kS) (nat_le_max_right m0 _)
  have hSepSq : δ ^ 2 ≤ ((sr.sample m).re - (ss.sample m).re) ^ 2 := by
    have hG := hGapBound.down m (nat_le_max_left _ _)
    have ⟨hInR, hInS⟩ := hInBox m
    have hLip := quadEval_lip_sq F boxSpan hInR hInS (hDBound m)
    have hCLe : 2 * (La + D ^ 2 * Lb) ≤ C := by
      have h := add_le_add_left_rat (show (0 : Rational) ≤ 1 by decide) (2 * (La + D ^ 2 * Lb))
      have e : 2 * (La + D ^ 2 * Lb) + 0 = 2 * (La + D ^ 2 * Lb) := by ring1
      rwa [e] at h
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
    abP.lower ⟨k0, Nat.le_trans (nat_le_max_left _ _) (nat_le_max_left _ _), rfl⟩
      ⟨k0, Nat.le_trans (nat_le_max_right _ _) (nat_le_max_left _ _), rfl⟩
  have hKALe : kA ≤ k0 := Nat.le_trans (nat_le_max_left kA kB) (nat_le_max_right _ _)
  have hKBLe : kB ≤ k0 := Nat.le_trans (nat_le_max_right kA kB) (nat_le_max_right _ _)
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
