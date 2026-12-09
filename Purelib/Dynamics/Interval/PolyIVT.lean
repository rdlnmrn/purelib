module

import Purelib.Data.CCL.Name.RealBracket.Bisection
public import Purelib.RootIsolation.Roots.CCL.Terminal.RealBracket

public import Purelib.Approximation.Gaussian.Provenance.Algebraic
public import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder
import Purelib.Approximation.Gaussian.Provenance.Algebraic.RealComparisonOrder
public import Purelib.Polynomial.Approximation.Gaussian.Residual
public import Purelib.Polynomial.Dense.Gaussian.Substitution.Composition
public import Purelib.Polynomial.Dense.Rational.Map.Gaussian
import Purelib.Approximation.Gaussian.Equivalence.Sampling
public import Purelib.Approximation.Gaussian.Name.Coherent.Conjugation
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Between
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Interval
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.RealProjection
import Purelib.Approximation.Gaussian.Sequence.Name.Exact
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Approximation.Gaussian.Geometric.Coordinates
import Purelib.Data.Rat.Bounds.AccuracyRadius
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Basic
import Purelib.Geometry.Rational.Box.Square.Centered.Norm
import Purelib.Polynomial.Approximation.CoherentEvaluation
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.RealSamples
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.Polynomial.Dense.Gaussian.Substitution.Composition.Leading
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Constructive intermediate value theorem for rational polynomials and algebraic targets

Given a rational polynomial `P`, an algebraic real target `t`, and real channels `u < v`
with strict opposite signs of `P - t` at `u` and `v`, constructs an operationally real
channel `r` strictly between `u` and `v` with `P(r) ≃ t` and a quantitative polynomial
residual (`Residual (gaussianPolynomial P) r` when `t = 0`, or
`Residual (Composition.compose tOwner.polynomial (gaussianPolynomial P)) r` in general).
-/

public section

namespace Purelib.Dynamics.Interval.PolyIVT

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Cast
open Purelib.Data.Gaussian.Norm
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_sub_le_via)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Order.Field
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Substitution
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
open Purelib.Polynomial.Dense.Rational.Map.Gaussian (gaussianPolynomial eval_gaussianPolynomial)
open Purelib.Polynomial.Approximation
open Purelib.Polynomial.Approximation.Gaussian (Residual)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent Equivalent)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Approximation.Gaussian.Provenance.Rational.Basic (RationalSidecar)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow
  quarterRadius_pos quarterRadius_antitone quarterRadius_nonneg)

/-- Constructive interior preimage / root witness returned by `PolyIVT`. -/
structure Result (annihilator : CoefficientPolynomial) (P : CoordinatePolynomial)
    (u v target : CoherentNamed) : Type 2 where
  /-- Constructed operationally real coherent channel strictly inside `(u, v)`. -/
  root : CoherentNamed
  /-- Operational realness `root ≃ conj root`. -/
  rootReal : NamedEquivalent root.name root.conj.name
  /-- Strict lower separation `u < root`. -/
  lowerStrict : RealOrder.Strict u root
  /-- Strict upper separation `root < v`. -/
  upperStrict : RealOrder.Strict root v
  /-- Operational evaluation identity `P(root) ≃ target`. -/
  imageEq : NamedEquivalent (Horner.polynomialEval (gaussianPolynomial P) root).name target.name
  /-- Quantitative polynomial residual for `annihilator` at `root`. -/
  residual : Residual annihilator root

constructive_injectivity Result

/-- Inspect the original annihilator at a finite stage of a retained polynomial IVT result. -/
def Result.readBracket {annihilator : CoefficientPolynomial} {P : CoordinatePolynomial} {u v t : CoherentNamed}
    (output : Data.CCL.Name.RealBracket.Realization (Result annihilator P u v t) Result.root) (k : Nat) :
    RootIsolation.Roots.CCL.Terminal.BracketReading annihilator output.bracket k :=
  RootIsolation.Roots.CCL.Terminal.readRealization output output.result.residual.equation k

/-- Nonnegativity of a sum of two nonnegative rationals. -/
private theorem add_nonneg_rat {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add_direct ha hb
  have e : (0 : Rational) + 0 = 0 := by decide
  rwa [e] at h

/-- Operational realness of an exact rational point on the real axis. -/
private def exactReal (q : Rational) :
    NamedEquivalent (Coherence.exact (realPoint q)).name
      (Coherence.exact (realPoint q)).conj.name := by
  have hConj : Canonical.conj (realPoint q) = realPoint q := by
    apply Gaussian.Basic.ext
    · rfl
    · change -(0 : Rational) = 0; decide
  exact (hConj ▸ (CoherentNamed.conj_exact (realPoint q))).symm

/-- Norm square of a difference of real points equals the squared coordinate difference. -/
private theorem normSq_realPoint_sub (x y : Rational) :
    normSq (realPoint x - realPoint y) = (x - y) ^ 2 := by
  have hEq : realPoint x - realPoint y = realPoint (x - y) := by
    apply Gaussian.Basic.ext
    · rfl
    · change (0 : Rational) - 0 = 0; decide
  rw [hEq]
  exact Gaussian.RationalEmbedding.normSq_realPoint (x - y)

private theorem normSq_neg_direct (z : Canonical) : normSq (-z) = normSq z := by
  change (-z.re) ^ 2 + (-z.im) ^ 2 = z.re ^ 2 + z.im ^ 2
  ring1

/-- Symmetric norm-square triangle helper `normSq (a - b) ≤ 2 * (normSq (a - c) + normSq (b - c))`. -/
private theorem normSq_sub_via_right (a b c : Canonical) :
    normSq (a - b) ≤ 2 * (normSq (a - c) + normSq (b - c)) := by
  have h := normSq_sub_le_via a c b
  have hSym : normSq (c - b) = normSq (b - c) := by
    have e : c - b = -(b - c) := by
      apply Gaussian.Basic.ext <;>
        (simp only [Canonical.sub_re, Canonical.sub_im, Canonical.neg_re, Canonical.neg_im]; ring1)
    rw [e, normSq_neg_direct]
  rwa [hSym] at h

/-- Build a quantitative composed residual for `outer ∘ inner` at `r` from a geometric source for `r`,
`targetResidual : Residual outer target`, and `Horner.polynomialEval inner r ≃ target`. -/
def composedResidual {outer inner : CoefficientPolynomial} {r target : CoherentNamed}
    (src : GeometricApproximation) (srcEq : NamedEquivalent r.name src.toApproximation.toNamed)
    (targetResidual : Residual outer target)
    (identity : NamedEquivalent (Horner.polynomialEval inner r).name target.name)
    (degPos : 0 < (Composition.compose outer inner).natDegree) :
    Residual (Composition.compose outer inner) r := by
  let evaluated := Evaluation.evaluate inner src
  let evalAgrees : NamedEquivalent (Horner.polynomialEval inner r).name evaluated.toApproximation.toNamed :=
    CoherentEvaluation.evaluate_agrees inner r src srcEq
  let eqTarget : Equivalent evaluated.toApproximation targetResidual.source.toApproximation :=
    Equivalent.trans (Equivalent.toNamed_sampling evaluated.toApproximation).symm
      (Equivalent.trans (evalAgrees.symm.trans (identity.trans targetResidual.equivalent))
        (Equivalent.toNamed_sampling targetResidual.source.toApproximation))
  let radiusSq := max evaluated.centerBound targetResidual.source.centerBound
  have radiusNonneg : 0 ≤ radiusSq :=
    evaluated.centerBound_nonneg.trans (Basic.le_max_left _ _)
  let box := Centered.normBox radiusSq radiusNonneg
  let L := Dense.Gaussian.Bounds.Box.denseLipschitzBound outer box
  have LPos := Dense.Gaussian.Bounds.Box.denseLipschitzBound_pos outer box
  let scale := 2 * (L + targetResidual.scale)
  have scaleNonneg : 0 ≤ scale :=
    mul_nonneg_direct (by decide) (add_nonneg_rat LPos.le targetResidual.scale_nonnegative)
  let stageCmp (idx : Nat) := eqTarget.compare idx idx (quarterRadius 1 idx)
    (quarterRadius_pos (by decide) idx)
  have errNonneg : 0 ≤ 4 * src.errorScale := mul_nonneg_direct (by decide) src.errorScale_nonneg
  let picked : GeometricApproximation :=
    { sample := fun idx => src.sample (stageCmp idx).leftIndex
      errorScale := 4 * src.errorScale
      errorScale_nonneg := errNonneg
      later_close := fun {i j} hij => by
        have h1 := src.later_close (stageCmp i).left_ge
        have h2 := src.later_close (hij.trans (stageCmp j).left_ge)
        have hTri := normSq_sub_via_right (src.sample (stageCmp j).leftIndex)
          (src.sample (stageCmp i).leftIndex) (src.sample i)
        have hSum := mul_le_mul_of_nonneg_left_direct (add_le_add_direct h2 h1)
          (by decide : (0 : Rational) ≤ 2)
        have hEq : 2 * (quarterRadius src.errorScale i + quarterRadius src.errorScale i) =
            quarterRadius (4 * src.errorScale) i := by
          rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
          ring1
        exact hTri.trans (hEq ▸ hSum)
      centerBound := src.centerBound
      centerBound_nonneg := src.centerBound_nonneg
      sample_bounded := fun idx => src.sample_bounded (stageCmp idx).leftIndex }
  let pickedEqSrc : Equivalent src.toApproximation picked.toApproximation := by
    refine ⟨fun i0 j0 eps epsPos => ?_⟩
    let k := (i0 + j0) + (Nat.log2 (Rounding.Floor.ceilNat ((4 * src.errorScale) / eps)) + 1)
    refine ⟨k, k, (Nat.le_add_right i0 j0).trans (Nat.le_add_right _ _),
      (Nat.le_add_left j0 i0).trans (Nat.le_add_right _ _), fun {i j} hi hj => ?_⟩
    have hSmall : quarterRadius (4 * src.errorScale) k < eps :=
      Search.terminal_quarterRadius_lt errNonneg epsPos (i0 + j0)
    have h1 := src.later_close hi
    have h2 := src.later_close (hj.trans (stageCmp j).left_ge)
    have hTri := normSq_sub_via_right (src.sample i) (src.sample (stageCmp j).leftIndex) (src.sample k)
    have hSum := mul_le_mul_of_nonneg_left_direct (add_le_add_direct h1 h2)
      (by decide : (0 : Rational) ≤ 2)
    have hEq : 2 * (quarterRadius src.errorScale k + quarterRadius src.errorScale k) =
        quarterRadius (4 * src.errorScale) k := by
      rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
      ring1
    exact (hTri.trans (hEq ▸ hSum)).trans_lt hSmall
  let pickedAgrees : NamedEquivalent r.name picked.toApproximation.toNamed :=
    srcEq.trans pickedEqSrc.toNamed
  refine Residual.ofGeometric degPos picked pickedAgrees scale scaleNonneg (fun idx => ?_)
  let cmp := stageCmp idx
  let left := evaluated.sample cmp.leftIndex
  let right := targetResidual.source.sample cmp.rightIndex
  have leftInside : box.Contains left :=
    Centered.normBox_contains radiusNonneg
      ((evaluated.sample_bounded cmp.leftIndex).trans (Basic.le_max_left _ _))
  have rightInside : box.Contains right :=
    Centered.normBox_contains radiusNonneg
      ((targetResidual.source.sample_bounded cmp.rightIndex).trans (Basic.le_max_right _ _))
  have close := (cmp.close (Nat.le_refl cmp.leftIndex) (Nat.le_refl cmp.rightIndex)).le
  have lip := Dense.Gaussian.Bounds.Box.normSq_eval_sub_eval_le_denseLipschitzBound outer leftInside rightInside
  have scaled := mul_le_mul_of_nonneg_left_direct close LPos.le
  have tBound := targetResidual.bound cmp.rightIndex
  have tailBound : quarterRadius targetResidual.scale cmp.rightIndex ≤ quarterRadius targetResidual.scale idx :=
    quarterRadius_antitone targetResidual.scale_nonnegative cmp.right_ge
  have tri := normSq_sub_le_via (outer.eval left) (outer.eval right) 0
  rw [Data.Gaussian.Basic.sub_zero, Data.Gaussian.Basic.sub_zero] at tri
  have comb := mul_le_mul_of_nonneg_left_direct
    (add_le_add_direct (lip.trans scaled) (tBound.trans tailBound)) (by decide : (0 : Rational) ≤ 2)
  change normSq ((Composition.compose outer inner).eval (src.sample cmp.leftIndex)) ≤ quarterRadius scale idx
  have evalSample : inner.eval (src.sample cmp.leftIndex) = left :=
    (Evaluation.evaluate_sample inner src cmp.leftIndex).symm
  rw [Composition.eval_compose, evalSample]
  calc normSq (outer.eval left)
      ≤ 2 * (normSq (outer.eval left - outer.eval right) + normSq (outer.eval right)) := tri
    _ ≤ 2 * (L * quarterRadius 1 idx + quarterRadius targetResidual.scale idx) := comb
    _ = quarterRadius scale idx := by
        dsimp only [scale]
        rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
        ring1

/-- A positive displacement budget preserving half the sampled polynomial gap. -/
private def sampleRadius (P : CoordinatePolynomial) (endpoint : CoherentNamed) (gap : Rational) : Rational :=
  Bounds.AccuracyRadius.sensitivityRadius
    (denseEvalSqLipschitzBound P (RealProjection.source endpoint).paddedRealInterval) (gap / 2)

private theorem sampleRadius_pos (P : CoordinatePolynomial) (endpoint : CoherentNamed)
    {gap : Rational} (positive : 0 < gap) : 0 < sampleRadius P endpoint gap :=
  Bounds.AccuracyRadius.sensitivityRadius_pos (denseHornerSqBounds_nonneg P _).2 (div_pos_direct positive (by decide))

/-- Moving a projected sample by the requested rational radius spends at most half the original sign gap. -/
private theorem sample_eval_close (P : CoordinatePolynomial) (endpoint : CoherentNamed) {gap : Rational}
    (positive : 0 < gap) (i : Nat) (q : Rational)
    (near : (((RealProjection.source endpoint).sample i).re - q) ^ 2 ≤ (sampleRadius P endpoint gap) ^ 2) :
    (P.eval ((RealProjection.source endpoint).sample i).re - P.eval q) ^ 2 ≤ (gap / 2) ^ 2 := by
  let src := RealProjection.source endpoint
  have scale := (denseHornerSqBounds_nonneg P src.paddedRealInterval).2
  have nonnegative := (sampleRadius_pos P endpoint positive).le
  have inside := src.paddedRealInterval_contains i (near.trans (pow_le_pow_direct nonnegative (Basic.min_le_left ..) 2))
  exact (eval_sub_sq_le P src.paddedRealInterval inside.1 inside.2).trans
    ((mul_le_mul_of_nonneg_left_direct near scale).trans (Bounds.AccuracyRadius.sensitivityRadius_paid scale
      (div_pos_direct positive (by decide))))

/-- Transfer a lower polynomial reading to a nearby rational point at the retained target state. -/
private def belowAt (P : CoordinatePolynomial) (endpoint : CoherentNamed) {t : CoherentNamed}
    (sign : RealOrder.Strict (RealSamples.output P endpoint) t) (floor : Nat) (q : Rational)
    (near : ∀ i, floor ≤ i → (((RealProjection.source endpoint).sample i).re - q) ^ 2 ≤
      (sampleRadius P endpoint sign.gap) ^ 2) : RealOrder.Strict (Coherence.exact (realPoint (P.eval q))) t := by
  let i := Nat.max floor sign.firstState
  let x := ((RealProjection.source endpoint).sample i).re
  have halfPos : 0 < sign.gap / 2 := div_pos_direct sign.positive (by decide)
  apply sign.replaceFirstWithin () (fun h => h) (Fraction.Order.Field.half_lt_self sign.positive)
  intro z hz
  change z = _ at hz
  subst z
  refine ⟨CoordinateTaylor.ofCoordinate (P.eval x), ⟨i, Data.Nat.Order.le_max_right ..,
    (RealSamples.output_sample P endpoint i).symm⟩, ?_⟩
  have move := (Bounds.Square.signed_bounds_of_sq_le_sq halfPos.le
    (sample_eval_close P endpoint sign.positive i q (near i (Data.Nat.Order.le_max_left ..)))).1
  exact (by ring1 : P.eval q - P.eval x = -(P.eval x - P.eval q)).trans_le
    ((neg_le_neg_direct move).trans_eq (neg_neg _))

/-- Transfer an upper polynomial reading to a nearby rational point at the retained target state. -/
private def aboveAt (P : CoordinatePolynomial) (endpoint : CoherentNamed) {t : CoherentNamed}
    (sign : RealOrder.Strict t (RealSamples.output P endpoint)) (floor : Nat) (q : Rational)
    (near : ∀ i, floor ≤ i → (((RealProjection.source endpoint).sample i).re - q) ^ 2 ≤
      (sampleRadius P endpoint sign.gap) ^ 2) : RealOrder.Strict t (Coherence.exact (realPoint (P.eval q))) := by
  let i := Nat.max floor sign.secondState
  let x := ((RealProjection.source endpoint).sample i).re
  have halfPos : 0 < sign.gap / 2 := div_pos_direct sign.positive (by decide)
  apply sign.replaceSecondWithin () (fun h => h) (Fraction.Order.Field.half_lt_self sign.positive)
  intro z hz
  change z = _ at hz
  subst z
  exact ⟨CoordinateTaylor.ofCoordinate (P.eval x), ⟨i, Data.Nat.Order.le_max_right ..,
    (RealSamples.output_sample P endpoint i).symm⟩, (Bounds.Square.signed_bounds_of_sq_le_sq halfPos.le
    (sample_eval_close P endpoint sign.positive i q (near i (Data.Nat.Order.le_max_left ..)))).2⟩

open Purelib.Data.CCL.Name.RealBracket

/-- The coherent evaluation at a rational bisection sample. -/
private abbrev pointValue (P : CoordinatePolynomial) (x : Rational) : CoherentNamed :=
  Coherence.exact (realPoint (P.eval x))

/-- Opposite strict endpoint signs of `P - t` across a rational interval `span`. -/
private abbrev SignPair (P : CoordinatePolynomial) (t : CoherentNamed) (span : Bounds) : Type :=
  Bisection.Signs (pointValue P) t span

/-- Construct a strict interior rational bracket `[a, b] ⊂ (u, v)` preserving opposite signs of `P - t`. -/
private def findInnerBracket
    (P : CoordinatePolynomial) {u v t : CoherentNamed}
    (uReal : NamedEquivalent u.name u.conj.name)
    (vReal : NamedEquivalent v.name v.conj.name)
    (uv : RealOrder.Strict u v)
    (signs : (RealOrder.Strict (Horner.polynomialEval (gaussianPolynomial P) u) t ×
              RealOrder.Strict t (Horner.polynomialEval (gaussianPolynomial P) v)) ⊕
             (RealOrder.Strict t (Horner.polynomialEval (gaussianPolynomial P) u) ×
              RealOrder.Strict (Horner.polynomialEval (gaussianPolynomial P) v) t)) :
    Σ (span : Bounds),
      RealOrder.Strict u (Coherence.exact (realPoint span.lower)) ×
      RealOrder.Strict (Coherence.exact (realPoint span.upper)) v ×
      SignPair P t span := by
  let su := RealOrder.Strict.IntervalSampler.projected u
  let sv := RealOrder.Strict.IntervalSampler.projected v
  let eu := RealProjection.equivalent u uReal
  let ev := RealProjection.equivalent v vReal
  let order : RealOrder.Strict su sv := ((uv.replaceFirst eu).2.val.replaceSecond ev).2.val
  let finish {l r : Rational} (inside : RealOrder.Strict.InteriorBracket su sv l r)
      (paid : SignPair P t inside.span) :=
    Sigma.mk (β := fun s : Bounds => RealOrder.Strict u (Coherence.exact (realPoint s.lower)) ×
      RealOrder.Strict (Coherence.exact (realPoint s.upper)) v × SignPair P t s) inside.span
      ((inside.left.replaceFirst eu.symm).2.val, (inside.right.replaceSecond ev.symm).2.val, paid)
  match signs with
  | .inl ⟨lower, upper⟩ =>
    let low := (lower.replaceFirst (RealSamples.output_equivalent P u uReal)).2.val
    let high := (upper.replaceSecond (RealSamples.output_equivalent P v vReal)).2.val
    let inside := order.interiorBracket (sampleRadius_pos P u low.positive) (sampleRadius_pos P v high.positive)
    exact finish inside (.inl ⟨belowAt P u low inside.left.firstState inside.span.lower
      (fun i hi => inside.lower_close ⟨i, hi, rfl⟩), aboveAt P v high inside.right.secondState inside.span.upper
      (fun i hi => inside.upper_close ⟨i, hi, rfl⟩)⟩)
  | .inr ⟨lower, upper⟩ =>
    let low := (lower.replaceSecond (RealSamples.output_equivalent P u uReal)).2.val
    let high := (upper.replaceFirst (RealSamples.output_equivalent P v vReal)).2.val
    let inside := order.interiorBracket (sampleRadius_pos P u low.positive) (sampleRadius_pos P v high.positive)
    exact finish inside (.inr ⟨aboveAt P u low inside.left.firstState inside.span.lower
      (fun i hi => inside.lower_close ⟨i, hi, rfl⟩), belowAt P v high inside.right.secondState inside.span.upper
      (fun i hi => inside.upper_close ⟨i, hi, rfl⟩)⟩)

/-- Compare the original midpoint evaluation with the algebraic target, retaining equality or strict order. -/
private def comparePoint (P : CoordinatePolynomial) {t : CoherentNamed} (tOwner : Sidecar t)
    (tReal : NamedEquivalent t.name t.conj.name) : Bisection.Comparison (pointValue P) t := fun x =>
  let midVal := P.eval x
  let owner := Sidecar.ofRational (RationalSidecar.exact (realPoint midVal))
  (Sidecar.compareOrder owner tOwner (exactReal midVal) tReal).order

/-- The bisection channel satisfies `Horner.polynomialEval (gaussianPolynomial P) r ≃ t`. -/
private def bisectImageEq (P : CoordinatePolynomial) {t : CoherentNamed}
    (tOwner : Sidecar t) (tReal : NamedEquivalent t.name t.conj.name) {span : Bounds}
    (initSigns : SignPair P t span) :
    let src := ((Bisection.start initSigns).tower (comparePoint P tOwner tReal)).source
    let r := CoherentNamed.ofApproximation src.toApproximation
    NamedEquivalent (Horner.polynomialEval (gaussianPolynomial P) r).name t.name := by
  let src := ((Bisection.start initSigns).tower (comparePoint P tOwner tReal)).source
  let r := CoherentNamed.ofApproximation src.toApproximation
  let evalSrc := Evaluation.evaluate (gaussianPolynomial P) src
  let evalAgrees : NamedEquivalent (Horner.polynomialEval (gaussianPolynomial P) r).name
      evalSrc.toApproximation.toNamed :=
    CoherentEvaluation.evaluate_agrees (gaussianPolynomial P) r src (NamedEquivalent.refl _)
  let tSrc := RealProjection.source t
  let tProj := CoherentNamed.ofApproximation tSrc.toApproximation
  let tEq : NamedEquivalent t.name tProj.name := RealProjection.equivalent t tReal
  let bracket := (Bisection.start initSigns).tower (comparePoint P tOwner tReal)
  let seq := (Bisection.start initSigns).advance (comparePoint P tOwner tReal)
  have sample (i : Nat) : evalSrc.sample i = realPoint (P.eval (seq i).point) := by
    change (Evaluation.evaluate (gaussianPolynomial P) src).sample i = _
    rw [Evaluation.evaluate_sample]
    exact eval_gaussianPolynomial P _
  have direct : Equivalent evalSrc.toApproximation tSrc.toApproximation :=
    Sequence.Equivalence.equivalent_of_cofinal_samples _ _ fun start target positive => by
      let L := denseEvalSqLipschitzBound P span
      have nonnegative : 0 ≤ L := (denseHornerSqBounds_nonneg P span).2
      let paid := bracket.stageForSquaredWidth L nonnegative start target positive
      let k := paid.val
      cases stage : seq k with
      | hit q _ hit =>
        let exactTarget : Equivalent (Name.Sampling.approximation (Coherence.exact (realPoint (P.eval q))).name)
            tSrc.toApproximation := Equivalent.trans (hit.trans tEq) (Equivalent.toNamed_sampling tSrc.toApproximation)
        let comparison := exactTarget.compare 0 start target positive
        refine ⟨k, comparison.rightIndex, paid.property.1, comparison.right_ge, ?_⟩
        have close := comparison.close (Nat.le_refl _) (Nat.le_refl _)
        change normSq ((Name.Sampling.approximation (Name.Basic.Named.exact (realPoint (P.eval q)))).sample
          comparison.leftIndex - tSrc.sample comparison.rightIndex) < target at close
        rw [Sequence.Name.Exact.exactNamedSample] at close
        change normSq (evalSrc.sample k - tSrc.sample comparison.rightIndex) ≤ target
        rw [sample, stage]
        exact close.le
      | bracket sub refines signs =>
        obtain ⟨j, later, between⟩ := RealOrder.Strict.IntervalSampler.cofinal_between tReal signs start
        refine ⟨k, j, paid.property.1, later, ?_⟩
        let ty := (tSrc.sample j).re
        let g (x : Rational) := P.eval x - ty
        have signs := between.imp
          (fun h => And.intro (Fraction.Order.Boundary.sub_nonpositive_iff.mpr h.1) (sub_nonneg_direct h.2))
          (fun h => And.intro (Fraction.Order.Boundary.sub_nonpositive_iff.mpr h.1) (sub_nonneg_direct h.2))
        have inside : sub.Contains sub.lower := ⟨le_rfl, sub.valid⟩
        have residual := Data.Rat.Interval.residual_sq_le_of_endpoint_signs sub g inside nonnegative (by
          intro y hy
          have lip := eval_sub_sq_le P span ⟨refines.1.trans hy.1, hy.2.trans refines.2⟩
            ⟨refines.1, sub.valid.trans refines.2⟩
          exact (by dsimp only [g]; ring1 : (g y - g sub.lower) ^ 2 =
            (P.eval y - P.eval sub.lower) ^ 2).trans_le lip) signs
        have width := paid.property.2
        change L * (seq k).enclosure.width ^ 2 < target at width
        rw [stage] at width
        have realSample : tSrc.sample j = realPoint ty := Gaussian.Basic.ext rfl (RealProjection.source_sample_im t j)
        change normSq (evalSrc.sample k - tSrc.sample j) ≤ target
        rw [sample, stage, realSample, normSq_realPoint_sub]
        exact residual.trans width.le
  exact evalAgrees.trans (direct.toNamed.trans tEq.symm)

/-- Equal constant scalar evaluations make coherent Horner outputs equivalent. -/
private def constantHornerEquiv (poly : CoefficientPolynomial) (c : Canonical)
    (same : ∀ z, poly.eval z = (DensePolynomial.constant c).eval z) (u v : CoherentNamed) :
    NamedEquivalent (Horner.polynomialEval poly u).name (Horner.polynomialEval poly v).name := by
  let srcU := GeometricApproximation.ofNamed u.name
  let srcV := GeometricApproximation.ofNamed v.name
  let cmpU := CoherentEvaluation.evaluate_of_eval_eq poly (DensePolynomial.constant c) u srcU
    (CoherentEvaluation.named_agrees u) same
  let cmpV := CoherentEvaluation.evaluate_of_eval_eq poly (DensePolynomial.constant c) v srcV
    (CoherentEvaluation.named_agrees v) same
  let constU := CoherentEvaluation.evaluate_constant_agrees c u srcU (CoherentEvaluation.named_agrees u)
  let constV := CoherentEvaluation.evaluate_constant_agrees c v srcV (CoherentEvaluation.named_agrees v)
  exact (cmpU.trans constU).trans (cmpV.trans constV).symm

/-- A strict sign change across `t` separates `P(u)` from `P(v)` and certifies
`0 < (gaussianPolynomial P).natDegree`. -/
private theorem degPos_of_signChange (P : CoordinatePolynomial) {u v t : CoherentNamed}
    (signs : (RealOrder.Strict (Horner.polynomialEval (gaussianPolynomial P) u) t ×
              RealOrder.Strict t (Horner.polynomialEval (gaussianPolynomial P) v)) ⊕
             (RealOrder.Strict t (Horner.polynomialEval (gaussianPolynomial P) u) ×
              RealOrder.Strict (Horner.polynomialEval (gaussianPolynomial P) v) t)) :
    0 < (gaussianPolynomial P).natDegree := by
  apply Nat.pos_of_ne_zero
  intro hDegZero
  let poly := gaussianPolynomial P
  have sameOut : NamedEquivalent (Horner.polynomialEval poly u).name (Horner.polynomialEval poly v).name := by
    cases hZ : poly.isZero with
    | true =>
      have hNorm := DensePolynomial.normalize_eq_zero_of_isZero hZ
      exact constantHornerEquiv poly 0 (fun z => by
        calc poly.eval z = poly.normalize.eval z := (DensePolynomial.eval_normalize poly z).symm
          _ = (0 : CoefficientPolynomial).eval z := congrArg (fun q : CoefficientPolynomial => q.eval z) hNorm
          _ = 0 := DensePolynomial.eval_zero z
          _ = (DensePolynomial.constant 0).eval z := (DensePolynomial.eval_constant 0 z).symm) u v
    | false =>
      have hNorm := DensePolynomial.normalize_eq_constant_leadingCoeff_of_degree_zero hZ hDegZero
      exact constantHornerEquiv poly poly.leadingCoeff (fun z => by
        calc poly.eval z = poly.normalize.eval z := (DensePolynomial.eval_normalize poly z).symm
          _ = (DensePolynomial.constant poly.leadingCoeff).eval z :=
            congrArg (fun q : CoefficientPolynomial => q.eval z) hNorm) u v
  cases signs with
  | inl fwd =>
    exact ((fwd.1.trans fwd.2).replaceSecond sameOut.symm).2.val.false_of_self
  | inr rev =>
    exact ((rev.2.trans rev.1).replaceSecond sameOut).2.val.false_of_self

/-- Normalizing the inner polynomial preserves the degree of `Composition.compose`. -/
private theorem natDegree_compose_normalize_right (outer inner : CoefficientPolynomial) :
    (Composition.compose outer inner).natDegree =
      (Composition.compose outer inner.normalize).natDegree := by
  have hNorm : (Composition.compose outer inner).normalize =
      (Composition.compose outer inner.normalize).normalize :=
    Dense.Gaussian.Extensionality.gaussian_normalized_eq_of_eval_eq
      (DensePolynomial.normalize_normalize _) (DensePolynomial.normalize_normalize _) (fun z => by
        rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize,
          Composition.eval_compose, Composition.eval_compose, DensePolynomial.eval_normalize])
  calc (Composition.compose outer inner).natDegree
      = (Composition.compose outer inner).normalize.natDegree :=
        (DensePolynomial.natDegree_normalize _).symm
    _ = (Composition.compose outer inner.normalize).normalize.natDegree :=
        congrArg DensePolynomial.natDegree hNorm
    _ = (Composition.compose outer inner.normalize).natDegree :=
        DensePolynomial.natDegree_normalize _

/-- Construct the interior preimage and retain the rational intervals that compute its channel. -/
def preimageOfTargetSignChangeWithBracket
    (P : CoordinatePolynomial) {u v t : CoherentNamed}
    (uReal : NamedEquivalent u.name u.conj.name)
    (vReal : NamedEquivalent v.name v.conj.name)
    (tOwner : Sidecar t) (tReal : NamedEquivalent t.name t.conj.name)
    (uv : RealOrder.Strict u v)
    (signs : (RealOrder.Strict (Horner.polynomialEval (gaussianPolynomial P) u) t ×
              RealOrder.Strict t (Horner.polynomialEval (gaussianPolynomial P) v)) ⊕
             (RealOrder.Strict t (Horner.polynomialEval (gaussianPolynomial P) u) ×
              RealOrder.Strict (Horner.polynomialEval (gaussianPolynomial P) v) t)) :
    Data.CCL.Name.RealBracket.Realization
      (Result (Composition.compose tOwner.polynomial (gaussianPolynomial P)) P u v t) Result.root := by
  have degP : 0 < (gaussianPolynomial P).natDegree := degPos_of_signChange P signs
  have compDegPos : 0 < (Composition.compose tOwner.polynomial (gaussianPolynomial P)).natDegree := by
    rw [natDegree_compose_normalize_right]
    exact Composition.degree_positive_of_positive tOwner.polynomial (gaussianPolynomial P).normalize
      tOwner.residual.degreePositive
      (by rw [DensePolynomial.natDegree_normalize]; exact degP)
      (DensePolynomial.normalize_normalize _)
  let ⟨span, uLtLo, hiLtV, innerSigns⟩ := findInnerBracket P uReal vReal uv signs
  let bracket := (Bisection.start innerSigns).tower (comparePoint P tOwner tReal)
  let src := bracket.source
  let r := bracket.channel
  let rReal := bracket.isReal
  let uLtR := bracket.strictLower uLtLo
  let rLtV := bracket.strictUpper hiLtV
  let imageEq : NamedEquivalent (Horner.polynomialEval (gaussianPolynomial P) r).name t.name :=
    bisectImageEq P tOwner tReal innerSigns
  let res := composedResidual src (NamedEquivalent.refl _) tOwner.residual imageEq compDegPos
  exact ⟨⟨r, rReal, uLtR, rLtV, imageEq, res⟩, bracket, rfl⟩

/-- Constructive real polynomial IVT for an algebraic target `t` (`tOwner : Sidecar t`).

Given a rational polynomial `P`, algebraic real target `t`, and real channels `u < v`
with strict opposite signs of `P - t` at `u` and `v`, constructs an operationally real
channel `r` strictly inside `(u, v)` satisfying `P(r) ≃ t` and
`Residual (Composition.compose tOwner.polynomial (gaussianPolynomial P)) r`. -/
def preimageOfTargetSignChange
    (P : CoordinatePolynomial) {u v t : CoherentNamed}
    (uReal : NamedEquivalent u.name u.conj.name)
    (vReal : NamedEquivalent v.name v.conj.name)
    (tOwner : Sidecar t) (tReal : NamedEquivalent t.name t.conj.name)
    (uv : RealOrder.Strict u v)
    (signs : (RealOrder.Strict (Horner.polynomialEval (gaussianPolynomial P) u) t ×
              RealOrder.Strict t (Horner.polynomialEval (gaussianPolynomial P) v)) ⊕
             (RealOrder.Strict t (Horner.polynomialEval (gaussianPolynomial P) u) ×
              RealOrder.Strict (Horner.polynomialEval (gaussianPolynomial P) v) t)) :
    Result (Composition.compose tOwner.polynomial (gaussianPolynomial P)) P u v t :=
  (preimageOfTargetSignChangeWithBracket P uReal vReal tOwner tReal uv signs).result

/-- Construct the interior preimage and retain the rational intervals that compute its channel. -/
def rootOfSignChangeWithBracket
    (P : CoordinatePolynomial) {u v : CoherentNamed}
    (uReal : NamedEquivalent u.name u.conj.name)
    (vReal : NamedEquivalent v.name v.conj.name)
    (uv : RealOrder.Strict u v)
    (signs : (RealOrder.Strict (Horner.polynomialEval (gaussianPolynomial P) u) (Coherence.exact 0) ×
              RealOrder.Strict (Coherence.exact 0) (Horner.polynomialEval (gaussianPolynomial P) v)) ⊕
             (RealOrder.Strict (Coherence.exact 0) (Horner.polynomialEval (gaussianPolynomial P) u) ×
              RealOrder.Strict (Horner.polynomialEval (gaussianPolynomial P) v) (Coherence.exact 0))) :
    Data.CCL.Name.RealBracket.Realization (Result (gaussianPolynomial P) P u v (Coherence.exact 0)) Result.root := by
  have degPos : 0 < (gaussianPolynomial P).natDegree := degPos_of_signChange P signs
  let zeroOwner : Sidecar (Coherence.exact 0) := Sidecar.ofRational (RationalSidecar.exact 0)
  let zeroReal : NamedEquivalent (Coherence.exact 0).name (Coherence.exact 0).conj.name := exactReal 0
  let ⟨span, uLtLo, hiLtV, innerSigns⟩ := findInnerBracket P uReal vReal uv signs
  let bracket := (Bisection.start innerSigns).tower (comparePoint P zeroOwner zeroReal)
  let src := bracket.source
  let r := bracket.channel
  let rReal := bracket.isReal
  let uLtR := bracket.strictLower uLtLo
  let rLtV := bracket.strictUpper hiLtV
  let imageEq : NamedEquivalent (Horner.polynomialEval (gaussianPolynomial P) r).name (Coherence.exact 0).name :=
    bisectImageEq P zeroOwner zeroReal innerSigns
  let L := denseEvalSqLipschitzBound P span
  have LNonneg : 0 ≤ L := (denseHornerSqBounds_nonneg P span).2
  let scale := L * (span.upper - span.lower) ^ 2
  have scaleNonneg : 0 ≤ scale := mul_nonneg_direct LNonneg (sq_nonneg_direct _)
  have weak {a b : Canonical} (order : RealOrder.Strict (Coherence.exact a) (Coherence.exact b)) : a.re ≤ b.re :=
    le_of_sub_nonneg_direct (order.positive.le.trans (order.lower (by change _ = _; rfl) (by change _ = _; rfl)))
  let res : Residual (gaussianPolynomial P) r :=
    Residual.ofGeometric degPos src (NamedEquivalent.refl _) scale scaleNonneg (fun k => by
      let stage := (Bisection.start innerSigns).advance (comparePoint P zeroOwner zeroReal) k
      change normSq ((gaussianPolynomial P).eval (CoordinateTaylor.ofCoordinate stage.point)) ≤ quarterRadius scale k
      rw [eval_gaussianPolynomial]
      change normSq (realPoint (P.eval stage.point)) ≤ _
      rw [Gaussian.RationalEmbedding.normSq_realPoint]
      apply bracket.residual_sq_le P.eval LNonneg (fun hx hy => eval_sub_sq_le P span hx hy) k
        (show stage.enclosure.Contains stage.point from ⟨le_rfl, stage.enclosure.valid⟩)
      change (P.eval stage.enclosure.lower ≤ 0 ∧ 0 ≤ P.eval stage.enclosure.upper) ∨
        (P.eval stage.enclosure.upper ≤ 0 ∧ 0 ≤ P.eval stage.enclosure.lower)
      cases stage with
      | hit q _ same =>
        have values := same.constant_samples_eq (realPoint (P.eval q)) 0 (fun _ => rfl) (fun _ => rfl)
        have hit : P.eval q = 0 := congrArg Canonical.re values
        exact Or.inl ⟨hit.le, hit.symm.le⟩
      | bracket _ _ signs =>
        cases signs with
        | inl forward => exact Or.inl ⟨weak forward.1, weak forward.2⟩
        | inr reverse => exact Or.inr ⟨weak reverse.2, weak reverse.1⟩)
  exact ⟨⟨r, rReal, uLtR, rLtV, imageEq, res⟩, bracket, rfl⟩

/-- Constructive real polynomial IVT for the zero target `t = 0`, producing a direct
`Residual (gaussianPolynomial P) r` without composing with an outer annihilator. -/
def rootOfSignChange
    (P : CoordinatePolynomial) {u v : CoherentNamed}
    (uReal : NamedEquivalent u.name u.conj.name)
    (vReal : NamedEquivalent v.name v.conj.name)
    (uv : RealOrder.Strict u v)
    (signs : (RealOrder.Strict (Horner.polynomialEval (gaussianPolynomial P) u) (Coherence.exact 0) ×
              RealOrder.Strict (Coherence.exact 0) (Horner.polynomialEval (gaussianPolynomial P) v)) ⊕
             (RealOrder.Strict (Coherence.exact 0) (Horner.polynomialEval (gaussianPolynomial P) u) ×
              RealOrder.Strict (Horner.polynomialEval (gaussianPolynomial P) v) (Coherence.exact 0))) :
    Result (gaussianPolynomial P) P u v (Coherence.exact 0) :=
  (rootOfSignChangeWithBracket P uReal vReal uv signs).result

end Purelib.Dynamics.Interval.PolyIVT
end
