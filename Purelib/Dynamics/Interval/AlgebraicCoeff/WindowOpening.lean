module

public import Purelib.Dynamics.Interval.AlgebraicCoeff.PeriodThree
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Law.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
import Purelib.Approximation.Gaussian.Name.Coherent.RealProjection
import Purelib.Approximation.Gaussian.Provenance.Rational.Basic
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Approximation.CoherentEvaluation
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
import Purelib.Dynamics.Interval.RationalMap.IVT

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Exact period-3 saddle-node window opening at `r = 1 + √8`

Constructs the certified period-3 saddle-node orbit of the logistic map
`f_r(x) = r · x · (1 - x)` at `r = 1 + √8 = 1 + 2√2 ∈ ℚ(√2)`, proves the exact
tangent-bifurcation multiplier identity `f_r'(x0) · f_r'(x1) · f_r'(x2) ≃ 1`, and
packages the orbit as `windowInput : QuadInput` so `construct windowInput n nPos`
produces a certified prime period-`n` orbit for every `n > 0`.
-/

public section
namespace Purelib.Dynamics.Interval.AlgebraicCoeff

open Purelib.Data
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg normSq_mul)
open Purelib.Data.Gaussian.Norm.Coordinates (re_sub_sq_le_basic_normSq)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Order.Field
open Purelib.Polynomial.Approximation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (Strict)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence (coherentMul_respects)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Approximation.Gaussian.Provenance.Rational.Basic (RationalSidecar)
open Purelib.Dynamics.Interval.EndpointCover (Weak)
open Purelib.Dynamics.Interval.RationalMap (weakTrans strict_not_equiv weak_not_strict_rev
  strict_of_weak_strict strict_of_strict_weak strict_replace_both strict_of_sub_pos)

/-! ### Window-opening map `f_r(x) = (1 + 2√2) x (1 - x)` and its cubic factor -/

/-- Exact window-opening parameter `r = 1 + 2√2 = 1 + √8 ∈ ℚ(√2)`. -/
@[expose] def rWindow : QuadRat := ⟨1, 2⟩

/-- Logistic map `f_r(x) = r x (1 - x) = (-r) x^2 + r x` at `r = 1 + √8`. -/
@[expose] def logisticWindow : QuadPoly :=
  ⟨[⟨-1, -2⟩, ⟨1, 2⟩, ⟨0, 0⟩]⟩

/-- Formal derivative `f_r'(x) = (-2r) x + r = 2r(1/2 - x)` of `logisticWindow`. -/
@[expose] def logisticWindowDeriv : QuadPoly := logisticWindow.deriv

/-- Exact monic cubic in `ℚ(√2)[X]` whose three real roots form the period-3 saddle-node orbit
at `r = 1 + 2√2`:
`x^3 - ((10 + √2)/7) x^2 + ((13 + 16√2)/49) x + (31 - 41√2)/343`. -/
@[expose] def windowCubic : QuadPoly :=
  ⟨[⟨1, 0⟩, ⟨-(10 / 7), -(1 / 7)⟩, ⟨13 / 49, 16 / 49⟩, ⟨31 / 343, -(41 / 343)⟩]⟩

/-- Exact cofactor `Q(x) ∈ ℤ[√2][X]` satisfying `windowCubic(f_r(x)) = Q(x) · windowCubic(x)`. -/
@[expose] def windowQuotient : QuadPoly :=
  ⟨[⟨-25, -22⟩, ⟨33, 31⟩, ⟨-12, -10⟩, ⟨1, 0⟩]⟩

/-! ### Coherent arithmetic and sign helpers -/

private def exactRealW (q : Rational) :
    NamedEquivalent (Coherence.exact (realPoint q)).name (Coherence.exact (realPoint q)).conj.name := by
  have hEq := CoherentNamed.conj_exact (realPoint q)
  have hConj : (realPoint q).conj = realPoint q := by
    apply Gaussian.Basic.ext
    · rfl
    · change -(0 : Rational) = 0; decide
  rw [hConj] at hEq
  exact hEq.symm

private def real_addW {a b : CoherentNamed}
    (ha : NamedEquivalent a.name a.conj.name) (hb : NamedEquivalent b.name b.conj.name) :
    NamedEquivalent (a.add b).name (a.add b).conj.name := by
  let sa := RealProjection.source a
  let sb := RealProjection.source b
  have hAg := CoherentEvaluation.add_agrees a b sa sb (RealProjection.equivalent a ha) (RealProjection.equivalent b hb)
  have hS : ∀ k, (sa.add sb).sample k = Gaussian.Basic.conj ((sa.add sb).sample k) := fun k => by
    rw [GeometricApproximation.add_sample, Gaussian.Basic.conj_eq_canonical]
    have haIm := RealProjection.source_sample_im a k
    have hbIm := RealProjection.source_sample_im b k
    apply Gaussian.Basic.ext
    · rfl
    · change (sa.sample k).im + (sb.sample k).im = -((sa.sample k).im + (sb.sample k).im)
      rw [haIm, hbIm]; ring1
  exact hAg.trans ((CoherentNamed.conj_geometricWith (sa.add sb) (sa.add sb)
    (NamedEquivalent.refl _) hS).symm.trans
    (CoherentNamed.conj_respects (first := CoherentNamed.ofApproximation (sa.add sb).toApproximation) hAg.symm))

private def real_subW {a b : CoherentNamed}
    (ha : NamedEquivalent a.name a.conj.name) (hb : NamedEquivalent b.name b.conj.name) :
    NamedEquivalent (a.sub b).name (a.sub b).conj.name := by
  let sa := RealProjection.source a
  let sb := RealProjection.source b
  have hAg := CoherentEvaluation.add_agrees a b.neg sa sb.neg (RealProjection.equivalent a ha)
    (CoherentEvaluation.neg_agrees b sb (RealProjection.equivalent b hb))
  have hS : ∀ k, (sa.sub sb).sample k = Gaussian.Basic.conj ((sa.sub sb).sample k) := fun k => by
    rw [GeometricApproximation.sub_sample, Gaussian.Basic.conj_eq_canonical]
    have haIm := RealProjection.source_sample_im a k
    have hbIm := RealProjection.source_sample_im b k
    apply Gaussian.Basic.ext
    · rfl
    · change (sa.sample k).im - (sb.sample k).im = -((sa.sample k).im - (sb.sample k).im)
      rw [haIm, hbIm]; ring1
  exact hAg.trans ((CoherentNamed.conj_geometricWith (sa.sub sb) (sa.sub sb)
    (NamedEquivalent.refl _) hS).symm.trans
    (CoherentNamed.conj_respects (first := CoherentNamed.ofApproximation (sa.sub sb).toApproximation) hAg.symm))

private def real_mulW {a b : CoherentNamed}
    (ha : NamedEquivalent a.name a.conj.name) (hb : NamedEquivalent b.name b.conj.name) :
    NamedEquivalent (a.mul b).name (a.mul b).conj.name := by
  let sa := RealProjection.source a
  let sb := RealProjection.source b
  have hAg := CoherentEvaluation.mul_agrees a b sa sb (RealProjection.equivalent a ha) (RealProjection.equivalent b hb)
  have hS : ∀ k, (sa.mul sb).sample k = Gaussian.Basic.conj ((sa.mul sb).sample k) := fun k => by
    rw [GeometricApproximation.mul_sample, Gaussian.Basic.conj_eq_canonical]
    have haIm := RealProjection.source_sample_im a k
    have hbIm := RealProjection.source_sample_im b k
    apply Gaussian.Basic.ext
    · rfl
    · change (sa.sample k).re * (sb.sample k).im + (sa.sample k).im * (sb.sample k).re =
        -((sa.sample k).re * (sb.sample k).im + (sa.sample k).im * (sb.sample k).re)
      rw [haIm, hbIm]; ring1
  exact hAg.trans ((CoherentNamed.conj_geometricWith (sa.mul sb) (sa.mul sb)
    (NamedEquivalent.refl _) hS).symm.trans
    (CoherentNamed.conj_respects (first := CoherentNamed.ofApproximation (sa.mul sb).toApproximation) hAg.symm))

private theorem nat_le_max_leftW (a b : Nat) : a ≤ Nat.max a b := by
  change a ≤ if a ≤ b then b else a
  split
  · assumption
  · exact Nat.le_refl a

private theorem nat_le_max_rightW (a b : Nat) : b ≤ Nat.max a b := by
  change b ≤ if a ≤ b then b else a
  split
  · exact Nat.le_refl b
  · omega0

private def strict_addW {a b c d : CoherentNamed}
    (ha : NamedEquivalent a.name a.conj.name) (hb : NamedEquivalent b.name b.conj.name)
    (hc : NamedEquivalent c.name c.conj.name) (hd : NamedEquivalent d.name d.conj.name)
    (hab : Strict a b) (hcd : Strict c d) : Strict (a.add c) (b.add d) := by
  let sa := RealProjection.source a; let sb := RealProjection.source b
  let sc := RealProjection.source c; let sd := RealProjection.source d
  have h1 : Strict (CoherentNamed.ofApproximation sa.toApproximation)
      (CoherentNamed.ofApproximation sb.toApproximation) :=
    ((hab.replaceFirst (target := CoherentNamed.ofApproximation sa.toApproximation)
      (RealProjection.equivalent a ha)).2.val.replaceSecond
      (target := CoherentNamed.ofApproximation sb.toApproximation) (RealProjection.equivalent b hb)).2.val
  have h2 : Strict (CoherentNamed.ofApproximation sc.toApproximation)
      (CoherentNamed.ofApproximation sd.toApproximation) :=
    ((hcd.replaceFirst (target := CoherentNamed.ofApproximation sc.toApproximation)
      (RealProjection.equivalent c hc)).2.val.replaceSecond
      (target := CoherentNamed.ofApproximation sd.toApproximation) (RealProjection.equivalent d hd)).2.val
  let m1 := Nat.max (show Nat from h1.firstState) (show Nat from h2.firstState)
  let m2 := Nat.max (show Nat from h1.secondState) (show Nat from h2.secondState)
  have hSt : Strict (CoherentNamed.ofApproximation (sa.add sc).toApproximation)
      (CoherentNamed.ofApproximation (sb.add sd).toApproximation) :=
    { firstState := m1
      firstPersists := fun ⟨k, _, hk⟩ => ⟨k, Nat.zero_le k, hk⟩
      secondState := m2
      secondPersists := fun ⟨k, _, hk⟩ => ⟨k, Nat.zero_le k, hk⟩
      gap := h1.gap + h2.gap
      positive := by
        have h := add_lt_add_direct h1.positive h2.positive
        have e : (0 : Rational) + 0 = 0 := by decide
        rwa [e] at h
      lower := fun {vx vy} hvx hvy => by
        obtain ⟨k1, hk1, hvxEq⟩ := hvx; obtain ⟨k2, hk2, hvyEq⟩ := hvy
        have g1 : h1.gap ≤ (sb.sample k2).re - (sa.sample k1).re :=
          h1.lower ⟨k1, Nat.le_trans (nat_le_max_leftW _ _) hk1, rfl⟩
            ⟨k2, Nat.le_trans (nat_le_max_leftW _ _) hk2, rfl⟩
        have g2 : h2.gap ≤ (sd.sample k2).re - (sc.sample k1).re :=
          h2.lower ⟨k1, Nat.le_trans (nat_le_max_rightW _ _) hk1, rfl⟩
            ⟨k2, Nat.le_trans (nat_le_max_rightW _ _) hk2, rfl⟩
        rw [hvxEq, hvyEq]
        change h1.gap + h2.gap ≤ ((sb.add sd).sample k2).re - ((sa.add sc).sample k1).re
        rw [GeometricApproximation.add_sample, GeometricApproximation.add_sample]
        change h1.gap + h2.gap ≤ ((sb.sample k2).re + (sd.sample k2).re) - ((sa.sample k1).re + (sc.sample k1).re)
        have hSum := add_le_add_direct g1 g2
        have e : ((sb.sample k2).re - (sa.sample k1).re) + ((sd.sample k2).re - (sc.sample k1).re) =
            ((sb.sample k2).re + (sd.sample k2).re) - ((sa.sample k1).re + (sc.sample k1).re) := by ring1
        rwa [e] at hSum }
  have eqAC := CoherentEvaluation.add_agrees a c sa sc (RealProjection.equivalent a ha) (RealProjection.equivalent c hc)
  have eqBD := CoherentEvaluation.add_agrees b d sb sd (RealProjection.equivalent b hb) (RealProjection.equivalent d hd)
  exact strict_replace_both hSt eqAC.symm eqBD.symm

private def strict_add_rightW {a b c : CoherentNamed}
    (ha : NamedEquivalent a.name a.conj.name) (hb : NamedEquivalent b.name b.conj.name)
    (hc : NamedEquivalent c.name c.conj.name) (hab : Strict a b) : Strict (a.add c) (b.add c) := by
  let sa := RealProjection.source a; let sb := RealProjection.source b; let sc := RealProjection.source c
  have h1 : Strict (CoherentNamed.ofApproximation sa.toApproximation)
      (CoherentNamed.ofApproximation sb.toApproximation) :=
    ((hab.replaceFirst (target := CoherentNamed.ofApproximation sa.toApproximation)
      (RealProjection.equivalent a ha)).2.val.replaceSecond
      (target := CoherentNamed.ofApproximation sb.toApproximation) (RealProjection.equivalent b hb)).2.val
  have g4Pos : 0 < h1.gap / 4 := div_pos_direct h1.positive (by decide)
  let kC := sc.toApproximation.refineIndex 0 ((h1.gap / 4) ^ 2) (pow_pos_direct g4Pos 2)
  let m1 := Nat.max (show Nat from h1.firstState) kC
  let m2 := Nat.max (show Nat from h1.secondState) kC
  have hSt : Strict (CoherentNamed.ofApproximation (sa.add sc).toApproximation)
      (CoherentNamed.ofApproximation (sb.add sc).toApproximation) :=
    { firstState := m1
      firstPersists := fun ⟨k, _, hk⟩ => ⟨k, Nat.zero_le k, hk⟩
      secondState := m2
      secondPersists := fun ⟨k, _, hk⟩ => ⟨k, Nat.zero_le k, hk⟩
      gap := h1.gap / 2
      positive := div_pos_direct h1.positive (by decide)
      lower := fun {vx vy} hvx hvy => by
        obtain ⟨k1, hk1, hvxEq⟩ := hvx; obtain ⟨k2, hk2, hvyEq⟩ := hvy
        have g1 : h1.gap ≤ (sb.sample k2).re - (sa.sample k1).re :=
          h1.lower ⟨k1, Nat.le_trans (nat_le_max_leftW _ _) hk1, rfl⟩
            ⟨k2, Nat.le_trans (nat_le_max_leftW _ _) hk2, rfl⟩
        have hQ : quarterRadius sc.errorScale kC < (h1.gap / 4) ^ 2 :=
          sc.toApproximation.refineIndex_accurate 0 ((h1.gap / 4) ^ 2) (pow_pos_direct g4Pos 2)
        have hE1 : (sc.sample k1).re - (sc.sample kC).re ≤ h1.gap / 4 :=
          (Rat.Bounds.Square.signed_bounds_of_sq_le_sq g4Pos.le
            ((Gaussian.Norm.Coordinates.re_sub_sq_le_basic_normSq (sc.sample k1) (sc.sample kC)).trans
              ((sc.later_close (Nat.le_trans (nat_le_max_rightW _ _) hk1)).trans hQ.le))).2
        have hE2 : (sc.sample kC).re - (sc.sample k2).re ≤ h1.gap / 4 := by
          have h := neg_le_neg_direct (Rat.Bounds.Square.signed_bounds_of_sq_le_sq g4Pos.le
            ((Gaussian.Norm.Coordinates.re_sub_sq_le_basic_normSq (sc.sample k2) (sc.sample kC)).trans
              ((sc.later_close (Nat.le_trans (nat_le_max_rightW _ _) hk2)).trans hQ.le))).1
          have eL : -((sc.sample k2).re - (sc.sample kC).re) = (sc.sample kC).re - (sc.sample k2).re := by ring1
          have eR : -(-(h1.gap / 4)) = h1.gap / 4 := by ring1
          rwa [eL, eR] at h
        have hSub := sub_le_sub_direct g1 (add_le_add_direct hE1 hE2)
        have hHalf : h1.gap - (h1.gap / 4 + h1.gap / 4) = h1.gap / 2 := by
          rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
          have hC : (1 : Rational) - ((4 : Rational)⁻¹ + (4 : Rational)⁻¹) = (2 : Rational)⁻¹ := by decide
          calc h1.gap - (h1.gap * (4 : Rational)⁻¹ + h1.gap * (4 : Rational)⁻¹)
              = h1.gap * (1 - ((4 : Rational)⁻¹ + (4 : Rational)⁻¹)) := by ring1
            _ = h1.gap * (2 : Rational)⁻¹ := by rw [hC]
        rw [hHalf] at hSub
        have eR : ((sb.sample k2).re - (sa.sample k1).re) -
            (((sc.sample k1).re - (sc.sample kC).re) + ((sc.sample kC).re - (sc.sample k2).re)) =
            ((sb.sample k2).re + (sc.sample k2).re) - ((sa.sample k1).re + (sc.sample k1).re) := by ring1
        rw [eR] at hSub; rw [hvxEq, hvyEq]
        change h1.gap / 2 ≤ ((sb.add sc).sample k2).re - ((sa.add sc).sample k1).re
        rw [GeometricApproximation.add_sample, GeometricApproximation.add_sample]; exact hSub }
  have eqAC := CoherentEvaluation.add_agrees a c sa sc (RealProjection.equivalent a ha) (RealProjection.equivalent c hc)
  have eqBC := CoherentEvaluation.add_agrees b c sb sc (RealProjection.equivalent b hb) (RealProjection.equivalent c hc)
  exact strict_replace_both hSt eqAC.symm eqBC.symm

private def weak_addW {a b c d : CoherentNamed}
    (ha : NamedEquivalent a.name a.conj.name) (hb : NamedEquivalent b.name b.conj.name)
    (hc : NamedEquivalent c.name c.conj.name) (hd : NamedEquivalent d.name d.conj.name)
    (hab : Weak a b) (hcd : Weak c d) : Weak (a.add c) (b.add d) := by
  have addComm : ∀ x y : CoherentNamed, NamedEquivalent (x.add y).name (y.add x).name := fun x y => by
    let sx := GeometricApproximation.ofNamed x.name; let sy := GeometricApproximation.ofNamed y.name
    have h1 := CoherentEvaluation.add_agrees x y sx sy
      (CoherentEvaluation.named_agrees x) (CoherentEvaluation.named_agrees y)
    have h2 := CoherentEvaluation.add_agrees y x sy sx
      (CoherentEvaluation.named_agrees y) (CoherentEvaluation.named_agrees x)
    have hS : ∀ k, (sx.add sy).sample k = (sy.add sx).sample k := fun k => by
      rw [GeometricApproximation.add_sample, GeometricApproximation.add_sample]; ring1
    exact h1.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
      (sx.add sy).toApproximation (sy.add sx).toApproximation hS).toNamed.trans h2.symm)
  cases hab with
  | inl lt1 =>
    cases hcd with
    | inl lt2 => exact .inl (strict_addW ha hb hc hd lt1 lt2)
    | inr eq2 =>
      exact .inl ((strict_add_rightW ha hb hc lt1).replaceSecond (target := b.add d)
        (coherentAdd_respects b b c d (NamedEquivalent.refl _) eq2)).2.val
  | inr eq1 =>
    cases hcd with
    | inl lt2 =>
      exact .inl (strict_replace_both (strict_add_rightW hc hd ha lt2)
        (addComm c a) ((addComm d a).trans (coherentAdd_respects a b d d eq1 (NamedEquivalent.refl _))))
    | inr eq2 => exact .inr (coherentAdd_respects a b c d eq1 eq2)

private def strict_pos_mul_posW {a b : CoherentNamed}
    (ha : NamedEquivalent a.name a.conj.name) (hb : NamedEquivalent b.name b.conj.name)
    (haPos : Strict (Coherence.exact 0) a) (hbPos : Strict (Coherence.exact 0) b) :
    Strict (Coherence.exact 0) (a.mul b) := by
  have hZeroMul : NamedEquivalent ((Coherence.exact 0).mul b).name (Coherence.exact 0).name := by
    let sb := GeometricApproximation.ofNamed b.name
    have hAg := CoherentEvaluation.mul_agrees (Coherence.exact 0) b (GeometricApproximation.exact 0) sb
      (CoherentEvaluation.exact_agrees 0) (CoherentEvaluation.named_agrees b)
    have hS : ∀ k, ((GeometricApproximation.exact 0).mul sb).sample k =
        (GeometricApproximation.exact 0).sample k := fun k => by
      rw [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample, zero_mul]
    exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
      ((GeometricApproximation.exact 0).mul sb).toApproximation
      (GeometricApproximation.exact 0).toApproximation hS).toNamed.trans (CoherentEvaluation.exact_agrees 0).symm)
  exact ((RationalMap.strict_mul_pos haPos hbPos (CoherentNamed.conj_exact 0) ha hb).replaceFirst hZeroMul).2.val

private def strict_neg_mul_posW {a b : CoherentNamed}
    (ha : NamedEquivalent a.name a.conj.name) (hb : NamedEquivalent b.name b.conj.name)
    (haNeg : Strict a (Coherence.exact 0)) (hbPos : Strict (Coherence.exact 0) b) :
    Strict (a.mul b) (Coherence.exact 0) := by
  have hZeroMul : NamedEquivalent ((Coherence.exact 0).mul b).name (Coherence.exact 0).name := by
    let sb := GeometricApproximation.ofNamed b.name
    have hAg := CoherentEvaluation.mul_agrees (Coherence.exact 0) b (GeometricApproximation.exact 0) sb
      (CoherentEvaluation.exact_agrees 0) (CoherentEvaluation.named_agrees b)
    have hS : ∀ k, ((GeometricApproximation.exact 0).mul sb).sample k =
        (GeometricApproximation.exact 0).sample k := fun k => by
      rw [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample, zero_mul]
    exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
      ((GeometricApproximation.exact 0).mul sb).toApproximation
      (GeometricApproximation.exact 0).toApproximation hS).toNamed.trans (CoherentEvaluation.exact_agrees 0).symm)
  exact ((RationalMap.strict_mul_pos haNeg hbPos ha (CoherentNamed.conj_exact 0) hb).replaceSecond hZeroMul).2.val

private def strict_mul_negW {a b c : CoherentNamed}
    (ha : NamedEquivalent a.name a.conj.name) (hb : NamedEquivalent b.name b.conj.name)
    (hc : NamedEquivalent c.name c.conj.name)
    (hab : Strict a b) (hcNeg : Strict c (Coherence.exact 0)) : Strict (c.mul b) (c.mul a) := by
  have hNegPos : Strict (Coherence.exact 0) c.neg := by
    let sc := RealProjection.source c
    have h1 := (hcNeg.replaceFirst (target := CoherentNamed.ofApproximation sc.toApproximation)
      (RealProjection.equivalent c hc)).2.val
    have hSt : Strict (Coherence.exact 0) (CoherentNamed.ofApproximation sc.neg.toApproximation) :=
      { firstState := (Coherence.exact 0).name.state
        firstPersists := fun hv => hv
        secondState := h1.firstState
        secondPersists := fun ⟨k, _, hk⟩ => ⟨k, Nat.zero_le k, hk⟩
        gap := h1.gap
        positive := h1.positive
        lower := fun {v0 vx} hv0 hvx => by
          have hv0Eq : v0 = 0 := hv0; obtain ⟨k, hk, hvxEq⟩ := hvx
          have h := h1.lower ⟨k, hk, rfl⟩ (by change _ = _; rfl)
          rw [hv0Eq, hvxEq]
          change h1.gap ≤ (sc.neg.sample k).re - 0
          rw [GeometricApproximation.neg_sample]
          change h1.gap ≤ -(sc.sample k).re - 0
          have e : -(sc.sample k).re - 0 = 0 - (sc.sample k).re := by ring1
          rw [e]; exact h }
    exact (hSt.replaceSecond (CoherentEvaluation.neg_agrees c sc (RealProjection.equivalent c hc)).symm).2.val
  have hNegReal : NamedEquivalent c.neg.name c.neg.conj.name := by
    let sc := RealProjection.source c
    have hAg := CoherentEvaluation.neg_agrees c sc (RealProjection.equivalent c hc)
    have hS : ∀ k, sc.neg.sample k = Gaussian.Basic.conj (sc.neg.sample k) := fun k => by
      rw [GeometricApproximation.neg_sample, Gaussian.Basic.conj_eq_canonical]
      have hIm := RealProjection.source_sample_im c k
      apply Gaussian.Basic.ext
      · rfl
      · change -(sc.sample k).im = -(-(sc.sample k).im); rw [hIm]; ring1
    exact hAg.trans ((CoherentNamed.conj_geometricWith sc.neg sc.neg (NamedEquivalent.refl _) hS).symm.trans
      (CoherentNamed.conj_respects (first := CoherentNamed.ofApproximation sc.neg.toApproximation) hAg.symm))
  have hMul := RationalMap.strict_mul_pos hab hNegPos ha hb hNegReal
  -- `a * (-c) < b * (-c)` ⇒ `c * b < c * a` by negating both sides!
  have hSwap : ∀ x : CoherentNamed, NamedEquivalent (x.mul c.neg).name (c.mul x).neg.name := fun x => by
    let sx := GeometricApproximation.ofNamed x.name; let sc := GeometricApproximation.ofNamed c.name
    have h1 := CoherentEvaluation.mul_agrees x c.neg sx sc.neg
      (CoherentEvaluation.named_agrees x) (CoherentEvaluation.neg_agrees c sc (CoherentEvaluation.named_agrees c))
    have h2 := CoherentEvaluation.neg_agrees (c.mul x) (sc.mul sx)
      (CoherentEvaluation.mul_agrees c x sc sx (CoherentEvaluation.named_agrees c) (CoherentEvaluation.named_agrees x))
    have hS : ∀ k, (sx.mul sc.neg).sample k = (sc.mul sx).neg.sample k := fun k => by
      rw [GeometricApproximation.mul_sample, GeometricApproximation.neg_sample,
          GeometricApproximation.neg_sample, GeometricApproximation.mul_sample]; ring1
    exact h1.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
      (sx.mul sc.neg).toApproximation (sc.mul sx).neg.toApproximation hS).toNamed.trans h2.symm)
  have hNegLt := strict_replace_both hMul (hSwap a) (hSwap b)
  let sca := RealProjection.source (c.mul a); let scb := RealProjection.source (c.mul b)
  have h1 : Strict (CoherentNamed.ofApproximation sca.neg.toApproximation)
      (CoherentNamed.ofApproximation scb.neg.toApproximation) :=
    ((hNegLt.replaceFirst (target := CoherentNamed.ofApproximation sca.neg.toApproximation)
      (CoherentEvaluation.neg_agrees (c.mul a) sca (RealProjection.equivalent _ (real_mulW hc ha)))).2.val.replaceSecond
      (target := CoherentNamed.ofApproximation scb.neg.toApproximation)
      (CoherentEvaluation.neg_agrees (c.mul b) scb (RealProjection.equivalent _ (real_mulW hc hb)))).2.val
  have hRev : Strict (CoherentNamed.ofApproximation scb.toApproximation)
      (CoherentNamed.ofApproximation sca.toApproximation) :=
    { firstState := h1.secondState
      firstPersists := fun ⟨k, _, hk⟩ => ⟨k, Nat.zero_le k, hk⟩
      secondState := h1.firstState
      secondPersists := fun ⟨k, _, hk⟩ => ⟨k, Nat.zero_le k, hk⟩
      gap := h1.gap
      positive := h1.positive
      lower := fun {vx vy} hvx hvy => by
        obtain ⟨kb, hkb, hvxEq⟩ := hvx; obtain ⟨ka, hka, hvyEq⟩ := hvy
        have h := h1.lower ⟨ka, hka, rfl⟩ ⟨kb, hkb, rfl⟩
        change h1.gap ≤ (scb.neg.sample kb).re - (sca.neg.sample ka).re at h
        rw [GeometricApproximation.neg_sample, GeometricApproximation.neg_sample] at h
        change h1.gap ≤ -(scb.sample kb).re - -(sca.sample ka).re at h
        have e : -(scb.sample kb).re - -(sca.sample ka).re = (sca.sample ka).re - (scb.sample kb).re := by ring1
        rw [e] at h; rw [hvxEq, hvyEq]; exact h }
  exact strict_replace_both hRev
    (RealProjection.equivalent _ (real_mulW hc hb)).symm (RealProjection.equivalent _ (real_mulW hc ha)).symm

private def weak_mul_negW {a b c : CoherentNamed}
    (ha : NamedEquivalent a.name a.conj.name) (hb : NamedEquivalent b.name b.conj.name)
    (hc : NamedEquivalent c.name c.conj.name)
    (hab : Weak a b) (hcNeg : Strict c (Coherence.exact 0)) : Weak (c.mul b) (c.mul a) :=
  match hab with
  | .inl lt => .inl (strict_mul_negW ha hb hc lt hcNeg)
  | .inr eq => .inr (coherentMul_respects c c b a (NamedEquivalent.refl _) eq.symm)

private def weak_mul_nonneg_leftW {a b c : CoherentNamed}
    (ha : NamedEquivalent a.name a.conj.name) (hb : NamedEquivalent b.name b.conj.name)
    (hc : NamedEquivalent c.name c.conj.name)
    (hab : Weak a b) (hcNonneg : Weak (Coherence.exact 0) c) : Weak (a.mul c) (b.mul c) :=
  match hab, hcNonneg with
  | .inr eq, _ => .inr (coherentMul_respects a b c c eq (NamedEquivalent.refl _))
  | .inl lt, .inl pos => .inl (RationalMap.strict_mul_pos lt pos ha hb hc)
  | .inl _, .inr eq0 => by
    have hZ : ∀ x : CoherentNamed, NamedEquivalent (x.mul (Coherence.exact 0)).name (Coherence.exact 0).name :=
      fun x => by
        let sx := GeometricApproximation.ofNamed x.name
        have hAg := CoherentEvaluation.mul_agrees x (Coherence.exact 0) sx (GeometricApproximation.exact 0)
          (CoherentEvaluation.named_agrees x) (CoherentEvaluation.exact_agrees 0)
        have hS : ∀ k, (sx.mul (GeometricApproximation.exact 0)).sample k =
            (GeometricApproximation.exact 0).sample k := fun k => by
          rw [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample, mul_zero]
        exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
          (sx.mul (GeometricApproximation.exact 0)).toApproximation
          (GeometricApproximation.exact 0).toApproximation hS).toNamed.trans (CoherentEvaluation.exact_agrees 0).symm)
    exact .inr (((coherentMul_respects a a c (Coherence.exact 0) (NamedEquivalent.refl _) eq0.symm).trans (hZ a)).trans
      (((coherentMul_respects b b c (Coherence.exact 0) (NamedEquivalent.refl _) eq0.symm).trans (hZ b)).symm))

private def weak_mul_nonnegW {a b c d : CoherentNamed}
    (ha : NamedEquivalent a.name a.conj.name) (hb : NamedEquivalent b.name b.conj.name)
    (hc : NamedEquivalent c.name c.conj.name) (hd : NamedEquivalent d.name d.conj.name)
    (ha0 : Weak (Coherence.exact 0) a) (hc0 : Weak (Coherence.exact 0) c)
    (hab : Weak a b) (hcd : Weak c d) : Weak (a.mul c) (b.mul d) := by
  have hb0 : Weak (Coherence.exact 0) b := weakTrans ha0 hab
  have h1 := weak_mul_nonneg_leftW ha hb hc hab hc0
  have h2 := weak_mul_nonneg_leftW hc hd hb hcd hb0
  have mulComm : ∀ x y : CoherentNamed, NamedEquivalent (x.mul y).name (y.mul x).name := fun x y => by
    let sx := GeometricApproximation.ofNamed x.name; let sy := GeometricApproximation.ofNamed y.name
    have h1 := CoherentEvaluation.mul_agrees x y sx sy
      (CoherentEvaluation.named_agrees x) (CoherentEvaluation.named_agrees y)
    have h2 := CoherentEvaluation.mul_agrees y x sy sx
      (CoherentEvaluation.named_agrees y) (CoherentEvaluation.named_agrees x)
    have hS : ∀ k, (sx.mul sy).sample k = (sy.mul sx).sample k := fun k => by
      rw [GeometricApproximation.mul_sample, GeometricApproximation.mul_sample]; ring1
    exact h1.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
      (sx.mul sy).toApproximation (sy.mul sx).toApproximation hS).toNamed.trans h2.symm)
  exact weakTrans h1 (weakTrans (.inr (mulComm b c)) (weakTrans h2 (.inr (mulComm d b))))

/-- Cancel a strictly positive factor `a > 0` from `a · b ≃ 0`. -/
private def cancel_pos_mul_zero {a b : CoherentNamed}
    (aReal : NamedEquivalent a.name a.conj.name)
    (haPos : Strict (Coherence.exact 0) a)
    (hZero : NamedEquivalent (a.mul b).name (Coherence.exact 0).name) :
    NamedEquivalent b.name (Coherence.exact 0).name :=
  cancel_nonzero_mul_zero aReal (.inl haPos) hZero

/-! ### Exact divisibility `windowCubic(f_r(x)) ≃ windowQuotient(x) · windowCubic(x)` -/

/-- Any `QuadPoly` whose coefficient list contains only `QuadRat.zero` evaluates to `0`. -/
private def evalCoherent_of_allZero (spec : QuadSpec) (P : QuadPoly)
    (hAll : P.coeffs.all (fun c => decide (c = QuadRat.zero)) = true) (x : CoherentNamed) :
    NamedEquivalent (P.evalCoherent spec.sqrtD x).name (Coherence.exact 0).name := by
  have hFold : ∀ (cs : List QuadRat) (acc : CoherentNamed),
      cs.all (fun c => decide (c = QuadRat.zero)) = true →
      NamedEquivalent acc.name (Coherence.exact 0).name →
      NamedEquivalent
        (cs.foldl (fun a c => (a.mul x).add (c.toCoherent spec.sqrtD)) acc).name
        (Coherence.exact 0).name := by
    intro cs
    induction cs with
    | nil => intro _ _ h; exact h
    | cons c rest ih =>
      intro acc hA hAcc
      dsimp only [List.all] at hA
      cases hC : decide (c = QuadRat.zero) with
      | false => rw [hC] at hA; cases hA
      | true =>
        rw [hC] at hA
        have hc0 : c = QuadRat.zero := of_decide_eq_true hC
        apply ih _ hA
        have hStep : NamedEquivalent ((acc.mul x).add (c.toCoherent spec.sqrtD)).name (Coherence.exact 0).name := by
          rw [hc0]
          have hZ0 : NamedEquivalent (QuadRat.zero.toCoherent spec.sqrtD).name (Coherence.exact 0).name :=
            QuadRat.toCoherent_ofRat spec 0
          let sx := GeometricApproximation.ofNamed x.name
          have h0 : NamedEquivalent (((Coherence.exact 0).mul x).add (Coherence.exact 0)).name
              (Coherence.exact 0).name := by
            have hAg := CoherentEvaluation.add_agrees _ _ ((GeometricApproximation.exact 0).mul sx)
              (GeometricApproximation.exact 0)
              (CoherentEvaluation.mul_agrees _ _ (GeometricApproximation.exact 0) sx
                (CoherentEvaluation.exact_agrees 0) (CoherentEvaluation.named_agrees x))
              (CoherentEvaluation.exact_agrees 0)
            have hS : ∀ k, (((GeometricApproximation.exact 0).mul sx).add (GeometricApproximation.exact 0)).sample k =
                (GeometricApproximation.exact 0).sample k := fun k => by
              rw [GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
                  GeometricApproximation.exact_sample, zero_mul, add_zero]
            exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
              (((GeometricApproximation.exact 0).mul sx).add (GeometricApproximation.exact 0)).toApproximation
              (GeometricApproximation.exact 0).toApproximation hS).toNamed.trans
              (CoherentEvaluation.exact_agrees 0).symm)
          exact (coherentAdd_respects _ _ _ _
            (coherentMul_respects acc (Coherence.exact 0) x x hAcc (NamedEquivalent.refl _)) hZ0).trans h0
        exact hStep
  exact hFold P.coeffs (Coherence.exact 0) hAll (NamedEquivalent.refl _)

private theorem windowCubic_div_diff_allZero :
    ((windowCubic.compose 2 logisticWindow).sub (windowQuotient.mul 2 windowCubic)).coeffs.all
      (fun c => decide (c = QuadRat.zero)) = true := by decide +kernel

/-- Exact algebraic divisibility `windowCubic(f_r(x)) ≃ windowQuotient(x) · windowCubic(x)`. -/
def windowCubic_compose_logisticWindow (x : CoherentNamed) :
    NamedEquivalent
      (windowCubic.evalCoherent sqrtTwoSpec.sqrtD (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD x)).name
      ((windowQuotient.evalCoherent sqrtTwoSpec.sqrtD x).mul
        (windowCubic.evalCoherent sqrtTwoSpec.sqrtD x)).name := by
  have hDiff0 := evalCoherent_of_allZero sqrtTwoSpec
    ((windowCubic.compose 2 logisticWindow).sub (windowQuotient.mul 2 windowCubic))
    windowCubic_div_diff_allZero x
  have hSub0 : NamedEquivalent
      (((windowCubic.compose 2 logisticWindow).evalCoherent sqrtTwoSpec.sqrtD x).sub
        ((windowQuotient.mul 2 windowCubic).evalCoherent sqrtTwoSpec.sqrtD x)).name
      (Coherence.exact 0).name :=
    (QuadPoly.evalCoherent_sub sqrtTwoSpec (windowCubic.compose 2 logisticWindow)
      (windowQuotient.mul 2 windowCubic) x).symm.trans hDiff0
  have hEqCompMul : NamedEquivalent
      ((windowCubic.compose 2 logisticWindow).evalCoherent sqrtTwoSpec.sqrtD x).name
      ((windowQuotient.mul 2 windowCubic).evalCoherent sqrtTwoSpec.sqrtD x).name := by
    let a := (windowCubic.compose 2 logisticWindow).evalCoherent sqrtTwoSpec.sqrtD x
    let b := (windowQuotient.mul 2 windowCubic).evalCoherent sqrtTwoSpec.sqrtD x
    let sa := GeometricApproximation.ofNamed a.name; let sb := GeometricApproximation.ofNamed b.name
    have hAddB := coherentAdd_respects (a.sub b) (Coherence.exact 0) b b hSub0 (NamedEquivalent.refl _)
    have hL : NamedEquivalent ((a.sub b).add b).name a.name := by
      have hAg := CoherentEvaluation.add_agrees (a.sub b) b (sa.add sb.neg) sb
        (CoherentEvaluation.add_agrees a b.neg sa sb.neg (CoherentEvaluation.named_agrees a)
          (CoherentEvaluation.neg_agrees b sb (CoherentEvaluation.named_agrees b))) (CoherentEvaluation.named_agrees b)
      have hS : ∀ k, ((sa.add sb.neg).add sb).sample k = sa.sample k := fun k => by
        rw [GeometricApproximation.add_sample, GeometricApproximation.add_sample,
            GeometricApproximation.neg_sample]; ring1
      exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
        ((sa.add sb.neg).add sb).toApproximation sa.toApproximation hS).toNamed.trans
        (CoherentEvaluation.named_agrees a).symm)
    have hR : NamedEquivalent ((Coherence.exact 0).add b).name b.name := by
      have hAg := CoherentEvaluation.add_agrees (Coherence.exact 0) b (GeometricApproximation.exact 0) sb
        (CoherentEvaluation.exact_agrees 0) (CoherentEvaluation.named_agrees b)
      have hS : ∀ k, ((GeometricApproximation.exact 0).add sb).sample k = sb.sample k := fun k => by
        rw [GeometricApproximation.add_sample, GeometricApproximation.exact_sample, zero_add]
      exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
        ((GeometricApproximation.exact 0).add sb).toApproximation sb.toApproximation hS).toNamed.trans
        (CoherentEvaluation.named_agrees b).symm)
    exact hL.symm.trans (hAddB.trans hR)
  have hComp := QuadPoly.evalCoherent_compose sqrtTwoSpec windowCubic logisticWindow x
  rw [sqrtTwoSpec_d] at hComp
  have hMul := QuadPoly.evalCoherent_mul sqrtTwoSpec windowQuotient windowCubic x
  rw [sqrtTwoSpec_d] at hMul
  exact hComp.symm.trans (hEqCompMul.trans hMul)

/-- Invariance of the root locus of `windowCubic` under `logisticWindow`. -/
def windowCubic_zero_map {x : CoherentNamed}
    (hx : NamedEquivalent (windowCubic.evalCoherent sqrtTwoSpec.sqrtD x).name (Coherence.exact 0).name) :
    NamedEquivalent
      (windowCubic.evalCoherent sqrtTwoSpec.sqrtD (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD x)).name
      (Coherence.exact 0).name := by
  have hZeroMul : NamedEquivalent
      ((windowQuotient.evalCoherent sqrtTwoSpec.sqrtD x).mul (Coherence.exact 0)).name
      (Coherence.exact 0).name := by
    let sq := GeometricApproximation.ofNamed (windowQuotient.evalCoherent sqrtTwoSpec.sqrtD x).name
    have hAg := CoherentEvaluation.mul_agrees _ _ sq (GeometricApproximation.exact 0)
      (CoherentEvaluation.named_agrees _) (CoherentEvaluation.exact_agrees 0)
    have hS : ∀ k, (sq.mul (GeometricApproximation.exact 0)).sample k =
        (GeometricApproximation.exact 0).sample k := fun k => by
      rw [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample, mul_zero]
    exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
      (sq.mul (GeometricApproximation.exact 0)).toApproximation
      (GeometricApproximation.exact 0).toApproximation hS).toNamed.trans (CoherentEvaluation.exact_agrees 0).symm)
  exact (windowCubic_compose_logisticWindow x).trans
    ((coherentMul_respects (windowQuotient.evalCoherent sqrtTwoSpec.sqrtD x) _ _ _
      (NamedEquivalent.refl _) hx).trans hZeroMul)

/-! ### Monotonicity of `windowCubic` and `logisticWindow` on certified brackets -/

/-- Secant identity for `windowCubic`:
`c(v) - c(u) ≃ (v - u) · (v^2 + u·v + u^2 + c2·(u + v) + c1)`. -/
private def windowCubic_secant (u v : CoherentNamed) :
    let c2 := (⟨-(10 / 7), -(1 / 7)⟩ : QuadRat).toCoherent sqrtTwoSpec.sqrtD
    let c1 := (⟨13 / 49, 16 / 49⟩ : QuadRat).toCoherent sqrtTwoSpec.sqrtD
    NamedEquivalent
      ((windowCubic.evalCoherent sqrtTwoSpec.sqrtD v).sub (windowCubic.evalCoherent sqrtTwoSpec.sqrtD u)).name
      ((v.sub u).mul ((((v.mul v).add (u.mul v)).add (u.mul u)).add ((c2.mul (u.add v)).add c1))).name := by
  let c2 := (⟨-(10 / 7), -(1 / 7)⟩ : QuadRat).toCoherent sqrtTwoSpec.sqrtD
  let c1 := (⟨13 / 49, 16 / 49⟩ : QuadRat).toCoherent sqrtTwoSpec.sqrtD
  let c0 := (⟨31 / 343, -(41 / 343)⟩ : QuadRat).toCoherent sqrtTwoSpec.sqrtD
  let su := GeometricApproximation.ofNamed u.name
  let sv := GeometricApproximation.ofNamed v.name
  let sc2 := GeometricApproximation.ofNamed c2.name
  let sc1 := GeometricApproximation.ofNamed c1.name
  let sc0 := GeometricApproximation.ofNamed c0.name
  have eqU := CoherentEvaluation.named_agrees u; have eqV := CoherentEvaluation.named_agrees v
  have eqC2 := CoherentEvaluation.named_agrees c2; have eqC1 := CoherentEvaluation.named_agrees c1
  have eqC0 := CoherentEvaluation.named_agrees c0
  have hEvalForm : ∀ (x : CoherentNamed) (sx : GeometricApproximation),
      NamedEquivalent x.name sx.toApproximation.toNamed →
      NamedEquivalent (windowCubic.evalCoherent sqrtTwoSpec.sqrtD x).name
        ((((((sx.mul sx).mul sx).add (sc2.mul (sx.mul sx))).add (sc1.mul sx)).add sc0)).toApproximation.toNamed :=
    fun x sx eqX => by
      -- Unfold `windowCubic.evalCoherent`: `((((0*x + 1)*x + c2)*x + c1)*x + c0)`.
      have h1 : NamedEquivalent ((QuadRat.mk 1 0).toCoherent sqrtTwoSpec.sqrtD).name (Coherence.exact 1).name :=
        QuadRat.toCoherent_ofRat sqrtTwoSpec 1
      let s0 := GeometricApproximation.exact 0
      let s1 := GeometricApproximation.exact 1
      let step1 := (s0.mul sx).add s1
      let step2 := (step1.mul sx).add sc2
      let step3 := (step2.mul sx).add sc1
      let step4 := (step3.mul sx).add sc0
      have hAg : NamedEquivalent (windowCubic.evalCoherent sqrtTwoSpec.sqrtD x).name step4.toApproximation.toNamed :=
        CoherentEvaluation.add_agrees _ _ (step3.mul sx) sc0
          (CoherentEvaluation.mul_agrees _ _ step3 sx
            (CoherentEvaluation.add_agrees _ _ (step2.mul sx) sc1
              (CoherentEvaluation.mul_agrees _ _ step2 sx
                (CoherentEvaluation.add_agrees _ _ (step1.mul sx) sc2
                  (CoherentEvaluation.mul_agrees _ _ step1 sx
                    (CoherentEvaluation.add_agrees _ _ (s0.mul sx) s1
                      (CoherentEvaluation.mul_agrees _ _ s0 sx (CoherentEvaluation.exact_agrees 0) eqX)
                      (h1.trans (CoherentEvaluation.exact_agrees 1))) eqX) eqC2) eqX) eqC1) eqX) eqC0
      have hS : ∀ k, step4.sample k =
          ((((((sx.mul sx).mul sx).add (sc2.mul (sx.mul sx))).add (sc1.mul sx)).add sc0)).sample k := fun k => by
        dsimp only [step4, step3, step2, step1, s0, s1]
        simp only [GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
            GeometricApproximation.exact_sample]
        ring1
      exact hAg.trans (Sequence.Equivalence.approximationEquivalentOfSamplesEq
        step4.toApproximation
        ((((((sx.mul sx).mul sx).add (sc2.mul (sx.mul sx))).add (sc1.mul sx)).add sc0)).toApproximation hS).toNamed
  let pv := (((((sv.mul sv).mul sv).add (sc2.mul (sv.mul sv))).add (sc1.mul sv)).add sc0)
  let pu := (((((su.mul su).mul su).add (sc2.mul (su.mul su))).add (sc1.mul su)).add sc0)
  have hL := CoherentEvaluation.add_agrees _ _ pv pu.neg (hEvalForm v sv eqV)
    (CoherentEvaluation.neg_agrees _ pu (hEvalForm u su eqU))
  let rhs := (sv.add su.neg).mul ((((sv.mul sv).add (su.mul sv)).add (su.mul su)).add ((sc2.mul (su.add sv)).add sc1))
  have hR := CoherentEvaluation.mul_agrees _ _ (sv.add su.neg)
    ((((sv.mul sv).add (su.mul sv)).add (su.mul su)).add ((sc2.mul (su.add sv)).add sc1))
    (CoherentEvaluation.add_agrees v u.neg sv su.neg eqV (CoherentEvaluation.neg_agrees u su eqU))
    (CoherentEvaluation.add_agrees _ _ (((sv.mul sv).add (su.mul sv)).add (su.mul su))
      ((sc2.mul (su.add sv)).add sc1)
      (CoherentEvaluation.add_agrees _ _ ((sv.mul sv).add (su.mul sv)) (su.mul su)
        (CoherentEvaluation.add_agrees _ _ (sv.mul sv) (su.mul sv)
          (CoherentEvaluation.mul_agrees v v sv sv eqV eqV) (CoherentEvaluation.mul_agrees u v su sv eqU eqV))
        (CoherentEvaluation.mul_agrees u u su su eqU eqU))
      (CoherentEvaluation.add_agrees _ _ (sc2.mul (su.add sv)) sc1
        (CoherentEvaluation.mul_agrees c2 (u.add v) sc2 (su.add sv) eqC2
          (CoherentEvaluation.add_agrees u v su sv eqU eqV)) eqC1))
  have hS : ∀ k, (pv.add pu.neg).sample k = rhs.sample k := fun k => by
    dsimp only [pv, pu, rhs]
    simp only [GeometricApproximation.add_sample, GeometricApproximation.neg_sample,
        GeometricApproximation.mul_sample]
    ring1
  exact hL.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
    (pv.add pu.neg).toApproximation rhs.toApproximation hS).toNamed.trans hR.symm)

/-- Uniqueness of roots of `windowCubic` on any non-negative interval `[lo, hi]` where the
elementary secant-slope bound has constant sign (either `0 < 3 lo^2 + 2 c2 hi + c1` or
`3 hi^2 + 2 c2 lo + c1 < 0`). -/
private def windowCubic_unique_root_on (lo hi : Rational) (hLoNn : 0 ≤ lo)
    (hSlope :
      PLift (((QuadRat.ofRat (3 * lo * lo)).add
        (((QuadRat.mk (-(10 / 7)) (-(1 / 7))).mul 2 (QuadRat.ofRat (2 * hi))).add ⟨13 / 49, 16 / 49⟩)).sign 2 = 1) ⊕
      PLift (((QuadRat.ofRat (3 * hi * hi)).add
        (((QuadRat.mk (-(10 / 7)) (-(1 / 7))).mul 2 (QuadRat.ofRat (2 * lo))).add ⟨13 / 49, 16 / 49⟩)).sign 2 = -1))
    {x y : CoherentNamed}
    (xReal : NamedEquivalent x.name x.conj.name) (yReal : NamedEquivalent y.name y.conj.name)
    (hxLo : Weak (Coherence.exact (realPoint lo)) x) (hxHi : Weak x (Coherence.exact (realPoint hi)))
    (hyLo : Weak (Coherence.exact (realPoint lo)) y) (hyHi : Weak y (Coherence.exact (realPoint hi)))
    (hx0 : NamedEquivalent (windowCubic.evalCoherent sqrtTwoSpec.sqrtD x).name (Coherence.exact 0).name)
    (hy0 : NamedEquivalent (windowCubic.evalCoherent sqrtTwoSpec.sqrtD y).name (Coherence.exact 0).name) :
    NamedEquivalent x.name y.name := by
  let c2Q : QuadRat := ⟨-(10 / 7), -(1 / 7)⟩
  let c1Q : QuadRat := ⟨13 / 49, 16 / 49⟩
  let c2 := c2Q.toCoherent sqrtTwoSpec.sqrtD
  let c1 := c1Q.toCoherent sqrtTwoSpec.sqrtD
  have hc2Real := c2Q.toCoherent_real sqrtTwoSpec
  have hc1Real := c1Q.toCoherent_real sqrtTwoSpec
  have hc2Neg : Strict c2 (Coherence.exact 0) :=
    QuadRat.sign_neg sqrtTwoSpec c2Q (by rw [sqrtTwoSpec_d]; decide +kernel)
  let u := x; let v := y
  have uReal := xReal; have vReal := yReal
  have huLo := hxLo; have huHi := hxHi; have hvLo := hyLo; have hvHi := hyHi
  have hu0 := hx0; have hv0 := hy0
  let loCh := Coherence.exact (realPoint lo)
  let hiCh := Coherence.exact (realPoint hi)
  have hLo0 : Weak (Coherence.exact 0) loCh :=
    if hEq : lo = 0 then .inr (by dsimp only [loCh]; rw [hEq]; exact NamedEquivalent.refl _)
    else .inl (exactRatStrict (lt_of_le_of_ne hLoNn (fun h => hEq h.symm)))
  have hLoReal := exactRealW lo; have hHiReal := exactRealW hi
  have hU0 : Weak (Coherence.exact 0) u := weakTrans hLo0 huLo
  have hV0 : Weak (Coherence.exact 0) v := weakTrans hLo0 hvLo
  let slope := (((v.mul v).add (u.mul v)).add (u.mul u)).add ((c2.mul (u.add v)).add c1)
  have hSlopeReal : NamedEquivalent slope.name slope.conj.name :=
    real_addW (real_addW (real_addW (real_mulW vReal vReal) (real_mulW uReal vReal)) (real_mulW uReal uReal))
      (real_addW (real_mulW hc2Real (real_addW uReal vReal)) hc1Real)
  have hProd0 : NamedEquivalent ((v.sub u).mul slope).name (Coherence.exact 0).name := by
    have hSub0 : NamedEquivalent ((windowCubic.evalCoherent sqrtTwoSpec.sqrtD v).sub
        (windowCubic.evalCoherent sqrtTwoSpec.sqrtD u)).name (Coherence.exact 0).name := by
      have h1 := (Name.Coherent.Law.Arithmetic.subtraction_respects _ _ _ _ hv0 hu0).equivalent
      have h00 : NamedEquivalent ((Coherence.exact 0).sub (Coherence.exact 0)).name (Coherence.exact 0).name := by
        have hAg := CoherentEvaluation.add_agrees (Coherence.exact 0) (Coherence.exact 0).neg
          (GeometricApproximation.exact 0) (GeometricApproximation.exact 0).neg
          (CoherentEvaluation.exact_agrees 0) (CoherentEvaluation.neg_agrees _ _ (CoherentEvaluation.exact_agrees 0))
        have hS : ∀ k, ((GeometricApproximation.exact 0).add (GeometricApproximation.exact 0).neg).sample k =
            (GeometricApproximation.exact 0).sample k := fun k => by
          rw [GeometricApproximation.add_sample, GeometricApproximation.neg_sample,
              GeometricApproximation.exact_sample]; ring1
        exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
          ((GeometricApproximation.exact 0).add (GeometricApproximation.exact 0).neg).toApproximation
          (GeometricApproximation.exact 0).toApproximation hS).toNamed.trans (CoherentEvaluation.exact_agrees 0).symm)
      exact h1.trans h00
    exact (windowCubic_secant u v).symm.trans hSub0
  -- Helper: exact rational `3 * q * q ≃ (q*q + q*q) + q*q` and `2 * q ≃ q + q`.
  have hRat3Sq : ∀ q : Rational,
      NamedEquivalent (Coherence.exact (realPoint (3 * q * q))).name
        ((((Coherence.exact (realPoint q)).mul (Coherence.exact (realPoint q))).add
          ((Coherence.exact (realPoint q)).mul (Coherence.exact (realPoint q)))).add
          ((Coherence.exact (realPoint q)).mul (Coherence.exact (realPoint q)))).name := fun q => by
    let sq := GeometricApproximation.exact (realPoint q)
    have eqQ := CoherentEvaluation.exact_agrees (realPoint q)
    have hAg := CoherentEvaluation.add_agrees _ _ ((sq.mul sq).add (sq.mul sq)) (sq.mul sq)
      (CoherentEvaluation.add_agrees _ _ (sq.mul sq) (sq.mul sq)
        (CoherentEvaluation.mul_agrees _ _ sq sq eqQ eqQ)
        (CoherentEvaluation.mul_agrees _ _ sq sq eqQ eqQ))
      (CoherentEvaluation.mul_agrees _ _ sq sq eqQ eqQ)
    have hS : ∀ k, (GeometricApproximation.exact (realPoint (3 * q * q))).sample k =
        (((sq.mul sq).add (sq.mul sq)).add (sq.mul sq)).sample k := fun k => by
      dsimp only [sq]
      simp only [GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
          GeometricApproximation.exact_sample]
      apply Gaussian.Basic.ext
      · change 3 * q * q = (q * q - 0 * 0 + (q * q - 0 * 0)) + (q * q - 0 * 0); ring1
      · change (0 : Rational) = (q * 0 + 0 * q + (q * 0 + 0 * q)) + (q * 0 + 0 * q); ring1
    exact (CoherentEvaluation.exact_agrees _).trans
      ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
        (GeometricApproximation.exact (realPoint (3 * q * q))).toApproximation
        (((sq.mul sq).add (sq.mul sq)).add (sq.mul sq)).toApproximation hS).toNamed.trans hAg.symm)
  have hRat2 : ∀ q : Rational,
      NamedEquivalent (Coherence.exact (realPoint (2 * q))).name
        ((Coherence.exact (realPoint q)).add (Coherence.exact (realPoint q))).name := fun q => by
    let sq := GeometricApproximation.exact (realPoint q)
    have hAg := CoherentEvaluation.add_agrees _ _ sq sq
      (CoherentEvaluation.exact_agrees _) (CoherentEvaluation.exact_agrees _)
    have hS : ∀ k, (GeometricApproximation.exact (realPoint (2 * q))).sample k =
        (sq.add sq).sample k := fun k => by
      dsimp only [sq]
      simp only [GeometricApproximation.add_sample, GeometricApproximation.exact_sample]
      apply Gaussian.Basic.ext
      · change 2 * q = q + q; ring1
      · change (0 : Rational) = 0 + 0; ring1
    exact (CoherentEvaluation.exact_agrees _).trans
      ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
        (GeometricApproximation.exact (realPoint (2 * q))).toApproximation
        (sq.add sq).toApproximation hS).toNamed.trans hAg.symm)
  have hMul2Coherent : ∀ p q : QuadRat,
      NamedEquivalent ((p.mul 2 q).toCoherent sqrtTwoSpec.sqrtD).name
        ((p.toCoherent sqrtTwoSpec.sqrtD).mul (q.toCoherent sqrtTwoSpec.sqrtD)).name := fun p q => by
    have h := QuadRat.toCoherent_mul sqrtTwoSpec p q
    rw [sqrtTwoSpec_d] at h
    exact h
  have hSlopeNz : Strict (Coherence.exact 0) slope ⊕ Strict slope (Coherence.exact 0) := by
    match tryDecideSignUp slope (1 / 16) (by decide) 12 with
    | some h => exact h
    | none =>
    cases hSlope with
    | inl hPosS =>
      let bndQ := (QuadRat.ofRat (3 * lo * lo)).add ((c2Q.mul 2 (QuadRat.ofRat (2 * hi))).add c1Q)
      have hBndPos : Strict (Coherence.exact 0) (bndQ.toCoherent sqrtTwoSpec.sqrtD) :=
        QuadRat.sign_pos sqrtTwoSpec bndQ (by rw [sqrtTwoSpec_d]; exact hPosS.down)
      have hBndEq : NamedEquivalent (bndQ.toCoherent sqrtTwoSpec.sqrtD).name
          (((((loCh.mul loCh).add (loCh.mul loCh)).add (loCh.mul loCh))).add
            ((c2.mul (hiCh.add hiCh)).add c1)).name :=
        (QuadRat.toCoherent_add sqrtTwoSpec _ _).trans (coherentAdd_respects _ _ _ _
          ((QuadRat.toCoherent_ofRat sqrtTwoSpec _).trans (hRat3Sq lo))
          ((QuadRat.toCoherent_add sqrtTwoSpec _ _).trans (coherentAdd_respects _ _ _ _
            ((hMul2Coherent c2Q (QuadRat.ofRat (2 * hi))).trans
              (coherentMul_respects c2 c2 _ _
                (NamedEquivalent.refl _) ((QuadRat.toCoherent_ofRat sqrtTwoSpec _).trans (hRat2 hi))))
            (NamedEquivalent.refl _))))
      have hQuadGe : Weak (((loCh.mul loCh).add (loCh.mul loCh)).add (loCh.mul loCh))
          (((v.mul v).add (u.mul v)).add (u.mul u)) :=
        weak_addW (real_addW (real_mulW hLoReal hLoReal) (real_mulW hLoReal hLoReal))
          (real_addW (real_mulW vReal vReal) (real_mulW uReal vReal))
          (real_mulW hLoReal hLoReal) (real_mulW uReal uReal)
          (weak_addW (real_mulW hLoReal hLoReal) (real_mulW vReal vReal)
            (real_mulW hLoReal hLoReal) (real_mulW uReal vReal)
            (weak_mul_nonnegW hLoReal vReal hLoReal vReal hLo0 hLo0 hvLo hvLo)
            (weak_mul_nonnegW hLoReal uReal hLoReal vReal hLo0 hLo0 huLo hvLo))
          (weak_mul_nonnegW hLoReal uReal hLoReal uReal hLo0 hLo0 huLo huLo)
      have hLinGe : Weak (c2.mul (hiCh.add hiCh)) (c2.mul (u.add v)) :=
        weak_mul_negW (real_addW uReal vReal) (real_addW hHiReal hHiReal) hc2Real
          (weak_addW uReal hHiReal vReal hHiReal huHi hvHi) hc2Neg
      have hBndLeSlope : Weak (bndQ.toCoherent sqrtTwoSpec.sqrtD) slope :=
        weakTrans (.inr hBndEq) (weak_addW
          (real_addW (real_addW (real_mulW hLoReal hLoReal) (real_mulW hLoReal hLoReal)) (real_mulW hLoReal hLoReal))
          (real_addW (real_addW (real_mulW vReal vReal) (real_mulW uReal vReal)) (real_mulW uReal uReal))
          (real_addW (real_mulW hc2Real (real_addW hHiReal hHiReal)) hc1Real)
          (real_addW (real_mulW hc2Real (real_addW uReal vReal)) hc1Real)
          hQuadGe
          (weak_addW (real_mulW hc2Real (real_addW hHiReal hHiReal)) (real_mulW hc2Real (real_addW uReal vReal))
            hc1Real hc1Real hLinGe (.inr (NamedEquivalent.refl _))))
      exact .inl (strict_of_strict_weak hBndPos hBndLeSlope)
    | inr hNegS =>
      let bndQ := (QuadRat.ofRat (3 * hi * hi)).add ((c2Q.mul 2 (QuadRat.ofRat (2 * lo))).add c1Q)
      have hBndNeg : Strict (bndQ.toCoherent sqrtTwoSpec.sqrtD) (Coherence.exact 0) :=
        QuadRat.sign_neg sqrtTwoSpec bndQ (by rw [sqrtTwoSpec_d]; exact hNegS.down)
      have hBndEq : NamedEquivalent (bndQ.toCoherent sqrtTwoSpec.sqrtD).name
          (((((hiCh.mul hiCh).add (hiCh.mul hiCh)).add (hiCh.mul hiCh))).add
            ((c2.mul (loCh.add loCh)).add c1)).name :=
        (QuadRat.toCoherent_add sqrtTwoSpec _ _).trans (coherentAdd_respects _ _ _ _
          ((QuadRat.toCoherent_ofRat sqrtTwoSpec _).trans (hRat3Sq hi))
          ((QuadRat.toCoherent_add sqrtTwoSpec _ _).trans (coherentAdd_respects _ _ _ _
            ((hMul2Coherent c2Q (QuadRat.ofRat (2 * lo))).trans
              (coherentMul_respects c2 c2 _ _
                (NamedEquivalent.refl _) ((QuadRat.toCoherent_ofRat sqrtTwoSpec _).trans (hRat2 lo))))
            (NamedEquivalent.refl _))))
      have hQuadLe : Weak (((v.mul v).add (u.mul v)).add (u.mul u))
          (((hiCh.mul hiCh).add (hiCh.mul hiCh)).add (hiCh.mul hiCh)) :=
        weak_addW (real_addW (real_mulW vReal vReal) (real_mulW uReal vReal))
          (real_addW (real_mulW hHiReal hHiReal) (real_mulW hHiReal hHiReal))
          (real_mulW uReal uReal) (real_mulW hHiReal hHiReal)
          (weak_addW (real_mulW vReal vReal) (real_mulW hHiReal hHiReal)
            (real_mulW uReal vReal) (real_mulW hHiReal hHiReal)
            (weak_mul_nonnegW vReal hHiReal vReal hHiReal hV0 hV0 hvHi hvHi)
            (weak_mul_nonnegW uReal hHiReal vReal hHiReal hU0 hV0 huHi hvHi))
          (weak_mul_nonnegW uReal hHiReal uReal hHiReal hU0 hU0 huHi huHi)
      have hLinLe : Weak (c2.mul (u.add v)) (c2.mul (loCh.add loCh)) :=
        weak_mul_negW (real_addW hLoReal hLoReal) (real_addW uReal vReal) hc2Real
          (weak_addW hLoReal uReal hLoReal vReal huLo hvLo) hc2Neg
      have hSlopeLeBnd : Weak slope (bndQ.toCoherent sqrtTwoSpec.sqrtD) :=
        weakTrans (weak_addW
          (real_addW (real_addW (real_mulW vReal vReal) (real_mulW uReal vReal)) (real_mulW uReal uReal))
          (real_addW (real_addW (real_mulW hHiReal hHiReal) (real_mulW hHiReal hHiReal)) (real_mulW hHiReal hHiReal))
          (real_addW (real_mulW hc2Real (real_addW uReal vReal)) hc1Real)
          (real_addW (real_mulW hc2Real (real_addW hLoReal hLoReal)) hc1Real)
          hQuadLe
          (weak_addW (real_mulW hc2Real (real_addW uReal vReal)) (real_mulW hc2Real (real_addW hLoReal hLoReal))
            hc1Real hc1Real hLinLe (.inr (NamedEquivalent.refl _)))) (.inr hBndEq.symm)
      exact .inr (strict_of_weak_strict hSlopeLeBnd hBndNeg)
  have mulComm : NamedEquivalent (slope.mul (v.sub u)).name ((v.sub u).mul slope).name := by
    let s1 := GeometricApproximation.ofNamed slope.name; let s2 := GeometricApproximation.ofNamed (v.sub u).name
    have h1 := CoherentEvaluation.mul_agrees slope (v.sub u) s1 s2
      (CoherentEvaluation.named_agrees _) (CoherentEvaluation.named_agrees _)
    have h2 := CoherentEvaluation.mul_agrees (v.sub u) slope s2 s1
      (CoherentEvaluation.named_agrees _) (CoherentEvaluation.named_agrees _)
    have hS : ∀ k, (s1.mul s2).sample k = (s2.mul s1).sample k := fun k => by
      rw [GeometricApproximation.mul_sample, GeometricApproximation.mul_sample]; ring1
    exact h1.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
      (s1.mul s2).toApproximation (s2.mul s1).toApproximation hS).toNamed.trans h2.symm)
  have hDiff0 : NamedEquivalent (v.sub u).name (Coherence.exact 0).name :=
    cancel_nonzero_mul_zero hSlopeReal hSlopeNz (mulComm.trans hProd0)
  let su := GeometricApproximation.ofNamed u.name; let sv := GeometricApproximation.ofNamed v.name
  have eqU := CoherentEvaluation.named_agrees u; have eqV := CoherentEvaluation.named_agrees v
  have hAddU : NamedEquivalent ((v.sub u).add u).name v.name := by
    have hAg := CoherentEvaluation.add_agrees (v.sub u) u (sv.add su.neg) su
      (CoherentEvaluation.add_agrees v u.neg sv su.neg eqV (CoherentEvaluation.neg_agrees u su eqU)) eqU
    have hS : ∀ k, ((sv.add su.neg).add su).sample k = sv.sample k := fun k => by
      rw [GeometricApproximation.add_sample, GeometricApproximation.add_sample,
          GeometricApproximation.neg_sample]; ring1
    exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans eqV.symm)
  have hZeroU : NamedEquivalent ((Coherence.exact 0).add u).name u.name := by
    have hAg := CoherentEvaluation.add_agrees (Coherence.exact 0) u (GeometricApproximation.exact 0) su
      (CoherentEvaluation.exact_agrees 0) eqU
    have hS : ∀ k, ((GeometricApproximation.exact 0).add su).sample k = su.sample k := fun k => by
      rw [GeometricApproximation.add_sample, GeometricApproximation.exact_sample, zero_add]
    exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans eqU.symm)
  have h01 := (coherentAdd_respects (v.sub u) (Coherence.exact 0) u u hDiff0 (NamedEquivalent.refl _)).trans hZeroU
  exact h01.symm.trans hAddU

/-- Secant identity for `logisticWindow`: `f_r(v) - f_r(u) ≃ r · (v - u) · (1 - (u + v))`. -/
private def logisticWindow_secant (u v : CoherentNamed) :
    let rCh := rWindow.toCoherent sqrtTwoSpec.sqrtD
    NamedEquivalent
      ((logisticWindow.evalCoherent sqrtTwoSpec.sqrtD v).sub (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD u)).name
      ((rCh.mul (v.sub u)).mul ((Coherence.exact 1).sub (u.add v))).name := by
  let rCh := rWindow.toCoherent sqrtTwoSpec.sqrtD
  let su := GeometricApproximation.ofNamed u.name
  let sv := GeometricApproximation.ofNamed v.name
  let sr := GeometricApproximation.ofNamed rCh.name
  have eqU := CoherentEvaluation.named_agrees u
  have eqV := CoherentEvaluation.named_agrees v
  have eqR := CoherentEvaluation.named_agrees rCh
  have hEval : ∀ (x : CoherentNamed) (sx : GeometricApproximation),
      NamedEquivalent x.name sx.toApproximation.toNamed →
      NamedEquivalent (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD x).name
        (sr.mul (sx.mul ((GeometricApproximation.exact 1).add sx.neg))).toApproximation.toNamed := fun x sx eqX => by
    have hNegR : NamedEquivalent ((QuadRat.mk (-1) (-2)).toCoherent sqrtTwoSpec.sqrtD).name rCh.neg.name := by
      have h0 := QuadRat.toCoherent_add sqrtTwoSpec ⟨-1, -2⟩ rWindow
      have hAdd0 : (QuadRat.mk (-1) (-2)).add rWindow = QuadRat.zero := by decide
      rw [hAdd0] at h0
      have hSum0 := h0.symm.trans (QuadRat.toCoherent_ofRat sqrtTwoSpec 0)
      let sa := GeometricApproximation.ofNamed ((QuadRat.mk (-1) (-2)).toCoherent sqrtTwoSpec.sqrtD).name
      have hAddNeg := coherentAdd_respects _ _ rCh.neg rCh.neg hSum0 (NamedEquivalent.refl _)
      have hL : NamedEquivalent ((((QuadRat.mk (-1) (-2)).toCoherent sqrtTwoSpec.sqrtD).add rCh).add rCh.neg).name
          ((QuadRat.mk (-1) (-2)).toCoherent sqrtTwoSpec.sqrtD).name := by
        have hAg := CoherentEvaluation.add_agrees _ _ (sa.add sr) sr.neg
          (CoherentEvaluation.add_agrees _ _ sa sr (CoherentEvaluation.named_agrees _) eqR)
          (CoherentEvaluation.neg_agrees _ sr eqR)
        have hS : ∀ k, ((sa.add sr).add sr.neg).sample k = sa.sample k := fun k => by
          rw [GeometricApproximation.add_sample, GeometricApproximation.add_sample,
              GeometricApproximation.neg_sample]; ring1
        exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
          ((sa.add sr).add sr.neg).toApproximation sa.toApproximation hS).toNamed.trans
          (CoherentEvaluation.named_agrees _).symm)
      have hR : NamedEquivalent ((Coherence.exact 0).add rCh.neg).name rCh.neg.name := by
        have hAg := CoherentEvaluation.add_agrees _ _ (GeometricApproximation.exact 0) sr.neg
          (CoherentEvaluation.exact_agrees 0) (CoherentEvaluation.neg_agrees _ sr eqR)
        have hS : ∀ k, ((GeometricApproximation.exact 0).add sr.neg).sample k = sr.neg.sample k := fun k => by
          rw [GeometricApproximation.add_sample, GeometricApproximation.exact_sample, zero_add]
        exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
          ((GeometricApproximation.exact 0).add sr.neg).toApproximation sr.neg.toApproximation hS).toNamed.trans
          (CoherentEvaluation.neg_agrees _ sr eqR).symm)
      exact hL.symm.trans (hAddNeg.trans hR)
    have hZ0 : NamedEquivalent ((QuadRat.mk 0 0).toCoherent sqrtTwoSpec.sqrtD).name (Coherence.exact 0).name :=
      QuadRat.toCoherent_ofRat sqrtTwoSpec 0
    let s0 := GeometricApproximation.exact 0
    let st1 := (s0.mul sx).add sr.neg
    let st2 := (st1.mul sx).add sr
    let st3 := (st2.mul sx).add s0
    have hAg : NamedEquivalent (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD x).name st3.toApproximation.toNamed :=
      CoherentEvaluation.add_agrees _ _ (st2.mul sx) s0
        (CoherentEvaluation.mul_agrees _ _ st2 sx
          (CoherentEvaluation.add_agrees _ _ (st1.mul sx) sr
            (CoherentEvaluation.mul_agrees _ _ st1 sx
              (CoherentEvaluation.add_agrees _ _ (s0.mul sx) sr.neg
                (CoherentEvaluation.mul_agrees _ _ s0 sx (CoherentEvaluation.exact_agrees 0) eqX)
                (hNegR.trans (CoherentEvaluation.neg_agrees _ sr eqR))) eqX) eqR) eqX)
        (hZ0.trans (CoherentEvaluation.exact_agrees 0))
    have hS : ∀ k, st3.sample k = (sr.mul (sx.mul ((GeometricApproximation.exact 1).add sx.neg))).sample k :=
      fun k => by
        dsimp only [st3, st2, st1, s0]
        simp only [GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
            GeometricApproximation.neg_sample, GeometricApproximation.exact_sample]
        ring1
    exact hAg.trans (Sequence.Equivalence.approximationEquivalentOfSamplesEq st3.toApproximation
      (sr.mul (sx.mul ((GeometricApproximation.exact 1).add sx.neg))).toApproximation hS).toNamed
  let fv := sr.mul (sv.mul ((GeometricApproximation.exact 1).add sv.neg))
  let fu := sr.mul (su.mul ((GeometricApproximation.exact 1).add su.neg))
  have hL := CoherentEvaluation.add_agrees _ _ fv fu.neg (hEval v sv eqV)
    (CoherentEvaluation.neg_agrees _ fu (hEval u su eqU))
  let rhs := (sr.mul (sv.add su.neg)).mul ((GeometricApproximation.exact 1).add (su.add sv).neg)
  have hR := CoherentEvaluation.mul_agrees _ _ (sr.mul (sv.add su.neg))
    ((GeometricApproximation.exact 1).add (su.add sv).neg)
    (CoherentEvaluation.mul_agrees _ _ sr (sv.add su.neg) eqR
      (CoherentEvaluation.add_agrees v u.neg sv su.neg eqV (CoherentEvaluation.neg_agrees u su eqU)))
    (CoherentEvaluation.add_agrees (Coherence.exact 1) (u.add v).neg (GeometricApproximation.exact 1) (su.add sv).neg
      (CoherentEvaluation.exact_agrees 1)
      (CoherentEvaluation.neg_agrees (u.add v) (su.add sv) (CoherentEvaluation.add_agrees u v su sv eqU eqV)))
  have hS : ∀ k, (fv.add fu.neg).sample k = rhs.sample k := fun k => by
    dsimp only [fv, fu, rhs]
    simp only [GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
        GeometricApproximation.neg_sample, GeometricApproximation.exact_sample]
    ring1
  exact hL.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
    (fv.add fu.neg).toApproximation rhs.toApproximation hS).toNamed.trans hR.symm)

/-- Monotonicity of `logisticWindow`: increasing on `(-∞, 1/2]` and decreasing on `[1/2, ∞)`. -/
private def logisticWindow_mono_left {u v : CoherentNamed}
    (uReal : NamedEquivalent u.name u.conj.name) (vReal : NamedEquivalent v.name v.conj.name)
    (uLtV : Strict u v) (hvHalf : Weak v (Coherence.exact (realPoint (1 / 2)))) :
    Strict (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD u)
           (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD v) := by
  let rCh := rWindow.toCoherent sqrtTwoSpec.sqrtD
  have hrPos : Strict (Coherence.exact 0) rCh :=
    QuadRat.sign_pos sqrtTwoSpec rWindow (by rw [sqrtTwoSpec_d]; decide +kernel)
  have hrReal := rWindow.toCoherent_real sqrtTwoSpec
  have hUVPos : Strict (Coherence.exact 0) (v.sub u) := by
    let sv := RealProjection.source v; let su := RealProjection.source u
    have h1 := ((uLtV.replaceFirst (target := CoherentNamed.ofApproximation su.toApproximation)
      (RealProjection.equivalent u uReal)).2.val.replaceSecond
      (target := CoherentNamed.ofApproximation sv.toApproximation) (RealProjection.equivalent v vReal)).2.val
    let m0 := Nat.max (show Nat from h1.firstState) (show Nat from h1.secondState)
    have hSt : Strict (Coherence.exact 0) (CoherentNamed.ofApproximation (sv.sub su).toApproximation) :=
      { firstState := (Coherence.exact 0).name.state
        firstPersists := fun hv => hv
        secondState := m0
        secondPersists := fun ⟨k, _, hk⟩ => ⟨k, Nat.zero_le k, hk⟩
        gap := h1.gap
        positive := h1.positive
        lower := fun {v0 vx} hv0 hvx => by
          have hv0Eq : v0 = 0 := hv0; obtain ⟨k, hk, hvxEq⟩ := hvx
          have h := h1.lower ⟨k, Nat.le_trans (nat_le_max_leftW _ _) hk, rfl⟩
            ⟨k, Nat.le_trans (nat_le_max_rightW _ _) hk, rfl⟩
          rw [hv0Eq, hvxEq]; change h1.gap ≤ ((sv.sub su).sample k).re - 0
          rw [GeometricApproximation.sub_sample]
          change h1.gap ≤ ((sv.sample k).re - (su.sample k).re) - 0
          have e : ((sv.sample k).re - (su.sample k).re) - 0 = (sv.sample k).re - (su.sample k).re := by ring1
          rw [e]; exact h }
    have hAgUV := CoherentEvaluation.add_agrees v u.neg sv su.neg
      (RealProjection.equivalent v vReal) (CoherentEvaluation.neg_agrees u su (RealProjection.equivalent u uReal))
    exact (hSt.replaceSecond hAgUV.symm).2.val
  have hSumLt1 : Strict (u.add v) (Coherence.exact 1) := by
    have h12 : NamedEquivalent ((Coherence.exact (realPoint (1 / 2))).add (Coherence.exact (realPoint (1 / 2)))).name
        (Coherence.exact 1).name := by
      let sh := GeometricApproximation.exact (realPoint (1 / 2))
      have hAg := CoherentEvaluation.add_agrees _ _ sh sh
        (CoherentEvaluation.exact_agrees _) (CoherentEvaluation.exact_agrees _)
      have hS : ∀ k, (sh.add sh).sample k = (GeometricApproximation.exact 1).sample k := fun k => by
        dsimp only [sh]; rw [GeometricApproximation.add_sample, GeometricApproximation.exact_sample,
            GeometricApproximation.exact_sample]
        apply Gaussian.Basic.ext
        · change (1 / 2 : Rational) + 1 / 2 = 1; decide +kernel
        · change (0 : Rational) + 0 = 0; decide
      exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
        (sh.add sh).toApproximation (GeometricApproximation.exact 1).toApproximation hS).toNamed.trans
        (CoherentEvaluation.exact_agrees 1).symm)
    have hUHalf : Strict u (Coherence.exact (realPoint (1 / 2))) := strict_of_strict_weak uLtV hvHalf
    cases hvHalf with
    | inl lt =>
      exact ((strict_addW uReal (exactRealW (1 / 2)) vReal (exactRealW (1 / 2)) hUHalf lt).replaceSecond h12).2.val
    | inr eq =>
      exact ((strict_add_rightW uReal (exactRealW (1 / 2)) vReal hUHalf).replaceSecond
        ((coherentAdd_respects _ _ v _ (NamedEquivalent.refl _) eq).trans h12)).2.val
  have hOneSubPos : Strict (Coherence.exact 0) ((Coherence.exact 1).sub (u.add v)) := by
    let s1 := RealProjection.source (Coherence.exact 1)
    let suv := RealProjection.source (u.add v)
    have h1 := ((hSumLt1.replaceFirst (target := CoherentNamed.ofApproximation suv.toApproximation)
      (RealProjection.equivalent _ (real_addW uReal vReal))).2.val.replaceSecond
      (target := CoherentNamed.ofApproximation s1.toApproximation)
      (RealProjection.equivalent _ (exactRealW 1))).2.val
    let m0 := Nat.max (show Nat from h1.firstState) (show Nat from h1.secondState)
    have hSt : Strict (Coherence.exact 0) (CoherentNamed.ofApproximation (s1.sub suv).toApproximation) :=
      { firstState := (Coherence.exact 0).name.state
        firstPersists := fun hv => hv
        secondState := m0
        secondPersists := fun ⟨k, _, hk⟩ => ⟨k, Nat.zero_le k, hk⟩
        gap := h1.gap
        positive := h1.positive
        lower := fun {v0 vx} hv0 hvx => by
          have hv0Eq : v0 = 0 := hv0; obtain ⟨k, hk, hvxEq⟩ := hvx
          have h := h1.lower ⟨k, Nat.le_trans (nat_le_max_leftW _ _) hk, rfl⟩
            ⟨k, Nat.le_trans (nat_le_max_rightW _ _) hk, rfl⟩
          rw [hv0Eq, hvxEq]; change h1.gap ≤ ((s1.sub suv).sample k).re - 0
          rw [GeometricApproximation.sub_sample]
          change h1.gap ≤ ((s1.sample k).re - (suv.sample k).re) - 0
          have e : ((s1.sample k).re - (suv.sample k).re) - 0 = (s1.sample k).re - (suv.sample k).re := by ring1
          rw [e]; exact h }
    exact (hSt.replaceSecond (CoherentEvaluation.add_agrees _ _ s1 suv.neg
      (RealProjection.equivalent _ (exactRealW 1))
      (CoherentEvaluation.neg_agrees _ suv (RealProjection.equivalent _ (real_addW uReal vReal)))).symm).2.val
  have hDiffPos : Strict (Coherence.exact 0)
      ((logisticWindow.evalCoherent sqrtTwoSpec.sqrtD v).sub (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD u)) :=
    ((strict_pos_mul_posW (real_mulW hrReal (real_subW vReal uReal))
      (real_subW (exactRealW 1) (real_addW uReal vReal))
      (strict_pos_mul_posW hrReal (real_subW vReal uReal) hrPos hUVPos) hOneSubPos).replaceSecond
      (logisticWindow_secant u v).symm).2.val
  exact strict_of_sub_pos hDiffPos

private def logisticWindow_anti_right {u v : CoherentNamed}
    (uReal : NamedEquivalent u.name u.conj.name) (vReal : NamedEquivalent v.name v.conj.name)
    (huHalf : Weak (Coherence.exact (realPoint (1 / 2))) u) (uLtV : Strict u v) :
    Strict (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD v)
           (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD u) := by
  let rCh := rWindow.toCoherent sqrtTwoSpec.sqrtD
  have hrPos : Strict (Coherence.exact 0) rCh :=
    QuadRat.sign_pos sqrtTwoSpec rWindow (by rw [sqrtTwoSpec_d]; decide +kernel)
  have hrReal := rWindow.toCoherent_real sqrtTwoSpec
  have hUVPos : Strict (Coherence.exact 0) (v.sub u) := by
    let sv := RealProjection.source v; let su := RealProjection.source u
    have h1 := ((uLtV.replaceFirst (target := CoherentNamed.ofApproximation su.toApproximation)
      (RealProjection.equivalent u uReal)).2.val.replaceSecond
      (target := CoherentNamed.ofApproximation sv.toApproximation) (RealProjection.equivalent v vReal)).2.val
    let m0 := Nat.max (show Nat from h1.firstState) (show Nat from h1.secondState)
    have hSt : Strict (Coherence.exact 0) (CoherentNamed.ofApproximation (sv.sub su).toApproximation) :=
      { firstState := (Coherence.exact 0).name.state
        firstPersists := fun hv => hv
        secondState := m0
        secondPersists := fun ⟨k, _, hk⟩ => ⟨k, Nat.zero_le k, hk⟩
        gap := h1.gap
        positive := h1.positive
        lower := fun {v0 vx} hv0 hvx => by
          have hv0Eq : v0 = 0 := hv0; obtain ⟨k, hk, hvxEq⟩ := hvx
          have h := h1.lower ⟨k, Nat.le_trans (nat_le_max_leftW _ _) hk, rfl⟩
            ⟨k, Nat.le_trans (nat_le_max_rightW _ _) hk, rfl⟩
          rw [hv0Eq, hvxEq]; change h1.gap ≤ ((sv.sub su).sample k).re - 0
          rw [GeometricApproximation.sub_sample]
          change h1.gap ≤ ((sv.sample k).re - (su.sample k).re) - 0
          have e : ((sv.sample k).re - (su.sample k).re) - 0 = (sv.sample k).re - (su.sample k).re := by ring1
          rw [e]; exact h }
    have hAgUV := CoherentEvaluation.add_agrees v u.neg sv su.neg
      (RealProjection.equivalent v vReal) (CoherentEvaluation.neg_agrees u su (RealProjection.equivalent u uReal))
    exact (hSt.replaceSecond hAgUV.symm).2.val
  have h1LtSum : Strict (Coherence.exact 1) (u.add v) := by
    have h12 : NamedEquivalent ((Coherence.exact (realPoint (1 / 2))).add (Coherence.exact (realPoint (1 / 2)))).name
        (Coherence.exact 1).name := by
      let sh := GeometricApproximation.exact (realPoint (1 / 2))
      have hAg := CoherentEvaluation.add_agrees _ _ sh sh
        (CoherentEvaluation.exact_agrees _) (CoherentEvaluation.exact_agrees _)
      have hS : ∀ k, (sh.add sh).sample k = (GeometricApproximation.exact 1).sample k := fun k => by
        dsimp only [sh]; rw [GeometricApproximation.add_sample, GeometricApproximation.exact_sample,
            GeometricApproximation.exact_sample]
        apply Gaussian.Basic.ext
        · change (1 / 2 : Rational) + 1 / 2 = 1; decide +kernel
        · change (0 : Rational) + 0 = 0; decide
      exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
        (sh.add sh).toApproximation (GeometricApproximation.exact 1).toApproximation hS).toNamed.trans
        (CoherentEvaluation.exact_agrees 1).symm)
    have hHalfV : Strict (Coherence.exact (realPoint (1 / 2))) v := strict_of_weak_strict huHalf uLtV
    have addComm : ∀ x y : CoherentNamed, NamedEquivalent (x.add y).name (y.add x).name := fun x y => by
      let sx := GeometricApproximation.ofNamed x.name; let sy := GeometricApproximation.ofNamed y.name
      have h1 := CoherentEvaluation.add_agrees x y sx sy
        (CoherentEvaluation.named_agrees x) (CoherentEvaluation.named_agrees y)
      have h2 := CoherentEvaluation.add_agrees y x sy sx
        (CoherentEvaluation.named_agrees y) (CoherentEvaluation.named_agrees x)
      have hS : ∀ k, (sx.add sy).sample k = (sy.add sx).sample k := fun k => by
        rw [GeometricApproximation.add_sample, GeometricApproximation.add_sample]; ring1
      exact h1.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
        (sx.add sy).toApproximation (sy.add sx).toApproximation hS).toNamed.trans h2.symm)
    cases huHalf with
    | inl lt =>
      exact ((strict_addW (exactRealW (1 / 2)) uReal (exactRealW (1 / 2)) vReal lt hHalfV).replaceFirst h12).2.val
    | inr eq =>
      exact strict_replace_both (strict_add_rightW (exactRealW (1 / 2)) vReal (exactRealW (1 / 2)) hHalfV)
        h12 ((addComm v _).trans (coherentAdd_respects _ u v v eq (NamedEquivalent.refl _)))
  have hSubPos : Strict (Coherence.exact 0) ((u.add v).sub (Coherence.exact 1)) := by
    let s1 := RealProjection.source (Coherence.exact 1)
    let suv := RealProjection.source (u.add v)
    have h1 := ((h1LtSum.replaceFirst (target := CoherentNamed.ofApproximation s1.toApproximation)
      (RealProjection.equivalent _ (exactRealW 1))).2.val.replaceSecond
      (target := CoherentNamed.ofApproximation suv.toApproximation)
      (RealProjection.equivalent _ (real_addW uReal vReal))).2.val
    let m0 := Nat.max (show Nat from h1.firstState) (show Nat from h1.secondState)
    have hSt : Strict (Coherence.exact 0) (CoherentNamed.ofApproximation (suv.sub s1).toApproximation) :=
      { firstState := (Coherence.exact 0).name.state
        firstPersists := fun hv => hv
        secondState := m0
        secondPersists := fun ⟨k, _, hk⟩ => ⟨k, Nat.zero_le k, hk⟩
        gap := h1.gap
        positive := h1.positive
        lower := fun {v0 vx} hv0 hvx => by
          have hv0Eq : v0 = 0 := hv0; obtain ⟨k, hk, hvxEq⟩ := hvx
          have h := h1.lower ⟨k, Nat.le_trans (nat_le_max_leftW _ _) hk, rfl⟩
            ⟨k, Nat.le_trans (nat_le_max_rightW _ _) hk, rfl⟩
          rw [hv0Eq, hvxEq]; change h1.gap ≤ ((suv.sub s1).sample k).re - 0
          rw [GeometricApproximation.sub_sample]
          change h1.gap ≤ ((suv.sample k).re - (s1.sample k).re) - 0
          have e : ((suv.sample k).re - (s1.sample k).re) - 0 = (suv.sample k).re - (s1.sample k).re := by ring1
          rw [e]; exact h }
    exact (hSt.replaceSecond (CoherentEvaluation.add_agrees _ _ suv s1.neg
      (RealProjection.equivalent _ (real_addW uReal vReal))
      (CoherentEvaluation.neg_agrees _ s1 (RealProjection.equivalent _ (exactRealW 1)))).symm).2.val
  have hRevSec : NamedEquivalent
      ((logisticWindow.evalCoherent sqrtTwoSpec.sqrtD u).sub (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD v)).name
      ((rCh.mul (v.sub u)).mul ((u.add v).sub (Coherence.exact 1))).name := by
    have hNeg : NamedEquivalent
        ((logisticWindow.evalCoherent sqrtTwoSpec.sqrtD v).sub
          (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD u)).neg.name
        ((rCh.mul (v.sub u)).mul ((Coherence.exact 1).sub (u.add v))).neg.name := by
      let sl := GeometricApproximation.ofNamed
        ((rCh.mul (v.sub u)).mul ((Coherence.exact 1).sub (u.add v))).name
      exact (CoherentEvaluation.neg_agrees _ sl
        ((logisticWindow_secant u v).trans (CoherentEvaluation.named_agrees _))).trans
        (CoherentEvaluation.neg_agrees _ sl (CoherentEvaluation.named_agrees _)).symm
    let sa := GeometricApproximation.ofNamed (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD u).name
    let sb := GeometricApproximation.ofNamed (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD v).name
    let sm := GeometricApproximation.ofNamed (rCh.mul (v.sub u)).name
    let suv := GeometricApproximation.ofNamed (u.add v).name
    have hL : NamedEquivalent
        ((logisticWindow.evalCoherent sqrtTwoSpec.sqrtD u).sub
          (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD v)).name
        ((logisticWindow.evalCoherent sqrtTwoSpec.sqrtD v).sub
          (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD u)).neg.name := by
      have h1 := CoherentEvaluation.add_agrees _ _ sa sb.neg (CoherentEvaluation.named_agrees _)
        (CoherentEvaluation.neg_agrees _ sb (CoherentEvaluation.named_agrees _))
      have h2 := CoherentEvaluation.neg_agrees _ (sb.add sa.neg)
        (CoherentEvaluation.add_agrees _ _ sb sa.neg (CoherentEvaluation.named_agrees _)
          (CoherentEvaluation.neg_agrees _ sa (CoherentEvaluation.named_agrees _)))
      have hS : ∀ k, (sa.add sb.neg).sample k = (sb.add sa.neg).neg.sample k := fun k => by
        rw [GeometricApproximation.add_sample, GeometricApproximation.neg_sample,
            GeometricApproximation.neg_sample, GeometricApproximation.add_sample,
            GeometricApproximation.neg_sample]; ring1
      exact h1.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
        (sa.add sb.neg).toApproximation (sb.add sa.neg).neg.toApproximation hS).toNamed.trans h2.symm)
    have hR : NamedEquivalent ((rCh.mul (v.sub u)).mul ((Coherence.exact 1).sub (u.add v))).neg.name
        ((rCh.mul (v.sub u)).mul ((u.add v).sub (Coherence.exact 1))).name := by
      have h1 := CoherentEvaluation.neg_agrees _ (sm.mul ((GeometricApproximation.exact 1).add suv.neg))
        (CoherentEvaluation.mul_agrees _ _ sm ((GeometricApproximation.exact 1).add suv.neg)
          (CoherentEvaluation.named_agrees _)
          (CoherentEvaluation.add_agrees _ _ (GeometricApproximation.exact 1) suv.neg
            (CoherentEvaluation.exact_agrees 1)
            (CoherentEvaluation.neg_agrees _ suv (CoherentEvaluation.named_agrees _))))
      have h2 := CoherentEvaluation.mul_agrees _ _ sm (suv.add (GeometricApproximation.exact 1).neg)
        (CoherentEvaluation.named_agrees _)
        (CoherentEvaluation.add_agrees _ _ suv (GeometricApproximation.exact 1).neg
          (CoherentEvaluation.named_agrees _)
          (CoherentEvaluation.neg_agrees _ _ (CoherentEvaluation.exact_agrees 1)))
      have hS : ∀ k, (sm.mul ((GeometricApproximation.exact 1).add suv.neg)).neg.sample k =
          (sm.mul (suv.add (GeometricApproximation.exact 1).neg)).sample k := fun k => by
        simp only [GeometricApproximation.neg_sample, GeometricApproximation.mul_sample,
            GeometricApproximation.add_sample, GeometricApproximation.exact_sample]
        ring1
      exact h1.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
        (sm.mul ((GeometricApproximation.exact 1).add suv.neg)).neg.toApproximation
        (sm.mul (suv.add (GeometricApproximation.exact 1).neg)).toApproximation hS).toNamed.trans h2.symm)
    exact hL.trans (hNeg.trans hR)
  have hDiffPos : Strict (Coherence.exact 0)
      ((logisticWindow.evalCoherent sqrtTwoSpec.sqrtD u).sub (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD v)) :=
    ((strict_pos_mul_posW (real_mulW hrReal (real_subW vReal uReal))
      (real_subW (real_addW uReal vReal) (exactRealW 1))
      (strict_pos_mul_posW hrReal (real_subW vReal uReal) hrPos hUVPos) hSubPos).replaceSecond hRevSec.symm).2.val
  exact strict_of_sub_pos hDiffPos

/-! ### Isolation of the three saddle-node roots `x0 < x1 < x2` -/

/-- Helper: evaluate `F` at a rational `q` and transport its sign from `QuadRat.sign`. -/
private def quadPoly_sign_at_rat (F : QuadPoly) (q : Rational) :
    NamedEquivalent (F.evalCoherent sqrtTwoSpec.sqrtD (Coherence.exact (realPoint q))).name
      ((F.evalQuad 2 (QuadRat.ofRat q)).toCoherent sqrtTwoSpec.sqrtD).name := by
  have h1 := (F.evalCoherent_congr sqrtTwoSpec (QuadRat.toCoherent_ofRat sqrtTwoSpec q).symm).trans
    (F.evalCoherent_evalQuad sqrtTwoSpec (QuadRat.ofRat q))
  rw [sqrtTwoSpec_d] at h1
  exact h1

/-- Certified leftmost root `x0 ∈ (5/32, 11/64)` of `windowCubic`. -/
def windowRoot0 :
    Σ (r : CoherentNamed), Sidecar r × NamedEquivalent r.name r.conj.name ×
      Strict (Coherence.exact (realPoint (5 / 32))) r ×
      Strict r (Coherence.exact (realPoint (11 / 64))) ×
      NamedEquivalent (windowCubic.evalCoherent sqrtTwoSpec.sqrtD r).name (Coherence.exact 0).name :=
  let hLo : Strict (windowCubic.evalCoherent sqrtTwoSpec.sqrtD (Coherence.exact (realPoint (5 / 32))))
      (Coherence.exact 0) :=
    have hNeg := QuadRat.sign_neg sqrtTwoSpec (windowCubic.evalQuad 2 (QuadRat.ofRat (5 / 32)))
      (by rw [sqrtTwoSpec_d]; decide +kernel)
    (hNeg.replaceFirst (quadPoly_sign_at_rat windowCubic (5 / 32)).symm).2.val
  let hHi : Strict (Coherence.exact 0)
      (windowCubic.evalCoherent sqrtTwoSpec.sqrtD (Coherence.exact (realPoint (11 / 64)))) :=
    have hPos := QuadRat.sign_pos sqrtTwoSpec (windowCubic.evalQuad 2 (QuadRat.ofRat (11 / 64)))
      (by rw [sqrtTwoSpec_d]; decide +kernel)
    (hPos.replaceSecond (quadPoly_sign_at_rat windowCubic (11 / 64)).symm).2.val
  isolateQuadRootBetween sqrtTwoSpec windowCubic
    (Sidecar.ofRational (RationalSidecar.exact (realPoint (5 / 32))))
    (Sidecar.ofRational (RationalSidecar.exact (realPoint (11 / 64))))
    (exactRealW (5 / 32)) (exactRealW (11 / 64))
    (exactRatStrict (by decide +kernel)) (.inl ⟨hLo, hHi⟩)

/-- Certified middle root `x1 ∈ (1/2, 17/32)` of `windowCubic`. -/
def windowRoot1 :
    Σ (r : CoherentNamed), Sidecar r × NamedEquivalent r.name r.conj.name ×
      Strict (Coherence.exact (realPoint (1 / 2))) r ×
      Strict r (Coherence.exact (realPoint (17 / 32))) ×
      NamedEquivalent (windowCubic.evalCoherent sqrtTwoSpec.sqrtD r).name (Coherence.exact 0).name :=
  let hLo : Strict (Coherence.exact 0)
      (windowCubic.evalCoherent sqrtTwoSpec.sqrtD (Coherence.exact (realPoint (1 / 2)))) :=
    have hPos := QuadRat.sign_pos sqrtTwoSpec (windowCubic.evalQuad 2 (QuadRat.ofRat (1 / 2)))
      (by rw [sqrtTwoSpec_d]; decide +kernel)
    (hPos.replaceSecond (quadPoly_sign_at_rat windowCubic (1 / 2)).symm).2.val
  let hHi : Strict (windowCubic.evalCoherent sqrtTwoSpec.sqrtD (Coherence.exact (realPoint (17 / 32))))
      (Coherence.exact 0) :=
    have hNeg := QuadRat.sign_neg sqrtTwoSpec (windowCubic.evalQuad 2 (QuadRat.ofRat (17 / 32)))
      (by rw [sqrtTwoSpec_d]; decide +kernel)
    (hNeg.replaceFirst (quadPoly_sign_at_rat windowCubic (17 / 32)).symm).2.val
  isolateQuadRootBetween sqrtTwoSpec windowCubic
    (Sidecar.ofRational (RationalSidecar.exact (realPoint (1 / 2))))
    (Sidecar.ofRational (RationalSidecar.exact (realPoint (17 / 32))))
    (exactRealW (1 / 2)) (exactRealW (17 / 32))
    (exactRatStrict (by decide +kernel)) (.inr ⟨hLo, hHi⟩)

/-- Certified rightmost root `x2 ∈ (61/64, 123/128)` of `windowCubic`. -/
def windowRoot2 :
    Σ (r : CoherentNamed), Sidecar r × NamedEquivalent r.name r.conj.name ×
      Strict (Coherence.exact (realPoint (61 / 64))) r ×
      Strict r (Coherence.exact (realPoint (123 / 128))) ×
      NamedEquivalent (windowCubic.evalCoherent sqrtTwoSpec.sqrtD r).name (Coherence.exact 0).name :=
  let hLo : Strict (windowCubic.evalCoherent sqrtTwoSpec.sqrtD (Coherence.exact (realPoint (61 / 64))))
      (Coherence.exact 0) :=
    have hNeg := QuadRat.sign_neg sqrtTwoSpec (windowCubic.evalQuad 2 (QuadRat.ofRat (61 / 64)))
      (by rw [sqrtTwoSpec_d]; decide +kernel)
    (hNeg.replaceFirst (quadPoly_sign_at_rat windowCubic (61 / 64)).symm).2.val
  let hHi : Strict (Coherence.exact 0)
      (windowCubic.evalCoherent sqrtTwoSpec.sqrtD (Coherence.exact (realPoint (123 / 128)))) :=
    have hPos := QuadRat.sign_pos sqrtTwoSpec (windowCubic.evalQuad 2 (QuadRat.ofRat (123 / 128)))
      (by rw [sqrtTwoSpec_d]; decide +kernel)
    (hPos.replaceSecond (quadPoly_sign_at_rat windowCubic (123 / 128)).symm).2.val
  isolateQuadRootBetween sqrtTwoSpec windowCubic
    (Sidecar.ofRational (RationalSidecar.exact (realPoint (61 / 64))))
    (Sidecar.ofRational (RationalSidecar.exact (realPoint (123 / 128))))
    (exactRealW (61 / 64)) (exactRealW (123 / 128))
    (exactRatStrict (by decide +kernel)) (.inl ⟨hLo, hHi⟩)

/-- Helper: compare `f_r(q)` strictly against a rational bound `b` via direct ball refinement
(with exact algebraic `QuadRat.sign` fallback). -/
private def logistic_gt_rat (q b : Rational)
    (h : ((logisticWindow.evalQuad 2 (QuadRat.ofRat q)).sub (QuadRat.ofRat b)).sign 2 = 1) :
    Strict (Coherence.exact (realPoint b))
      (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD (Coherence.exact (realPoint q))) :=
  match tryStrictBetween (Coherence.exact (realPoint b))
      (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD (Coherence.exact (realPoint q)))
      (1 / 16) (by decide) 12 with
  | some hS => hS
  | none =>
    let hPos := QuadRat.sign_pos sqrtTwoSpec _ (by rw [sqrtTwoSpec_d]; exact h)
    let hSub := ((QuadRat.toCoherent_sub sqrtTwoSpec _ _).trans
      (Name.Coherent.Law.Arithmetic.subtraction_respects _ _ _ _
        (quadPoly_sign_at_rat logisticWindow q).symm (QuadRat.toCoherent_ofRat sqrtTwoSpec b)).equivalent)
    strict_of_sub_pos ((hPos.replaceSecond hSub).2.val)

private def logistic_lt_rat (q b : Rational)
    (h : ((QuadRat.ofRat b).sub (logisticWindow.evalQuad 2 (QuadRat.ofRat q))).sign 2 = 1) :
    Strict (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD (Coherence.exact (realPoint q)))
      (Coherence.exact (realPoint b)) :=
  match tryStrictBetween
      (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD (Coherence.exact (realPoint q)))
      (Coherence.exact (realPoint b)) (1 / 16) (by decide) 12 with
  | some hS => hS
  | none =>
    let hPos := QuadRat.sign_pos sqrtTwoSpec _ (by rw [sqrtTwoSpec_d]; exact h)
    let hSub := ((QuadRat.toCoherent_sub sqrtTwoSpec _ _).trans
      (Name.Coherent.Law.Arithmetic.subtraction_respects _ _ _ _
        (QuadRat.toCoherent_ofRat sqrtTwoSpec b) (quadPoly_sign_at_rat logisticWindow q).symm).equivalent)
    strict_of_sub_pos ((hPos.replaceSecond hSub).2.val)

/-- Exact cycle step `f_r(x0) ≃ x1`. -/
def windowCycle_step01 :
    NamedEquivalent (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD windowRoot0.1).name windowRoot1.1.name := by
  let x0 := windowRoot0.1
  have hFx0Lo : Strict (Coherence.exact (realPoint (1 / 2))) (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD x0) :=
    match tryStrictBetween (Coherence.exact (realPoint (1 / 2)))
        (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD x0) (1 / 16) (by decide) 12 with
    | some hS => hS
    | none =>
      (logistic_gt_rat (5 / 32) (1 / 2) (by decide +kernel)).trans
        (logisticWindow_mono_left (exactRealW (5 / 32)) windowRoot0.2.2.1 windowRoot0.2.2.2.1
          (.inl (windowRoot0.2.2.2.2.1.trans (exactRatStrict (by decide +kernel)))))
  have hFx0Hi : Strict (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD x0) (Coherence.exact (realPoint (35 / 64))) :=
    match tryStrictBetween (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD x0)
        (Coherence.exact (realPoint (35 / 64))) (1 / 16) (by decide) 12 with
    | some hS => hS
    | none =>
      (logisticWindow_mono_left windowRoot0.2.2.1 (exactRealW (11 / 64)) windowRoot0.2.2.2.2.1
        (.inl (exactRatStrict (by decide +kernel)))).trans (logistic_lt_rat (11 / 64) (35 / 64) (by decide +kernel))
  exact windowCubic_unique_root_on (1 / 2) (35 / 64) (by decide +kernel) (.inr ⟨by decide +kernel⟩)
    (logisticWindow.evalCoherent_real sqrtTwoSpec windowRoot0.2.2.1) windowRoot1.2.2.1
    (.inl hFx0Lo) (.inl hFx0Hi)
    (.inl windowRoot1.2.2.2.1) (.inl (windowRoot1.2.2.2.2.1.trans (exactRatStrict (by decide +kernel))))
    (windowCubic_zero_map windowRoot0.2.2.2.2.2) windowRoot1.2.2.2.2.2

/-- Exact cycle step `f_r(x1) ≃ x2`. -/
def windowCycle_step12 :
    NamedEquivalent (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD windowRoot1.1).name windowRoot2.1.name := by
  let x1 := windowRoot1.1
  have hFx1Lo : Strict (Coherence.exact (realPoint (15 / 16))) (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD x1) :=
    match tryStrictBetween (Coherence.exact (realPoint (15 / 16)))
        (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD x1) (1 / 16) (by decide) 12 with
    | some hS => hS
    | none =>
      (logistic_gt_rat (17 / 32) (15 / 16) (by decide +kernel)).trans
        (logisticWindow_anti_right windowRoot1.2.2.1 (exactRealW (17 / 32))
          (.inl windowRoot1.2.2.2.1) windowRoot1.2.2.2.2.1)
  have hFx1Hi : Strict (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD x1) (Coherence.exact (realPoint 1)) :=
    match tryStrictBetween (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD x1)
        (Coherence.exact (realPoint 1)) (1 / 16) (by decide) 12 with
    | some hS => hS
    | none =>
      (logisticWindow_anti_right (exactRealW (1 / 2)) windowRoot1.2.2.1
        (.inr (NamedEquivalent.refl _)) windowRoot1.2.2.2.1).trans
        (logistic_lt_rat (1 / 2) 1 (by decide +kernel))
  exact windowCubic_unique_root_on (15 / 16) 1 (by decide +kernel) (.inl ⟨by decide +kernel⟩)
    (logisticWindow.evalCoherent_real sqrtTwoSpec windowRoot1.2.2.1) windowRoot2.2.2.1
    (.inl hFx1Lo) (.inl hFx1Hi)
    (.inl ((exactRatStrict (by decide +kernel)).trans windowRoot2.2.2.2.1))
    (.inl (windowRoot2.2.2.2.2.1.trans (exactRatStrict (by decide +kernel))))
    (windowCubic_zero_map windowRoot1.2.2.2.2.2) windowRoot2.2.2.2.2.2

/-- Exact cycle step `f_r(x2) ≃ x0`. -/
def windowCycle_step20 :
    NamedEquivalent (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD windowRoot2.1).name windowRoot0.1.name := by
  let x2 := windowRoot2.1
  have hFx2Lo : Strict (Coherence.exact (realPoint (9 / 64))) (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD x2) :=
    match tryStrictBetween (Coherence.exact (realPoint (9 / 64)))
        (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD x2) (1 / 16) (by decide) 12 with
    | some hS => hS
    | none =>
      (logistic_gt_rat (123 / 128) (9 / 64) (by decide +kernel)).trans
        (logisticWindow_anti_right windowRoot2.2.2.1 (exactRealW (123 / 128))
          (.inl ((exactRatStrict (by decide +kernel)).trans windowRoot2.2.2.2.1)) windowRoot2.2.2.2.2.1)
  have hFx2Hi : Strict (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD x2) (Coherence.exact (realPoint (3 / 16))) :=
    match tryStrictBetween (logisticWindow.evalCoherent sqrtTwoSpec.sqrtD x2)
        (Coherence.exact (realPoint (3 / 16))) (1 / 16) (by decide) 12 with
    | some hS => hS
    | none =>
      (logisticWindow_anti_right (exactRealW (61 / 64)) windowRoot2.2.2.1
        (.inl (exactRatStrict (by decide +kernel))) windowRoot2.2.2.2.1).trans
        (logistic_lt_rat (61 / 64) (3 / 16) (by decide +kernel))
  exact windowCubic_unique_root_on (9 / 64) (3 / 16) (by decide +kernel) (.inl ⟨by decide +kernel⟩)
    (logisticWindow.evalCoherent_real sqrtTwoSpec windowRoot2.2.2.1) windowRoot0.2.2.1
    (.inl hFx2Lo) (.inl hFx2Hi)
    (.inl ((exactRatStrict (by decide +kernel)).trans windowRoot0.2.2.2.1))
    (.inl (windowRoot0.2.2.2.2.1.trans (exactRatStrict (by decide +kernel))))
    (windowCubic_zero_map windowRoot2.2.2.2.2.2) windowRoot0.2.2.2.2.2

/-- Certified `QuadInput` for the period-3 saddle-node window opening of `f_r(x) = (1 + √8) x (1 - x)`. -/
def windowInput : QuadInput :=
  { spec := sqrtTwoSpec
    map := logisticWindow
    triple :=
      { first := ⟨windowRoot0.1, windowRoot0.2.1⟩
        second := ⟨windowRoot1.1, windowRoot1.2.1⟩
        third := ⟨windowRoot2.1, windowRoot2.2.1⟩
        p0Real := windowRoot0.2.2.1
        lt01 := (windowRoot0.2.2.2.2.1.trans (exactRatStrict (by decide +kernel))).trans windowRoot1.2.2.2.1
        lt12 := (windowRoot1.2.2.2.2.1.trans (exactRatStrict (by decide +kernel))).trans windowRoot2.2.2.2.1 }
    cycle := .inl ⟨windowCycle_step01, windowCycle_step12, windowCycle_step20⟩ }

/-- Certified prime period-`n` algebraic orbit of `f_r(x) = (1 + √8) x (1 - x)` for any `n > 0`. -/
def windowOrbit (n : Nat) (nPos : 0 < n) : QuadPeriodicOrbit sqrtTwoSpec logisticWindow n :=
  construct windowInput n nPos

/-! ### Exact tangent-bifurcation multiplier `f_r'(x0) · f_r'(x1) · f_r'(x2) ≃ 1` -/

/-- Express `f_r'(x)` as `(2r) · (1/2 - x)` via exact coherent arithmetic. -/
private def logisticWindowDeriv_eval (x : CoherentNamed) :
    NamedEquivalent (logisticWindowDeriv.evalCoherent sqrtTwoSpec.sqrtD x).name
      (((QuadRat.mk 2 4).toCoherent sqrtTwoSpec.sqrtD).mul
        ((Coherence.exact (realPoint (1 / 2))).sub x)).name := by
  let twoR : QuadRat := ⟨2, 4⟩
  let negTwoR : QuadRat := ⟨-2, -4⟩
  let twoRCh := twoR.toCoherent sqrtTwoSpec.sqrtD
  let negTwoRCh := negTwoR.toCoherent sqrtTwoSpec.sqrtD
  let half := Coherence.exact (realPoint (1 / 2))
  let s2r := GeometricApproximation.ofNamed twoRCh.name
  let sh := GeometricApproximation.exact (realPoint (1 / 2))
  let sx := GeometricApproximation.ofNamed x.name
  let z0 := GeometricApproximation.exact 0
  have eq2r := CoherentEvaluation.named_agrees twoRCh
  have eqX := CoherentEvaluation.named_agrees x
  have hC0Eq : NamedEquivalent negTwoRCh.name twoRCh.neg.name := by
    have hSum0 : negTwoR.add twoR = QuadRat.zero := by decide +kernel
    have h0 : NamedEquivalent (negTwoRCh.add twoRCh).name (Coherence.exact 0).name :=
      (QuadRat.toCoherent_add sqrtTwoSpec negTwoR twoR).symm.trans
        (by rw [hSum0]; exact QuadRat.toCoherent_ofRat sqrtTwoSpec 0)
    let sa := GeometricApproximation.ofNamed negTwoRCh.name
    have hL : NamedEquivalent ((negTwoRCh.add twoRCh).add twoRCh.neg).name negTwoRCh.name := by
      have hAg := CoherentEvaluation.add_agrees (negTwoRCh.add twoRCh) twoRCh.neg (sa.add s2r) s2r.neg
        (CoherentEvaluation.add_agrees negTwoRCh twoRCh sa s2r (CoherentEvaluation.named_agrees negTwoRCh) eq2r)
        (CoherentEvaluation.neg_agrees twoRCh s2r eq2r)
      have hS : ∀ k, ((sa.add s2r).add s2r.neg).sample k = sa.sample k := fun k => by
        rw [GeometricApproximation.add_sample, GeometricApproximation.add_sample,
            GeometricApproximation.neg_sample]; ring1
      exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
        (CoherentEvaluation.named_agrees negTwoRCh).symm)
    have hR : NamedEquivalent ((Coherence.exact 0).add twoRCh.neg).name twoRCh.neg.name := by
      have hAg := CoherentEvaluation.add_agrees (Coherence.exact 0) twoRCh.neg z0 s2r.neg
        (CoherentEvaluation.exact_agrees 0) (CoherentEvaluation.neg_agrees twoRCh s2r eq2r)
      have hS : ∀ k, (z0.add s2r.neg).sample k = s2r.neg.sample k := fun k => by
        dsimp only [z0]
        rw [GeometricApproximation.add_sample, GeometricApproximation.exact_sample, zero_add]
      exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
        (CoherentEvaluation.neg_agrees twoRCh s2r eq2r).symm)
    exact hL.symm.trans ((coherentAdd_respects (negTwoRCh.add twoRCh) (Coherence.exact 0)
      twoRCh.neg twoRCh.neg h0 (NamedEquivalent.refl _)).trans hR)
  have hC1Eq : NamedEquivalent (rWindow.toCoherent sqrtTwoSpec.sqrtD).name (twoRCh.mul half).name := by
    have hEqQ : rWindow = twoR.mul 2 (QuadRat.ofRat (1 / 2)) := by decide +kernel
    have hMul := QuadRat.toCoherent_mul sqrtTwoSpec twoR (QuadRat.ofRat (1 / 2))
    rw [sqrtTwoSpec_d] at hMul
    rw [hEqQ]
    exact hMul.trans (coherentMul_respects twoRCh twoRCh
      ((QuadRat.ofRat (1 / 2)).toCoherent sqrtTwoSpec.sqrtD) half
      (NamedEquivalent.refl _) (QuadRat.toCoherent_ofRat sqrtTwoSpec (1 / 2)))
  have hCoeffEq : logisticWindowDeriv.coeffs = [negTwoR, rWindow] := by decide +kernel
  have hEvalD : NamedEquivalent (logisticWindowDeriv.evalCoherent sqrtTwoSpec.sqrtD x).name
      (((((Coherence.exact 0).mul x).add negTwoRCh).mul x).add (rWindow.toCoherent sqrtTwoSpec.sqrtD)).name := by
    unfold QuadPoly.evalCoherent
    rw [hCoeffEq]
    exact NamedEquivalent.refl _
  let t0 := (Coherence.exact 0).mul x
  let t1 := t0.add negTwoRCh
  let t2 := t1.mul x
  have hL := hEvalD.trans (CoherentEvaluation.add_agrees t2 (rWindow.toCoherent sqrtTwoSpec.sqrtD)
    (((z0.mul sx).add s2r.neg).mul sx) (s2r.mul sh)
    (CoherentEvaluation.mul_agrees t1 x ((z0.mul sx).add s2r.neg) sx
      (CoherentEvaluation.add_agrees t0 negTwoRCh (z0.mul sx) s2r.neg
        (CoherentEvaluation.mul_agrees (Coherence.exact 0) x z0 sx (CoherentEvaluation.exact_agrees 0) eqX)
        (hC0Eq.trans (CoherentEvaluation.neg_agrees twoRCh s2r eq2r))) eqX)
    (hC1Eq.trans (CoherentEvaluation.mul_agrees twoRCh half s2r sh eq2r (CoherentEvaluation.exact_agrees _))))
  have hR := CoherentEvaluation.mul_agrees twoRCh (half.sub x) s2r (sh.add sx.neg) eq2r
    (CoherentEvaluation.add_agrees half x.neg sh sx.neg (CoherentEvaluation.exact_agrees _)
      (CoherentEvaluation.neg_agrees x sx eqX))
  have hS : ∀ k, ((((z0.mul sx).add s2r.neg).mul sx).add (s2r.mul sh)).sample k =
      (s2r.mul (sh.add sx.neg)).sample k := fun k => by
    dsimp only [z0, sh]
    simp only [GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
        GeometricApproximation.neg_sample, GeometricApproximation.exact_sample]
    ring1
  exact hL.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans hR.symm)

/-- Vieta factorization of `windowCubic` at `1/2` over three distinct real roots `x0 < x1 < x2`. -/
private def windowCubic_vieta_at_half (x0 x1 x2 : CoherentNamed)
    (r0 : NamedEquivalent x0.name x0.conj.name)
    (r1 : NamedEquivalent x1.name x1.conj.name)
    (r2 : NamedEquivalent x2.name x2.conj.name)
    (lt01 : Strict x0 x1) (lt12 : Strict x1 x2)
    (hz0 : NamedEquivalent (windowCubic.evalCoherent sqrtTwoSpec.sqrtD x0).name (Coherence.exact 0).name)
    (hz1 : NamedEquivalent (windowCubic.evalCoherent sqrtTwoSpec.sqrtD x1).name (Coherence.exact 0).name)
    (hz2 : NamedEquivalent (windowCubic.evalCoherent sqrtTwoSpec.sqrtD x2).name (Coherence.exact 0).name) :
    NamedEquivalent (windowCubic.evalCoherent sqrtTwoSpec.sqrtD (Coherence.exact (realPoint (1 / 2)))).name
      ((((Coherence.exact (realPoint (1 / 2))).sub x0).mul
        ((Coherence.exact (realPoint (1 / 2))).sub x1)).mul
        ((Coherence.exact (realPoint (1 / 2))).sub x2)).name := by
  have lt02 : Strict x0 x2 := lt01.trans lt12
  let c2Q : QuadRat := ⟨-(10 / 7), -(1 / 7)⟩
  let c1Q : QuadRat := ⟨13 / 49, 16 / 49⟩
  let c0Q : QuadRat := ⟨31 / 343, -(41 / 343)⟩
  let c2 := c2Q.toCoherent sqrtTwoSpec.sqrtD
  let c1 := c1Q.toCoherent sqrtTwoSpec.sqrtD
  let c0 := c0Q.toCoherent sqrtTwoSpec.sqrtD
  -- Vieta defect coefficients `d2 = c2 + (x0 + x1 + x2)`, `d1 = c1 - (x0 x1 + x0 x2 + x1 x2)`,
  -- `d0 = c0 + x0 x1 x2`.
  let d2 := c2.add ((x0.add x1).add x2)
  let d1 := c1.sub (((x0.mul x1).add (x0.mul x2)).add (x1.mul x2))
  let d0 := c0.add ((x0.mul x1).mul x2)
  let s0 := GeometricApproximation.ofNamed x0.name
  let s1 := GeometricApproximation.ofNamed x1.name
  let s2 := GeometricApproximation.ofNamed x2.name
  let sc2 := GeometricApproximation.ofNamed c2.name
  let sc1 := GeometricApproximation.ofNamed c1.name
  let sc0 := GeometricApproximation.ofNamed c0.name
  have eq0 := CoherentEvaluation.named_agrees x0
  have eq1 := CoherentEvaluation.named_agrees x1
  have eq2 := CoherentEvaluation.named_agrees x2
  have eqC2 := CoherentEvaluation.named_agrees c2
  have eqC1 := CoherentEvaluation.named_agrees c1
  have eqC0 := CoherentEvaluation.named_agrees c0
  -- Exact polynomial identity: `windowCubic(x) ≃ (x - x0)(x - x1)(x - x2) + (d2 x^2 + d1 x + d0)`.
  let sd2 := sc2.add ((s0.add s1).add s2)
  let sd1 := sc1.add (((s0.mul s1).add (s0.mul s2)).add (s1.mul s2)).neg
  let sd0 := sc0.add ((s0.mul s1).mul s2)
  have eqD2 : NamedEquivalent d2.name sd2.toApproximation.toNamed :=
    CoherentEvaluation.add_agrees c2 _ sc2 ((s0.add s1).add s2) eqC2
      (CoherentEvaluation.add_agrees _ x2 (s0.add s1) s2 (CoherentEvaluation.add_agrees x0 x1 s0 s1 eq0 eq1) eq2)
  have eqD1 : NamedEquivalent d1.name sd1.toApproximation.toNamed :=
    let e2 := ((x0.mul x1).add (x0.mul x2)).add (x1.mul x2)
    let se2 := ((s0.mul s1).add (s0.mul s2)).add (s1.mul s2)
    CoherentEvaluation.add_agrees c1 e2.neg sc1 se2.neg eqC1
      (CoherentEvaluation.neg_agrees e2 se2
        (CoherentEvaluation.add_agrees ((x0.mul x1).add (x0.mul x2)) (x1.mul x2)
          ((s0.mul s1).add (s0.mul s2)) (s1.mul s2)
          (CoherentEvaluation.add_agrees (x0.mul x1) (x0.mul x2) (s0.mul s1) (s0.mul s2)
            (CoherentEvaluation.mul_agrees x0 x1 s0 s1 eq0 eq1)
            (CoherentEvaluation.mul_agrees x0 x2 s0 s2 eq0 eq2))
          (CoherentEvaluation.mul_agrees x1 x2 s1 s2 eq1 eq2)))
  have eqD0 : NamedEquivalent d0.name sd0.toApproximation.toNamed :=
    CoherentEvaluation.add_agrees c0 _ sc0 ((s0.mul s1).mul s2) eqC0
      (CoherentEvaluation.mul_agrees _ x2 (s0.mul s1) s2 (CoherentEvaluation.mul_agrees x0 x1 s0 s1 eq0 eq1) eq2)
  have hCubicSplit : ∀ x : CoherentNamed,
      NamedEquivalent (windowCubic.evalCoherent sqrtTwoSpec.sqrtD x).name
        ((((x.sub x0).mul (x.sub x1)).mul (x.sub x2)).add
          (((d2.mul (x.mul x)).add (d1.mul x)).add d0)).name := fun x => by
    let sx := GeometricApproximation.ofNamed x.name
    have eqX := CoherentEvaluation.named_agrees x
    have h1 : NamedEquivalent ((QuadRat.mk 1 0).toCoherent sqrtTwoSpec.sqrtD).name (Coherence.exact 1).name :=
      QuadRat.toCoherent_ofRat sqrtTwoSpec 1
    let z0 := GeometricApproximation.exact 0; let z1 := GeometricApproximation.exact 1
    let st1 := (z0.mul sx).add z1
    let st2 := (st1.mul sx).add sc2
    let st3 := (st2.mul sx).add sc1
    let st4 := (st3.mul sx).add sc0
    have hL : NamedEquivalent (windowCubic.evalCoherent sqrtTwoSpec.sqrtD x).name st4.toApproximation.toNamed :=
      CoherentEvaluation.add_agrees _ _ (st3.mul sx) sc0
        (CoherentEvaluation.mul_agrees _ _ st3 sx
          (CoherentEvaluation.add_agrees _ _ (st2.mul sx) sc1
            (CoherentEvaluation.mul_agrees _ _ st2 sx
              (CoherentEvaluation.add_agrees _ _ (st1.mul sx) sc2
                (CoherentEvaluation.mul_agrees _ _ st1 sx
                  (CoherentEvaluation.add_agrees _ _ (z0.mul sx) z1
                    (CoherentEvaluation.mul_agrees _ _ z0 sx (CoherentEvaluation.exact_agrees 0) eqX)
                    (h1.trans (CoherentEvaluation.exact_agrees 1))) eqX) eqC2) eqX) eqC1) eqX) eqC0
    let rhs := ((((sx.add s0.neg).mul (sx.add s1.neg)).mul (sx.add s2.neg)).add
      (((sd2.mul (sx.mul sx)).add (sd1.mul sx)).add sd0))
    have hR := CoherentEvaluation.add_agrees _ _
      (((sx.add s0.neg).mul (sx.add s1.neg)).mul (sx.add s2.neg))
      (((sd2.mul (sx.mul sx)).add (sd1.mul sx)).add sd0)
      (CoherentEvaluation.mul_agrees _ _ ((sx.add s0.neg).mul (sx.add s1.neg)) (sx.add s2.neg)
        (CoherentEvaluation.mul_agrees _ _ (sx.add s0.neg) (sx.add s1.neg)
          (CoherentEvaluation.add_agrees x x0.neg sx s0.neg eqX (CoherentEvaluation.neg_agrees x0 s0 eq0))
          (CoherentEvaluation.add_agrees x x1.neg sx s1.neg eqX (CoherentEvaluation.neg_agrees x1 s1 eq1)))
        (CoherentEvaluation.add_agrees x x2.neg sx s2.neg eqX (CoherentEvaluation.neg_agrees x2 s2 eq2)))
      (CoherentEvaluation.add_agrees _ _ ((sd2.mul (sx.mul sx)).add (sd1.mul sx)) sd0
        (CoherentEvaluation.add_agrees _ _ (sd2.mul (sx.mul sx)) (sd1.mul sx)
          (CoherentEvaluation.mul_agrees d2 (x.mul x) sd2 (sx.mul sx) eqD2
            (CoherentEvaluation.mul_agrees x x sx sx eqX eqX))
          (CoherentEvaluation.mul_agrees d1 x sd1 sx eqD1 eqX)) eqD0)
    have hS : ∀ k, st4.sample k = rhs.sample k := fun k => by
      dsimp only [st4, st3, st2, st1, z0, z1, rhs, sd2, sd1, sd0]
      simp only [GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
          GeometricApproximation.neg_sample, GeometricApproximation.exact_sample]
      ring1
    exact hL.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
      st4.toApproximation rhs.toApproximation hS).toNamed.trans hR.symm)
  -- At `x0, x1, x2`, `d2 x^2 + d1 x + d0 ≃ 0`.
  have hQuadZero : ∀ (x : CoherentNamed),
      NamedEquivalent (windowCubic.evalCoherent sqrtTwoSpec.sqrtD x).name (Coherence.exact 0).name →
      NamedEquivalent (((x.sub x0).mul (x.sub x1)).mul (x.sub x2)).name (Coherence.exact 0).name →
      NamedEquivalent (((d2.mul (x.mul x)).add (d1.mul x)).add d0).name (Coherence.exact 0).name :=
    fun x hCx0 hFac0 => by
      have h1 := (hCubicSplit x).symm.trans hCx0
      let q := ((d2.mul (x.mul x)).add (d1.mul x)).add d0
      have h0Add : NamedEquivalent ((Coherence.exact 0).add q).name q.name := by
        let sq := GeometricApproximation.ofNamed q.name
        have hAg := CoherentEvaluation.add_agrees (Coherence.exact 0) q (GeometricApproximation.exact 0) sq
          (CoherentEvaluation.exact_agrees 0) (CoherentEvaluation.named_agrees q)
        have hS : ∀ k, ((GeometricApproximation.exact 0).add sq).sample k = sq.sample k := fun k => by
          rw [GeometricApproximation.add_sample, GeometricApproximation.exact_sample, zero_add]
        exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
          ((GeometricApproximation.exact 0).add sq).toApproximation sq.toApproximation hS).toNamed.trans
          (CoherentEvaluation.named_agrees q).symm)
      exact h0Add.symm.trans ((coherentAdd_respects _ _ q q hFac0.symm (NamedEquivalent.refl _)).trans h1)
  have hFacZero0 : NamedEquivalent (((x0.sub x0).mul (x0.sub x1)).mul (x0.sub x2)).name (Coherence.exact 0).name := by
    have hAg := CoherentEvaluation.mul_agrees _ _ ((s0.add s0.neg).mul (s0.add s1.neg)) (s0.add s2.neg)
      (CoherentEvaluation.mul_agrees _ _ (s0.add s0.neg) (s0.add s1.neg)
        (CoherentEvaluation.add_agrees _ _ s0 s0.neg eq0 (CoherentEvaluation.neg_agrees x0 s0 eq0))
        (CoherentEvaluation.add_agrees _ _ s0 s1.neg eq0 (CoherentEvaluation.neg_agrees x1 s1 eq1)))
      (CoherentEvaluation.add_agrees _ _ s0 s2.neg eq0 (CoherentEvaluation.neg_agrees x2 s2 eq2))
    have hS : ∀ k, (((s0.add s0.neg).mul (s0.add s1.neg)).mul (s0.add s2.neg)).sample k =
        (GeometricApproximation.exact 0).sample k := fun k => by
      simp only [GeometricApproximation.mul_sample, GeometricApproximation.add_sample,
          GeometricApproximation.neg_sample, GeometricApproximation.exact_sample]; ring1
    exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
      (CoherentEvaluation.exact_agrees 0).symm)
  have hFacZero1 : NamedEquivalent (((x1.sub x0).mul (x1.sub x1)).mul (x1.sub x2)).name (Coherence.exact 0).name := by
    have hAg := CoherentEvaluation.mul_agrees _ _ ((s1.add s0.neg).mul (s1.add s1.neg)) (s1.add s2.neg)
      (CoherentEvaluation.mul_agrees _ _ (s1.add s0.neg) (s1.add s1.neg)
        (CoherentEvaluation.add_agrees _ _ s1 s0.neg eq1 (CoherentEvaluation.neg_agrees x0 s0 eq0))
        (CoherentEvaluation.add_agrees _ _ s1 s1.neg eq1 (CoherentEvaluation.neg_agrees x1 s1 eq1)))
      (CoherentEvaluation.add_agrees _ _ s1 s2.neg eq1 (CoherentEvaluation.neg_agrees x2 s2 eq2))
    have hS : ∀ k, (((s1.add s0.neg).mul (s1.add s1.neg)).mul (s1.add s2.neg)).sample k =
        (GeometricApproximation.exact 0).sample k := fun k => by
      simp only [GeometricApproximation.mul_sample, GeometricApproximation.add_sample,
          GeometricApproximation.neg_sample, GeometricApproximation.exact_sample]; ring1
    exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
      (CoherentEvaluation.exact_agrees 0).symm)
  have hFacZero2 : NamedEquivalent (((x2.sub x0).mul (x2.sub x1)).mul (x2.sub x2)).name (Coherence.exact 0).name := by
    have hAg := CoherentEvaluation.mul_agrees _ _ ((s2.add s0.neg).mul (s2.add s1.neg)) (s2.add s2.neg)
      (CoherentEvaluation.mul_agrees _ _ (s2.add s0.neg) (s2.add s1.neg)
        (CoherentEvaluation.add_agrees _ _ s2 s0.neg eq2 (CoherentEvaluation.neg_agrees x0 s0 eq0))
        (CoherentEvaluation.add_agrees _ _ s2 s1.neg eq2 (CoherentEvaluation.neg_agrees x1 s1 eq1)))
      (CoherentEvaluation.add_agrees _ _ s2 s2.neg eq2 (CoherentEvaluation.neg_agrees x2 s2 eq2))
    have hS : ∀ k, (((s2.add s0.neg).mul (s2.add s1.neg)).mul (s2.add s2.neg)).sample k =
        (GeometricApproximation.exact 0).sample k := fun k => by
      simp only [GeometricApproximation.mul_sample, GeometricApproximation.add_sample,
          GeometricApproximation.neg_sample, GeometricApproximation.exact_sample]; ring1
    exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
      (CoherentEvaluation.exact_agrees 0).symm)
  have hQ0 := hQuadZero x0 hz0 hFacZero0
  have hQ1 := hQuadZero x1 hz1 hFacZero1
  have hQ2 := hQuadZero x2 hz2 hFacZero2
  -- Helper: from `Strict a b`, prove `Strict 0 (b.sub a)`.
  have mkSubPos : ∀ {a b : CoherentNamed},
      NamedEquivalent a.name a.conj.name → NamedEquivalent b.name b.conj.name →
      Strict a b → Strict (Coherence.exact 0) (b.sub a) := fun {a b} ha hb hab => by
    match tryDecideSignUp (b.sub a) (1 / 16) (by decide) 12 with
    | some (.inl hPos) => exact hPos
    | _ =>
    let sa := RealProjection.source a; let sb := RealProjection.source b
    have h1 := ((hab.replaceFirst (target := CoherentNamed.ofApproximation sa.toApproximation)
      (RealProjection.equivalent a ha)).2.val.replaceSecond
      (target := CoherentNamed.ofApproximation sb.toApproximation) (RealProjection.equivalent b hb)).2.val
    let m0 := Nat.max (show Nat from h1.firstState) (show Nat from h1.secondState)
    have hSt : Strict (Coherence.exact 0) (CoherentNamed.ofApproximation (sb.sub sa).toApproximation) :=
      { firstState := (Coherence.exact 0).name.state
        firstPersists := fun hv => hv
        secondState := m0
        secondPersists := fun ⟨k, _, hk⟩ => ⟨k, Nat.zero_le k, hk⟩
        gap := h1.gap
        positive := h1.positive
        lower := fun {v0 vx} hv0 hvx => by
          have hv0Eq : v0 = 0 := hv0; obtain ⟨k, hk, hvxEq⟩ := hvx
          have h := h1.lower ⟨k, Nat.le_trans (nat_le_max_leftW _ _) hk, rfl⟩
            ⟨k, Nat.le_trans (nat_le_max_rightW _ _) hk, rfl⟩
          rw [hv0Eq, hvxEq]; change h1.gap ≤ ((sb.sub sa).sample k).re - 0
          rw [GeometricApproximation.sub_sample]
          change h1.gap ≤ ((sb.sample k).re - (sa.sample k).re) - 0
          have e : ((sb.sample k).re - (sa.sample k).re) - 0 = (sb.sample k).re - (sa.sample k).re := by ring1
          rw [e]; exact h }
    have hAgBA := CoherentEvaluation.add_agrees b a.neg sb sa.neg
      (RealProjection.equivalent b hb) (CoherentEvaluation.neg_agrees a sa (RealProjection.equivalent a ha))
    exact (hSt.replaceSecond hAgBA.symm).2.val
  -- Vandermonde elimination: subtract quadratic equations at `(x0, x1)` and `(x0, x2)`.
  have hDiffLin : ∀ (a b : CoherentNamed)
      (ra : NamedEquivalent a.name a.conj.name) (rb : NamedEquivalent b.name b.conj.name),
      Strict a b →
      NamedEquivalent (((d2.mul (a.mul a)).add (d1.mul a)).add d0).name (Coherence.exact 0).name →
      NamedEquivalent (((d2.mul (b.mul b)).add (d1.mul b)).add d0).name (Coherence.exact 0).name →
      NamedEquivalent ((d2.mul (b.add a)).add d1).name (Coherence.exact 0).name :=
    fun a b ra rb aLtB hQa hQb => by
      let sa := GeometricApproximation.ofNamed a.name; let sb := GeometricApproximation.ofNamed b.name
      have eqA := CoherentEvaluation.named_agrees a; have eqB := CoherentEvaluation.named_agrees b
      have hFact : NamedEquivalent
          ((b.sub a).mul ((d2.mul (b.add a)).add d1)).name
          ((((d2.mul (b.mul b)).add (d1.mul b)).add d0).sub
            (((d2.mul (a.mul a)).add (d1.mul a)).add d0)).name := by
        let lhs := (sb.add sa.neg).mul ((sd2.mul (sb.add sa)).add sd1)
        let qb := ((sd2.mul (sb.mul sb)).add (sd1.mul sb)).add sd0
        let qa := ((sd2.mul (sa.mul sa)).add (sd1.mul sa)).add sd0
        have hL := CoherentEvaluation.mul_agrees _ _ (sb.add sa.neg) ((sd2.mul (sb.add sa)).add sd1)
          (CoherentEvaluation.add_agrees b a.neg sb sa.neg eqB (CoherentEvaluation.neg_agrees a sa eqA))
          (CoherentEvaluation.add_agrees _ _ (sd2.mul (sb.add sa)) sd1
            (CoherentEvaluation.mul_agrees d2 (b.add a) sd2 (sb.add sa) eqD2
              (CoherentEvaluation.add_agrees b a sb sa eqB eqA)) eqD1)
        have hR := CoherentEvaluation.add_agrees _ _ qb qa.neg
          (CoherentEvaluation.add_agrees _ _ ((sd2.mul (sb.mul sb)).add (sd1.mul sb)) sd0
            (CoherentEvaluation.add_agrees _ _ (sd2.mul (sb.mul sb)) (sd1.mul sb)
              (CoherentEvaluation.mul_agrees d2 (b.mul b) sd2 (sb.mul sb) eqD2
                (CoherentEvaluation.mul_agrees b b sb sb eqB eqB))
              (CoherentEvaluation.mul_agrees d1 b sd1 sb eqD1 eqB)) eqD0)
          (CoherentEvaluation.neg_agrees _ qa
            (CoherentEvaluation.add_agrees _ _ ((sd2.mul (sa.mul sa)).add (sd1.mul sa)) sd0
              (CoherentEvaluation.add_agrees _ _ (sd2.mul (sa.mul sa)) (sd1.mul sa)
                (CoherentEvaluation.mul_agrees d2 (a.mul a) sd2 (sa.mul sa) eqD2
                  (CoherentEvaluation.mul_agrees a a sa sa eqA eqA))
                (CoherentEvaluation.mul_agrees d1 a sd1 sa eqD1 eqA)) eqD0))
        have hS : ∀ k, lhs.sample k = (qb.add qa.neg).sample k := fun k => by
          dsimp only [lhs, qb, qa]
          simp only [GeometricApproximation.mul_sample, GeometricApproximation.add_sample,
              GeometricApproximation.neg_sample]; ring1
        exact hL.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
          lhs.toApproximation (qb.add qa.neg).toApproximation hS).toNamed.trans hR.symm)
      have hSub0 : NamedEquivalent
          ((((d2.mul (b.mul b)).add (d1.mul b)).add d0).sub
            (((d2.mul (a.mul a)).add (d1.mul a)).add d0)).name (Coherence.exact 0).name := by
        have h1 := (Name.Coherent.Law.Arithmetic.subtraction_respects _ _ _ _ hQb hQa).equivalent
        have h00 : NamedEquivalent ((Coherence.exact 0).sub (Coherence.exact 0)).name (Coherence.exact 0).name := by
          have hAg := CoherentEvaluation.add_agrees (Coherence.exact 0) (Coherence.exact 0).neg
            (GeometricApproximation.exact 0) (GeometricApproximation.exact 0).neg
            (CoherentEvaluation.exact_agrees 0) (CoherentEvaluation.neg_agrees _ _ (CoherentEvaluation.exact_agrees 0))
          have hS : ∀ k, ((GeometricApproximation.exact 0).add (GeometricApproximation.exact 0).neg).sample k =
              (GeometricApproximation.exact 0).sample k := fun k => by
            rw [GeometricApproximation.add_sample, GeometricApproximation.neg_sample,
                GeometricApproximation.exact_sample]; ring1
          exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
            (CoherentEvaluation.exact_agrees 0).symm)
        exact h1.trans h00
      exact cancel_pos_mul_zero (real_subW rb ra) (mkSubPos ra rb aLtB) (hFact.trans hSub0)
  have hLin01 := hDiffLin x0 x1 r0 r1 lt01 hQ0 hQ1
  have hLin02 := hDiffLin x0 x2 r0 r2 lt02 hQ0 hQ2
  -- Subtract `hLin01` from `hLin02` to obtain `(x2 - x1) · d2 ≃ 0`, hence `d2 ≃ 0`.
  have hd2Zero : NamedEquivalent d2.name (Coherence.exact 0).name := by
    have hFact : NamedEquivalent ((x2.sub x1).mul d2).name
        (((d2.mul (x2.add x0)).add d1).sub ((d2.mul (x1.add x0)).add d1)).name := by
      let l2 := (sd2.mul (s2.add s0)).add sd1
      let l1 := (sd2.mul (s1.add s0)).add sd1
      have hL := CoherentEvaluation.mul_agrees _ _ (s2.add s1.neg) sd2
        (CoherentEvaluation.add_agrees x2 x1.neg s2 s1.neg eq2 (CoherentEvaluation.neg_agrees x1 s1 eq1)) eqD2
      have hR := CoherentEvaluation.add_agrees _ _ l2 l1.neg
        (CoherentEvaluation.add_agrees _ _ (sd2.mul (s2.add s0)) sd1
          (CoherentEvaluation.mul_agrees d2 (x2.add x0) sd2 (s2.add s0) eqD2
            (CoherentEvaluation.add_agrees x2 x0 s2 s0 eq2 eq0)) eqD1)
        (CoherentEvaluation.neg_agrees _ l1
          (CoherentEvaluation.add_agrees _ _ (sd2.mul (s1.add s0)) sd1
            (CoherentEvaluation.mul_agrees d2 (x1.add x0) sd2 (s1.add s0) eqD2
              (CoherentEvaluation.add_agrees x1 x0 s1 s0 eq1 eq0)) eqD1))
      have hS : ∀ k, ((s2.add s1.neg).mul sd2).sample k = (l2.add l1.neg).sample k := fun k => by
        dsimp only [l2, l1]
        simp only [GeometricApproximation.mul_sample, GeometricApproximation.add_sample,
            GeometricApproximation.neg_sample]; ring1
      exact hL.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans hR.symm)
    have hSub0 : NamedEquivalent (((d2.mul (x2.add x0)).add d1).sub ((d2.mul (x1.add x0)).add d1)).name
        (Coherence.exact 0).name := by
      have h1 := (Name.Coherent.Law.Arithmetic.subtraction_respects _ _ _ _ hLin02 hLin01).equivalent
      have h00 : NamedEquivalent ((Coherence.exact 0).sub (Coherence.exact 0)).name (Coherence.exact 0).name := by
        have hAg := CoherentEvaluation.add_agrees (Coherence.exact 0) (Coherence.exact 0).neg
          (GeometricApproximation.exact 0) (GeometricApproximation.exact 0).neg
          (CoherentEvaluation.exact_agrees 0) (CoherentEvaluation.neg_agrees _ _ (CoherentEvaluation.exact_agrees 0))
        have hS : ∀ k, ((GeometricApproximation.exact 0).add (GeometricApproximation.exact 0).neg).sample k =
            (GeometricApproximation.exact 0).sample k := fun k => by
          rw [GeometricApproximation.add_sample, GeometricApproximation.neg_sample,
              GeometricApproximation.exact_sample]; ring1
        exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
          (CoherentEvaluation.exact_agrees 0).symm)
      exact h1.trans h00
    exact cancel_pos_mul_zero (real_subW r2 r1) (mkSubPos r1 r2 lt12) (hFact.trans hSub0)
  have hd1Zero : NamedEquivalent d1.name (Coherence.exact 0).name := by
    have h0Add : NamedEquivalent (((Coherence.exact 0).mul (x1.add x0)).add d1).name d1.name := by
      have hAg := CoherentEvaluation.add_agrees _ _ ((GeometricApproximation.exact 0).mul (s1.add s0)) sd1
        (CoherentEvaluation.mul_agrees _ _ (GeometricApproximation.exact 0) (s1.add s0)
          (CoherentEvaluation.exact_agrees 0) (CoherentEvaluation.add_agrees x1 x0 s1 s0 eq1 eq0)) eqD1
      have hS : ∀ k, (((GeometricApproximation.exact 0).mul (s1.add s0)).add sd1).sample k = sd1.sample k := fun k => by
        rw [GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
            GeometricApproximation.exact_sample, zero_mul, zero_add]
      exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans eqD1.symm)
    exact h0Add.symm.trans ((coherentAdd_respects _ _ d1 d1
      (coherentMul_respects _ _ (x1.add x0) (x1.add x0) hd2Zero.symm (NamedEquivalent.refl _))
      (NamedEquivalent.refl _)).trans hLin01)
  have hd0Zero : NamedEquivalent d0.name (Coherence.exact 0).name := by
    have h0Add : NamedEquivalent
        ((((Coherence.exact 0).mul (x0.mul x0)).add ((Coherence.exact 0).mul x0)).add d0).name d0.name := by
      let z0 := GeometricApproximation.exact 0
      have hAg := CoherentEvaluation.add_agrees _ _ ((z0.mul (s0.mul s0)).add (z0.mul s0)) sd0
        (CoherentEvaluation.add_agrees _ _ (z0.mul (s0.mul s0)) (z0.mul s0)
          (CoherentEvaluation.mul_agrees _ _ z0 (s0.mul s0) (CoherentEvaluation.exact_agrees 0)
            (CoherentEvaluation.mul_agrees x0 x0 s0 s0 eq0 eq0))
          (CoherentEvaluation.mul_agrees _ _ z0 s0 (CoherentEvaluation.exact_agrees 0) eq0)) eqD0
      have hS : ∀ k, (((z0.mul (s0.mul s0)).add (z0.mul s0)).add sd0).sample k = sd0.sample k := fun k => by
        dsimp only [z0]; simp only [GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
            GeometricApproximation.exact_sample]; ring1
      exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans eqD0.symm)
    exact h0Add.symm.trans ((coherentAdd_respects _ _ d0 d0
      (coherentAdd_respects _ _ _ _
        (coherentMul_respects _ _ (x0.mul x0) (x0.mul x0) hd2Zero.symm (NamedEquivalent.refl _))
        (coherentMul_respects _ _ x0 x0 hd1Zero.symm (NamedEquivalent.refl _)))
      (NamedEquivalent.refl _)).trans hQ0)
  -- Evaluate `hCubicSplit` at `1/2`: `windowCubic(1/2) ≃ (1/2 - x0)(1/2 - x1)(1/2 - x2)`.
  let half := Coherence.exact (realPoint (1 / 2))
  have hHalfFactor : NamedEquivalent (windowCubic.evalCoherent sqrtTwoSpec.sqrtD half).name
      (((half.sub x0).mul (half.sub x1)).mul (half.sub x2)).name := by
    let fac := ((half.sub x0).mul (half.sub x1)).mul (half.sub x2)
    have hRem0 : NamedEquivalent (((d2.mul (half.mul half)).add (d1.mul half)).add d0).name
        (Coherence.exact 0).name := by
      let sh := GeometricApproximation.exact (realPoint (1 / 2))
      let z0 := GeometricApproximation.exact 0
      let p0z := Coherence.exact 0
      let hh := half.mul half
      let p2 := d2.mul hh
      let p2z := p0z.mul hh
      let p1 := d1.mul half
      let p1z := p0z.mul half
      have h0 : NamedEquivalent ((p2z.add p1z).add p0z).name p0z.name := by
        have hAg := CoherentEvaluation.add_agrees (p2z.add p1z) p0z ((z0.mul (sh.mul sh)).add (z0.mul sh)) z0
          (CoherentEvaluation.add_agrees p2z p1z (z0.mul (sh.mul sh)) (z0.mul sh)
            (CoherentEvaluation.mul_agrees p0z hh z0 (sh.mul sh) (CoherentEvaluation.exact_agrees 0)
              (CoherentEvaluation.mul_agrees half half sh sh
                (CoherentEvaluation.exact_agrees _) (CoherentEvaluation.exact_agrees _)))
            (CoherentEvaluation.mul_agrees p0z half z0 sh
              (CoherentEvaluation.exact_agrees 0) (CoherentEvaluation.exact_agrees _)))
          (CoherentEvaluation.exact_agrees 0)
        have hS : ∀ k, (((z0.mul (sh.mul sh)).add (z0.mul sh)).add z0).sample k = z0.sample k := fun k => by
          dsimp only [z0, sh]; simp only [GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
              GeometricApproximation.exact_sample]; ring1
        exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
          (CoherentEvaluation.exact_agrees 0).symm)
      exact (coherentAdd_respects (p2.add p1) (p2z.add p1z) d0 p0z
        (coherentAdd_respects p2 p2z p1 p1z
          (coherentMul_respects d2 p0z hh hh hd2Zero (NamedEquivalent.refl _))
          (coherentMul_respects d1 p0z half half hd1Zero (NamedEquivalent.refl _)))
        hd0Zero).trans h0
    have hAdd0 : NamedEquivalent (fac.add (Coherence.exact 0)).name fac.name := by
      let sf := GeometricApproximation.ofNamed fac.name
      have hAg := CoherentEvaluation.add_agrees fac (Coherence.exact 0) sf (GeometricApproximation.exact 0)
        (CoherentEvaluation.named_agrees fac) (CoherentEvaluation.exact_agrees 0)
      have hS : ∀ k, (sf.add (GeometricApproximation.exact 0)).sample k = sf.sample k := fun k => by
        rw [GeometricApproximation.add_sample, GeometricApproximation.exact_sample, add_zero]
      exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
        (CoherentEvaluation.named_agrees fac).symm)
    exact (hCubicSplit half).trans
      ((coherentAdd_respects fac fac (((d2.mul (half.mul half)).add (d1.mul half)).add d0) (Coherence.exact 0)
        (NamedEquivalent.refl _) hRem0).trans hAdd0)
  exact hHalfFactor

/-- Rearrange `((a * b0) * (a * b1)) * (a * b2) ≃ ((a * a) * a) * ((b0 * b1) * b2)`. -/
private def windowMultiplier_rearr (a b0 b1 b2 : CoherentNamed) :
    NamedEquivalent (((a.mul b0).mul (a.mul b1)).mul (a.mul b2)).name
      (((a.mul a).mul a).mul ((b0.mul b1).mul b2)).name := by
  let sa := GeometricApproximation.ofNamed a.name
  let sb0 := GeometricApproximation.ofNamed b0.name
  let sb1 := GeometricApproximation.ofNamed b1.name
  let sb2 := GeometricApproximation.ofNamed b2.name
  have eqa := CoherentEvaluation.named_agrees a
  have eq0 := CoherentEvaluation.named_agrees b0
  have eq1 := CoherentEvaluation.named_agrees b1
  have eq2 := CoherentEvaluation.named_agrees b2
  have hL := CoherentEvaluation.mul_agrees ((a.mul b0).mul (a.mul b1)) (a.mul b2)
    ((sa.mul sb0).mul (sa.mul sb1)) (sa.mul sb2)
    (CoherentEvaluation.mul_agrees (a.mul b0) (a.mul b1) (sa.mul sb0) (sa.mul sb1)
      (CoherentEvaluation.mul_agrees a b0 sa sb0 eqa eq0)
      (CoherentEvaluation.mul_agrees a b1 sa sb1 eqa eq1))
    (CoherentEvaluation.mul_agrees a b2 sa sb2 eqa eq2)
  have hR := CoherentEvaluation.mul_agrees ((a.mul a).mul a) ((b0.mul b1).mul b2)
    ((sa.mul sa).mul sa) ((sb0.mul sb1).mul sb2)
    (CoherentEvaluation.mul_agrees (a.mul a) a (sa.mul sa) sa
      (CoherentEvaluation.mul_agrees a a sa sa eqa eqa) eqa)
    (CoherentEvaluation.mul_agrees (b0.mul b1) b2 (sb0.mul sb1) sb2
      (CoherentEvaluation.mul_agrees b0 b1 sb0 sb1 eq0 eq1) eq2)
  have hS : ∀ k,
      (((sa.mul sb0).mul (sa.mul sb1)).mul (sa.mul sb2)).sample k =
      (((sa.mul sa).mul sa).mul ((sb0.mul sb1).mul sb2)).sample k := fun k => by
    simp only [GeometricApproximation.mul_sample]; ring1
  exact hL.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans hR.symm)

/-- Exact identity `(2r)^3 · windowCubic(1/2) ≃ 1` at `r = 1 + 2√2`. -/
private def windowMultiplier_cube_eq_one :
    let twoRCh := (QuadRat.mk 2 4).toCoherent sqrtTwoSpec.sqrtD
    NamedEquivalent
      (((twoRCh.mul twoRCh).mul twoRCh).mul
        (windowCubic.evalCoherent sqrtTwoSpec.sqrtD (Coherence.exact (realPoint (1 / 2))))).name
      (Coherence.exact 1).name := by
  let twoR : QuadRat := ⟨2, 4⟩
  let twoRCh := twoR.toCoherent sqrtTwoSpec.sqrtD
  let twoR3 := (twoRCh.mul twoRCh).mul twoRCh
  let half := Coherence.exact (realPoint (1 / 2))
  have hExact1 : (((twoR.mul 2 twoR).mul 2 twoR).mul 2 (windowCubic.evalQuad 2 (QuadRat.ofRat (1 / 2)))) =
      QuadRat.one := by decide +kernel
  have hMul2 : ∀ x y : QuadRat,
      NamedEquivalent ((x.toCoherent sqrtTwoSpec.sqrtD).mul (y.toCoherent sqrtTwoSpec.sqrtD)).name
        ((x.mul 2 y).toCoherent sqrtTwoSpec.sqrtD).name := fun x y => by
    have h := (QuadRat.toCoherent_mul sqrtTwoSpec x y).symm
    rw [sqrtTwoSpec_d] at h
    exact h
  let twoR2Q := twoR.mul 2 twoR
  let twoR3Q := twoR2Q.mul 2 twoR
  have h2r3 : NamedEquivalent twoR3.name (twoR3Q.toCoherent sqrtTwoSpec.sqrtD).name :=
    (coherentMul_respects (twoRCh.mul twoRCh) (twoR2Q.toCoherent sqrtTwoSpec.sqrtD)
      twoRCh twoRCh (hMul2 twoR twoR) (NamedEquivalent.refl _)).trans (hMul2 twoR2Q twoR)
  have hProd := (coherentMul_respects twoR3 (twoR3Q.toCoherent sqrtTwoSpec.sqrtD)
    (windowCubic.evalCoherent sqrtTwoSpec.sqrtD half)
    ((windowCubic.evalQuad 2 (QuadRat.ofRat (1 / 2))).toCoherent sqrtTwoSpec.sqrtD)
    h2r3 (quadPoly_sign_at_rat windowCubic (1 / 2))).trans
    (hMul2 twoR3Q (windowCubic.evalQuad 2 (QuadRat.ofRat (1 / 2))))
  rw [hExact1] at hProd
  exact hProd.trans (QuadRat.toCoherent_ofRat sqrtTwoSpec 1)

/-- Combine `logisticWindowDeriv_eval`, `windowCubic_vieta_at_half`, and `windowMultiplier_cube_eq_one`
over free root variables `(x0, x1, x2)`. -/
private def windowMultiplier_of_roots (x0 x1 x2 : CoherentNamed)
    (r0 : NamedEquivalent x0.name x0.conj.name)
    (r1 : NamedEquivalent x1.name x1.conj.name)
    (r2 : NamedEquivalent x2.name x2.conj.name)
    (lt01 : Strict x0 x1) (lt12 : Strict x1 x2)
    (hz0 : NamedEquivalent (windowCubic.evalCoherent sqrtTwoSpec.sqrtD x0).name (Coherence.exact 0).name)
    (hz1 : NamedEquivalent (windowCubic.evalCoherent sqrtTwoSpec.sqrtD x1).name (Coherence.exact 0).name)
    (hz2 : NamedEquivalent (windowCubic.evalCoherent sqrtTwoSpec.sqrtD x2).name (Coherence.exact 0).name) :
    NamedEquivalent
      (((logisticWindowDeriv.evalCoherent sqrtTwoSpec.sqrtD x0).mul
        (logisticWindowDeriv.evalCoherent sqrtTwoSpec.sqrtD x1)).mul
        (logisticWindowDeriv.evalCoherent sqrtTwoSpec.sqrtD x2)).name
      (Coherence.exact 1).name := by
  let twoRCh := (QuadRat.mk 2 4).toCoherent sqrtTwoSpec.sqrtD
  let half := Coherence.exact (realPoint (1 / 2))
  let df0 := logisticWindowDeriv.evalCoherent sqrtTwoSpec.sqrtD x0
  let df1 := logisticWindowDeriv.evalCoherent sqrtTwoSpec.sqrtD x1
  let df2 := logisticWindowDeriv.evalCoherent sqrtTwoSpec.sqrtD x2
  let m0 := twoRCh.mul (half.sub x0)
  let m1 := twoRCh.mul (half.sub x1)
  let m2 := twoRCh.mul (half.sub x2)
  let twoR3 := (twoRCh.mul twoRCh).mul twoRCh
  let hfac := ((half.sub x0).mul (half.sub x1)).mul (half.sub x2)
  have hStep1 : NamedEquivalent ((df0.mul df1).mul df2).name ((m0.mul m1).mul m2).name :=
    coherentMul_respects (df0.mul df1) (m0.mul m1) df2 m2
      (coherentMul_respects df0 m0 df1 m1 (logisticWindowDeriv_eval x0) (logisticWindowDeriv_eval x1))
      (logisticWindowDeriv_eval x2)
  have hHalfFactor := windowCubic_vieta_at_half x0 x1 x2 r0 r1 r2 lt01 lt12 hz0 hz1 hz2
  exact hStep1.trans ((windowMultiplier_rearr twoRCh (half.sub x0) (half.sub x1) (half.sub x2)).trans
    ((coherentMul_respects twoR3 twoR3 hfac
      (windowCubic.evalCoherent sqrtTwoSpec.sqrtD half) (NamedEquivalent.refl _) hHalfFactor.symm).trans
      windowMultiplier_cube_eq_one))

/-- Exact saddle-node period-3 multiplier identity at `r = 1 + √8`:
`f_r'(x0) · f_r'(x1) · f_r'(x2) ≃ 1`, proving that the period-3 orbit is born at an exact
tangent bifurcation (`λ = +1`). -/
def windowOpening_multiplier_eq_one :
    NamedEquivalent
      (((logisticWindowDeriv.evalCoherent sqrtTwoSpec.sqrtD windowRoot0.1).mul
        (logisticWindowDeriv.evalCoherent sqrtTwoSpec.sqrtD windowRoot1.1)).mul
        (logisticWindowDeriv.evalCoherent sqrtTwoSpec.sqrtD windowRoot2.1)).name
      (Coherence.exact 1).name :=
  windowMultiplier_of_roots windowRoot0.1 windowRoot1.1 windowRoot2.1
    windowRoot0.2.2.1 windowRoot1.2.2.1 windowRoot2.2.2.1
    windowInput.lt01 windowInput.lt12
    windowRoot0.2.2.2.2.2 windowRoot1.2.2.2.2.2 windowRoot2.2.2.2.2.2

end Purelib.Dynamics.Interval.AlgebraicCoeff
end
