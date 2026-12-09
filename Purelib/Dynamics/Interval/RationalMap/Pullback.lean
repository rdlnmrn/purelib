module

public import Purelib.RootIsolation.Roots.CCL.Terminal.RealBracket

public import Purelib.Dynamics.Interval.EndpointCover
public import Purelib.Dynamics.Interval.RationalMap.Iterate
public import Purelib.Dynamics.Interval.RationalMap.IVT
import Purelib.RootIsolation.Real.TotalBank
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
import Purelib.Approximation.Gaussian.Name.Coherent.RealProjection
import Purelib.Approximation.Gaussian.Provenance.Algebraic.RealOrderSort
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.List.Adjacent.FirstChange
import Purelib.Data.List.Membership
import Purelib.Data.List.Sort.Insertion
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Basic
import Purelib.Polynomial.Approximation.CoherentEvaluation
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.AlgebraicInput
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
import Purelib.Polynomial.Dense.Rational.Map.Gaussian
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Total backward pullbacks for pole-clear rational maps

Pulls any owned subinterval `inner ⊆ target` backward across a covering interval
`source` under a pole-clear rational map `f(x) = P(x) / Q(x)` using `TotalRealBank.isolateTotal`
on the homogenized target annihilators `homogSubst M d P Q` and `FirstChange.firstChange`,
retaining algebraic endpoint `Sidecar`s and pointwise image containment `f([u, v]) ⊆ inner`.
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
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
open Purelib.Polynomial.Dense.Rational.Map.Gaussian (gaussianPolynomial eval_gaussianPolynomial)
open Purelib.Polynomial.Approximation
open Purelib.Polynomial.Approximation.Gaussian (Residual)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (Strict)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence (coherentMul_respects)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Approximation.Gaussian.Provenance.Algebraic
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_antitone)
open Purelib.Dynamics.Interval.EndpointCover (Weak OwnedInterval IntervalWithin)
open Purelib.RootIsolation.Real (TotalRealBank TotalRealSite isolateTotal)

private theorem nat_le_max_left' (a b : Nat) : a ≤ Nat.max a b := by
  change a ≤ if a ≤ b then b else a
  split
  · assumption
  · exact Nat.le_refl a

private theorem nat_le_max_right' (a b : Nat) : b ≤ Nat.max a b := by
  change b ≤ if a ≤ b then b else a
  split
  · exact Nat.le_refl b
  · omega0

private theorem add_nonneg_rat' {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add_direct ha hb
  have e : (0 : Rational) + 0 = 0 := by decide
  rwa [e] at h

private theorem re_sq_le_normSq' (z : Canonical) : z.re ^ 2 ≤ normSq z := by
  change z.re ^ 2 ≤ z.re ^ 2 + z.im ^ 2
  have h := add_le_add_direct (le_refl (z.re ^ 2)) (sq_nonneg_direct z.im)
  have e : z.re ^ 2 + 0 = z.re ^ 2 := by ring1
  rwa [e] at h

private theorem abs_le_sq_add_one' (u : Rational) : -(u ^ 2 + 1) ≤ u ∧ u ≤ u ^ 2 + 1 := by
  have hUpper : ∀ x : Rational, x ≤ x ^ 2 + 1 := fun x => by
    have h1 : 0 ≤ (x - 1) ^ 2 := sq_nonneg_direct (x - 1)
    have h2 : 0 ≤ x ^ 2 + 1 := add_nonneg_rat' (sq_nonneg_direct x) (by decide)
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

private theorem eval_gaussianPolynomial_real' (P : Purelib.Polynomial.Dense.Rational.Basic.CoordinatePolynomial)
    (r : Rational) : (gaussianPolynomial P).eval (realPoint r) = realPoint (P.eval r) :=
  eval_gaussianPolynomial P r

/-- Endpoint covering relation `f(source) ⊇ target` for a pole-clear rational map `f`. -/
abbrev RationalCovers (f : Map) (source : OwnedInterval)
    (pos : PositiveOn f.den source.left source.right) (target : OwnedInterval) : Type :=
  let fu := f.eval source.left
    (pos.strictZeroLt source.leftReal (.inr (NamedEquivalent.refl _)) (.inl source.order))
  let fv := f.eval source.right
    (pos.strictZeroLt source.rightReal (.inl source.order) (.inr (NamedEquivalent.refl _)))
  (Weak fu target.left × Weak target.right fv) ⊕
  (Weak fv target.left × Weak target.right fu)

/-- Restrict a `RationalCovers` witness to any subinterval `inner ⊆ target`. -/
def RationalCovers.restrictTarget {f : Map} {source target : OwnedInterval}
    {pos : PositiveOn f.den source.left source.right}
    (cover : RationalCovers f source pos target)
    (inner : IntervalWithin target.left target.right) :
    let fu := f.eval source.left
      (pos.strictZeroLt source.leftReal (.inr (NamedEquivalent.refl _)) (.inl source.order))
    let fv := f.eval source.right
      (pos.strictZeroLt source.rightReal (.inl source.order) (.inr (NamedEquivalent.refl _)))
    (Weak fu inner.left × Weak inner.right fv) ⊕
    (Weak fv inner.left × Weak inner.right fu) :=
  match cover with
  | .inl ⟨hLo, hHi⟩ => .inl ⟨weakTrans hLo inner.lowerInside, weakTrans inner.upperInside hHi⟩
  | .inr ⟨hLo, hHi⟩ => .inr ⟨weakTrans hLo inner.lowerInside, weakTrans inner.upperInside hHi⟩

/-- Operational realness of a coherent product of two operationally real channels. -/
private def real_mul {a b : CoherentNamed}
    (ha : NamedEquivalent a.name a.conj.name) (hb : NamedEquivalent b.name b.conj.name) :
    NamedEquivalent (a.mul b).name (a.mul b).conj.name := by
  let sa := RealProjection.source a
  let sb := RealProjection.source b
  have hAg : NamedEquivalent (a.mul b).name (CoherentNamed.ofApproximation (sa.mul sb).toApproximation).name :=
    CoherentEvaluation.mul_agrees a b sa sb (RealProjection.equivalent a ha) (RealProjection.equivalent b hb)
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

/-- Decidable real-order comparison of `f.eval x hPos` against an algebraic real target `t`,
performed by comparing `P(x)` against `t · Q(x)` via `Sidecar.compareOrder`. -/
def compareRatEval (f : Map) {x t : CoherentNamed}
    (xOwner : Sidecar x) (xReal : NamedEquivalent x.name x.conj.name)
    (tOwner : Sidecar t) (tReal : NamedEquivalent t.name t.conj.name)
    (hQPos : Strict (Coherence.exact 0) (polyEval f.den x)) :
    NamedEquivalent (f.eval x hQPos).name t.name ⊕
    (Strict (f.eval x hQPos) t ⊕ Strict t (f.eval x hQPos)) := by
  let pRes := Horner.AlgebraicInput.evaluate xOwner (gaussianPolynomial f.num)
  let qRes := Horner.AlgebraicInput.evaluate xOwner (gaussianPolynomial f.den)
  let tqOwner := Sidecar.mul tOwner qRes.output
  have pReal := polyEval_real f.num xReal
  have qReal := polyEval_real f.den xReal
  have tqReal := real_mul tReal qReal
  have hDivEq : NamedEquivalent (divOfStrictPos (polyEval f.num x) (polyEval f.den x) hQPos).name
      (f.eval x hQPos).name :=
    equiv_of_mul_equiv_pos hQPos ((divOfStrictPos_mul _ _ hQPos).trans (f.eval_mul_den x hQPos).symm)
  match (Sidecar.compareOrder pRes.output tqOwner pReal tqReal).order with
  | .inl hEq =>
    exact .inl (equiv_of_mul_equiv_pos hQPos ((f.eval_mul_den x hQPos).trans hEq))
  | .inr (.inl hLt) =>
    exact .inr (.inl ((strict_div_lt hQPos pReal tReal qReal hLt).replaceFirst hDivEq).2.val)
  | .inr (.inr hGt) =>
    exact .inr (.inr ((strict_lt_div hQPos pReal tReal qReal hGt).replaceSecond hDivEq).2.val)

/-- A filtered preimage site inside `source` hitting either `low` (`label = false`)
or `high` (`label = true`). -/
private structure RatHitSite (f : Map) (source : OwnedInterval)
    (pos : PositiveOn f.den source.left source.right)
    (low high : CoherentNamed) : Type 2 where
  /-- The isolated algebraic channel inside `source`. -/
  channel : CoherentNamed
  /-- Algebraic sidecar of `channel`. -/
  owner : Sidecar channel
  /-- Operational realness of `channel`. -/
  real : NamedEquivalent channel.name channel.conj.name
  /-- Weak lower membership `source.left ≤ channel`. -/
  lowerInside : Weak source.left channel
  /-- Weak upper membership `channel ≤ source.right`. -/
  upperInside : Weak channel source.right
  /-- Endpoint label (`false` = `low`, `true` = `high`). -/
  label : Bool
  /-- Strict denominator positivity `0 < Q(channel)`. -/
  denPos : Strict (Coherence.exact 0) (polyEval f.den channel)
  /-- Exact rational-map hit equation `f(channel) ≃ low` or `f(channel) ≃ high`. -/
  imageEq : NamedEquivalent (f.eval channel denPos).name (if label then high else low).name

constructive_injectivity RatHitSite

/-- Filter sites of a `TotalRealBank` to those inside `source` hitting `target`. -/
private def filterRatTargetSites (f : Map) (source : OwnedInterval)
    (pos : PositiveOn f.den source.left source.right)
    {low high : CoherentNamed} (label : Bool)
    (targetOwner : Sidecar (if label then high else low))
    (targetReal : NamedEquivalent (if label then high else low).name (if label then high else low).conj.name)
    {H : CoefficientPolynomial} :
    (sites : List (TotalRealSite H)) →
    Σ (hits : List (RatHitSite f source pos low high)),
      PLift (∀ h ∈ hits, h.label = label) ×
      PLift (∀ s ∈ sites,
        Nonempty (Weak source.left s.channel) →
        Nonempty (Weak s.channel source.right) →
        (∀ (hQ : Strict (Coherence.exact 0) (polyEval f.den s.channel)),
          NamedEquivalent (f.eval s.channel hQ).name (if label then high else low).name) →
        ∃ h ∈ hits, h.channel = s.channel)
  | [] => ⟨[], ⟨fun _ hm => by cases hm⟩, ⟨fun _ hm => by cases hm⟩⟩
  | s :: rest =>
    let ⟨tailHits, ⟨tailLabs⟩, ⟨tailCov⟩⟩ :=
      filterRatTargetSites f source pos label targetOwner targetReal rest
    match hLo : (Sidecar.compareOrder source.leftOwner s.owner source.leftReal s.real).order with
    | .inr (.inr gtLo) =>
      ⟨tailHits, ⟨tailLabs⟩, ⟨fun s' hm hInLo hInHi hEq => by
        cases hm with
        | head =>
          obtain ⟨wLo⟩ := hInLo
          exact False.elim (weak_not_strict_rev wLo gtLo)
        | tail _ hmTail => exact tailCov s' hmTail hInLo hInHi hEq⟩⟩
    | .inl eqLo =>
      let wLo : Weak source.left s.channel := .inr eqLo
      match hHi : (Sidecar.compareOrder s.owner source.rightOwner s.real source.rightReal).order with
      | .inr (.inr gtHi) =>
        ⟨tailHits, ⟨tailLabs⟩, ⟨fun s' hm hInLo hInHi hEq => by
          cases hm with
          | head =>
            obtain ⟨wHi⟩ := hInHi
            exact False.elim (weak_not_strict_rev wHi gtHi)
          | tail _ hmTail => exact tailCov s' hmTail hInLo hInHi hEq⟩⟩
      | .inl eqHi =>
        let wHi : Weak s.channel source.right := .inr eqHi
        let hQPos := pos.strictZeroLt s.real wLo wHi
        match compareRatEval f s.owner s.real targetOwner targetReal hQPos with
        | .inl hitEq =>
          let hit : RatHitSite f source pos low high :=
            ⟨s.channel, s.owner, s.real, wLo, wHi, label, hQPos, hitEq⟩
          ⟨hit :: tailHits,
            ⟨fun h hm => by cases hm with | head => rfl | tail _ hmT => exact tailLabs h hmT⟩,
            ⟨fun s' hm hInLo hInHi hEq => by
              cases hm with
              | head => exact ⟨hit, List.Mem.head _, rfl⟩
              | tail _ hmT =>
                obtain ⟨h, hMem, hCh⟩ := tailCov s' hmT hInLo hInHi hEq
                exact ⟨h, List.Mem.tail _ hMem, hCh⟩⟩⟩
        | .inr (.inl hLt) =>
          ⟨tailHits, ⟨tailLabs⟩, ⟨fun s' hm hInLo hInHi hEq => by
            cases hm with
            | head => exact False.elim (strict_not_equiv hLt (hEq hQPos))
            | tail _ hmT => exact tailCov s' hmT hInLo hInHi hEq⟩⟩
        | .inr (.inr hGt) =>
          ⟨tailHits, ⟨tailLabs⟩, ⟨fun s' hm hInLo hInHi hEq => by
            cases hm with
            | head => exact False.elim (strict_not_equiv hGt (hEq hQPos).symm)
            | tail _ hmT => exact tailCov s' hmT hInLo hInHi hEq⟩⟩
      | .inr (.inl ltHi) =>
        let wHi : Weak s.channel source.right := .inl ltHi
        let hQPos := pos.strictZeroLt s.real wLo wHi
        match compareRatEval f s.owner s.real targetOwner targetReal hQPos with
        | .inl hitEq =>
          let hit : RatHitSite f source pos low high :=
            ⟨s.channel, s.owner, s.real, wLo, wHi, label, hQPos, hitEq⟩
          ⟨hit :: tailHits,
            ⟨fun h hm => by cases hm with | head => rfl | tail _ hmT => exact tailLabs h hmT⟩,
            ⟨fun s' hm hInLo hInHi hEq => by
              cases hm with
              | head => exact ⟨hit, List.Mem.head _, rfl⟩
              | tail _ hmT =>
                obtain ⟨h, hMem, hCh⟩ := tailCov s' hmT hInLo hInHi hEq
                exact ⟨h, List.Mem.tail _ hMem, hCh⟩⟩⟩
        | .inr (.inl hLt) =>
          ⟨tailHits, ⟨tailLabs⟩, ⟨fun s' hm hInLo hInHi hEq => by
            cases hm with
            | head => exact False.elim (strict_not_equiv hLt (hEq hQPos))
            | tail _ hmT => exact tailCov s' hmT hInLo hInHi hEq⟩⟩
        | .inr (.inr hGt) =>
          ⟨tailHits, ⟨tailLabs⟩, ⟨fun s' hm hInLo hInHi hEq => by
            cases hm with
            | head => exact False.elim (strict_not_equiv hGt (hEq hQPos).symm)
            | tail _ hmT => exact tailCov s' hmT hInLo hInHi hEq⟩⟩
    | .inr (.inl ltLo) =>
      let wLo : Weak source.left s.channel := .inl ltLo
      match hHi : (Sidecar.compareOrder s.owner source.rightOwner s.real source.rightReal).order with
      | .inr (.inr gtHi) =>
        ⟨tailHits, ⟨tailLabs⟩, ⟨fun s' hm hInLo hInHi hEq => by
          cases hm with
          | head =>
            obtain ⟨wHi⟩ := hInHi
            exact False.elim (weak_not_strict_rev wHi gtHi)
          | tail _ hmTail => exact tailCov s' hmTail hInLo hInHi hEq⟩⟩
      | .inl eqHi =>
        let wHi : Weak s.channel source.right := .inr eqHi
        let hQPos := pos.strictZeroLt s.real wLo wHi
        match compareRatEval f s.owner s.real targetOwner targetReal hQPos with
        | .inl hitEq =>
          let hit : RatHitSite f source pos low high :=
            ⟨s.channel, s.owner, s.real, wLo, wHi, label, hQPos, hitEq⟩
          ⟨hit :: tailHits,
            ⟨fun h hm => by cases hm with | head => rfl | tail _ hmT => exact tailLabs h hmT⟩,
            ⟨fun s' hm hInLo hInHi hEq => by
              cases hm with
              | head => exact ⟨hit, List.Mem.head _, rfl⟩
              | tail _ hmT =>
                obtain ⟨h, hMem, hCh⟩ := tailCov s' hmT hInLo hInHi hEq
                exact ⟨h, List.Mem.tail _ hMem, hCh⟩⟩⟩
        | .inr (.inl hLt) =>
          ⟨tailHits, ⟨tailLabs⟩, ⟨fun s' hm hInLo hInHi hEq => by
            cases hm with
            | head => exact False.elim (strict_not_equiv hLt (hEq hQPos))
            | tail _ hmT => exact tailCov s' hmT hInLo hInHi hEq⟩⟩
        | .inr (.inr hGt) =>
          ⟨tailHits, ⟨tailLabs⟩, ⟨fun s' hm hInLo hInHi hEq => by
            cases hm with
            | head => exact False.elim (strict_not_equiv hGt (hEq hQPos).symm)
            | tail _ hmT => exact tailCov s' hmT hInLo hInHi hEq⟩⟩
      | .inr (.inl ltHi) =>
        let wHi : Weak s.channel source.right := .inl ltHi
        let hQPos := pos.strictZeroLt s.real wLo wHi
        match compareRatEval f s.owner s.real targetOwner targetReal hQPos with
        | .inl hitEq =>
          let hit : RatHitSite f source pos low high :=
            ⟨s.channel, s.owner, s.real, wLo, wHi, label, hQPos, hitEq⟩
          ⟨hit :: tailHits,
            ⟨fun h hm => by cases hm with | head => rfl | tail _ hmT => exact tailLabs h hmT⟩,
            ⟨fun s' hm hInLo hInHi hEq => by
              cases hm with
              | head => exact ⟨hit, List.Mem.head _, rfl⟩
              | tail _ hmT =>
                obtain ⟨h, hMem, hCh⟩ := tailCov s' hmT hInLo hInHi hEq
                exact ⟨h, List.Mem.tail _ hMem, hCh⟩⟩⟩
        | .inr (.inl hLt) =>
          ⟨tailHits, ⟨tailLabs⟩, ⟨fun s' hm hInLo hInHi hEq => by
            cases hm with
            | head => exact False.elim (strict_not_equiv hLt (hEq hQPos))
            | tail _ hmT => exact tailCov s' hmT hInLo hInHi hEq⟩⟩
        | .inr (.inr hGt) =>
          ⟨tailHits, ⟨tailLabs⟩, ⟨fun s' hm hInLo hInHi hEq => by
            cases hm with
            | head => exact False.elim (strict_not_equiv hGt (hEq hQPos).symm)
            | tail _ hmT => exact tailCov s' hmT hInLo hInHi hEq⟩⟩

/-- The cleared preimage equation makes the homogenized target annihilator vanish at the original channel. -/
private def homogSubst_vanishes_of_mulEq (f : Map) {r t : CoherentNamed}
    (tOwner : Sidecar t) (d : Nat) (hDeg : tOwner.polynomial.coeffs.length ≤ d + 1)
    (hRel : NamedEquivalent (polyEval f.num r).name (t.mul (polyEval f.den r)).name) :
    NamedEquivalent
      (Horner.polynomialEval
        (homogSubst tOwner.polynomial d (gaussianPolynomial f.num) (gaussianPolynomial f.den)) r).name
      (Coherence.exact 0).name := by
  have hEval := homogSubst_gaussian_eval tOwner.polynomial d
    (gaussianPolynomial f.num) (gaussianPolynomial f.den) hDeg hRel
  have hZeroMul : NamedEquivalent
      ((Coherence.exact 0).mul (Name.Coherent.Power.namedPower (polyEval f.den r) d)).name
      (Coherence.exact 0).name := by
    let sp := GeometricApproximation.ofNamed (Name.Coherent.Power.namedPower (polyEval f.den r) d).name
    have hAg := CoherentEvaluation.mul_agrees _ _ (GeometricApproximation.exact 0) sp
      (CoherentEvaluation.exact_agrees 0) (CoherentEvaluation.named_agrees _)
    have hS : ∀ k, ((GeometricApproximation.exact 0).mul sp).sample k =
        (GeometricApproximation.exact 0).sample k := fun k => by
      rw [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample, zero_mul]
    exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
      (CoherentEvaluation.exact_agrees 0).symm)
  exact hEval.trans ((coherentMul_respects _ _ _ _ tOwner.equation (NamedEquivalent.refl _)).trans hZeroMul)

/-- Read a rational-map preimage bracket against its displayed homogenized target polynomial.

At a singleton the saved cleared-denominator equation supplies the exact root, for any valid homogenizing degree. -/
def RatPreimageResult.readBracket {f : Map} {u v t : CoherentNamed}
    (output : Data.CCL.Name.RealBracket.Realization (RatPreimageResult f u v t) RatPreimageResult.root)
    (owner : Sidecar t) (d : Nat) (covers : owner.polynomial.coeffs.length ≤ d + 1) (k : Nat) :
    RootIsolation.Roots.CCL.Terminal.BracketReading
      (homogSubst owner.polynomial d (gaussianPolynomial f.num) (gaussianPolynomial f.den)) output.bracket k :=
  RootIsolation.Roots.CCL.Terminal.readRealization output
    (homogSubst_vanishes_of_mulEq f owner d covers output.result.mulEq) k

/-- Exclude an operationally real `r ∈ [source.left, source.right]` with `f(r) ≃ t` from being
strictly separated from every site of `bank` (by `residualOfZero` + `TotalRealBank.noRootAway`). -/
private theorem refuteSeparatedRatRoot (f : Map) (source : OwnedInterval)
    (_pos : PositiveOn f.den source.left source.right) {span : Bounds}
    (loIn : Strict (Coherence.exact (Gaussian.RationalEmbedding.realPoint span.lower)) source.left)
    (hiIn : Strict source.right (Coherence.exact (Gaussian.RationalEmbedding.realPoint span.upper)))
    {t : CoherentNamed} (tOwner : Sidecar t) (d : Nat) (hDeg : tOwner.polynomial.coeffs.length ≤ d + 1)
    (hDegPosOfRoot : ∀ {r : CoherentNamed},
      NamedEquivalent (Horner.polynomialEval
        (homogSubst tOwner.polynomial d (gaussianPolynomial f.num) (gaussianPolynomial f.den)) r).name
        (Coherence.exact 0).name →
      0 < (homogSubst tOwner.polynomial d (gaussianPolynomial f.num) (gaussianPolynomial f.den)).natDegree)
    (bank : TotalRealBank (homogSubst tOwner.polynomial d (gaussianPolynomial f.num) (gaussianPolynomial f.den)) span)
    {r : CoherentNamed} (rReal : NamedEquivalent r.name r.conj.name)
    (hLo : Weak source.left r) (hHi : Weak r source.right)
    (hQPos : Strict (Coherence.exact 0) (polyEval f.den r))
    (hHit : NamedEquivalent (f.eval r hQPos).name t.name)
    (sep : ∀ s ∈ bank.sites, Nonempty (Strict r s.channel) ∨ Nonempty (Strict s.channel r)) :
    False := by
  have cleared := (f.eval_mul_den r hQPos).symm.trans (coherentMul_respects _ _ _ _ hHit (NamedEquivalent.refl _))
  have hZero := homogSubst_vanishes_of_mulEq f tOwner d hDeg cleared
  have hDegPos := hDegPosOfRoot hZero
  let res := residualOfZero _ hDegPos hZero
  exact bank.noRootAway rReal res (strict_of_strict_weak loIn hLo) (strict_of_weak_strict hHi hiIn) sep

/-- If two operationally real channels `r, s` have strictly ordered rational-map images
`f(s) < f(r)` or `f(r) < f(s)`, then `r` and `s` are strictly ordered (`r < s ∨ s < r`)! -/
private def strictOrOfRatEvalStrict (f : Map) {r s : CoherentNamed}
    (rReal : NamedEquivalent r.name r.conj.name)
    (sReal : NamedEquivalent s.name s.conj.name)
    (hQr : Strict (Coherence.exact 0) (polyEval f.den r))
    (hQs : Strict (Coherence.exact 0) (polyEval f.den s))
    (hSep : Strict (f.eval s hQs) (f.eval r hQr) ⊕ Strict (f.eval r hQr) (f.eval s hQs)) :
    Strict r s ⊕ Strict s r := by
  let sr := RealProjection.source r
  let ss := RealProjection.source s
  have eqR := RealProjection.equivalent r rReal
  have eqS := RealProjection.equivalent s sReal
  -- Cross-multiply `f(s) < f(r)` (or reversed) by `Q(s) * Q(r) > 0` to get `P(s)*Q(r) < P(r)*Q(s)` (or reversed).
  have hQsrPos : Strict (Coherence.exact 0) ((polyEval f.den s).mul (polyEval f.den r)) :=
    strict_pos_mul_pos hQs hQr (polyEval_real f.den sReal) (polyEval_real f.den rReal)
  let ePr := Evaluation.evaluate (gaussianPolynomial f.num) sr
  let eQr := Evaluation.evaluate (gaussianPolynomial f.den) sr
  let ePs := Evaluation.evaluate (gaussianPolynomial f.num) ss
  let eQs := Evaluation.evaluate (gaussianPolynomial f.den) ss
  have eqPsQr : NamedEquivalent ((polyEval f.num s).mul (polyEval f.den r)).name
      (ePs.mul eQr).toApproximation.toNamed :=
    CoherentEvaluation.mul_agrees _ _ ePs eQr
      (CoherentEvaluation.evaluate_agrees _ s ss eqS) (CoherentEvaluation.evaluate_agrees _ r sr eqR)
  have eqPrQs : NamedEquivalent ((polyEval f.num r).mul (polyEval f.den s)).name
      (ePr.mul eQs).toApproximation.toNamed :=
    CoherentEvaluation.mul_agrees _ _ ePr eQs
      (CoherentEvaluation.evaluate_agrees _ r sr eqR) (CoherentEvaluation.evaluate_agrees _ s ss eqS)
  have hCrossMul : ∀ {a b : CoherentNamed}
      (haReal : NamedEquivalent a.name a.conj.name) (hbReal : NamedEquivalent b.name b.conj.name)
      (hQa : Strict (Coherence.exact 0) (polyEval f.den a))
      (hQb : Strict (Coherence.exact 0) (polyEval f.den b)),
      Strict (f.eval a hQa) (f.eval b hQb) →
      Strict ((polyEval f.num a).mul (polyEval f.den b))
             ((polyEval f.num b).mul (polyEval f.den a)) := fun {a b} haR hbR hQa hQb hLt => by
    have h1 := strict_mul_pos hLt hQa (f.eval_real haR hQa) (f.eval_real hbR hQb) (polyEval_real f.den haR)
    have h2 := strict_mul_pos h1 hQb
      (real_mul (f.eval_real haR hQa) (polyEval_real f.den haR))
      (real_mul (f.eval_real hbR hQb) (polyEval_real f.den haR))
      (polyEval_real f.den hbR)
    have hL : NamedEquivalent (((f.eval a hQa).mul (polyEval f.den a)).mul (polyEval f.den b)).name
        ((polyEval f.num a).mul (polyEval f.den b)).name :=
      coherentMul_respects _ _ _ _ (f.eval_mul_den a hQa) (NamedEquivalent.refl _)
    have hR : NamedEquivalent (((f.eval b hQb).mul (polyEval f.den a)).mul (polyEval f.den b)).name
        ((polyEval f.num b).mul (polyEval f.den a)).name := by
      let sFb := GeometricApproximation.ofNamed (f.eval b hQb).name
      let sQa := GeometricApproximation.ofNamed (polyEval f.den a).name
      let sQb := GeometricApproximation.ofNamed (polyEval f.den b).name
      have eFb := CoherentEvaluation.named_agrees (f.eval b hQb)
      have eQa := CoherentEvaluation.named_agrees (polyEval f.den a)
      have eQb := CoherentEvaluation.named_agrees (polyEval f.den b)
      have hSwap : NamedEquivalent (((f.eval b hQb).mul (polyEval f.den a)).mul (polyEval f.den b)).name
          (((f.eval b hQb).mul (polyEval f.den b)).mul (polyEval f.den a)).name := by
        have h1 := CoherentEvaluation.mul_agrees _ _ (sFb.mul sQa) sQb
          (CoherentEvaluation.mul_agrees _ _ sFb sQa eFb eQa) eQb
        have h2 := CoherentEvaluation.mul_agrees _ _ (sFb.mul sQb) sQa
          (CoherentEvaluation.mul_agrees _ _ sFb sQb eFb eQb) eQa
        have hS : ∀ k, ((sFb.mul sQa).mul sQb).sample k = ((sFb.mul sQb).mul sQa).sample k := fun k => by
          rw [GeometricApproximation.mul_sample, GeometricApproximation.mul_sample,
              GeometricApproximation.mul_sample, GeometricApproximation.mul_sample]; ring1
        exact h1.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans h2.symm)
      exact hSwap.trans (coherentMul_respects _ _ _ _ (f.eval_mul_den b hQb) (NamedEquivalent.refl _))
    exact strict_replace_both h2 hL hR
  -- Extract common gap `g > 0` and index `m0` where `|P(ss k)Q(sr k) - P(sr k)Q(ss k)| ≥ g` for all `k ≥ m0`!
  let ⟨g, gPos, m0, hGapBound⟩ :
      Σ (g : Rational), PLift (0 < g) × (m0 : Nat) ×
        PLift (∀ k, m0 ≤ k →
          g ^ 2 ≤ (f.num.eval (ss.sample k).re * f.den.eval (sr.sample k).re -
                   f.num.eval (sr.sample k).re * f.den.eval (ss.sample k).re) ^ 2) := by
    have hSamplePQ : ∀ k,
        ((ePs.mul eQr).sample k).re = f.num.eval (ss.sample k).re * f.den.eval (sr.sample k).re ∧
        ((ePr.mul eQs).sample k).re = f.num.eval (sr.sample k).re * f.den.eval (ss.sample k).re := fun k => by
      let xs := (ss.sample k).re
      let xr := (sr.sample k).re
      have hsK : ss.sample k = realPoint xs := by
        apply Gaussian.Basic.ext
        · rfl
        · exact RealProjection.source_sample_im s k
      have hrK : sr.sample k = realPoint xr := by
        apply Gaussian.Basic.ext
        · rfl
        · exact RealProjection.source_sample_im r k
      constructor
      · rw [GeometricApproximation.mul_sample]
        change ((gaussianPolynomial f.num).eval (ss.sample k) * (gaussianPolynomial f.den).eval (sr.sample k)).re = _
        rw [hsK, hrK, eval_gaussianPolynomial_real', eval_gaussianPolynomial_real']
        change f.num.eval xs * f.den.eval xr - 0 * 0 = f.num.eval xs * f.den.eval xr
        ring1
      · rw [GeometricApproximation.mul_sample]
        change ((gaussianPolynomial f.num).eval (sr.sample k) * (gaussianPolynomial f.den).eval (ss.sample k)).re = _
        rw [hrK, hsK, eval_gaussianPolynomial_real', eval_gaussianPolynomial_real']
        change f.num.eval xr * f.den.eval xs - 0 * 0 = f.num.eval xr * f.den.eval xs
        ring1
    cases hSep with
    | inl hLt =>
      have hCr := hCrossMul sReal rReal hQs hQr hLt
      let h1 := (hCr.replaceFirst (target := CoherentNamed.ofApproximation (ePs.mul eQr).toApproximation) eqPsQr).2.val
      let h2 := (h1.replaceSecond (target := CoherentNamed.ofApproximation (ePr.mul eQs).toApproximation) eqPrQs).2.val
      let m0 := Nat.max (show Nat from h2.firstState) (show Nat from h2.secondState)
      refine ⟨h2.gap, ⟨h2.positive⟩, m0, ⟨fun k hk => ?_⟩⟩
      have h := h2.lower ⟨k, Nat.le_trans (nat_le_max_left' _ _) hk, rfl⟩
        ⟨k, Nat.le_trans (nat_le_max_right' _ _) hk, rfl⟩
      change h2.gap ≤ ((ePr.mul eQs).sample k).re - ((ePs.mul eQr).sample k).re at h
      rw [(hSamplePQ k).1, (hSamplePQ k).2] at h
      have hSq := pow_le_pow_direct h2.positive.le h 2
      have eSq : (f.num.eval (sr.sample k).re * f.den.eval (ss.sample k).re -
          f.num.eval (ss.sample k).re * f.den.eval (sr.sample k).re) ^ 2 =
          (f.num.eval (ss.sample k).re * f.den.eval (sr.sample k).re -
          f.num.eval (sr.sample k).re * f.den.eval (ss.sample k).re) ^ 2 := by ring1
      rwa [eSq] at hSq
    | inr hGt =>
      have hCr := hCrossMul rReal sReal hQr hQs hGt
      let h1 := (hCr.replaceFirst (target := CoherentNamed.ofApproximation (ePr.mul eQs).toApproximation) eqPrQs).2.val
      let h2 := (h1.replaceSecond (target := CoherentNamed.ofApproximation (ePs.mul eQr).toApproximation) eqPsQr).2.val
      let m0 := Nat.max (show Nat from h2.firstState) (show Nat from h2.secondState)
      refine ⟨h2.gap, ⟨h2.positive⟩, m0, ⟨fun k hk => ?_⟩⟩
      have h := h2.lower ⟨k, Nat.le_trans (nat_le_max_left' _ _) hk, rfl⟩
        ⟨k, Nat.le_trans (nat_le_max_right' _ _) hk, rfl⟩
      change h2.gap ≤ ((ePs.mul eQr).sample k).re - ((ePr.mul eQs).sample k).re at h
      rw [(hSamplePQ k).1, (hSamplePQ k).2] at h
      exact pow_le_pow_direct h2.positive.le h 2
  -- Lipschitz bound on `boxSpan = [-R, R]` containing all samples of `sr` and `ss`!
  let R : Rational := sr.centerBound + ss.centerBound + 2
  have RPos : 0 < R :=
    add_pos_of_nonneg_of_pos_direct (add_nonneg_rat' sr.centerBound_nonneg ss.centerBound_nonneg) (by decide)
  have hNegR : -R ≤ R := by
    have h := neg_lt_neg_direct RPos
    have e0 : -(0 : Rational) = 0 := by decide
    rw [e0] at h
    exact h.le.trans RPos.le
  let boxSpan : Bounds := ⟨-R, R, hNegR⟩
  have hInBox : ∀ k, boxSpan.Contains (sr.sample k).re ∧ boxSpan.Contains (ss.sample k).re := fun k => by
    have hR1 : sr.centerBound + 1 ≤ R := by
      have h := add_le_add_direct (le_refl (sr.centerBound + 1))
        (add_nonneg_rat' ss.centerBound_nonneg (by decide : (0 : Rational) ≤ 1))
      have eL : sr.centerBound + 1 + 0 = sr.centerBound + 1 := by ring1
      have eR : sr.centerBound + 1 + (ss.centerBound + 1) = R := by dsimp only [R]; ring1
      rwa [eL, eR] at h
    have hS1 : ss.centerBound + 1 ≤ R := by
      have h := add_le_add_direct (le_refl (ss.centerBound + 1))
        (add_nonneg_rat' sr.centerBound_nonneg (by decide : (0 : Rational) ≤ 1))
      have eL : ss.centerBound + 1 + 0 = ss.centerBound + 1 := by ring1
      have eR : ss.centerBound + 1 + (sr.centerBound + 1) = R := by dsimp only [R]; ring1
      rwa [eL, eR] at h
    have hBR : (sr.sample k).re ^ 2 ≤ sr.centerBound := (re_sq_le_normSq' _).trans (sr.sample_bounded k)
    have hBS : (ss.sample k).re ^ 2 ≤ ss.centerBound := (re_sq_le_normSq' _).trans (ss.sample_bounded k)
    have hAR := abs_le_sq_add_one' (sr.sample k).re
    have hAS := abs_le_sq_add_one' (ss.sample k).re
    exact ⟨⟨(neg_le_neg_direct hR1).trans ((neg_le_neg_direct (add_le_add_right_direct hBR 1)).trans hAR.1),
            (hAR.2.trans (add_le_add_right_direct hBR 1)).trans hR1⟩,
           ⟨(neg_le_neg_direct hS1).trans ((neg_le_neg_direct (add_le_add_right_direct hBS 1)).trans hAS.1),
            (hAS.2.trans (add_le_add_right_direct hBS 1)).trans hS1⟩⟩
  let LP := denseEvalSqLipschitzBound f.num boxSpan
  let LQ := denseEvalSqLipschitzBound f.den boxSpan
  let BP := denseEvalSqBound f.num boxSpan
  let BQ := denseEvalSqBound f.den boxSpan
  have LPnn : 0 ≤ LP := (denseHornerSqBounds_nonneg f.num boxSpan).2
  have LQnn : 0 ≤ LQ := (denseHornerSqBounds_nonneg f.den boxSpan).2
  have BPnn : 0 ≤ BP := (denseHornerSqBounds_nonneg f.num boxSpan).1
  have BQnn : 0 ≤ BQ := (denseHornerSqBounds_nonneg f.den boxSpan).1
  let C : Rational := 2 * (LP * BQ + BP * LQ) + 1
  have CPos : 0 < C := add_pos_of_nonneg_of_pos_direct
    (mul_nonneg_direct (by decide) (add_nonneg_rat' (mul_nonneg_direct LPnn BQnn) (mul_nonneg_direct BPnn LQnn)))
    (by decide)
  let δ : Rational := g / (C + 1)
  have δPos : 0 < δ := div_pos_direct gPos.down (add_pos_of_nonneg_of_pos_direct CPos.le (by decide))
  have δ4Pos : 0 < δ / 4 := div_pos_direct δPos (by decide)
  let kR := sr.toApproximation.refineIndex 0 ((δ / 4) ^ 2) (pow_pos_direct δ4Pos 2)
  let kS := ss.toApproximation.refineIndex 0 ((δ / 4) ^ 2) (pow_pos_direct δ4Pos 2)
  let m : Nat := Nat.max m0 (Nat.max kR kS)
  have hKRLe : kR ≤ m := Nat.le_trans (nat_le_max_left' kR kS) (nat_le_max_right' m0 _)
  have hKSLe : kS ≤ m := Nat.le_trans (nat_le_max_right' kR kS) (nat_le_max_right' m0 _)
  -- Prove `δ^2 ≤ ((sr.sample m).re - (ss.sample m).re)^2`!
  have hSepSq : δ ^ 2 ≤ ((sr.sample m).re - (ss.sample m).re) ^ 2 := by
    have hG := hGapBound.down m (nat_le_max_left' _ _)
    have ⟨hInR, hInS⟩ := hInBox m
    have hP := eval_sub_sq_le f.num boxSpan hInS hInR
    have hQ := eval_sub_sq_le f.den boxSpan hInR hInS
    have hBP := eval_sq_le f.num boxSpan hInR
    have hBQ := eval_sq_le f.den boxSpan hInR
    have hSplit : ∀ a b : Rational, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b => by
      have h : 0 ≤ (a - b) ^ 2 := sq_nonneg_direct (a - b)
      have e : (a - b) ^ 2 = 2 * (a ^ 2 + b ^ 2) - (a + b) ^ 2 := by ring1
      rw [e] at h; exact le_of_sub_nonneg_direct h
    have eId : f.num.eval (ss.sample m).re * f.den.eval (sr.sample m).re -
        f.num.eval (sr.sample m).re * f.den.eval (ss.sample m).re =
        (f.num.eval (ss.sample m).re - f.num.eval (sr.sample m).re) * f.den.eval (sr.sample m).re +
        f.num.eval (sr.sample m).re * (f.den.eval (sr.sample m).re - f.den.eval (ss.sample m).re) := by ring1
    have hUp : (f.num.eval (ss.sample m).re * f.den.eval (sr.sample m).re -
        f.num.eval (sr.sample m).re * f.den.eval (ss.sample m).re) ^ 2 ≤
        C * ((sr.sample m).re - (ss.sample m).re) ^ 2 := by
      rw [eId]
      have h1 := hSplit ((f.num.eval (ss.sample m).re - f.num.eval (sr.sample m).re) * f.den.eval (sr.sample m).re)
        (f.num.eval (sr.sample m).re * (f.den.eval (sr.sample m).re - f.den.eval (ss.sample m).re))
      have hT1 : ((f.num.eval (ss.sample m).re - f.num.eval (sr.sample m).re) * f.den.eval (sr.sample m).re) ^ 2 ≤
          LP * BQ * ((sr.sample m).re - (ss.sample m).re) ^ 2 := by
        have eM : ((f.num.eval (ss.sample m).re - f.num.eval (sr.sample m).re) * f.den.eval (sr.sample m).re) ^ 2 =
            (f.num.eval (ss.sample m).re - f.num.eval (sr.sample m).re) ^ 2 *
              f.den.eval (sr.sample m).re ^ 2 := by ring1
        rw [eM]
        have hA := mul_le_mul_of_nonneg_right_direct hP (sq_nonneg_direct (f.den.eval (sr.sample m).re))
        have hB := mul_le_mul_of_nonneg_left_direct hBQ
          (mul_nonneg_direct LPnn (sq_nonneg_direct ((ss.sample m).re - (sr.sample m).re)))
        have hC := hA.trans hB
        have eR : LP * ((ss.sample m).re - (sr.sample m).re) ^ 2 * BQ =
            LP * BQ * ((sr.sample m).re - (ss.sample m).re) ^ 2 := by ring1
        rwa [eR] at hC
      have hT2 : (f.num.eval (sr.sample m).re * (f.den.eval (sr.sample m).re - f.den.eval (ss.sample m).re)) ^ 2 ≤
          BP * LQ * ((sr.sample m).re - (ss.sample m).re) ^ 2 := by
        have eM : (f.num.eval (sr.sample m).re * (f.den.eval (sr.sample m).re - f.den.eval (ss.sample m).re)) ^ 2 =
            f.num.eval (sr.sample m).re ^ 2 *
              (f.den.eval (sr.sample m).re - f.den.eval (ss.sample m).re) ^ 2 := by ring1
        rw [eM]
        have hA := mul_le_mul_of_nonneg_right_direct hBP
          (sq_nonneg_direct (f.den.eval (sr.sample m).re - f.den.eval (ss.sample m).re))
        have hB := mul_le_mul_of_nonneg_left_direct hQ BPnn
        have hC := hA.trans hB
        have eR : BP * (LQ * ((sr.sample m).re - (ss.sample m).re) ^ 2) =
            BP * LQ * ((sr.sample m).re - (ss.sample m).re) ^ 2 := by ring1
        rwa [eR] at hC
      have hComb := h1.trans
        (mul_le_mul_of_nonneg_left_direct (add_le_add_direct hT1 hT2) (by decide : (0 : Rational) ≤ 2))
      have hCLe : 2 * (LP * BQ + BP * LQ) ≤ C := by
        have h := add_le_add_direct (le_refl (2 * (LP * BQ + BP * LQ))) (show (0 : Rational) ≤ 1 by decide)
        have e : 2 * (LP * BQ + BP * LQ) + 0 = 2 * (LP * BQ + BP * LQ) := by ring1
        rw [e] at h; exact h
      have hFin := mul_le_mul_of_nonneg_right_direct hCLe (sq_nonneg_direct ((sr.sample m).re - (ss.sample m).re))
      have eL : 2 * (LP * BQ * ((sr.sample m).re - (ss.sample m).re) ^ 2 +
          BP * LQ * ((sr.sample m).re - (ss.sample m).re) ^ 2) =
          2 * (LP * BQ + BP * LQ) * ((sr.sample m).re - (ss.sample m).re) ^ 2 := by ring1
      rw [eL] at hComb
      exact hComb.trans hFin
    have hGe : g ^ 2 ≤ C * ((sr.sample m).re - (ss.sample m).re) ^ 2 := hG.trans hUp
    have hCLt : C ≤ (C + 1) ^ 2 := by
      have h : 0 ≤ C ^ 2 + C + 1 := add_nonneg_rat' (add_nonneg_rat' (sq_nonneg_direct C) CPos.le) (by decide)
      have e : C ^ 2 + C + 1 = (C + 1) ^ 2 - C := by ring1
      rw [e] at h; exact le_of_sub_nonneg_direct h
    have hGe2 : g ^ 2 ≤ (C + 1) ^ 2 * ((sr.sample m).re - (ss.sample m).re) ^ 2 :=
      hGe.trans (mul_le_mul_of_nonneg_right_direct hCLt (sq_nonneg_direct _))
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
  -- Decide `(sr.sample m).re < (ss.sample m).re` vs `(ss.sample m).re ≤ (sr.sample m).re`!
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
          have h1 := mul_lt_mul_of_pos_right_direct hBad hDiffPos
          have h2 := mul_lt_mul_of_pos_left_direct δPos hBad
          have h3 := h1.trans h2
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
    have hDiffNonneg : 0 ≤ (sr.sample m).re - (ss.sample m).re := by
      have h := sub_le_sub_right_direct hGe (ss.sample m).re
      have e : (ss.sample m).re - (ss.sample m).re = 0 := by ring1
      rwa [e] at h
    have hGapM : δ ≤ (sr.sample m).re - (ss.sample m).re := by
      cases hD : decide (δ ≤ (sr.sample m).re - (ss.sample m).re) with
      | true => exact of_decide_eq_true hD
      | false =>
        have hBad : (sr.sample m).re - (ss.sample m).re < δ := lt_of_not_ge (of_decide_eq_false hD)
        have hSqLt : ((sr.sample m).re - (ss.sample m).re) ^ 2 < δ ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_right_direct hBad.le hDiffNonneg
          have h2 := mul_lt_mul_of_pos_left_direct δPos hBad
          have h3 := h1.trans_lt h2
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

/-- Rule out an empty hit list when `f(source.left)` and `f(source.right)` bracket `target`. -/
private theorem refuteEmptyRatHits (f : Map) (source : OwnedInterval)
    (pos : PositiveOn f.den source.left source.right) {span : Bounds}
    (loIn : Strict (Coherence.exact (realPoint span.lower)) source.left)
    (hiIn : Strict source.right (Coherence.exact (realPoint span.upper)))
    {low high : CoherentNamed} (label : Bool)
    (tOwner : Sidecar (if label then high else low))
    (tReal : NamedEquivalent (if label then high else low).name (if label then high else low).conj.name)
    (d : Nat) (hDeg : tOwner.polynomial.coeffs.length ≤ d + 1)
    (hDegPosOfRoot : ∀ {r : CoherentNamed},
      NamedEquivalent (Horner.polynomialEval
        (homogSubst tOwner.polynomial d (gaussianPolynomial f.num) (gaussianPolynomial f.den)) r).name
        (Coherence.exact 0).name →
      0 < (homogSubst tOwner.polynomial d (gaussianPolynomial f.num) (gaussianPolynomial f.den)).natDegree)
    (bank : TotalRealBank (homogSubst tOwner.polynomial d (gaussianPolynomial f.num) (gaussianPolynomial f.den)) span)
    (emptyCov : ∀ s ∈ bank.sites,
      Nonempty (Weak source.left s.channel) →
      Nonempty (Weak s.channel source.right) →
      (∀ (hQ : Strict (Coherence.exact 0) (polyEval f.den s.channel)),
        NamedEquivalent (f.eval s.channel hQ).name (if label then high else low).name) →
      ∃ h ∈ ([] : List (RatHitSite f source pos low high)), h.channel = s.channel)
    (bracket :
      let fu := f.eval source.left
        (pos.strictZeroLt source.leftReal (.inr (NamedEquivalent.refl _)) (.inl source.order))
      let fv := f.eval source.right
        (pos.strictZeroLt source.rightReal (.inl source.order) (.inr (NamedEquivalent.refl _)))
      (Weak fu (if label then high else low) × Weak (if label then high else low) fv) ⊕
      (Weak (if label then high else low) fu × Weak fv (if label then high else low))) :
    False := by
  let t := if label then high else low
  let huPos := pos.strictZeroLt source.leftReal (.inr (NamedEquivalent.refl _)) (.inl source.order)
  let hvPos := pos.strictZeroLt source.rightReal (.inl source.order) (.inr (NamedEquivalent.refl _))
  let ⟨r, rReal, hLo, hHi, hQPos, hHit⟩ :
      Σ (r : CoherentNamed),
        NamedEquivalent r.name r.conj.name ×
        Weak source.left r × Weak r source.right ×
        (hQ : Strict (Coherence.exact 0) (polyEval f.den r)) ×
        NamedEquivalent (f.eval r hQ).name t.name := by
    match bracket with
    | .inl ⟨.inr eqL, _⟩ =>
      exact ⟨source.left, source.leftReal, .inr (NamedEquivalent.refl _), .inl source.order, huPos, eqL⟩
    | .inl ⟨_, .inr eqR⟩ =>
      exact ⟨source.right, source.rightReal, .inl source.order, .inr (NamedEquivalent.refl _), hvPos, eqR.symm⟩
    | .inl ⟨.inl ltL, .inl ltR⟩ =>
      let res := rationalPreimageOfSignChange f source.leftReal source.rightReal tOwner tReal
        source.order pos (.inl ⟨ltL, ltR⟩)
      exact ⟨res.root, res.rootReal, .inl res.leftStrict, .inl res.rightStrict, res.denPos, res.imageEq⟩
    | .inr ⟨.inr eqL, _⟩ =>
      exact ⟨source.left, source.leftReal, .inr (NamedEquivalent.refl _), .inl source.order, huPos, eqL.symm⟩
    | .inr ⟨_, .inr eqR⟩ =>
      exact ⟨source.right, source.rightReal, .inl source.order, .inr (NamedEquivalent.refl _), hvPos, eqR⟩
    | .inr ⟨.inl gtL, .inl gtR⟩ =>
      let res := rationalPreimageOfSignChange f source.leftReal source.rightReal tOwner tReal
        source.order pos (.inr ⟨gtL, gtR⟩)
      exact ⟨res.root, res.rootReal, .inl res.leftStrict, .inl res.rightStrict, res.denPos, res.imageEq⟩
  refine refuteSeparatedRatRoot f source pos loIn hiIn tOwner d hDeg hDegPosOfRoot bank rReal hLo hHi hQPos hHit ?_
  intro s hsMem
  match (Sidecar.compareOrder source.leftOwner s.owner source.leftReal s.real).order with
  | .inr (.inr gtLo) => exact Or.inr ⟨strict_of_strict_weak gtLo hLo⟩
  | .inl eqLo =>
    match (Sidecar.compareOrder s.owner source.rightOwner s.real source.rightReal).order with
    | .inr (.inr gtHi) => exact Or.inl ⟨strict_of_weak_strict hHi gtHi⟩
    | .inl eqHi =>
      let hQs := pos.strictZeroLt s.real (.inr eqLo) (.inr eqHi)
      match compareRatEval f s.owner s.real tOwner tReal hQs with
      | .inl eqHit =>
        have ⟨_, hInEmpty, _⟩ := emptyCov s hsMem ⟨.inr eqLo⟩ ⟨.inr eqHi⟩ (fun hQ =>
          (f.eval_congr hQ hQs (NamedEquivalent.refl _)).trans eqHit)
        exact False.elim (by cases hInEmpty)
      | .inr (.inl ltT) =>
        match strictOrOfRatEvalStrict f rReal s.real hQPos hQs
            (.inl (ltT.replaceSecond hHit.symm).2.val) with
        | .inl h => exact Or.inl ⟨h⟩
        | .inr h => exact Or.inr ⟨h⟩
      | .inr (.inr gtT) =>
        match strictOrOfRatEvalStrict f rReal s.real hQPos hQs
            (.inr (gtT.replaceFirst hHit.symm).2.val) with
        | .inl h => exact Or.inl ⟨h⟩
        | .inr h => exact Or.inr ⟨h⟩
    | .inr (.inl ltHi) =>
      let hQs := pos.strictZeroLt s.real (.inr eqLo) (.inl ltHi)
      match compareRatEval f s.owner s.real tOwner tReal hQs with
      | .inl eqHit =>
        have ⟨_, hInEmpty, _⟩ := emptyCov s hsMem ⟨.inr eqLo⟩ ⟨.inl ltHi⟩ (fun hQ =>
          (f.eval_congr hQ hQs (NamedEquivalent.refl _)).trans eqHit)
        exact False.elim (by cases hInEmpty)
      | .inr (.inl ltT) =>
        match strictOrOfRatEvalStrict f rReal s.real hQPos hQs
            (.inl (ltT.replaceSecond hHit.symm).2.val) with
        | .inl h => exact Or.inl ⟨h⟩
        | .inr h => exact Or.inr ⟨h⟩
      | .inr (.inr gtT) =>
        match strictOrOfRatEvalStrict f rReal s.real hQPos hQs
            (.inr (gtT.replaceFirst hHit.symm).2.val) with
        | .inl h => exact Or.inl ⟨h⟩
        | .inr h => exact Or.inr ⟨h⟩
  | .inr (.inl ltLo) =>
    match (Sidecar.compareOrder s.owner source.rightOwner s.real source.rightReal).order with
    | .inr (.inr gtHi) => exact Or.inl ⟨strict_of_weak_strict hHi gtHi⟩
    | .inl eqHi =>
      let hQs := pos.strictZeroLt s.real (.inl ltLo) (.inr eqHi)
      match compareRatEval f s.owner s.real tOwner tReal hQs with
      | .inl eqHit =>
        have ⟨_, hInEmpty, _⟩ := emptyCov s hsMem ⟨.inl ltLo⟩ ⟨.inr eqHi⟩ (fun hQ =>
          (f.eval_congr hQ hQs (NamedEquivalent.refl _)).trans eqHit)
        exact False.elim (by cases hInEmpty)
      | .inr (.inl ltT) =>
        match strictOrOfRatEvalStrict f rReal s.real hQPos hQs
            (.inl (ltT.replaceSecond hHit.symm).2.val) with
        | .inl h => exact Or.inl ⟨h⟩
        | .inr h => exact Or.inr ⟨h⟩
      | .inr (.inr gtT) =>
        match strictOrOfRatEvalStrict f rReal s.real hQPos hQs
            (.inr (gtT.replaceFirst hHit.symm).2.val) with
        | .inl h => exact Or.inl ⟨h⟩
        | .inr h => exact Or.inr ⟨h⟩
    | .inr (.inl ltHi) =>
      let hQs := pos.strictZeroLt s.real (.inl ltLo) (.inl ltHi)
      match compareRatEval f s.owner s.real tOwner tReal hQs with
      | .inl eqHit =>
        have ⟨_, hInEmpty, _⟩ := emptyCov s hsMem ⟨.inl ltLo⟩ ⟨.inl ltHi⟩ (fun hQ =>
          (f.eval_congr hQ hQs (NamedEquivalent.refl _)).trans eqHit)
        exact False.elim (by cases hInEmpty)
      | .inr (.inl ltT) =>
        match strictOrOfRatEvalStrict f rReal s.real hQPos hQs
            (.inl (ltT.replaceSecond hHit.symm).2.val) with
        | .inl h => exact Or.inl ⟨h⟩
        | .inr h => exact Or.inr ⟨h⟩
      | .inr (.inr gtT) =>
        match strictOrOfRatEvalStrict f rReal s.real hQPos hQs
            (.inr (gtT.replaceFirst hHit.symm).2.val) with
        | .inl h => exact Or.inl ⟨h⟩
        | .inr h => exact Or.inr ⟨h⟩

/-- Certified single-step backward pullback of `inner ⊆ target` across `source` under a
pole-clear rational map `f`. -/
structure RationalPullbackStep (f : Map) (source target : OwnedInterval)
    (pos : PositiveOn f.den source.left source.right)
    (inner : IntervalWithin target.left target.right) : Type 2 where
  /-- Constructed pullback subinterval `K ⊆ source`. -/
  interval : IntervalWithin source.left source.right
  /-- Denominator positivity at the left endpoint `interval.left`. -/
  leftDenPos : Strict (Coherence.exact 0) (polyEval f.den interval.left)
  /-- Denominator positivity at the right endpoint `interval.right`. -/
  rightDenPos : Strict (Coherence.exact 0) (polyEval f.den interval.right)
  /-- Endpoint image equations mapping `interval.{left, right}` onto `inner.{left, right}` (or swapped). -/
  endpointImages :
    (NamedEquivalent (f.eval interval.left leftDenPos).name inner.left.name ×
     NamedEquivalent (f.eval interval.right rightDenPos).name inner.right.name) ⊕
    (NamedEquivalent (f.eval interval.left leftDenPos).name inner.right.name ×
     NamedEquivalent (f.eval interval.right rightDenPos).name inner.left.name)
  /-- Pointwise image containment: every `pt ∈ interval` maps into `inner`. -/
  imageIn : (pt : IntervalWithin.Point interval) →
    let hQ := pos.strictZeroLt pt.real pt.outer.lowerBound pt.outer.upperBound
    Weak inner.left (f.eval pt.channel hQ) × Weak (f.eval pt.channel hQ) inner.right

constructive_injectivity RationalPullbackStep

/-- Construct a single-step total backward pullback for a pole-clear rational map `f` via
`TotalRealBank.isolateTotal` and `FirstChange.firstChange`. -/
def rationalPullbackStep (f : Map) (source target : OwnedInterval)
    (pos : PositiveOn f.den source.left source.right)
    (cover : RationalCovers f source pos target)
    (inner : IntervalWithin target.left target.right)
    (request : Option Rational := none) :
    RationalPullbackStep f source target pos inner := by
  let restricted := cover.restrictTarget inner
  let huPos := pos.strictZeroLt source.leftReal (.inr (NamedEquivalent.refl _)) (.inl source.order)
  let hvPos := pos.strictZeroLt source.rightReal (.inl source.order) (.inr (NamedEquivalent.refl _))
  have hDiff : Strict (f.eval source.left huPos) (f.eval source.right hvPos) ⊕
      Strict (f.eval source.right hvPos) (f.eval source.left huPos) :=
    match restricted with
    | .inl ⟨hLo, hHi⟩ => .inl (strict_of_weak_strict hLo (strict_of_strict_weak inner.order hHi))
    | .inr ⟨hLo, hHi⟩ => .inr (strict_of_weak_strict hLo (strict_of_strict_weak inner.order hHi))
  let dL := inner.leftOwner.polynomial.coeffs.length
  let dR := inner.rightOwner.polynomial.coeffs.length
  have hDegL : inner.leftOwner.polynomial.coeffs.length ≤ dL + 1 := Nat.le_succ _
  have hDegR : inner.rightOwner.polynomial.coeffs.length ≤ dR + 1 := Nat.le_succ _
  have hMLNz : inner.leftOwner.polynomial.isZero = false :=
    Polynomial.Dense.Gaussian.Degree.Global.isZero_false_of_natDegree_pos inner.leftOwner.residual.degreePositive
  have hMRNz : inner.rightOwner.polynomial.isZero = false :=
    Polynomial.Dense.Gaussian.Degree.Global.isZero_false_of_natDegree_pos inner.rightOwner.residual.degreePositive
  have ⟨hHLNz, hHLDegOfRoot⟩ :=
    homogSubst_nonzero_of_imageDiff f inner.leftOwner.polynomial hMLNz dL hDegL
      source.leftReal source.rightReal source.order pos hDiff
  have ⟨hHRNz, hHRDegOfRoot⟩ :=
    homogSubst_nonzero_of_imageDiff f inner.rightOwner.polynomial hMRNz dR hDegR
      source.leftReal source.rightReal source.order pos hDiff
  let ⟨span, loIn, hiIn⟩ := enclosingSpan source.leftReal source.rightReal
  let bankLow := isolateTotal _ hHLNz span request 2000
  let bankHigh := isolateTotal _ hHRNz span request 2000
  let ⟨lowHits, ⟨lowLabs⟩, ⟨lowCov⟩⟩ :=
    filterRatTargetSites f source pos (low := inner.left) (high := inner.right)
      false inner.leftOwner inner.leftReal bankLow.sites
  let ⟨highHits, ⟨highLabs⟩, ⟨highCov⟩⟩ :=
    filterRatTargetSites f source pos (low := inner.left) (high := inner.right)
      true inner.rightOwner inner.rightReal bankHigh.sites
  match lowHits, lowLabs, lowCov with
  | [], _, lowCovEmpty =>
    have bracket :=
      match restricted with
      | .inl ⟨lo, hi⟩ => Sum.inl (lo, weakTrans (.inl inner.order) hi)
      | .inr ⟨lo, hi⟩ => Sum.inr (weakTrans (.inl inner.order) hi, lo)
    exact False.elim (refuteEmptyRatHits f source pos loIn hiIn (low := inner.left) (high := inner.right)
      false inner.leftOwner inner.leftReal dL hDegL hHLDegOfRoot bankLow lowCovEmpty bracket)
  | lowHead :: lowTail, lowLabs, lowCov =>
  match highHits, highLabs, highCov with
  | [], _, highCovEmpty =>
    have bracket :=
      match restricted with
      | .inl ⟨lo, hi⟩ => Sum.inl (weakTrans lo (.inl inner.order), hi)
      | .inr ⟨lo, hi⟩ => Sum.inr (hi, weakTrans lo (.inl inner.order))
    exact False.elim (refuteEmptyRatHits f source pos loIn hiIn (low := inner.left) (high := inner.right)
      true inner.rightOwner inner.rightReal dR hDegR hHRDegOfRoot bankHigh highCovEmpty bracket)
  | highHead :: highTail, highLabs, highCov =>
  let lowHits := lowHead :: lowTail
  let highHits := highHead :: highTail
  have lowHeadMem : lowHead ∈ lowHits := List.Mem.head _
  have highHeadMem : highHead ∈ highHits := List.Mem.head _
  let ch : RatHitSite f source pos inner.left inner.right → CoherentNamed := fun h => h.channel
  let own : (h : RatHitSite f source pos inner.left inner.right) → Sidecar (ch h) := fun h => h.owner
  let rl : (h : RatHitSite f source pos inner.left inner.right) →
      NamedEquivalent (ch h).name (ch h).conj.name := fun h => h.real
  let hitWeak : RatHitSite f source pos inner.left inner.right →
      RatHitSite f source pos inner.left inner.right → Prop :=
    fun a b => Nonempty (Weak a.channel b.channel)
  have hitBefore : ∀ a b (ev : Sidecar.RealOrderSort.Evidence ch own rl a b),
      Sidecar.RealOrderSort.choose ch own rl a b ev = true → hitWeak a b := by
    intro a b ev hSel
    cases hOrd : ev.order with
    | inl eq => exact ⟨.inr eq⟩
    | inr dir =>
      cases dir with
      | inl lt => exact ⟨.inl lt⟩
      | inr _ =>
        unfold Sidecar.RealOrderSort.choose at hSel; rw [hOrd] at hSel; cases hSel
  have hitAfter : ∀ a b (ev : Sidecar.RealOrderSort.Evidence ch own rl a b),
      Sidecar.RealOrderSort.choose ch own rl a b ev = false → hitWeak b a := by
    intro a b ev hSel
    cases hOrd : ev.order with
    | inl _ => unfold Sidecar.RealOrderSort.choose at hSel; rw [hOrd] at hSel; cases hSel
    | inr dir =>
      cases dir with
      | inl _ => unfold Sidecar.RealOrderSort.choose at hSel; rw [hOrd] at hSel; cases hSel
      | inr lt => exact ⟨.inl lt⟩
  have hitTrans : ∀ {a b c}, hitWeak a b → hitWeak b c → hitWeak a c :=
    fun ⟨h1⟩ ⟨h2⟩ => ⟨weakTrans h1 h2⟩
  let allHits := lowHits ++ highHits
  let sorted := Data.List.Sort.Insertion.sort
    (Sidecar.RealOrderSort.compare ch own rl) (Sidecar.RealOrderSort.choose ch own rl)
    hitWeak hitBefore hitAfter (fun h1 h2 => hitTrans h1 h2) allHits
  have lowHeadSorted : lowHead ∈ sorted.values :=
    (Data.List.Sort.Insertion.Sorted.mem_iff _ _ _ sorted lowHead).mp
      (Data.List.Membership.mem_append.mpr (Or.inl lowHeadMem))
  have highHeadSorted : highHead ∈ sorted.values :=
    (Data.List.Sort.Insertion.Sorted.mem_iff _ _ _ sorted highHead).mp
      (Data.List.Membership.mem_append.mpr (Or.inr highHeadMem))
  let selected := Data.List.Adjacent.firstChange (fun h => h.label) sorted.values
    lowHead highHead lowHeadSorted highHeadSorted (lowLabs lowHead lowHeadMem) (highLabs highHead highHeadMem)
  let u := selected.left
  let v := selected.right
  have hOrdSplit : List.Pairwise hitWeak (selected.before ++ u :: v :: selected.after) := by
    have h := sorted.ordered; rw [selected.split] at h; exact h
  have hPairwiseAdj : ∀ {Alpha : Type _} {R : Alpha → Alpha → Prop} (xs : List Alpha) {a b : Alpha} {ys : List Alpha},
      List.Pairwise R (xs ++ a :: b :: ys) → R a b := by
    intro Alpha R xs a b ys hPw
    induction xs with
    | nil =>
      cases hPw with
      | cons hHead _ => exact hHead b (List.Mem.head _)
    | cons _ tl ih =>
      cases hPw with
      | cons _ hTail => exact ih hTail
  have hPairwiseOut : ∀ {Alpha : Type _} {R : Alpha → Alpha → Prop} (xs : List Alpha) {a b : Alpha} {ys : List Alpha},
      List.Pairwise R (xs ++ a :: b :: ys) →
      ∀ h, h ∈ xs ++ a :: b :: ys → (R h a ∨ h = a) ∨ (R b h ∨ h = b) := by
    intro Alpha R xs a b ys hPw h hMem
    induction xs with
    | nil =>
      cases hPw with
      | cons hHead hTail =>
        cases hMem with
        | head => exact Or.inl (Or.inr rfl)
        | tail _ hMem' =>
          cases hTail with
          | cons hHeadB _ =>
            cases hMem' with
            | head => exact Or.inr (Or.inr rfl)
            | tail _ hInYs => exact Or.inr (Or.inl (hHeadB h hInYs))
    | cons x tl ih =>
      cases hPw with
      | cons hHead hTail =>
        cases hMem with
        | head =>
          exact Or.inl (Or.inl (hHead a (Data.List.Membership.mem_append.mpr (Or.inr (List.Mem.head _)))))
        | tail _ hMem' => exact ih hTail hMem'
  -- Prove `u.channel < v.channel` via `Sidecar.compareOrder`!
  have uLtV : Strict u.channel v.channel := by
    have hWeakUV : Nonempty (Weak u.channel v.channel) :=
      hPairwiseAdj selected.before hOrdSplit
    match (Sidecar.compareOrder u.owner v.owner u.real v.real).order with
    | .inr (.inl lt) => exact lt
    | .inr (.inr gt) =>
      exact False.elim (by
        obtain ⟨wUV⟩ := hWeakUV
        exact weak_not_strict_rev wUV gt)
    | .inl eqUV =>
      -- `f(u) ≃ f(v)` contradicts `u.label ≠ v.label` and `inner.left < inner.right`!
      have hImgEq := f.eval_congr u.denPos v.denPos eqUV
      cases huL : u.label with
      | false =>
        cases hvL : v.label with
        | false => exact False.elim (selected.different (huL.trans hvL.symm))
        | true =>
          have h1 : NamedEquivalent (f.eval u.channel u.denPos).name inner.left.name := by
            have h := u.imageEq; rw [huL] at h; exact h
          have h2 : NamedEquivalent (f.eval v.channel v.denPos).name inner.right.name := by
            have h := v.imageEq; rw [hvL] at h; exact h
          exact False.elim (strict_not_equiv inner.order (h1.symm.trans (hImgEq.trans h2)))
      | true =>
        cases hvL : v.label with
        | true => exact False.elim (selected.different (huL.trans hvL.symm))
        | false =>
          have h1 : NamedEquivalent (f.eval u.channel u.denPos).name inner.right.name := by
            have h := u.imageEq; rw [huL] at h; exact h
          have h2 : NamedEquivalent (f.eval v.channel v.denPos).name inner.left.name := by
            have h := v.imageEq; rw [hvL] at h; exact h
          exact False.elim (strict_not_equiv inner.order (h2.symm.trans (hImgEq.symm.trans h1)))
  let iv : IntervalWithin source.left source.right :=
    ⟨u.channel, v.channel, u.owner, v.owner, u.real, v.real, uLtV, u.lowerInside, v.upperInside⟩
  let epImgs :
      (NamedEquivalent (f.eval iv.left u.denPos).name inner.left.name ×
       NamedEquivalent (f.eval iv.right v.denPos).name inner.right.name) ⊕
      (NamedEquivalent (f.eval iv.left u.denPos).name inner.right.name ×
       NamedEquivalent (f.eval iv.right v.denPos).name inner.left.name) := by
    cases huL : u.label with
    | false =>
      cases hvL : v.label with
      | false => exact False.elim (selected.different (huL.trans hvL.symm))
      | true =>
        have h1 : NamedEquivalent (f.eval iv.left u.denPos).name inner.left.name := by
          have h := u.imageEq; rw [huL] at h; exact h
        have h2 : NamedEquivalent (f.eval iv.right v.denPos).name inner.right.name := by
          have h := v.imageEq; rw [hvL] at h; exact h
        exact .inl ⟨h1, h2⟩
    | true =>
      cases hvL : v.label with
      | true => exact False.elim (selected.different (huL.trans hvL.symm))
      | false =>
        have h1 : NamedEquivalent (f.eval iv.left u.denPos).name inner.right.name := by
          have h := u.imageEq; rw [huL] at h; exact h
        have h2 : NamedEquivalent (f.eval iv.right v.denPos).name inner.left.name := by
          have h := v.imageEq; rw [hvL] at h; exact h
        exact .inr ⟨h1, h2⟩
  -- Key helper: no hit `h ∈ allHits` can lie strictly between `u` and `v`!
  have noHitStrictlyBetween : ∀ {r : CoherentNamed},
      Strict u.channel r → Strict r v.channel →
      ∀ h ∈ allHits, Nonempty (Strict r h.channel) ∨ Nonempty (Strict h.channel r) := by
    intro r huR hrV h hMem
    have hInSorted : h ∈ selected.before ++ u :: v :: selected.after := by
      have hS := (Data.List.Sort.Insertion.Sorted.mem_iff _ _ _ sorted h).mp hMem
      rwa [selected.split] at hS
    cases hPairwiseOut selected.before hOrdSplit h hInSorted with
    | inl hL =>
      cases hL with
      | inl hLeU =>
        obtain ⟨wHU⟩ := hLeU
        exact Or.inr ⟨strict_of_weak_strict wHU huR⟩
      | inr hEqU =>
        rw [hEqU]
        exact Or.inr ⟨huR⟩
    | inr hR =>
      cases hR with
      | inl hVLe =>
        obtain ⟨wVH⟩ := hVLe
        exact Or.inl ⟨strict_of_strict_weak hrV wVH⟩
      | inr hEqV =>
        rw [hEqV]
        exact Or.inl ⟨hrV⟩
  -- Pointwise image containment `inner.left ≤ f(pt.channel) ≤ inner.right`!
  have hImageIn : (pt : IntervalWithin.Point iv) →
      let hQ := pos.strictZeroLt pt.real pt.outer.lowerBound pt.outer.upperBound
      Weak inner.left (f.eval pt.channel hQ) × Weak (f.eval pt.channel hQ) inner.right := fun pt => by
    let hQ := pos.strictZeroLt pt.real pt.outer.lowerBound pt.outer.upperBound
    have hLoBound : Weak inner.left (f.eval pt.channel hQ) := by
      match compareRatEval f pt.owner pt.real inner.leftOwner inner.leftReal hQ with
      | .inl hEq => exact .inr hEq.symm
      | .inr (.inr hGt) => exact .inl hGt
      | .inr (.inl hLt) =>
        -- `f(pt) < inner.left`, while one of `u, v` maps to `inner.right > inner.left`!
        -- Construct an interior root `r ∈ (u, v)` with `f(r) ≃ inner.left` via `rationalPreimageOfSignChange`!
        exact False.elim (by
          let ⟨r, rReal, huR, hrV, hQr, hHit⟩ :
              Σ (r : CoherentNamed),
                NamedEquivalent r.name r.conj.name ×
                Strict u.channel r × Strict r v.channel ×
                (hQr : Strict (Coherence.exact 0) (polyEval f.den r)) ×
                NamedEquivalent (f.eval r hQr).name inner.left.name := by
            cases epImgs with
            | inl p =>
              -- `f(v) ≃ inner.right > inner.left`, so `pt < v` and `f(pt) < inner.left < f(v)`!
              have ptLtV : Strict pt.channel v.channel := by
                cases pt.upper with
                | inl lt => exact lt
                | inr eq =>
                  have hF := (f.eval_congr hQ v.denPos eq).trans p.2
                  exact False.elim (strict_not_equiv (hLt.trans inner.order) hF)
              let posPV := pos.restrict pt.outer.lowerBound v.upperInside
              have hFptLt : Strict
                  (f.eval pt.channel (posPV.strictZeroLt pt.real (.inr (NamedEquivalent.refl _)) (.inl ptLtV)))
                  inner.left := (hLt.replaceFirst (f.eval_congr hQ _ (NamedEquivalent.refl _))).2.val
              have hFvGt : Strict inner.left
                  (f.eval v.channel (posPV.strictZeroLt v.real (.inl ptLtV) (.inr (NamedEquivalent.refl _)))) :=
                (inner.order.replaceSecond (p.2.symm.trans (f.eval_congr v.denPos _ (NamedEquivalent.refl _)))).2.val
              let res := rationalPreimageOfSignChange f pt.real v.real inner.leftOwner inner.leftReal
                ptLtV posPV (.inl ⟨hFptLt, hFvGt⟩)
              exact ⟨res.root, res.rootReal, strict_of_weak_strict pt.lower res.leftStrict, res.rightStrict,
                res.denPos, res.imageEq⟩
            | inr p =>
              -- `f(u) ≃ inner.right > inner.left`, so `u < pt` and `f(u) > inner.left > f(pt)`!
              have uLtPt : Strict u.channel pt.channel := by
                cases pt.lower with
                | inl lt => exact lt
                | inr eq =>
                  have hF := (f.eval_congr hQ u.denPos eq.symm).trans p.1
                  exact False.elim (strict_not_equiv (hLt.trans inner.order) hF)
              let posUP := pos.restrict u.lowerInside pt.outer.upperBound
              have hFuGt : Strict inner.left
                  (f.eval u.channel (posUP.strictZeroLt u.real (.inr (NamedEquivalent.refl _)) (.inl uLtPt))) :=
                (inner.order.replaceSecond (p.1.symm.trans (f.eval_congr u.denPos _ (NamedEquivalent.refl _)))).2.val
              have hFptLt : Strict
                  (f.eval pt.channel (posUP.strictZeroLt pt.real (.inl uLtPt) (.inr (NamedEquivalent.refl _))))
                  inner.left := (hLt.replaceFirst (f.eval_congr hQ _ (NamedEquivalent.refl _))).2.val
              let res := rationalPreimageOfSignChange f u.real pt.real inner.leftOwner inner.leftReal
                uLtPt posUP (.inr ⟨hFuGt, hFptLt⟩)
              exact ⟨res.root, res.rootReal, res.leftStrict, strict_of_strict_weak res.rightStrict pt.upper,
                res.denPos, res.imageEq⟩
          refine refuteSeparatedRatRoot f source pos loIn hiIn inner.leftOwner dL hDegL hHLDegOfRoot bankLow
            rReal (weakTrans u.lowerInside (.inl huR)) (weakTrans (.inl hrV) v.upperInside) hQr hHit ?_
          intro s hsMem
          match (Sidecar.compareOrder source.leftOwner s.owner source.leftReal s.real).order with
          | .inr (.inr gtLo) => exact Or.inr ⟨strict_of_strict_weak gtLo (weakTrans u.lowerInside (.inl huR))⟩
          | .inl eqLo =>
            match (Sidecar.compareOrder s.owner source.rightOwner s.real source.rightReal).order with
            | .inr (.inr gtHi) => exact Or.inl ⟨strict_of_weak_strict (weakTrans (.inl hrV) v.upperInside) gtHi⟩
            | .inl eqHi =>
              let hQs := pos.strictZeroLt s.real (.inr eqLo) (.inr eqHi)
              match compareRatEval f s.owner s.real inner.leftOwner inner.leftReal hQs with
              | .inl eqHit =>
                obtain ⟨h, hMem, hCh⟩ := lowCov s hsMem ⟨.inr eqLo⟩ ⟨.inr eqHi⟩ (fun hQ' =>
                  (f.eval_congr hQ' hQs (NamedEquivalent.refl _)).trans eqHit)
                have hSep := noHitStrictlyBetween huR hrV h (Data.List.Membership.mem_append.mpr (Or.inl hMem))
                rwa [hCh] at hSep
              | .inr (.inl ltT) =>
                match strictOrOfRatEvalStrict f rReal s.real hQr hQs (.inl (ltT.replaceSecond hHit.symm).2.val) with
                | .inl h => exact Or.inl ⟨h⟩ | .inr h => exact Or.inr ⟨h⟩
              | .inr (.inr gtT) =>
                match strictOrOfRatEvalStrict f rReal s.real hQr hQs (.inr (gtT.replaceFirst hHit.symm).2.val) with
                | .inl h => exact Or.inl ⟨h⟩ | .inr h => exact Or.inr ⟨h⟩
            | .inr (.inl ltHi) =>
              let hQs := pos.strictZeroLt s.real (.inr eqLo) (.inl ltHi)
              match compareRatEval f s.owner s.real inner.leftOwner inner.leftReal hQs with
              | .inl eqHit =>
                obtain ⟨h, hMem, hCh⟩ := lowCov s hsMem ⟨.inr eqLo⟩ ⟨.inl ltHi⟩ (fun hQ' =>
                  (f.eval_congr hQ' hQs (NamedEquivalent.refl _)).trans eqHit)
                have hSep := noHitStrictlyBetween huR hrV h (Data.List.Membership.mem_append.mpr (Or.inl hMem))
                rwa [hCh] at hSep
              | .inr (.inl ltT) =>
                match strictOrOfRatEvalStrict f rReal s.real hQr hQs (.inl (ltT.replaceSecond hHit.symm).2.val) with
                | .inl h => exact Or.inl ⟨h⟩ | .inr h => exact Or.inr ⟨h⟩
              | .inr (.inr gtT) =>
                match strictOrOfRatEvalStrict f rReal s.real hQr hQs (.inr (gtT.replaceFirst hHit.symm).2.val) with
                | .inl h => exact Or.inl ⟨h⟩ | .inr h => exact Or.inr ⟨h⟩
          | .inr (.inl ltLo) =>
            match (Sidecar.compareOrder s.owner source.rightOwner s.real source.rightReal).order with
            | .inr (.inr gtHi) => exact Or.inl ⟨strict_of_weak_strict (weakTrans (.inl hrV) v.upperInside) gtHi⟩
            | .inl eqHi =>
              let hQs := pos.strictZeroLt s.real (.inl ltLo) (.inr eqHi)
              match compareRatEval f s.owner s.real inner.leftOwner inner.leftReal hQs with
              | .inl eqHit =>
                obtain ⟨h, hMem, hCh⟩ := lowCov s hsMem ⟨.inl ltLo⟩ ⟨.inr eqHi⟩ (fun hQ' =>
                  (f.eval_congr hQ' hQs (NamedEquivalent.refl _)).trans eqHit)
                have hSep := noHitStrictlyBetween huR hrV h (Data.List.Membership.mem_append.mpr (Or.inl hMem))
                rwa [hCh] at hSep
              | .inr (.inl ltT) =>
                match strictOrOfRatEvalStrict f rReal s.real hQr hQs (.inl (ltT.replaceSecond hHit.symm).2.val) with
                | .inl h => exact Or.inl ⟨h⟩ | .inr h => exact Or.inr ⟨h⟩
              | .inr (.inr gtT) =>
                match strictOrOfRatEvalStrict f rReal s.real hQr hQs (.inr (gtT.replaceFirst hHit.symm).2.val) with
                | .inl h => exact Or.inl ⟨h⟩ | .inr h => exact Or.inr ⟨h⟩
            | .inr (.inl ltHi) =>
              let hQs := pos.strictZeroLt s.real (.inl ltLo) (.inl ltHi)
              match compareRatEval f s.owner s.real inner.leftOwner inner.leftReal hQs with
              | .inl eqHit =>
                obtain ⟨h, hMem, hCh⟩ := lowCov s hsMem ⟨.inl ltLo⟩ ⟨.inl ltHi⟩ (fun hQ' =>
                  (f.eval_congr hQ' hQs (NamedEquivalent.refl _)).trans eqHit)
                have hSep := noHitStrictlyBetween huR hrV h (Data.List.Membership.mem_append.mpr (Or.inl hMem))
                rwa [hCh] at hSep
              | .inr (.inl ltT) =>
                match strictOrOfRatEvalStrict f rReal s.real hQr hQs (.inl (ltT.replaceSecond hHit.symm).2.val) with
                | .inl h => exact Or.inl ⟨h⟩ | .inr h => exact Or.inr ⟨h⟩
              | .inr (.inr gtT) =>
                match strictOrOfRatEvalStrict f rReal s.real hQr hQs (.inr (gtT.replaceFirst hHit.symm).2.val) with
                | .inl h => exact Or.inl ⟨h⟩ | .inr h => exact Or.inr ⟨h⟩)
    have hHiBound : Weak (f.eval pt.channel hQ) inner.right := by
      match compareRatEval f pt.owner pt.real inner.rightOwner inner.rightReal hQ with
      | .inl hEq => exact .inr hEq
      | .inr (.inl hLt) => exact .inl hLt
      | .inr (.inr hGt) =>
        exact False.elim (by
          let ⟨r, rReal, huR, hrV, hQr, hHit⟩ :
              Σ (r : CoherentNamed),
                NamedEquivalent r.name r.conj.name ×
                Strict u.channel r × Strict r v.channel ×
                (hQr : Strict (Coherence.exact 0) (polyEval f.den r)) ×
                NamedEquivalent (f.eval r hQr).name inner.right.name := by
            cases epImgs with
            | inl p =>
              -- `f(u) ≃ inner.left < inner.right < f(pt)`, so `u < pt`!
              have uLtPt : Strict u.channel pt.channel := by
                cases pt.lower with
                | inl lt => exact lt
                | inr eq =>
                  have hF := (f.eval_congr hQ u.denPos eq.symm).trans p.1
                  exact False.elim (strict_not_equiv (inner.order.trans hGt) hF.symm)
              let posUP := pos.restrict u.lowerInside pt.outer.upperBound
              have hFuLt : Strict
                  (f.eval u.channel (posUP.strictZeroLt u.real (.inr (NamedEquivalent.refl _)) (.inl uLtPt)))
                  inner.right :=
                (inner.order.replaceFirst (p.1.symm.trans (f.eval_congr u.denPos _ (NamedEquivalent.refl _)))).2.val
              have hFptGt : Strict inner.right
                  (f.eval pt.channel (posUP.strictZeroLt pt.real (.inl uLtPt) (.inr (NamedEquivalent.refl _)))) :=
                (hGt.replaceSecond (f.eval_congr hQ _ (NamedEquivalent.refl _))).2.val
              let res := rationalPreimageOfSignChange f u.real pt.real inner.rightOwner inner.rightReal
                uLtPt posUP (.inl ⟨hFuLt, hFptGt⟩)
              exact ⟨res.root, res.rootReal, res.leftStrict, strict_of_strict_weak res.rightStrict pt.upper,
                res.denPos, res.imageEq⟩
            | inr p =>
              -- `f(v) ≃ inner.left < inner.right < f(pt)`, so `pt < v`!
              have ptLtV : Strict pt.channel v.channel := by
                cases pt.upper with
                | inl lt => exact lt
                | inr eq =>
                  have hF := (f.eval_congr hQ v.denPos eq).trans p.2
                  exact False.elim (strict_not_equiv (inner.order.trans hGt) hF.symm)
              let posPV := pos.restrict pt.outer.lowerBound v.upperInside
              have hFptGt : Strict inner.right
                  (f.eval pt.channel (posPV.strictZeroLt pt.real (.inr (NamedEquivalent.refl _)) (.inl ptLtV))) :=
                (hGt.replaceSecond (f.eval_congr hQ _ (NamedEquivalent.refl _))).2.val
              have hFvLt : Strict
                  (f.eval v.channel (posPV.strictZeroLt v.real (.inl ptLtV) (.inr (NamedEquivalent.refl _))))
                  inner.right :=
                (inner.order.replaceFirst (p.2.symm.trans (f.eval_congr v.denPos _ (NamedEquivalent.refl _)))).2.val
              let res := rationalPreimageOfSignChange f pt.real v.real inner.rightOwner inner.rightReal
                ptLtV posPV (.inr ⟨hFptGt, hFvLt⟩)
              exact ⟨res.root, res.rootReal, strict_of_weak_strict pt.lower res.leftStrict, res.rightStrict,
                res.denPos, res.imageEq⟩
          refine refuteSeparatedRatRoot f source pos loIn hiIn inner.rightOwner dR hDegR hHRDegOfRoot bankHigh
            rReal (weakTrans u.lowerInside (.inl huR)) (weakTrans (.inl hrV) v.upperInside) hQr hHit ?_
          intro s hsMem
          match (Sidecar.compareOrder source.leftOwner s.owner source.leftReal s.real).order with
          | .inr (.inr gtLo) => exact Or.inr ⟨strict_of_strict_weak gtLo (weakTrans u.lowerInside (.inl huR))⟩
          | .inl eqLo =>
            match (Sidecar.compareOrder s.owner source.rightOwner s.real source.rightReal).order with
            | .inr (.inr gtHi) => exact Or.inl ⟨strict_of_weak_strict (weakTrans (.inl hrV) v.upperInside) gtHi⟩
            | .inl eqHi =>
              let hQs := pos.strictZeroLt s.real (.inr eqLo) (.inr eqHi)
              match compareRatEval f s.owner s.real inner.rightOwner inner.rightReal hQs with
              | .inl eqHit =>
                obtain ⟨h, hMem, hCh⟩ := highCov s hsMem ⟨.inr eqLo⟩ ⟨.inr eqHi⟩ (fun hQ' =>
                  (f.eval_congr hQ' hQs (NamedEquivalent.refl _)).trans eqHit)
                have hSep := noHitStrictlyBetween huR hrV h (Data.List.Membership.mem_append.mpr (Or.inr hMem))
                rwa [hCh] at hSep
              | .inr (.inl ltT) =>
                match strictOrOfRatEvalStrict f rReal s.real hQr hQs (.inl (ltT.replaceSecond hHit.symm).2.val) with
                | .inl h => exact Or.inl ⟨h⟩ | .inr h => exact Or.inr ⟨h⟩
              | .inr (.inr gtT) =>
                match strictOrOfRatEvalStrict f rReal s.real hQr hQs (.inr (gtT.replaceFirst hHit.symm).2.val) with
                | .inl h => exact Or.inl ⟨h⟩ | .inr h => exact Or.inr ⟨h⟩
            | .inr (.inl ltHi) =>
              let hQs := pos.strictZeroLt s.real (.inr eqLo) (.inl ltHi)
              match compareRatEval f s.owner s.real inner.rightOwner inner.rightReal hQs with
              | .inl eqHit =>
                obtain ⟨h, hMem, hCh⟩ := highCov s hsMem ⟨.inr eqLo⟩ ⟨.inl ltHi⟩ (fun hQ' =>
                  (f.eval_congr hQ' hQs (NamedEquivalent.refl _)).trans eqHit)
                have hSep := noHitStrictlyBetween huR hrV h (Data.List.Membership.mem_append.mpr (Or.inr hMem))
                rwa [hCh] at hSep
              | .inr (.inl ltT) =>
                match strictOrOfRatEvalStrict f rReal s.real hQr hQs (.inl (ltT.replaceSecond hHit.symm).2.val) with
                | .inl h => exact Or.inl ⟨h⟩ | .inr h => exact Or.inr ⟨h⟩
              | .inr (.inr gtT) =>
                match strictOrOfRatEvalStrict f rReal s.real hQr hQs (.inr (gtT.replaceFirst hHit.symm).2.val) with
                | .inl h => exact Or.inl ⟨h⟩ | .inr h => exact Or.inr ⟨h⟩
          | .inr (.inl ltLo) =>
            match (Sidecar.compareOrder s.owner source.rightOwner s.real source.rightReal).order with
            | .inr (.inr gtHi) => exact Or.inl ⟨strict_of_weak_strict (weakTrans (.inl hrV) v.upperInside) gtHi⟩
            | .inl eqHi =>
              let hQs := pos.strictZeroLt s.real (.inl ltLo) (.inr eqHi)
              match compareRatEval f s.owner s.real inner.rightOwner inner.rightReal hQs with
              | .inl eqHit =>
                obtain ⟨h, hMem, hCh⟩ := highCov s hsMem ⟨.inl ltLo⟩ ⟨.inr eqHi⟩ (fun hQ' =>
                  (f.eval_congr hQ' hQs (NamedEquivalent.refl _)).trans eqHit)
                have hSep := noHitStrictlyBetween huR hrV h (Data.List.Membership.mem_append.mpr (Or.inr hMem))
                rwa [hCh] at hSep
              | .inr (.inl ltT) =>
                match strictOrOfRatEvalStrict f rReal s.real hQr hQs (.inl (ltT.replaceSecond hHit.symm).2.val) with
                | .inl h => exact Or.inl ⟨h⟩ | .inr h => exact Or.inr ⟨h⟩
              | .inr (.inr gtT) =>
                match strictOrOfRatEvalStrict f rReal s.real hQr hQs (.inr (gtT.replaceFirst hHit.symm).2.val) with
                | .inl h => exact Or.inl ⟨h⟩ | .inr h => exact Or.inr ⟨h⟩
            | .inr (.inl ltHi) =>
              let hQs := pos.strictZeroLt s.real (.inl ltLo) (.inl ltHi)
              match compareRatEval f s.owner s.real inner.rightOwner inner.rightReal hQs with
              | .inl eqHit =>
                obtain ⟨h, hMem, hCh⟩ := highCov s hsMem ⟨.inl ltLo⟩ ⟨.inl ltHi⟩ (fun hQ' =>
                  (f.eval_congr hQ' hQs (NamedEquivalent.refl _)).trans eqHit)
                have hSep := noHitStrictlyBetween huR hrV h (Data.List.Membership.mem_append.mpr (Or.inr hMem))
                rwa [hCh] at hSep
              | .inr (.inl ltT) =>
                match strictOrOfRatEvalStrict f rReal s.real hQr hQs (.inl (ltT.replaceSecond hHit.symm).2.val) with
                | .inl h => exact Or.inl ⟨h⟩ | .inr h => exact Or.inr ⟨h⟩
              | .inr (.inr gtT) =>
                match strictOrOfRatEvalStrict f rReal s.real hQr hQs (.inr (gtT.replaceFirst hHit.symm).2.val) with
                | .inl h => exact Or.inl ⟨h⟩ | .inr h => exact Or.inr ⟨h⟩)
    exact ⟨hLoBound, hHiBound⟩
  exact ⟨iv, u.denPos, v.denPos, epImgs, hImageIn⟩

end Purelib.Dynamics.Interval.RationalMap
end
