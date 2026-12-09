module

public import Purelib.RootIsolation.Roots.CCL.Terminal.RealBracket

public import Purelib.Dynamics.Interval.AlgebraicCoeff.IVT
public import Purelib.Dynamics.Interval.EndpointCover
import Purelib.RootIsolation.Real.TotalBank
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
import Purelib.Approximation.Gaussian.Provenance.Algebraic.RealOrderSort
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.List.Adjacent.FirstChange
import Purelib.Data.List.Membership
import Purelib.Data.List.Sort.Insertion
import Purelib.Data.Rat.Fraction
import Purelib.Polynomial.Approximation.CoherentEvaluation
import Purelib.Polynomial.Dense.Gaussian.Degree
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Dynamics.Interval.RationalMap.IVT

/-!
# Total backward pullbacks for quadratic-field polynomials

Pulls any owned subinterval `inner ⊆ target` backward across a covering interval
`source` under a polynomial `F ∈ ℚ(√d)[X]` using `TotalRealBank.isolateTotal` on the
Galois-norm annihilators `QuadPoly.gaussNormPoly` and `FirstChange.firstChange`,
retaining algebraic endpoint `Sidecar`s and pointwise image containment `F([u, v]) ⊆ inner`.
-/

public section
namespace Purelib.Dynamics.Interval.AlgebraicCoeff

open Purelib.Data
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Approximation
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
open Purelib.Dynamics.Interval.EndpointCover (Weak OwnedInterval IntervalWithin)
open Purelib.Dynamics.Interval.RationalMap (weakTrans strict_not_equiv weak_not_strict_rev
  strict_of_weak_strict strict_of_strict_weak strict_replace_both enclosingSpan residualOfZero)
open Purelib.RootIsolation.Real (TotalRealBank TotalRealSite isolateTotal)

/-- Endpoint covering relation `F(source) ⊇ target` for a polynomial `F ∈ ℚ(√d)[X]`. -/
abbrev QuadCovers (spec : QuadSpec) (F : QuadPoly) (source target : OwnedInterval) : Type :=
  (Weak (F.evalCoherent spec.sqrtD source.left) target.left ×
   Weak target.right (F.evalCoherent spec.sqrtD source.right)) ⊕
  (Weak (F.evalCoherent spec.sqrtD source.right) target.left ×
   Weak target.right (F.evalCoherent spec.sqrtD source.left))

/-- Restrict a `QuadCovers` witness to any subinterval `inner ⊆ target`. -/
def QuadCovers.restrictTarget {spec : QuadSpec} {F : QuadPoly} {source target : OwnedInterval}
    (cover : QuadCovers spec F source target)
    (inner : IntervalWithin target.left target.right) :
    (Weak (F.evalCoherent spec.sqrtD source.left) inner.left ×
     Weak inner.right (F.evalCoherent spec.sqrtD source.right)) ⊕
    (Weak (F.evalCoherent spec.sqrtD source.right) inner.left ×
     Weak inner.right (F.evalCoherent spec.sqrtD source.left)) :=
  match cover with
  | .inl ⟨hLo, hHi⟩ => .inl ⟨weakTrans hLo inner.lowerInside, weakTrans inner.upperInside hHi⟩
  | .inr ⟨hLo, hHi⟩ => .inr ⟨weakTrans hLo inner.lowerInside, weakTrans inner.upperInside hHi⟩

/-- A filtered preimage site inside `source` hitting either `low` (`label = false`)
or `high` (`label = true`). -/
private structure QuadHitSite (spec : QuadSpec) (F : QuadPoly) (source : OwnedInterval)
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
  /-- Exact hit equation `F(channel) ≃ low` or `F(channel) ≃ high`. -/
  imageEq : NamedEquivalent (F.evalCoherent spec.sqrtD channel).name (if label then high else low).name

constructive_injectivity QuadHitSite

/-- Filter sites of a `TotalRealBank` to those inside `source` hitting `target`. -/
private def filterQuadTargetSites (spec : QuadSpec) (F : QuadPoly) (source : OwnedInterval)
    {low high : CoherentNamed} (label : Bool)
    (targetOwner : Sidecar (if label then high else low))
    (targetReal : NamedEquivalent (if label then high else low).name (if label then high else low).conj.name)
    {H : CoefficientPolynomial} :
    (sites : List (TotalRealSite H)) →
    Σ (hits : List (QuadHitSite spec F source low high)),
      PLift (∀ h ∈ hits, h.label = label) ×
      PLift (∀ s ∈ sites,
        Nonempty (Weak source.left s.channel) →
        Nonempty (Weak s.channel source.right) →
        NamedEquivalent (F.evalCoherent spec.sqrtD s.channel).name (if label then high else low).name →
        ∃ h ∈ hits, h.channel = s.channel)
  | [] => ⟨[], ⟨fun _ hm => by cases hm⟩, ⟨fun _ hm => by cases hm⟩⟩
  | s :: rest =>
    let ⟨tailHits, ⟨tailLabs⟩, ⟨tailCov⟩⟩ :=
      filterQuadTargetSites spec F source label targetOwner targetReal rest
    let checkHit (wLo : Weak source.left s.channel) (wHi : Weak s.channel source.right) :=
      match (Sidecar.compareOrder (F.evalSidecar spec.sqrtDOwner s.owner) targetOwner
          (F.evalCoherent_real spec s.real) targetReal).order with
      | .inl hitEq =>
        let hit : QuadHitSite spec F source low high :=
          ⟨s.channel, s.owner, s.real, wLo, wHi, label, hitEq⟩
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
          | head => exact False.elim (strict_not_equiv hLt hEq)
          | tail _ hmT => exact tailCov s' hmT hInLo hInHi hEq⟩⟩
      | .inr (.inr hGt) =>
        ⟨tailHits, ⟨tailLabs⟩, ⟨fun s' hm hInLo hInHi hEq => by
          cases hm with
          | head => exact False.elim (strict_not_equiv hGt hEq.symm)
          | tail _ hmT => exact tailCov s' hmT hInLo hInHi hEq⟩⟩
    match (Sidecar.compareOrder source.leftOwner s.owner source.leftReal s.real).order with
    | .inr (.inr gtLo) =>
      ⟨tailHits, ⟨tailLabs⟩, ⟨fun s' hm hInLo hInHi hEq => by
        cases hm with
        | head =>
          obtain ⟨wLo⟩ := hInLo
          exact False.elim (weak_not_strict_rev wLo gtLo)
        | tail _ hmT => exact tailCov s' hmT hInLo hInHi hEq⟩⟩
    | .inl eqLo =>
      match (Sidecar.compareOrder s.owner source.rightOwner s.real source.rightReal).order with
      | .inr (.inr gtHi) =>
        ⟨tailHits, ⟨tailLabs⟩, ⟨fun s' hm hInLo hInHi hEq => by
          cases hm with
          | head =>
            obtain ⟨wHi⟩ := hInHi
            exact False.elim (weak_not_strict_rev wHi gtHi)
          | tail _ hmT => exact tailCov s' hmT hInLo hInHi hEq⟩⟩
      | .inl eqHi => checkHit (.inr eqLo) (.inr eqHi)
      | .inr (.inl ltHi) => checkHit (.inr eqLo) (.inl ltHi)
    | .inr (.inl ltLo) =>
      match (Sidecar.compareOrder s.owner source.rightOwner s.real source.rightReal).order with
      | .inr (.inr gtHi) =>
        ⟨tailHits, ⟨tailLabs⟩, ⟨fun s' hm hInLo hInHi hEq => by
          cases hm with
          | head =>
            obtain ⟨wHi⟩ := hInHi
            exact False.elim (weak_not_strict_rev wHi gtHi)
          | tail _ hmT => exact tailCov s' hmT hInLo hInHi hEq⟩⟩
      | .inl eqHi => checkHit (.inl ltLo) (.inr eqHi)
      | .inr (.inl ltHi) => checkHit (.inl ltLo) (.inl ltHi)

/-- From `F(r) ≃ t` and `tOwner : Sidecar t`, prove `(gaussNormPoly spec.d tOwner.polynomial F)(r) ≃ 0`. -/
def gaussNormPoly_vanishes_of_hit (spec : QuadSpec) (F : QuadPoly) {r t : CoherentNamed}
    (tOwner : Sidecar t)
    (hHit : NamedEquivalent (F.evalCoherent spec.sqrtD r).name t.name) :
    NamedEquivalent
      (Horner.polynomialEval (QuadPoly.gaussNormPoly spec.d tOwner.polynomial F) r).name
      (Coherence.exact 0).name := by
  have hNorm := (QuadPoly.eval_gaussNormPoly spec tOwner.polynomial F r).2
  have hMR : NamedEquivalent (Horner.polynomialEval tOwner.polynomial (F.evalCoherent spec.sqrtD r)).name
      (Coherence.exact 0).name := by
    let st := GeometricApproximation.ofNamed t.name
    have h1 := CoherentEvaluation.evaluate_agrees tOwner.polynomial (F.evalCoherent spec.sqrtD r) st
      (hHit.trans (CoherentEvaluation.named_agrees t))
    have h2 := CoherentEvaluation.evaluate_agrees tOwner.polynomial t st (CoherentEvaluation.named_agrees t)
    exact (h1.trans h2.symm).trans tOwner.equation
  let A := (QuadPoly.gaussSubstPair spec.d tOwner.polynomial F).1
  let B := (QuadPoly.gaussSubstPair spec.d tOwner.polynomial F).2
  let conjTerm := (Horner.polynomialEval A r).sub (spec.sqrtD.mul (Horner.polynomialEval B r))
  have hZeroMul : NamedEquivalent ((Coherence.exact 0).mul conjTerm).name (Coherence.exact 0).name := by
    let sc := GeometricApproximation.ofNamed conjTerm.name
    have hAg := CoherentEvaluation.mul_agrees (Coherence.exact 0) conjTerm
      (GeometricApproximation.exact 0) sc (CoherentEvaluation.exact_agrees 0) (CoherentEvaluation.named_agrees conjTerm)
    have hS : ∀ k, ((GeometricApproximation.exact 0).mul sc).sample k =
        (GeometricApproximation.exact 0).sample k := fun k => by
      rw [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample, zero_mul]
    exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
      (CoherentEvaluation.exact_agrees 0).symm)
  exact hNorm.trans ((coherentMul_respects _ _ conjTerm conjTerm hMR (NamedEquivalent.refl _)).trans hZeroMul)

/-- Read a quadratic-field preimage bracket against the Gaussian norm of the original target annihilator.

At a singleton the preimage equation certifies the terminal point directly, including for a constant polynomial. -/
def QuadPreimageResult.readBracket {spec : QuadSpec} {F : QuadPoly} {u v t : CoherentNamed}
    (output : Data.CCL.Name.RealBracket.Realization (QuadPreimageResult spec F u v t) QuadPreimageResult.root)
    (owner : Sidecar t) (k : Nat) :
    RootIsolation.Roots.CCL.Terminal.BracketReading (QuadPoly.gaussNormPoly spec.d owner.polynomial F)
      output.bracket k :=
  RootIsolation.Roots.CCL.Terminal.readRealization output
    (gaussNormPoly_vanishes_of_hit spec F owner output.result.imageEq) k

/-- Exclude an operationally real `r ∈ [source.left, source.right]` with `F(r) ≃ t` from being
strictly separated from every site of `bank`. -/
private theorem refuteSeparatedQuadRoot (spec : QuadSpec) (F : QuadPoly) (source : OwnedInterval)
    {span : Bounds}
    (loIn : Strict (Coherence.exact (realPoint span.lower)) source.left)
    (hiIn : Strict source.right (Coherence.exact (realPoint span.upper)))
    {t : CoherentNamed} (tOwner : Sidecar t)
    (hDegPosOfRoot : ∀ {r : CoherentNamed},
      NamedEquivalent (Horner.polynomialEval (QuadPoly.gaussNormPoly spec.d tOwner.polynomial F) r).name
        (Coherence.exact 0).name →
      0 < (QuadPoly.gaussNormPoly spec.d tOwner.polynomial F).natDegree)
    (bank : TotalRealBank (QuadPoly.gaussNormPoly spec.d tOwner.polynomial F) span)
    {r : CoherentNamed} (rReal : NamedEquivalent r.name r.conj.name)
    (hLo : Weak source.left r) (hHi : Weak r source.right)
    (hHit : NamedEquivalent (F.evalCoherent spec.sqrtD r).name t.name)
    (sep : ∀ s ∈ bank.sites, Nonempty (Strict r s.channel) ∨ Nonempty (Strict s.channel r)) :
    False := by
  have hZero := gaussNormPoly_vanishes_of_hit spec F tOwner hHit
  let res := residualOfZero _ (hDegPosOfRoot hZero) hZero
  exact bank.noRootAway rReal res (strict_of_strict_weak loIn hLo) (strict_of_weak_strict hHi hiIn) sep

/-- Rule out an empty hit list when `F(source.left)` and `F(source.right)` bracket `target`. -/
private theorem refuteEmptyQuadHits (spec : QuadSpec) (F : QuadPoly) (source : OwnedInterval)
    {span : Bounds}
    (loIn : Strict (Coherence.exact (realPoint span.lower)) source.left)
    (hiIn : Strict source.right (Coherence.exact (realPoint span.upper)))
    {low high : CoherentNamed} (label : Bool)
    (tOwner : Sidecar (if label then high else low))
    (tReal : NamedEquivalent (if label then high else low).name (if label then high else low).conj.name)
    (hDegPosOfRoot : ∀ {r : CoherentNamed},
      NamedEquivalent (Horner.polynomialEval (QuadPoly.gaussNormPoly spec.d tOwner.polynomial F) r).name
        (Coherence.exact 0).name →
      0 < (QuadPoly.gaussNormPoly spec.d tOwner.polynomial F).natDegree)
    (bank : TotalRealBank (QuadPoly.gaussNormPoly spec.d tOwner.polynomial F) span)
    (emptyCov : ∀ s ∈ bank.sites,
      Nonempty (Weak source.left s.channel) →
      Nonempty (Weak s.channel source.right) →
      NamedEquivalent (F.evalCoherent spec.sqrtD s.channel).name (if label then high else low).name →
      ∃ h ∈ ([] : List (QuadHitSite spec F source low high)), h.channel = s.channel)
    (bracket :
      (Weak (F.evalCoherent spec.sqrtD source.left) (if label then high else low) ×
       Weak (if label then high else low) (F.evalCoherent spec.sqrtD source.right)) ⊕
      (Weak (if label then high else low) (F.evalCoherent spec.sqrtD source.left) ×
       Weak (F.evalCoherent spec.sqrtD source.right) (if label then high else low))) :
    False := by
  let t := if label then high else low
  let ⟨r, rReal, hLo, hHi, hHit⟩ :
      Σ (r : CoherentNamed),
        NamedEquivalent r.name r.conj.name × Weak source.left r × Weak r source.right ×
        NamedEquivalent (F.evalCoherent spec.sqrtD r).name t.name := by
    match bracket with
    | .inl ⟨.inr eqL, _⟩ =>
      exact ⟨source.left, source.leftReal, .inr (NamedEquivalent.refl _), .inl source.order, eqL⟩
    | .inl ⟨_, .inr eqR⟩ =>
      exact ⟨source.right, source.rightReal, .inl source.order, .inr (NamedEquivalent.refl _), eqR.symm⟩
    | .inl ⟨.inl ltL, .inl ltR⟩ =>
      let res := quadPreimageOfSignChange spec F source.leftReal source.rightReal tOwner tReal
        source.order (.inl ⟨ltL, ltR⟩)
      exact ⟨res.root, res.rootReal, .inl res.leftStrict, .inl res.rightStrict, res.imageEq⟩
    | .inr ⟨.inr eqL, _⟩ =>
      exact ⟨source.left, source.leftReal, .inr (NamedEquivalent.refl _), .inl source.order, eqL.symm⟩
    | .inr ⟨_, .inr eqR⟩ =>
      exact ⟨source.right, source.rightReal, .inl source.order, .inr (NamedEquivalent.refl _), eqR⟩
    | .inr ⟨.inl gtL, .inl gtR⟩ =>
      let res := quadPreimageOfSignChange spec F source.leftReal source.rightReal tOwner tReal
        source.order (.inr ⟨gtL, gtR⟩)
      exact ⟨res.root, res.rootReal, .inl res.leftStrict, .inl res.rightStrict, res.imageEq⟩
  refine refuteSeparatedQuadRoot spec F source loIn hiIn tOwner hDegPosOfRoot bank rReal hLo hHi hHit ?_
  intro s hsMem
  let sepIfInside (wLo : Weak source.left s.channel) (wHi : Weak s.channel source.right) :
      Nonempty (Strict r s.channel) ∨ Nonempty (Strict s.channel r) :=
    match (Sidecar.compareOrder (F.evalSidecar spec.sqrtDOwner s.owner) tOwner
        (F.evalCoherent_real spec s.real) tReal).order with
    | .inl eqHit =>
      let ⟨_, hInEmpty, _⟩ := emptyCov s hsMem ⟨wLo⟩ ⟨wHi⟩ eqHit
      False.elim (by cases hInEmpty)
    | .inr (.inl ltT) =>
      match strictOrOfQuadEvalStrict spec F rReal s.real (.inl (ltT.replaceSecond hHit.symm).2.val) with
      | .inl h => Or.inl ⟨h⟩ | .inr h => Or.inr ⟨h⟩
    | .inr (.inr gtT) =>
      match strictOrOfQuadEvalStrict spec F rReal s.real (.inr (gtT.replaceFirst hHit.symm).2.val) with
      | .inl h => Or.inl ⟨h⟩ | .inr h => Or.inr ⟨h⟩
  match (Sidecar.compareOrder source.leftOwner s.owner source.leftReal s.real).order with
  | .inr (.inr gtLo) => exact Or.inr ⟨strict_of_strict_weak gtLo hLo⟩
  | .inl eqLo =>
    match (Sidecar.compareOrder s.owner source.rightOwner s.real source.rightReal).order with
    | .inr (.inr gtHi) => exact Or.inl ⟨strict_of_weak_strict hHi gtHi⟩
    | .inl eqHi => exact sepIfInside (.inr eqLo) (.inr eqHi)
    | .inr (.inl ltHi) => exact sepIfInside (.inr eqLo) (.inl ltHi)
  | .inr (.inl ltLo) =>
    match (Sidecar.compareOrder s.owner source.rightOwner s.real source.rightReal).order with
    | .inr (.inr gtHi) => exact Or.inl ⟨strict_of_weak_strict hHi gtHi⟩
    | .inl eqHi => exact sepIfInside (.inl ltLo) (.inr eqHi)
    | .inr (.inl ltHi) => exact sepIfInside (.inl ltLo) (.inl ltHi)

/-- Certified single-step backward pullback of `inner ⊆ target` across `source` under `F ∈ ℚ(√d)[X]`. -/
structure QuadPullbackStep (spec : QuadSpec) (F : QuadPoly) (source target : OwnedInterval)
    (inner : IntervalWithin target.left target.right) : Type 2 where
  /-- Constructed pullback subinterval `K ⊆ source`. -/
  interval : IntervalWithin source.left source.right
  /-- Endpoint image equations mapping `interval.{left, right}` onto `inner.{left, right}` (or swapped). -/
  endpointImages :
    (NamedEquivalent (F.evalCoherent spec.sqrtD interval.left).name inner.left.name ×
     NamedEquivalent (F.evalCoherent spec.sqrtD interval.right).name inner.right.name) ⊕
    (NamedEquivalent (F.evalCoherent spec.sqrtD interval.left).name inner.right.name ×
     NamedEquivalent (F.evalCoherent spec.sqrtD interval.right).name inner.left.name)
  /-- Pointwise image containment: every `pt ∈ interval` maps into `inner`. -/
  imageIn : (pt : IntervalWithin.Point interval) →
    Weak inner.left (F.evalCoherent spec.sqrtD pt.channel) ×
    Weak (F.evalCoherent spec.sqrtD pt.channel) inner.right

constructive_injectivity QuadPullbackStep

/-- Construct a single-step total backward pullback for `F ∈ ℚ(√d)[X]` via
`TotalRealBank.isolateTotal` and `FirstChange.firstChange`. -/
def quadPullbackStep (spec : QuadSpec) (F : QuadPoly) (source target : OwnedInterval)
    (cover : QuadCovers spec F source target)
    (inner : IntervalWithin target.left target.right)
    (request : Option Rational := none) :
    QuadPullbackStep spec F source target inner := by
  let restricted := cover.restrictTarget inner
  have hDiff :
      Strict (F.evalCoherent spec.sqrtD source.left) (F.evalCoherent spec.sqrtD source.right) ⊕
      Strict (F.evalCoherent spec.sqrtD source.right) (F.evalCoherent spec.sqrtD source.left) :=
    match restricted with
    | .inl ⟨hLo, hHi⟩ => .inl (strict_of_weak_strict hLo (strict_of_strict_weak inner.order hHi))
    | .inr ⟨hLo, hHi⟩ => .inr (strict_of_weak_strict hLo (strict_of_strict_weak inner.order hHi))
  have hMLNz : inner.leftOwner.polynomial.isZero = false :=
    Polynomial.Dense.Gaussian.Degree.Global.isZero_false_of_natDegree_pos inner.leftOwner.residual.degreePositive
  have hMRNz : inner.rightOwner.polynomial.isZero = false :=
    Polynomial.Dense.Gaussian.Degree.Global.isZero_false_of_natDegree_pos inner.rightOwner.residual.degreePositive
  have ⟨hHLNz, hHLDegOfRoot⟩ :=
    gaussNormPoly_nonzero_of_imageDiff spec F inner.leftOwner.polynomial hMLNz
      source.leftReal source.rightReal source.order hDiff
  have ⟨hHRNz, hHRDegOfRoot⟩ :=
    gaussNormPoly_nonzero_of_imageDiff spec F inner.rightOwner.polynomial hMRNz
      source.leftReal source.rightReal source.order hDiff
  let ⟨span, loIn, hiIn⟩ := enclosingSpan source.leftReal source.rightReal
  let bankLow := isolateTotal _ hHLNz span request 2000
  let bankHigh := isolateTotal _ hHRNz span request 2000
  let ⟨lowHits, ⟨lowLabs⟩, ⟨lowCov⟩⟩ :=
    filterQuadTargetSites spec F source (low := inner.left) (high := inner.right)
      false inner.leftOwner inner.leftReal bankLow.sites
  let ⟨highHits, ⟨highLabs⟩, ⟨highCov⟩⟩ :=
    filterQuadTargetSites spec F source (low := inner.left) (high := inner.right)
      true inner.rightOwner inner.rightReal bankHigh.sites
  match lowHits, lowLabs, lowCov with
  | [], _, lowCovEmpty =>
    have bracket :=
      match restricted with
      | .inl ⟨lo, hi⟩ => Sum.inl (lo, weakTrans (.inl inner.order) hi)
      | .inr ⟨lo, hi⟩ => Sum.inr (weakTrans (.inl inner.order) hi, lo)
    exact False.elim (refuteEmptyQuadHits spec F source loIn hiIn (low := inner.left) (high := inner.right)
      false inner.leftOwner inner.leftReal hHLDegOfRoot bankLow lowCovEmpty bracket)
  | lowHead :: lowTail, lowLabs, lowCov =>
  match highHits, highLabs, highCov with
  | [], _, highCovEmpty =>
    have bracket :=
      match restricted with
      | .inl ⟨lo, hi⟩ => Sum.inl (weakTrans lo (.inl inner.order), hi)
      | .inr ⟨lo, hi⟩ => Sum.inr (hi, weakTrans lo (.inl inner.order))
    exact False.elim (refuteEmptyQuadHits spec F source loIn hiIn (low := inner.left) (high := inner.right)
      true inner.rightOwner inner.rightReal hHRDegOfRoot bankHigh highCovEmpty bracket)
  | highHead :: highTail, highLabs, highCov =>
  let lowHits := lowHead :: lowTail
  let highHits := highHead :: highTail
  have lowHeadMem : lowHead ∈ lowHits := List.Mem.head _
  have highHeadMem : highHead ∈ highHits := List.Mem.head _
  let ch : QuadHitSite spec F source inner.left inner.right → CoherentNamed := fun h => h.channel
  let own : (h : QuadHitSite spec F source inner.left inner.right) → Sidecar (ch h) := fun h => h.owner
  let rl : (h : QuadHitSite spec F source inner.left inner.right) →
      NamedEquivalent (ch h).name (ch h).conj.name := fun h => h.real
  let hitWeak : QuadHitSite spec F source inner.left inner.right →
      QuadHitSite spec F source inner.left inner.right → Prop :=
    fun a b => Nonempty (Weak a.channel b.channel)
  have hitBefore : ∀ a b (ev : Sidecar.RealOrderSort.Evidence ch own rl a b),
      Sidecar.RealOrderSort.choose ch own rl a b ev = true → hitWeak a b := by
    intro a b ev hSel
    cases hOrd : ev.order with
    | inl eq => exact ⟨.inr eq⟩
    | inr dir =>
      cases dir with
      | inl lt => exact ⟨.inl lt⟩
      | inr _ => unfold Sidecar.RealOrderSort.choose at hSel; rw [hOrd] at hSel; cases hSel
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
    | nil => cases hPw with | cons hHead _ => exact hHead b (List.Mem.head _)
    | cons _ tl ih => cases hPw with | cons _ hTail => exact ih hTail
  have hPairwiseOut : ∀ {Alpha : Type _} {R : Alpha → Alpha → Prop} (xs : List Alpha) {a b : Alpha} {ys : List Alpha},
      List.Pairwise R (xs ++ a :: b :: ys) →
      ∀ h, h ∈ xs ++ a :: b :: ys → (R h a ∨ h = a) ∨ (R b h ∨ h = b) := by
    intro Alpha R xs a b ys hPw h hMem
    induction xs with
    | nil =>
      cases hPw with
      | cons _ hTail =>
        cases hMem with
        | head => exact Or.inl (Or.inr rfl)
        | tail _ hMem' =>
          cases hTail with
          | cons hHeadB _ =>
            cases hMem' with
            | head => exact Or.inr (Or.inr rfl)
            | tail _ hInYs => exact Or.inr (Or.inl (hHeadB h hInYs))
    | cons _ _ ih =>
      cases hPw with
      | cons hHead hTail =>
        cases hMem with
        | head =>
          exact Or.inl (Or.inl (hHead a (Data.List.Membership.mem_append.mpr (Or.inr (List.Mem.head _)))))
        | tail _ hMem' => exact ih hTail hMem'
  have uLtV : Strict u.channel v.channel := by
    have hWeakUV : Nonempty (Weak u.channel v.channel) := hPairwiseAdj selected.before hOrdSplit
    match (Sidecar.compareOrder u.owner v.owner u.real v.real).order with
    | .inr (.inl lt) => exact lt
    | .inr (.inr gt) =>
      exact False.elim (by obtain ⟨wUV⟩ := hWeakUV; exact weak_not_strict_rev wUV gt)
    | .inl eqUV =>
      have hImgEq := F.evalCoherent_congr spec eqUV
      cases huL : u.label with
      | false =>
        cases hvL : v.label with
        | false => exact False.elim (selected.different (huL.trans hvL.symm))
        | true =>
          have h1 : NamedEquivalent (F.evalCoherent spec.sqrtD u.channel).name inner.left.name := by
            have h := u.imageEq; rw [huL] at h; exact h
          have h2 : NamedEquivalent (F.evalCoherent spec.sqrtD v.channel).name inner.right.name := by
            have h := v.imageEq; rw [hvL] at h; exact h
          exact False.elim (strict_not_equiv inner.order (h1.symm.trans (hImgEq.trans h2)))
      | true =>
        cases hvL : v.label with
        | true => exact False.elim (selected.different (huL.trans hvL.symm))
        | false =>
          have h1 : NamedEquivalent (F.evalCoherent spec.sqrtD u.channel).name inner.right.name := by
            have h := u.imageEq; rw [huL] at h; exact h
          have h2 : NamedEquivalent (F.evalCoherent spec.sqrtD v.channel).name inner.left.name := by
            have h := v.imageEq; rw [hvL] at h; exact h
          exact False.elim (strict_not_equiv inner.order (h2.symm.trans (hImgEq.symm.trans h1)))
  let iv : IntervalWithin source.left source.right :=
    ⟨u.channel, v.channel, u.owner, v.owner, u.real, v.real, uLtV, u.lowerInside, v.upperInside⟩
  let epImgs :
      (NamedEquivalent (F.evalCoherent spec.sqrtD iv.left).name inner.left.name ×
       NamedEquivalent (F.evalCoherent spec.sqrtD iv.right).name inner.right.name) ⊕
      (NamedEquivalent (F.evalCoherent spec.sqrtD iv.left).name inner.right.name ×
       NamedEquivalent (F.evalCoherent spec.sqrtD iv.right).name inner.left.name) := by
    cases huL : u.label with
    | false =>
      cases hvL : v.label with
      | false => exact False.elim (selected.different (huL.trans hvL.symm))
      | true =>
        have h1 : NamedEquivalent (F.evalCoherent spec.sqrtD iv.left).name inner.left.name := by
          have h := u.imageEq; rw [huL] at h; exact h
        have h2 : NamedEquivalent (F.evalCoherent spec.sqrtD iv.right).name inner.right.name := by
          have h := v.imageEq; rw [hvL] at h; exact h
        exact .inl ⟨h1, h2⟩
    | true =>
      cases hvL : v.label with
      | true => exact False.elim (selected.different (huL.trans hvL.symm))
      | false =>
        have h1 : NamedEquivalent (F.evalCoherent spec.sqrtD iv.left).name inner.right.name := by
          have h := u.imageEq; rw [huL] at h; exact h
        have h2 : NamedEquivalent (F.evalCoherent spec.sqrtD iv.right).name inner.left.name := by
          have h := v.imageEq; rw [hvL] at h; exact h
        exact .inr ⟨h1, h2⟩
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
      | inl hLeU => obtain ⟨wHU⟩ := hLeU; exact Or.inr ⟨strict_of_weak_strict wHU huR⟩
      | inr hEqU => rw [hEqU]; exact Or.inr ⟨huR⟩
    | inr hR =>
      cases hR with
      | inl hVLe => obtain ⟨wVH⟩ := hVLe; exact Or.inl ⟨strict_of_strict_weak hrV wVH⟩
      | inr hEqV => rw [hEqV]; exact Or.inl ⟨hrV⟩
  have sepFromBank : ∀ {t : CoherentNamed} (tOwner : Sidecar t)
      (tReal : NamedEquivalent t.name t.conj.name)
      (bank : TotalRealBank (QuadPoly.gaussNormPoly spec.d tOwner.polynomial F) span)
      (cov : ∀ s ∈ bank.sites, Nonempty (Weak source.left s.channel) → Nonempty (Weak s.channel source.right) →
        NamedEquivalent (F.evalCoherent spec.sqrtD s.channel).name t.name →
        ∃ h ∈ allHits, h.channel = s.channel)
      {r : CoherentNamed} (rReal : NamedEquivalent r.name r.conj.name)
      (huR : Strict u.channel r) (hrV : Strict r v.channel)
      (hHit : NamedEquivalent (F.evalCoherent spec.sqrtD r).name t.name),
      ∀ s ∈ bank.sites, Nonempty (Strict r s.channel) ∨ Nonempty (Strict s.channel r) := by
    intro t tOwner tReal bank cov r rReal huR hrV hHit s hsMem
    let sepInside (wLo : Weak source.left s.channel) (wHi : Weak s.channel source.right) :=
      match (Sidecar.compareOrder (F.evalSidecar spec.sqrtDOwner s.owner) tOwner
          (F.evalCoherent_real spec s.real) tReal).order with
      | .inl eqHit =>
        let ⟨h, hMem, hCh⟩ := cov s hsMem ⟨wLo⟩ ⟨wHi⟩ eqHit
        hCh ▸ noHitStrictlyBetween huR hrV h hMem
      | .inr (.inl ltT) =>
        match strictOrOfQuadEvalStrict spec F rReal s.real (.inl (ltT.replaceSecond hHit.symm).2.val) with
        | .inl h => Or.inl ⟨h⟩ | .inr h => Or.inr ⟨h⟩
      | .inr (.inr gtT) =>
        match strictOrOfQuadEvalStrict spec F rReal s.real (.inr (gtT.replaceFirst hHit.symm).2.val) with
        | .inl h => Or.inl ⟨h⟩ | .inr h => Or.inr ⟨h⟩
    match (Sidecar.compareOrder source.leftOwner s.owner source.leftReal s.real).order with
    | .inr (.inr gtLo) => exact Or.inr ⟨strict_of_strict_weak gtLo (weakTrans u.lowerInside (.inl huR))⟩
    | .inl eqLo =>
      match (Sidecar.compareOrder s.owner source.rightOwner s.real source.rightReal).order with
      | .inr (.inr gtHi) => exact Or.inl ⟨strict_of_weak_strict (weakTrans (.inl hrV) v.upperInside) gtHi⟩
      | .inl eqHi => exact sepInside (.inr eqLo) (.inr eqHi)
      | .inr (.inl ltHi) => exact sepInside (.inr eqLo) (.inl ltHi)
    | .inr (.inl ltLo) =>
      match (Sidecar.compareOrder s.owner source.rightOwner s.real source.rightReal).order with
      | .inr (.inr gtHi) => exact Or.inl ⟨strict_of_weak_strict (weakTrans (.inl hrV) v.upperInside) gtHi⟩
      | .inl eqHi => exact sepInside (.inl ltLo) (.inr eqHi)
      | .inr (.inl ltHi) => exact sepInside (.inl ltLo) (.inl ltHi)
  have hImageIn : (pt : IntervalWithin.Point iv) →
      Weak inner.left (F.evalCoherent spec.sqrtD pt.channel) ×
      Weak (F.evalCoherent spec.sqrtD pt.channel) inner.right := fun pt => by
    have hLoBound : Weak inner.left (F.evalCoherent spec.sqrtD pt.channel) := by
      match (Sidecar.compareOrder (F.evalSidecar spec.sqrtDOwner pt.owner) inner.leftOwner
          (F.evalCoherent_real spec pt.real) inner.leftReal).order with
      | .inl hEq => exact .inr hEq.symm
      | .inr (.inr hGt) => exact .inl hGt
      | .inr (.inl hLt) =>
        exact False.elim (by
          let ⟨r, rReal, huR, hrV, hHit⟩ :
              Σ (r : CoherentNamed),
                NamedEquivalent r.name r.conj.name × Strict u.channel r × Strict r v.channel ×
                NamedEquivalent (F.evalCoherent spec.sqrtD r).name inner.left.name := by
            cases epImgs with
            | inl p =>
              have ptLtV : Strict pt.channel v.channel := by
                cases pt.upper with
                | inl lt => exact lt
                | inr eq =>
                  have hF := (F.evalCoherent_congr spec eq).trans p.2
                  exact False.elim (strict_not_equiv (hLt.trans inner.order) hF)
              have hFvGt : Strict inner.left (F.evalCoherent spec.sqrtD v.channel) :=
                (inner.order.replaceSecond p.2.symm).2.val
              let res := quadPreimageOfSignChange spec F pt.real v.real inner.leftOwner inner.leftReal
                ptLtV (.inl ⟨hLt, hFvGt⟩)
              exact ⟨res.root, res.rootReal, strict_of_weak_strict pt.lower res.leftStrict,
                res.rightStrict, res.imageEq⟩
            | inr p =>
              have uLtPt : Strict u.channel pt.channel := by
                cases pt.lower with
                | inl lt => exact lt
                | inr eq =>
                  have hF := (F.evalCoherent_congr spec eq.symm).trans p.1
                  exact False.elim (strict_not_equiv (hLt.trans inner.order) hF)
              have hFuGt : Strict inner.left (F.evalCoherent spec.sqrtD u.channel) :=
                (inner.order.replaceSecond p.1.symm).2.val
              let res := quadPreimageOfSignChange spec F u.real pt.real inner.leftOwner inner.leftReal
                uLtPt (.inr ⟨hFuGt, hLt⟩)
              exact ⟨res.root, res.rootReal, res.leftStrict,
                strict_of_strict_weak res.rightStrict pt.upper, res.imageEq⟩
          exact refuteSeparatedQuadRoot spec F source loIn hiIn inner.leftOwner hHLDegOfRoot bankLow
            rReal (weakTrans u.lowerInside (.inl huR)) (weakTrans (.inl hrV) v.upperInside) hHit
            (sepFromBank inner.leftOwner inner.leftReal bankLow
              (fun s hs h1 h2 h3 =>
                let ⟨h, hMem, hCh⟩ := lowCov s hs h1 h2 h3
                ⟨h, Data.List.Membership.mem_append.mpr (Or.inl hMem), hCh⟩)
              rReal huR hrV hHit))
    have hHiBound : Weak (F.evalCoherent spec.sqrtD pt.channel) inner.right := by
      match (Sidecar.compareOrder (F.evalSidecar spec.sqrtDOwner pt.owner) inner.rightOwner
          (F.evalCoherent_real spec pt.real) inner.rightReal).order with
      | .inl hEq => exact .inr hEq
      | .inr (.inl hLt) => exact .inl hLt
      | .inr (.inr hGt) =>
        exact False.elim (by
          let ⟨r, rReal, huR, hrV, hHit⟩ :
              Σ (r : CoherentNamed),
                NamedEquivalent r.name r.conj.name × Strict u.channel r × Strict r v.channel ×
                NamedEquivalent (F.evalCoherent spec.sqrtD r).name inner.right.name := by
            cases epImgs with
            | inl p =>
              have uLtPt : Strict u.channel pt.channel := by
                cases pt.lower with
                | inl lt => exact lt
                | inr eq =>
                  have hF := (F.evalCoherent_congr spec eq.symm).trans p.1
                  exact False.elim (strict_not_equiv (inner.order.trans hGt) hF.symm)
              have hFuLt : Strict (F.evalCoherent spec.sqrtD u.channel) inner.right :=
                (inner.order.replaceFirst p.1.symm).2.val
              let res := quadPreimageOfSignChange spec F u.real pt.real inner.rightOwner inner.rightReal
                uLtPt (.inl ⟨hFuLt, hGt⟩)
              exact ⟨res.root, res.rootReal, res.leftStrict,
                strict_of_strict_weak res.rightStrict pt.upper, res.imageEq⟩
            | inr p =>
              have ptLtV : Strict pt.channel v.channel := by
                cases pt.upper with
                | inl lt => exact lt
                | inr eq =>
                  have hF := (F.evalCoherent_congr spec eq).trans p.2
                  exact False.elim (strict_not_equiv (inner.order.trans hGt) hF.symm)
              have hFvLt : Strict (F.evalCoherent spec.sqrtD v.channel) inner.right :=
                (inner.order.replaceFirst p.2.symm).2.val
              let res := quadPreimageOfSignChange spec F pt.real v.real inner.rightOwner inner.rightReal
                ptLtV (.inr ⟨hGt, hFvLt⟩)
              exact ⟨res.root, res.rootReal, strict_of_weak_strict pt.lower res.leftStrict,
                res.rightStrict, res.imageEq⟩
          exact refuteSeparatedQuadRoot spec F source loIn hiIn inner.rightOwner hHRDegOfRoot bankHigh
            rReal (weakTrans u.lowerInside (.inl huR)) (weakTrans (.inl hrV) v.upperInside) hHit
            (sepFromBank inner.rightOwner inner.rightReal bankHigh
              (fun s hs h1 h2 h3 =>
                let ⟨h, hMem, hCh⟩ := highCov s hs h1 h2 h3
                ⟨h, Data.List.Membership.mem_append.mpr (Or.inr hMem), hCh⟩)
              rReal huR hrV hHit))
    exact ⟨hLoBound, hHiBound⟩
  exact ⟨iv, epImgs, hImageIn⟩

end Purelib.Dynamics.Interval.AlgebraicCoeff
end
