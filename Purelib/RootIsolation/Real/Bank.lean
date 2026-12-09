module

public import Purelib.Approximation.Gaussian.Provenance.Algebraic
public import Purelib.Data.Rat.Interval.Basic
import Purelib.RootIsolation.Real.SlopeHorner
import Purelib.RootIsolation.Real.WindingTrack
import Purelib.Approximation.Gaussian.Provenance.Algebraic.RealBracket
public import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder
public import Purelib.Polynomial.Approximation.Gaussian.Residual
import Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition.Compute
import Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Context.Cofactor
public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
public import Purelib.Approximation.Gaussian.Name.Coherent.Conjugation
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
import Purelib.Approximation.Gaussian.Name.Coherent.RealProjection
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Approximation.Gaussian.Sequence.Name.Exact
import Purelib.Approximation.Gaussian.Provenance.Rational.Basic
import Purelib.Polynomial.Approximation.CoherentEvaluation
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Dense.Gaussian.Multiplicity.Decomposition
public import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Fast 1D real-axis root isolation bank with exact multiplicities

Decomposes a nonzero Gaussian polynomial into pairwise-coprime squarefree
factors via 1D Euclidean GCD, then isolates all real roots of each real factor
inside a supplied rational interval using slope-Horner bisection and local
edge-GCD winding tracks. Every emitted site retains its exact multiplicity,
algebraic sidecar, operational realness, and unreduced source equation.
-/

public section

namespace Purelib.RootIsolation.Real

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Cast
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_mul normSq_pos)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Context.Basic (PositiveContext positiveContexts)
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Positive (PositiveEntry positiveValue unitValue)
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Basic (SquarefreeCertificate)
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Map.Gaussian (gaussianPolynomial eval_gaussianPolynomial)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Provenance
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Approximation.Gaussian.Provenance.Algebraic.RealBracket (RealRootData realPoly?)
open Purelib.Approximation.Gaussian.Provenance.Rational.Basic (RationalSidecar)
open Purelib.Riemann.RootContinuation
open Purelib.Riemann.RootContinuation.CoherentRoot (CertifiedName)
open Purelib.RootIsolation

set_option genInjectivity false in
/-- One real root site of a polynomial isolated on a rational interval, retaining multiplicity and provenance. -/
structure RealSite (p : CoefficientPolynomial) where
  /-- The admitted coherent numerical channel. -/
  channel : CoherentNamed
  /-- The algebraic sidecar (`rational` for exact roots, `isolated` winding track for irrational roots). -/
  owner : Sidecar channel
  /-- Operational realness of the admitted channel. -/
  real : NamedEquivalent channel.name channel.conj.name
  /-- Exact multiplicity of this root in the unreduced polynomial `p`. -/
  multiplicity : Nat
  /-- Multiplicity is strictly positive. -/
  multiplicityPositive : 0 < multiplicity
  /-- Operational zero certificate for the unreduced polynomial `p`. -/
  equation : NamedEquivalent (Horner.polynomialEval p channel).name (Coherence.exact 0).name
  /-- Optional certified winding-one view for nonlinear isolated sites. -/
  view? : Option (CertifiedName.View channel)
  /-- Optional exact scalar provenance for exact rational sites. -/
  scalar? : Option (RationalSidecar channel)

constructive_injectivity RealSite

set_option genInjectivity false in
/-- A finite list of real root sites isolated for a polynomial `p` on a rational interval. -/
structure RealBank (p : CoefficientPolynomial) where
  /-- The finite list of isolated real root sites. -/
  sites : List (RealSite p)

constructive_injectivity RealBank

namespace RealBank

/-- Dependent site index into a `RealBank`. -/
abbrev SiteIndex {p : CoefficientPolynomial} (bank : RealBank p) : Type :=
  Fin bank.sites.length

/-- Read the real root site at a dependent index. -/
@[expose] def siteAt {p : CoefficientPolynomial} (bank : RealBank p) (idx : SiteIndex bank) : RealSite p :=
  bank.sites.get idx

end RealBank

/-- Operational realness for an exact rational channel `Coherence.exact (realPoint r)`. -/
private def exactRealChannel (r : Rational) :
    NamedEquivalent (Coherence.exact (Gaussian.RationalEmbedding.realPoint r)).name
      (Coherence.exact (Gaussian.RationalEmbedding.realPoint r)).conj.name := by
  have conjEq : (Gaussian.RationalEmbedding.realPoint r).conj = Gaussian.RationalEmbedding.realPoint r := by
    change Canonical.mk r (-0) = Canonical.mk r 0
    have h0 : -(0 : Rational) = 0 := by decide
    rw [h0]
  have step : NamedEquivalent (Coherence.exact (Gaussian.RationalEmbedding.realPoint r)).conj.name
      (Coherence.exact (Gaussian.RationalEmbedding.realPoint r).conj).name :=
    conj_exact (Gaussian.RationalEmbedding.realPoint r)
  rw [conjEq] at step
  exact step.symm

/-- Build an exact rational `RealSite p` when `p.eval (realPoint r) = 0`. -/
private def mkExactSite (p : CoefficientPolynomial) (r : Rational)
    (isRoot : p.eval (Gaussian.RationalEmbedding.realPoint r) = 0)
    (m : Nat) (mPos : 0 < m) : RealSite p :=
  let z := Gaussian.RationalEmbedding.realPoint r
  let ch := Coherence.exact z
  let rat := RationalSidecar.exact z
  let eq : NamedEquivalent (Horner.polynomialEval p ch).name (Coherence.exact 0).name := by
    have h := Horner.polynomialEval_exact p z
    rw [isRoot] at h
    exact h
  { channel := ch
    owner := Sidecar.ofRational rat
    real := exactRealChannel r
    multiplicity := m
    multiplicityPositive := mPos
    equation := eq
    view? := none
    scalar? := some rat }

/-- Build an exact rational `RealSite p` from a factor root `f.eval (realPoint r) = 0` and factorization. -/
private def mkExactSiteOfFactor (p f cofactor : CoefficientPolynomial)
    (fact : ∀ pt, p.eval pt = f.eval pt * cofactor.eval pt)
    (r : Rational) (fRoot : f.eval (Gaussian.RationalEmbedding.realPoint r) = 0)
    (m : Nat) (mPos : 0 < m) : RealSite p :=
  mkExactSite p r (by rw [fact, fRoot]; exact Gaussian.Basic.zero_mul _) m mPos

/-- Attempt a single-step conversion of a rational bracket interval into a `RealSite p`
(either an exact endpoint root or an isolated real winding-one root). -/
private def tryBracketOnce (p f cofactor : CoefficientPolynomial)
    (fRe : CoordinatePolynomial) (polyEq : f = gaussianPolynomial fRe)
    (fact : ∀ pt, p.eval pt = f.eval pt * cofactor.eval pt)
    (degGe2 : 2 ≤ f.natDegree) (sq : SquarefreeCertificate f)
    (m : Nat) (mPos : 0 < m) (sub : Bounds) : Option (RealSite p) :=
  if hLo : fRe.eval sub.lower = 0 then
    have fRoot : f.eval (Gaussian.RationalEmbedding.realPoint sub.lower) = 0 := by
      rw [polyEq]
      change (gaussianPolynomial fRe).eval (CoordinateTaylor.ofCoordinate sub.lower) = 0
      rw [eval_gaussianPolynomial, hLo]
      rfl
    some (mkExactSiteOfFactor p f cofactor fact sub.lower fRoot m mPos)
  else if hHi : fRe.eval sub.upper = 0 then
    have fRoot : f.eval (Gaussian.RationalEmbedding.realPoint sub.upper) = 0 := by
      rw [polyEq]
      change (gaussianPolynomial fRe).eval (CoordinateTaylor.ofCoordinate sub.upper) = 0
      rw [eval_gaussianPolynomial, hHi]
      rfl
    some (mkExactSiteOfFactor p f cofactor fact sub.upper fRoot m mPos)
  else if hLt : sub.lower < sub.upper then
    let yInit := (sub.upper - sub.lower) / 2
    have wPos : 0 < sub.upper - sub.lower := Arithmetic.sub_pos_direct hLt
    have yPos : 0 < yInit := Data.Rat.Fraction.Order.Field.div_pos_direct wPos (by decide)
    match WindingTrack.tryBuildInitial f sub.lower sub.upper hLt yInit yPos 12 with
    | none => none
    | some ⟨box, ⟨_, initial⟩⟩ =>
      let track := WindingTrack.ofInitial fRe degGe2 sq initial
      let sqInput : FTA.Squarefree.Input f := ⟨sq, degGe2⟩
      let root := CoherentRoot.certifiedName track sqInput.degreePositive
      let sidecar := Sidecar.ofRoot (PolynomialRoot.Sidecar.ofIsolated root sqInput.toPositive)
      let view : CertifiedName.View root.value :=
        ⟨f, box, track, root, sqInput.toPositive, NamedEquivalent.refl _, some ⟨rfl⟩⟩
      match RealRootData.ofView? view with
      | none => none
      | some realData =>
        let real : NamedEquivalent root.value.name root.value.conj.name := realData.real
        let bound := Dense.Gaussian.Bounds.Box.denseEvalNormBound cofactor box
        have boundNonneg := (Dense.Gaussian.Bounds.Box.denseHornerNormBounds_nonneg cofactor box).1
        have bounded := fun index =>
          Dense.Gaussian.Bounds.Box.normSq_eval_le_denseEvalNormBound cofactor (root.sample_inside index)
        let eq : NamedEquivalent (Horner.polynomialEval p root.value).name (Coherence.exact 0).name :=
          root.factor_zero p cofactor fact bound boundNonneg bounded
        some
          { channel := root.value
            owner := sidecar
            real := real
            multiplicity := m
            multiplicityPositive := mPos
            equation := eq
            view? := some view
            scalar? := none }
  else none

/-- Convert one sign-change bracket of a real squarefree factor `f` into a `RealSite p`, bisecting away
any endpoint that lands on a root midpoint. -/
private def tryBracketToSite (p f cofactor : CoefficientPolynomial)
    (fRe : CoordinatePolynomial) (polyEq : f = gaussianPolynomial fRe)
    (fact : ∀ pt, p.eval pt = f.eval pt * cofactor.eval pt)
    (degGe2 : 2 ≤ f.natDegree) (sq : SquarefreeCertificate f)
    (m : Nat) (mPos : 0 < m) {g : Rational → Rational} :
    Nat → Data.Rat.Interval.SignBracket.Bracket g → Option (RealSite p)
  | 0, _ => none
  | tries + 1, br =>
    match tryBracketOnce p f cofactor fRe polyEq fact degGe2 sq m mPos br.interval with
    | some site => some site
    | none =>
      if br.interval.lower < br.interval.upper then
        tryBracketToSite p f cofactor fRe polyEq fact degGe2 sq m mPos tries br.bisect
      else none

/-- Convert one isolated `SlopeHorner.RealRootItem` of a real squarefree factor `f` into a `RealSite p`. -/
private def itemToSite (p f cofactor : CoefficientPolynomial)
    (fRe : CoordinatePolynomial) (polyEq : f = gaussianPolynomial fRe)
    (fact : ∀ pt, p.eval pt = f.eval pt * cofactor.eval pt)
    (degGe2 : 2 ≤ f.natDegree) (sq : SquarefreeCertificate f)
    (m : Nat) (mPos : 0 < m) :
    SlopeHorner.RealRootItem fRe → Option (RealSite p)
  | .exact r isRoot =>
    have fRoot : f.eval (Gaussian.RationalEmbedding.realPoint r) = 0 := by
      rw [polyEq]
      change (gaussianPolynomial fRe).eval (CoordinateTaylor.ofCoordinate r) = 0
      rw [eval_gaussianPolynomial, isRoot]
      rfl
    some (mkExactSiteOfFactor p f cofactor fact r fRoot m mPos)
  | .bracket _ _ (.inl br) _ => tryBracketToSite p f cofactor fRe polyEq fact degGe2 sq m mPos 16 br
  | .bracket _ _ (.inr br) _ => tryBracketToSite p f cofactor fRe polyEq fact degGe2 sq m mPos 16 br

/-- Map a list of `SlopeHorner.RealRootItem` values into `RealSite p` entries, returning `none` if any fails. -/
private def mapItems {α β : Type _} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: rest =>
    match f a, mapItems f rest with
    | some b, some bs => some (b :: bs)
    | _, _ => none

/-- Isolate all real roots of one focused multiplicity-basis factor inside `span`. -/
private def isolateContext (p : CoefficientPolynomial)
    (prep : Compute.PositivePreprocessing p)
    (ctx : PositiveContext prep.decomposition.positiveMultiplicityEntries)
    (span : Bounds) (fuel : Nat) : Option (List (RealSite p)) :=
  let f := ctx.focus.part.polynomial
  let m := ctx.focus.multiplicity
  let mPos := ctx.focus.multiplicityPositive
  let cofactor := ctx.singleCofactor prep.decomposition
  have fact : ∀ pt, p.eval pt = f.eval pt * cofactor.eval pt := fun pt => by
    have hNorm : p.eval pt = p.normalize.eval pt := (DensePolynomial.eval_normalize p pt).symm
    have hFac := Dense.Gaussian.Factorization.Identity.eval_factorization
      (ctx.focusFactorization prep.decomposition rfl) pt
    exact hNorm.trans hFac
  match realPoly? f with
  | none => none
  | some ⟨fRe, ⟨polyEq⟩⟩ =>
    if degGe2 : 2 ≤ f.natDegree then
      match SlopeHorner.tryIsolate fRe span fuel with
      | none => none
      | some items =>
        mapItems (itemToSite p f cofactor fRe polyEq fact degGe2 ctx.focus.part.squarefree m mPos) items
    else
      -- Degree 1 linear factor: solve directly from the two normalized coefficients.
      match fRe.normalize.coeffs with
      | [a, b] =>
        if a ≠ 0 then
          let r := -b / a
          if hRoot : fRe.eval r = 0 then
            if span.Contains r then
              have fRoot : f.eval (Gaussian.RationalEmbedding.realPoint r) = 0 := by
                rw [polyEq]
                change (gaussianPolynomial fRe).eval (CoordinateTaylor.ofCoordinate r) = 0
                rw [eval_gaussianPolynomial, hRoot]
                rfl
              some [mkExactSiteOfFactor p f cofactor fact r fRoot m mPos]
            else some []
          else none
        else none
      | _ => none

/-- Isolate all real roots across all multiplicity-basis contexts inside `span`. -/
private def isolateContexts (p : CoefficientPolynomial)
    (prep : Compute.PositivePreprocessing p) (span : Bounds) (fuel : Nat) :
    List (PositiveContext prep.decomposition.positiveMultiplicityEntries) → Option (List (RealSite p))
  | [] => some []
  | ctx :: rest =>
    match isolateContext p prep ctx span fuel, isolateContexts p prep span fuel rest with
    | some here, some tail => some (here ++ tail)
    | _, _ => none

/-- Try isolating all real roots of `p` inside `span` using 1D Euclid + slope-Horner + local winding tracks. -/
def tryIsolate (p : CoefficientPolynomial) (span : Bounds) (fuel : Nat := 2000) :
    Option (RealBank p) :=
  match Compute.preprocess p with
  | .zero _ => none
  | .constant _ _ => some ⟨[]⟩
  | .positive prep =>
    let contexts := positiveContexts prep.decomposition.positiveMultiplicityEntries
    (isolateContexts p prep span fuel contexts).map RealBank.mk

/-- Pure 1D real-interval enclosure of an algebraic `Origin` via sign-bracket bisection (zero `StateCache` calls). -/
def fastIntervalOfOrigin (steps : Nat) :
    {channel : CoherentNamed} → Provenance.Algebraic.Origin channel → Option Bounds
  | channel, .rational _ =>
    let b := channel.name.process.ball channel.name.state
    if b.radiusSq = 0 && b.center.im = 0 then
      some ⟨b.center.re, b.center.re, le_rfl⟩
    else none
  | _, .root sidecar =>
    match sidecar.view? with
    | none => none
    | some view =>
      match RealRootData.ofView? view with
      | none => none
      | some data => some (data.iterateBisect steps).interval
  | _, .powZero _ => some ⟨1, 1, le_rfl⟩
  | _, .neg sub =>
    match fastIntervalOfOrigin steps sub with
    | none => none
    | some b => some ⟨-b.upper, -b.lower, Arithmetic.neg_le_neg_direct b.valid⟩
  | _, .conj sub => fastIntervalOfOrigin steps sub
  | _, .transport sub _ => fastIntervalOfOrigin steps sub
  | _, .arithmetic op lOrig rOrig =>
    match fastIntervalOfOrigin steps lOrig, fastIntervalOfOrigin steps rOrig with
    | some bL, some bR =>
      match op with
      | .add => some (SlopeHorner.ivAdd bL bR)
      | .mul => some (SlopeHorner.ivMul bL bR)
    | _, _ => none
  | _, _ => none

/-- Round `[lo, hi]` outward to multiples of `1 / den` so 1D bisection stays on small-denominator dyadics. -/
def dyadicOuter (lo hi : Rational) (den : Nat := 8) : Option Bounds :=
  if den = 0 then none
  else
    let d : Int := Int.ofNat den
    let loN : Int := Int.ediv (lo.num * d) (Int.ofNat lo.den)
    let hiN : Int := -Int.ediv (-hi.num * d) (Int.ofNat hi.den)
    let loQ : Rational := Data.Rat.Fraction.Cast.fromInt loN / Data.Rat.Fraction.Cast.fromInt d
    let hiQ : Rational := Data.Rat.Fraction.Cast.fromInt hiN / Data.Rat.Fraction.Cast.fromInt d
    if h : loQ ≤ hiQ then some ⟨loQ, hiQ, h⟩ else none

/-- For `rProj := CoherentNamed.ofApproximation (RealProjection.source r).toApproximation`,
every `k ≥ state` has `((RealProjection.source r).sample k)` possible at `state`. -/
private theorem realProj_possible (r : CoherentNamed)
    (state : (CoherentNamed.ofApproximation (RealProjection.source r).toApproximation).name.process.State)
    (k : Nat) (hk : (show Nat from state) ≤ k) :
    (CoherentNamed.ofApproximation (RealProjection.source r).toApproximation).name.process.Possible state
      ((RealProjection.source r).sample k) :=
  ⟨k, hk, rfl⟩

/-- Weak left rational translation helper. -/
private theorem add_le_add_left_rat {a b : Rational} (h : a ≤ b) (c : Rational) :
    c + a ≤ c + b := by
  have h1 := Arithmetic.add_le_add_right_direct h c
  have e1 : a + c = c + a := by ring1
  have e2 : b + c = c + b := by ring1
  rwa [e1, e2] at h1

/-- Extract a finite `(g > 0, N)` from a strict order between `rProj` and an exact rational `q`. -/
private theorem sep_exact_sample {r : CoherentNamed} {q : Rational}
    (sep : Nonempty (RealOrder.Strict (CoherentNamed.ofApproximation (RealProjection.source r).toApproximation)
        (Coherence.exact (Gaussian.RationalEmbedding.realPoint q))) ∨
      Nonempty (RealOrder.Strict (Coherence.exact (Gaussian.RationalEmbedding.realPoint q))
        (CoherentNamed.ofApproximation (RealProjection.source r).toApproximation))) :
    ∃ (g : Rational) (N : Nat), 0 < g ∧ ∀ k, N ≤ k →
      q + g ≤ ((RealProjection.source r).sample k).re ∨
        ((RealProjection.source r).sample k).re + g ≤ q := by
  cases sep with
  | inl hlt =>
    obtain ⟨lt⟩ := hlt
    refine ⟨lt.gap, lt.firstState, lt.positive, fun k hk => Or.inr ?_⟩
    have hP := lt.lower (realProj_possible r lt.firstState k hk) (by change _ = _; rfl)
    change lt.gap ≤ q - ((RealProjection.source r).sample k).re at hP
    have h := add_le_add_left_rat hP ((RealProjection.source r).sample k).re
    have e : ((RealProjection.source r).sample k).re + (q - ((RealProjection.source r).sample k).re) = q := by ring1
    rwa [e] at h
  | inr hgt =>
    obtain ⟨gt⟩ := hgt
    refine ⟨gt.gap, gt.secondState, gt.positive, fun k hk => Or.inl ?_⟩
    have hP := gt.lower (by change _ = _; rfl) (realProj_possible r gt.secondState k hk)
    change gt.gap ≤ ((RealProjection.source r).sample k).re - q at hP
    have h := add_le_add_left_rat hP q
    have e : q + (((RealProjection.source r).sample k).re - q) = ((RealProjection.source r).sample k).re := by ring1
    rwa [e] at h

/-- Two real polynomials with the same Gaussian embedding agree at every rational point. -/
private theorem eval_eq_of_gaussian_eq {f1 f2 : CoordinatePolynomial}
    (hEq : gaussianPolynomial f1 = gaussianPolynomial f2) (x : Rational) :
    f1.eval x = f2.eval x := by
  have hEv := congrArg (fun q : CoefficientPolynomial => q.eval (CoordinateTaylor.ofCoordinate x)) hEq
  rw [eval_gaussianPolynomial, eval_gaussianPolynomial] at hEv
  exact congrArg Canonical.re hEv

/-- Extract an arbitrarily small-residual rational witness inside `sub` separated from `rProj`
whenever `tryBracketOnce` succeeds on `sub`. -/
private theorem tryBracketOnce_away
    (p f cofactor : CoefficientPolynomial) (fRe : CoordinatePolynomial)
    (polyEq : f = gaussianPolynomial fRe)
    (fact : ∀ pt, p.eval pt = f.eval pt * cofactor.eval pt)
    (degGe2 : 2 ≤ f.natDegree) (sq : SquarefreeCertificate f)
    (m : Nat) (mPos : 0 < m) {r : CoherentNamed}
    (sub : Bounds) (site : RealSite p)
    (hEq : tryBracketOnce p f cofactor fRe polyEq fact degGe2 sq m mPos sub = some site)
    (sep : Nonempty (RealOrder.Strict (CoherentNamed.ofApproximation (RealProjection.source r).toApproximation)
        site.channel) ∨
      Nonempty (RealOrder.Strict site.channel
        (CoherentNamed.ofApproximation (RealProjection.source r).toApproximation))) :
    ∃ (g : Rational) (N : Nat), 0 < g ∧ ∀ (eps : Rational), 0 < eps →
      ∃ y : Rational, sub.Contains y ∧ -eps ≤ fRe.eval y ∧ fRe.eval y ≤ eps ∧
        ∀ k, N ≤ k → y + g ≤ ((RealProjection.source r).sample k).re ∨
          ((RealProjection.source r).sample k).re + g ≤ y := by
  dsimp only [tryBracketOnce] at hEq
  split at hEq
  · rename_i hLo
    cases Option.some.inj hEq
    obtain ⟨g, N, gPos, hSep⟩ := sep_exact_sample sep
    refine ⟨g, N, gPos, fun eps epsPos => ⟨sub.lower, ⟨le_rfl, sub.valid⟩, ?_, ?_, hSep⟩⟩
    · rw [hLo]
      have h := Arithmetic.neg_le_neg_direct epsPos.le
      have e0 : -(0 : Rational) = 0 := by decide
      rwa [e0] at h
    · rw [hLo]; exact epsPos.le
  · split at hEq
    · rename_i _ hHi
      cases Option.some.inj hEq
      obtain ⟨g, N, gPos, hSep⟩ := sep_exact_sample sep
      refine ⟨g, N, gPos, fun eps epsPos => ⟨sub.upper, ⟨sub.valid, le_rfl⟩, ?_, ?_, hSep⟩⟩
      · rw [hHi]
        have h := Arithmetic.neg_le_neg_direct epsPos.le
        have e0 : -(0 : Rational) = 0 := by decide
        rwa [e0] at h
      · rw [hHi]; exact epsPos.le
    · split at hEq
      · cases hInit : WindingTrack.tryBuildInitial f sub.lower sub.upper ‹_›
            ((sub.upper - sub.lower) / 2) _ 12 with
        | none => rw [hInit] at hEq; cases hEq
        | some initVal =>
          rw [hInit] at hEq
          rcases initVal with ⟨box, ⟨hBoxX, initial⟩⟩
          dsimp only at hEq
          split at hEq
          · cases hEq
          · rename_i realData hData
            cases Option.some.inj hEq
            have hRefSpan : realData.interval.Refines sub := by
              have hInitBox : (WindingTrack.ofInitial fRe degGe2 sq initial).initial.box = initial.box := by
                rw [WindingTrack.ofInitial_initial]
              have hLoLe : sub.lower ≤
                  (WindingTrack.ofInitial fRe degGe2 sq initial).initial.box.xLower := by
                have h1 : sub.lower ≤ initial.box.xLower :=
                  hBoxX.down.1 ▸ initial.refinesAmbient.1
                exact h1.trans (le_of_eq (congrArg Box.xLower hInitBox).symm)
              have hHiLe : (WindingTrack.ofInitial fRe degGe2 sq initial).initial.box.xUpper ≤
                  sub.upper := by
                have h2 : initial.box.xUpper ≤ sub.upper :=
                  hBoxX.down.2.1 ▸ initial.refinesAmbient.2.1
                exact (le_of_eq (congrArg Box.xUpper hInitBox)).trans h2
              exact ⟨hLoLe.trans realData.refines_lower, realData.refines_upper.trans hHiLe⟩
            have hPolySame : ∀ y, fRe.eval y = realData.realPoly.eval y :=
              eval_eq_of_gaussian_eq (polyEq.symm.trans realData.polyEq)
            cases sep with
            | inl hlt =>
              obtain ⟨lt⟩ := hlt
              let ltB := (lt.replaceSecond realData.equivalentBracket).2.val
              refine ⟨ltB.gap, ltB.firstState, ltB.positive, fun eps epsPos => ?_⟩
              obtain ⟨y, hyIn, hyLo, hyHi, hyPoss⟩ := realData.exists_bracket_sample ltB.secondState epsPos
              refine ⟨y, ⟨hRefSpan.1.trans hyIn.1, hyIn.2.trans hRefSpan.2⟩,
                (hPolySame y).symm ▸ hyLo, (hPolySame y).symm ▸ hyHi, fun k hk => Or.inr ?_⟩
              have hP := ltB.lower (realProj_possible r ltB.firstState k hk) hyPoss
              change ltB.gap ≤ y - ((RealProjection.source r).sample k).re at hP
              have h := add_le_add_left_rat hP
                ((RealProjection.source r).sample k).re
              have e : ((RealProjection.source r).sample k).re +
                  (y - ((RealProjection.source r).sample k).re) = y := by ring1
              rwa [e] at h
            | inr hgt =>
              obtain ⟨gt⟩ := hgt
              let gtB := (gt.replaceFirst realData.equivalentBracket).2.val
              refine ⟨gtB.gap, gtB.secondState, gtB.positive, fun eps epsPos => ?_⟩
              obtain ⟨y, hyIn, hyLo, hyHi, hyPoss⟩ := realData.exists_bracket_sample gtB.firstState epsPos
              refine ⟨y, ⟨hRefSpan.1.trans hyIn.1, hyIn.2.trans hRefSpan.2⟩,
                (hPolySame y).symm ▸ hyLo, (hPolySame y).symm ▸ hyHi, fun k hk => Or.inl ?_⟩
              have hP := gtB.lower hyPoss (realProj_possible r gtB.secondState k hk)
              change gtB.gap ≤ ((RealProjection.source r).sample k).re - y at hP
              have h := add_le_add_left_rat hP y
              have e : y + (((RealProjection.source r).sample k).re - y) =
                  ((RealProjection.source r).sample k).re := by ring1
              rwa [e] at h
      · cases hEq

/-- Every site produced by `tryBracketToSite` on `br` provides an interior sample `y ∈ br.interval`
with arbitrarily small `|fRe.eval y|` separated by a positive gap from late samples of `r`. -/
private theorem tryBracketToSite_away
    (p f cofactor : CoefficientPolynomial) (fRe : CoordinatePolynomial)
    (polyEq : f = gaussianPolynomial fRe)
    (fact : ∀ pt, p.eval pt = f.eval pt * cofactor.eval pt)
    (degGe2 : 2 ≤ f.natDegree) (sq : SquarefreeCertificate f)
    (m : Nat) (mPos : 0 < m) {gFn : Rational → Rational}
    {r : CoherentNamed} :
    ∀ (tries : Nat) (br : Data.Rat.Interval.SignBracket.Bracket gFn) (site : RealSite p),
      tryBracketToSite p f cofactor fRe polyEq fact degGe2 sq m mPos tries br = some site →
      (Nonempty (RealOrder.Strict (CoherentNamed.ofApproximation (RealProjection.source r).toApproximation)
          site.channel) ∨
        Nonempty (RealOrder.Strict site.channel
          (CoherentNamed.ofApproximation (RealProjection.source r).toApproximation))) →
      ∃ (g : Rational) (N : Nat), 0 < g ∧ ∀ (eps : Rational), 0 < eps →
        ∃ y : Rational, br.interval.Contains y ∧ -eps ≤ fRe.eval y ∧ fRe.eval y ≤ eps ∧
          ∀ k, N ≤ k → y + g ≤ ((RealProjection.source r).sample k).re ∨
            ((RealProjection.source r).sample k).re + g ≤ y
  | 0, _, _, hEq, _ => by dsimp only [tryBracketToSite] at hEq; cases hEq
  | tries + 1, br, site, hEq, sep => by
    dsimp only [tryBracketToSite] at hEq
    cases hOnce : tryBracketOnce p f cofactor fRe polyEq fact degGe2 sq m mPos br.interval with
    | some s =>
      rw [hOnce] at hEq
      dsimp only at hEq
      cases Option.some.inj hEq
      exact tryBracketOnce_away p f cofactor fRe polyEq fact degGe2 sq m mPos br.interval site hOnce sep
    | none =>
      rw [hOnce] at hEq
      dsimp only at hEq
      split at hEq
      · obtain ⟨g, N, gPos, hSub⟩ :=
          tryBracketToSite_away p f cofactor fRe polyEq fact degGe2 sq m mPos tries br.bisect site hEq sep
        have hRef := br.bisect_refines
        exact ⟨g, N, gPos, fun eps epsPos =>
          let ⟨y, hy, hLoE, hHiE, hS⟩ := hSub eps epsPos
          ⟨y, ⟨hRef.1.trans hy.1, hy.2.trans hRef.2⟩, hLoE, hHiE, hS⟩⟩
      · cases hEq

/-- Combine `AwayFromItem` across all items mapped by `mapItems (itemToSite ...)`, uniformly for any `0 < g' ≤ g`. -/
private theorem mapItems_away
    (p f cofactor : CoefficientPolynomial) (fRe : CoordinatePolynomial)
    (polyEq : f = gaussianPolynomial fRe)
    (fact : ∀ pt, p.eval pt = f.eval pt * cofactor.eval pt)
    (degGe2 : 2 ≤ f.natDegree) (sq : SquarefreeCertificate f)
    (m : Nat) (mPos : 0 < m) {r : CoherentNamed} :
    ∀ (items : List (SlopeHorner.RealRootItem fRe)) (sites : List (RealSite p)),
      mapItems (itemToSite p f cofactor fRe polyEq fact degGe2 sq m mPos) items = some sites →
      (∀ s ∈ sites,
        Nonempty (RealOrder.Strict (CoherentNamed.ofApproximation (RealProjection.source r).toApproximation)
          s.channel) ∨
        Nonempty (RealOrder.Strict s.channel
          (CoherentNamed.ofApproximation (RealProjection.source r).toApproximation))) →
      ∃ (g : Rational) (N : Nat), 0 < g ∧ ∀ (g' : Rational), 0 < g' → g' ≤ g →
        ∀ k, N ≤ k → ∀ item ∈ items,
          SlopeHorner.AwayFromItem fRe g' ((RealProjection.source r).sample k).re item
  | [], _, _, _ => ⟨1, 0, by decide, fun _ _ _ _ _ _ hm => by cases hm⟩
  | item :: rest, sites, hMap, hSep => by
    dsimp only [mapItems] at hMap
    cases hHead : itemToSite p f cofactor fRe polyEq fact degGe2 sq m mPos item with
    | none => rw [hHead] at hMap; cases hMap
    | some sHead =>
      rw [hHead] at hMap
      cases hTail : mapItems (itemToSite p f cofactor fRe polyEq fact degGe2 sq m mPos) rest with
      | none => rw [hTail] at hMap; cases hMap
      | some sTail =>
        rw [hTail] at hMap
        cases Option.some.inj hMap
        obtain ⟨g2, N2, g2Pos, hRest⟩ := mapItems_away p f cofactor fRe polyEq fact degGe2 sq m mPos
          rest sTail hTail (fun s hm => hSep s (List.Mem.tail _ hm))
        have hHeadSep := hSep sHead (List.Mem.head _)
        have hHeadBounds : ∃ (g1 : Rational) (N1 : Nat), 0 < g1 ∧ ∀ (g' : Rational), 0 < g' → g' ≤ g1 →
            ∀ k, N1 ≤ k → SlopeHorner.AwayFromItem fRe g' ((RealProjection.source r).sample k).re item := by
          cases item with
          | exact a ha =>
            dsimp only [itemToSite] at hHead
            cases Option.some.inj hHead
            obtain ⟨g1, N1, g1Pos, hS⟩ := sep_exact_sample hHeadSep
            refine ⟨g1, N1, g1Pos, fun g' _ hg' k hk => ?_⟩
            cases hS k hk with
            | inl h => exact Or.inl ((add_le_add_left_rat hg' a).trans h)
            | inr h =>
              exact Or.inr ((add_le_add_left_rat hg'
                ((RealProjection.source r).sample k).re).trans h)
          | bracket sub sl br intEq =>
            dsimp only [itemToSite] at hHead
            cases br with
            | inl b =>
              dsimp only at intEq
              subst intEq
              obtain ⟨g1, N1, g1Pos, hS⟩ := tryBracketToSite_away p f cofactor fRe polyEq fact degGe2 sq m mPos
                16 b sHead hHead hHeadSep
              refine ⟨g1, N1, g1Pos, fun g' g'Pos hg' k hk _ => ?_⟩
              have epsPos : 0 < SlopeHorner.strictSlopeLower sl * g' / 2 :=
                Data.Rat.Fraction.Order.Field.div_pos_direct
                  (Arithmetic.mul_pos_direct (SlopeHorner.strictSlopeLower_pos sl) g'Pos)
                  (by decide)
              obtain ⟨y, hyIn, hyLo, hyHi, hySep⟩ := hS _ epsPos
              refine ⟨y, hyIn, ?_, hyLo, hyHi⟩
              cases hySep k hk with
              | inl h => exact Or.inl ((add_le_add_left_rat hg' y).trans h)
              | inr h =>
                exact Or.inr ((add_le_add_left_rat hg'
                  ((RealProjection.source r).sample k).re).trans h)
            | inr b =>
              dsimp only at intEq
              subst intEq
              obtain ⟨g1, N1, g1Pos, hS⟩ := tryBracketToSite_away p f cofactor fRe polyEq fact degGe2 sq m mPos
                16 b sHead hHead hHeadSep
              refine ⟨g1, N1, g1Pos, fun g' g'Pos hg' k hk _ => ?_⟩
              have epsPos : 0 < SlopeHorner.strictSlopeLower sl * g' / 2 :=
                Data.Rat.Fraction.Order.Field.div_pos_direct
                  (Arithmetic.mul_pos_direct (SlopeHorner.strictSlopeLower_pos sl) g'Pos)
                  (by decide)
              obtain ⟨y, hyIn, hyLo, hyHi, hySep⟩ := hS _ epsPos
              refine ⟨y, hyIn, ?_, hyLo, hyHi⟩
              cases hySep k hk with
              | inl h => exact Or.inl ((add_le_add_left_rat hg' y).trans h)
              | inr h =>
                exact Or.inr ((add_le_add_left_rat hg'
                  ((RealProjection.source r).sample k).re).trans h)
        obtain ⟨g1, N1, g1Pos, hH⟩ := hHeadBounds
        refine ⟨min g1 g2, N1 + N2, Data.Rat.Fraction.Order.Basic.lt_min g1Pos g2Pos,
          fun g' g'Pos hg' k hk it hMem => ?_⟩
        cases hMem with
        | head =>
          exact hH g' g'Pos (hg'.trans (Data.Rat.Fraction.Order.Basic.min_le_left g1 g2))
            k ((Nat.le_add_right N1 N2).trans hk)
        | tail _ hm =>
          exact hRest g' g'Pos (hg'.trans (Data.Rat.Fraction.Order.Basic.min_le_right g1 g2))
            k ((Nat.le_add_left N2 N1).trans hk) it hm

/-- Square lower bound from `δ ≤ v ∨ v ≤ -δ`. -/
private theorem sq_ge_of_abs_ge {δ v : Rational} (δPos : 0 < δ) (h : δ ≤ v ∨ v ≤ -δ) :
    δ ^ 2 ≤ v ^ 2 := by
  cases h with
  | inl hPos => exact Arithmetic.pow_le_pow_direct δPos.le hPos 2
  | inr hNeg =>
    have h1 := Arithmetic.neg_le_neg_direct hNeg
    have e1 : - -δ = δ := by ring1
    rw [e1] at h1
    have h2 := Arithmetic.pow_le_pow_direct δPos.le h1 2
    have e2 : (-v) ^ 2 = v ^ 2 := by ring1
    rwa [e2] at h2

/-- Lower bound for a single multiplicity-basis factor isolated by `isolateContext`. -/
private theorem isolateContext_lower
    (p : CoefficientPolynomial) (prep : Compute.PositivePreprocessing p)
    (ctx : PositiveContext prep.decomposition.positiveMultiplicityEntries)
    (span : Bounds) (fuel : Nat) {ctxSites : List (RealSite p)}
    (hCtx : isolateContext p prep ctx span fuel = some ctxSites)
    {r : CoherentNamed}
    (hSep : ∀ s ∈ ctxSites,
      Nonempty (RealOrder.Strict (CoherentNamed.ofApproximation (RealProjection.source r).toApproximation) s.channel) ∨
      Nonempty (RealOrder.Strict s.channel
        (CoherentNamed.ofApproximation (RealProjection.source r).toApproximation))) :
    ∃ (N : Nat) (δ : Rational), 0 < δ ∧ ∀ k, N ≤ k →
      span.Contains ((RealProjection.source r).sample k).re →
      δ ≤ normSq
        (ctx.focus.part.polynomial.eval
          (Gaussian.RationalEmbedding.realPoint ((RealProjection.source r).sample k).re)) := by
  dsimp only [isolateContext] at hCtx
  cases hReal : realPoly? ctx.focus.part.polynomial with
  | none => rw [hReal] at hCtx; cases hCtx
  | some realPair =>
    rw [hReal] at hCtx
    rcases realPair with ⟨fRe, ⟨polyEq⟩⟩
    dsimp only at hCtx
    have normEq : ∀ x : Rational, normSq
        (ctx.focus.part.polynomial.eval (Gaussian.RationalEmbedding.realPoint x)) = fRe.eval x ^ 2 := by
      intro x
      rw [polyEq]
      change normSq
        ((gaussianPolynomial fRe).eval (CoordinateTaylor.ofCoordinate x)) = _
      rw [eval_gaussianPolynomial]
      exact Gaussian.RationalEmbedding.normSq_realPoint (fRe.eval x)
    split at hCtx
    · rename_i degGe2
      cases hIso : SlopeHorner.tryIsolate fRe span fuel with
      | none => rw [hIso] at hCtx; cases hCtx
      | some items =>
        rw [hIso] at hCtx
        obtain ⟨g, N, gPos, hAway⟩ := mapItems_away p ctx.focus.part.polynomial
          (ctx.singleCofactor prep.decomposition) fRe polyEq _ degGe2 ctx.focus.part.squarefree
          ctx.focus.multiplicity ctx.focus.multiplicityPositive items ctxSites hCtx hSep
        obtain ⟨δ, δPos, hLower⟩ := SlopeHorner.tryIsolate_lower fRe span fuel hIso gPos
        refine ⟨N, δ ^ 2, Arithmetic.pow_pos_direct δPos 2, fun k hk hx => ?_⟩
        rw [normEq]
        exact sq_ge_of_abs_ge δPos (hLower _ hx (hAway g gPos le_rfl k hk))
    · cases hCoeffs : fRe.normalize.coeffs with
      | nil => rw [hCoeffs] at hCtx; cases hCtx
      | cons a rest1 =>
        rw [hCoeffs] at hCtx
        cases rest1 with
        | nil => cases hCtx
        | cons b rest2 =>
          cases rest2 with
          | cons _ _ => cases hCtx
          | nil =>
            dsimp only at hCtx
            split at hCtx
            · rename_i haNe
              split at hCtx
              · rename_i hRoot
                have evalLin : ∀ x : Rational, fRe.eval x = a * (x - (-b / a)) := by
                  intro x
                  have hN : fRe.eval x = fRe.normalize.eval x := (DensePolynomial.eval_normalize fRe x).symm
                  rw [hN]
                  change DensePolynomial.evalCoeffs x fRe.normalize.coeffs = _
                  rw [hCoeffs]
                  change (0 * x + a) * x + b = a * (x - -b / a)
                  rw [Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
                  have hMul : a * (a⁻¹ * b) = b := by
                    calc a * (a⁻¹ * b) = (a * a⁻¹) * b := by ring1
                      _ = 1 * b := by rw [Data.Rat.Fraction.Field.mul_inv_cancel a haNe]
                      _ = b := by ring1
                  calc (0 * x + a) * x + b = a * x + a * (a⁻¹ * b) := by rw [hMul]; ring1
                    _ = a * (x - -b * a⁻¹) := by ring1
                have aSqPos : 0 < a ^ 2 := by
                  if hPos : 0 < a then exact Arithmetic.pow_pos_direct hPos 2
                  else
                    have hNeg : a < 0 := lt_of_le_of_ne (Arithmetic.le_of_not_gt_direct hPos) haNe
                    have hNP : 0 < -a := by
                      have h := Arithmetic.neg_lt_neg_direct hNeg
                      have e0 : -(0 : Rational) = 0 := by decide
                      rwa [e0] at h
                    have hSq := Arithmetic.pow_pos_direct hNP 2
                    have e : (-a) ^ 2 = a ^ 2 := by ring1
                    rwa [e] at hSq
                split at hCtx
                · cases Option.some.inj hCtx
                  have hHeadSep := hSep _ (List.Mem.head _)
                  obtain ⟨g, N, gPos, hS⟩ := sep_exact_sample hHeadSep
                  refine ⟨N, a ^ 2 * g ^ 2,
                    Arithmetic.mul_pos_direct aSqPos
                      (Arithmetic.pow_pos_direct gPos 2),
                    fun k hk _ => ?_⟩
                  rw [normEq, evalLin]
                  have hDiff : g ≤ ((RealProjection.source r).sample k).re - (-b / a) ∨
                      ((RealProjection.source r).sample k).re - (-b / a) ≤ -g := by
                    cases hS k hk with
                    | inl h =>
                      have h1 := Arithmetic.sub_le_sub_right_direct h (-b / a)
                      have e : -b / a + g - -b / a = g := by ring1
                      exact Or.inl (e ▸ h1)
                    | inr h =>
                      have h1 := Arithmetic.sub_le_sub_right_direct h (-b / a)
                      have h2 := Arithmetic.sub_le_sub_right_direct h1 g
                      have eL : ((RealProjection.source r).sample k).re + g - -b / a - g =
                          ((RealProjection.source r).sample k).re - -b / a := by ring1
                      have eR : -b / a - -b / a - g = -g := by ring1
                      rw [eL, eR] at h2
                      exact Or.inr h2
                  have hSq := sq_ge_of_abs_ge gPos hDiff
                  have hMul := Arithmetic.mul_le_mul_of_nonneg_left_direct hSq aSqPos.le
                  have e : a ^ 2 * (((RealProjection.source r).sample k).re - -b / a) ^ 2 =
                      (a * (((RealProjection.source r).sample k).re - -b / a)) ^ 2 := by ring1
                  rwa [e] at hMul
                · rename_i hNotIn
                  cases Option.some.inj hCtx
                  if hLtLo : -b / a < span.lower then
                    let g := span.lower - (-b / a)
                    have gPos : 0 < g := Arithmetic.sub_pos_direct hLtLo
                    refine ⟨0, a ^ 2 * g ^ 2,
                      Arithmetic.mul_pos_direct aSqPos
                        (Arithmetic.pow_pos_direct gPos 2),
                      fun k _ hx => ?_⟩
                    rw [normEq, evalLin]
                    have hGe : g ≤ ((RealProjection.source r).sample k).re - (-b / a) :=
                      Arithmetic.sub_le_sub_right_direct hx.1 (-b / a)
                    have hSq := Arithmetic.pow_le_pow_direct gPos.le hGe 2
                    have hMul := Arithmetic.mul_le_mul_of_nonneg_left_direct hSq aSqPos.le
                    have e : a ^ 2 * (((RealProjection.source r).sample k).re - -b / a) ^ 2 =
                        (a * (((RealProjection.source r).sample k).re - -b / a)) ^ 2 := by ring1
                    rwa [e] at hMul
                  else
                    have hLoLe : span.lower ≤ -b / a := Arithmetic.le_of_not_gt_direct hLtLo
                    have hGtHi : span.upper < -b / a :=
                      Arithmetic.lt_of_not_ge_direct (fun hLe => hNotIn ⟨hLoLe, hLe⟩)
                    let g := (-b / a) - span.upper
                    have gPos : 0 < g := Arithmetic.sub_pos_direct hGtHi
                    refine ⟨0, a ^ 2 * g ^ 2,
                      Arithmetic.mul_pos_direct aSqPos
                        (Arithmetic.pow_pos_direct gPos 2),
                      fun k _ hx => ?_⟩
                    rw [normEq, evalLin]
                    have hGe : g ≤ (-b / a) - ((RealProjection.source r).sample k).re :=
                      Arithmetic.sub_le_sub_left_direct hx.2 (-b / a)
                    have hSq := Arithmetic.pow_le_pow_direct gPos.le hGe 2
                    have hMul := Arithmetic.mul_le_mul_of_nonneg_left_direct hSq aSqPos.le
                    have e : a ^ 2 * (-b / a - ((RealProjection.source r).sample k).re) ^ 2 =
                        (a * (((RealProjection.source r).sample k).re - -b / a)) ^ 2 := by ring1
                    rwa [e] at hMul
              · cases hCtx
            · cases hCtx

/-- Direct axiom-free left list-append membership helper. -/
private theorem mem_append_left_site {α : Type u} {x : α} {xs ys : List α} :
    x ∈ xs → x ∈ xs ++ ys := by
  induction xs with
  | nil => intro h; cases h
  | cons a as ih =>
    intro h
    cases h with
    | head => exact List.Mem.head _
    | tail _ hm => exact List.Mem.tail _ (ih hm)

/-- Direct axiom-free right list-append membership helper. -/
private theorem mem_append_right_site {α : Type u} {x : α} (xs : List α) {ys : List α} :
    x ∈ ys → x ∈ xs ++ ys := by
  induction xs with
  | nil => exact id
  | cons _ _ ih => intro h; exact List.Mem.tail _ (ih h)

/-- Norm-square multiplicativity for natural powers. -/
private theorem normSq_pow (z : Canonical) : ∀ n : Nat, normSq (z ^ n) = normSq z ^ n
  | 0 => by change normSq 1 = 1; decide
  | n + 1 => by
    rw [pow_succ, pow_succ, normSq_mul, normSq_pow z n]

/-- Combine positive lower bounds across all contexts isolated by `isolateContexts`. -/
private theorem isolateContexts_lower
    (p : CoefficientPolynomial) (prep : Compute.PositivePreprocessing p)
    (span : Bounds) (fuel : Nat) {r : CoherentNamed} :
    ∀ (ctxs : List (PositiveContext prep.decomposition.positiveMultiplicityEntries))
      (sites : List (RealSite p)),
      isolateContexts p prep span fuel ctxs = some sites →
      (∀ s ∈ sites,
        Nonempty (RealOrder.Strict (CoherentNamed.ofApproximation (RealProjection.source r).toApproximation)
          s.channel) ∨
        Nonempty (RealOrder.Strict s.channel
          (CoherentNamed.ofApproximation (RealProjection.source r).toApproximation))) →
      ∃ (N : Nat) (δ : Rational), 0 < δ ∧ ∀ k, N ≤ k →
        span.Contains ((RealProjection.source r).sample k).re →
        δ ≤ normSq
          (positiveValue
            (ctxs.map (fun c => c.focus))
            (Gaussian.RationalEmbedding.realPoint ((RealProjection.source r).sample k).re))
  | [], _, _, _ => ⟨0, 1, by decide, fun _ _ _ => by
      change (1 : Rational) ≤ normSq 1
      decide⟩
  | ctx :: rest, sites, hEq, hSep => by
    dsimp only [isolateContexts] at hEq
    cases hHead : isolateContext p prep ctx span fuel with
    | none => rw [hHead] at hEq; cases hEq
    | some here =>
      rw [hHead] at hEq
      cases hTail : isolateContexts p prep span fuel rest with
      | none => rw [hTail] at hEq; cases hEq
      | some tail =>
        rw [hTail] at hEq
        cases Option.some.inj hEq
        obtain ⟨N1, d1, d1Pos, h1⟩ := isolateContext_lower p prep ctx span fuel hHead
          (fun s hm => hSep s (mem_append_left_site hm))
        obtain ⟨N2, d2, d2Pos, h2⟩ := isolateContexts_lower p prep span fuel rest tail hTail
          (fun s hm => hSep s (mem_append_right_site here hm))
        refine ⟨N1 + N2, d1 ^ ctx.focus.multiplicity * d2,
          Arithmetic.mul_pos_direct
            (Arithmetic.pow_pos_direct d1Pos _) d2Pos,
          fun k hk hx => ?_⟩
        change _ ≤ normSq
          (ctx.focus.part.polynomial.eval _ ^ ctx.focus.multiplicity *
            positiveValue (rest.map (fun c => c.focus)) _)
        rw [normSq_mul, normSq_pow]
        have b1 := Arithmetic.pow_le_pow_direct d1Pos.le
          (h1 k ((Nat.le_add_right N1 N2).trans hk) hx) ctx.focus.multiplicity
        have b2 := h2 k ((Nat.le_add_left N2 N1).trans hk) hx
        exact Arithmetic.mul_le_mul_direct b1 b2 d2Pos.le
          ((Arithmetic.pow_pos_direct d1Pos _).le.trans b1)

/-- Lifting contexts preserves their focused positive multiplicity entries. -/
private theorem positiveContext_lift_map_focus
    (head : PositiveEntry)
    (tail : List PositiveEntry) :
    ∀ (cs : List (PositiveContext tail)),
      (cs.map (PositiveContext.lift head)).map (fun c => c.focus) = cs.map (fun c => c.focus)
  | [] => rfl
  | c :: cs => congrArg (List.cons c.focus) (positiveContext_lift_map_focus head tail cs)

/-- The `positiveContexts` map recovers the exact original list of positive multiplicity entries. -/
private theorem positiveContexts_map_focus :
    ∀ (entries : List PositiveEntry),
      (positiveContexts entries).map (fun c => c.focus) = entries
  | [] => rfl
  | head :: tail => by
    change head :: ((positiveContexts tail).map (PositiveContext.lift head)).map (fun c => c.focus) = head :: tail
    rw [positiveContext_lift_map_focus, positiveContexts_map_focus tail]

/-- Completeness of `Real.tryIsolate`: no operationally real channel strictly inside `span` with a
`Residual p r` can be strictly separated from every site in the returned `RealBank`. -/
theorem tryIsolate_noRootAway (p : CoefficientPolynomial) (span : Bounds) (fuel : Nat)
    {bank : RealBank p} (hIso : tryIsolate p span fuel = some bank)
    {r : CoherentNamed} (rReal : NamedEquivalent r.name r.conj.name)
    (res : Polynomial.Approximation.Gaussian.Residual p r)
    (lowerIn : RealOrder.Strict (Coherence.exact (Gaussian.RationalEmbedding.realPoint span.lower)) r)
    (upperIn : RealOrder.Strict r (Coherence.exact (Gaussian.RationalEmbedding.realPoint span.upper)))
    (separated : ∀ s ∈ bank.sites,
      Nonempty (RealOrder.Strict r s.channel) ∨ Nonempty (RealOrder.Strict s.channel r)) :
    False := by
  dsimp only [tryIsolate] at hIso
  cases hPrep : Compute.preprocess p with
  | zero _ => rw [hPrep] at hIso; cases hIso
  | constant _ degZero =>
    have hPos := res.degreePositive
    rw [degZero] at hPos
    exact Nat.lt_irrefl 0 hPos
  | positive prep =>
    rw [hPrep] at hIso
    dsimp only at hIso
    cases hCtxs : isolateContexts p prep span fuel
        (positiveContexts prep.decomposition.positiveMultiplicityEntries) with
    | none => rw [hCtxs] at hIso; cases hIso
    | some sites =>
      rw [hCtxs] at hIso
      dsimp only [Option.map] at hIso
      cases Option.some.inj hIso
      let rProj := CoherentNamed.ofApproximation (RealProjection.source r).toApproximation
      let rEq : NamedEquivalent r.name rProj.name := RealProjection.equivalent r rReal
      let loP := (lowerIn.replaceSecond rEq).2.val
      let hiP := (upperIn.replaceFirst rEq).2.val
      have sepProj : ∀ s ∈ sites,
          Nonempty (RealOrder.Strict rProj s.channel) ∨ Nonempty (RealOrder.Strict s.channel rProj) :=
        fun s hm =>
          match separated s hm with
          | .inl ⟨lt⟩ => .inl ⟨(lt.replaceFirst rEq).2.val⟩
          | .inr ⟨gt⟩ => .inr ⟨(gt.replaceSecond rEq).2.val⟩
      obtain ⟨N1, d1, d1Pos, hProd⟩ := isolateContexts_lower p prep span fuel
        (positiveContexts prep.decomposition.positiveMultiplicityEntries) sites hCtxs sepProj
      let unit := unitValue prep.decomposition.multiplicityBasis.entries
      have unitNormPos : 0 < normSq unit :=
        normSq_pos prep.decomposition.multiplicityUnit_ne_zero
      let cTotal := normSq unit * d1
      have cTotalPos : 0 < cTotal := Arithmetic.mul_pos_direct unitNormPos d1Pos
      let N : Nat := N1 + ((show Nat from loP.secondState) + (show Nat from hiP.firstState))
      let evalApprox := (Polynomial.Approximation.Evaluation.evaluate p (RealProjection.source r)).toApproximation
      let evalAgrees : NamedEquivalent (Horner.polynomialEval p r).name evalApprox.toNamed :=
        Polynomial.Approximation.CoherentEvaluation.evaluate_agrees p r (RealProjection.source r) rEq
      let eqZero : NamedEquivalent evalApprox.toNamed (Coherence.exact 0).name :=
        evalAgrees.symm.trans res.equation
      let directEq : Equivalence.Equivalent evalApprox (Name.Sampling.approximation (Coherence.exact 0).name) :=
        (Equivalence.Equivalent.toNamed_sampling evalApprox).symm.trans eqZero
      let cmp := directEq.compare N 0 cTotal cTotalPos
      let k := cmp.leftIndex
      have hkN : N ≤ k := cmp.left_ge
      have hk1 : N1 ≤ k := (Nat.le_add_right _ _).trans hkN
      have hkLo : (show Nat from loP.secondState) ≤ k :=
        ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _)).trans hkN
      have hkHi : (show Nat from hiP.firstState) ≤ k :=
        ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)).trans hkN
      have hSpan : span.Contains ((RealProjection.source r).sample k).re := by
        constructor
        · have h := loP.lower (by change _ = _; rfl) (realProj_possible r loP.secondState k hkLo)
          change loP.gap ≤ ((RealProjection.source r).sample k).re - span.lower at h
          exact Arithmetic.le_of_sub_nonneg_direct (loP.positive.le.trans h)
        · have h := hiP.lower (realProj_possible r hiP.firstState k hkHi) (by change _ = _; rfl)
          change hiP.gap ≤ span.upper - ((RealProjection.source r).sample k).re at h
          exact Arithmetic.le_of_sub_nonneg_direct (hiP.positive.le.trans h)
      have hLower : cTotal ≤ normSq
          (p.eval (Gaussian.RationalEmbedding.realPoint ((RealProjection.source r).sample k).re)) := by
        have hNorm : p.eval (Gaussian.RationalEmbedding.realPoint ((RealProjection.source r).sample k).re) =
            p.normalize.eval (Gaussian.RationalEmbedding.realPoint ((RealProjection.source r).sample k).re) :=
          (DensePolynomial.eval_normalize p _).symm
        rw [hNorm, prep.decomposition.eval_positiveMultiplicityEntries, normSq_mul]
        have hP := hProd k hk1 hSpan
        rw [positiveContexts_map_focus] at hP
        exact Arithmetic.mul_le_mul_of_nonneg_left_direct hP unitNormPos.le
      have hUpper : normSq
          (p.eval (Gaussian.RationalEmbedding.realPoint ((RealProjection.source r).sample k).re)) < cTotal := by
        have hClose := cmp.close (Nat.le_refl k) (Nat.le_refl cmp.rightIndex)
        change normSq
          (evalApprox.sample k -
            (Name.Sampling.approximation (Name.Basic.Named.exact 0)).sample cmp.rightIndex) < cTotal at hClose
        rw [Sequence.Name.Exact.exactNamedSample 0 cmp.rightIndex] at hClose
        change normSq
          ((Polynomial.Approximation.Evaluation.evaluate p (RealProjection.source r)).sample k - 0) < cTotal at hClose
        rw [Polynomial.Approximation.Evaluation.evaluate_sample] at hClose
        have hPt : (RealProjection.source r).sample k =
            Gaussian.RationalEmbedding.realPoint ((RealProjection.source r).sample k).re := by
          apply Gaussian.Basic.ext
          · rfl
          · exact RealProjection.source_sample_im r k
        have hSub : p.eval ((RealProjection.source r).sample k) - 0 =
            p.eval (Gaussian.RationalEmbedding.realPoint ((RealProjection.source r).sample k).re) := by
          have h1 : p.eval ((RealProjection.source r).sample k) =
              p.eval (Gaussian.RationalEmbedding.realPoint ((RealProjection.source r).sample k).re) :=
            congrArg p.eval hPt
          rw [h1]
          apply Gaussian.Basic.ext <;>
            (simp only [Canonical.sub_re, Canonical.sub_im,
              Canonical.zero_re, Canonical.zero_im]; ring1)
        rwa [hSub] at hClose
      exact lt_irrefl _ (hLower.trans_lt hUpper)

end Purelib.RootIsolation.Real
end
