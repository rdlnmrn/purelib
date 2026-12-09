module

public import Purelib.Dynamics.Interval.EndpointCover
import Purelib.RootIsolation.Real.Bank
import Purelib.Polynomial.Dense.Gaussian.Conjugation.NormPolynomial
import Purelib.Polynomial.Dense.Rational.Composition
import Purelib.Polynomial.Dense.Rational.Map.Gaussian
import Purelib.Data.Rat.Fraction.Order.Basic
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.RootIsolation.Real.SlopeHorner
import Purelib.Approximation.Gaussian.Provenance.Algebraic.RealComparisonOrder

/-!
# Fast 1D real-axis pullback chains for interval itinerary words

Constructs the finite backward pullback intervals `K_n = A, K_(n-1), ..., K_0`
using 1D slope-Horner real-root isolation (`RealBank`) on `A_target ∘ P`,
pure-1D interval conjugate filtering, and `SlopeHorner` weak-monotonicity
certificates. Any step that cannot be resolved within the bounded 1D budget
returns `none` so callers fall back seamlessly to the total general pullback chain.
-/

public section
namespace Purelib.Dynamics.Interval.Itinerary.FastPullback

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Origin Sidecar)
open Purelib.Dynamics.Interval.EndpointCover
open Purelib.RootIsolation.Real (RealBank RealSite fastIntervalOfOrigin dyadicOuter)
open Purelib.RootIsolation.Real.SlopeHorner (MonotoneTree tryMonotoneTree centeredEnclosure)

set_option genInjectivity false in
/-- One candidate real algebraic preimage point inside a source interval `[sourceLeft, sourceRight]`. -/
structure Candidate (sourceLeft sourceRight : CoherentNamed) where
  /-- The admitted preimage channel. -/
  channel : CoherentNamed
  /-- Its actual algebraic sidecar. -/
  owner : Sidecar channel
  /-- Operational realness of the candidate. -/
  real : NamedEquivalent channel.name channel.conj.name
  /-- Weak lower placement in the source interval. -/
  lowerInside : Weak sourceLeft channel
  /-- Weak upper placement in the source interval. -/
  upperInside : Weak channel sourceRight

constructive_injectivity Candidate

/-- Check whether `P(candidate)` overlaps `target` at pure-1D 20-bit interval precision (rejecting wrong conjugates). -/
private def overlapsTarget (polynomial : CoefficientPolynomial)
    {x target : CoherentNamed} (xOwner : Sidecar x) (targetOwner : Sidecar target) : Bool :=
  match fastIntervalOfOrigin 20 xOwner.origin, fastIntervalOfOrigin 20 targetOwner.origin with
  | some bx, some bt =>
    let bout := centeredEnclosure (Ascending.ofAscending polynomial) bx
    !(bout.upper < bt.lower || bt.upper < bout.lower)
  | _, _ => false

/-- Check whether `site` lies strictly between `source.left` and `source.right` at 20-bit pure-1D precision. -/
private def strictlyInsideEndpoints (source : OwnedInterval)
    {x : CoherentNamed} (xOwner : Sidecar x) : Bool :=
  match fastIntervalOfOrigin 20 source.leftOwner.origin,
      fastIntervalOfOrigin 20 xOwner.origin,
      fastIntervalOfOrigin 20 source.rightOwner.origin with
  | some bL, some bX, some bR => bL.upper < bX.lower && bX.upper < bR.lower
  | _, _, _ => false

/-- Check whether one `RealSite` lies strictly inside `(source.left, source.right)` and overlaps `target`. -/
private def filterSite (polynomial : CoefficientPolynomial) (source : OwnedInterval)
    {target : CoherentNamed} (targetOwner : Sidecar target)
    {aux : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    (site : RealSite aux) : Option (Candidate source.left source.right) :=
  if !overlapsTarget polynomial site.owner targetOwner then none
  else if !strictlyInsideEndpoints source site.owner then none
  else
    let loC := Sidecar.compareOrder source.leftOwner site.owner source.leftReal site.real
    match loC.order with
    | .inr (.inr _) => none
    | .inl eqL =>
      let hiC := Sidecar.compareOrder site.owner source.rightOwner site.real source.rightReal
      match hiC.order with
      | .inr (.inr _) => none
      | .inl eqR => some ⟨site.channel, site.owner, site.real, .inr eqL, .inr eqR⟩
      | .inr (.inl ltR) => some ⟨site.channel, site.owner, site.real, .inr eqL, .inl ltR⟩
    | .inr (.inl ltL) =>
      let hiC := Sidecar.compareOrder site.owner source.rightOwner site.real source.rightReal
      match hiC.order with
      | .inr (.inr _) => none
      | .inl eqR => some ⟨site.channel, site.owner, site.real, .inl ltL, .inr eqR⟩
      | .inr (.inl ltR) => some ⟨site.channel, site.owner, site.real, .inl ltL, .inl ltR⟩

/-- Collect real preimage candidates for `target` inside `source` using 1D `RealBank` isolation. -/
private def collectCandidates (polynomial : CoefficientPolynomial) (source : OwnedInterval)
    (span : Bounds) {target : CoherentNamed} (targetOwner : Sidecar target) :
    Option (List (Candidate source.left source.right)) :=
  let aux := Map.Gaussian.gaussianPolynomial
    (Dense.Rational.Composition.compose
      (Dense.Gaussian.Conjugation.realOrNormPolynomial targetOwner.polynomial)
      (Ascending.ofAscending polynomial))
  match Purelib.RootIsolation.Real.tryIsolate aux span 2000 with
  | none => none
  | some bank =>
    let fromBank := bank.sites.filterMap (filterSite polynomial source targetOwner)
    let leftCand : List (Candidate source.left source.right) :=
      if overlapsTarget polynomial source.leftOwner targetOwner then
        [⟨source.left, source.leftOwner, source.leftReal, .inr (NamedEquivalent.refl _), .inl source.order⟩]
      else []
    let rightCand : List (Candidate source.left source.right) :=
      if overlapsTarget polynomial source.rightOwner targetOwner then
        [⟨source.right, source.rightOwner, source.rightReal, .inl source.order, .inr (NamedEquivalent.refl _)⟩]
      else []
    some (leftCand ++ fromBank ++ rightCand)

/-- Check whether `polynomial` is weakly monotone on a tight rational enclosure of `[u, v]`. -/
private def checkMonotonePair (polynomial : CoefficientPolynomial) (increasing : Bool)
    {u v : CoherentNamed} (uOwner : Sidecar u) (vOwner : Sidecar v) : Bool :=
  match fastIntervalOfOrigin 12 uOwner.origin, fastIntervalOfOrigin 12 vOwner.origin with
  | some bu, some bv =>
    if hValid : bu.lower ≤ bv.upper then
      (tryMonotoneTree (Ascending.ofAscending polynomial) increasing 5 ⟨bu.lower, bv.upper, hValid⟩).isSome
    else false
  | _, _ => false

/-- Try forming a monotone `IntervalWithin source.left source.right` from one candidate pair `(u, v)`. -/
private def tryPairInterval (polynomial : CoefficientPolynomial) (source : OwnedInterval)
    (lowCand highCand : Candidate source.left source.right) :
    Option (IntervalWithin source.left source.right) :=
  let cmp := Sidecar.compareOrder lowCand.owner highCand.owner lowCand.real highCand.real
  match cmp.order with
  | .inl _ => none
  | .inr (.inl ltForward) =>
    if checkMonotonePair polynomial true lowCand.owner highCand.owner then
      some ⟨lowCand.channel, highCand.channel, lowCand.owner, highCand.owner,
        lowCand.real, highCand.real, ltForward, lowCand.lowerInside, highCand.upperInside⟩
    else none
  | .inr (.inr ltReverse) =>
    if checkMonotonePair polynomial false highCand.owner lowCand.owner then
      some ⟨highCand.channel, lowCand.channel, highCand.owner, lowCand.owner,
        highCand.real, lowCand.real, ltReverse, highCand.lowerInside, lowCand.upperInside⟩
    else none

/-- Search candidate lists for a monotone covering subinterval `K ⊆ source`. -/
private def pickPair (polynomial : CoefficientPolynomial) (source : OwnedInterval)
    (lows highs : List (Candidate source.left source.right)) :
    Option (IntervalWithin source.left source.right) :=
  lows.findSome? fun lo => highs.findSome? fun hi => tryPairInterval polynomial source lo hi

/-- Try computing one fast 1D monotone pullback interval `K ⊆ source` of `inner ⊆ target`. -/
def tryPullbackStep (polynomial : CoefficientPolynomial) (source target : OwnedInterval)
    (inner : IntervalWithin target.left target.right) :
    Option (IntervalWithin source.left source.right) :=
  match fastIntervalOfOrigin 8 source.leftOwner.origin,
      fastIntervalOfOrigin 8 source.rightOwner.origin with
  | some bL, some bR =>
    match dyadicOuter bL.lower bR.upper 8 with
    | some span =>
      match collectCandidates polynomial source span inner.leftOwner,
          collectCandidates polynomial source span inner.rightOwner with
      | some lows, some highs => pickPair polynomial source lows highs
      | _, _ => none
    | none => none
  | _, _ => none

/-- Iterate `count` fast `B → B` pullback steps, retaining the intermediate `B` subintervals. -/
private def tryBLoop (polynomial : CoefficientPolynomial) (b : OwnedInterval) :
    Nat → IntervalWithin b.left b.right → List (IntervalWithin b.left b.right) →
    Option (IntervalWithin b.left b.right × List (IntervalWithin b.left b.right))
  | 0, current, acc => some (current, acc)
  | count + 1, current, acc =>
    match tryPullbackStep polynomial b b current with
    | none => none
    | some next => tryBLoop polynomial b count next (next :: acc)

set_option genInjectivity false in
/-- Retained finite backward pullback chain `K_0 ⊆ A, K_1 ⊆ B, ..., K_(extra+1) ⊆ B` for `A B^(extra+1)`. -/
structure FastWordChain (a b : OwnedInterval) where
  /-- The starting pullback interval `K_0 ⊆ A`. -/
  interval : IntervalWithin a.left a.right
  /-- The retained intermediate `B`-region pullback intervals `K_1, ..., K_(extra+1)`. -/
  bIntervals : List (IntervalWithin b.left b.right)

constructive_injectivity FastWordChain

/-- Try constructing the finite backward pullback chain for `A B^(extra+1)` via 1D real-root isolation. -/
def tryWordChain (polynomial : CoefficientPolynomial) (a b : OwnedInterval) (extra : Nat) :
    Option (FastWordChain a b) :=
  match tryPullbackStep polynomial b a a.full with
  | none => none
  | some first =>
    match tryBLoop polynomial b extra first [first] with
    | none => none
    | some (lastB, bList) =>
      match tryPullbackStep polynomial a b lastB with
      | none => none
      | some k0 => some ⟨k0, bList⟩

end Purelib.Dynamics.Interval.Itinerary.FastPullback
end
