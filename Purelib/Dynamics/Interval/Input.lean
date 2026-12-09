module

public import Purelib.Dynamics.Interval.ThreeCycleCover
public import Purelib.Dynamics.Interval.PeriodWord
public import Purelib.Polynomial.Ascending.Rational.Iteration.Return
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.AlgebraicInput
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.AlgebraicInput.RealSign
import Purelib.Approximation.Gaussian.Name.Coherent.Conjugation
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Validated input and raw-input checker for the period-three theorem

A validated `Input` retains only the original rational coefficient polynomial `P`
and an admitted real algebraic three-cycle `first → second → third → first` with
`firstReal` and `first ≠ second`. Operational realness of `second` and `third`,
all three pairwise distinctnesses, `degree(P) ≥ 2`, nonzeroness of every return
polynomial `Q_n = P^[n] - X`, and the three-cycle convex hull `[hullLower, hullUpper]`
are derived constructively without any interval self-map hypothesis.
-/

public section
namespace Purelib.Dynamics.Interval

open Purelib.Data
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Polynomial.Ascending.Rational.Iteration
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (Strict)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Dynamics.Interval.EndpointCover
open Purelib.Dynamics.Interval.Itinerary
open Purelib.Dynamics.Interval.ThreeCycleCover

/-- Derive operational realness of `target` from a rational-polynomial step `P(source) ≃ target`. -/
private def realOfStep (polynomial : CoefficientPolynomial)
    {source target : CoherentNamed} (sourceReal : NamedEquivalent source.name source.conj.name)
    (step : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) source).name target.name) :
    NamedEquivalent target.name target.conj.name :=
  let outReal := Horner.AlgebraicInput.RealSign.outputReal (Ascending.ofAscending polynomial) source sourceReal
  step.symm.trans (outReal.trans (CoherentNamed.conj_respects step))

set_option genInjectivity false in
/-- One admitted algebraic cycle channel together with its original sidecar. -/
structure OwnedChannel where
  /-- The admitted coherent channel. -/
  channel : CoherentNamed
  /-- Original algebraic sidecar of `channel`. -/
  owner : Sidecar channel

constructive_injectivity OwnedChannel

set_option genInjectivity false in
/-- Operational three-cycle step equivalences `P(first) ≃ second`, `P(second) ≃ third`, and
`P(third) ≃ first`. -/
structure ThreeCycleSteps (polynomial : CoefficientPolynomial)
    (first second third : CoherentNamed) where
  /-- Operational cycle step `P(first) ≃ second`. -/
  firstToSecond : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) first).name second.name
  /-- Operational cycle step `P(second) ≃ third`. -/
  secondToThird : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) second).name third.name
  /-- Operational cycle step `P(third) ≃ first`. -/
  thirdToFirst : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) third).name first.name

constructive_injectivity ThreeCycleSteps

set_option genInjectivity false in
/-- Minimal validated input for the constructive period-three theorem.

Retains the original rational polynomial `P` and three original admitted
algebraic channels forming a three-cycle `first → second → third → first`,
requiring only operational realness of `first` and distinctness `first ≠ second`.
No enclosing interval or self-map range hypothesis is needed.
-/
structure Input where
  /-- The original rational polynomial in ascending coefficient order. -/
  polynomial : CoefficientPolynomial
  /-- First cycle channel and its algebraic sidecar. -/
  first : OwnedChannel
  /-- Second cycle channel and its algebraic sidecar. -/
  second : OwnedChannel
  /-- Third cycle channel and its algebraic sidecar. -/
  third : OwnedChannel
  /-- Operational realness of the first cycle channel. -/
  firstReal : NamedEquivalent first.channel.name first.channel.conj.name
  /-- Operational cycle steps `first → second → third → first`. -/
  steps : ThreeCycleSteps polynomial first.channel second.channel third.channel
  /-- Operational distinctness of the first and second cycle channels. -/
  firstSecondDistinct : ¬ Nonempty (NamedEquivalent first.channel.name second.channel.name)

constructive_injectivity Input

namespace Input

/-- Derived operational realness of the second cycle channel via rational-polynomial evaluation. -/
def secondReal (input : Input) : NamedEquivalent input.second.channel.name input.second.channel.conj.name :=
  realOfStep input.polynomial input.firstReal input.steps.firstToSecond

/-- Derived operational realness of the third cycle channel via rational-polynomial evaluation. -/
def thirdReal (input : Input) : NamedEquivalent input.third.channel.name input.third.channel.conj.name :=
  realOfStep input.polynomial input.secondReal input.steps.secondToThird

/-- Derived operational distinctness of the first and third cycle channels. -/
theorem firstThirdDistinct (input : Input) :
    ¬ Nonempty (NamedEquivalent input.first.channel.name input.third.channel.name) :=
  firstThirdDistinct_of_cycle input.steps.firstToSecond input.steps.thirdToFirst input.firstSecondDistinct

/-- Derived operational distinctness of the second and third cycle channels. -/
theorem secondThirdDistinct (input : Input) :
    ¬ Nonempty (NamedEquivalent input.second.channel.name input.third.channel.name) :=
  secondThirdDistinct_of_cycle input.steps.secondToThird input.steps.thirdToFirst input.firstSecondDistinct

/-- Construct validated input from a single admitted real channel `first` with `P^[3](first) ≃ first`
and `first ≠ P(first)`.

Computes and retains the algebraic Horner sidecars of `P(first)` and `P(P(first))`
without requiring any enclosing interval or self-map certificate.
-/
def ofStart (polynomial : CoefficientPolynomial)
    (first : CoherentNamed) (firstOwner : Sidecar first)
    (firstReal : NamedEquivalent first.name first.conj.name)
    (thirdStep : NamedEquivalent
      (Horner.polynomialEval (gaussianTable polynomial)
        (Horner.polynomialEval (gaussianTable polynomial)
          (Horner.polynomialEval (gaussianTable polynomial) first))).name first.name)
    (firstSecondDistinct : ¬ Nonempty (NamedEquivalent first.name
      (Horner.polynomialEval (gaussianTable polynomial) first).name)) : Input :=
  let eval1 := Horner.AlgebraicInput.evaluate firstOwner (gaussianTable polynomial)
  let second := Horner.polynomialEval (gaussianTable polynomial) first
  let eval2 := Horner.AlgebraicInput.evaluate eval1.output (gaussianTable polynomial)
  let third := Horner.polynomialEval (gaussianTable polynomial) second
  { polynomial := polynomial
    first := ⟨first, firstOwner⟩
    second := ⟨second, eval1.output⟩
    third := ⟨third, eval2.output⟩
    firstReal := firstReal
    steps := ⟨NamedEquivalent.refl second.name, NamedEquivalent.refl third.name, thirdStep⟩
    firstSecondDistinct := firstSecondDistinct }

/-- `Input.ofStart` retains the supplied starting channel as `first.channel`. -/
theorem ofStart_first (polynomial : CoefficientPolynomial)
    (first : CoherentNamed) (firstOwner : Sidecar first)
    (firstReal : NamedEquivalent first.name first.conj.name)
    (thirdStep : NamedEquivalent
      (Horner.polynomialEval (gaussianTable polynomial)
        (Horner.polynomialEval (gaussianTable polynomial)
          (Horner.polynomialEval (gaussianTable polynomial) first))).name first.name)
    (firstSecondDistinct : ¬ Nonempty (NamedEquivalent first.name
      (Horner.polynomialEval (gaussianTable polynomial) first).name)) :
    (ofStart polynomial first firstOwner firstReal thirdStep firstSecondDistinct).first.channel = first := by
  unfold ofStart
  rfl

/-- The distinct three-cycle forces the original polynomial to have degree at least two. -/
theorem degree (input : Input) : 2 ≤ (Ascending.ofAscending input.polynomial).natDegree :=
  degree_of_three_cycle input.polynomial input.first.channel input.second.channel input.third.channel
    input.steps.firstToSecond input.steps.secondToThird input.steps.thirdToFirst
    (fun ⟨same⟩ => input.firstSecondDistinct ⟨same.symm⟩)

/-- Every positive return polynomial `Q_n = P^[n] - X` of a validated input is nonzero. -/
theorem returnNonzero (input : Input) (period : Nat) (positive : 0 < period) :
    (Ascending.ofAscending (returnAscending input.polynomial period)).isZero = false :=
  returnAscending_nonzero input.polynomial input.first.channel input.second.channel input.third.channel
    input.steps.firstToSecond input.steps.secondToThird input.steps.thirdToFirst
    (fun ⟨same⟩ => input.firstSecondDistinct ⟨same.symm⟩) period positive

/-- Sort the original three-cycle and build its oriented endpoint-cover graph. -/
def cover (input : Input) :
    ThreeCycleCover.Result input.first.owner input.second.owner input.third.owner
      input.firstReal input.secondReal input.thirdReal (gaussianTable input.polynomial)
      input.steps.firstToSecond input.steps.secondToThird input.steps.thirdToFirst
      input.firstSecondDistinct :=
  ThreeCycleCover.build input.first.owner input.second.owner input.third.owner
    input.firstReal input.secondReal input.thirdReal (gaussianTable input.polynomial)
    input.steps.firstToSecond input.steps.secondToThird input.steps.thirdToFirst
    input.firstSecondDistinct

/-- Read the original algebraic sidecar at any of the three original cycle owner indices. -/
def ownerAt (input : Input) (index : Fin 3) :
    Sidecar (Sidecar.threeChannels input.first.channel input.second.channel input.third.channel index) :=
  Fin.casesDependent
    (motive := fun i =>
      Sidecar (Sidecar.threeChannels input.first.channel input.second.channel input.third.channel i))
    input.first.owner
    (Fin.casesDependent
      (motive := fun i =>
        Sidecar (Sidecar.threeChannels input.first.channel input.second.channel input.third.channel i.succ))
      input.second.owner (fun _ => input.third.owner)) index

/-- Read the operational realness witness at any of the three original cycle owner indices. -/
def realAt (input : Input) (index : Fin 3) :
    NamedEquivalent
      (Sidecar.threeChannels input.first.channel input.second.channel input.third.channel index).name
      (Sidecar.threeChannels input.first.channel input.second.channel input.third.channel index).conj.name :=
  Fin.casesDependent
    (motive := fun i =>
      NamedEquivalent
        (Sidecar.threeChannels input.first.channel input.second.channel input.third.channel i).name
        (Sidecar.threeChannels input.first.channel input.second.channel input.third.channel i).conj.name)
    input.firstReal
    (Fin.casesDependent
      (motive := fun i =>
        NamedEquivalent
          (Sidecar.threeChannels input.first.channel input.second.channel input.third.channel i.succ).name
          (Sidecar.threeChannels input.first.channel input.second.channel input.third.channel i.succ).conj.name)
      input.secondReal (fun _ => input.thirdReal)) index

end Input

set_option genInjectivity false in
/-- Sorted convex-hull endpoints `[lower, upper]` of the three-cycle channels. -/
structure ThreeCycleHull (input : Input) where
  /-- Index of the minimum sorted three-cycle channel. -/
  lowerIndex : Fin 3
  /-- Index of the maximum sorted three-cycle channel. -/
  upperIndex : Fin 3
  /-- Minimum sorted three-cycle channel. -/
  lower : CoherentNamed
  /-- Maximum sorted three-cycle channel. -/
  upper : CoherentNamed
  /-- Exact identity of `lower` with the sorted minimum cycle channel. -/
  lower_eq : lower = Sidecar.threeChannels input.first.channel input.second.channel input.third.channel lowerIndex
  /-- Exact identity of `upper` with the sorted maximum cycle channel. -/
  upper_eq : upper = Sidecar.threeChannels input.first.channel input.second.channel input.third.channel upperIndex
  /-- Strict ordering `lower < upper`. -/
  order : Strict lower upper

constructive_injectivity ThreeCycleHull

set_option genInjectivity false in
/-- Weak containment witnesses placing both subintervals `a` and `b` inside `[hullLower, hullUpper]`. -/
structure RegionHullBounds (hullLower hullUpper : CoherentNamed) (a b : OwnedInterval) where
  /-- Weak lower hull bound for `A`. -/
  aLower : Weak hullLower a.left
  /-- Weak upper hull bound for `A`. -/
  aUpper : Weak a.right hullUpper
  /-- Weak lower hull bound for `B`. -/
  bLower : Weak hullLower b.left
  /-- Weak upper hull bound for `B`. -/
  bUpper : Weak b.right hullUpper

constructive_injectivity RegionHullBounds

set_option genInjectivity false in
/-- Endpoint covering graph `A → B`, `B → A`, `B → B` for `polynomial` on intervals `a` and `b`. -/
structure EndpointCoverGraph (polynomial : CoefficientPolynomial)
    (a b : OwnedInterval) where
  /-- Endpoint covering `A → B`. -/
  aToB : Covers (gaussianTable polynomial) a.left a.right b.left b.right
  /-- Endpoint covering `B → A`. -/
  bToA : Covers (gaussianTable polynomial) b.left b.right a.left a.right
  /-- Endpoint covering `B → B`. -/
  bToB : Covers (gaussianTable polynomial) b.left b.right b.left b.right

constructive_injectivity EndpointCoverGraph

set_option genInjectivity false in
/-- Oriented covering-graph regions `A` and `B` and three-cycle convex hull derived from a validated input.

Retains the sorted convex-hull endpoints `hull.lower < hull.upper`, both owned
subintervals `A` and `B` inside `[hull.lower, hull.upper]`, the three endpoint
covers `A → B`, `B → A`, `B → B`, and the shared-boundary exclusion data.
-/
structure CoveringRegions (input : Input) where
  /-- Sorted convex hull `[lower, upper]` of the three-cycle channels. -/
  hull : ThreeCycleHull input
  /-- The region `A` containing the base `x_0` for periods `n ≥ 2`. -/
  a : OwnedInterval
  /-- The region `B` containing all earlier positive iterates `1 ≤ k < n`. -/
  b : OwnedInterval
  /-- Weak containment of `A` and `B` inside `[hull.lower, hull.upper]`. -/
  hullBounds : RegionHullBounds hull.lower hull.upper a b
  /-- Endpoint covering graph `A → B`, `B → A`, and `B → B`. -/
  covers : EndpointCoverGraph input.polynomial a b
  /-- Shared-boundary exclusion data placing `P^[2](b)` strictly on the `A` side. -/
  boundary : SharedBoundaryData input.polynomial a b

constructive_injectivity CoveringRegions

namespace CoveringRegions

/-- Build the oriented covering regions `A` and `B` directly from a sorted three-cycle cover. -/
def ofCover (input : Input)
    (covered : ThreeCycleCover.Result input.first.owner input.second.owner input.third.owner
      input.firstReal input.secondReal input.thirdReal (gaussianTable input.polynomial)
      input.steps.firstToSecond input.steps.secondToThird input.steps.thirdToFirst
      input.firstSecondDistinct) :
    CoveringRegions input := by
  let sorted := covered.sorted
  let low := Sidecar.threeChannels input.first.channel input.second.channel input.third.channel sorted.lower
  let mid := Sidecar.threeChannels input.first.channel input.second.channel input.third.channel sorted.middle
  let hi := Sidecar.threeChannels input.first.channel input.second.channel input.third.channel sorted.upper
  let lowMid : OwnedInterval :=
    ⟨low, mid, input.ownerAt sorted.lower, input.ownerAt sorted.middle,
      input.realAt sorted.lower, input.realAt sorted.middle, sorted.lower_middle⟩
  let midHi : OwnedInterval :=
    ⟨mid, hi, input.ownerAt sorted.middle, input.ownerAt sorted.upper,
      input.realAt sorted.middle, input.realAt sorted.upper, sorted.middle_upper⟩
  let hullOrd : Strict low hi := sorted.lower_middle.trans sorted.middle_upper
  cases covered.graph with
  | inl fwd =>
    let lowToMid := imageTo (gaussianTable input.polynomial)
      input.first.channel input.second.channel input.third.channel
      input.steps.firstToSecond input.steps.secondToThird input.steps.thirdToFirst
      sorted.lower sorted.middle fwd.lower_next
    let midToHi := imageTo (gaussianTable input.polynomial)
      input.first.channel input.second.channel input.third.channel
      input.steps.firstToSecond input.steps.secondToThird input.steps.thirdToFirst
      sorted.middle sorted.upper fwd.middle_next
    let hiToLow := imageTo (gaussianTable input.polynomial)
      input.first.channel input.second.channel input.third.channel
      input.steps.firstToSecond input.steps.secondToThird input.steps.thirdToFirst
      sorted.upper sorted.lower fwd.upper_next
    let boundary : SharedBoundaryData input.polynomial lowMid midHi :=
      .forward rfl hi low midToHi hiToLow sorted.lower_middle
    exact
      { hull :=
          { lowerIndex := sorted.lower
            upperIndex := sorted.upper
            lower := low
            upper := hi
            lower_eq := rfl
            upper_eq := rfl
            order := hullOrd }
        a := lowMid
        b := midHi
        hullBounds :=
          { aLower := .inr (NamedEquivalent.refl low.name)
            aUpper := .inl sorted.middle_upper
            bLower := .inl sorted.lower_middle
            bUpper := .inr (NamedEquivalent.refl hi.name) }
        covers :=
          { aToB := fwd.graph.aToB lowToMid
            bToA := fwd.graph.bToA
            bToB := fwd.graph.bToB }
        boundary := boundary }
  | inr rev =>
    let hiToMid := imageTo (gaussianTable input.polynomial)
      input.first.channel input.second.channel input.third.channel
      input.steps.firstToSecond input.steps.secondToThird input.steps.thirdToFirst
      sorted.upper sorted.middle rev.upper_next
    let midToLow := imageTo (gaussianTable input.polynomial)
      input.first.channel input.second.channel input.third.channel
      input.steps.firstToSecond input.steps.secondToThird input.steps.thirdToFirst
      sorted.middle sorted.lower rev.middle_next
    let lowToHi := imageTo (gaussianTable input.polynomial)
      input.first.channel input.second.channel input.third.channel
      input.steps.firstToSecond input.steps.secondToThird input.steps.thirdToFirst
      sorted.lower sorted.upper rev.lower_next
    let boundary : SharedBoundaryData input.polynomial midHi lowMid :=
      .reverse rfl low hi midToLow lowToHi sorted.middle_upper
    exact
      { hull :=
          { lowerIndex := sorted.lower
            upperIndex := sorted.upper
            lower := low
            upper := hi
            lower_eq := rfl
            upper_eq := rfl
            order := hullOrd }
        a := midHi
        b := lowMid
        hullBounds :=
          { aLower := .inl sorted.lower_middle
            aUpper := .inr (NamedEquivalent.refl hi.name)
            bLower := .inr (NamedEquivalent.refl low.name)
            bUpper := .inl sorted.middle_upper }
        covers :=
          { aToB := rev.graph.aToB hiToMid
            bToA := rev.graph.bToA
            bToB := rev.graph.bToB }
        boundary := boundary }

/-- Build the oriented covering regions directly from a validated input. -/
def ofInput (input : Input) : CoveringRegions input :=
  ofCover input input.cover

/-- Endpoint equations of `CoveringRegions.ofCover` in the forward orientation (`A = [low, mid]`, `B = [mid, hi]`). -/
theorem ofCover_forward (input : Input)
    (covered : ThreeCycleCover.Result input.first.owner input.second.owner input.third.owner
      input.firstReal input.secondReal input.thirdReal (gaussianTable input.polynomial)
      input.steps.firstToSecond input.steps.secondToThird input.steps.thirdToFirst
      input.firstSecondDistinct)
    {fwd : ForwardCase (gaussianTable input.polynomial)
      input.steps.firstToSecond input.steps.secondToThird input.steps.thirdToFirst covered.sorted}
    (hGraph : covered.graph = .inl fwd) :
    (ofCover input covered).a.left =
        Sidecar.threeChannels input.first.channel input.second.channel input.third.channel covered.sorted.lower ∧
      (ofCover input covered).a.right =
        Sidecar.threeChannels input.first.channel input.second.channel input.third.channel covered.sorted.middle ∧
      (ofCover input covered).b.left =
        Sidecar.threeChannels input.first.channel input.second.channel input.third.channel covered.sorted.middle ∧
      (ofCover input covered).b.right =
        Sidecar.threeChannels input.first.channel input.second.channel input.third.channel covered.sorted.upper := by
  revert fwd hGraph
  cases covered with
  | mk sorted _ graph =>
    cases graph with
    | inl _ => intro _ _; unfold ofCover; exact ⟨rfl, rfl, rfl, rfl⟩
    | inr _ => intro _ h; cases h

/-- Endpoint equations of `CoveringRegions.ofCover` in the reverse orientation (`A = [mid, hi]`, `B = [low, mid]`). -/
theorem ofCover_reverse (input : Input)
    (covered : ThreeCycleCover.Result input.first.owner input.second.owner input.third.owner
      input.firstReal input.secondReal input.thirdReal (gaussianTable input.polynomial)
      input.steps.firstToSecond input.steps.secondToThird input.steps.thirdToFirst
      input.firstSecondDistinct)
    {rev : ReverseCase (gaussianTable input.polynomial)
      input.steps.firstToSecond input.steps.secondToThird input.steps.thirdToFirst covered.sorted}
    (hGraph : covered.graph = .inr rev) :
    (ofCover input covered).a.left =
        Sidecar.threeChannels input.first.channel input.second.channel input.third.channel covered.sorted.middle ∧
      (ofCover input covered).a.right =
        Sidecar.threeChannels input.first.channel input.second.channel input.third.channel covered.sorted.upper ∧
      (ofCover input covered).b.left =
        Sidecar.threeChannels input.first.channel input.second.channel input.third.channel covered.sorted.lower ∧
      (ofCover input covered).b.right =
        Sidecar.threeChannels input.first.channel input.second.channel input.third.channel covered.sorted.middle := by
  revert rev hGraph
  cases covered with
  | mk sorted _ graph =>
    cases graph with
    | inl _ => intro _ h; cases h
    | inr _ => intro _ _; unfold ofCover; exact ⟨rfl, rfl, rfl, rfl⟩

end CoveringRegions

/-- Derive operational distinctness from a strict real-order certificate. -/
private theorem distinctOfStrict {first second : CoherentNamed}
    (ordered : Strict first second ⊕ Strict second first) :
    ¬ Nonempty (NamedEquivalent first.name second.name) := by
  intro equivalent
  cases equivalent with
  | intro same =>
    cases ordered with
    | inl forward => exact ((forward.replaceFirst same).2.val).false_of_self
    | inr reverse => exact ((reverse.replaceSecond same).2.val).false_of_self

set_option genInjectivity false in
/-- Typed outcome of checking raw period-three inputs before orbit construction.

Every failure branch carries an explicit constructive witness of the violated
condition (zero period or an operational equivalence `first ≃ second`).
-/
inductive RawCheckOutcome (period : Nat) (first second : CoherentNamed) : Type 2 where
  /-- The requested period is zero. -/
  | invalidPeriodZero (zero : period = 0) :
      RawCheckOutcome period first second
  /-- The first and second cycle channels are operationally equivalent (collapsing the three-cycle). -/
  | repeatedFirstSecond (equal : NamedEquivalent first.name second.name) :
      RawCheckOutcome period first second
  /-- All checks passed, yielding a positive period witness and validated `Input`. -/
  | valid (positive : 0 < period) (input : Input) :
      RawCheckOutcome period first second

constructive_injectivity RawCheckOutcome

/-- Validate raw period-three inputs, returning a typed invalidity certificate or validated `Input`.

Checks positivity of the requested period and operational distinctness `first ≠ second`
via `Sidecar.compareOrder` (automatically deriving realness of `second` and `third` and
the remaining pairwise distinctnesses from the three-cycle).
-/
def checkRaw (period : Nat) (polynomial : CoefficientPolynomial)
    (first second third : CoherentNamed)
    (firstOwner : Sidecar first) (secondOwner : Sidecar second) (thirdOwner : Sidecar third)
    (firstReal : NamedEquivalent first.name first.conj.name)
    (firstStep : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) first).name second.name)
    (secondStep : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) second).name third.name)
    (thirdStep : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) third).name first.name) :
    RawCheckOutcome period first second :=
  match period with
  | 0 => .invalidPeriodZero rfl
  | k + 1 =>
    let secondReal := realOfStep polynomial firstReal firstStep
    let cmp12 := Sidecar.compareOrder firstOwner secondOwner firstReal secondReal
    match cmp12.order with
    | .inl eq12 => .repeatedFirstSecond eq12
    | .inr ord12 =>
      let validated : Input :=
        { polynomial := polynomial
          first := ⟨first, firstOwner⟩
          second := ⟨second, secondOwner⟩
          third := ⟨third, thirdOwner⟩
          firstReal := firstReal
          steps := ⟨firstStep, secondStep, thirdStep⟩
          firstSecondDistinct := distinctOfStrict ord12 }
      .valid (Nat.zero_lt_succ k) validated

end Purelib.Dynamics.Interval
end
