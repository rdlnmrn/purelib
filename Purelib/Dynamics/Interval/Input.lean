module

public import Purelib.Dynamics.Interval.ThreeCycleCover
public import Purelib.Dynamics.Interval.PeriodWord
public import Purelib.Polynomial.Ascending.Rational.Iteration.Return
public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.AlgebraicInput
public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.AlgebraicInput.RealSign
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
private def realOfStep (polynomial : Ascending.Rational.Basic.CoefficientPolynomial)
    {source target : CoherentNamed} (sourceReal : NamedEquivalent source.name source.conj.name)
    (step : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) source).name target.name) :
    NamedEquivalent target.name target.conj.name :=
  let outReal := Horner.AlgebraicInput.RealSign.outputReal (Ascending.ofAscending polynomial) source sourceReal
  step.symm.trans (outReal.trans (CoherentNamed.conj_respects step))

set_option genInjectivity false in
/-- Minimal validated input for the constructive period-three theorem.

Retains the original rational polynomial `P` and three original admitted
algebraic channels forming a three-cycle `first → second → third → first`,
requiring only operational realness of `first` and distinctness `first ≠ second`.
No enclosing interval or self-map range hypothesis is needed.
-/
structure Input where
  /-- The original rational polynomial in ascending coefficient order. -/
  polynomial : Ascending.Rational.Basic.CoefficientPolynomial
  /-- First cycle channel. -/
  first : CoherentNamed
  /-- Second cycle channel. -/
  second : CoherentNamed
  /-- Third cycle channel. -/
  third : CoherentNamed
  /-- Original algebraic sidecar of the first cycle channel. -/
  firstOwner : Sidecar first
  /-- Original algebraic sidecar of the second cycle channel. -/
  secondOwner : Sidecar second
  /-- Original algebraic sidecar of the third cycle channel. -/
  thirdOwner : Sidecar third
  /-- Operational realness of the first cycle channel. -/
  firstReal : NamedEquivalent first.name first.conj.name
  /-- Operational cycle step `P(first) ≃ second`. -/
  firstStep : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) first).name second.name
  /-- Operational cycle step `P(second) ≃ third`. -/
  secondStep : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) second).name third.name
  /-- Operational cycle step `P(third) ≃ first`. -/
  thirdStep : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) third).name first.name
  /-- Operational distinctness of the first and second cycle channels. -/
  firstSecondDistinct : ¬ Nonempty (NamedEquivalent first.name second.name)

constructive_injectivity Input

namespace Input

/-- Derived operational realness of the second cycle channel via rational-polynomial evaluation. -/
def secondReal (input : Input) : NamedEquivalent input.second.name input.second.conj.name :=
  realOfStep input.polynomial input.firstReal input.firstStep

/-- Derived operational realness of the third cycle channel via rational-polynomial evaluation. -/
def thirdReal (input : Input) : NamedEquivalent input.third.name input.third.conj.name :=
  realOfStep input.polynomial input.secondReal input.secondStep

/-- Derived operational distinctness of the first and third cycle channels. -/
theorem firstThirdDistinct (input : Input) :
    ¬ Nonempty (NamedEquivalent input.first.name input.third.name) :=
  firstThirdDistinct_of_cycle input.firstStep input.thirdStep input.firstSecondDistinct

/-- Derived operational distinctness of the second and third cycle channels. -/
theorem secondThirdDistinct (input : Input) :
    ¬ Nonempty (NamedEquivalent input.second.name input.third.name) :=
  secondThirdDistinct_of_cycle input.secondStep input.thirdStep input.firstSecondDistinct

/-- Construct validated input from a single admitted real channel `first` with `P^[3](first) ≃ first`
and `first ≠ P(first)`.

Computes and retains the algebraic Horner sidecars of `P(first)` and `P(P(first))`
without requiring any enclosing interval or self-map certificate.
-/
def ofStart (polynomial : Ascending.Rational.Basic.CoefficientPolynomial)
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
    first := first
    second := second
    third := third
    firstOwner := firstOwner
    secondOwner := eval1.output
    thirdOwner := eval2.output
    firstReal := firstReal
    firstStep := NamedEquivalent.refl second.name
    secondStep := NamedEquivalent.refl third.name
    thirdStep := thirdStep
    firstSecondDistinct := firstSecondDistinct }

/-- `Input.ofStart` retains the supplied starting channel as `first`. -/
theorem ofStart_first (polynomial : Ascending.Rational.Basic.CoefficientPolynomial)
    (first : CoherentNamed) (firstOwner : Sidecar first)
    (firstReal : NamedEquivalent first.name first.conj.name)
    (thirdStep : NamedEquivalent
      (Horner.polynomialEval (gaussianTable polynomial)
        (Horner.polynomialEval (gaussianTable polynomial)
          (Horner.polynomialEval (gaussianTable polynomial) first))).name first.name)
    (firstSecondDistinct : ¬ Nonempty (NamedEquivalent first.name
      (Horner.polynomialEval (gaussianTable polynomial) first).name)) :
    (ofStart polynomial first firstOwner firstReal thirdStep firstSecondDistinct).first = first := by
  unfold ofStart
  rfl

/-- The distinct three-cycle forces the original polynomial to have degree at least two. -/
theorem degree (input : Input) : 2 ≤ (Ascending.ofAscending input.polynomial).natDegree :=
  degree_of_three_cycle input.polynomial input.first input.second input.third
    input.firstStep input.secondStep input.thirdStep
    (fun ⟨same⟩ => input.firstSecondDistinct ⟨same.symm⟩)

/-- Every positive return polynomial `Q_n = P^[n] - X` of a validated input is nonzero. -/
theorem returnNonzero (input : Input) (period : Nat) (positive : 0 < period) :
    (Ascending.ofAscending (returnAscending input.polynomial period)).isZero = false :=
  returnAscending_nonzero input.polynomial input.first input.second input.third
    input.firstStep input.secondStep input.thirdStep
    (fun ⟨same⟩ => input.firstSecondDistinct ⟨same.symm⟩) period positive

/-- Sort the original three-cycle and build its oriented endpoint-cover graph. -/
def cover (input : Input) :
    ThreeCycleCover.Result input.firstOwner input.secondOwner input.thirdOwner
      input.firstReal input.secondReal input.thirdReal (gaussianTable input.polynomial)
      input.firstStep input.secondStep input.thirdStep input.firstSecondDistinct :=
  ThreeCycleCover.build input.firstOwner input.secondOwner input.thirdOwner
    input.firstReal input.secondReal input.thirdReal (gaussianTable input.polynomial)
    input.firstStep input.secondStep input.thirdStep input.firstSecondDistinct

/-- Read the original algebraic sidecar at any of the three original cycle owner indices. -/
def ownerAt (input : Input) (index : Fin 3) :
    Sidecar (Sidecar.threeChannels input.first input.second input.third index) :=
  Fin.casesDependent
    (motive := fun i => Sidecar (Sidecar.threeChannels input.first input.second input.third i))
    input.firstOwner
    (Fin.casesDependent
      (motive := fun i => Sidecar (Sidecar.threeChannels input.first input.second input.third i.succ))
      input.secondOwner (fun _ => input.thirdOwner)) index

/-- Read the operational realness witness at any of the three original cycle owner indices. -/
def realAt (input : Input) (index : Fin 3) :
    NamedEquivalent (Sidecar.threeChannels input.first input.second input.third index).name
      (Sidecar.threeChannels input.first input.second input.third index).conj.name :=
  Fin.casesDependent
    (motive := fun i =>
      NamedEquivalent (Sidecar.threeChannels input.first input.second input.third i).name
        (Sidecar.threeChannels input.first input.second input.third i).conj.name)
    input.firstReal
    (Fin.casesDependent
      (motive := fun i =>
        NamedEquivalent (Sidecar.threeChannels input.first input.second input.third i.succ).name
          (Sidecar.threeChannels input.first input.second input.third i.succ).conj.name)
      input.secondReal (fun _ => input.thirdReal)) index

end Input

set_option genInjectivity false in
/-- Oriented covering-graph regions `A` and `B` and three-cycle convex hull derived from a validated input.

Retains the sorted convex-hull endpoints `hullLower < hullUpper`, both owned
subintervals `A` and `B` inside `[hullLower, hullUpper]`, the three endpoint
covers `A → B`, `B → A`, `B → B`, and the shared-boundary exclusion data.
-/
structure CoveringRegions (input : Input) where
  /-- Index of the minimum sorted three-cycle channel. -/
  hullLowerIndex : Fin 3
  /-- Index of the maximum sorted three-cycle channel. -/
  hullUpperIndex : Fin 3
  /-- Minimum sorted three-cycle channel. -/
  hullLower : CoherentNamed
  /-- Maximum sorted three-cycle channel. -/
  hullUpper : CoherentNamed
  /-- Exact identity of `hullLower` with the sorted minimum cycle channel. -/
  hullLower_eq : hullLower = Sidecar.threeChannels input.first input.second input.third hullLowerIndex
  /-- Exact identity of `hullUpper` with the sorted maximum cycle channel. -/
  hullUpper_eq : hullUpper = Sidecar.threeChannels input.first input.second input.third hullUpperIndex
  /-- Strict ordering `hullLower < hullUpper`. -/
  hullOrder : Strict hullLower hullUpper
  /-- The region `A` containing the base `x_0` for periods `n ≥ 2`. -/
  a : OwnedInterval
  /-- The region `B` containing all earlier positive iterates `1 ≤ k < n`. -/
  b : OwnedInterval
  /-- Weak lower hull bound for `A`. -/
  aLowerHull : Weak hullLower a.left
  /-- Weak upper hull bound for `A`. -/
  aUpperHull : Weak a.right hullUpper
  /-- Weak lower hull bound for `B`. -/
  bLowerHull : Weak hullLower b.left
  /-- Weak upper hull bound for `B`. -/
  bUpperHull : Weak b.right hullUpper
  /-- Endpoint covering `A → B`. -/
  aToB : Covers (gaussianTable input.polynomial) a.left a.right b.left b.right
  /-- Endpoint covering `B → A`. -/
  bToA : Covers (gaussianTable input.polynomial) b.left b.right a.left a.right
  /-- Endpoint covering `B → B`. -/
  bToB : Covers (gaussianTable input.polynomial) b.left b.right b.left b.right
  /-- Shared-boundary exclusion data placing `P^[2](b)` strictly on the `A` side. -/
  boundary : SharedBoundaryData input.polynomial a b

constructive_injectivity CoveringRegions

namespace CoveringRegions

/-- Build the oriented covering regions `A` and `B` directly from a sorted three-cycle cover. -/
def ofCover (input : Input)
    (covered : ThreeCycleCover.Result input.firstOwner input.secondOwner input.thirdOwner
      input.firstReal input.secondReal input.thirdReal (gaussianTable input.polynomial)
      input.firstStep input.secondStep input.thirdStep input.firstSecondDistinct) :
    CoveringRegions input := by
  let sorted := covered.sorted
  let low := Sidecar.threeChannels input.first input.second input.third sorted.lower
  let mid := Sidecar.threeChannels input.first input.second input.third sorted.middle
  let hi := Sidecar.threeChannels input.first input.second input.third sorted.upper
  let lowMid : OwnedInterval :=
    ⟨low, mid, input.ownerAt sorted.lower, input.ownerAt sorted.middle,
      input.realAt sorted.lower, input.realAt sorted.middle, sorted.lower_middle⟩
  let midHi : OwnedInterval :=
    ⟨mid, hi, input.ownerAt sorted.middle, input.ownerAt sorted.upper,
      input.realAt sorted.middle, input.realAt sorted.upper, sorted.middle_upper⟩
  let hullOrd : Strict low hi := sorted.lower_middle.trans sorted.middle_upper
  cases covered.graph with
  | inl fwd =>
    let lowToMid := imageTo (gaussianTable input.polynomial) input.first input.second input.third
      input.firstStep input.secondStep input.thirdStep sorted.lower sorted.middle fwd.lower_next
    let midToHi := imageTo (gaussianTable input.polynomial) input.first input.second input.third
      input.firstStep input.secondStep input.thirdStep sorted.middle sorted.upper fwd.middle_next
    let hiToLow := imageTo (gaussianTable input.polynomial) input.first input.second input.third
      input.firstStep input.secondStep input.thirdStep sorted.upper sorted.lower fwd.upper_next
    let boundary : SharedBoundaryData input.polynomial lowMid midHi :=
      .forward rfl hi low midToHi hiToLow sorted.lower_middle
    exact
      { hullLowerIndex := sorted.lower
        hullUpperIndex := sorted.upper
        hullLower := low
        hullUpper := hi
        hullLower_eq := rfl
        hullUpper_eq := rfl
        hullOrder := hullOrd
        a := lowMid
        b := midHi
        aLowerHull := .inr (NamedEquivalent.refl low.name)
        aUpperHull := .inl sorted.middle_upper
        bLowerHull := .inl sorted.lower_middle
        bUpperHull := .inr (NamedEquivalent.refl hi.name)
        aToB := fwd.graph.aToB lowToMid
        bToA := fwd.graph.bToA
        bToB := fwd.graph.bToB
        boundary := boundary }
  | inr rev =>
    let hiToMid := imageTo (gaussianTable input.polynomial) input.first input.second input.third
      input.firstStep input.secondStep input.thirdStep sorted.upper sorted.middle rev.upper_next
    let midToLow := imageTo (gaussianTable input.polynomial) input.first input.second input.third
      input.firstStep input.secondStep input.thirdStep sorted.middle sorted.lower rev.middle_next
    let lowToHi := imageTo (gaussianTable input.polynomial) input.first input.second input.third
      input.firstStep input.secondStep input.thirdStep sorted.lower sorted.upper rev.lower_next
    let boundary : SharedBoundaryData input.polynomial midHi lowMid :=
      .reverse rfl low hi midToLow lowToHi sorted.middle_upper
    exact
      { hullLowerIndex := sorted.lower
        hullUpperIndex := sorted.upper
        hullLower := low
        hullUpper := hi
        hullLower_eq := rfl
        hullUpper_eq := rfl
        hullOrder := hullOrd
        a := midHi
        b := lowMid
        aLowerHull := .inl sorted.lower_middle
        aUpperHull := .inr (NamedEquivalent.refl hi.name)
        bLowerHull := .inr (NamedEquivalent.refl low.name)
        bUpperHull := .inl sorted.middle_upper
        aToB := rev.graph.aToB hiToMid
        bToA := rev.graph.bToA
        bToB := rev.graph.bToB
        boundary := boundary }

/-- Build the oriented covering regions directly from a validated input. -/
def ofInput (input : Input) : CoveringRegions input :=
  ofCover input input.cover

/-- Endpoint equations of `CoveringRegions.ofCover` in the forward orientation (`A = [low, mid]`, `B = [mid, hi]`). -/
theorem ofCover_forward (input : Input)
    (covered : ThreeCycleCover.Result input.firstOwner input.secondOwner input.thirdOwner
      input.firstReal input.secondReal input.thirdReal (gaussianTable input.polynomial)
      input.firstStep input.secondStep input.thirdStep input.firstSecondDistinct)
    {fwd : ForwardCase (gaussianTable input.polynomial)
      input.firstStep input.secondStep input.thirdStep covered.sorted}
    (hGraph : covered.graph = .inl fwd) :
    (ofCover input covered).a.left =
        Sidecar.threeChannels input.first input.second input.third covered.sorted.lower ∧
      (ofCover input covered).a.right =
        Sidecar.threeChannels input.first input.second input.third covered.sorted.middle ∧
      (ofCover input covered).b.left =
        Sidecar.threeChannels input.first input.second input.third covered.sorted.middle ∧
      (ofCover input covered).b.right =
        Sidecar.threeChannels input.first input.second input.third covered.sorted.upper := by
  revert fwd hGraph
  cases covered with
  | mk sorted _ graph =>
    cases graph with
    | inl _ => intro _ _; unfold ofCover; exact ⟨rfl, rfl, rfl, rfl⟩
    | inr _ => intro _ h; cases h

/-- Endpoint equations of `CoveringRegions.ofCover` in the reverse orientation (`A = [mid, hi]`, `B = [low, mid]`). -/
theorem ofCover_reverse (input : Input)
    (covered : ThreeCycleCover.Result input.firstOwner input.secondOwner input.thirdOwner
      input.firstReal input.secondReal input.thirdReal (gaussianTable input.polynomial)
      input.firstStep input.secondStep input.thirdStep input.firstSecondDistinct)
    {rev : ReverseCase (gaussianTable input.polynomial)
      input.firstStep input.secondStep input.thirdStep covered.sorted}
    (hGraph : covered.graph = .inr rev) :
    (ofCover input covered).a.left =
        Sidecar.threeChannels input.first input.second input.third covered.sorted.middle ∧
      (ofCover input covered).a.right =
        Sidecar.threeChannels input.first input.second input.third covered.sorted.upper ∧
      (ofCover input covered).b.left =
        Sidecar.threeChannels input.first input.second input.third covered.sorted.lower ∧
      (ofCover input covered).b.right =
        Sidecar.threeChannels input.first input.second input.third covered.sorted.middle := by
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
def checkRaw (period : Nat) (polynomial : Ascending.Rational.Basic.CoefficientPolynomial)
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
          first := first
          second := second
          third := third
          firstOwner := firstOwner
          secondOwner := secondOwner
          thirdOwner := thirdOwner
          firstReal := firstReal
          firstStep := firstStep
          secondStep := secondStep
          thirdStep := thirdStep
          firstSecondDistinct := distinctOfStrict ord12 }
      .valid (Nat.zero_lt_succ k) validated

end Purelib.Dynamics.Interval
end
