module

public import Purelib.Dynamics.Interval.ThreeCycleCover
public import Purelib.Dynamics.Interval.Separation
public import Purelib.Polynomial.Ascending.Rational.Iteration.Return.Zero
public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.Orbit
import Purelib.Data.Fin
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Direct period-three orbit reusing the original three-cycle

When the requested period is three, the sorted original cycle supplies its
outer `A`-exclusive endpoint as the base without running a new root isolation
or manufacturing a `Q_3` site index. The actual Horner evaluation chain has
itinerary `A B B`, derives `Q_3`-zero directly, and retains positive
separations to both earlier iterates.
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
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Dynamics.Interval.EndpointCover
open Purelib.Dynamics.Interval.ThreeCycleCover

/-- Read the original algebraic sidecar at one of the three original cycle owner indices. -/
@[expose] def threeSidecars {first second third : CoherentNamed}
    (firstSidecar : Sidecar first) (secondSidecar : Sidecar second) (thirdSidecar : Sidecar third) :
    (index : Fin 3) → Sidecar (Sidecar.threeChannels first second third index) :=
  Fin.casesDependent
    (motive := fun index => Sidecar (Sidecar.threeChannels first second third index))
    firstSidecar
    (Fin.casesDependent
      (motive := fun index => Sidecar (Sidecar.threeChannels first second third index.succ))
      secondSidecar (fun _ => thirdSidecar))

/-- Read the original realness proof at one of the three original cycle owner indices. -/
@[expose] def threeReals {first second third : CoherentNamed}
    (firstReal : NamedEquivalent first.name first.conj.name)
    (secondReal : NamedEquivalent second.name second.conj.name)
    (thirdReal : NamedEquivalent third.name third.conj.name) :
    (index : Fin 3) →
      NamedEquivalent (Sidecar.threeChannels first second third index).name
        (Sidecar.threeChannels first second third index).conj.name :=
  Fin.casesDependent
    (motive := fun index =>
      NamedEquivalent (Sidecar.threeChannels first second third index).name
        (Sidecar.threeChannels first second third index).conj.name)
    firstReal
    (Fin.casesDependent
      (motive := fun index =>
        NamedEquivalent (Sidecar.threeChannels first second third index.succ).name
          (Sidecar.threeChannels first second third index.succ).conj.name)
      secondReal (fun _ => thirdReal))

/-- Read any original property indexed over the three original cycle channels. -/
@[expose] def threeProp {first second third : CoherentNamed}
    {P : CoherentNamed → Type _}
    (firstData : P first) (secondData : P second) (thirdData : P third) :
    (index : Fin 3) → P (Sidecar.threeChannels first second third index) :=
  Fin.casesDependent
    (motive := fun index => P (Sidecar.threeChannels first second third index))
    firstData
    (Fin.casesDependent
      (motive := fun index => P (Sidecar.threeChannels first second third index.succ))
      secondData (fun _ => thirdData))

set_option genInjectivity false in
/-- Cached period-three return table, operational `Q_3`-zero, return equivalence, and Horner orbit. -/
structure DirectThreeReturn (polynomial : CoefficientPolynomial)
    (base : CoherentNamed) where
  /-- The cached return polynomial table `Q_3 = P^[3] - X`. -/
  table : ReturnTable polynomial 3
  /-- The return table is computed once from the original polynomial. -/
  table_eq : table = returnTable polynomial 3
  /-- Operational `Q_3`-zero certificate derived directly from the three-cycle return. -/
  equation : NamedEquivalent (Horner.polynomialEval table.gaussian base).name (Coherence.exact 0).name
  /-- Operational return identity `P^[3](x_0) ≃ x_0`. -/
  returns : NamedEquivalent (iterateChannel polynomial 3 base).name base.name
  /-- The actual three-step Horner evaluation orbit `[x_0, x_1, x_2, x_3]`. -/
  orbit : Horner.Orbit (gaussianTable polynomial) base 3
  /-- The orbit is built directly from the original polynomial and base channel. -/
  orbit_eq : orbit = Horner.orbit (gaussianTable polynomial) base 3

set_option genInjectivity false in
/-- Visit equivalences and positive separations for the first two iterates of a direct three-cycle. -/
structure DirectThreeTracking (polynomial : CoefficientPolynomial)
    {first second third : CoherentNamed} (base : CoherentNamed) (middle outer : Fin 3) where
  /-- Operational agreement of `x_1` with the middle sorted cycle channel. -/
  firstVisit : NamedEquivalent (iterateChannel polynomial 1 base).name
    (Sidecar.threeChannels first second third middle).name
  /-- Operational agreement of `x_2` with the opposite outer sorted cycle channel. -/
  secondVisit : NamedEquivalent (iterateChannel polynomial 2 base).name
    (Sidecar.threeChannels first second third outer).name
  /-- Positive rational separation between `x_0` and `x_1`. -/
  separationOne : OrbitSeparation base (iterateChannel polynomial 1 base)
  /-- Positive rational separation between `x_0` and `x_2`. -/
  separationTwo : OrbitSeparation base (iterateChannel polynomial 2 base)

set_option genInjectivity false in
/-- Direct period-three orbit constructed by reusing the sorted original three-cycle.

The base channel is the outer endpoint belonging exclusively to `A` (`lower`
in the forward orientation, `upper` in the reverse orientation). Its original
algebraic sidecar is retained directly; `Q_3`-zero is derived from the three
cycle steps and `ReturnTable.zeroOfIterateEquivalent`.
-/
structure DirectThree (polynomial : CoefficientPolynomial)
    {first second third : CoherentNamed}
    (firstSidecar : Sidecar first) (secondSidecar : Sidecar second) (thirdSidecar : Sidecar third)
    (firstReal : NamedEquivalent first.name first.conj.name)
    (secondReal : NamedEquivalent second.name second.conj.name)
    (thirdReal : NamedEquivalent third.name third.conj.name)
    (firstStep : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) first).name second.name)
    (secondStep : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) second).name third.name)
    (thirdStep : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) third).name first.name)
    (firstSecondDistinct : ¬ Nonempty (NamedEquivalent first.name second.name))
    (cover : ThreeCycleCover.Result firstSidecar secondSidecar thirdSidecar firstReal secondReal thirdReal
      (gaussianTable polynomial) firstStep secondStep thirdStep firstSecondDistinct) where
  /-- The selected original owner index (lower in forward orientation, upper in reverse). -/
  ownerIndex : Fin 3
  /-- The selected base channel is that exact original cycle channel. -/
  base : CoherentNamed
  /-- Exact identity between `base` and the selected original cycle channel. -/
  base_eq : base = Sidecar.threeChannels first second third ownerIndex
  /-- The original algebraic owner retained without manufacturing a new site. -/
  baseOwner : Sidecar base
  /-- Operational realness of the retained base channel. -/
  baseReal : NamedEquivalent base.name base.conj.name
  /-- Cached return table, `Q_3`-zero, return identity, and three-step Horner orbit. -/
  ret : DirectThreeReturn polynomial base
  /-- Intermediate visit equivalences and positive separations for `x_1` and `x_2`. -/
  tracking : DirectThreeTracking polynomial (first := first) (second := second) (third := third) base
    cover.sorted.middle (match cover.graph with | .inl _ => cover.sorted.upper | .inr _ => cover.sorted.lower)

constructive_injectivity DirectThree

namespace DirectThree

/-- Construct the direct period-three orbit from the sorted three-cycle cover result. -/
def build (polynomial : CoefficientPolynomial)
    {first second third : CoherentNamed}
    (firstSidecar : Sidecar first) (secondSidecar : Sidecar second) (thirdSidecar : Sidecar third)
    (firstReal : NamedEquivalent first.name first.conj.name)
    (secondReal : NamedEquivalent second.name second.conj.name)
    (thirdReal : NamedEquivalent third.name third.conj.name)
    (firstStep : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) first).name second.name)
    (secondStep : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) second).name third.name)
    (thirdStep : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) third).name first.name)
    (firstSecondDistinct : ¬ Nonempty (NamedEquivalent first.name second.name))
    (cover : ThreeCycleCover.Result firstSidecar secondSidecar thirdSidecar firstReal secondReal thirdReal
      (gaussianTable polynomial) firstStep secondStep thirdStep firstSecondDistinct) :
    DirectThree polynomial firstSidecar secondSidecar thirdSidecar firstReal secondReal thirdReal
      firstStep secondStep thirdStep firstSecondDistinct cover := by
  let table := returnTable polynomial 3
  cases h : cover.graph with
  | inl fwd =>
    let base := Sidecar.threeChannels first second third cover.sorted.lower
    let mid := Sidecar.threeChannels first second third cover.sorted.middle
    let hi := Sidecar.threeChannels first second third cover.sorted.upper
    let baseOwner := threeSidecars firstSidecar secondSidecar thirdSidecar cover.sorted.lower
    let baseReal := threeReals firstReal secondReal thirdReal cover.sorted.lower
    let step1 : NamedEquivalent (iterateChannel polynomial 1 base).name mid.name :=
      imageTo (gaussianTable polynomial) first second third firstStep secondStep thirdStep
        cover.sorted.lower cover.sorted.middle fwd.lower_next
    let midToHi : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) mid).name hi.name :=
      imageTo (gaussianTable polynomial) first second third firstStep secondStep thirdStep
        cover.sorted.middle cover.sorted.upper fwd.middle_next
    let hiToBase : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) hi).name base.name :=
      imageTo (gaussianTable polynomial) first second third firstStep secondStep thirdStep
        cover.sorted.upper cover.sorted.lower fwd.upper_next
    let step2 : NamedEquivalent (iterateChannel polynomial 2 base).name hi.name :=
      (endpointHorner (polynomial := polynomial) (iterateChannel polynomial 1 base) mid step1).trans midToHi
    let step3 : NamedEquivalent (iterateChannel polynomial 3 base).name base.name :=
      (endpointHorner (polynomial := polynomial) (iterateChannel polynomial 2 base) hi step2).trans hiToBase
    let equation := table.zeroOfIterateEquivalent base step3
    let orbit := Horner.orbit (gaussianTable polynomial) base 3
    let sep1 := OrbitSeparation.ofForward (cover.sorted.lower_middle.replaceSecond step1.symm).2.val
    let lowToHi := cover.sorted.lower_middle.trans cover.sorted.middle_upper
    let sep2 := OrbitSeparation.ofForward (lowToHi.replaceSecond step2.symm).2.val
    have secondVisit : NamedEquivalent (iterateChannel polynomial 2 base).name
        (Sidecar.threeChannels first second third
          (match cover.graph with | .inl _ => cover.sorted.upper | .inr _ => cover.sorted.lower)).name := by
      rw [h]
      exact step2
    exact ⟨cover.sorted.lower, base, rfl, baseOwner, baseReal,
      ⟨table, rfl, equation, step3, orbit, rfl⟩,
      ⟨step1, secondVisit, sep1, sep2⟩⟩
  | inr rev =>
    let low := Sidecar.threeChannels first second third cover.sorted.lower
    let mid := Sidecar.threeChannels first second third cover.sorted.middle
    let base := Sidecar.threeChannels first second third cover.sorted.upper
    let baseOwner := threeSidecars firstSidecar secondSidecar thirdSidecar cover.sorted.upper
    let baseReal := threeReals firstReal secondReal thirdReal cover.sorted.upper
    let step1 : NamedEquivalent (iterateChannel polynomial 1 base).name mid.name :=
      imageTo (gaussianTable polynomial) first second third firstStep secondStep thirdStep
        cover.sorted.upper cover.sorted.middle rev.upper_next
    let midToLow : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) mid).name low.name :=
      imageTo (gaussianTable polynomial) first second third firstStep secondStep thirdStep
        cover.sorted.middle cover.sorted.lower rev.middle_next
    let lowToBase : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) low).name base.name :=
      imageTo (gaussianTable polynomial) first second third firstStep secondStep thirdStep
        cover.sorted.lower cover.sorted.upper rev.lower_next
    let step2 : NamedEquivalent (iterateChannel polynomial 2 base).name low.name :=
      (endpointHorner (polynomial := polynomial) (iterateChannel polynomial 1 base) mid step1).trans midToLow
    let step3 : NamedEquivalent (iterateChannel polynomial 3 base).name base.name :=
      (endpointHorner (polynomial := polynomial) (iterateChannel polynomial 2 base) low step2).trans lowToBase
    let equation := table.zeroOfIterateEquivalent base step3
    let orbit := Horner.orbit (gaussianTable polynomial) base 3
    let sep1 := OrbitSeparation.ofReverse (cover.sorted.middle_upper.replaceFirst step1.symm).2.val
    let lowToBaseStrict := cover.sorted.lower_middle.trans cover.sorted.middle_upper
    let sep2 := OrbitSeparation.ofReverse (lowToBaseStrict.replaceFirst step2.symm).2.val
    have secondVisit : NamedEquivalent (iterateChannel polynomial 2 base).name
        (Sidecar.threeChannels first second third
          (match cover.graph with | .inl _ => cover.sorted.upper | .inr _ => cover.sorted.lower)).name := by
      rw [h]
      exact step2
    exact ⟨cover.sorted.upper, base, rfl, baseOwner, baseReal,
      ⟨table, rfl, equation, step3, orbit, rfl⟩,
      ⟨step1, secondVisit, sep1, sep2⟩⟩

/-- In the forward orientation, `DirectThree.build` selects the sorted lower cycle channel as its base. -/
theorem build_base_forward (polynomial : CoefficientPolynomial)
    {first second third : CoherentNamed}
    (firstSidecar : Sidecar first) (secondSidecar : Sidecar second) (thirdSidecar : Sidecar third)
    (firstReal : NamedEquivalent first.name first.conj.name)
    (secondReal : NamedEquivalent second.name second.conj.name)
    (thirdReal : NamedEquivalent third.name third.conj.name)
    (firstStep : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) first).name second.name)
    (secondStep : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) second).name third.name)
    (thirdStep : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) third).name first.name)
    (firstSecondDistinct : ¬ Nonempty (NamedEquivalent first.name second.name))
    (cover : ThreeCycleCover.Result firstSidecar secondSidecar thirdSidecar firstReal secondReal thirdReal
      (gaussianTable polynomial) firstStep secondStep thirdStep firstSecondDistinct)
    {fwd : ForwardCase (gaussianTable polynomial) firstStep secondStep thirdStep cover.sorted}
    (hGraph : cover.graph = .inl fwd) :
    (build polynomial firstSidecar secondSidecar thirdSidecar firstReal secondReal thirdReal
      firstStep secondStep thirdStep firstSecondDistinct cover).base =
      Sidecar.threeChannels first second third cover.sorted.lower := by
  revert fwd hGraph
  cases cover with
  | mk sorted _ graph =>
    cases graph with
    | inl _ => intro _ _; unfold build; rfl
    | inr _ => intro _ h; cases h

/-- In the reverse orientation, `DirectThree.build` selects the sorted upper cycle channel as its base. -/
theorem build_base_reverse (polynomial : CoefficientPolynomial)
    {first second third : CoherentNamed}
    (firstSidecar : Sidecar first) (secondSidecar : Sidecar second) (thirdSidecar : Sidecar third)
    (firstReal : NamedEquivalent first.name first.conj.name)
    (secondReal : NamedEquivalent second.name second.conj.name)
    (thirdReal : NamedEquivalent third.name third.conj.name)
    (firstStep : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) first).name second.name)
    (secondStep : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) second).name third.name)
    (thirdStep : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) third).name first.name)
    (firstSecondDistinct : ¬ Nonempty (NamedEquivalent first.name second.name))
    (cover : ThreeCycleCover.Result firstSidecar secondSidecar thirdSidecar firstReal secondReal thirdReal
      (gaussianTable polynomial) firstStep secondStep thirdStep firstSecondDistinct)
    {rev : ReverseCase (gaussianTable polynomial) firstStep secondStep thirdStep cover.sorted}
    (hGraph : cover.graph = .inr rev) :
    (build polynomial firstSidecar secondSidecar thirdSidecar firstReal secondReal thirdReal
      firstStep secondStep thirdStep firstSecondDistinct cover).base =
      Sidecar.threeChannels first second third cover.sorted.upper := by
  revert rev hGraph
  cases cover with
  | mk sorted _ graph =>
    cases graph with
    | inl _ => intro _ h; cases h
    | inr _ => intro _ _; unfold build; rfl

/-- Read the positive separation certificate for any earlier positive iterate `1 ≤ k < 3`. -/
def separation {polynomial : Ascending.Rational.Basic.CoefficientPolynomial}
    {first second third : CoherentNamed}
    {firstSidecar : Sidecar first} {secondSidecar : Sidecar second} {thirdSidecar : Sidecar third}
    {firstReal : NamedEquivalent first.name first.conj.name}
    {secondReal : NamedEquivalent second.name second.conj.name}
    {thirdReal : NamedEquivalent third.name third.conj.name}
    {firstStep : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) first).name second.name}
    {secondStep : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) second).name third.name}
    {thirdStep : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) third).name first.name}
    {firstSecondDistinct : ¬ Nonempty (NamedEquivalent first.name second.name)}
    {cover : ThreeCycleCover.Result firstSidecar secondSidecar thirdSidecar firstReal secondReal thirdReal
      (gaussianTable polynomial) firstStep secondStep thirdStep firstSecondDistinct}
    (result : DirectThree polynomial firstSidecar secondSidecar thirdSidecar firstReal secondReal thirdReal
      firstStep secondStep thirdStep firstSecondDistinct cover)
    (index : Nat) (positive : 1 ≤ index) (earlier : index < 3) :
    OrbitSeparation result.base (iterateChannel polynomial index result.base) := by
  match index with
  | 0 => exact False.elim (Nat.not_succ_le_zero 0 positive)
  | 1 => exact result.tracking.separationOne
  | 2 => exact result.tracking.separationTwo
  | k + 3 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 k) earlier)

end DirectThree

end Purelib.Dynamics.Interval
end
