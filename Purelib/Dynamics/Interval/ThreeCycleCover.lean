module

public import Purelib.Dynamics.Interval.EndpointCover
public import Purelib.Approximation.Gaussian.Provenance.Algebraic.SortThree
import Purelib.Data.Fin
import Purelib.Data.Fin.Cases
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Endpoint covers from an unsorted three-cycle

The original cycle channels are sorted by their retained algebraic
comparisons. Their finite original-owner indices determine which of the two
endpoint-cover orientations uses the same original evaluation identities.
-/

public section

namespace Purelib.Dynamics.Interval.ThreeCycleCover

open Purelib
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Dynamics.Interval.EndpointCover

/-- In any three-cycle `P(first) ≃ second`, `P(second) ≃ third`, `P(third) ≃ first`,
distinctness `first ≠ second` implies `first ≠ third`. -/
theorem firstThirdDistinct_of_cycle {polynomial : CoefficientPolynomial} {first second third : CoherentNamed}
    (firstStep : NamedEquivalent (Horner.polynomialEval polynomial first).name second.name)
    (thirdStep : NamedEquivalent (Horner.polynomialEval polynomial third).name first.name)
    (firstSecondDistinct : ¬ Nonempty (NamedEquivalent first.name second.name)) :
    ¬ Nonempty (NamedEquivalent first.name third.name) := fun ⟨same⟩ =>
  let imgEq := Horner.horner_respects first third (Coherence.exact 0) (Coherence.exact 0)
    same (NamedEquivalent.refl (Coherence.exact 0).name) polynomial.coeffs
  firstSecondDistinct ⟨thirdStep.symm.trans (imgEq.symm.trans firstStep)⟩

/-- In any three-cycle `P(first) ≃ second`, `P(second) ≃ third`, `P(third) ≃ first`,
distinctness `first ≠ second` implies `second ≠ third`. -/
theorem secondThirdDistinct_of_cycle {polynomial : CoefficientPolynomial} {first second third : CoherentNamed}
    (secondStep : NamedEquivalent (Horner.polynomialEval polynomial second).name third.name)
    (thirdStep : NamedEquivalent (Horner.polynomialEval polynomial third).name first.name)
    (firstSecondDistinct : ¬ Nonempty (NamedEquivalent first.name second.name)) :
    ¬ Nonempty (NamedEquivalent second.name third.name) := fun ⟨same⟩ =>
  let imgEq := Horner.horner_respects second third (Coherence.exact 0) (Coherence.exact 0)
    same (NamedEquivalent.refl (Coherence.exact 0).name) polynomial.coeffs
  firstSecondDistinct ⟨(same.trans (secondStep.symm.trans (imgEq.trans thirdStep))).symm⟩

/-- The next original owner in the displayed three-cycle. -/
@[expose] def next : Fin 3 → Fin 3 := Data.Fin.cases 1 (Data.Fin.cases 2 (fun _ => 0))

/-- Three distinct original owner indices place the cycle in one of its two orientations. -/
theorem orientation (lower middle upper : Fin 3) : lower ≠ middle → lower ≠ upper → middle ≠ upper →
    (next lower = middle ∧ next middle = upper ∧ next upper = lower) ∨
      (next lower = upper ∧ next upper = middle ∧ next middle = lower) := by
  rcases Data.Fin.Cases.three lower with same | same | same <;> subst lower
  all_goals rcases Data.Fin.Cases.three middle with same | same | same <;> subst middle
  all_goals rcases Data.Fin.Cases.three upper with same | same | same <;> subst upper
  all_goals decide +kernel

/-- Read the original cycle evaluation at any one of its three original owner indices. -/
def imageAt (polynomial : CoefficientPolynomial) (first second third : CoherentNamed)
    (firstStep : NamedEquivalent (Horner.polynomialEval polynomial first).name second.name)
    (secondStep : NamedEquivalent (Horner.polynomialEval polynomial second).name third.name)
    (thirdStep : NamedEquivalent (Horner.polynomialEval polynomial third).name first.name)
    (index : Fin 3) :
    NamedEquivalent (Horner.polynomialEval polynomial (Sidecar.threeChannels first second third index)).name
      (Sidecar.threeChannels first second third (next index)).name := by
  refine Data.Fin.casesDependent
    (motive := fun owner =>
      NamedEquivalent (Horner.polynomialEval polynomial (Sidecar.threeChannels first second third owner)).name
        (Sidecar.threeChannels first second third (next owner)).name) ?_ ?_ index
  · exact firstStep
  · intro following
    refine Data.Fin.casesDependent
      (motive := fun owner =>
        NamedEquivalent (Horner.polynomialEval polynomial
          (Sidecar.threeChannels first second third owner.succ)).name
          (Sidecar.threeChannels first second third (next owner.succ)).name) ?_ ?_ following
    · exact secondStep
    · intro _
      exact thirdStep

/-- Transport the same original indexed evaluation along a proved successor-owner equality. -/
def imageTo (polynomial : CoefficientPolynomial) (first second third : CoherentNamed)
    (firstStep : NamedEquivalent (Horner.polynomialEval polynomial first).name second.name)
    (secondStep : NamedEquivalent (Horner.polynomialEval polynomial second).name third.name)
    (thirdStep : NamedEquivalent (Horner.polynomialEval polynomial third).name first.name)
    (index target : Fin 3) (same : next index = target) :
    NamedEquivalent (Horner.polynomialEval polynomial (Sidecar.threeChannels first second third index)).name
      (Sidecar.threeChannels first second third target).name := by
  have original := imageAt polynomial first second third firstStep secondStep thirdStep index
  rewrite [same] at original
  exact original

set_option genInjectivity false in
/-- The forward orientation and its original endpoint-cover transports.

The finite successor equalities choose the original cycle identities. The
graph is built from the sorted original gaps and those same identities.
-/
structure ForwardCase {first second third : CoherentNamed}
    {firstSidecar : Sidecar first} {secondSidecar : Sidecar second} {thirdSidecar : Sidecar third}
    {firstReal : NamedEquivalent first.name first.conj.name}
    {secondReal : NamedEquivalent second.name second.conj.name}
    {thirdReal : NamedEquivalent third.name third.conj.name}
    (polynomial : CoefficientPolynomial)
    (firstStep : NamedEquivalent (Horner.polynomialEval polynomial first).name second.name)
    (secondStep : NamedEquivalent (Horner.polynomialEval polynomial second).name third.name)
    (thirdStep : NamedEquivalent (Horner.polynomialEval polynomial third).name first.name)
    (sorted : Sidecar.SortedThree firstSidecar secondSidecar thirdSidecar firstReal secondReal thirdReal) where
  /-- The lower owner maps to the middle owner. -/
  lower_next : next sorted.lower = sorted.middle
  /-- The middle owner maps to the upper owner. -/
  middle_next : next sorted.middle = sorted.upper
  /-- The upper owner maps back to the lower owner. -/
  upper_next : next sorted.upper = sorted.lower
  /-- The cached graph uses the original sorted gaps and selected original evaluations. -/
  graph : Forward polynomial (Sidecar.threeChannels first second third sorted.lower)
    (Sidecar.threeChannels first second third sorted.middle) (Sidecar.threeChannels first second third sorted.upper)
    sorted.lower_middle sorted.middle_upper
    (imageTo polynomial first second third firstStep secondStep thirdStep sorted.middle sorted.upper middle_next)
    (imageTo polynomial first second third firstStep secondStep thirdStep sorted.upper sorted.lower upper_next)
  /-- The graph is the original forward transport construction on those same inputs. -/
  graph_eq : graph = Forward.build polynomial (Sidecar.threeChannels first second third sorted.lower)
    (Sidecar.threeChannels first second third sorted.middle) (Sidecar.threeChannels first second third sorted.upper)
    sorted.lower_middle sorted.middle_upper
    (imageTo polynomial first second third firstStep secondStep thirdStep sorted.middle sorted.upper middle_next)
    (imageTo polynomial first second third firstStep secondStep thirdStep sorted.upper sorted.lower upper_next)

constructive_injectivity ForwardCase

set_option genInjectivity false in
/-- The reverse orientation and its original endpoint-cover transports. -/
structure ReverseCase {first second third : CoherentNamed}
    {firstSidecar : Sidecar first} {secondSidecar : Sidecar second} {thirdSidecar : Sidecar third}
    {firstReal : NamedEquivalent first.name first.conj.name}
    {secondReal : NamedEquivalent second.name second.conj.name}
    {thirdReal : NamedEquivalent third.name third.conj.name}
    (polynomial : CoefficientPolynomial)
    (firstStep : NamedEquivalent (Horner.polynomialEval polynomial first).name second.name)
    (secondStep : NamedEquivalent (Horner.polynomialEval polynomial second).name third.name)
    (thirdStep : NamedEquivalent (Horner.polynomialEval polynomial third).name first.name)
    (sorted : Sidecar.SortedThree firstSidecar secondSidecar thirdSidecar firstReal secondReal thirdReal) where
  /-- The lower owner maps to the upper owner. -/
  lower_next : next sorted.lower = sorted.upper
  /-- The upper owner maps to the middle owner. -/
  upper_next : next sorted.upper = sorted.middle
  /-- The middle owner maps back to the lower owner. -/
  middle_next : next sorted.middle = sorted.lower
  /-- The cached graph uses the original sorted gaps and selected original evaluations. -/
  graph : Reverse polynomial (Sidecar.threeChannels first second third sorted.lower)
    (Sidecar.threeChannels first second third sorted.middle) (Sidecar.threeChannels first second third sorted.upper)
    sorted.lower_middle sorted.middle_upper
    (imageTo polynomial first second third firstStep secondStep thirdStep sorted.lower sorted.upper lower_next)
    (imageTo polynomial first second third firstStep secondStep thirdStep sorted.middle sorted.lower middle_next)
  /-- The graph is the original reverse transport construction on those same inputs. -/
  graph_eq : graph = Reverse.build polynomial (Sidecar.threeChannels first second third sorted.lower)
    (Sidecar.threeChannels first second third sorted.middle) (Sidecar.threeChannels first second third sorted.upper)
    sorted.lower_middle sorted.middle_upper
    (imageTo polynomial first second third firstStep secondStep thirdStep sorted.lower sorted.upper lower_next)
    (imageTo polynomial first second third firstStep secondStep thirdStep sorted.middle sorted.lower middle_next)

constructive_injectivity ReverseCase

set_option genInjectivity false in
/-- The sorted original owners and the corresponding actual forward or reverse endpoint-cover graph. -/
structure Result {first second third : CoherentNamed}
    (firstSidecar : Sidecar first) (secondSidecar : Sidecar second) (thirdSidecar : Sidecar third)
    (firstReal : NamedEquivalent first.name first.conj.name)
    (secondReal : NamedEquivalent second.name second.conj.name)
    (thirdReal : NamedEquivalent third.name third.conj.name)
    (polynomial : CoefficientPolynomial)
    (firstStep : NamedEquivalent (Horner.polynomialEval polynomial first).name second.name)
    (secondStep : NamedEquivalent (Horner.polynomialEval polynomial second).name third.name)
    (thirdStep : NamedEquivalent (Horner.polynomialEval polynomial third).name first.name)
    (firstSecondDistinct : ¬ Nonempty (NamedEquivalent first.name second.name)) where
  /-- The same original three sorted channels and cached comparisons. -/
  sorted : Sidecar.SortedThree firstSidecar secondSidecar thirdSidecar firstReal secondReal thirdReal
  /-- Sorting is the actual original-owner comparison construction. -/
  sorted_eq : sorted = Sidecar.sortThree firstSidecar secondSidecar thirdSidecar firstReal secondReal thirdReal
    firstSecondDistinct
    (firstThirdDistinct_of_cycle firstStep thirdStep firstSecondDistinct)
    (secondThirdDistinct_of_cycle secondStep thirdStep firstSecondDistinct)
  /-- The orientation carries its actual original evaluation identities and cached endpoint graph. -/
  graph : ForwardCase polynomial firstStep secondStep thirdStep sorted ⊕
    ReverseCase polynomial firstStep secondStep thirdStep sorted

constructive_injectivity Result

/-- Sort the original three-cycle and construct its actual oriented endpoint-cover graph.

Only the original sidecars, a single distinctness witness `first ≠ second`, and
cyclic evaluation comparisons are supplied (the other two pairwise
distinctnesses follow automatically from the three-cycle). The finite owner
permutation determines orientation; the selected sorted gaps and original image
identities build the graph once.
-/
def build {first second third : CoherentNamed}
    (firstSidecar : Sidecar first) (secondSidecar : Sidecar second) (thirdSidecar : Sidecar third)
    (firstReal : NamedEquivalent first.name first.conj.name)
    (secondReal : NamedEquivalent second.name second.conj.name)
    (thirdReal : NamedEquivalent third.name third.conj.name)
    (polynomial : CoefficientPolynomial)
    (firstStep : NamedEquivalent (Horner.polynomialEval polynomial first).name second.name)
    (secondStep : NamedEquivalent (Horner.polynomialEval polynomial second).name third.name)
    (thirdStep : NamedEquivalent (Horner.polynomialEval polynomial third).name first.name)
    (firstSecondDistinct : ¬ Nonempty (NamedEquivalent first.name second.name)) :
    Result firstSidecar secondSidecar thirdSidecar firstReal secondReal thirdReal polynomial
      firstStep secondStep thirdStep firstSecondDistinct := by
  let sorted := Sidecar.sortThree firstSidecar secondSidecar thirdSidecar firstReal secondReal thirdReal
    firstSecondDistinct
    (firstThirdDistinct_of_cycle firstStep thirdStep firstSecondDistinct)
    (secondThirdDistinct_of_cycle secondStep thirdStep firstSecondDistinct)
  have possible := orientation sorted.lower sorted.middle sorted.upper sorted.orderLaws.lower_ne_middle
    sorted.orderLaws.lower_ne_upper sorted.orderLaws.middle_ne_upper
  if forward : next sorted.lower = sorted.middle then
    have rest : next sorted.middle = sorted.upper ∧ next sorted.upper = sorted.lower := by
      rcases possible with ordered | reversed
      · exact ordered.2
      · exact False.elim (sorted.orderLaws.middle_ne_upper (forward.symm.trans reversed.1))
    let graph := Forward.build polynomial (Sidecar.threeChannels first second third sorted.lower)
      (Sidecar.threeChannels first second third sorted.middle) (Sidecar.threeChannels first second third sorted.upper)
      sorted.lower_middle sorted.middle_upper
      (imageTo polynomial first second third firstStep secondStep thirdStep sorted.middle sorted.upper rest.1)
      (imageTo polynomial first second third firstStep secondStep thirdStep sorted.upper sorted.lower rest.2)
    exact ⟨sorted, rfl, .inl ⟨forward, rest.1, rest.2, graph, rfl⟩⟩
  else
    have reversed : next sorted.lower = sorted.upper ∧ next sorted.upper = sorted.middle ∧
        next sorted.middle = sorted.lower := by
      rcases possible with ordered | reversed
      · exact False.elim (forward ordered.1)
      · exact reversed
    let graph := Reverse.build polynomial (Sidecar.threeChannels first second third sorted.lower)
      (Sidecar.threeChannels first second third sorted.middle) (Sidecar.threeChannels first second third sorted.upper)
      sorted.lower_middle sorted.middle_upper
      (imageTo polynomial first second third firstStep secondStep thirdStep sorted.lower sorted.upper reversed.1)
      (imageTo polynomial first second third firstStep secondStep thirdStep sorted.middle sorted.lower reversed.2.2)
    exact ⟨sorted, rfl, .inr ⟨reversed.1, reversed.2.1, reversed.2.2, graph, rfl⟩⟩

end Purelib.Dynamics.Interval.ThreeCycleCover

end
