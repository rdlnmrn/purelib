module

import Purelib.Curves.Superelliptic.Infinity.Parameters.Phase.Products.Selection
public import Purelib.Curves.Superelliptic.Infinity.Parameters.Phase.Products.Banks

import Purelib.Curves.Superelliptic.Ramification
import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Preparation
import Purelib.Approximation.Gaussian.Name.Coherent.Power.Product
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Division.Cancellation
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Divisibility
import Purelib.Data.Fin.Bijection.Orbit
import Purelib.Data.Fin.Bijection.Iteration
import Purelib.Data.Fin.Bijection.Cycle
import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Outputs
import Purelib.Approximation.Gaussian.Name.Apart.Exact
import Purelib.Data.Gaussian.Field
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Data.Gaussian.Norm.Basic

/-!
# Products of the retained infinity phase

The same saved m-circuit supplies its factor to the ramification-divisor
power. The resulting unit factor acts by actual product selection in the
supplied parameter-root frame. Original products, selected indices and
both numerical inverse vectors remain retained; no cyclic index order or
directed perimeter action is assumed.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Unit.Chain.Basic
open Purelib.RootIsolation.Progressive.Power.Frame.Preparation (Prepared)
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Approximation.Gaussian.Equivalence (Equivalent NamedEquivalent)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

namespace ComponentCoordinates.ReciprocalPreparation.OuterRadius

section Parameters

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start} {extra : Option (List Fraction.Rational)}
  {payment : OuterRadius retained extra} {point : Canonical}
  {outside : payment.radius.val ^ 2 ≤ normSq point} {requested : Nat}

namespace ParameterRoots

namespace PhaseProducts

variable {phase : ParameterPhase prepared} {roots : payment.ParameterRoots point outside requested}

/-- Actual iterates of the saved selected permutation multiply the same parameter by its retained phase power.

Each step consumes the saved product-selection comparison at the preceding
original root index. The source program and phase remain actual values;
no other root, parameter family or multiplication selection is prepared.
-/
def parameter_iterate (saved : PhaseProducts phase roots) (steps : Nat) (base : Fin roots.degree.val.value) :
    NamedEquivalent
      (CoherentNamed.ofApproximation
        (roots.parameter (Bijection.iterateForward saved.matching steps base)).toApproximation).name
      (CoherentNamed.mul (CoherentNamed.ofApproximation (roots.parameter base).toApproximation)
        (Coherent.Power.namedPower phase.value.val steps)).name := by
  induction steps with
  | zero =>
      exact (Arithmetic.Mul.coherentMul_one_right
        (CoherentNamed.ofApproximation (roots.parameter base).toApproximation)).symm
  | succ steps previous =>
      let previousIndex := Bijection.iterateForward saved.matching steps base
      let source := CoherentNamed.ofApproximation (roots.parameter base).toApproximation
      let prior := CoherentNamed.ofApproximation (roots.parameter previousIndex).toApproximation
      let power := Coherent.Power.namedPower phase.value.val steps
      exact (saved.parameter_equivalent previousIndex).trans
        ((Congruence.coherentMul_respects prior (CoherentNamed.mul source power)
          phase.value.val phase.value.val previous (NamedEquivalent.refl _)).trans
            (Laws.coherentMul_assoc source power phase.value.val))

/-- Every return of the actual selected phase permutation is divisible by its original parameter degree.

The retained positive-power equation makes the same parameter cancellable
through the exact reciprocal point's original apartness. A return therefore
forces psi^steps=1. The original saved m-circuit phase law gives m|d*steps;
cancelling its positive divisor d gives a|steps at the same original degree.
-/
theorem period_dvd (saved : PhaseProducts phase roots) (steps : Nat) (base : Fin roots.degree.val.value)
    (returned : Bijection.iterateForward saved.matching steps base = base) : roots.degree.val.value ∣ steps := by
  let source := CoherentNamed.ofApproximation (roots.parameter base).toApproximation
  let power := Coherent.Power.namedPower phase.value.val steps
  let one := CoherentNamed.Coherence.exact 1
  let target := CoherentNamed.Coherence.exact point⁻¹
  have nonzero : point⁻¹ ≠ 0 := Gaussian.Field.inv_ne_zero_direct (payment.reciprocal_bound outside).1
  let apart := Name.Apart.Exact.exactApart point⁻¹ nonzero
  have fixed : NamedEquivalent (CoherentNamed.mul source power).name source.name :=
    (saved.parameter_iterate steps base).symm.transport rfl
      (congrArg (fun index : Fin roots.degree.val.value =>
        (CoherentNamed.ofApproximation (roots.parameter index).toApproximation).name) returned)
  have unit : NamedEquivalent power.name one.name :=
    Division.Cancellation.coherentMul_cancel_left_of_power source power one target apart
      roots.degree.val.value roots.degree.val.positive (roots.equation base)
      (fixed.trans (Arithmetic.Mul.coherentMul_one_right source).symm)
  have nested := unit.transport
    (congrArg (fun value : CoherentNamed => (Coherent.Power.namedPower value steps).name) phase.value.property) rfl
  have originalUnit := (Coherent.Power.namedPower_compose
    phase.original.val.programs.values.value.val curve.ramificationDivisor steps).symm.trans nested
  have divides : sheets ∣ curve.ramificationDivisor * steps := phase.original.val.power_period_dvd _ originalUnit
  have balance : curve.infinityBasePower * curve.ramificationDivisor = sheets :=
    Data.Nat.Division.div_mul_cancel curve.ramificationDivisor_dvd_sheets
  obtain ⟨multiple, equation⟩ := divides
  have quotient : curve.infinityBasePower ∣ steps :=
    Data.Nat.Divisibility.of_mul_dvd_mul_right curve.ramificationDivisor_pos
      ⟨multiple, (Nat.mul_comm steps curve.ramificationDivisor).trans
        (equation.trans (congrArg (fun value : Nat => value * multiple) balance.symm))⟩
  exact Eq.mpr (congrArg (fun value : Nat => value ∣ steps) roots.degree.property) quotient

/-- The selected phase multiplication is one complete cycle on the original parameter-root indices.

Any earlier positive return would be a smaller positive multiple of the
same actual root degree. The finite original bijection supplies its complete
return after that degree, with no new roots or relabelled original indices.
-/
theorem singleCycle (saved : PhaseProducts phase roots) : Bijection.IsSingleCycle saved.matching :=
  Bijection.isSingleCycle_of_noEarlyReturn saved.matching (fun base steps positive small returned =>
    (Nat.not_le_of_gt small) (Data.Nat.Divisibility.le_of_dvd positive (saved.period_dvd steps base returned)))

/-- A supplied actual orbit has the original infinity base power as its exact first-return length. -/
theorem orbit_length (saved : PhaseProducts phase roots) (base : Fin roots.degree.val.value)
    (orbit : saved.matching.Orbit base) : orbit.labels.length = curve.infinityBasePower :=
  (Nat.le_antisymm orbit.length_le
    (Data.Nat.Divisibility.le_of_dvd orbit.labels_positive
      (saved.period_dvd orbit.labels.length base orbit.returns))).trans roots.degree.property

end PhaseProducts

end ParameterRoots

end Parameters

end ComponentCoordinates.ReciprocalPreparation.OuterRadius

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
