module

public import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Lift

public import Purelib.Curves.Superelliptic.Infinity.FibreMatching
public import Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Products.Unit
import Purelib.Curves.Superelliptic.Ramification
import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Preparation
import Purelib.Approximation.Gaussian.Geometric.Power
import Purelib.Approximation.Gaussian.Sequence.Arithmetic.Power
import Purelib.Geometry.Rational.Polygon.Chain
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Name.Coherent.Power.Product
import Purelib.Approximation.Gaussian.Name.Coherent.Power.Unit
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Data.Nat.Division
import Purelib.Data.Gaussian.Norm.Basic

/-!
# Retained phases of the original infinity circuit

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

section Phase

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve]

set_option genInjectivity false in
/-- The original saved circuit and its retained divisor-phase and degree-phase programs.

All powers are built once from that same circuit. Their scalar exponent
identities retain both the base-power unit equation and the degree-phase
return factor, including base power one; no new unit isolation is introduced.
-/
structure ParameterPhase (prepared : RootProducts curve) where
  /-- The same original complete circuit retained as a value with its parent identity. -/
  original : {value : Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo //
    value = prepared.components.loop}
  /-- The actual divisor-power geometric factor built from the same saved circuit factor. -/
  factor : {value : GeometricApproximation //
    value = original.val.programs.factor.val.power curve.ramificationDivisor}
  /-- The retained named power of that same original circuit's selected phase value. -/
  value : {actual : CoherentNamed // actual = Coherent.Power.namedPower
    original.val.programs.values.value.val curve.ramificationDivisor}
  /-- The retained original m-phase raised to the original polynomial degree. -/
  returnFactor : {actual : CoherentNamed // actual = Coherent.Power.namedPower
    original.val.programs.values.value.val curve.polynomial.natDegree}
  /-- The actual divisor-phase raised to the primitive root power agrees with the saved degree-phase power. -/
  factorPower : NamedEquivalent (Coherent.Power.namedPower value.val curve.infinityRootPower).name
    returnFactor.val.name
  /-- The actual geometric factor has the original computed base power as a unit period. -/
  unit : Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation factor.val.toApproximation)
    curve.infinityBasePower 1
  /-- The retained geometric factor agrees with the same saved named circuit-phase power. -/
  equivalent : NamedEquivalent (CoherentNamed.ofApproximation factor.val.toApproximation).name value.val.name

namespace ParameterPhase

variable {prepared : RootProducts curve}

/-- The retained degree-phase factor is operationally one in the genuine reciprocal branch.

Base power one makes the saved divisor-phase itself one. Its retained
primitive root power therefore compares the same degree-phase factor with
one, without constructing a parameter-root frame or changing its source.
-/
@[noinline, nospecialize] def returnFactor_unit (phase : ParameterPhase prepared) (one : curve.infinityBasePower = 1) :
    NamedEquivalent phase.returnFactor.val.name (CoherentNamed.Coherence.exact 1).name := by
  let actualFactor := CoherentNamed.ofApproximation phase.factor.val.toApproximation
  have powered := NamedEquivalent.transport
    (congrArg (fun count : Nat => (Coherent.Power.namedPower actualFactor count).name) one)
    rfl
    phase.unit
  have namedUnit := phase.equivalent.symm.trans
    ((Coherent.Power.namedPower_one actualFactor).symm.trans powered)
  have firstPower := (Coherent.Power.namedPower_one phase.value.val).trans namedUnit
  have multiple := Coherent.Power.namedPower_unit_multiple phase.value.val 1 firstPower curve.infinityRootPower
  have rootPower := multiple.transport
    (congrArg (fun count : Nat => (Coherent.Power.namedPower phase.value.val count).name)
      (Nat.one_mul curve.infinityRootPower)) rfl
  exact phase.factorPower.symm.trans rootPower

/-- Scalar powers of actual quotient observations agree directly with the same retained phase program.

The saved circuit factor and its already retained divisor-power geometric
cache supply one synchronized scalar reference. Original comparisons pay
independent quotient and phase observations directly, without constructing
another power program or identifying internal factor clocks.
-/
def normalized_power_readings (phase : ParameterPhase prepared) (index : Fin curve.rootDegree.value)
    (lifted : UnitChain.Prepared.Lift phase.original.val.path.1 index)
    (saved : phase.original.val.NormalizedOutput index lifted curve.ramificationDivisor) :
    Equivalent (Sequence.Arithmetic.Power.approximation (Sampling.approximation saved.quotient.name)
      curve.ramificationDivisor) (Sampling.approximation phase.value.val.name) := by
  let quotient := saved.quotient
  let factor := phase.original.val.programs.factor.val
  let factorPower := phase.factor.val
  let psi := phase.value.val
  let quotientSamples := Sampling.approximation quotient.name
  let psiSamples := Sampling.approximation psi.name
  let factorSamples := factor.toApproximation
  let factorPowerSamples := factorPower.toApproximation
  have inputs : Equivalent quotientSamples factorSamples :=
    Equivalent.trans (saved.equivalent.trans phase.original.val.programs.values.factor_equivalent.symm)
      (Equivalent.toNamed_sampling factorSamples)
  have samples (stage : Nat) : factorPowerSamples.sample stage = factorSamples.sample stage ^
      curve.ramificationDivisor :=
    (congrArg (fun value : GeometricApproximation => value.sample stage) phase.factor.property).trans
      (factor.power_sample curve.ramificationDivisor stage)
  let pointwise := Sequence.Arithmetic.Power.equivalent_of_samples
    quotientSamples factorSamples factorPowerSamples curve.ramificationDivisor inputs samples
  have target : Equivalent factorPowerSamples psiSamples :=
    (Equivalent.toNamed_sampling factorPowerSamples).symm.trans phase.equivalent
  exact pointwise.trans target

section Endpoints

open Purelib.Geometry.Rational
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Prepared.NormalizedOutput (ReferenceChain)
open Purelib.Approximation.Gaussian.Equivalence (Comparison)

/-- One paid scalar-power comparison and its actual normalized reference endpoint.

The original comparison retains independent quotient and phase starts,
selected indices and all-later bounds. Its left index fixes the same
stored reference chain; the subtype certifies that chain's polynomial
endpoint power against the same selected phase observation.
-/
@[expose] def EndpointComparison (phase : ParameterPhase prepared) (index : Fin curve.rootDegree.value)
    (lifted : UnitChain.Prepared.Lift phase.original.val.path.1 index)
    (saved : phase.original.val.NormalizedOutput index lifted curve.ramificationDivisor)
    (quotientStart psiStart : Nat) (target : Fraction.Rational) :=
  (paid : Comparison
    (Sequence.Arithmetic.Power.approximation (Sampling.approximation saved.quotient.name)
      curve.ramificationDivisor)
    (Sampling.approximation phase.value.val.name) quotientStart psiStart target) ×
    {chain : ReferenceChain saved paid.leftIndex //
      normSq ((Polygon.Chain.terminal 1 chain.vertices) ^ curve.ramificationDivisor -
        (Sampling.approximation phase.value.val.name).sample paid.rightIndex) < target}

/-- Pay the retained quotient-to-phase comparison once and retain its same normalized reference endpoint.

Both starting floors and the positive squared tolerance are forwarded to
one original comparison request. The reference chain is prepared once at
its selected quotient index. Scalar endpoint and power readbacks give the
bound without another root, quotient, named power or geometric power.
-/
def prepareEndpointComparison (phase : ParameterPhase prepared) (index : Fin curve.rootDegree.value)
    (lifted : UnitChain.Prepared.Lift phase.original.val.path.1 index)
    (saved : phase.original.val.NormalizedOutput index lifted curve.ramificationDivisor)
    (quotientStart psiStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :
    phase.EndpointComparison index lifted saved quotientStart psiStart target := by
  let quotient := saved.quotient
  let psi := phase.value.val
  let quotientSamples := Sampling.approximation quotient.name
  let psiSamples := Sampling.approximation psi.name
  let poweredReadings := Sequence.Arithmetic.Power.approximation quotientSamples curve.ramificationDivisor
  let readings := phase.normalized_power_readings index lifted saved
  let paid := readings.compare quotientStart psiStart target positive
  let chain := Loop.Prepared.NormalizedOutput.prepareReferenceChain phase.original.val index lifted
    curve.ramificationDivisor saved paid.leftIndex
  have endpointPower : (Polygon.Chain.terminal 1 chain.vertices) ^ curve.ramificationDivisor =
      poweredReadings.sample paid.leftIndex :=
    (congrArg (fun value : Canonical => value ^ curve.ramificationDivisor) chain.endpoint).trans
      (Sequence.Arithmetic.Power.approximation_sample quotientSamples curve.ramificationDivisor
        paid.leftIndex).symm
  have endpointClose : normSq ((Polygon.Chain.terminal 1 chain.vertices) ^ curve.ramificationDivisor -
      psiSamples.sample paid.rightIndex) < target :=
    Eq.mpr (congrArg (fun value : Canonical => normSq (value - psiSamples.sample paid.rightIndex) < target)
      endpointPower) (paid.close (Nat.le_refl _) (Nat.le_refl _))
  exact ⟨paid, ⟨chain, endpointClose⟩⟩

end Endpoints

end ParameterPhase

/-- Prepare the original circuit's divisor-power factor once for actual parameter-root products.

The original circuit, factor and phase value remain actual data. The scalar
identity d*(m/d)=m transports its existing unit equation to the same base
power. These power programs precede later root-entry callbacks.
-/
def prepareParameterPhase (prepared : RootProducts curve) : ParameterPhase prepared := by
  let actual := prepared.components.loop
  let source := actual.programs.factor.val
  let raw := CoherentNamed.ofApproximation source.toApproximation
  let divisor := curve.ramificationDivisor
  let basePower := curve.infinityBasePower
  let factor := source.power divisor
  let actualName := CoherentNamed.ofApproximation factor.toApproximation
  let phaseValue := actual.programs.values.value.val
  let value := Coherent.Power.namedPower phaseValue divisor
  let returnFactor := Coherent.Power.namedPower phaseValue curve.polynomial.natDegree
  have rootBalance : divisor * curve.infinityRootPower = curve.polynomial.natDegree :=
    (Nat.mul_comm divisor curve.infinityRootPower).trans
      (Data.Nat.Division.div_mul_cancel curve.ramificationDivisor_dvd_degree)
  have factorPower : NamedEquivalent
      (Coherent.Power.namedPower value curve.infinityRootPower).name returnFactor.name :=
    (Coherent.Power.namedPower_compose phaseValue divisor curve.infinityRootPower).transport rfl
      (congrArg (fun count : Nat => (Coherent.Power.namedPower phaseValue count).name) rootBalance)
  have balance : divisor * basePower = sheets :=
    (Nat.mul_comm divisor basePower).trans
      (Data.Nat.Division.div_mul_cancel curve.ramificationDivisor_dvd_sheets)
  have powered := source.power_equivalent_namedPower divisor
  have nested := (Coherent.Power.namedPower_respects actualName
    (Coherent.Power.namedPower raw divisor) powered basePower).trans
      (Coherent.Power.namedPower_compose raw divisor basePower)
  have unit : Provenance.Power.PowerIdentity actualName basePower 1 :=
    (nested.transport rfl
      (congrArg (fun count : Nat => (Coherent.Power.namedPower raw count).name) balance)).trans
        actual.programs.unit
  have named : NamedEquivalent actualName.name value.name :=
    powered.trans (Coherent.Power.namedPower_respects raw phaseValue
      actual.programs.values.factor_equivalent divisor)
  exact ⟨⟨actual, rfl⟩, ⟨factor, rfl⟩, ⟨value, rfl⟩, ⟨returnFactor, rfl⟩, factorPower, unit, named⟩

end Phase

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
