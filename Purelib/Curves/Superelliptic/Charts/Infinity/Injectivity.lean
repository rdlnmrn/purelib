module

import Purelib.Approximation.Gaussian.Name.Coherent.Division.Power

public import Purelib.Curves.Superelliptic.Charts.Infinity.Map
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.Value
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Substitution
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Power.Unit
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence

/-!
# Injectivity of the original punctured infinity coordinate map

Equal affine x programs identify the prepared parameters' base powers.
The same balanced polynomial then identifies the original inverse-unit
caches. Equal affine y programs identify the parameters' root powers,
cancelling the retained unit cache with its own division preparation.
The computed coprime divided powers and their original Bézout
certificate recover the two original coherent parameter programs.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity

open Purelib
open Purelib.Polynomial
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods (ObservationNeighborhood)
open Purelib.RootIsolation.Power.Track (Neighborhood)
open Purelib.RootIsolation.Power.Track.Neighborhood (Coordinates)

variable {sheets : Nat}

/-- Equal original affine base programs identify the prepared parameter powers used by that same chart.

Chordal inversion recovers the two original power streams at independent stages. Their
geometric power laws then identify the powers of the two prepared parameters.
-/
private def base_power_equivalent (curve : Curve sheets) (first second : GeometricApproximation)
    (firstApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation first.toApproximation).name.process)
    (secondApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation second.toApproximation).name.process)
    (bases : NamedEquivalent (progressiveBase curve first firstApart).name
      (progressiveBase curve second secondApart).name) :
    NamedEquivalent (Power.namedPower (first.prepared firstApart) curve.infinityBasePower).name
      (Power.namedPower (second.prepared secondApart) curve.infinityBasePower).name := by
  let m := curve.infinityBasePower
  let firstBase := progressiveBaseSamples curve first firstApart
  let secondBase := progressiveBaseSamples curve second secondApart
  have power_nonzero (source : GeometricApproximation) (apart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation source.toApproximation).name.process) (i : Nat) :
      (source.power m).sample i ≠ 0 := by
    rw [source.power_sample]
    exact Algebra.Field.ExplicitField.pow_ne_zero_of_ne_zero (source.sample_nonzero apart i) m
  have inverse (source : GeometricApproximation) (apart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation source.toApproximation).name.process) (i : Nat) :
      (progressiveBaseSamples curve source apart).sample i = ((source.power m).sample i)⁻¹ := by
    rw [progressiveBaseSamples_sample, source.power_sample]
  have powers := GeometricApproximation.equivalentOfReciprocalReadings
    (first.power m) (second.power m) firstBase secondBase (power_nonzero first firstApart)
    (power_nonzero second secondApart) (inverse first firstApart) (inverse second secondApart)
    (firstBase.equivalent_of_named secondBase bases)
  have prepared (source : GeometricApproximation) (apart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation source.toApproximation).name.process) :=
    (source.power_equivalent_namedPower m).trans (Power.namedPower_respects
      (CoherentNamed.ofApproximation source.toApproximation) (source.prepared apart)
      (source.preparedEquivalent apart) m)
  exact (prepared first firstApart).symm.trans
    ((Sequence.Name.Equivalence.approximationEquivalent_toNamed powers).trans (prepared second secondApart))

/-- Equal prepared base powers identify the original inverse-unit programs in the same infinity chart.

Finite power substitution transports both original parameter preparations
to the same reversed-polynomial input. The original inverse comparison
retains both progressive cache families and their actual residual payments.
-/
private def unit_value_equivalent_of_base_power (curve : Curve sheets)
    {count : Nat} {site : ObservationNeighborhood (curve.infinityPolynomial curve.infinityBasePower) count}
    {ambient : Purelib.Geometry.Rational.Box}
    {track : RootIsolation.Power.Track
      ((curve.infinityPolynomial curve.infinityBasePower).eval site.center) curve.rootDegree ambient}
    {neighborhood : Neighborhood (curve.infinityPolynomial curve.infinityBasePower) curve.rootDegree site track}
    (bank : Coordinates neighborhood)
    (first second : GeometricApproximation)
    {firstInside : ∀ index, bank.box.Contains (first.sample index)}
    {secondInside : ∀ index, bank.box.Contains (second.sample index)}
    (firstCoordinate : bank.Progressive first firstInside)
    (secondCoordinate : bank.Progressive second secondInside)
    (firstApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation first.toApproximation).name.process)
    (secondApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation second.toApproximation).name.process)
    (powers : NamedEquivalent (Power.namedPower (first.prepared firstApart) curve.infinityBasePower).name
      (Power.namedPower (second.prepared secondApart) curve.infinityBasePower).name) :
    NamedEquivalent firstCoordinate.value.name secondCoordinate.value.name := by
  let firstName := CoherentNamed.ofApproximation first.toApproximation
  let secondName := CoherentNamed.ofApproximation second.toApproximation
  let reversed := Dense.Gaussian.Reciprocal.reversed curve.polynomial
  have rawPowers := (Power.namedPower_respects firstName (first.prepared firstApart)
    (first.preparedEquivalent firstApart) curve.infinityBasePower).trans
      (powers.trans (Power.namedPower_respects secondName (second.prepared secondApart)
        (second.preparedEquivalent secondApart) curve.infinityBasePower).symm)
  have evaluated := Horner.horner_respects
    (Power.namedPower firstName curve.infinityBasePower) (Power.namedPower secondName curve.infinityBasePower)
    (CoherentNamed.Coherence.exact 0) (CoherentNamed.Coherence.exact 0)
    rawPowers (NamedEquivalent.refl _) reversed.coeffs
  have balanced := (Substitution.power reversed curve.infinityBasePower first).trans
    (evaluated.trans (Substitution.power reversed curve.infinityBasePower second).symm)
  exact RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.equivalent_of_parameter_values
    firstCoordinate secondCoordinate balanced

/-- Equal affine readings identify the prepared root powers of the original parameters.

The base-power comparison identifies the actual inverse-unit caches. One
retained residual floor prepares those same two caches for cancellation;
each parameter still uses its own original division certificate.
-/
private def value_power_equivalent (curve : Curve sheets)
    {count : Nat} {site : ObservationNeighborhood (curve.infinityPolynomial curve.infinityBasePower) count}
    {ambient : Purelib.Geometry.Rational.Box}
    {track : RootIsolation.Power.Track
      ((curve.infinityPolynomial curve.infinityBasePower).eval site.center) curve.rootDegree ambient}
    {neighborhood : Neighborhood (curve.infinityPolynomial curve.infinityBasePower) curve.rootDegree site track}
    (bank : Coordinates neighborhood)
    (first second : GeometricApproximation)
    {firstInside : ∀ index, bank.box.Contains (first.sample index)}
    {secondInside : ∀ index, bank.box.Contains (second.sample index)}
    (firstCoordinate : bank.Progressive first firstInside)
    (secondCoordinate : bank.Progressive second secondInside)
    (firstApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation first.toApproximation).name.process)
    (secondApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation second.toApproximation).name.process)
    (basePowers : NamedEquivalent (Power.namedPower (first.prepared firstApart) curve.infinityBasePower).name
      (Power.namedPower (second.prepared secondApart) curve.infinityBasePower).name)
    (values : NamedEquivalent
      (valueOfParameter curve (first.prepared firstApart) (first.preparedApart firstApart) firstCoordinate.value).name
      (valueOfParameter curve (second.prepared secondApart)
        (second.preparedApart secondApart) secondCoordinate.value).name) :
    NamedEquivalent (Power.namedPower (first.prepared firstApart) curve.infinityRootPower).name
      (Power.namedPower (second.prepared secondApart) curve.infinityRootPower).name := by
  let preparation := RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.ValuePreparation.ofCoordinates
    bank
  let firstUnit := preparation.value firstCoordinate
  let secondUnit := preparation.value secondCoordinate
  have rawUnits := unit_value_equivalent_of_base_power curve bank first second
    firstCoordinate secondCoordinate firstApart secondApart basePowers
  have units := (preparation.equivalent firstCoordinate).symm.trans
    (rawUnits.trans (preparation.equivalent secondCoordinate))
  have firstPreparing := CoherentNamed.divPower.respects firstCoordinate.value firstUnit
    (first.prepared firstApart) (first.prepared firstApart)
    (first.preparedApart firstApart) (first.preparedApart firstApart)
    (preparation.equivalent firstCoordinate) (NamedEquivalent.refl _) curve.infinityRootPower
  have secondPreparing := CoherentNamed.divPower.respects secondCoordinate.value secondUnit
    (second.prepared secondApart) (second.prepared secondApart)
    (second.preparedApart secondApart) (second.preparedApart secondApart)
    (preparation.equivalent secondCoordinate) (NamedEquivalent.refl _) curve.infinityRootPower
  exact CoherentNamed.divPower.denominators_of_equivalent firstUnit secondUnit
    (first.prepared firstApart) (second.prepared secondApart) (preparation.apart firstCoordinate)
    (first.preparedApart firstApart) (second.preparedApart secondApart) curve.infinityRootPower units
    (firstPreparing.symm.trans (values.trans secondPreparing))

/-- Equal actual affine channels identify the divided-base powers of the original unit names across banks.

Both parameters and both unit names are supplied retained values. Their own
whole-ball apartness clears the original quotients. No shared inverse bank,
component equality or equality of producer functions is assumed.
-/
def unit_powers_of_images (curve : Curve sheets)
    (firstParameter secondParameter firstUnit secondUnit : CoherentNamed)
    (firstApart : Name.Basic.Named.Apart firstParameter.name)
    (secondApart : Name.Basic.Named.Apart secondParameter.name)
    (bases : NamedEquivalent (baseOfParameter curve firstParameter firstApart).name
      (baseOfParameter curve secondParameter secondApart).name)
    (values : NamedEquivalent (valueOfParameter curve firstParameter firstApart firstUnit).name
      (valueOfParameter curve secondParameter secondApart secondUnit).name) :
    NamedEquivalent (Power.namedPower firstUnit curve.infinityBasePower).name
      (Power.namedPower secondUnit curve.infinityBasePower).name := by
  have basePowers := CoherentNamed.divPower.denominators_of_equivalent
    (CoherentNamed.Coherence.exact 1) (CoherentNamed.Coherence.exact 1) firstParameter secondParameter
    (Name.Apart.Exact.exactApart 1 (by decide)) firstApart secondApart curve.infinityBasePower
    (NamedEquivalent.refl _) bases
  exact CoherentNamed.divPower.numerator_powers_of_equivalent firstUnit secondUnit firstParameter secondParameter
    firstApart secondApart curve.infinityBasePower curve.infinityRootPower basePowers values

/-- The divided-power affine map of one supplied original inverse bank is injective on its coherent parameters.

Both parameters and inverse families belong to the same original chart.
Their actual affine x and y comparisons recover the two primitive parameter
powers. The computed quotient Bézout certificate and the second parameter's
original apartness then identify the original geometric programs.
-/
def parameters_equivalent_of_values (curve : Curve sheets)
    {count : Nat} {site : ObservationNeighborhood (curve.infinityPolynomial curve.infinityBasePower) count}
    {ambient : Purelib.Geometry.Rational.Box}
    {track : RootIsolation.Power.Track
      ((curve.infinityPolynomial curve.infinityBasePower).eval site.center) curve.rootDegree ambient}
    {neighborhood : Neighborhood (curve.infinityPolynomial curve.infinityBasePower) curve.rootDegree site track}
    (bank : Coordinates neighborhood)
    (first second : GeometricApproximation)
    {firstInside : ∀ index, bank.box.Contains (first.sample index)}
    {secondInside : ∀ index, bank.box.Contains (second.sample index)}
    (firstCoordinate : bank.Progressive first firstInside)
    (secondCoordinate : bank.Progressive second secondInside)
    (firstApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation first.toApproximation).name.process)
    (secondApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation second.toApproximation).name.process)
    (bases : NamedEquivalent (progressiveBase curve first firstApart).name
      (progressiveBase curve second secondApart).name)
    (values : NamedEquivalent
      (valueOfParameter curve (first.prepared firstApart) (first.preparedApart firstApart) firstCoordinate.value).name
      (valueOfParameter curve (second.prepared secondApart)
        (second.preparedApart secondApart) secondCoordinate.value).name) :
    Equivalent first.toApproximation second.toApproximation := by
  have basePowers := base_power_equivalent curve first second firstApart secondApart bases
  have rootPowers := value_power_equivalent curve bank first second
    firstCoordinate secondCoordinate firstApart secondApart basePowers values
  have prepared := Power.namedPower_eq_of_coprime (first.prepared firstApart) (second.prepared secondApart)
    (second.preparedApart secondApart) curve.infinityPowersCoprime basePowers rootPowers
  exact GeometricApproximation.equivalent_of_named first second
    ((first.preparedEquivalent firstApart).trans (prepared.trans (second.preparedEquivalent secondApart).symm))

/-- The divided-power punctured infinity map is injective on its original coherent parameters.

Both parameters and inverse families belong to the same original chart.
Their actual affine x and y comparisons recover the two primitive parameter
powers. The computed quotient Bézout certificate and the second parameter's
original apartness then identify the original geometric programs.
-/
def parameters_equivalent_of_affine (curve : Curve sheets) (sheet : Fin sheets)
    (first second : GeometricApproximation)
    {firstInside : ∀ index, (curve.infinityInverseCoordinates sheet).box.Contains (first.sample index)}
    {secondInside : ∀ index, (curve.infinityInverseCoordinates sheet).box.Contains (second.sample index)}
    (firstCoordinate : (curve.infinityInverseCoordinates sheet).Progressive first firstInside)
    (secondCoordinate : (curve.infinityInverseCoordinates sheet).Progressive second secondInside)
    (firstApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation first.toApproximation).name.process)
    (secondApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation second.toApproximation).name.process)
    (bases : NamedEquivalent (progressiveBase curve first firstApart).name
      (progressiveBase curve second secondApart).name)
    (values : NamedEquivalent
      (progressiveValue curve sheet first firstInside firstCoordinate firstApart).name
      (progressiveValue curve sheet second secondInside secondCoordinate secondApart).name) :
    Equivalent first.toApproximation second.toApproximation := by
  exact parameters_equivalent_of_values curve (curve.infinityInverseCoordinates sheet) first second
    firstCoordinate secondCoordinate firstApart secondApart bases
    ((valueSamples_equivalent curve first firstApart firstCoordinate.geometric).trans
      (values.trans (valueSamples_equivalent curve second secondApart secondCoordinate.geometric).symm))

/-- Equivalent actual affine sample streams identify the original parameters in the divided-power infinity chart.

Each affine sample stream agrees with its same original division program
and inverse caches. Those retained comparisons transport both supplied
sample equivalences to the original punctured map's injectivity certificate.
-/
def parameters_equivalent_of_samples (curve : Curve sheets) (sheet : Fin sheets)
    (first second : GeometricApproximation)
    {firstInside : ∀ index, (curve.infinityInverseCoordinates sheet).box.Contains (first.sample index)}
    {secondInside : ∀ index, (curve.infinityInverseCoordinates sheet).box.Contains (second.sample index)}
    (firstCoordinate : (curve.infinityInverseCoordinates sheet).Progressive first firstInside)
    (secondCoordinate : (curve.infinityInverseCoordinates sheet).Progressive second secondInside)
    (firstApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation first.toApproximation).name.process)
    (secondApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation second.toApproximation).name.process)
    (bases : Equivalent (progressiveBaseSamples curve first firstApart).toApproximation
      (progressiveBaseSamples curve second secondApart).toApproximation)
    (values : Equivalent
      (progressiveValueSamples curve sheet first firstInside firstCoordinate firstApart).toApproximation
      (progressiveValueSamples curve sheet second secondInside secondCoordinate secondApart).toApproximation) :
    Equivalent first.toApproximation second.toApproximation :=
  parameters_equivalent_of_affine curve sheet first second firstCoordinate secondCoordinate firstApart secondApart
    (Sequence.Name.Equivalence.approximationEquivalent_toNamed bases)
    (Sequence.Name.Equivalence.approximationEquivalent_toNamed values)

end Purelib.Curves.Superelliptic.Charts.Infinity
