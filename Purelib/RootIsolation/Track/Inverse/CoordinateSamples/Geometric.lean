module

import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.Power
import Purelib.Polynomial.Power.Gaussian
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Nat.Positive
public import Purelib.RootIsolation.Track.Inverse.CoordinateSamples
import Purelib.RootIsolation.Track.Inverse.Target
import Purelib.RootIsolation.Track.Basic
import Purelib.RootIsolation.Track.Inverse
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Derivative.Separation.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Approximation.Gaussian.Geometric

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Geometric inverse outputs from retained numerical parents

The original sample family remains unchanged. Exact identities transport its
indexed polynomial, separation and input to supplied actual values before
the existing geometric materializer reads their numerical fields.
-/

public section

namespace Purelib.RootIsolation.Track.Inverse.Neighborhood.CoordinateSamples

open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Derivative.Separation.Basic (Certificate)
open Purelib.Geometry.Rational (Box)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

/-- Materialize the original sample output using supplied polynomial, separation and input values.

The three identities change only the indexed parents. The actual inverse
neighborhood and complete sample family are passed to the original
materializer after that transport; its original geometric constructor then
reads those supplied values.
-/
def geometricOfValues (actualPolynomial : CoefficientPolynomial)
    {originalPolynomial : CoefficientPolynomial} (samePolynomial : actualPolynomial = originalPolynomial)
    (actualAmbient : Box) {actualTrack : Basic.WindingOneTrack originalPolynomial actualAmbient}
    (actualSeparation : Certificate originalPolynomial actualAmbient)
    {originalSeparation : Certificate originalPolynomial actualAmbient}
    (sameSeparation : actualSeparation = originalSeparation)
    (actualNeighborhood : Neighborhood actualTrack originalSeparation)
    (actualInput : GeometricApproximation) {originalInput : GeometricApproximation}
    (sameInput : actualInput = originalInput)
    {inside : ∀ index, actualNeighborhood.fibre.box.Contains (originalInput.sample index)}
    (samples : CoordinateSamples actualNeighborhood originalInput inside) : GeometricApproximation := by
  subst originalPolynomial
  subst originalSeparation
  subst originalInput
  exact geometric (polynomial := actualPolynomial) (ambient := actualAmbient) (track := actualTrack)
    (separation := actualSeparation) samples

/-- Materialization from the same numerical parents preserves the complete original geometric output. -/
theorem geometricOfValues_eq (actualPolynomial : CoefficientPolynomial)
    {originalPolynomial : CoefficientPolynomial} (samePolynomial : actualPolynomial = originalPolynomial)
    (actualAmbient : Box) {actualTrack : Basic.WindingOneTrack originalPolynomial actualAmbient}
    (actualSeparation : Certificate originalPolynomial actualAmbient)
    {originalSeparation : Certificate originalPolynomial actualAmbient}
    (sameSeparation : actualSeparation = originalSeparation)
    (actualNeighborhood : Neighborhood actualTrack originalSeparation)
    (actualInput : GeometricApproximation) {originalInput : GeometricApproximation}
    (sameInput : actualInput = originalInput)
    {inside : ∀ index, actualNeighborhood.fibre.box.Contains (originalInput.sample index)}
    (samples : CoordinateSamples actualNeighborhood originalInput inside) :
    geometricOfValues actualPolynomial samePolynomial actualAmbient actualSeparation sameSeparation
      actualNeighborhood actualInput sameInput samples = geometric samples := by
  subst originalPolynomial
  subst originalSeparation
  subst originalInput
  rfl

open Purelib
open Purelib.Data
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

variable {polynomial : CoefficientPolynomial} {ambient : Box}
  {track : Basic.WindingOneTrack polynomial ambient}
  {separation : Certificate polynomial ambient}
  {neighborhood : Neighborhood track separation}
  {input : GeometricApproximation}
  {inside : ∀ index, neighborhood.fibre.box.Contains (input.sample index)}

/-- Eventual source containment and equality of actual powers identify the same retained inverse output.

The original source polynomial is the displayed power polynomial. Its
Horner comparison subtracts the same exact source coefficient from both
actual power channels. The supplied retained tail then enters the original
inverse uniqueness operation without another root or coordinate.
-/
def equivalent_of_powers_after (samples : CoordinateSamples neighborhood input inside)
    (source : Gaussian.Basic.Canonical) (degree : Nat.Positive.RootDegree)
    (polynomial_eq : polynomial = Polynomial.Power.Gaussian.rootPolynomial source degree)
    (candidate : GeometricApproximation) (floor : Nat)
    (retained : {value : GeometricApproximation // value = candidate.tail floor})
    (contained : ∀ index, floor ≤ index → neighborhood.state.box.Contains (candidate.sample index))
    (output : {value : GeometricApproximation // value = samples.geometric})
    (powers : NamedEquivalent
      (Name.Coherent.Power.namedPower (CoherentNamed.ofApproximation candidate.toApproximation) degree.value).name
      (Name.Coherent.Power.namedPower (CoherentNamed.ofApproximation output.val.toApproximation) degree.value).name) :
    NamedEquivalent (CoherentNamed.ofApproximation candidate.toApproximation).name
      (CoherentNamed.ofApproximation output.val.toApproximation).name := by
  let candidateName := CoherentNamed.ofApproximation candidate.toApproximation
  let outputName := CoherentNamed.ofApproximation output.val.toApproximation
  let negative := CoherentNamed.Coherence.exact (-source)
  let sumComparison := Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects
    (Name.Coherent.Power.namedPower candidateName degree.value)
    (Name.Coherent.Power.namedPower outputName degree.value) negative negative
    powers (NamedEquivalent.refl _)
  have candidatePower := Horner.polynomialEval_rootPolynomial source degree candidateName
  have outputPower := Horner.polynomialEval_rootPolynomial source degree outputName
  have candidateAtPolynomial : NamedEquivalent (Horner.polynomialEval polynomial candidateName).name
      (CoherentNamed.add (Name.Coherent.Power.namedPower candidateName degree.value) negative).name :=
    Eq.mpr (congrArg (fun polynomial => NamedEquivalent (Horner.polynomialEval polynomial candidateName).name
      (CoherentNamed.add (Name.Coherent.Power.namedPower candidateName degree.value) negative).name)
        polynomial_eq) candidatePower
  have outputAtPolynomial : NamedEquivalent (Horner.polynomialEval polynomial outputName).name
      (CoherentNamed.add (Name.Coherent.Power.namedPower outputName degree.value) negative).name :=
    Eq.mpr (congrArg (fun polynomial => NamedEquivalent (Horner.polynomialEval polynomial outputName).name
      (CoherentNamed.add (Name.Coherent.Power.namedPower outputName degree.value) negative).name)
        polynomial_eq) outputPower
  let candidateValues := Geometric.polynomialEval polynomial candidate
  let outputValues := Geometric.polynomialEval polynomial output.val
  let candidateReading := Geometric.polynomialEval_equivalent polynomial candidateName candidate
    (NamedEquivalent.refl _)
  let outputReading := Geometric.polynomialEval_equivalent polynomial outputName output.val
    (NamedEquivalent.refl _)
  let actualValues := GeometricApproximation.equivalent_of_named candidateValues outputValues
    (candidateReading.symm.trans (candidateAtPolynomial.trans
      (sumComparison.trans (outputAtPolynomial.symm.trans outputReading))))
  let values := Eq.mp (congrArg (fun program : GeometricApproximation =>
    Equivalent candidateValues.toApproximation
      (Geometric.polynomialEval polynomial program).toApproximation) output.property) actualValues
  exact samples.equivalent_of_values_after candidate floor retained contained values output

section ScalarReadings

open Purelib.Polynomial
open Purelib.Data.Rat

variable {otherInput : GeometricApproximation}
  {otherInside : ∀ index, neighborhood.fibre.box.Contains (otherInput.sample index)}

/-- The same supplied scalar reading meets the original inverse sample's derivative margin.

The equality identifies only the displayed Gaussian reading. Its complete
sample family, original source owner and paid derivative stage stay fixed.
-/
theorem derivative_lower_of_sample (samples : CoordinateSamples neighborhood input inside)
    (index : Nat) (value : Gaussian.Basic.Canonical)
    (sample_eq : value = samples.geometric.sample index) :
    separation.margin ≤ Gaussian.Norm.Basic.normSq ((Dense.Gaussian.GCD.derivative polynomial).eval value) := by
  have original : separation.margin ≤ Gaussian.Norm.Basic.normSq
      ((Dense.Gaussian.GCD.derivative polynomial).eval (samples.geometric.sample index)) :=
    (samples index).reading_derivative_lower
  exact Eq.mpr (congrArg (fun current : Gaussian.Basic.Canonical => separation.margin ≤
    Gaussian.Norm.Basic.normSq ((Dense.Gaussian.GCD.derivative polynomial).eval current)) sample_eq) original

/-- The derivative at the same actual scalar inverse reading is nonzero.

Its positive original separation margin is applied before transporting
the reading. No polynomial or neighborhood owner is reconstructed.
-/
theorem derivative_ne_zero_of_sample (samples : CoordinateSamples neighborhood input inside)
    (index : Nat) (value : Gaussian.Basic.Canonical)
    (sample_eq : value = samples.geometric.sample index) :
    (Dense.Gaussian.GCD.derivative polynomial).eval value ≠ 0 := by
  have positive := separation.margin_pos.trans_le (samples.derivative_lower_of_sample index value sample_eq)
  intro zero
  exact positive.2 (((congrArg Gaussian.Norm.Basic.normSq zero).trans Gaussian.Norm.Basic.normSq_zero).le)

/-- The two-reading inverse estimate retains supplied scalar inputs, outputs and derivative values.

Every equality concerns one displayed reading of the original sample
families. Scalar transport preserves both independent residual allowances,
the original neighborhood coefficient and its actual derivative margin.
-/
theorem readings_remainder_bound_of_values
    (first : CoordinateSamples neighborhood input inside)
    (second : CoordinateSamples neighborhood otherInput otherInside) (firstIndex secondIndex : Nat)
    (leftValue rightValue leftTarget rightTarget derivativeValue : Gaussian.Basic.Canonical)
    (leftValue_eq : leftValue = first.geometric.sample firstIndex)
    (rightValue_eq : rightValue = second.geometric.sample secondIndex)
    (leftTarget_eq : leftTarget = input.sample firstIndex)
    (rightTarget_eq : rightTarget = otherInput.sample secondIndex)
    (derivative_eq : derivativeValue = (Dense.Gaussian.GCD.derivative polynomial).eval rightValue) :
    Gaussian.Norm.Basic.normSq
      (leftValue - rightValue - (leftTarget - rightTarget) / derivativeValue) ≤
      32 * (16 * neighborhood.remainder / separation.margin ^ 3) *
        (Gaussian.Norm.Basic.normSq (leftTarget - rightTarget) +
          quarterRadius 1 firstIndex +
          quarterRadius 1 secondIndex) ^ 2 +
        4 * (quarterRadius 1 firstIndex +
          quarterRadius 1 secondIndex) / separation.margin := by
  subst leftValue
  subst rightValue
  subst leftTarget
  subst rightTarget
  subst derivativeValue
  exact readings_remainder_bound first second firstIndex secondIndex

end ScalarReadings

end Purelib.RootIsolation.Track.Inverse.Neighborhood.CoordinateSamples
