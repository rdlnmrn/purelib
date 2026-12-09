module

import Purelib.Data.Gaussian.Power.Bounds
import Purelib.Geometry.Rational.Box.Interior
import Purelib.Approximation.Gaussian.Geometric.Tail
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Data.Nat.Order
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Geometry.Rational.Box.Bounds

public import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates
public import Purelib.RootIsolation.Track.Inverse.CoordinateSamples
public import Purelib.Approximation.Gaussian.Sequence.Arithmetic.Power
import Purelib.Approximation.Gaussian.Process.Sampling
import Purelib.Approximation.Gaussian.Geometric.Power
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Dense.Gaussian.Derivative.Separation.Basic
import Purelib.Polynomial.Dense.Gaussian.Derivative.Separation.Bezout
import Purelib.Polynomial.Power.Gaussian
import Purelib.Polynomial.Power.Gaussian.Squarefree
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Rational
open Purelib.Data.Rat.Fraction
open Purelib.RootIsolation.Track.Inverse

/-!
# Original polynomial power sheets over finite-request parameter streams

The actual parameter polynomial is evaluated on its same retained geometric
samples. Its displaced values supply the original source power polynomial's
constant-fibre targets. Paid inverse readings retain that same source owner
and satisfy the actual curve equation at the original parameter stream.
-/

public section

namespace Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods
open Purelib.Data.Gaussian.Power.Bounds

variable {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
  {degree : Nat.Positive.RootDegree} {count : Nat} {site : ObservationNeighborhood polynomial count}
  {ambient : Box} {track : Power.Track (polynomial.eval site.center) degree ambient}
  {neighborhood : Neighborhood polynomial degree site track}

/-- Displace the same retained polynomial parameter samples from their original observation value. -/
@[expose] def parameterDelta (_coordinates : Coordinates neighborhood) (input : GeometricApproximation) :
    GeometricApproximation :=
  (Geometric.polynomialEval polynomial input).sub (GeometricApproximation.exact (polynomial.eval site.center))

/-- Each displaced parameter sample is its actual original polynomial value minus the original observation value. -/
theorem parameterDelta_sample (coordinates : Coordinates neighborhood) (input : GeometricApproximation) (index : Nat) :
    (coordinates.parameterDelta input).sample index =
      polynomial.eval (input.sample index) - polynomial.eval site.center :=
  (GeometricApproximation.sub_sample _ _ _).trans (by rw [Geometric.polynomialEval_sample]; rfl)

/-- All actual displaced parameter samples lie in the same original inverse-target region. -/
theorem parameterDelta_inside (coordinates : Coordinates neighborhood) (input : GeometricApproximation)
    (inside : ∀ index, coordinates.box.Contains (input.sample index)) (index : Nat) :
    coordinates.inverse.fibre.box.Contains ((coordinates.parameterDelta input).sample index) := by
  rw [coordinates.parameterDelta_sample input index]
  exact coordinates.target_inside (inside index)

/-- Original inverse caches and paid stages over the same retained polynomial-parameter input stream.

The parameter stream, its original coordinate region and complete source
power owner remain indices. The exact defined view retains the shared
inverse-coordinate sample family, without introducing another nominal root.
-/
@[expose] def Progressive (coordinates : Coordinates neighborhood) (input : GeometricApproximation)
    (inside : ∀ index, coordinates.box.Contains (input.sample index)) : Type 1 :=
  Neighborhood.CoordinateSamples coordinates.inverse (coordinates.parameterDelta input)
    (coordinates.parameterDelta_inside input inside)

namespace Progressive

variable {coordinates : Coordinates neighborhood} {input : GeometricApproximation}
  {inside : ∀ index, coordinates.box.Contains (input.sample index)}

/-- Construct requested inverse caches from the original polynomial input samples and the same original source owner. -/
@[expose] def ofInput (coordinates : Coordinates neighborhood) (input : GeometricApproximation)
    (inside : ∀ index, coordinates.box.Contains (input.sample index)) : Progressive coordinates input inside :=
  Neighborhood.CoordinateSamples.ofInput coordinates.inverse
    (coordinates.parameterDelta input)
    (coordinates.parameterDelta_inside input inside)

section InputPreparation

open Purelib.Data.Gaussian.Basic (Canonical)
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Derivative
open Polynomial.Power

/-- Prepared numerical context and original samples for one polynomial-parameter input.

The original coordinate bank and input remain indices. The exact source
value, source polynomial, separation and displaced stream are retained
beside the original sample family; future stages consume that same context.
-/
@[expose] def InputPreparation (actualCoordinates : Coordinates neighborhood)
    (actualInput : GeometricApproximation)
    (actualInside : ∀ index, actualCoordinates.box.Contains (actualInput.sample index)) :=
  (_centerValue : {value : Canonical // value = polynomial.eval site.center}) ×
    (_sourcePolynomial : {value : CoefficientPolynomial //
      value = Gaussian.rootPolynomial (polynomial.eval site.center) degree}) ×
      (_sourceSeparation : {value : Separation.Basic.Certificate
        (Gaussian.rootPolynomial (polynomial.eval site.center) degree) ambient //
        value = neighborhood.sourceSeparation}) ×
        (_parameterDelta : {value : GeometricApproximation //
          value = actualCoordinates.parameterDelta actualInput}) ×
          Progressive actualCoordinates actualInput actualInside

/-- Prepare the original numerical context before retaining its progressive sample family.

The supplied polynomial has an exact identity with the indexed original.
That type index is transported to the actual value while the original
observation and inverse bank remain supplied data. The same center value
and source polynomial feed the separation and displaced input before any
stage is requested.
-/
def prepareInput (actualPolynomial : CoefficientPolynomial) {originalPolynomial : CoefficientPolynomial}
    (samePolynomial : actualPolynomial = originalPolynomial) (actualDegree : Nat.Positive.RootDegree)
    {actualCount : Nat} (actualSite : ObservationNeighborhood originalPolynomial actualCount)
    (actualAmbient : Box)
    {actualTrack : RootIsolation.Power.Track (originalPolynomial.eval actualSite.center)
      actualDegree actualAmbient}
    {actualNeighborhood : Neighborhood originalPolynomial actualDegree actualSite actualTrack}
    (actualCoordinates : Coordinates actualNeighborhood) (actualInput : GeometricApproximation)
    (actualInside : ∀ index, actualCoordinates.box.Contains (actualInput.sample index)) :
    InputPreparation (polynomial := originalPolynomial) (degree := actualDegree) (count := actualCount)
      (site := actualSite) (ambient := actualAmbient) (track := actualTrack)
      (neighborhood := actualNeighborhood) actualCoordinates actualInput actualInside := by
  subst originalPolynomial
  exact
    let centerValue := actualPolynomial.eval actualSite.center
    let sourcePolynomial := Gaussian.rootPolynomial centerValue actualDegree
    let sourceSeparation : Separation.Basic.Certificate sourcePolynomial actualAmbient :=
      Separation.Bezout.ofSquarefree (p := sourcePolynomial)
        (Gaussian.Squarefree.squarefree
          (actualNeighborhood.parameter_nonzero actualNeighborhood.center_inside) actualDegree) actualAmbient
    let parameterDelta := (Geometric.polynomialEval actualPolynomial actualInput).sub
      (GeometricApproximation.exact centerValue)
    let samples : Progressive actualCoordinates actualInput actualInside :=
      Neighborhood.CoordinateSamples.ofInput
        (polynomial := sourcePolynomial) (ambient := actualAmbient) (track := actualTrack)
        (separation := sourceSeparation) actualCoordinates.inverse parameterDelta
        (actualCoordinates.parameterDelta_inside actualInput actualInside)
    ⟨⟨centerValue, rfl⟩, ⟨sourcePolynomial, rfl⟩, ⟨sourceSeparation, rfl⟩,
      ⟨parameterDelta, rfl⟩, samples⟩

namespace InputPreparation

/-- Read the same retained original polynomial value at the observation center. -/
@[expose] def centerValue (preparation : InputPreparation coordinates input inside) :
    {value : Canonical // value = polynomial.eval site.center} := preparation.1

/-- Read the same original source polynomial supplied to progressive samples. -/
@[expose] def sourcePolynomial (preparation : InputPreparation coordinates input inside) :
    {value : CoefficientPolynomial //
      value = Gaussian.rootPolynomial (polynomial.eval site.center) degree} := preparation.2.1

/-- Read the same prepared derivative separation of the original source polynomial. -/
@[expose] def sourceSeparation (preparation : InputPreparation coordinates input inside) :
    {value : Separation.Basic.Certificate
      (Gaussian.rootPolynomial (polynomial.eval site.center) degree) ambient //
      value = neighborhood.sourceSeparation} := preparation.2.2.1

/-- Read the same displaced parameter stream retained before stage observations. -/
@[expose] def parameterDelta (preparation : InputPreparation coordinates input inside) :
    {value : GeometricApproximation // value = coordinates.parameterDelta input} := preparation.2.2.2.1

/-- Read the original sample family over the same inverse bank and parameter input. -/
@[expose] def samples (preparation : InputPreparation coordinates input inside) :
    Progressive coordinates input inside := preparation.2.2.2.2

/-- The retained preparation preserves the original complete sample at each requested stage. -/
private theorem preparedSampleAgreement (actualPolynomial : CoefficientPolynomial)
    (samePolynomial : actualPolynomial = polynomial) (stage : Nat) :
    ((prepareInput actualPolynomial samePolynomial degree site ambient coordinates input inside).samples stage) =
      ofInput coordinates input inside stage := by
  subst polynomial
  rfl

/-- Every requested sample is the original inverse coordinate and paid floor at that same stage.

The agreement is pointwise in the stage and preserves the complete original
Sample, including its coordinate cache, target and selected residual floor.
No equality between stream functions or independent root owners is used.
-/
theorem prepare_sample (actualPolynomial : CoefficientPolynomial)
    (samePolynomial : actualPolynomial = polynomial) (stage : Nat) :
    ((prepareInput actualPolynomial samePolynomial degree site ambient coordinates input inside).samples stage) =
      ofInput coordinates input inside stage :=
  preparedSampleAgreement actualPolynomial samePolynomial stage

end InputPreparation

end InputPreparation

/-- Read the actual retained inverse samples with their shared original source and target movement bound. -/
@[expose] def geometric (samples : Progressive coordinates input inside) : GeometricApproximation :=
  Neighborhood.CoordinateSamples.geometric samples

/-- Read the original inverse output over the same finite-request polynomial parameter as its coherent name. -/
@[expose] def value (samples : Progressive coordinates input inside) : CoherentNamed :=
  CoherentNamed.ofApproximation samples.geometric.toApproximation

/-- Transport the same progressive cache family along equality of its original coordinate bank.

The input and actual sample caches are retained. Each parameter-containment
certificate is transported pointwise to the equal bank; no source owner,
inverse preparation or input sample is rebuilt.
-/
@[expose] def castCoordinates {otherCoordinates : Coordinates neighborhood}
    (same : coordinates = otherCoordinates) (samples : Progressive coordinates input inside) :
    Progressive otherCoordinates input (fun index =>
      Eq.mp (congrArg (fun bank => bank.box.Contains (input.sample index)) same) (inside index)) := by
  cases same
  exact samples

/-- Coordinate-bank transport preserves the complete original geometric sample program. -/
theorem castCoordinates_geometric {otherCoordinates : Coordinates neighborhood}
    (same : coordinates = otherCoordinates) (samples : Progressive coordinates input inside) :
    (samples.castCoordinates same).geometric = samples.geometric := by
  cases same
  rfl

/-- Coordinate-bank transport preserves the same original coherent inverse reading. -/
theorem castCoordinates_value {otherCoordinates : Coordinates neighborhood}
    (same : coordinates = otherCoordinates) (samples : Progressive coordinates input inside) :
    (samples.castCoordinates same).value = samples.value := by
  cases same
  rfl

/-- Every progressive sheet reading remains in its original indexing source winding box. -/
theorem sample_inside_original (samples : Progressive coordinates input inside) (index : Nat) :
    track.initial.box.Contains (samples.geometric.sample index) :=
  coordinates.inverse.refinesInitial.contains (samples index).reading_inside

/-- Original progressive power-sheet samples have a uniform polynomial parameter bound and both residual payments.

Both families keep the same original inverse source. The actual input
samples lie in its parameter box, whose coefficient-fold Lipschitz bound
controls their polynomial values. Independent output indices retain their
own paid geometric residual allowances and the original derivative margin.
-/
theorem readings_bound {otherInput : GeometricApproximation}
    {otherInside : ∀ index, coordinates.box.Contains (otherInput.sample index)}
    (first : Progressive coordinates input inside) (second : Progressive coordinates otherInput otherInside)
    (firstIndex secondIndex : Nat) :
    Gaussian.Norm.Basic.normSq (first.geometric.sample firstIndex - second.geometric.sample secondIndex) ≤
      16 * (Dense.Gaussian.Bounds.Box.denseLipschitzBound polynomial coordinates.box *
        Gaussian.Norm.Basic.normSq (input.sample firstIndex - otherInput.sample secondIndex) +
        quarterRadius 1 firstIndex +
        quarterRadius 1 secondIndex) / neighborhood.sourceSeparation.margin := by
  have original := Neighborhood.CoordinateSamples.readings_bound
    first second firstIndex secondIndex
  rw [coordinates.parameterDelta_sample, coordinates.parameterDelta_sample] at original
  have scalar : (polynomial.eval (input.sample firstIndex) - polynomial.eval site.center) -
      (polynomial.eval (otherInput.sample secondIndex) - polynomial.eval site.center) =
        polynomial.eval (input.sample firstIndex) - polynomial.eval (otherInput.sample secondIndex) := by ring1
  rw [scalar] at original
  have movement := Dense.Gaussian.Bounds.Box.normSq_eval_sub_eval_le_denseLipschitzBound polynomial
    (inside firstIndex) (otherInside secondIndex)
  have paid := Order.Arithmetic.add_le_add_direct
    (Order.Arithmetic.add_le_add_direct movement
      (Data.Rat.Fraction.Order.Basic.le_refl (quarterRadius 1 firstIndex)))
    (Data.Rat.Fraction.Order.Basic.le_refl (quarterRadius 1 secondIndex))
  exact original.trans (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct paid (by decide))
    (Data.Rat.Fraction.Order.Field.inv_pos_direct neighborhood.sourceSeparation.margin_pos).le)

/-- Powers of two same-source progressive readings retain the original independent residual and displacement payments.

The same original source box bounds both actual output readings. Its owned
finite power slope multiplies the existing two-index inverse bound; the
two parameter observations and both quarter allowances remain distinct.
-/
theorem power_readings_bound {otherInput : GeometricApproximation}
    {otherInside : ∀ index, coordinates.box.Contains (otherInput.sample index)}
    (first : Progressive coordinates input inside) (second : Progressive coordinates otherInput otherInside)
    (exponent firstIndex secondIndex : Nat) :
    Gaussian.Norm.Basic.normSq (first.geometric.sample firstIndex ^ exponent -
      second.geometric.sample secondIndex ^ exponent) ≤
      ApproximationQuotientVariation.powerSlope track.initial.box.normSqBound exponent *
        (16 * (Dense.Gaussian.Bounds.Box.denseLipschitzBound polynomial coordinates.box *
          Gaussian.Norm.Basic.normSq (input.sample firstIndex - otherInput.sample secondIndex) +
          quarterRadius 1 firstIndex +
          quarterRadius 1 secondIndex) /
            neighborhood.sourceSeparation.margin) :=
  (ApproximationQuotientVariation.normSq_pow_sub_pow_le track.initial.box.normSqBound_nonneg exponent
    (track.initial.box.normSq_le_normSqBound (first.sample_inside_original firstIndex))
    (track.initial.box.normSq_le_normSqBound (second.sample_inside_original secondIndex))).trans
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (first.readings_bound second firstIndex secondIndex)
        (ApproximationQuotientVariation.powerSlope_nonnegative track.initial.box.normSqBound_nonneg exponent))

/-- A paid powered displacement from one actual retained center reading stays in the same original outer box.

The inner box contains that exact retained center reading's finite power.
The same-source progressive estimate pays the displayed strict-box gap,
including both independent residual allowances and the actual parameter
movement. This finite scalar implication does not assert a spatial payment
for a curve-facing constructor.
-/
theorem power_sample_inside_of_bound {otherInput : GeometricApproximation}
    {otherInside : ∀ index, coordinates.box.Contains (otherInput.sample index)}
    (first : Progressive coordinates input inside) (second : Progressive coordinates otherInput otherInside)
    (exponent firstIndex secondIndex : Nat) (inner outer : Box) (strict : inner.StrictInterior outer)
    (referenceInside : inner.Contains (second.geometric.sample secondIndex ^ exponent))
    (paid : ApproximationQuotientVariation.powerSlope track.initial.box.normSqBound exponent *
      (16 * (Dense.Gaussian.Bounds.Box.denseLipschitzBound polynomial coordinates.box *
        Gaussian.Norm.Basic.normSq (input.sample firstIndex - otherInput.sample secondIndex) +
        quarterRadius 1 firstIndex +
        quarterRadius 1 secondIndex) /
          neighborhood.sourceSeparation.margin) ≤ (Box.Interior.strictBoxGap inner outer / 2) ^ 2) :
    outer.Contains (first.geometric.sample firstIndex ^ exponent) :=
  Box.Interior.contains_of_normSq_sub_le_halfGap strict referenceInside
    ((first.power_readings_bound second exponent firstIndex secondIndex).trans paid)

/-- Powers of actual progressive outputs in separated paid tail boxes cannot be operationally equivalent.

Both original progressive outputs and their independent finite floors stay
fixed. Geometric power and tail sample readbacks transport the original
named-power comparison to the same two supplied source boxes.
-/
theorem power_values_not_equivalent_of_separated
    {otherAmbient : Box} {otherTrack : Power.Track (polynomial.eval site.center) degree otherAmbient}
    {otherNeighborhood : Neighborhood polynomial degree site otherTrack}
    {otherCoordinates : Coordinates otherNeighborhood} {otherInput : GeometricApproximation}
    {otherInside : ∀ index, otherCoordinates.box.Contains (otherInput.sample index)}
    (first : Progressive coordinates input inside) (second : Progressive otherCoordinates otherInput otherInside)
    (exponent firstFloor secondFloor : Nat) (firstBox secondBox : Box)
    (firstInside : ∀ index, firstFloor ≤ index → firstBox.Contains (first.geometric.sample index ^ exponent))
    (secondInside : ∀ index, secondFloor ≤ index → secondBox.Contains (second.geometric.sample index ^ exponent))
    (separated : firstBox.Separated secondBox) :
    NamedEquivalent (Name.Coherent.Power.namedPower first.value exponent).name
      (Name.Coherent.Power.namedPower second.value exponent).name → False := by
  intro same
  let firstPower := first.geometric.power exponent
  let secondPower := second.geometric.power exponent
  have powers : NamedEquivalent firstPower.toApproximation.toNamed secondPower.toApproximation.toNamed :=
    (first.geometric.power_equivalent_namedPower exponent).trans
      (same.trans (second.geometric.power_equivalent_namedPower exponent).symm)
  have original := GeometricApproximation.equivalent_of_named firstPower secondPower powers
  have tails := (firstPower.tail_equivalent firstFloor).symm.trans
    (original.trans (secondPower.tail_equivalent secondFloor))
  apply Equivalent.not_of_separated (firstBox := firstBox) (secondBox := secondBox) _ _ separated tails
  · intro index
    have later : firstFloor ≤ max firstFloor index :=
      (Data.Nat.Order.max_eq_natMax firstFloor index).symm ▸ Data.Nat.Order.le_max_left firstFloor index
    exact Eq.mpr (congrArg (fun point : Gaussian.Basic.Canonical => firstBox.Contains point)
      ((firstPower.tail_sample firstFloor index).trans (first.geometric.power_sample exponent _)))
        (firstInside _ later)
  · intro index
    have later : secondFloor ≤ max secondFloor index :=
      (Data.Nat.Order.max_eq_natMax secondFloor index).symm ▸ Data.Nat.Order.le_max_left secondFloor index
    exact Eq.mpr (congrArg (fun point : Gaussian.Basic.Canonical => secondBox.Contains point)
      ((secondPower.tail_sample secondFloor index).trans (second.geometric.power_sample exponent _)))
        (secondInside _ later)

/-- Every possible progressive sheet reading retains its same original indexing source winding box. -/
theorem value_possible_inside_original (samples : Progressive coordinates input inside)
    (state : samples.value.name.process.State) {candidate : Gaussian.Basic.Canonical}
    (possible : samples.value.name.process.Possible state candidate) : track.initial.box.Contains candidate := by
  change samples.geometric.toApproximation.Possible state candidate at possible
  rcases possible with ⟨later, _order, rfl⟩
  exact samples.sample_inside_original later

/-- Distinct original separated source owners remain distinct over their actual retained parameter streams.

Both progressive names retain every possible reading in their own original
source winding boxes. Their displayed positive separation gap contradicts
an operational comparison at that same squared gap.
-/
theorem values_not_equivalent_of_source_separated
    {otherAmbient : Box} {otherTrack : Power.Track (polynomial.eval site.center) degree otherAmbient}
    {otherNeighborhood : Neighborhood polynomial degree site otherTrack}
    {otherCoordinates : Coordinates otherNeighborhood} {otherInput : GeometricApproximation}
    {otherInside : ∀ index, otherCoordinates.box.Contains (otherInput.sample index)}
    (first : Progressive coordinates input inside) (second : Progressive otherCoordinates otherInput otherInside)
    (separated : track.initial.box.Separated otherTrack.initial.box) :
    NamedEquivalent first.value.name second.value.name → False := by
  intro equivalent
  let certificate := Box.separationCertificate separated
  let comparison := equivalent.compare 0 0 (certificate.gap ^ 2)
    (Order.Arithmetic.pow_pos_direct certificate.positive 2)
  have close := comparison.close (Nat.le_refl comparison.leftIndex) (Nat.le_refl comparison.rightIndex)
  have firstContained := first.value_possible_inside_original
    (Process.Sampling.stateAt first.value.name.process first.value.name.state comparison.leftIndex)
    (Process.Sampling.witnessAt_possible _ _ _)
  have secondContained := second.value_possible_inside_original
    (Process.Sampling.stateAt second.value.name.process second.value.name.state comparison.rightIndex)
    (Process.Sampling.witnessAt_possible _ _ _)
  exact (not_lt_of_ge (certificate.lower firstContained secondContained)) close

/-- Progressive sheet samples satisfy their original polynomial power equation with the retained paid allowance. -/
theorem sample_power_residual (samples : Progressive coordinates input inside) (index : Nat) :
    Gaussian.Norm.Basic.normSq (samples.geometric.sample index ^ degree.value - polynomial.eval (input.sample index)) ≤
      quarterRadius 1 index := by
  have residual := (samples index).reading_residual
  rw [Power.Gaussian.rootPolynomial_eval] at residual
  let reading := samples.geometric.sample index
  change Gaussian.Norm.Basic.normSq (reading ^ degree.value - polynomial.eval site.center -
    (coordinates.parameterDelta input).sample index) ≤ _ at residual
  rw [coordinates.parameterDelta_sample input index] at residual
  have scalar : reading ^ degree.value - polynomial.eval site.center -
      (polynomial.eval (input.sample index) - polynomial.eval site.center) =
        reading ^ degree.value - polynomial.eval (input.sample index) := by ring1
  rw [scalar] at residual
  exact residual

/-- The actual progressive sheet satisfies the original curve equation at the same retained coherent parameter name.

Both named powers and Horner evaluation compare to their original synchronized
sample programs. The paid root residual relates those exact programs; the
parameter name is built from the same supplied input stream and its own
movement and center-bound certificates.
-/
@[expose] def power_equation (samples : Progressive coordinates input inside) :
    NamedEquivalent (Name.Coherent.Power.positivePower samples.value (degree.value - 1)).name
      (Horner.polynomialEval polynomial (CoherentNamed.ofApproximation input.toApproximation)).name := by
  let output := samples.geometric
  let powered := Geometric.polynomialEval (Power.Gaussian.rootPolynomial 0 degree) output
  let radicand := Geometric.polynomialEval polynomial input
  have residual : ∀ index, Gaussian.Norm.Basic.normSq (powered.sample index - radicand.sample index) ≤
      quarterRadius 1 index := by
    intro index
    rw [Geometric.polynomialEval_sample, Geometric.polynomialEval_sample,
      Power.Gaussian.rootPolynomial_eval, Gaussian.Basic.sub_zero]
    exact samples.sample_power_residual index
  have poweredNamed := Sequence.Arithmetic.Power.positivePower_toApproximation output.toApproximation (degree.value - 1)
  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt degree.positive)] at poweredNamed
  have pointwise := Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq
      (Sequence.Arithmetic.Power.approximation output.toApproximation degree.value) powered.toApproximation (by
        intro index
        change output.sample index ^ degree.value =
          (Geometric.polynomialEval (Power.Gaussian.rootPolynomial 0 degree) output).sample index
        rw [Geometric.polynomialEval_sample, Power.Gaussian.rootPolynomial_eval, Gaussian.Basic.sub_zero]))
  have evaluated := Geometric.polynomialEval_equivalent polynomial (CoherentNamed.ofApproximation input.toApproximation)
    input (NamedEquivalent.refl _)
  exact poweredNamed.trans (pointwise.trans
    ((Sequence.Name.Equivalence.approximationEquivalent_toNamed
      (powered.equivalent_of_residual radicand 1 (show (0 : Data.Rat.Fraction.Rational) ≤ 1 by decide) residual)).trans
        evaluated.symm))

/-- A power-equation program in the original small source agrees with the retained progressive sheet.

The incoming geometric samples stay in the same original inverse source
box. Its displayed power equation and the cached sheet equation compare
their actual power samples. Subtracting the original observation value
gives equal source-polynomial values; the retained derivative margin then
identifies the original incoming program and inverse cache family.
-/
def equivalent_of_power_equation (samples : Progressive coordinates input inside)
    (candidate : GeometricApproximation)
    (contained : ∀ index, coordinates.inverse.state.box.Contains (candidate.sample index))
    (equation : NamedEquivalent
      (Name.Coherent.Power.positivePower (CoherentNamed.ofApproximation candidate.toApproximation)
        (degree.value - 1)).name
      (Horner.polynomialEval polynomial (CoherentNamed.ofApproximation input.toApproximation)).name) :
    NamedEquivalent (CoherentNamed.ofApproximation candidate.toApproximation).name samples.value.name := by
  let candidateName := CoherentNamed.ofApproximation candidate.toApproximation
  have candidateConvention := Name.Coherent.Power.positivePower_equivalent_namedPower candidateName (degree.value - 1)
  have outputConvention := Name.Coherent.Power.positivePower_equivalent_namedPower samples.value (degree.value - 1)
  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt degree.positive)] at candidateConvention outputConvention
  have powers := (candidate.power_equivalent_namedPower degree.value).trans
    (candidateConvention.symm.trans
      (equation.trans (samples.power_equation.symm.trans
        (outputConvention.trans (samples.geometric.power_equivalent_namedPower degree.value).symm))))
  have actualPowers := GeometricApproximation.equivalent_of_named
    (candidate.power degree.value) (samples.geometric.power degree.value) powers
  have sourceValues : Equivalent
      (Geometric.polynomialEval (Power.Gaussian.rootPolynomial (polynomial.eval site.center) degree)
        candidate).toApproximation
      (Geometric.polynomialEval (Power.Gaussian.rootPolynomial (polynomial.eval site.center) degree)
        samples.geometric).toApproximation :=
    { compare := by
        intro firstStart secondStart target positive
        let comparison := actualPowers.compare firstStart secondStart target positive
        exact
          { leftIndex := comparison.leftIndex
            rightIndex := comparison.rightIndex
            left_ge := comparison.left_ge
            right_ge := comparison.right_ge
            close := by
              intro firstLater secondLater firstOrder secondOrder
              have close := comparison.close firstOrder secondOrder
              change Data.Gaussian.Norm.Basic.normSq
                ((candidate.power degree.value).sample firstLater -
                  (samples.geometric.power degree.value).sample secondLater) < target at close
              rw [GeometricApproximation.power_sample, GeometricApproximation.power_sample] at close
              change Data.Gaussian.Norm.Basic.normSq
                ((Geometric.polynomialEval
                  (Power.Gaussian.rootPolynomial (polynomial.eval site.center) degree)
                  candidate).sample firstLater -
                (Geometric.polynomialEval
                  (Power.Gaussian.rootPolynomial (polynomial.eval site.center) degree)
                  samples.geometric).sample secondLater) < target
              rw [Geometric.polynomialEval_sample, Geometric.polynomialEval_sample,
                Power.Gaussian.rootPolynomial_eval, Power.Gaussian.rootPolynomial_eval]
              rw [show (candidate.sample firstLater ^ degree.value - polynomial.eval site.center) -
                (samples.geometric.sample secondLater ^ degree.value - polynomial.eval site.center) =
                  candidate.sample firstLater ^ degree.value - samples.geometric.sample secondLater ^ degree.value by
                    ring1]
              exact close } }
  exact Neighborhood.CoordinateSamples.equivalent_of_values
    samples candidate contained sourceValues

/-- Operationally equal polynomial parameter values give equal retained inverse sheets in the same original source.

Each parameter polynomial is evaluated on its own original geometric stream.
The original observation constant is subtracted from both actual sample
programs. Their retained comparison then pays the same source derivative
margin and both original inverse residual allowances.
-/
@[expose] def equivalent_of_parameter_values {otherInput : GeometricApproximation}
    {otherInside : ∀ index, coordinates.box.Contains (otherInput.sample index)}
    (first : Progressive coordinates input inside) (second : Progressive coordinates otherInput otherInside)
    (equivalent : NamedEquivalent
      (Horner.polynomialEval polynomial (CoherentNamed.ofApproximation input.toApproximation)).name
      (Horner.polynomialEval polynomial (CoherentNamed.ofApproximation otherInput.toApproximation)).name) :
    NamedEquivalent first.value.name second.value.name := by
  let firstValues := Geometric.polynomialEval polynomial input
  let secondValues := Geometric.polynomialEval polynomial otherInput
  have firstEvaluation := Geometric.polynomialEval_equivalent polynomial
    (CoherentNamed.ofApproximation input.toApproximation) input (NamedEquivalent.refl _)
  have secondEvaluation := Geometric.polynomialEval_equivalent polynomial
    (CoherentNamed.ofApproximation otherInput.toApproximation) otherInput (NamedEquivalent.refl _)
  have namedValues := firstEvaluation.symm.trans (equivalent.trans secondEvaluation)
  have actualValues := firstValues.equivalent_of_named secondValues namedValues
  have displaced := firstValues.sub_exact_equivalent secondValues (polynomial.eval site.center) actualValues
  exact Neighborhood.CoordinateSamples.equivalent_of_inputs first second displaced

/-- A progressive family with constant actual parameters agrees with a retained coordinate at that same point.

The original input stream and its cache family remain unchanged. Scalar
sample identities give a constant displaced target; inverse comparison
then identifies the existing progressive value with the supplied original
point-coordinate cache, retaining both families and their actual floors.
-/
def constant_equivalent (samples : Progressive coordinates input inside)
    (point : Gaussian.Basic.Canonical) (pointInside : coordinates.box.Contains point)
    (parameters : ∀ index, input.sample index = point)
    (coordinate : Coordinate coordinates point pointInside) :
    NamedEquivalent samples.value.name coordinate.value.name := by
  let target := polynomial.eval point - polynomial.eval site.center
  let constant := Neighborhood.CoordinateSamples.ofCoordinate
    (targetInside := coordinates.target_inside pointInside) coordinate
  have displaced : Equivalent (coordinates.parameterDelta input).toApproximation
      (GeometricApproximation.exact target).toApproximation :=
    Equivalent.of_constant_samples _ _ target (by
      intro index
      change (coordinates.parameterDelta input).sample index = target
      rw [coordinates.parameterDelta_sample, parameters index]) (fun _ => rfl)
  exact (Neighborhood.CoordinateSamples.equivalent_of_inputs
    samples constant displaced).trans
    (Neighborhood.CoordinateSamples.ofCoordinate_equivalent
      (targetInside := coordinates.target_inside pointInside) coordinate)

/-- A constant-parameter progressive sheet agrees with the original cached coordinate at that same exact parameter.

The displaced polynomial samples have the same exact target at every index.
Their finite comparison transports the progressive inverse to a family
retaining the supplied original coordinate cache. The original inverse
comparison then recovers that cache's same operational value.
-/
@[expose] def exact_equivalent (point : Gaussian.Basic.Canonical) (pointInside : coordinates.box.Contains point)
    (samples : Progressive coordinates (GeometricApproximation.exact point) (fun _ => pointInside))
    (coordinate : Coordinate coordinates point pointInside) :
    NamedEquivalent samples.value.name coordinate.value.name := by
  let target := polynomial.eval point - polynomial.eval site.center
  let constant := Neighborhood.CoordinateSamples.ofCoordinate
    (targetInside := coordinates.target_inside pointInside) coordinate
  have displaced : Equivalent (coordinates.parameterDelta (GeometricApproximation.exact point)).toApproximation
      (GeometricApproximation.exact target).toApproximation :=
    Equivalent.of_constant_samples _ _ target (by
      intro index
      change (coordinates.parameterDelta (GeometricApproximation.exact point)).sample index = target
      rw [coordinates.parameterDelta_sample, GeometricApproximation.exact_sample]) (fun _ => rfl)
  exact (Neighborhood.CoordinateSamples.equivalent_of_inputs
    samples constant displaced).trans
    (Neighborhood.CoordinateSamples.ofCoordinate_equivalent
      (targetInside := coordinates.target_inside pointInside) coordinate)

end Progressive

end Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates
