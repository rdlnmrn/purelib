module

public import Purelib.Geometry.Projective.Chordal.Power
public import Purelib.Data.CCL.Encoding.Cylinder.Projective
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Curves.Superelliptic.Basic

public import Purelib.Curves.Superelliptic.Charts.Infinity.Neighborhoods
public import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Map
public import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Value
public import Purelib.Approximation.Gaussian.Name.Coherent.Apart.Scale
public import Purelib.Approximation.Gaussian.Name.Coherent.Power.Product
public import Purelib.Approximation.Gaussian.Name.Coherent.Power.Exact
public import Purelib.Approximation.Gaussian.Name.Coherent.Division.Power
public import Purelib.Approximation.Gaussian.Geometric.Apart
public import Purelib.Approximation.Gaussian.Geometric.Reciprocal
public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Equivalence
public import Purelib.Approximation.Gaussian.Name.Apart.Exact
import Purelib.Data.Gaussian.Conjugate.Arithmetic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.RootIsolation.Power.Track.Neighborhood

open Purelib.Approximation.Rational
open Purelib.RootIsolation.Power.Track

/-!
# Affine coordinate maps of retained infinity unit-root neighborhoods

At a nonzero infinity parameter, the computed ramification powers recover
the actual affine coordinates from the same cached unit-root value. Finite
named power laws and the original balanced polynomial establish the affine
curve equation, without selecting a different root occurrence.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

variable {sheets : Nat} {curve : Curve sheets} {sheet : Fin sheets}

open Purelib.Geometry.Projective
open Purelib.Data.CCL.Encoding

/-- The base map in the infinity chart, evaluated on the original homogeneous parameter. -/
@[expose] def projectiveBase {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (parameter : Line.GaussianLine) : Line.GaussianLine :=
  parameter.reciprocalPower curve.infinityBasePower

/-- The chart includes the point above parameter zero for every curve with the displayed degree bounds. -/
theorem projectiveBase_zero {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] :
    projectiveBase curve (Line.Proj.affine 0) = Line.Proj.omega :=
  Line.Proj.reciprocalPower_zero curve.infinityBasePower_pos

/-- All base readings above the same completed parameter prefix share one explicit squared-chordal spread.

The primitive ramification degree controls the factor even when a reading lies at infinity. -/
theorem projectiveBase_prefix {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) {blocks : List Block} {left right : Line.GaussianLine}
    (hl : Cylinder.Projective.ProjectiveRealizes blocks left)
    (hr : Cylinder.Projective.ProjectiveRealizes blocks right) :
    Chordal.Basic.chordalSq (projectiveBase curve left) (projectiveBase curve right) ≤
      Chordal.powerFactor curve.infinityBasePower * (1 / 2 : Fraction.Rational) ^ blocks.length :=
  (Chordal.chordalSq_reciprocalPower_le hl.valid hr.valid curve.infinityBasePower).trans
    (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct (hl.chordalSq_le_half_pow hr)
      (Chordal.powerFactor_nonnegative _))

/-- Recover the affine x name by division through the original primitive base power of an apart coherent parameter. -/
@[expose] def baseOfParameter {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (parameter : CoherentNamed)
    (apart : Name.Basic.Named.Apart parameter.name) : CoherentNamed :=
  CoherentNamed.divPower (CoherentNamed.Coherence.exact 1) parameter apart curve.infinityBasePower

/-- Scale a coherent unit coordinate by repeated division through the original primitive root power. -/
@[expose] def valueOfParameter {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (parameter : CoherentNamed)
    (apart : Name.Basic.Named.Apart parameter.name) (unit : CoherentNamed) : CoherentNamed :=
  CoherentNamed.divPower unit parameter apart curve.infinityRootPower

/-- Recover both affine channels using one supplied division-safe parameter and actual unit name.

Both quotients consume this same retained parameter and its original
whole-ball apartness. No preparation, root selection or inverse family is
constructed by the paired operation.
-/
@[expose] def imageOfParameter {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (parameter : CoherentNamed)
    (apart : Name.Basic.Named.Apart parameter.name) (unit : CoherentNamed) : CoherentNamed × CoherentNamed :=
  ⟨baseOfParameter curve parameter apart, valueOfParameter curve parameter apart unit⟩

/-- The affine base reads one original parameter sample, inverts it, and raises it to the primitive base power. -/
@[expose] def progressiveBaseSamples {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (input : Geometric.GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    Geometric.GeometricApproximation :=
  (input.reciprocal apart).samplePower curve.infinityBasePower

/-- Every displayed affine x sample is the exact inverse primitive power of the original parameter sample. -/
theorem progressiveBaseSamples_sample {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (input : Geometric.GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (index : Nat) : (progressiveBaseSamples curve input apart).sample index =
      (input.sample index ^ curve.infinityBasePower)⁻¹ :=
  ((input.reciprocal apart).power_sample curve.infinityBasePower index).symm.trans
    (input.reciprocal_power_sample apart curve.infinityBasePower index)

/-- Read the affine base from the reciprocal power of each original geometric parameter sample. -/
@[expose] def progressiveBase {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (input : Geometric.GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    CoherentNamed :=
  CoherentNamed.ofApproximation (progressiveBaseSamples curve input apart).toApproximation

/-- Read a prepared affine base through an independently retained reciprocal and its synchronized power samples.

The reciprocal comparison belongs to the supplied denominator. The comparison uses the displayed
power samples of that same reciprocal at each original stage. -/
def baseOfParameter_equivalent_of_reciprocal {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (parameter : CoherentNamed) (apart : Name.Basic.Named.Apart parameter.name)
    (reciprocal samples : Geometric.GeometricApproximation)
    (inverse : NamedEquivalent reciprocal.toApproximation.toNamed
      (CoherentNamed.div (CoherentNamed.Coherence.exact 1) parameter apart).name)
    (reading : ∀ i, samples.sample i = reciprocal.sample i ^ curve.infinityBasePower) :
    NamedEquivalent (baseOfParameter curve parameter apart).name samples.toApproximation.toNamed :=
  let m := curve.infinityBasePower
  let power := (Name.Coherent.Power.namedPower_respects
    (CoherentNamed.div (CoherentNamed.Coherence.exact 1) parameter apart)
    (CoherentNamed.ofApproximation reciprocal.toApproximation) inverse.symm m).trans
    (reciprocal.power_equivalent_namedPower_of_samples m samples reading).symm
  (CoherentNamed.divPower.by_reciprocal_power (CoherentNamed.Coherence.exact 1) parameter apart m).trans
    ((Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects _ _ _ _ power (NamedEquivalent.refl _)).trans
      (Arithmetic.Mul.coherentMul_one_right (CoherentNamed.ofApproximation samples.toApproximation)))

/-- The actual affine x division program agrees with its same retained reciprocal-power sample stream. -/
@[expose] def preparedBase_equivalent {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (input : Geometric.GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    NamedEquivalent (baseOfParameter curve (input.prepared apart) (input.preparedApart apart)).name
      (progressiveBaseSamples curve input apart).toApproximation.toNamed :=
  baseOfParameter_equivalent_of_reciprocal curve (input.prepared apart) (input.preparedApart apart)
    (input.reciprocal apart) (progressiveBaseSamples curve input apart) (input.reciprocal_equivalent apart)
    (fun _ => rfl)

/-- Scale actual unit samples by the same original parameter's reciprocal root power. -/
@[expose] def valueSamples {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (input : Geometric.GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (unit : Geometric.GeometricApproximation) : Geometric.GeometricApproximation :=
  ((input.reciprocal apart).samplePower curve.infinityRootPower).mul unit

/-- Scale the same original inverse-unit samples by the parameter's actual reciprocal root-power samples. -/
@[expose] def progressiveValueSamples (curve : Curve sheets) (sheet : Fin sheets)
    (input : Geometric.GeometricApproximation)
    (inside : ∀ index, (curve.infinityInverseCoordinates sheet).box.Contains (input.sample index))
    (coordinate : (curve.infinityInverseCoordinates sheet).Progressive input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    Geometric.GeometricApproximation :=
  valueSamples curve input apart coordinate.geometric

/-- Read the affine sheet channel from synchronized reciprocal-parameter and retained unit-root samples. -/
@[expose] def progressiveValue (curve : Curve sheets) (sheet : Fin sheets)
    (input : Geometric.GeometricApproximation)
    (inside : ∀ index, (curve.infinityInverseCoordinates sheet).box.Contains (input.sample index))
    (coordinate : (curve.infinityInverseCoordinates sheet).Progressive input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    CoherentNamed :=
  CoherentNamed.ofApproximation (progressiveValueSamples curve sheet input inside coordinate apart).toApproximation

/-- A primitive base power of one makes any actual reciprocal parameter a genuine inverse of the affine base map.

The reciprocal parameter supplies the only denominator guard. Its sample identity determines the
original affine base at every stage.
-/
def base_equivalent_of_reciprocal (curve : Curve sheets) (baseOne : curve.infinityBasePower = 1)
    (input : Geometric.GeometricApproximation)
    (parameter : Geometric.GeometricApproximation)
    (parameterApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation parameter.toApproximation).name.process)
    (samples : ∀ index, parameter.sample index = 1 / input.sample index) :
    NamedEquivalent (progressiveBase curve parameter parameterApart).name
      (CoherentNamed.ofApproximation input.toApproximation).name := by
  apply Sequence.Name.Equivalence.approximationEquivalent_toNamed
  apply Sequence.Equivalence.approximationEquivalentOfSamplesEq
  intro index
  change (progressiveBaseSamples curve parameter parameterApart).sample index = input.sample index
  rw [progressiveBaseSamples_sample, baseOne, pow_one, samples]
  change (1 * (input.sample index)⁻¹)⁻¹ = input.sample index
  rw [Gaussian.Basic.one_mul]
  by_cases zero : input.sample index = 0
  · rw [zero]
    rfl
  · exact Gaussian.Basic.Canonical.inv_inv_nonzero _ zero

/-- Equivalent retained parameter streams give equivalent prepared affine base coordinates.

Chordal inversion transports the independent sample clocks to the two reciprocal streams.
Their finite powers preserve that comparison.
-/
def progressiveBase_respects (curve : Curve sheets)
    (first second : Geometric.GeometricApproximation)
    (firstApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation first.toApproximation).name.process)
    (secondApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation second.toApproximation).name.process)
    (parameters : Equivalent first.toApproximation second.toApproximation) :
    NamedEquivalent (progressiveBase curve first firstApart).name
      (progressiveBase curve second secondApart).name :=
  let left := first.reciprocal firstApart
  let right := second.reciprocal secondApart
  let compared := Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (first.reciprocal_respects second firstApart secondApart parameters)
  (left.power_equivalent_namedPower_of_samples curve.infinityBasePower
    (progressiveBaseSamples curve first firstApart) (fun _ => rfl)).trans
    ((Name.Coherent.Power.namedPower_respects (CoherentNamed.ofApproximation left.toApproximation)
      (CoherentNamed.ofApproximation right.toApproximation) compared curve.infinityBasePower).trans
      (right.power_equivalent_namedPower_of_samples curve.infinityBasePower
        (progressiveBaseSamples curve second secondApart) (fun _ => rfl)).symm)

/-- Every scaled value sample uses the original input and actual unit at the same retained stage. -/
theorem valueSamples_sample {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (input : Geometric.GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (unit : Geometric.GeometricApproximation) (index : Nat) :
    (valueSamples curve input apart unit).sample index =
      (input.sample index ^ curve.infinityRootPower)⁻¹ * unit.sample index := by
  rw [valueSamples, Geometric.GeometricApproximation.samplePower_eq_power,
    Geometric.GeometricApproximation.mul_sample, input.reciprocal_power_sample]

/-- Repeated division agrees with supplied scaled samples through the same actual reciprocal-power comparison.

The denominator, apartness, scale and output are value arguments. The
supplied scale comparison is retained before the component callback; only
multiplication by that component's actual unit remains at this boundary.
-/
def valueSamples_equivalent_of_scale {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (parameter : CoherentNamed)
    (apart : Name.Basic.Named.Apart parameter.name)
    (unit scale output : Geometric.GeometricApproximation)
    (scaleEquivalent : NamedEquivalent
      (Name.Coherent.Power.namedPower
        (CoherentNamed.div (CoherentNamed.Coherence.exact 1) parameter apart) curve.infinityRootPower).name
      scale.toApproximation.toNamed)
    (samples : ∀ index, output.sample index = scale.sample index * unit.sample index) :
    NamedEquivalent
      (valueOfParameter curve parameter apart (CoherentNamed.ofApproximation unit.toApproximation)).name
      output.toApproximation.toNamed :=
  (CoherentNamed.divPower.by_reciprocal_power (CoherentNamed.ofApproximation unit.toApproximation)
    parameter apart curve.infinityRootPower).trans
      ((Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
        (Name.Coherent.Power.namedPower
          (CoherentNamed.div (CoherentNamed.Coherence.exact 1) parameter apart) curve.infinityRootPower)
        (CoherentNamed.ofApproximation scale.toApproximation)
        (CoherentNamed.ofApproximation unit.toApproximation) (CoherentNamed.ofApproximation unit.toApproximation)
        scaleEquivalent (NamedEquivalent.refl _)).trans
          (Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise
            scale.toApproximation unit.toApproximation output.toApproximation samples))

/-- The original division program agrees with the actual supplied unit's scaled synchronized samples. -/
@[expose] def valueSamples_equivalent {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (input : Geometric.GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (unit : Geometric.GeometricApproximation) :
    NamedEquivalent
      (valueOfParameter curve (input.prepared apart) (input.preparedApart apart)
        (CoherentNamed.ofApproximation unit.toApproximation)).name
      (valueSamples curve input apart unit).toApproximation.toNamed := by
  let reciprocal := input.reciprocal apart
  let scale := reciprocal.samplePower curve.infinityRootPower
  let denominator := input.prepared apart
  let guard := input.preparedApart apart
  let inverse := CoherentNamed.div (CoherentNamed.Coherence.exact 1) denominator guard
  have compared := (Name.Coherent.Power.namedPower_respects inverse (CoherentNamed.ofApproximation
    reciprocal.toApproximation) (input.reciprocal_equivalent apart).symm curve.infinityRootPower).trans
    (reciprocal.power_equivalent_namedPower_of_samples curve.infinityRootPower scale (fun _ => rfl)).symm
  exact valueSamples_equivalent_of_scale curve denominator guard unit scale (valueSamples curve input apart unit)
    compared (scale.mul_sample unit)

/-- A phase multiplying the parameter divides the synchronized affine sheet reading by its primitive power.

The rotated and original unit streams may sample independently. Their operational agreement preserves
the sheet chosen by each inverse cache. Both parameters keep their own apartness certificates. -/
def valueSamples_phase (curve : Curve sheets) (input rotated unit rotatedUnit : Geometric.GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (rotatedApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation rotated.toApproximation).name.process)
    (phase : CoherentNamed) (phaseApart : Name.Basic.Named.Apart phase.name)
    (units : NamedEquivalent rotatedUnit.toApproximation.toNamed unit.toApproximation.toNamed)
    (parameters : NamedEquivalent (rotated.prepared rotatedApart).name
      (CoherentNamed.mul phase (input.prepared apart)).name) :
    NamedEquivalent (valueSamples curve rotated rotatedApart rotatedUnit).toApproximation.toNamed
      (CoherentNamed.divPower (CoherentNamed.ofApproximation (valueSamples curve input apart unit).toApproximation)
        phase phaseApart curve.infinityRootPower).name := by
  let n := curve.infinityRootPower
  let d := rotated.prepared rotatedApart
  let guard := rotated.preparedApart rotatedApart
  let u := CoherentNamed.ofApproximation unit.toApproximation
  have replace := CoherentNamed.divPower.respects (CoherentNamed.ofApproximation rotatedUnit.toApproximation) u
    d d guard guard units (NamedEquivalent.refl _) n
  have separate := CoherentNamed.divPower.by_product u d phase (input.prepared apart) guard phaseApart
    (input.preparedApart apart) parameters n
  have original := CoherentNamed.divPower.respects
    (valueOfParameter curve (input.prepared apart) (input.preparedApart apart) u)
    (CoherentNamed.ofApproximation (valueSamples curve input apart unit).toApproximation)
    phase phase phaseApart phaseApart (valueSamples_equivalent curve input apart unit) (NamedEquivalent.refl _) n
  exact (valueSamples_equivalent curve rotated rotatedApart rotatedUnit).symm.trans
    (replace.trans (separate.trans original))

/-- Equivalent parameter streams in the same original infinity chart give equivalent actual affine sheet readings.

Both inverse families retain their original source and sample caches. Horner
comparison identifies their balanced polynomial inputs, so the original
inverse comparison identifies their unit values. Their separate parameter
preparations then transport the actual primitive scaling quotients.
-/
def progressiveValue_respects (curve : Curve sheets) (sheet : Fin sheets)
    (first second : Geometric.GeometricApproximation)
    {firstInside : ∀ index, (curve.infinityInverseCoordinates sheet).box.Contains (first.sample index)}
    {secondInside : ∀ index, (curve.infinityInverseCoordinates sheet).box.Contains (second.sample index)}
    (firstCoordinate : (curve.infinityInverseCoordinates sheet).Progressive first firstInside)
    (secondCoordinate : (curve.infinityInverseCoordinates sheet).Progressive second secondInside)
    (firstApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation first.toApproximation).name.process)
    (secondApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation second.toApproximation).name.process)
    (parameters : Equivalent first.toApproximation second.toApproximation) :
    NamedEquivalent (progressiveValue curve sheet first firstInside firstCoordinate firstApart).name
      (progressiveValue curve sheet second secondInside secondCoordinate secondApart).name := by
  have names := Sequence.Name.Equivalence.approximationEquivalent_toNamed parameters
  have polynomialValues := Horner.horner_respects
    (CoherentNamed.ofApproximation first.toApproximation) (CoherentNamed.ofApproximation second.toApproximation)
    (CoherentNamed.Coherence.exact 0) (CoherentNamed.Coherence.exact 0)
    names (NamedEquivalent.refl _) (curve.infinityPolynomial curve.infinityBasePower).coeffs
  have units := Coordinates.Progressive.equivalent_of_parameter_values
    firstCoordinate secondCoordinate polynomialValues
  have compared := CoherentNamed.divPower.respects
    firstCoordinate.value secondCoordinate.value (first.prepared firstApart) (second.prepared secondApart)
    (first.preparedApart firstApart) (second.preparedApart secondApart) units
    ((first.preparedEquivalent firstApart).symm.trans (names.trans (second.preparedEquivalent secondApart)))
    curve.infinityRootPower
  exact (valueSamples_equivalent curve first firstApart firstCoordinate.geometric).symm.trans
    (compared.trans (valueSamples_equivalent curve second secondApart secondCoordinate.geometric))

/-- At every prepared parameter sample the projective base represents the original affine base sample. -/
theorem projectiveBase_equivalent_sample {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (input : Geometric.GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (index : Nat) : (projectiveBase curve (Line.Proj.affine (input.sample index))).Equivalent
      (Line.Proj.affine ((progressiveBaseSamples curve input apart).sample index)) := by
  rw [progressiveBaseSamples_sample]
  exact Line.Proj.reciprocalPower_equivalent_affine (input.sample_nonzero apart index) _

/-- Every displayed affine y sample scales that same stage's original retained inverse-unit reading. -/
theorem progressiveValueSamples_sample (curve : Curve sheets) (sheet : Fin sheets)
    (input : Geometric.GeometricApproximation)
    (inside : ∀ index, (curve.infinityInverseCoordinates sheet).box.Contains (input.sample index))
    (coordinate : (curve.infinityInverseCoordinates sheet).Progressive input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (index : Nat) : (progressiveValueSamples curve sheet input inside coordinate apart).sample index =
      (input.sample index ^ curve.infinityRootPower)⁻¹ *
        (Coordinates.Progressive.geometric coordinate).sample index := by
  exact valueSamples_sample curve input apart coordinate.geometric index

/-- The affine sheet channel reads its synchronized sample stream at the original stages. -/
@[expose] def progressiveValue_equivalent (curve : Curve sheets) (sheet : Fin sheets)
    (input : Geometric.GeometricApproximation)
    (inside : ∀ index, (curve.infinityInverseCoordinates sheet).box.Contains (input.sample index))
    (coordinate : (curve.infinityInverseCoordinates sheet).Progressive input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    NamedEquivalent (progressiveValue curve sheet input inside coordinate apart).name
      (progressiveValueSamples curve sheet input inside coordinate apart).toApproximation.toNamed :=
  NamedEquivalent.refl _

/-- A supplied unit residual yields the same original affine residual after primitive scaling.

The residual concerns the actual unit program, the original input and the
same balanced polynomial. The original scalar balance factors their exact
synchronized affine residual without selecting or preparing another unit.
-/
theorem valueSamples_power_residual {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (input : Geometric.GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (unit : Geometric.GeometricApproximation)
    (residual : ∀ index, Gaussian.Norm.Basic.normSq
      (unit.sample index ^ sheets - (curve.infinityPolynomial curve.infinityBasePower).eval (input.sample index)) ≤
        quarterRadius 1 index) (index : Nat) :
    Gaussian.Norm.Basic.normSq ((valueSamples curve input apart unit).sample index ^ sheets -
      curve.polynomial.eval ((progressiveBaseSamples curve input apart).sample index)) ≤
        quarterRadius
          (((input.reciprocal apart).power curve.infinityRootPower).power sheets).centerBound index := by
  let scale := (input.reciprocal apart).power curve.infinityRootPower
  let poweredScale := scale.power sheets
  have original := residual index
  change Gaussian.Norm.Basic.normSq (unit.sample index ^ sheets -
    (curve.infinityPolynomial curve.infinityBasePower).eval (input.sample index)) ≤
      quarterRadius 1 index at original
  have balance := curve.infinity_affine_scalar (input.sample index) (input.sample_nonzero apart index)
  have scaleSample : scale.sample index = (input.sample index ^ curve.infinityRootPower)⁻¹ :=
    input.reciprocal_power_sample apart curve.infinityRootPower index
  have factor : (valueSamples curve input apart unit).sample index ^ sheets -
      curve.polynomial.eval ((progressiveBaseSamples curve input apart).sample index) =
        poweredScale.sample index * (unit.sample index ^ sheets -
          (curve.infinityPolynomial curve.infinityBasePower).eval (input.sample index)) := by
    rw [valueSamples_sample, progressiveBaseSamples_sample,
      Geometric.GeometricApproximation.power_sample, scaleSample, ← balance,
      Algebra.Semiring.Normalization.product_pow]
    ring1
  rw [factor, Gaussian.Norm.Basic.normSq_mul]
  have bounded := Fraction.Order.Arithmetic.mul_le_mul_direct (poweredScale.sample_bounded index) original
    (Gaussian.Norm.Basic.normSq_nonneg _) poweredScale.centerBound_nonneg
  have scalar : poweredScale.centerBound * quarterRadius 1 index =
      quarterRadius poweredScale.centerBound index := by
    rw [quarterRadius_eq_mul_pow,
      quarterRadius_eq_mul_pow]
    ring1
  exact bounded.trans_eq scalar

/-- The actual affine sample power equation retains the same inverse-unit residual after primitive scaling.

The balanced infinity polynomial and primitive degree identity hold at every
original nonzero parameter sample. Clearing that exact identity factors the
affine residual by the actual scaling sample; its retained power bound pays
the original inverse-unit residual allowance.
-/
theorem progressiveValueSamples_power_residual (curve : Curve sheets) (sheet : Fin sheets)
    (input : Geometric.GeometricApproximation)
    (inside : ∀ index, (curve.infinityInverseCoordinates sheet).box.Contains (input.sample index))
    (coordinate : (curve.infinityInverseCoordinates sheet).Progressive input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (index : Nat) :
    Gaussian.Norm.Basic.normSq
      ((progressiveValueSamples curve sheet input inside coordinate apart).sample index ^ sheets -
        curve.polynomial.eval ((progressiveBaseSamples curve input apart).sample index)) ≤
      quarterRadius
        (((input.reciprocal apart).power curve.infinityRootPower).power sheets).centerBound index := by
  exact valueSamples_power_residual curve input apart coordinate.geometric
    (fun stage => coordinate.sample_power_residual stage) index

/-- The synchronized sheet and base samples satisfy the affine curve equation from the original unit residual. -/
@[expose] def equation_of_scaled_samples {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] (input : Geometric.GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (unit : Geometric.GeometricApproximation)
    (unitResidual : ∀ index, Gaussian.Norm.Basic.normSq
      (unit.sample index ^ sheets - (curve.infinityPolynomial curve.infinityBasePower).eval (input.sample index)) ≤
        quarterRadius 1 index) :
    NamedEquivalent (Name.Coherent.Power.positivePower
      (CoherentNamed.ofApproximation (valueSamples curve input apart unit).toApproximation) (sheets - 1)).name
      (Horner.polynomialEval curve.polynomial (progressiveBase curve input apart)).name := by
  let x := progressiveBaseSamples curve input apart
  let y := valueSamples curve input apart unit
  let powered := y.power sheets
  let target := Geometric.polynomialEval curve.polynomial x
  let scale := (((input.reciprocal apart).power curve.infinityRootPower).power sheets).centerBound
  have nonnegative : 0 ≤ scale :=
    (((input.reciprocal apart).power curve.infinityRootPower).power sheets).centerBound_nonneg
  have residual : ∀ index, Gaussian.Norm.Basic.normSq (powered.sample index - target.sample index) ≤
      quarterRadius scale index := by
    intro index
    rw [Geometric.GeometricApproximation.power_sample, Geometric.polynomialEval_sample]
    exact valueSamples_power_residual curve input apart unit unitResidual index
  have actualPower := Name.Coherent.Power.positivePower_equivalent_namedPower
    (CoherentNamed.ofApproximation y.toApproximation) (sheets - 1)
  rw [Nat.sub_add_cancel (show 1 ≤ sheets from
    (show 1 ≤ 2 by decide).trans curve.sheetsAtLeastTwo)] at actualPower
  have sampledPower := y.power_equivalent_namedPower sheets
  have compared := Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (powered.equivalent_of_residual target scale nonnegative residual)
  have evaluated := Geometric.polynomialEval_equivalent curve.polynomial (progressiveBase curve input apart) x
    (NamedEquivalent.refl _)
  exact actualPower.trans (sampledPower.symm.trans (compared.trans evaluated.symm))

/-- Actual unit samples with their original balanced residual give the original named affine curve equation. -/
@[expose] def equation_of_unit_samples {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] (input : Geometric.GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (unit : Geometric.GeometricApproximation)
    (unitResidual : ∀ index, Gaussian.Norm.Basic.normSq
      (unit.sample index ^ sheets - (curve.infinityPolynomial curve.infinityBasePower).eval (input.sample index)) ≤
        quarterRadius 1 index) :
    NamedEquivalent (Name.Coherent.Power.positivePower
      (valueOfParameter curve (input.prepared apart) (input.preparedApart apart)
        (CoherentNamed.ofApproximation unit.toApproximation)) (sheets - 1)).name
      (Horner.polynomialEval curve.polynomial (progressiveBase curve input apart)).name :=
  (Name.Coherent.Power.positivePower_respects _ _ (valueSamples_equivalent curve input apart unit) (sheets - 1)).trans
    (equation_of_scaled_samples curve input apart unit unitResidual)

/-- The actual prepared affine coordinates satisfy the original curve equation over their retained coherent parameter.

The synchronized unit residual identifies the sheet power with the polynomial evaluated at the original base samples.
Both readings use the same parameter stage and the original inverse cache.
-/
@[expose] def progressiveEquation (curve : Curve sheets) (sheet : Fin sheets)
    (input : Geometric.GeometricApproximation)
    (inside : ∀ index, (curve.infinityInverseCoordinates sheet).box.Contains (input.sample index))
    (coordinate : (curve.infinityInverseCoordinates sheet).Progressive input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    NamedEquivalent (Name.Coherent.Power.positivePower
      (progressiveValue curve sheet input inside coordinate apart) (sheets - 1)).name
      (Horner.polynomialEval curve.polynomial (progressiveBase curve input apart)).name := by
  exact equation_of_scaled_samples curve input apart coordinate.geometric
    (fun stage => coordinate.sample_power_residual stage)

/-- Recover the affine x coordinate from the actual infinity parameter and original computed base power. -/
@[expose] def base (curve : Curve sheets) (point : Gaussian.Basic.Canonical) : CoherentNamed :=
  CoherentNamed.Coherence.exact (point ^ curve.infinityBasePower)⁻¹

/-- A nonzero balanced unit radicand makes the reconstructed punctured affine fibre nonzero. -/
theorem affine_parameter_nonzero_of_unit (curve : Curve sheets) (point : Gaussian.Basic.Canonical)
    (nonzero : point ≠ 0)
    (unitNonzero : (curve.infinityPolynomial curve.infinityBasePower).eval point ≠ 0) :
    curve.polynomial.eval (point ^ curve.infinityBasePower)⁻¹ ≠ 0 := by
  have powerNonzero := Gaussian.Power.pow_ne_zero_direct point nonzero curve.infinityRootPower
  have scaleNonzero := Gaussian.Power.pow_ne_zero_direct _ (Gaussian.Field.inv_ne_zero_direct powerNonzero) sheets
  have product := Gaussian.Field.mul_ne_zero_direct scaleNonzero unitNonzero
  exact curve.infinity_affine_scalar point nonzero ▸ product

/-- A nonzero retained infinity parameter reconstructs an unramified original affine fibre.

The same original coordinate region keeps the balanced radicand nonzero.
Its scalar affine equation multiplies that radicand by a nonzero inverse
parameter power, proving the original defining polynomial is nonzero at
the reconstructed exact affine base point.
-/
theorem affine_parameter_nonzero (curve : Curve sheets) (sheet : Fin sheets) (point : Gaussian.Basic.Canonical)
    (inside : (curve.infinityInverseCoordinates sheet).box.Contains point) (nonzero : point ≠ 0) :
    curve.polynomial.eval (point ^ curve.infinityBasePower)⁻¹ ≠ 0 :=
  affine_parameter_nonzero_of_unit curve point nonzero
    ((curve.infinityInverseCoordinates sheet).parameter_nonzero inside)

/-- Recover the affine sheet name by scaling the same original cached infinity unit-root coordinate. -/
@[expose] def value (curve : Curve sheets) (sheet : Fin sheets) (point : Gaussian.Basic.Canonical)
    (inside : (curve.infinityInverseCoordinates sheet).box.Contains point)
    (coordinate : (curve.infinityInverseCoordinates sheet).Coordinate point inside) : CoherentNamed :=
  CoherentNamed.mul (CoherentNamed.Coherence.exact (point ^ curve.infinityRootPower)⁻¹) coordinate.value

/-- Exact-parameter repeated division recovers the original affine x name at the same nonzero parameter. -/
@[expose] def baseOfParameter_exact (curve : Curve sheets) (point : Gaussian.Basic.Canonical) (nonzero : point ≠ 0)
    (apart : Name.Basic.Named.Apart (CoherentNamed.Coherence.exact point).name) :
    NamedEquivalent (baseOfParameter curve (CoherentNamed.Coherence.exact point) apart).name (base curve point).name :=
  (CoherentNamed.divPower.by_exact (CoherentNamed.Coherence.exact 1) point nonzero apart
    curve.infinityBasePower).trans
      (Arithmetic.Mul.coherentMul_one_right (CoherentNamed.Coherence.exact (point ^ curve.infinityBasePower)⁻¹))

/-- Exact-parameter repeated division scales the same original cached unit coordinate as the original affine y map. -/
@[expose] def valueOfParameter_exact (curve : Curve sheets) (sheet : Fin sheets) (point : Gaussian.Basic.Canonical)
    (inside : (curve.infinityInverseCoordinates sheet).box.Contains point)
    (coordinate : (curve.infinityInverseCoordinates sheet).Coordinate point inside) (nonzero : point ≠ 0)
    (apart : Name.Basic.Named.Apart (CoherentNamed.Coherence.exact point).name) :
    NamedEquivalent (valueOfParameter curve (CoherentNamed.Coherence.exact point) apart coordinate.value).name
      (value curve sheet point inside coordinate).name :=
  CoherentNamed.divPower.by_exact coordinate.value point nonzero apart curve.infinityRootPower

/-- A prepared constant parameter recovers the original exact-parameter affine x name. -/
@[expose] def progressiveBase_exact (curve : Curve sheets) (point : Gaussian.Basic.Canonical)
    (apart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation (Geometric.GeometricApproximation.exact point).toApproximation).name.process) :
    NamedEquivalent (progressiveBase curve (Geometric.GeometricApproximation.exact point) apart).name
      (base curve point).name := by
  let input := Geometric.GeometricApproximation.exact point
  let output := (point ^ curve.infinityBasePower)⁻¹
  have readings := Sequence.Equivalence.approximationEquivalentOfSamplesEq
    (progressiveBaseSamples curve input apart).toApproximation
    (Geometric.GeometricApproximation.exact output).toApproximation
    (fun index => progressiveBaseSamples_sample curve input apart index)
  exact (Sequence.Name.Equivalence.approximationEquivalent_toNamed readings).trans
    (Geometric.exact_equivalent output).symm

/-- An actual parameter equivalent to a nonzero exact point scales equivalent supplied unit values identically.

The original repeated-division comparison keeps both actual parameter and
unit owners. Exact division then reads the original inverse primitive root
power, without constructing an inverse coordinate bank or unit output.
-/
def valueOfParameter_exact_of_equivalent (curve : Curve sheets) (point : Gaussian.Basic.Canonical)
    (nonzero : point ≠ 0) (parameter : CoherentNamed) (apart : Name.Basic.Named.Apart parameter.name)
    (parameterSame : NamedEquivalent parameter.name (CoherentNamed.Coherence.exact point).name)
    (unit exactUnit : CoherentNamed) (unitSame : NamedEquivalent unit.name exactUnit.name) :
    NamedEquivalent (valueOfParameter curve parameter apart unit).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (point ^ curve.infinityRootPower)⁻¹) exactUnit).name :=
  let exactApart := Name.Apart.Exact.exactApart point nonzero
  (CoherentNamed.divPower.respects unit exactUnit parameter (CoherentNamed.Coherence.exact point)
    apart exactApart unitSame parameterSame curve.infinityRootPower).trans
      (CoherentNamed.divPower.by_exact exactUnit point nonzero exactApart curve.infinityRootPower)

/-- A constant-parameter progressive affine y name recovers the same original cached exact-coordinate map.

The shared inverse comparison identifies the actual progressive cache
family with the supplied original coordinate. The same parameter preparation
compares to its exact name, and exact repeated division recovers the original
primitive scaling program.
-/
@[expose] def progressiveValue_exact (curve : Curve sheets) (sheet : Fin sheets) (point : Gaussian.Basic.Canonical)
    (inside : (curve.infinityInverseCoordinates sheet).box.Contains point)
    (samples : (curve.infinityInverseCoordinates sheet).Progressive (Geometric.GeometricApproximation.exact point)
      (fun _ => inside)) (coordinate : (curve.infinityInverseCoordinates sheet).Coordinate point inside)
    (nonzero : point ≠ 0)
    (apart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation (Geometric.GeometricApproximation.exact point).toApproximation).name.process) :
    NamedEquivalent
      (progressiveValue curve sheet (Geometric.GeometricApproximation.exact point) (fun _ => inside) samples apart).name
      (value curve sheet point inside coordinate).name := by
  let input := Geometric.GeometricApproximation.exact point
  let parameter := input.prepared apart
  let exactParameter := CoherentNamed.Coherence.exact point
  let exactApart := Name.Apart.Exact.exactApart point nonzero
  have parameterEquivalent : NamedEquivalent parameter.name exactParameter.name :=
    (input.preparedEquivalent apart).symm.trans (Geometric.exact_equivalent point).symm
  have unitEquivalent := Coordinates.Progressive.exact_equivalent
    point inside samples coordinate
  have quotients := CoherentNamed.divPower.respects
    (Coordinates.Progressive.value samples) coordinate.value
    parameter exactParameter (input.preparedApart apart) exactApart unitEquivalent parameterEquivalent
    curve.infinityRootPower
  exact (valueSamples_equivalent curve input apart samples.geometric).symm.trans
    (quotients.trans (valueOfParameter_exact curve sheet point inside coordinate nonzero exactApart))

/-- The inverse root-coordinate scaling is nonzero at every nonzero infinity parameter. -/
theorem rootScalar_nonzero (curve : Curve sheets) (point : Gaussian.Basic.Canonical) (nonzero : point ≠ 0) :
    (point ^ curve.infinityRootPower)⁻¹ ≠ 0 :=
  Gaussian.Basic.Canonical.inv_ne_zero (Gaussian.Power.pow_ne_zero_direct point nonzero curve.infinityRootPower)

/-- Prepare the actual affine sheet scaling from the same original cached infinity unit value. -/
@[expose] def preparedValue (curve : Curve sheets) (sheet : Fin sheets) (point : Gaussian.Basic.Canonical)
    (inside : (curve.infinityInverseCoordinates sheet).box.Contains point)
    (coordinate : (curve.infinityInverseCoordinates sheet).Coordinate point inside)
    (preparation : Neighborhood.Coordinates.ValuePreparation
      (curve.infinityInverseCoordinates sheet) point inside coordinate) (nonzero : point ≠ 0) : CoherentNamed :=
  preparation.value.scalePrepared preparation.apart (point ^ curve.infinityRootPower)⁻¹
    (rootScalar_nonzero curve point nonzero)

/-- The actual affine sheet denominator retains whole-ball apartness of its original prepared scaling. -/
@[expose] def preparedApart (curve : Curve sheets) (sheet : Fin sheets) (point : Gaussian.Basic.Canonical)
    (inside : (curve.infinityInverseCoordinates sheet).box.Contains point)
    (coordinate : (curve.infinityInverseCoordinates sheet).Coordinate point inside)
    (preparation : Neighborhood.Coordinates.ValuePreparation
      (curve.infinityInverseCoordinates sheet) point inside coordinate) (nonzero : point ≠ 0) :
    Name.Basic.Named.Apart (preparedValue curve sheet point inside coordinate preparation nonzero).name :=
  preparation.value.scalePreparedApart preparation.apart (point ^ curve.infinityRootPower)⁻¹
    (rootScalar_nonzero curve point nonzero)

/-- The prepared affine scaling agrees with the original infinity map's same cached unit coordinate. -/
@[expose] def preparedValue_equivalent (curve : Curve sheets) (sheet : Fin sheets) (point : Gaussian.Basic.Canonical)
    (inside : (curve.infinityInverseCoordinates sheet).box.Contains point)
    (coordinate : (curve.infinityInverseCoordinates sheet).Coordinate point inside)
    (preparation : Neighborhood.Coordinates.ValuePreparation
      (curve.infinityInverseCoordinates sheet) point inside coordinate) (nonzero : point ≠ 0) :
    NamedEquivalent (value curve sheet point inside coordinate).name
      (preparedValue curve sheet point inside coordinate preparation nonzero).name :=
  let scalar := CoherentNamed.Coherence.exact (point ^ curve.infinityRootPower)⁻¹
  (Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects scalar scalar coordinate.value
    preparation.value (NamedEquivalent.refl _) preparation.coordinate_equivalent).trans
      (preparation.value.scalePreparedEquivalent preparation.apart (point ^ curve.infinityRootPower)⁻¹
        (rootScalar_nonzero curve point nonzero))

/-- The original infinity coordinate cache constructs the actual affine power-curve equation.

The finite product-power comparison retains the original cached unit-root
name. Its checked equation and the computed degree balance cancel only the
exact nonzero parameter factor, giving the original affine polynomial.
-/
@[expose] def equation (curve : Curve sheets) (sheet : Fin sheets) (point : Gaussian.Basic.Canonical)
    (inside : (curve.infinityInverseCoordinates sheet).box.Contains point)
    (coordinate : (curve.infinityInverseCoordinates sheet).Coordinate point inside) (nonzero : point ≠ 0) :
    NamedEquivalent (Name.Coherent.Power.positivePower (value curve sheet point inside coordinate) (sheets - 1)).name
      (Horner.polynomialEval curve.polynomial (base curve point)).name := by
  let coordinates := curve.infinityInverseCoordinates sheet
  let scalar := (point ^ curve.infinityRootPower)⁻¹
  let scalarName := CoherentNamed.Coherence.exact scalar
  let scalarPower := Name.Coherent.Power.positivePower scalarName (sheets - 1)
  let unitPower := Name.Coherent.Power.positivePower coordinate.value (sheets - 1)
  let radicand := (curve.infinityPolynomial curve.infinityBasePower).eval point
  have count : sheets - 1 + 1 = sheets := by
    have positive := curve.sheetsAtLeastTwo
    omega0
  have exactPower : NamedEquivalent scalarPower.name (CoherentNamed.Coherence.exact (scalar ^ sheets)).name := by
    have power := Name.Coherent.Power.positivePower_exact_equivalent scalar (sheets - 1)
    rw [count] at power
    exact power
  have product := Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects scalarPower
    (CoherentNamed.Coherence.exact (scalar ^ sheets)) unitPower (CoherentNamed.Coherence.exact radicand)
    exactPower (coordinates.power_equation point inside coordinate)
  have scalarEquation : scalar ^ sheets * radicand = curve.polynomial.eval (point ^ curve.infinityBasePower)⁻¹ :=
    curve.infinity_affine_scalar point nonzero
  have collect := Name.Coherent.Exact.Arithmetic.exact_mul (scalar ^ sheets) radicand
  rw [scalarEquation] at collect
  exact (Name.Coherent.Power.positivePower_mul scalarName coordinate.value (sheets - 1)).trans
    (product.trans (collect.trans
      (Horner.polynomialEval_exact curve.polynomial (point ^ curve.infinityBasePower)⁻¹).symm))

/-- The prepared affine sheet from the original cached infinity unit satisfies the same actual affine curve equation. -/
@[expose] def preparedEquation (curve : Curve sheets) (sheet : Fin sheets) (point : Gaussian.Basic.Canonical)
    (inside : (curve.infinityInverseCoordinates sheet).box.Contains point)
    (coordinate : (curve.infinityInverseCoordinates sheet).Coordinate point inside)
    (preparation : Neighborhood.Coordinates.ValuePreparation
      (curve.infinityInverseCoordinates sheet) point inside coordinate) (nonzero : point ≠ 0) :
    NamedEquivalent
      (Name.Coherent.Power.positivePower
        (preparedValue curve sheet point inside coordinate preparation nonzero) (sheets - 1)).name
      (Horner.polynomialEval curve.polynomial (base curve point)).name :=
  (Name.Coherent.Power.positivePower_respects (preparedValue curve sheet point inside coordinate preparation nonzero)
    (value curve sheet point inside coordinate)
    (preparedValue_equivalent curve sheet point inside coordinate preparation nonzero).symm (sheets - 1)).trans
      (equation curve sheet point inside coordinate nonzero)

end Purelib.Curves.Superelliptic.Charts.Infinity
