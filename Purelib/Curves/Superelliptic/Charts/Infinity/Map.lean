module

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

/-- Construct the affine x name from the same original geometric parameter and its retained division preparation. -/
@[expose] def progressiveBase {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (input : Geometric.GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    CoherentNamed :=
  baseOfParameter curve (input.prepared apart) (input.preparedApart apart)

/-- Recover the affine y name from the same retained inverse-unit caches and prepared geometric parameter.

The original curve, sheet source and parameter stream remain indices of the
progressive unit coordinate. Only that stream's retained division preparation
is used for the primitive scaling denominator.
-/
@[expose] def progressiveValue (curve : Curve sheets) (sheet : Fin sheets)
    (input : Geometric.GeometricApproximation)
    (inside : ∀ index, (curve.infinityInverseCoordinates sheet).box.Contains (input.sample index))
    (coordinate : (curve.infinityInverseCoordinates sheet).Progressive input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    CoherentNamed :=
  valueOfParameter curve (input.prepared apart) (input.preparedApart apart)
    (Coordinates.Progressive.value coordinate)

/-- A primitive base power of one makes any actual reciprocal parameter a genuine inverse of the affine base map.

Both original streams and their own candidate apartness are retained. The
supplied reciprocal sample identity gives the reverse reciprocal identity
pointwise; original division comparison then reads that same output.
-/
def base_equivalent_of_reciprocal (curve : Curve sheets) (baseOne : curve.infinityBasePower = 1)
    (input : Geometric.GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (parameter : Geometric.GeometricApproximation)
    (parameterApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation parameter.toApproximation).name.process)
    (samples : ∀ index, parameter.sample index = 1 / input.sample index) :
    NamedEquivalent (progressiveBase curve parameter parameterApart).name
      (CoherentNamed.ofApproximation input.toApproximation).name := by
  have reverseSamples : ∀ index, input.sample index = 1 / parameter.sample index := by
    intro index
    have read : parameter.sample index = (input.sample index)⁻¹ :=
      (samples index).trans (Gaussian.Basic.one_mul _)
    exact (Gaussian.Basic.Canonical.inv_inv_nonzero _ (input.sample_nonzero apart index)).symm.trans
      ((congrArg (fun value : Gaussian.Basic.Canonical => value⁻¹) read.symm).trans (Gaussian.Basic.one_mul _).symm)
  have original := parameter.reciprocal_equivalent_of_samples parameterApart input reverseSamples
  have same : progressiveBase curve parameter parameterApart =
      CoherentNamed.div (CoherentNamed.Coherence.exact 1) (parameter.prepared parameterApart)
        (parameter.preparedApart parameterApart) :=
    (congrArg (fun count => CoherentNamed.divPower (CoherentNamed.Coherence.exact 1)
      (parameter.prepared parameterApart) (parameter.preparedApart parameterApart) count) baseOne).trans
      (CoherentNamed.divPower.one _ _ _)
  exact original.symm.transport (congrArg CoherentNamed.name same).symm rfl

/-- Equivalent retained parameter streams give equivalent prepared affine base coordinates.

Each stream keeps its own candidate floor and division preparation. The
original approximation comparison identifies those prepared denominators;
repeated quotient comparison transports the computed primitive base power.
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
  CoherentNamed.divPower.respects (CoherentNamed.Coherence.exact 1) (CoherentNamed.Coherence.exact 1)
    (first.prepared firstApart) (second.prepared secondApart)
    (first.preparedApart firstApart) (second.preparedApart secondApart) (NamedEquivalent.refl _)
    ((first.preparedEquivalent firstApart).symm.trans
      ((Sequence.Name.Equivalence.approximationEquivalent_toNamed parameters).trans
        (second.preparedEquivalent secondApart))) curve.infinityBasePower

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
  exact CoherentNamed.divPower.respects
    (Coordinates.Progressive.value firstCoordinate)
    (Coordinates.Progressive.value secondCoordinate)
    (first.prepared firstApart) (second.prepared secondApart)
    (first.preparedApart firstApart) (second.preparedApart secondApart) units
    ((first.preparedEquivalent firstApart).symm.trans (names.trans (second.preparedEquivalent secondApart)))
    curve.infinityRootPower

/-- The original parameter's reciprocal samples raised to the computed primitive infinity base power. -/
@[expose] def progressiveBaseSamples {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (input : Geometric.GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    Geometric.GeometricApproximation :=
  (input.reciprocal apart).power curve.infinityBasePower

/-- Scale actual unit samples by the same original parameter's reciprocal root power. -/
@[expose] def valueSamples {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (input : Geometric.GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (unit : Geometric.GeometricApproximation) : Geometric.GeometricApproximation :=
  ((input.reciprocal apart).power curve.infinityRootPower).mul unit

/-- Every scaled value sample uses the original input and actual unit at the same retained stage. -/
theorem valueSamples_sample {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (input : Geometric.GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (unit : Geometric.GeometricApproximation) (index : Nat) :
    (valueSamples curve input apart unit).sample index =
      (input.sample index ^ curve.infinityRootPower)⁻¹ * unit.sample index := by
  rw [valueSamples, Geometric.GeometricApproximation.mul_sample, input.reciprocal_power_sample]

/-- The original division program agrees with the actual supplied unit's scaled synchronized samples. -/
@[expose] def valueSamples_equivalent {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (input : Geometric.GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (unit : Geometric.GeometricApproximation) :
    NamedEquivalent
      (valueOfParameter curve (input.prepared apart) (input.preparedApart apart)
        (CoherentNamed.ofApproximation unit.toApproximation)).name
      (valueSamples curve input apart unit).toApproximation.toNamed :=
  let scale := (input.reciprocal apart).power curve.infinityRootPower
  (input.divPower_equivalent apart (CoherentNamed.ofApproximation unit.toApproximation) curve.infinityRootPower).trans
    (Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise scale.toApproximation
      unit.toApproximation (scale.mul unit).toApproximation (fun index => scale.mul_sample unit index))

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

/-- Scale the same original inverse-unit samples by the parameter's actual reciprocal root-power samples. -/
@[expose] def progressiveValueSamples (curve : Curve sheets) (sheet : Fin sheets)
    (input : Geometric.GeometricApproximation)
    (inside : ∀ index, (curve.infinityInverseCoordinates sheet).box.Contains (input.sample index))
    (coordinate : (curve.infinityInverseCoordinates sheet).Progressive input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    Geometric.GeometricApproximation :=
  ((input.reciprocal apart).power curve.infinityRootPower).mul
    (Coordinates.Progressive.geometric coordinate)

/-- Every displayed affine x sample is the exact inverse primitive power of the original parameter sample. -/
theorem progressiveBaseSamples_sample {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (input : Geometric.GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (index : Nat) : (progressiveBaseSamples curve input apart).sample index =
      (input.sample index ^ curve.infinityBasePower)⁻¹ :=
  input.reciprocal_power_sample apart curve.infinityBasePower index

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

/-- The actual affine x division program agrees with its same retained reciprocal-power sample stream. -/
@[expose] def progressiveBase_equivalent {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (input : Geometric.GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    NamedEquivalent (progressiveBase curve input apart).name
      (progressiveBaseSamples curve input apart).toApproximation.toNamed :=
  (input.divPower_equivalent apart (CoherentNamed.Coherence.exact 1) curve.infinityBasePower).trans
    (Arithmetic.Mul.coherentMul_one_right
      (CoherentNamed.ofApproximation (progressiveBaseSamples curve input apart).toApproximation))

/-- The actual affine y division program agrees with the same original inverse caches' scaled sample stream. -/
@[expose] def progressiveValue_equivalent (curve : Curve sheets) (sheet : Fin sheets)
    (input : Geometric.GeometricApproximation)
    (inside : ∀ index, (curve.infinityInverseCoordinates sheet).box.Contains (input.sample index))
    (coordinate : (curve.infinityInverseCoordinates sheet).Progressive input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    NamedEquivalent (progressiveValue curve sheet input inside coordinate apart).name
      (progressiveValueSamples curve sheet input inside coordinate apart).toApproximation.toNamed :=
  valueSamples_equivalent curve input apart coordinate.geometric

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
    (valueOfParameter curve (input.prepared apart) (input.preparedApart apart)
      (CoherentNamed.ofApproximation unit.toApproximation)) (sheets - 1)
  rw [Nat.sub_add_cancel (show 1 ≤ sheets from
    (show 1 ≤ 2 by decide).trans curve.sheetsAtLeastTwo)] at actualPower
  have namedPower := Name.Coherent.Power.namedPower_respects
    (valueOfParameter curve (input.prepared apart) (input.preparedApart apart)
      (CoherentNamed.ofApproximation unit.toApproximation)) (CoherentNamed.ofApproximation y.toApproximation)
    (valueSamples_equivalent curve input apart unit) sheets
  have sampledPower := y.power_equivalent_namedPower sheets
  have compared := Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (powered.equivalent_of_residual target scale nonnegative residual)
  have evaluated := Geometric.polynomialEval_equivalent curve.polynomial (progressiveBase curve input apart) x
    (progressiveBase_equivalent curve input apart)
  exact actualPower.trans (namedPower.trans (sampledPower.symm.trans (compared.trans evaluated.symm)))

/-- The actual prepared affine coordinates satisfy the original curve equation over their retained coherent parameter.

Finite named power transport compares the actual y program with its original
scaled inverse samples. Their paid residual identifies the same synchronized
polynomial samples, whose Horner comparison uses the actual affine x name.
Both original inverse caches and the same parameter preparation are retained.
-/
@[expose] def progressiveEquation (curve : Curve sheets) (sheet : Fin sheets)
    (input : Geometric.GeometricApproximation)
    (inside : ∀ index, (curve.infinityInverseCoordinates sheet).box.Contains (input.sample index))
    (coordinate : (curve.infinityInverseCoordinates sheet).Progressive input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    NamedEquivalent (Name.Coherent.Power.positivePower
      (progressiveValue curve sheet input inside coordinate apart) (sheets - 1)).name
      (Horner.polynomialEval curve.polynomial (progressiveBase curve input apart)).name := by
  exact equation_of_unit_samples curve input apart coordinate.geometric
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
@[expose] def progressiveBase_exact (curve : Curve sheets) (point : Gaussian.Basic.Canonical) (nonzero : point ≠ 0)
    (apart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation (Geometric.GeometricApproximation.exact point).toApproximation).name.process) :
    NamedEquivalent (progressiveBase curve (Geometric.GeometricApproximation.exact point) apart).name
      (base curve point).name := by
  let input := Geometric.GeometricApproximation.exact point
  let parameter := input.prepared apart
  let exactParameter := CoherentNamed.Coherence.exact point
  let exactApart := Name.Apart.Exact.exactApart point nonzero
  have parameterEquivalent : NamedEquivalent parameter.name exactParameter.name :=
    (input.preparedEquivalent apart).symm.trans (Geometric.exact_equivalent point).symm
  have quotients := CoherentNamed.divPower.respects (CoherentNamed.Coherence.exact 1) (CoherentNamed.Coherence.exact 1)
    parameter exactParameter (input.preparedApart apart) exactApart (NamedEquivalent.refl _) parameterEquivalent
    curve.infinityBasePower
  exact quotients.trans (baseOfParameter_exact curve point nonzero exactApart)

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
  exact quotients.trans (valueOfParameter_exact curve sheet point inside coordinate nonzero exactApart)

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
