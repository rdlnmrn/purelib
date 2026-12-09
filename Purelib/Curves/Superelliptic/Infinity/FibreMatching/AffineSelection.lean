module

public import Purelib.Curves.Superelliptic.Infinity.Parameters
public import Purelib.Data.Fin.Bijection.Decomposition.Positions
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Riemann.RootContinuation.CoherentRoot.Family
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Curves.Superelliptic.Basic
import Purelib.RootIsolation.Power.Isolation
import Purelib.RootIsolation.Power.Localization
import Purelib.RootIsolation.Residual.Global.Assignment
import Purelib.Approximation.Gaussian.Geometric.Apart
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
import Purelib.Approximation.Gaussian.Name.Coherent.Division.Power
import Purelib.Curves.Superelliptic.Charts.Infinity.Map
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Arithmetic.Mul

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.RootIsolation.Residual

/-!
# Affine selections of infinity images

Prepared division and paired image comparisons select an original ordinary root for the supplied parameter.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.RootIsolation
open Purelib.RootIsolation.Progressive.Power.Frame
open Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates (Progressive)
open Purelib.Riemann.RootContinuation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {extra : Option (List Fraction.Rational)}

namespace OuterRadius

namespace ParameterDivision

/-- The original prepared name and whole-ball apartness of one actual parameter stream. -/
@[expose] def PreparedParameter (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :=
  {value : (parameter : CoherentNamed) × Name.Basic.Named.Apart parameter.name //
    value = ⟨input.prepared apart, input.preparedApart apart⟩}

/-- An actual reciprocal cache with its original sample-program identity. -/
@[expose] def Reciprocal (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :=
  {value : GeometricApproximation // value = input.reciprocal apart}

/-- An actual primitive root-power scaling cache. -/
@[expose] def Scale (curve : Curve sheets) (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :=
  {value : GeometricApproximation // value = (input.reciprocal apart).power curve.infinityRootPower}

/-- An actual primitive affine-base sample cache. -/
@[expose] def BaseSamples (curve : Curve sheets) (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :=
  {value : GeometricApproximation // value = progressiveBaseSamples curve input apart}

/-- The same actual scale raised to the full original sheet count. -/
@[expose] def ScalePower (scale : GeometricApproximation) (sheets : Nat) :=
  {value : GeometricApproximation // value = scale.power sheets}

/-- The actual reciprocal-power comparison to the same supplied geometric scale. -/
@[expose] def ScaleComparison (curve : Curve sheets) (parameter : CoherentNamed)
    (apart : Name.Basic.Named.Apart parameter.name) (scale : GeometricApproximation) :=
  NamedEquivalent (Name.Coherent.Power.namedPower
    (CoherentNamed.div (CoherentNamed.Coherence.exact 1) parameter apart) curve.infinityRootPower).name
    scale.toApproximation.toNamed

/-- The actual quotient base with its defining original operation. -/
@[expose] def Base (curve : Curve sheets) (parameter : CoherentNamed)
    (apart : Name.Basic.Named.Apart parameter.name) :=
  {value : CoherentNamed // value = baseOfParameter curve parameter apart}

/-- Operational agreement of the actual base with the supplied affine point. -/
@[expose] def BaseComparison (point : Canonical) (base : CoherentNamed) :=
  NamedEquivalent base.name (CoherentNamed.Coherence.exact point).name

/-- Operational agreement of the actual base with the supplied same-index sample program. -/
@[expose] def SampleComparison (base : CoherentNamed) (samples : GeometricApproximation) :=
  NamedEquivalent base.name samples.toApproximation.toNamed

end ParameterDivision

/-- Shared parameter quotient caches with exact named field types.

The same data view applies to a genuine reciprocal parameter and to an
original higher-power root output. It retains the actual prepared name,
reciprocal, powers and comparisons before any component multiplication.
-/
@[expose] def ParameterDivision (curve : Curve sheets) (point : Canonical) (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :=
  (preparation : ParameterDivision.PreparedParameter input apart) ×
    (_reciprocal : ParameterDivision.Reciprocal input apart) ×
      (scale : ParameterDivision.Scale curve input apart) ×
        (baseSamples : ParameterDivision.BaseSamples curve input apart) ×
          (_scalePower : ParameterDivision.ScalePower scale.val sheets) ×
            (_scaleEquivalent : ParameterDivision.ScaleComparison curve preparation.val.1 preparation.val.2 scale.val) ×
              (base : ParameterDivision.Base curve preparation.val.1 preparation.val.2) ×
                ParameterDivision.BaseComparison point base.val ×
                  ParameterDivision.SampleComparison base.val baseSamples.val

namespace ParameterDivision

variable {input : GeometricApproximation}
  {apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process}
  {point : Canonical}

/-- Read the same original prepared parameter pair. -/
def preparation (data : ParameterDivision curve point input apart) : PreparedParameter input apart := data.1

/-- Read the same actual reciprocal stream. -/
def reciprocal (data : ParameterDivision curve point input apart) : Reciprocal input apart := data.2.1

/-- Read the same actual scaling power. -/
def scale (data : ParameterDivision curve point input apart) : Scale curve input apart := data.2.2.1

/-- Read the same actual affine-base samples. -/
def baseSamples (data : ParameterDivision curve point input apart) : BaseSamples curve input apart := data.2.2.2.1

/-- Read the same full-sheet scale bound. -/
def scalePower (data : ParameterDivision curve point input apart) : ScalePower (scale data).val sheets :=
  data.2.2.2.2.1

/-- Read the same actual scale comparison. -/
def scaleEquivalent (data : ParameterDivision curve point input apart) :
    ScaleComparison curve (preparation data).val.1 (preparation data).val.2 (scale data).val := data.2.2.2.2.2.1

/-- Read the same original quotient base name. -/
def base (data : ParameterDivision curve point input apart) :
    Base curve (preparation data).val.1 (preparation data).val.2 := data.2.2.2.2.2.2.1

/-- Read the actual base-to-point comparison. -/
def baseEquivalent (data : ParameterDivision curve point input apart) : BaseComparison point (base data).val :=
  data.2.2.2.2.2.2.2.1

/-- Read the same actual base-to-samples comparison. -/
def samplesEquivalent (data : ParameterDivision curve point input apart) :
    SampleComparison (base data).val (baseSamples data).val := data.2.2.2.2.2.2.2.2

end ParameterDivision

/-- Prepare one shared quotient cache from actual values and an internally derived base comparison.

The division-safe parameter pair, reciprocal, two primitive powers and the
full-sheet scaling power are each bound before component callbacks. This
private numerical backend is shared by both original parameter branches.
-/
def prepareParameterDivision (curve : Curve sheets) (point : Canonical) (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (pointBase : ParameterDivision.BaseComparison point (progressiveBase curve input apart)) :
    ParameterDivision curve point input apart := by
  let parameter := input.prepared apart
  let parameterApart := input.preparedApart apart
  let preparation : ParameterDivision.PreparedParameter input apart := ⟨⟨parameter, parameterApart⟩, rfl⟩
  let reciprocal := input.reciprocal apart
  let scale := reciprocal.power curve.infinityRootPower
  let baseSamples := reciprocal.power curve.infinityBasePower
  let scalePower := scale.power sheets
  let reciprocalEquivalent := input.reciprocal_equivalent_of_value apart parameter parameterApart
    (input.preparedEquivalent apart) reciprocal (input.reciprocal_sample apart)
  let scaleEquivalent := (Name.Coherent.Power.namedPower_respects
    (CoherentNamed.div (CoherentNamed.Coherence.exact 1) parameter parameterApart)
    (CoherentNamed.ofApproximation reciprocal.toApproximation) reciprocalEquivalent.symm
    curve.infinityRootPower).trans
      (reciprocal.power_equivalent_namedPower_of_samples curve.infinityRootPower scale
        (reciprocal.power_sample curve.infinityRootPower)).symm
  let base := baseOfParameter curve parameter parameterApart
  let samplesEquivalent := (CoherentNamed.divPower.by_reciprocal_power (CoherentNamed.Coherence.exact 1)
    parameter parameterApart curve.infinityBasePower).trans
      ((Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
        (Name.Coherent.Power.namedPower (CoherentNamed.div (CoherentNamed.Coherence.exact 1)
          parameter parameterApart) curve.infinityBasePower)
        (CoherentNamed.ofApproximation baseSamples.toApproximation)
        (CoherentNamed.Coherence.exact 1) (CoherentNamed.Coherence.exact 1)
        ((Name.Coherent.Power.namedPower_respects
          (CoherentNamed.div (CoherentNamed.Coherence.exact 1) parameter parameterApart)
          (CoherentNamed.ofApproximation reciprocal.toApproximation) reciprocalEquivalent.symm
          curve.infinityBasePower).trans
            (reciprocal.power_equivalent_namedPower_of_samples curve.infinityBasePower baseSamples
              (reciprocal.power_sample curve.infinityBasePower)).symm)
        (NamedEquivalent.refl _)).trans
          (Mul.coherentMul_one_right
            (CoherentNamed.ofApproximation baseSamples.toApproximation)))
  exact ⟨preparation, ⟨reciprocal, rfl⟩, ⟨scale, rfl⟩, ⟨baseSamples, rfl⟩,
    ⟨scalePower, rfl⟩, scaleEquivalent, ⟨base, rfl⟩, pointBase, samplesEquivalent⟩

namespace AffineSelection

/-- The actual paired quotient image with its original parameter and unit parents. -/
@[expose] def Image (curve : Curve sheets) (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (unit : GeometricApproximation) :=
  {value : CoherentNamed × CoherentNamed // value = imageOfParameter curve
    (input.prepared apart) (input.preparedApart apart) (CoherentNamed.ofApproximation unit.toApproximation)}

/-- Actual synchronized y samples of the same parameter and supplied unit. -/
@[expose] def Samples (curve : Curve sheets) (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (unit : GeometricApproximation) :=
  {value : GeometricApproximation // value = valueSamples curve input apart unit}

/-- The same actual y stream's original full-sheet power equation. -/
@[expose] def Equation (sheets : Nat) (radicand : Canonical) (samples : GeometricApproximation) :=
  Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation samples.toApproximation) sheets radicand

/-- The supplied finite Horner comparison at the actual affine point. -/
@[expose] def PointValue (curve : Curve sheets) (point radicand : Canonical) :=
  NamedEquivalent (Horner.polynomialEval curve.polynomial (CoherentNamed.Coherence.exact point)).name
    (CoherentNamed.Coherence.exact radicand).name

/-- The actual selector result in one supplied original ordinary localization. -/
@[expose] def Selected (curve : Curve sheets) (radicand : Canonical) (nonzero : radicand ≠ 0)
    (localized : Global.Assignment.Preparation
      (Power.Isolation.isolationInput nonzero curve.rootDegree curve.sheetsAtLeastTwo))
    (samples : GeometricApproximation) := localized.RootSelection samples

/-- Agreement with the supplied actual ordinary Family output selected by that same result. -/
@[expose] def OutputComparison (curve : Curve sheets) (radicand : Canonical) (nonzero : radicand ≠ 0)
    (ordinary : Preparation.Prepared nonzero curve.rootDegree curve.sheetsAtLeastTwo)
    (family : CoherentRoot.Family ordinary.isolation.tracks) (outputs : ordinary.Outputs family)
    (localized : Global.Assignment.Preparation
      (Power.Isolation.isolationInput nonzero curve.rootDegree curve.sheetsAtLeastTwo))
    (samples : GeometricApproximation) (selected : Selected curve radicand nonzero localized samples) :=
  NamedEquivalent samples.toApproximation.toNamed
    (outputs.get (Power.Localization.ownerIndex selected)).val.toApproximation.toNamed

end AffineSelection

/-- One actual affine sample program and its saved selection in the supplied original ordinary root bank.

Exact named field types keep the quotient, sample, equation and selection
interfaces separate. Both parameter branches use the same actual numerical
constructor and the original selected-output comparison.
-/
@[expose] def AffineSelection (curve : Curve sheets) (point : Canonical) (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (unit : GeometricApproximation) (radicand : Canonical) (nonzero : radicand ≠ 0)
    (ordinary : Preparation.Prepared nonzero curve.rootDegree curve.sheetsAtLeastTwo)
    (family : CoherentRoot.Family ordinary.isolation.tracks) (outputs : ordinary.Outputs family)
    (localized : Global.Assignment.Preparation
      (Power.Isolation.isolationInput nonzero curve.rootDegree curve.sheetsAtLeastTwo)) :=
  (image : AffineSelection.Image curve input apart unit) ×
    (samples : AffineSelection.Samples curve input apart unit) ×
      (_baseEquivalent : ParameterDivision.BaseComparison point image.val.1) ×
        (_valueEquivalent : ParameterDivision.SampleComparison image.val.2 samples.val) ×
          (_equation : AffineSelection.Equation sheets radicand samples.val) ×
            (selected : AffineSelection.Selected curve radicand nonzero localized samples.val) ×
              AffineSelection.OutputComparison curve radicand nonzero ordinary family outputs localized
                samples.val selected

namespace AffineSelection

variable {point : Canonical} {input : GeometricApproximation}
  {apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process}
  {unit : GeometricApproximation} {radicand : Canonical} {nonzero : radicand ≠ 0}
  {ordinary : Preparation.Prepared nonzero curve.rootDegree curve.sheetsAtLeastTwo}
  {family : CoherentRoot.Family ordinary.isolation.tracks} {outputs : ordinary.Outputs family}
  {localized : Global.Assignment.Preparation
    (Power.Isolation.isolationInput nonzero curve.rootDegree curve.sheetsAtLeastTwo)}

/-- Read the same original paired quotient image. -/
def image (entry : AffineSelection curve point input apart unit radicand nonzero ordinary family outputs localized) :
    Image curve input apart unit := entry.1

/-- Read the same actual synchronized y samples. -/
def samples (entry : AffineSelection curve point input apart unit radicand nonzero ordinary family outputs localized) :
    Samples curve input apart unit := entry.2.1

/-- Read the actual base-to-point comparison. -/
def baseEquivalent
    (entry : AffineSelection curve point input apart unit radicand nonzero ordinary family outputs localized) :
    ParameterDivision.BaseComparison point (image entry).val.1 := entry.2.2.1

/-- Read the same named y-to-samples comparison. -/
def valueEquivalent
    (entry : AffineSelection curve point input apart unit radicand nonzero ordinary family outputs localized) :
    ParameterDivision.SampleComparison (image entry).val.2 (samples entry).val := entry.2.2.2.1

/-- Read the same full-sheet power comparison. -/
def equation (entry : AffineSelection curve point input apart unit radicand nonzero ordinary family outputs localized) :
    Equation sheets radicand (samples entry).val := entry.2.2.2.2.1

/-- Read the actual stored original ordinary selection. -/
def selection
    (entry : AffineSelection curve point input apart unit radicand nonzero ordinary family outputs localized) :
    Selected curve radicand nonzero localized (samples entry).val := entry.2.2.2.2.2.1

/-- Read the selected original ordinary-degree owner. -/
@[expose] def owner
    (entry : AffineSelection curve point input apart unit radicand nonzero ordinary family outputs localized) :
    Fin sheets :=
  Power.Localization.ownerIndex (selection entry)

/-- Read the comparison with that same selected supplied ordinary Family output. -/
def outputEquivalent
    (entry : AffineSelection curve point input apart unit radicand nonzero ordinary family outputs localized) :
    OutputComparison curve radicand nonzero ordinary family outputs localized (samples entry).val (selection entry) :=
  entry.2.2.2.2.2.2

/-- Normalize a supplied ordinary y name through one saved quotient image and its actual parameter cache.

The unit value is supplied with its exact retained readback. The same
ParameterDivision preparation supplies the original parameter and apartness;
scalar image projections transport their quotient identities. Both channel
comparisons and the new normalized program preserve these actual values.
-/
def normalized_equivalent
    (entry : AffineSelection curve point input apart unit radicand nonzero ordinary family outputs localized)
    (division : ParameterDivision curve point input apart)
    (unitValue : GeometricApproximation) (unit_eq : unitValue = unit)
    (base value : CoherentNamed) (baseApart : Name.Basic.Named.Apart base.name)
    (bases : NamedEquivalent entry.image.val.1.name base.name)
    (values : NamedEquivalent entry.image.val.2.name value.name) :
    NamedEquivalent
      (CoherentNamed.divPower (Name.Coherent.Power.namedPower value curve.infinityBasePower)
        base baseApart curve.infinityRootPower).name
      (Name.Coherent.Power.namedPower (CoherentNamed.ofApproximation unitValue.toApproximation)
        curve.infinityBasePower).name := by
  let preparation := division.preparation
  let parameter := preparation.val.1
  let parameterApart := preparation.val.2
  let unitName := CoherentNamed.ofApproximation unitValue.toApproximation
  have unitRead : CoherentNamed.ofApproximation unit.toApproximation = unitName :=
    congrArg (fun source : GeometricApproximation => CoherentNamed.ofApproximation source.toApproximation) unit_eq.symm
  have imageRead : entry.image.val = imageOfParameter curve parameter parameterApart unitName :=
    entry.image.property.trans
      (((congrArg
        (fun stored : (parameter : CoherentNamed) × Name.Basic.Named.Apart parameter.name =>
          imageOfParameter curve stored.1 stored.2 (CoherentNamed.ofApproximation unit.toApproximation))
        preparation.property).symm).trans
          (congrArg (fun original : CoherentNamed =>
            imageOfParameter curve parameter parameterApart original) unitRead))
  have baseRead : NamedEquivalent base.name
      (CoherentNamed.divPower (CoherentNamed.Coherence.exact 1) parameter parameterApart
        curve.infinityBasePower).name :=
    bases.symm.transport rfl (congrArg (fun image : CoherentNamed × CoherentNamed => image.1.name) imageRead)
  have valueRead : NamedEquivalent value.name
      (CoherentNamed.divPower unitName parameter parameterApart curve.infinityRootPower).name :=
    values.symm.transport rfl (congrArg (fun image : CoherentNamed × CoherentNamed => image.2.name) imageRead)
  exact CoherentNamed.divPower.normalized_power_equivalent unitName parameter base value parameterApart baseApart
    curve.infinityBasePower curve.infinityRootPower baseRead valueRead

end AffineSelection

/-- The actual supplied unit samples retain their original balanced-polynomial residual. -/
@[expose] def UnitResidual (curve : Curve sheets) (input unit : GeometricApproximation) : Prop :=
  ∀ stage, normSq (unit.sample stage ^ sheets -
    (curve.infinityPolynomial curve.infinityBasePower).eval (input.sample stage)) ≤
      quarterRadius 1 stage

/-- Classify an actual supplied unit stream using shared parameter caches and the original ordinary bank.

The actual y stream, y power and synchronized polynomial target are bound
once. Both original parameter branches derive the residual premise from
their same retained Progressive output before selecting the ordinary root.
-/
def prepareAffineSelectionValues (curve : Curve sheets) (point : Canonical) (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (unit : GeometricApproximation)
    (unitResidual : UnitResidual curve input unit)
    (radicand : Canonical) (nonzero : radicand ≠ 0)
    (ordinary : Preparation.Prepared nonzero curve.rootDegree curve.sheetsAtLeastTwo)
    (family : CoherentRoot.Family ordinary.isolation.tracks) (outputs : ordinary.Outputs family)
    (localized : Global.Assignment.Preparation
      (Power.Isolation.isolationInput nonzero curve.rootDegree curve.sheetsAtLeastTwo))
    (localized_eq : localized = ordinary.localization)
    (pointValue : AffineSelection.PointValue curve point radicand)
    (division : ParameterDivision curve point input apart) :
    AffineSelection curve point input apart unit radicand nonzero ordinary family outputs localized := by
  let parameter := division.preparation.val.1
  let parameterApart := division.preparation.val.2
  let base := division.base.val
  let unitName := CoherentNamed.ofApproximation unit.toApproximation
  let value := valueOfParameter curve parameter parameterApart unitName
  let image : CoherentNamed × CoherentNamed := ⟨base, value⟩
  have image_eq : image = imageOfParameter curve (input.prepared apart) (input.preparedApart apart) unitName := by
    have same := congrArg (fun preparation : (parameter : CoherentNamed) × Name.Basic.Named.Apart parameter.name =>
      imageOfParameter curve preparation.1 preparation.2 unitName) division.preparation.property
    exact (congrArg (fun value : CoherentNamed => (value, valueOfParameter curve parameter parameterApart unitName))
      division.base.property).trans same
  let samples := division.scale.val.mul unit
  have samples_eq : samples = valueSamples curve input apart unit :=
    congrArg (fun scale : GeometricApproximation => scale.mul unit) division.scale.property
  let valueEquivalent := valueSamples_equivalent_of_scale curve parameter parameterApart unit division.scale.val
    samples division.scaleEquivalent (division.scale.val.mul_sample unit)
  let powered := samples.power sheets
  let target := Polynomial.Approximation.Gaussian.Evaluation.Geometric.polynomialEval
    curve.polynomial division.baseSamples.val
  let scale := division.scalePower.val.centerBound
  have residual : ∀ stage, normSq (powered.sample stage - target.sample stage) ≤
      quarterRadius scale stage := by
    intro stage
    have leftRead := (samples.power_sample sheets stage).trans
      (congrArg (fun sample : Canonical => sample ^ sheets)
        (congrArg (fun source : GeometricApproximation => source.sample stage) samples_eq))
    have rightRead :=
      (Polynomial.Approximation.Gaussian.Evaluation.Geometric.polynomialEval_sample
        curve.polynomial division.baseSamples.val stage).trans
          (congrArg curve.polynomial.eval
            (congrArg (fun source : GeometricApproximation => source.sample stage) division.baseSamples.property))
    have difference := congrArg₂ (fun left right : Canonical => normSq (left - right)) leftRead rightRead
    have scaleRead : scale = (((input.reciprocal apart).power curve.infinityRootPower).power sheets).centerBound :=
      (congrArg (fun value : GeometricApproximation => value.centerBound) division.scalePower.property).trans
        (congrArg (fun value : GeometricApproximation => (value.power sheets).centerBound) division.scale.property)
    have original := valueSamples_power_residual curve input apart unit unitResidual stage
    exact difference.trans_le (original.trans_eq
      (congrArg (fun coefficient : Fraction.Rational =>
        quarterRadius coefficient stage) scaleRead.symm))
  let samplePower := samples.power_equivalent_namedPower_of_samples sheets powered (samples.power_sample sheets)
  let compared := Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (powered.equivalent_of_residual target scale division.scalePower.val.centerBound_nonneg residual)
  let evaluated := Polynomial.Approximation.Gaussian.Evaluation.Geometric.polynomialEval_equivalent
    curve.polynomial base division.baseSamples.val division.samplesEquivalent
  let atPoint := Horner.horner_respects base (CoherentNamed.Coherence.exact point)
    (CoherentNamed.Coherence.exact 0) (CoherentNamed.Coherence.exact 0)
    division.baseEquivalent (NamedEquivalent.refl _) curve.polynomial.coeffs
  let equation := samplePower.symm.trans (compared.trans (evaluated.symm.trans (atPoint.trans pointValue)))
  let selection := Power.Localization.selectRoot nonzero curve.rootDegree curve.sheetsAtLeastTwo
    localized samples equation
  let outputEquivalent := ordinary.selected_output family outputs localized localized_eq samples selection
  exact ⟨⟨image, image_eq⟩, ⟨samples, samples_eq⟩, division.baseEquivalent,
    valueEquivalent, equation, selection, outputEquivalent⟩

namespace AffineSelection

variable {point : Canonical} {first last : GeometricApproximation}
  {firstApart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation first.toApproximation).name.process}
  {lastApart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation last.toApproximation).name.process}
  {firstUnit lastUnit : GeometricApproximation} {radicand : Canonical} {nonzero : radicand ≠ 0}
  {ordinary : Preparation.Prepared nonzero curve.rootDegree curve.sheetsAtLeastTwo}
  {family : CoherentRoot.Family ordinary.isolation.tracks} {outputs : ordinary.Outputs family}
  {localized : Global.Assignment.Preparation
    (Power.Isolation.isolationInput nonzero curve.rootDegree curve.sheetsAtLeastTwo)}

/-- A common saved ordinary owner compares both actual original paired images. -/
def images_of_owner_eq
    (firstEntry : AffineSelection curve point first firstApart firstUnit radicand nonzero ordinary
      family outputs localized)
    (lastEntry : AffineSelection curve point last lastApart lastUnit radicand nonzero ordinary family outputs localized)
    (same : firstEntry.owner = lastEntry.owner) :
    NamedEquivalent
      (imageOfParameter curve (first.prepared firstApart) (first.preparedApart firstApart)
        (CoherentNamed.ofApproximation firstUnit.toApproximation)).1.name
      (imageOfParameter curve (last.prepared lastApart) (last.preparedApart lastApart)
        (CoherentNamed.ofApproximation lastUnit.toApproximation)).1.name ×
    NamedEquivalent
      (imageOfParameter curve (first.prepared firstApart) (first.preparedApart firstApart)
        (CoherentNamed.ofApproximation firstUnit.toApproximation)).2.name
      (imageOfParameter curve (last.prepared lastApart) (last.preparedApart lastApart)
        (CoherentNamed.ofApproximation lastUnit.toApproximation)).2.name := by
  let lastAtFirst := NamedEquivalent.transport
    rfl
    (congrArg (fun owner : Fin sheets => (outputs.get owner).val.toApproximation.toNamed) same.symm)
    lastEntry.outputEquivalent
  let samples := firstEntry.outputEquivalent.trans lastAtFirst.symm
  let bases := firstEntry.baseEquivalent.trans lastEntry.baseEquivalent.symm
  let values := firstEntry.valueEquivalent.trans (samples.trans lastEntry.valueEquivalent.symm)
  exact ⟨NamedEquivalent.transport
    (congrArg (fun image : CoherentNamed × CoherentNamed => image.1.name) firstEntry.image.property)
    (congrArg (fun image : CoherentNamed × CoherentNamed => image.1.name) lastEntry.image.property)
    bases,
    NamedEquivalent.transport
      (congrArg (fun image : CoherentNamed × CoherentNamed => image.2.name) firstEntry.image.property)
      (congrArg (fun image : CoherentNamed × CoherentNamed => image.2.name) lastEntry.image.property)
      values⟩

end AffineSelection

namespace AffineSelection

/-- The same original localization view and its retained parent identity. -/
@[expose] def Localization (curve : Curve sheets) (radicand : Canonical) (nonzero : radicand ≠ 0)
    (ordinary : Preparation.Prepared nonzero curve.rootDegree curve.sheetsAtLeastTwo) :=
  {value : Global.Assignment.Preparation
    (Power.Isolation.isolationInput nonzero curve.rootDegree curve.sheetsAtLeastTwo) // value = ordinary.localization}

end AffineSelection

end OuterRadius

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

end
