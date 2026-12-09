module

import Purelib.Polynomial.Dense.Gaussian.Basic

public import Purelib.Curves.Superelliptic.Charts.Linear
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Charts.Branch.Progressive
public import Purelib.Curves.Superelliptic.Charts.Branch.Progressive.Terminal
import Purelib.Curves.Superelliptic.Ramification.Linear
import Purelib.Polynomial.Dense.Gaussian.Roots.Linear
import Purelib.Polynomial.Dense.Gaussian.Roots.Linear.Coordinates
import Purelib.Geometry.Rational.Box.Square.Collar
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Apart
import Purelib.Approximation.Gaussian.Process.Apart.Possible
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Curves.Superelliptic.Charts.Infinity.Map
import Purelib.Approximation.Gaussian.Division.Cancellation
import Purelib.Approximation.Gaussian.Name.Coherent.Division.Power
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Geometric.Reciprocal
import Purelib.Approximation.Gaussian.Geometric.Power
import Purelib.Approximation.Gaussian.Sequence.Arithmetic.Multiplication.Bridge
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Approximation.Gaussian.Name.Apart
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Power
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Rational
open Purelib.Data.Rat.Fraction

/-!
# Actual affine images of the retained linear infinity inverse

The same original inverse input and return supply both affine channels.
Explicit apartness permits arbitrary nonzero inputs in the paid inverse
square. The original collar constructors specialize this same algebra.
Division-safe names and reciprocal streams are retained before the paired
image and global linear terminal are constructed. Operational cancellation
compares the actual y quotient with the original reciprocal input, keeping
all independent arithmetic states and finite comparison payments. An actual
input-program comparison then transports both channels to a supplied finite
terminal without preparing another inverse or terminal.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (Comparison Equivalent NamedEquivalent)
open Purelib.Approximation.Gaussian.Process.Apart.Possible (PossibleApart)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Geometry.Rational
open Branches.Neighborhoods (Progressive)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve]
  {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {component : Fin prepared.components.components.length}
  {data : Dense.Gaussian.Roots.Linear.RootData curve.polynomial}
  {input : GeometricApproximation}
  {sourceInside : ∀ index, (charts.inverseBox component data).Contains (input.sample index)}

/-- Both retained division preparations and their same original paired affine image.

The actual inverse and both supplied candidate-apartness values remain
indices. The exact pairs preserve each prepared name with its own whole-ball
apartness. The paired image consumes the saved product parameter as a value;
its source and unit are the actual retained component-return caches.
-/
@[expose] def InverseImageNames (saved : InverseSamples charts component data input sourceInside)
    (sourceApart : PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (productApart : PossibleApart (CoherentNamed.ofApproximation saved.parameter.toApproximation).name.process) :
    Type 1 :=
  (_inputSafe : {value : (name : CoherentNamed) × Name.Basic.Named.Apart name.name //
    value = ⟨input.prepared sourceApart, input.preparedApart sourceApart⟩}) ×
  (parameterSafe : {value : (name : CoherentNamed) × Name.Basic.Named.Apart name.name //
    value = ⟨saved.parameter.prepared productApart,
      saved.parameter.preparedApart productApart⟩}) ×
    {image : CoherentNamed × CoherentNamed // image = imageOfParameter curve parameterSafe.val.1
      parameterSafe.val.2 saved.returned.value}

namespace InverseSamples

/-- Prepare both division-safe names and the paired image of one retained inverse.

The original input and product-parameter apartness values are supplied
explicitly. The actual saved return unit feeds the paired image; the
inverse bank, its sample families and both outputs are not reconstructed.
-/
def prepareImageNames (saved : InverseSamples charts component data input sourceInside)
    (sourceApart : PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (productApart : PossibleApart (CoherentNamed.ofApproximation saved.parameter.toApproximation).name.process) :
    InverseImageNames saved sourceApart productApart :=
  let inputName := input.prepared sourceApart
  let inputApart := input.preparedApart sourceApart
  let parameter := saved.parameter.prepared productApart
  let parameterApart := saved.parameter.preparedApart productApart
  let unit := CoherentNamed.ofApproximation saved.unit.toApproximation
  let image := imageOfParameter curve parameter parameterApart unit
  have unitSame : unit = saved.returned.value :=
    congrArg (fun source : GeometricApproximation => CoherentNamed.ofApproximation source.toApproximation)
      saved.unit_eq
  ⟨⟨⟨inputName, inputApart⟩, rfl⟩, ⟨⟨parameter, parameterApart⟩, rfl⟩,
    ⟨image, congrArg (imageOfParameter curve parameter parameterApart) unitSame⟩⟩

end InverseSamples

namespace InverseImageNames

variable {saved : InverseSamples charts component data input sourceInside}
  {sourceApart : PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process}
  {productApart : PossibleApart (CoherentNamed.ofApproximation saved.parameter.toApproximation).name.process}

/-- Read the retained division-safe original inverse input. -/
@[expose] def inputName (names : InverseImageNames saved sourceApart productApart) : CoherentNamed := names.1.val.1

/-- Read its same original whole-ball apartness. -/
@[expose] def inputApart (names : InverseImageNames saved sourceApart productApart) :
    Name.Basic.Named.Apart names.inputName.name :=
  names.1.val.2

/-- Read the retained division-safe product parameter. -/
@[expose] def parameterName (names : InverseImageNames saved sourceApart productApart) : CoherentNamed :=
  names.2.1.val.1

/-- Read the product parameter's original whole-ball apartness. -/
@[expose] def parameterApart (names : InverseImageNames saved sourceApart productApart) :
    Name.Basic.Named.Apart names.parameterName.name :=
  names.2.1.val.2

/-- Read the actual original paired affine image. -/
@[expose] def image (names : InverseImageNames saved sourceApart productApart) :
    CoherentNamed × CoherentNamed := names.2.2.val

/-- The saved paired image is the original component image at its same retained return. -/
theorem image_eq (names : InverseImageNames saved sourceApart productApart) : names.image =
    charts.image component saved.parameter saved.returned productApart :=
  names.2.2.property.trans (congrArg
    (fun value : (name : CoherentNamed) × Name.Basic.Named.Apart name.name =>
      imageOfParameter curve value.1 value.2 saved.returned.value) names.2.1.property)

/-- The saved prepared inverse input agrees with its original geometric program. -/
def input_equivalent (names : InverseImageNames saved sourceApart productApart) :
    NamedEquivalent input.toApproximation.toNamed names.inputName.name :=
  Eq.mpr (congrArg (fun value : (name : CoherentNamed) × Name.Basic.Named.Apart name.name =>
    NamedEquivalent input.toApproximation.toNamed value.1.name) names.1.property)
      (input.preparedEquivalent sourceApart)

/-- The saved prepared product parameter agrees with its original geometric program. -/
def parameter_equivalent (names : InverseImageNames saved sourceApart productApart) :
    NamedEquivalent saved.parameter.toApproximation.toNamed names.parameterName.name :=
  Eq.mpr (congrArg (fun value : (name : CoherentNamed) × Name.Basic.Named.Apart name.name =>
    NamedEquivalent saved.parameter.toApproximation.toNamed value.1.name) names.2.1.property)
      (saved.parameter.preparedEquivalent productApart)

/-- The actual saved parameter is the product of the same prepared input and original inverse-unit program.

The original pointwise multiplication readback identifies the retained
geometric product. Its comparison is transported through the same prepared
input and parameter names, keeping the original inverse-unit samples.
-/
def parameter_product (names : InverseImageNames saved sourceApart productApart) :
    NamedEquivalent names.parameterName.name (CoherentNamed.mul names.inputName
      (CoherentNamed.ofApproximation saved.source.unit.toApproximation)).name := by
  let originalInput := CoherentNamed.ofApproximation input.toApproximation
  let unit := CoherentNamed.ofApproximation saved.source.unit.toApproximation
  have pointwise := Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise
    input.toApproximation saved.source.unit.toApproximation saved.parameter.toApproximation
    (fun index => saved.parameter_sample index)
  have preparedInput := Congruence.coherentMul_respects originalInput names.inputName unit unit
    names.input_equivalent (NamedEquivalent.refl _)
  exact names.parameter_equivalent.symm.trans (pointwise.symm.trans preparedInput)

/-- The actual y quotient agrees with division through the same saved original input.

The original return-unit comparison and actual product-parameter comparison
identify both products with the same inverse unit. Cancellation uses the
saved product parameter's whole-ball certificate and keeps all quotient
states independent.
-/
def sheet_equivalent_inverse (names : InverseImageNames saved sourceApart productApart)
    (degree : curve.polynomial.natDegree = 1) :
    NamedEquivalent names.image.2.name
      (CoherentNamed.div (CoherentNamed.Coherence.exact 1) names.inputName names.inputApart).name := by
  let unit := CoherentNamed.ofApproximation saved.source.unit.toApproximation
  let returnedUnit := CoherentNamed.ofApproximation saved.unit.toApproximation
  let reciprocal := CoherentNamed.div (CoherentNamed.Coherence.exact 1) names.inputName names.inputApart
  have unitSame : returnedUnit = saved.returned.value :=
    congrArg (fun source : GeometricApproximation => CoherentNamed.ofApproximation source.toApproximation)
      saved.unit_eq
  have displayed : names.image.2 =
      valueOfParameter curve names.parameterName names.parameterApart returnedUnit :=
    (congrArg Prod.snd names.2.2.property).trans
      (congrArg (valueOfParameter curve names.parameterName names.parameterApart) unitSame.symm)
  have count := curve.infinityRootPower_eq_of_degree_one degree
  have quotient : valueOfParameter curve names.parameterName names.parameterApart returnedUnit =
      CoherentNamed.div returnedUnit names.parameterName names.parameterApart :=
    (congrArg (fun exponent => CoherentNamed.divPower returnedUnit
      names.parameterName names.parameterApart exponent) count).trans
        (CoherentNamed.divPower.one _ _ _)
  have actualUnits := saved.units_equivalent degree
  have returnUnit : NamedEquivalent saved.source.unit.toApproximation.toNamed returnedUnit.name := actualUnits
  have leftProduct := Eq.mpr (congrArg (fun value : CoherentNamed =>
    NamedEquivalent (CoherentNamed.mul value names.parameterName).name returnedUnit.name)
      (displayed.trans quotient))
        (Division.Cancellation.coherentDiv_mul_cancel returnedUnit names.parameterName names.parameterApart)
  have replaceParameter := Congruence.coherentMul_respects reciprocal reciprocal names.parameterName
    (CoherentNamed.mul names.inputName unit) (NamedEquivalent.refl _) names.parameter_product
  have associate := (Laws.coherentMul_assoc reciprocal names.inputName unit).symm
  have cancel := Congruence.coherentMul_respects (CoherentNamed.mul reciprocal names.inputName)
    (CoherentNamed.Coherence.exact 1) unit unit
    (Division.Cancellation.reciprocal_mul_cancel names.inputName names.inputApart) (NamedEquivalent.refl _)
  have rightProduct := replaceParameter.trans (associate.trans
    (cancel.trans (Arithmetic.Mul.coherentMul_one_left unit)))
  exact Division.Cancellation.coherentMul_cancel_right names.parameterName names.image.2 reciprocal
    names.parameterApart ((leftProduct.trans returnUnit.symm).trans rightProduct.symm)

end InverseImageNames

/-- The saved reciprocal streams, original affine base samples and unrestricted linear terminal.

Each geometric operation is materialized once before its returned view.
The terminal acts on the same reciprocal input; the base stream
uses the same reciprocal product parameter and original infinity power.
-/
structure InverseImageSamples (saved : InverseSamples charts component data input sourceInside)
    (sourceApart : PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (productApart : PossibleApart (CoherentNamed.ofApproximation saved.parameter.toApproximation).name.process) :
    Type 1 where
  /-- The same original reciprocal inverse input. -/
  reciprocal : GeometricApproximation
  /-- The reciprocal stream is the original operation on the supplied input and floor. -/
  reciprocal_eq : reciprocal = input.reciprocal sourceApart
  /-- The same original reciprocal product parameter. -/
  parameterReciprocal : GeometricApproximation
  /-- The parameter reciprocal is the original operation on the saved parameter and floor. -/
  parameterReciprocal_eq : parameterReciprocal = saved.parameter.reciprocal productApart
  /-- The saved original affine base-power stream. -/
  base : GeometricApproximation
  /-- The base stream is the original infinity power of the retained parameter reciprocal. -/
  base_power_eq : base = parameterReciprocal.power curve.infinityBasePower
  /-- The one unrestricted terminal on the saved reciprocal input. -/
  terminal : Progressive.Terminal data data.point sheets reciprocal

namespace InverseSamples

/-- Prepare the reciprocal streams and terminal of one retained inverse.

Both original reciprocal operations consume their supplied apartness
values once. The parameter reciprocal feeds the saved base power, while
the input reciprocal feeds the same unrestricted affine terminal.
-/
def prepareImageSamples (saved : InverseSamples charts component data input sourceInside)
    (sourceApart : PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (productApart : PossibleApart (CoherentNamed.ofApproximation saved.parameter.toApproximation).name.process) :
    InverseImageSamples saved sourceApart productApart :=
  let reciprocal := input.reciprocal sourceApart
  let parameterReciprocal := saved.parameter.reciprocal productApart
  let base := parameterReciprocal.samplePower curve.infinityBasePower
  let terminal := Progressive.Terminal.ofInput data data.point sheets reciprocal
  { reciprocal := reciprocal
    reciprocal_eq := rfl
    parameterReciprocal := parameterReciprocal
    parameterReciprocal_eq := rfl
    base := base
    base_power_eq := parameterReciprocal.samplePower_eq_power _
    terminal := terminal }

end InverseSamples

namespace InverseImageSamples

variable {saved : InverseSamples charts component data input sourceInside}
  {sourceApart : PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process}
  {productApart : PossibleApart (CoherentNamed.ofApproximation saved.parameter.toApproximation).name.process}

/-- Each reciprocal input sample is the original exact quotient into one. -/
theorem reciprocal_sample (samples : InverseImageSamples saved sourceApart productApart) (index : Nat) :
    samples.reciprocal.sample index = 1 / input.sample index :=
  (congrArg (fun value : GeometricApproximation => value.sample index) samples.reciprocal_eq).trans
    (input.reciprocal_sample sourceApart index)

/-- Read the movement scale of the same retained reciprocal input.

The original source floor and input scale determine this scalar through
the saved reciprocal's construction equality.
-/
theorem reciprocal_errorScale (samples : InverseImageSamples saved sourceApart productApart) :
    samples.reciprocal.errorScale =
      2 * input.errorScale / (sourceApart.lowerSq * sourceApart.lowerSq) :=
  congrArg (fun value : GeometricApproximation => value.errorScale) samples.reciprocal_eq

/-- Each reciprocal parameter sample is the original exact quotient into one. -/
theorem parameterReciprocal_sample (samples : InverseImageSamples saved sourceApart productApart) (index : Nat) :
    samples.parameterReciprocal.sample index = 1 / saved.parameter.sample index :=
  (congrArg (fun value : GeometricApproximation => value.sample index) samples.parameterReciprocal_eq).trans
    (saved.parameter.reciprocal_sample productApart index)

/-- Each saved base sample is the original finite power of the same saved parameter reciprocal. -/
theorem base_sample (samples : InverseImageSamples saved sourceApart productApart) (index : Nat) :
    samples.base.sample index = samples.parameterReciprocal.sample index ^ curve.infinityBasePower :=
  (congrArg (fun value : GeometricApproximation => value.sample index) samples.base_power_eq).trans
    (samples.parameterReciprocal.power_sample curve.infinityBasePower index)

/-- The saved base is exactly the original reciprocal-power sample program. -/
theorem base_eq (samples : InverseImageSamples saved sourceApart productApart) :
    samples.base = progressiveBaseSamples curve saved.parameter productApart :=
  samples.base_power_eq.trans ((congrArg (fun value : GeometricApproximation =>
    value.power curve.infinityBasePower) samples.parameterReciprocal_eq).trans
      ((saved.parameter.reciprocal productApart).samplePower_eq_power _).symm)

/-- Each saved affine base sample is the inverse sheet-count power of the actual product parameter. -/
theorem base_sample_inverse (samples : InverseImageSamples saved sourceApart productApart)
    (degree : curve.polynomial.natDegree = 1)
    (index : Nat) : samples.base.sample index = (saved.parameter.sample index ^ sheets)⁻¹ :=
  ((congrArg (fun value : GeometricApproximation => value.sample index) samples.base_eq).trans
    (progressiveBaseSamples_sample curve saved.parameter productApart index)).trans
      (congrArg (fun exponent : Nat => (saved.parameter.sample index ^ exponent)⁻¹)
        (curve.infinityBasePower_eq_of_degree_one degree))

/-- The same terminal power sample is the reciprocal sheet-count power of the original inverse input. -/
theorem terminal_power_sample (samples : InverseImageSamples saved sourceApart productApart) (index : Nat) :
    samples.terminal.power.sample index = (input.sample index ^ sheets)⁻¹ := by
  have reciprocal : samples.reciprocal.sample index = (input.sample index)⁻¹ :=
    (congrArg (fun value : GeometricApproximation => value.sample index) samples.reciprocal_eq).trans
      (input.reciprocal_sample_inv sourceApart index)
  exact (samples.terminal.power_sample index).trans
    ((congrArg (fun value : Gaussian.Basic.Canonical => value ^ sheets) reciprocal).trans
      (Gaussian.Power.inv_pow (input.sample index) (input.sample_nonzero sourceApart index) sheets).symm)

/-- The reciprocal input is compared using the actual supplied prepared input value. -/
def reciprocal_equivalent (samples : InverseImageSamples saved sourceApart productApart)
    (names : InverseImageNames saved sourceApart productApart) :
    NamedEquivalent samples.reciprocal.toApproximation.toNamed
      (CoherentNamed.div (CoherentNamed.Coherence.exact 1) names.inputName names.inputApart).name :=
  input.reciprocal_equivalent_of_value sourceApart names.inputName names.inputApart
    names.input_equivalent samples.reciprocal samples.reciprocal_sample

/-- The affine base stream agrees with the actual named base quotient over its saved prepared parameter.

The supplied denominator and reciprocal stream remain values throughout
the original repeated-division and finite-power comparisons. This readback
constructs no second geometric reciprocal or division preparation.
-/
def base_equivalent (samples : InverseImageSamples saved sourceApart productApart)
    (names : InverseImageNames saved sourceApart productApart) :
    NamedEquivalent names.image.1.name samples.base.toApproximation.toNamed := by
  let reciprocal := CoherentNamed.div (CoherentNamed.Coherence.exact 1) names.parameterName names.parameterApart
  let reciprocalName := CoherentNamed.ofApproximation samples.parameterReciprocal.toApproximation
  let baseName := CoherentNamed.ofApproximation samples.base.toApproximation
  have inverse := saved.parameter.reciprocal_equivalent_of_value productApart
    names.parameterName names.parameterApart names.parameter_equivalent samples.parameterReciprocal
    samples.parameterReciprocal_sample
  have powers := (Name.Coherent.Power.namedPower_respects reciprocal reciprocalName inverse.symm
    curve.infinityBasePower).trans
      (samples.parameterReciprocal.power_equivalent_namedPower_of_samples curve.infinityBasePower
        samples.base samples.base_sample).symm
  have replacePower := Congruence.coherentMul_respects
    (Name.Coherent.Power.namedPower reciprocal curve.infinityBasePower) baseName
    (CoherentNamed.Coherence.exact 1) (CoherentNamed.Coherence.exact 1) powers (NamedEquivalent.refl _)
  have displayed : names.image.1 = baseOfParameter curve names.parameterName names.parameterApart :=
    congrArg Prod.fst names.2.2.property
  have readback := (CoherentNamed.divPower.by_reciprocal_power (CoherentNamed.Coherence.exact 1)
    names.parameterName names.parameterApart curve.infinityBasePower).trans
      (replacePower.trans (Arithmetic.Mul.coherentMul_one_right baseName))
  exact Eq.mpr (congrArg (fun value : CoherentNamed =>
    NamedEquivalent value.name samples.base.toApproximation.toNamed) displayed) readback

/-- The saved inverse residual pays the affine polynomial comparison at the same original observations.

The first exact factor has quadrance at most four by the paid quarter disk.
The same saved base stream bounds the other factor, so no new reciprocal,
division preparation, inverse bank or unit observations are constructed.
-/
private def polynomial_equivalent (samples : InverseImageSamples saved sourceApart productApart)
    (names : InverseImageNames saved sourceApart productApart)
    (degree : curve.polynomial.natDegree = 1)
    (readback : NamedEquivalent names.image.1.name samples.base.toApproximation.toNamed) :
    NamedEquivalent (Horner.polynomialEval curve.polynomial names.image.1).name
      samples.terminal.power.toApproximation.toNamed := by
  let evaluated := Geometric.polynomialEval curve.polynomial samples.base
  let scale := 4 * samples.base.centerBound
  have scaleNonnegative : 0 ≤ scale := Order.Arithmetic.mul_nonneg_direct (by decide)
    samples.base.centerBound_nonneg
  have residual : ∀ index, Gaussian.Norm.Basic.normSq
      (evaluated.sample index - samples.terminal.power.sample index) ≤
        quarterRadius scale index := by
    intro index
    let point := input.sample index
    let unit := saved.source.unit.sample index
    have small := charts.inverse_displacement_small component data point
      (sourceInside index)
    have nonzero := data.inverseUnitDenominator_ne_zero sheets point small
    have actualProduct : saved.parameter.sample index = point * unit := saved.parameter_sample index
    have productNonzero : point * unit ≠ 0 := fun zero =>
      saved.parameter.sample_nonzero productApart index (actualProduct.trans zero)
    have factor := data.inverseBase_residual sheets point unit (input.sample_nonzero sourceApart index)
      productNonzero nonzero
    have baseSample := (samples.base_sample_inverse degree index).trans
      (congrArg (fun value : Gaussian.Basic.Canonical => (value ^ sheets)⁻¹) actualProduct)
    have targetSample := samples.terminal_power_sample index
    have actualFactor : evaluated.sample index - samples.terminal.power.sample index =
        -(1 - data.trailing * point ^ sheets) *
          (unit ^ sheets - data.leading - data.inverseUnitTarget sheets point) * samples.base.sample index :=
      ((congrArg (fun value : Gaussian.Basic.Canonical => value - samples.terminal.power.sample index)
        ((Geometric.polynomialEval_sample curve.polynomial samples.base index).trans
          (congrArg curve.polynomial.eval baseSample))).trans
            (congrArg (fun value : Gaussian.Basic.Canonical =>
              curve.polynomial.eval (((point * unit) ^ sheets)⁻¹) - value) targetSample)).trans
                (factor.trans (congrArg (fun value : Gaussian.Basic.Canonical =>
                  -(1 - data.trailing * point ^ sheets) *
                    (unit ^ sheets - data.leading - data.inverseUnitTarget sheets point) * value) baseSample.symm))
    have target := saved.source.target_sample index
    have sourceResidual := Eq.mp (congrArg (fun value : Gaussian.Basic.Canonical => Gaussian.Norm.Basic.normSq
      (unit ^ sheets - data.leading - value) ≤ quarterRadius 1 index)
        target) (saved.source.unit_residual index)
    have displacement : Gaussian.Norm.Basic.normSq (data.trailing * point ^ sheets) ≤ 1 := small.trans (by decide)
    have summed : Gaussian.Norm.Basic.normSq (1 : Gaussian.Basic.Canonical) +
        Gaussian.Norm.Basic.normSq (data.trailing * point ^ sheets) ≤ 1 + 1 :=
      Order.Arithmetic.add_le_add_direct Gaussian.Norm.Basic.normSq_one.le displacement
    have doubled := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct summed
      (by decide : (0 : Fraction.Rational) ≤ 2)
    have coefficient : Gaussian.Norm.Basic.normSq (1 - data.trailing * point ^ sheets) ≤ 4 :=
      (Gaussian.Norm.Bounds.normSq_sub_le_two 1 (data.trailing * point ^ sheets)).trans
        (doubled.trans_eq (by decide : (2 : Fraction.Rational) * (1 + 1) = 4))
    have first := Order.Arithmetic.mul_le_mul_direct coefficient sourceResidual
      (Gaussian.Norm.Basic.normSq_nonneg _) (by decide : (0 : Fraction.Rational) ≤ 4)
    have bounded := Order.Arithmetic.mul_le_mul_direct first (samples.base.sample_bounded index)
      (Gaussian.Norm.Basic.normSq_nonneg _)
      (Order.Arithmetic.mul_nonneg_direct (by decide : (0 : Fraction.Rational) ≤ 4)
        (quarterRadius_nonneg (by decide) index))
    have normalized : (4 * quarterRadius 1 index) * samples.base.centerBound =
        quarterRadius scale index := by
      rw [quarterRadius_eq_mul_pow,
        quarterRadius_eq_mul_pow]
      ring1
    exact ((congrArg Gaussian.Norm.Basic.normSq actualFactor).trans
      ((Gaussian.Norm.Basic.normSq_mul _ _).trans
        (congrArg (fun value : Fraction.Rational => value * Gaussian.Norm.Basic.normSq (samples.base.sample index))
          ((Gaussian.Norm.Basic.normSq_mul _ _).trans
            (congrArg (fun value : Fraction.Rational => value * Gaussian.Norm.Basic.normSq
              (unit ^ sheets - data.leading - data.inverseUnitTarget sheets point))
                (Gaussian.Norm.Basic.normSq_neg _)))))).trans_le (bounded.trans_eq normalized)
  have sampled := Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (evaluated.equivalent_of_residual samples.terminal.power scale scaleNonnegative residual)
  exact (Geometric.polynomialEval_equivalent curve.polynomial names.image.1 samples.base readback).trans sampled

end InverseImageSamples

/-- The paired image and geometric streams of one saved division-safe inverse.

The original inverse and explicit input/product apartness values index both
views. Their actual named image, reciprocals, base power and terminal remain
available without a collar-strip assumption or a new inverse construction.
-/
@[expose] def InverseImages (saved : InverseSamples charts component data input sourceInside)
    (sourceApart : PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (productApart : PossibleApart (CoherentNamed.ofApproximation saved.parameter.toApproximation).name.process) :
    Type 1 :=
  InverseImageNames saved sourceApart productApart × InverseImageSamples saved sourceApart productApart

namespace InverseSamples

/-- Prepare both affine image views from the same retained inverse.

The returned tuple stores the two prepared names, paired image, reciprocal
streams, base power and terminal before any comparison request. Both
explicit apartness values belong to the same saved programs throughout.
-/
def prepareImages (saved : InverseSamples charts component data input sourceInside)
    (sourceApart : PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (productApart : PossibleApart (CoherentNamed.ofApproximation saved.parameter.toApproximation).name.process) :
    InverseImages saved sourceApart productApart :=
  let names := saved.prepareImageNames sourceApart productApart
  let samples := saved.prepareImageSamples sourceApart productApart
  ⟨names, samples⟩

end InverseSamples

namespace InverseImages

variable {saved : InverseSamples charts component data input sourceInside}
  {sourceApart : PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process}
  {productApart : PossibleApart (CoherentNamed.ofApproximation saved.parameter.toApproximation).name.process}

/-- Read the original prepared names and paired image caches. -/
@[expose] def names (images : InverseImages saved sourceApart productApart) :
    InverseImageNames saved sourceApart productApart := images.1

/-- Read the original reciprocal, base and terminal caches. -/
@[expose] def samples (images : InverseImages saved sourceApart productApart) :
    InverseImageSamples saved sourceApart productApart := images.2

/-- Both independently stateful y programs agree on the same actual inverse source. -/
def sheet_equivalent (images : InverseImages saved sourceApart productApart) (degree : curve.polynomial.natDegree = 1) :
    NamedEquivalent images.names.image.2.name images.samples.reciprocal.toApproximation.toNamed :=
  (images.names.sheet_equivalent_inverse degree).trans
    (images.samples.reciprocal_equivalent images.names).symm

/-- The unrestricted terminal recovers the actual saved infinity x quotient.

The actual inverse-unit residual pays the saved affine polynomial equation.
The original affine inverse law then compares the same named x quotient
with the saved terminal output, retaining all independent quotient and
Horner states.
-/
def terminal_equivalent (images : InverseImages saved sourceApart productApart)
    (degree : curve.polynomial.natDegree = 1) :
    NamedEquivalent images.samples.terminal.value.name images.names.image.1.name := by
  let baseComparison := images.samples.base_equivalent images.names
  let polynomialComparison := images.samples.polynomial_equivalent images.names degree baseComparison
  exact images.samples.terminal.equivalent_of_equation data.root images.names.image.1 images.samples.base
    baseComparison polynomialComparison

/-- Compare both actual channels with the same saved unrestricted linear-terminal image.

The degree-one law identifies the original ramification powers. Both
comparisons use the same retained image and terminal values, preserving
their separate quotient states and original finite request payments.
-/
def image_equivalent (images : InverseImages saved sourceApart productApart) (degree : curve.polynomial.natDegree = 1) :
    NamedEquivalent images.names.image.1.name images.samples.terminal.image.1.name ×
      NamedEquivalent images.names.image.2.name images.samples.terminal.image.2.name :=
  ⟨(images.terminal_equivalent degree).symm, images.sheet_equivalent degree⟩

/-- Compare both retained inverse-image channels with an original named curve point at a finite tolerance.

The paid input comparison uses the same reciprocal and terminal stored in
the inverse images. The original named point equation supplies the terminal
comparison internally; the original image-to-terminal comparisons then
transport both channels without preparing another inverse or terminal.
-/
def compare_of_named_equation (images : InverseImages saved sourceApart productApart)
    (degree : curve.polynomial.natDegree = 1) (xInput yInput : GeometricApproximation)
    (x y : CoherentNamed)
    (xRead : ∀ index, xInput.sample index = (Name.Sampling.approximation x.name).sample index)
    (yRead : ∀ index, yInput.sample index = (Name.Sampling.approximation y.name).sample index)
    (equation : NamedEquivalent (Name.Coherent.Power.namedPower y sheets).name
      (Horner.polynomialEval curve.polynomial x).name)
    {inputLeftStart inputRightStart : Nat} (target : Fraction.Rational) (positive : 0 < target)
    (inputs : Comparison images.samples.reciprocal.toApproximation yInput.toApproximation
      inputLeftStart inputRightStart (Progressive.Terminal.inputTolerance data sheets yInput (target / 4)))
    (xLeftStart xRightStart yLeftStart yRightStart : Nat) :
    Comparison (Name.Sampling.approximation images.names.image.1.name) (Name.Sampling.approximation x.name)
        xLeftStart xRightStart target ×
      Comparison (Name.Sampling.approximation images.names.image.2.name) (Name.Sampling.approximation y.name)
        yLeftStart yRightStart target := by
  have quarterPositive : 0 < target / 4 := Fraction.Order.Field.div_pos_direct positive (by decide)
  let terminalComparison := Progressive.Terminal.compare_of_named_equation
    images.samples.reciprocal xInput yInput images.samples.terminal data.root x y xRead yRead equation
    (target / 4) quarterPositive inputs 0 xRightStart 0 yRightStart
  let original := images.image_equivalent degree
  let first := (original.1.compare xLeftStart 0 (target / 4) quarterPositive).trans terminalComparison.1
  let second := (original.2.compare yLeftStart 0 (target / 4) quarterPositive).trans terminalComparison.2
  have paid : 2 * (target / 4 + target / 4) ≤ target :=
    (show 2 * (target / 4 + target / 4) = (target / 4) * 4 by ring1).trans_le
      (Fraction.Field.div_mul_cancel_of_ne target 4 (by decide)).le
  exact ⟨first.weaken target paid, second.weaken target paid⟩

/-- Compare the actual infinity image with a supplied finite terminal on an equivalent input program.

The saved reciprocal input and its original terminal stay separate from
both supplied finite values. Their operational input comparison feeds one
retained terminal comparison; each image channel then composes through
its original inverse-image law, preserving independent observation clocks.
-/
def equivalent_of_inputs (images : InverseImages saved sourceApart productApart)
    (degree : curve.polynomial.natDegree = 1) (finiteInput : GeometricApproximation)
    (finite : Progressive.Terminal data data.point sheets finiteInput)
    (inputs : Equivalent images.samples.reciprocal.toApproximation finiteInput.toApproximation) :
    NamedEquivalent images.names.image.1.name finite.image.1.name ×
      NamedEquivalent images.names.image.2.name finite.image.2.name := by
  let original := image_equivalent images degree
  let comparisons := Progressive.Terminal.equivalent_of_inputs
    (data := data) (center := data.point) (exponent := sheets)
    images.samples.reciprocal finiteInput images.samples.terminal finite inputs
  exact ⟨original.1.trans comparisons.1, original.2.trans comparisons.2⟩

end InverseImages

section Collar

variable {collar : {value : Box.Square.Collar // value = charts.inverseCollar component data}} {strip : Fin 4}
  {inside : ∀ index, (collar.val.box strip).Contains (input.sample index)}

/-- Prepare the original paired image views of a retained collar inverse.

The actual inverse and original input/product apartness values are passed
directly to their shared construction. Both saved image views are retained
before comparisons, with the original name-before-samples order.
-/
def prepareInverseImages (saved : CollarInverse charts component data collar strip input inside) :
    InverseImages saved.inverse saved.inputApart saved.parameterApart :=
  saved.inverse.prepareImages saved.inputApart saved.parameterApart

end Collar

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates
