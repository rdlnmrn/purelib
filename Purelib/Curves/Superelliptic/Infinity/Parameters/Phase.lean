module

import Purelib.Curves.Superelliptic.Infinity.Parameters.Phase.Products.Selection

public import Purelib.Curves.Superelliptic.Infinity.Parameters.Phase.Order

import Purelib.Curves.Superelliptic.Infinity.Parameters.Units
import Purelib.Curves.Superelliptic.Ramification
import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Preparation
import Purelib.Approximation.Gaussian.Geometric.Power
import Purelib.Approximation.Gaussian.Name.Coherent.Power.Product
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Name.Coherent.Division.Power
import Purelib.Approximation.Gaussian.Geometric.Apart
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Division.Cancellation
import Purelib.Curves.Superelliptic.Charts.Infinity.Map
import Purelib.Data.Fin.Bijection.Orbit
import Purelib.Data.Gaussian.Field
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Data.Gaussian.Norm.Basic

/-!
# Recorded samples under the original infinity phase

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

namespace Inputs

/-- Actual saved affine y samples acquire the inverse degree-phase factor under the selected parameter action.

Both component inputs, prepared parameter pairs, paired images and sample
streams are supplied original caches. Their retained quotient comparisons
clear the two denominator powers. The same component unit law and the
original source parameter's apartness give Y_target*zeta^n equivalent to
Y_source, with independent observation clocks and no cyclic-index claim.
-/
def phase_value_equivalent {phase : ParameterPhase prepared}
    {roots : payment.ParameterRoots point outside requested} (saved : PhaseProducts phase roots)
    (inputs : roots.Inputs) (component : Fin prepared.components.components.length)
    (position : Fin (prepared.components.component component).2.labels.length)
    (sourceUnit : {value : GeometricApproximation // value = (inputs.get component position).geometric})
    (targetUnit : {value : GeometricApproximation //
      value = (inputs.get component (saved.target component position)).geometric})
    (sourceDivision : ParameterDivision curve point (roots.parameter (roots.nativeIndex component position))
      (roots.apart (roots.nativeIndex component position)))
    (targetDivision : ParameterDivision curve point
      (roots.parameter (roots.nativeIndex component (saved.target component position)))
      (roots.apart (roots.nativeIndex component (saved.target component position))))
    (sourceImage : AffineSelection.Image curve (roots.parameter (roots.nativeIndex component position))
      (roots.apart (roots.nativeIndex component position)) sourceUnit.val)
    (targetImage : AffineSelection.Image curve
      (roots.parameter (roots.nativeIndex component (saved.target component position)))
      (roots.apart (roots.nativeIndex component (saved.target component position))) targetUnit.val)
    (sourceSamples : AffineSelection.Samples curve (roots.parameter (roots.nativeIndex component position))
      (roots.apart (roots.nativeIndex component position)) sourceUnit.val)
    (targetSamples : AffineSelection.Samples curve
      (roots.parameter (roots.nativeIndex component (saved.target component position)))
      (roots.apart (roots.nativeIndex component (saved.target component position))) targetUnit.val)
    (sourceRead : ParameterDivision.SampleComparison sourceImage.val.2 sourceSamples.val)
    (targetRead : ParameterDivision.SampleComparison targetImage.val.2 targetSamples.val) :
    NamedEquivalent
      (CoherentNamed.mul (CoherentNamed.ofApproximation targetSamples.val.toApproximation)
        phase.returnFactor.val).name
      (CoherentNamed.ofApproximation sourceSamples.val.toApproximation).name := by
  let sourceIndex := roots.nativeIndex component position
  let targetPosition := saved.target component position
  let targetIndex := roots.nativeIndex component targetPosition
  let sourceInput := roots.parameter sourceIndex
  let targetInput := roots.parameter targetIndex
  let sourcePreparation := sourceDivision.preparation
  let targetPreparation := targetDivision.preparation
  let sourceParameter := sourcePreparation.val.1
  let targetParameter := targetPreparation.val.1
  let sourceApart := sourcePreparation.val.2
  let targetApart := targetPreparation.val.2
  let sourceUnitName := CoherentNamed.ofApproximation sourceUnit.val.toApproximation
  let targetUnitName := CoherentNamed.ofApproximation targetUnit.val.toApproximation
  let sourceValue := sourceImage.val.2
  let targetValue := targetImage.val.2
  let sourceSampleName := CoherentNamed.ofApproximation sourceSamples.val.toApproximation
  let targetSampleName := CoherentNamed.ofApproximation targetSamples.val.toApproximation
  let sourcePower := Coherent.Power.namedPower sourceParameter curve.infinityRootPower
  let targetPower := Coherent.Power.namedPower targetParameter curve.infinityRootPower
  let returnFactor := phase.returnFactor.val
  have sourcePrepared : NamedEquivalent
      (CoherentNamed.ofApproximation sourceInput.toApproximation).name sourceParameter.name :=
    (sourceInput.preparedEquivalent (roots.apart sourceIndex)).transport rfl
      (congrArg (fun pair : (value : CoherentNamed) × Named.Apart value.name => pair.1.name)
        sourcePreparation.property).symm
  have targetPrepared : NamedEquivalent
      (CoherentNamed.ofApproximation targetInput.toApproximation).name targetParameter.name :=
    (targetInput.preparedEquivalent (roots.apart targetIndex)).transport rfl
      (congrArg (fun pair : (value : CoherentNamed) × Named.Apart value.name => pair.1.name)
        targetPreparation.property).symm
  have targetParameterRead := (saved.parameter_equivalent sourceIndex).transport
    (congrArg (fun index : Fin roots.degree.val.value =>
      (CoherentNamed.ofApproximation (roots.parameter index).toApproximation).name)
        (saved.target_nativeIndex component position).symm) rfl
  have parameters : NamedEquivalent targetParameter.name
      (CoherentNamed.mul sourceParameter phase.value.val).name :=
    targetPrepared.symm.trans (targetParameterRead.trans
      (Congruence.coherentMul_respects
        (CoherentNamed.ofApproximation sourceInput.toApproximation) sourceParameter
        phase.value.val phase.value.val sourcePrepared (NamedEquivalent.refl _)))
  have powers : NamedEquivalent targetPower.name (CoherentNamed.mul sourcePower returnFactor).name :=
    (Coherent.Power.namedPower_respects targetParameter
      (CoherentNamed.mul sourceParameter phase.value.val) parameters curve.infinityRootPower).trans
        ((Coherent.Power.namedPower_mul sourceParameter phase.value.val curve.infinityRootPower).trans
          (Congruence.coherentMul_respects sourcePower sourcePower
            (Coherent.Power.namedPower phase.value.val curve.infinityRootPower) returnFactor
            (NamedEquivalent.refl _) phase.factorPower))
  have sourceUnitRead : sourceUnitName.name = (inputs.get component position).value.name :=
    congrArg (fun value : GeometricApproximation => value.toApproximation.toNamed) sourceUnit.property
  have targetUnitRead : targetUnitName.name = (inputs.get component targetPosition).value.name :=
    congrArg (fun value : GeometricApproximation => value.toApproximation.toNamed) targetUnit.property
  have units : NamedEquivalent targetUnitName.name sourceUnitName.name :=
    (unit_equivalent roots inputs component targetPosition position).transport
      targetUnitRead.symm sourceUnitRead.symm
  have sourceImageRead : sourceImage.val =
      imageOfParameter curve sourceParameter sourceApart sourceUnitName :=
    sourceImage.property.trans
      (congrArg (fun pair : (value : CoherentNamed) × Named.Apart value.name =>
        imageOfParameter curve pair.1 pair.2 sourceUnitName) sourcePreparation.property).symm
  have targetImageRead : targetImage.val =
      imageOfParameter curve targetParameter targetApart targetUnitName :=
    targetImage.property.trans
      (congrArg (fun pair : (value : CoherentNamed) × Named.Apart value.name =>
        imageOfParameter curve pair.1 pair.2 targetUnitName) targetPreparation.property).symm
  have sourceQuotientRead : sourceValue =
      CoherentNamed.divPower sourceUnitName sourceParameter sourceApart curve.infinityRootPower :=
    congrArg (fun image : CoherentNamed × CoherentNamed => image.2) sourceImageRead
  have targetQuotientRead : targetValue =
      CoherentNamed.divPower targetUnitName targetParameter targetApart curve.infinityRootPower :=
    congrArg (fun image : CoherentNamed × CoherentNamed => image.2) targetImageRead
  have sourceClear : NamedEquivalent (CoherentNamed.mul sourceSampleName sourcePower).name sourceUnitName.name :=
    (Congruence.coherentMul_respects sourceSampleName sourceValue sourcePower sourcePower
      sourceRead.symm (NamedEquivalent.refl _)).trans
        (NamedEquivalent.transport
          (congrArg (fun value : CoherentNamed => (CoherentNamed.mul value sourcePower).name)
            sourceQuotientRead.symm)
          rfl
          (CoherentNamed.divPower.mul_cancel sourceUnitName sourceParameter sourceApart curve.infinityRootPower))
  have targetClear : NamedEquivalent (CoherentNamed.mul targetSampleName targetPower).name targetUnitName.name :=
    (Congruence.coherentMul_respects targetSampleName targetValue targetPower targetPower
      targetRead.symm (NamedEquivalent.refl _)).trans
        (NamedEquivalent.transport
          (congrArg (fun value : CoherentNamed => (CoherentNamed.mul value targetPower).name)
            targetQuotientRead.symm)
          rfl
          (CoherentNamed.divPower.mul_cancel targetUnitName targetParameter targetApart curve.infinityRootPower))
  have reordered := (Laws.coherentMul_assoc targetSampleName returnFactor sourcePower).trans
    (Congruence.coherentMul_respects targetSampleName targetSampleName
      (CoherentNamed.mul returnFactor sourcePower) (CoherentNamed.mul sourcePower returnFactor)
      (NamedEquivalent.refl _) (Laws.coherentMul_comm returnFactor sourcePower))
  have cleared := (Congruence.coherentMul_respects targetSampleName targetSampleName targetPower
    (CoherentNamed.mul sourcePower returnFactor) (NamedEquivalent.refl _) powers).symm.trans
      (targetClear.trans (units.trans sourceClear.symm))
  exact Division.Cancellation.coherentMul_cancel_namedPower_right sourceParameter
    (CoherentNamed.mul targetSampleName returnFactor) sourceSampleName sourceApart curve.infinityRootPower
    (reordered.trans cleared)

end Inputs

end ParameterRoots

namespace ReciprocalInputs

/-- In the genuine base-one branch, the same retained phase factor preserves the actual reciprocal parameter.

Its computed base-power unit equation reduces to the first named power.
The original reciprocal input is retained on both sides; no higher-degree
parameter frame or degree-two proof is constructed.
-/
def phase_parameter_equivalent {one : curve.infinityBasePower = 1}
    (phase : ParameterPhase prepared) (inputs : payment.ReciprocalInputs point outside one) :
    NamedEquivalent
      (CoherentNamed.mul (CoherentNamed.ofApproximation inputs.parameter.val.toApproximation)
        (CoherentNamed.ofApproximation phase.factor.val.toApproximation)).name
      (CoherentNamed.ofApproximation inputs.parameter.val.toApproximation).name := by
  let input := CoherentNamed.ofApproximation inputs.parameter.val.toApproximation
  let factor := CoherentNamed.ofApproximation phase.factor.val.toApproximation
  have powered := NamedEquivalent.transport
    (congrArg (fun count : Nat => (Coherent.Power.namedPower factor count).name) one)
    rfl
    phase.unit
  have unit := (Coherent.Power.namedPower_one factor).symm.trans powered
  exact (Congruence.coherentMul_respects input input
    factor (CoherentNamed.Coherence.exact 1) (NamedEquivalent.refl _) unit).trans
      (Arithmetic.Mul.coherentMul_one_right input)

end ReciprocalInputs

end Parameters

end ComponentCoordinates.ReciprocalPreparation.OuterRadius

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
