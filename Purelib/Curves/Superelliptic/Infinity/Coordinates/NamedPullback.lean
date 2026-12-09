module

public import Purelib.Curves.Superelliptic.Differentials.Charts.Infinity.NamedPullback
public import Purelib.Curves.Superelliptic.Infinity.Coordinates
public import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.Value
import Purelib.Approximation.Gaussian.Name.Coherent.Division.Power

/-! # Weighted coefficient comparison on the actual progressive infinity component -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Process.Apart.Possible (PossibleApart)
open Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive (ValuePreparation)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}

/-- Compare the original weighted coefficient on a moving component with the original signed affine coefficient.

The two affine comparisons identify the supplied physical readings with
both images of this same progressive output. The retained component
floor prepares its original unit for division. Both Laurent programs use
the same apart parameter, without selecting another component or sheet.
-/
public def namedCoefficient_affine (charts : ComponentCoordinates products)
    (component : Fin products.components.components.length)
    (weights : Fin curve.differentialDimension → CoherentNamed)
    (input : GeometricApproximation)
    {inside : ∀ stage, (charts.coordinates component).box.Contains (input.sample stage)}
    (output : (charts.coordinates component).Progressive input inside)
    (inputApart : PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (unitFloor : ValuePreparation (charts.coordinates component))
    (base sheet : CoherentNamed) (sheetApart : Named.Apart sheet.name)
    (bases : NamedEquivalent base.name (charts.image component input output inputApart).1.name)
    (sheets : NamedEquivalent sheet.name (charts.image component input output inputApart).2.name) :
    let parameter := input.prepared inputApart
    let parameterApart := input.preparedApart inputApart
    NamedEquivalent (curve.infinityCoefficientCombinationAlong weights parameter (unitFloor.value output)
        (unitFloor.apart output)).name
      (CoherentNamed.mul (curve.coefficientCombination weights base sheet sheetApart)
        (Charts.Infinity.baseDerivativeOfParameter curve parameter parameterApart)).name := by
  let parameter := input.prepared inputApart
  let parameterApart := input.preparedApart inputApart
  let unit := unitFloor.value output
  have unitRead : NamedEquivalent output.value.name unit.name := unitFloor.equivalent output
  have quotient : NamedEquivalent (charts.image component input output inputApart).2.name
      (Charts.Infinity.valueOfParameter curve parameter parameterApart unit).name :=
    CoherentNamed.divPower.respects output.value unit parameter parameter parameterApart parameterApart
      unitRead (NamedEquivalent.refl _) curve.infinityRootPower
  exact curve.infinityCoefficientCombinationAlong_affine weights parameter unit parameterApart (unitFloor.apart output)
    base sheet sheetApart bases (sheets.trans quotient)

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates
