module

public import Purelib.Curves.Superelliptic.Infinity.BottomRight.Selection.TargetUnitEquivalence.Reference
public import Purelib.Curves.Superelliptic.Infinity.BottomRight.Selection.TargetUnitEquivalence.UnitName
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.SharedInput

/-! # The original signed bottom-right cache in its matched infinity source -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial.BottomRightSelection

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop
open Purelib.RootIsolation.Power.Localization (ownerIndex)
open Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates (Progressive)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat} {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}
  {payments : SourcePayments saved initial requested} {sheet : Fin sheets}
  {lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth)}
  {cache : Prepared.SourceOutputs.ToEnd lower} {index : Fin curve.rootDegree.value}
  {normalization : Prepared.SourceOutputs.NormalizedToEnd lower cache index}
  {samplerStart bankStart : Nat}

/-- Compare two already retained inverse values on one parameter in the matched source boxes. -/
private def compareSourceUnits (component : Fin prepared.components.components.length)
    (reference : GeometricApproximation)
    (nativeInside : ∀ stage, (charts.coordinates component).box.Contains (reference.sample stage))
    (sourceInside : ∀ stage,
      (curve.infinityInverseCoordinates (ComponentCoordinates.baseOwner prepared component)).box.Contains
        (reference.sample stage))
    (native : (charts.coordinates component).Progressive reference nativeInside)
    (original : (curve.infinityInverseCoordinates (ComponentCoordinates.baseOwner prepared component)).Progressive
      reference sourceInside) {signedName : Named} (read : native.value.name = signedName) :
    NamedEquivalent signedName original.value.name :=
  let source := curve.infinityInverseCoordinates (ComponentCoordinates.baseOwner prepared component)
  let compared := Progressive.equivalent_of_shared_input (charts.coordinates component) source reference
    nativeInside sourceInside native original (charts.realization_infinity_source_box component)
  NamedEquivalent.transport read rfl compared

/-- Compare the actual signed target's retained unit with the supplied original infinity-source cache.

Both caches are at the selected original root input. The component's
retained leading-root occurrence identifies the original infinity sheet.
The signed target is read through the stored table and prefix inverses.
-/
public def target_unit_equivalent
    (selection : BottomRightSelection payments sheet lower cache index normalization samplerStart bankStart)
    (component : Fin prepared.components.components.length)
    {inside : ∀ stage,
      (curve.infinityInverseCoordinates (ComponentCoordinates.baseOwner prepared component)).box.Contains
        (selection.targetReference.sample stage)}
    (original : (curve.infinityInverseCoordinates (ComponentCoordinates.baseOwner prepared component)).Progressive
      selection.targetReference inside) :
    NamedEquivalent (selection.targetUnitName component) original.value.name := by
  let witness := anchorSelectionWitness payments sheet lower cache index normalization samplerStart bankStart selection
  let selected := ownerIndex witness.selected
  exact compareSourceUnits component selection.targetReference
    (witness.roots.val.input_inside selected component) inside (witness.nativeUnit component) original
    (targetUnitName_eq selection component)

end SourcePayments.Radial.BottomRightSelection
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
