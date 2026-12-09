module

import Purelib.Curves.Superelliptic.Infinity.BottomRight.Selection.Target
public import Purelib.Curves.Superelliptic.Infinity.BottomRight.Selection.Target.Position
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Basic

/-!
# The retained unit name of the signed bottom-right target

The original signed input and the native localization read the same unit
name from the retained chart cache.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial.BottomRightSelection

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop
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

/-- Read the unit name of the actual signed target from its stored point input bank. -/
@[expose] public def targetUnitName
    (selection : BottomRightSelection payments sheet lower cache index normalization samplerStart bankStart)
    (component : Fin prepared.components.components.length) : Named :=
  let entry := (selection.targetPayment component).values.endpoints.val.2
  (ComponentPoint.Inputs.get entry.inputs entry.position.val.1 entry.position.val.2).value.name

/-- The selected native inverse reads the same name as the signed target's stored point input bank. -/
public theorem targetUnitName_eq
    (selection : BottomRightSelection payments sheet lower cache index normalization samplerStart bankStart)
    (component : Fin prepared.components.components.length) :
    let witness := anchorSelectionWitness payments sheet lower cache index normalization
      samplerStart bankStart selection
    (witness.nativeUnit component).value.name = selection.targetUnitName component :=
  congrArg CoherentNamed.name (selection.target_unit_original component).2

end SourcePayments.Radial.BottomRightSelection
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
