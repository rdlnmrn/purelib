module

public import Purelib.Curves.Superelliptic.Infinity.BottomRight.Selection.Target.Position
import Purelib.Curves.Superelliptic.Infinity.BottomRight.Selection.Target.EntryReadbacks
import Purelib.RootIsolation.Power.Localization

/-!
# Parameter of the original signed bottom-right target

The selected local position belongs to the signed target read from the
retained incoming table. Its original header identifies the parameter
and entire inverse cache.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial.BottomRightSelection

open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.RootIsolation.Power.Localization (ownerIndex)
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

set_option cleanup.letToHave false in
/-- The actual signed target has the selected original root as its complete incoming parameter. -/
public theorem target_parameter_eq
    (selection : BottomRightSelection payments sheet lower cache index normalization samplerStart bankStart)
    (component : Fin prepared.components.components.length) :
    let witness := anchorSelectionWitness payments sheet lower cache index normalization
      samplerStart bankStart selection
    let entry := (selection.targetPayment component).values.endpoints.val.2
    let position := entry.position.val
    let native := ComponentPoint.Roots.nativeIndex entry.roots position.1 position.2
    ComponentPoint.Inputs.parameter entry.inputs native =
      witness.roots.val.parameter (ownerIndex witness.selected) := by
  let witness := anchorSelectionWitness payments sheet lower cache index normalization samplerStart bankStart selection
  let entry := (selection.targetPayment component).values.endpoints.val.2
  exact targetParameterAtEntry witness entry saved.payment_eq.symm
    (target_header selection component) component (selection.target_position component)

end SourcePayments.Radial.BottomRightSelection
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
