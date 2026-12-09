module

public import Purelib.Curves.Superelliptic.Infinity.BottomRight.Selection.Target
import Purelib.Approximation.Gaussian.Geometric

/-!
# The original reference of the signed bottom-right target

The retained localization supplies its selected root’s parameter program.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial.BottomRightSelection

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop
open Purelib.RootIsolation.Power.Localization (ownerIndex)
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

/-- Read the whole original parameter program at the selected root of the bottom-right target. -/
@[expose] public def targetReference
    (selection : BottomRightSelection payments sheet lower cache index normalization samplerStart bankStart) :
    GeometricApproximation :=
  let witness := anchorSelectionWitness payments sheet lower cache index normalization samplerStart bankStart selection
  witness.roots.val.parameter (ownerIndex witness.selected)

end SourcePayments.Radial.BottomRightSelection
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
