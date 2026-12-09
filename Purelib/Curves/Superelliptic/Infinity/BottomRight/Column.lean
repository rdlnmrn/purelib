module

public import Purelib.Curves.Superelliptic.Infinity.BottomRight.Column.Moves
import Purelib.Curves.Superelliptic.Infinity.Radial
import Purelib.Geometry.Gaussian.UnitCircle.Quarter
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Intervals

/-!
# The first bottom-right comparison column at the retained selection

The selection fixes the original width and row of the clocked column.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

namespace SourcePayments.Radial

/-- The original bottom-right row's first column with a held suffix terminal.

The original suffix edge word, first reversed occurrence, cached base inverse,
row endpoint fibres and independent comparison search are retained values.
The result is one actual column and makes no matching or physical-sheet claim.
-/
@[expose] public def BottomRightFirstClockedColumn
    (payments : SourcePayments saved initial requested) (radial : Radial payments) (sheet : Fin sheets)
    (lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth))
    (cache : Prepared.SourceOutputs.ToEnd lower) (index : Fin curve.rootDegree.value)
    (normalization : Prepared.SourceOutputs.NormalizedToEnd lower cache index)
    (samplerStart bankStart comparisonStart : Nat)
    (selection : BottomRightSelection payments sheet lower cache index normalization samplerStart bankStart) :=
  BottomRightFirstClockedColumn.AtSource radial lower cache comparisonStart selection.width selection.row.val

end SourcePayments.Radial

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
