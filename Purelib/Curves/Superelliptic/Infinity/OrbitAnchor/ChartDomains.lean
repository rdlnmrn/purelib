module

public import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.FramePayments
import Purelib.Curves.Superelliptic.Infinity.Boundary.ChartDomains
import Purelib.Curves.Superelliptic.Charts.Infinity.ComponentSeam
import Purelib.Curves.Superelliptic.Branches.Grid
public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Residual
import Purelib.Curves.Superelliptic.Infinity.Parameters.Radius
import Purelib.LinearAlgebra.Gaussian.Energy

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments.Radial

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (Framed)
open Purelib.Curves.Superelliptic.Charts.Infinity.Attachment (OwnerCorrespondence)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat}

/-- Prepare the actual orbit frame and branch chart domains at its retained radius.

The supplied curve and branch neighborhoods determine one ordinary frame.
The chart domains keep that exact framing, so their collars can determine
the required spatial refinement before the frame sources are paid.
-/
public def prepareChartOrbitFrame (input : CoprimeCurve sheets) (sheet : Fin sheets)
    (products : RootProducts input.toCurve) (coordinates : ComponentCoordinates products)
    {coefficients : GaussianVector input.toCurve.differentialDimension}
    (polynomials : input.toCurve.RowPolynomials coefficients) (reciprocalStart : Nat)
    (reciprocals : ReciprocalPreparation coordinates polynomials reciprocalStart)
    (neighborhoodBank : Neighborhoods input.toCurve) (higherDegree : 1 < input.toCurve.polynomial.natDegree)
    (movementFloor frameRequest : Nat) :
    (orbitFrame : OwnerCorrespondence.OrbitFrame input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor frameRequest) ×
    (source : BoundaryGrid.Source neighborhoodBank higherDegree) ×
    {domains : Framed.ChartDomains source //
      let frame := OrbitFrameAnchor.frame input sheet products coordinates polynomials reciprocalStart
        reciprocals neighborhoodBank higherDegree movementFloor frameRequest orbitFrame
      (⟨frame.1.source, frame.1.framed⟩ :
        (base : BoundaryGrid.Source neighborhoodBank higherDegree) × BoundaryGrid.Framing base) =
          ⟨source, domains.val⟩} := by
  exact OwnerCorrespondence.prepareOrbitFrameUsing input sheet products coordinates polynomials
    reciprocalStart reciprocals neighborhoodBank higherDegree movementFloor frameRequest
    (Companion := fun frame =>
      (source : BoundaryGrid.Source neighborhoodBank higherDegree) ×
        {domains : Framed.ChartDomains source //
          (⟨frame.1.source, frame.1.framed⟩ :
            (base : BoundaryGrid.Source neighborhoodBank higherDegree) × BoundaryGrid.Framing base) =
              ⟨source, domains.val⟩})
    (fun radius => by
      let paid := radius.payment.radius
      let source := BranchGrid.ofRadius input.toCurve neighborhoodBank higherDegree paid.val paid.property.2.1
      have sourceRadius : source.radius = paid.val :=
        BranchGrid.ofRadius_radius input.toCurve neighborhoodBank higherDegree paid.val paid.property.2.1
      let domains := Framed.ofBranchCharts source
      let prepared := BoundaryGrid.prepareChartFrameFibres radius source domains sourceRadius frameRequest
      let frame := (⟨prepared.1.val, prepared.2.1, prepared.2.2⟩ :
        (saved : BoundaryGrid reciprocals neighborhoodBank higherDegree movementFloor) ×
          (fibres : saved.Fibres frameRequest) × saved.Endpoints fibres)
      have radiusRead : frame.1.radius = radius :=
        BoundaryGrid.prepareChartFrameFibres_radius radius source domains sourceRadius frameRequest
      exact ⟨⟨frame, radiusRead⟩, source, ⟨domains, prepared.1.property⟩⟩)

/-- Prepare branch charts and orbit-anchor source payments on one actual saved outer frame.

The original orbit arithmetic chooses its radius before the source grid
and chart domains are built. The saved branch framing supplies one grid,
one fibre vector and both endpoint tables to the original anchor payment
producer. The branch and anchor clients retain those same owners.
-/
public def prepareChartOrbitFrameAnchorPayments (input : CoprimeCurve sheets) (sheet : Fin sheets)
    (products : RootProducts input.toCurve) (coordinates : ComponentCoordinates products)
    {coefficients : GaussianVector input.toCurve.differentialDimension}
    (polynomials : input.toCurve.RowPolynomials coefficients) (reciprocalStart : Nat)
    (reciprocals : ReciprocalPreparation coordinates polynomials reciprocalStart)
    (neighborhoodBank : Neighborhoods input.toCurve) (higherDegree : 1 < input.toCurve.polynomial.natDegree)
    (movementFloor sourceFloor frameRequest : Nat) :
    (ready : {actual : OrbitFrameAnchor.FramePayments input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor sourceFloor frameRequest //
        let frame := OrbitFrameAnchor.frame input sheet products coordinates polynomials reciprocalStart
          reciprocals neighborhoodBank higherDegree movementFloor frameRequest actual.1
        actual.2.bank.original = frame.2.1 ∧ HEq actual.2.endpoints frame.2.2}) ×
    (source : BoundaryGrid.Source neighborhoodBank higherDegree) ×
    {domains : Framed.ChartDomains source //
      let frame := OrbitFrameAnchor.frame input sheet products coordinates polynomials reciprocalStart
        reciprocals neighborhoodBank higherDegree movementFloor frameRequest ready.val.1
      (⟨frame.1.source, frame.1.framed⟩ :
        (base : BoundaryGrid.Source neighborhoodBank higherDegree) × BoundaryGrid.Framing base) =
          ⟨source, domains.val⟩} := by
  let shared := prepareChartOrbitFrame input sheet products coordinates polynomials reciprocalStart
    reciprocals neighborhoodBank higherDegree movementFloor frameRequest
  let payments := OrbitFrameAnchor.paySources input sheet products coordinates polynomials reciprocalStart
    reciprocals neighborhoodBank higherDegree movementFloor sourceFloor frameRequest shared.1
  have originalRead := OrbitFrameAnchor.paySources_original input sheet products coordinates polynomials
    reciprocalStart reciprocals neighborhoodBank higherDegree movementFloor sourceFloor frameRequest shared.1
  have endpointsRead := OrbitFrameAnchor.paySources_endpoints input sheet products coordinates polynomials
    reciprocalStart reciprocals neighborhoodBank higherDegree movementFloor sourceFloor frameRequest shared.1
  exact ⟨⟨⟨shared.1, payments⟩, originalRead, endpointsRead⟩, shared.2⟩

end BoundaryGrid.SourcePayments.Radial
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
