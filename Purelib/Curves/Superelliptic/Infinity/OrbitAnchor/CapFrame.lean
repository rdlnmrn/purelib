module

public import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.CapFrame.Basic
import Purelib.Curves.Superelliptic.Branches.Caps
import Purelib.Curves.Superelliptic.Branches.Attachment.Frame
import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.FramePayments
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy


/-! # Preparing the capped fine frame from the original collar payment -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments.Radial

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (Framed)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open Purelib.Curves.Superelliptic.Charts.Infinity.Attachment (OwnerCorrespondence)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {input : CoprimeCurve sheets} {anchor : Fin sheets}
  {products : RootProducts input.toCurve} {coordinates : ComponentCoordinates products}
  {coefficients : GaussianVector input.toCurve.differentialDimension}
  {polynomials : input.toCurve.RowPolynomials coefficients} {reciprocalStart : Nat}
  {reciprocals : ReciprocalPreparation coordinates polynomials reciprocalStart}
  {neighborhoodBank : Neighborhoods input.toCurve} {higherDegree : 1 < input.toCurve.polynomial.natDegree}
  {movementFloor frameRequest : Nat}

variable
  (orbit : OwnerCorrespondence.OrbitFrame input anchor products coordinates polynomials reciprocalStart
    reciprocals neighborhoodBank higherDegree movementFloor frameRequest)
  {source : BoundaryGrid.Source neighborhoodBank higherDegree} (domains : Framed.ChartDomains source)
  (same :
    let frame := OrbitFrameAnchor.frame input anchor products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor frameRequest orbit
    (⟨frame.1.source, frame.1.framed⟩ :
      (base : BoundaryGrid.Source neighborhoodBank higherDegree) × BoundaryGrid.Framing base) =
        ⟨source, domains.val⟩)
  (sourceFloor collarStart : Nat) (collarRequest : Rational)

/-- Complete the original cap attachment on the fine collar realization and keep the paid infinity side.

The collar and source payment runs once. Its saved fine realization
supplies the original cap rows, then the cap attachment and its exact
signed residual source bank. The coarse mesh readback uses the original
frame's chart-domain transport.
-/
public def prepareChartOrbitCapFrame (positive : 0 < collarRequest) :
    ChartOrbitCapFrame orbit domains same sourceFloor collarStart collarRequest :=
  let frame := OrbitFrameAnchor.frame input anchor products coordinates polynomials reciprocalStart
    reciprocals neighborhoodBank higherDegree movementFloor frameRequest orbit
  let ordinary := chartRealization frame.1 domains same
  let ready := prepareChartOrbitCollarPayments orbit domains same sourceFloor collarStart collarRequest positive
  let fineRealized := ready.1.2.2
  let caps := Collars.prepareCaps ordinary.1 ready.1.1 ready.1.2.1 fineRealized input.sheetsAtLeastTwo
  let attached := Collars.Caps.prepareFrameAttachment fineRealized caps
  ⟨ready, caps, attached⟩

end BoundaryGrid.SourcePayments.Radial
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
