module

public import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.Collars
public import Purelib.Curves.Superelliptic.Branches.Attachment.Frame.Refinement
import Purelib.Curves.Superelliptic.Branches.Caps
import Purelib.Curves.Superelliptic.Branches.Attachment.Frame
import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.FramePayments
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy

/-! # The retained capped fine frame and paid infinity words -/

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

/-- The saved branch caps and exact fine residual frame beside the original paid coarse source words.

The cap rows and attached residual use the actual fine realization held
by the collar payment. The paid words retain their original coarse fibre
and endpoint tables, together with the floor determined by that fine depth.
-/
@[expose] public def ChartOrbitCapFrame : Type _ :=
  (ready : ChartOrbitCollarPayments orbit domains same sourceFloor collarStart collarRequest) ×
  (caps : Collars.Caps ready.1.1 ready.1.2.1 ready.1.2.2) ×
    Collars.Caps.FrameAttachment ready.1.2.2 caps

namespace ChartOrbitCapFrame

variable {orbit domains same sourceFloor collarStart collarRequest}

/-- Read the original paid coarse source words from the same retained collar payment. -/
@[expose] public def payments
    (saved : ChartOrbitCapFrame orbit domains same sourceFloor collarStart collarRequest) :=
  saved.1.2.val

/-- The paid coarse side retains the exact original fibre vector and endpoint tables. -/
public theorem payments_original
    (saved : ChartOrbitCapFrame orbit domains same sourceFloor collarStart collarRequest) :
    let frame := OrbitFrameAnchor.frame input anchor products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor frameRequest orbit
    saved.payments.bank.original = frame.2.1 ∧ HEq saved.payments.endpoints frame.2.2 :=
  saved.1.2.property

/-- Read the fine ordinary realization supplied to both the cap rows and the residual frame. -/
@[expose] public def fineRealized
    (saved : ChartOrbitCapFrame orbit domains same sourceFloor collarStart collarRequest) :=
  saved.1.1.2.2

/-- Read the actual fine residual attachment of the same saved collar realization and cap rows. -/
@[expose] public def attachment
    (saved : ChartOrbitCapFrame orbit domains same sourceFloor collarStart collarRequest) :
    Collars.Caps.FrameAttachment saved.fineRealized saved.2.1 :=
  saved.2.2

end ChartOrbitCapFrame
end BoundaryGrid.SourcePayments.Radial
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
