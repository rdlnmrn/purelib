module

public import Purelib.Curves.Superelliptic.Charts.Infinity.ComponentSeam
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Preparation
import Purelib.Curves.Superelliptic.Infinity.Boundary
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Differentials.Polynomial
import Purelib.LinearAlgebra.Gaussian.Energy

/-!
# Source payments of the retained orbit frame

The original ordinary frame carries its saved grid, native fibre bank and
endpoint tables. Source payments consume those same retained values once.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib.Curves.Superelliptic.Charts.Infinity.Attachment (OwnerCorrespondence)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat}

namespace SourcePayments.Radial

/-- Read the original ordinary grid and its retained native fibres and endpoints. -/
@[expose] public def OrbitFrameAnchor.frame (input : CoprimeCurve sheets) (sheet : Fin sheets)
    (products : RootProducts input.toCurve) (coordinates : ComponentCoordinates products)
    {coefficients : GaussianVector input.toCurve.differentialDimension}
    (polynomials : input.toCurve.RowPolynomials coefficients) (reciprocalStart : Nat)
    (reciprocals : ReciprocalPreparation coordinates polynomials reciprocalStart)
    (neighborhoodBank : Neighborhoods input.toCurve) (higherDegree : 1 < input.toCurve.polynomial.natDegree)
    (movementFloor frameRequest : Nat)
    (orbitFrame : OwnerCorrespondence.OrbitFrame input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor frameRequest) :
    (saved : BoundaryGrid reciprocals neighborhoodBank higherDegree movementFloor) ×
      (fibres : saved.Fibres frameRequest) × saved.Endpoints fibres :=
  orbitFrame.2.2.2.2.2.2.val

/-- The orbit frame with the source payments using its original fibres and endpoints. -/
@[expose] public def OrbitFrameAnchor.FramePayments (input : CoprimeCurve sheets) (sheet : Fin sheets)
    (products : RootProducts input.toCurve) (coordinates : ComponentCoordinates products)
    {coefficients : GaussianVector input.toCurve.differentialDimension}
    (polynomials : input.toCurve.RowPolynomials coefficients) (reciprocalStart : Nat)
    (reciprocals : ReciprocalPreparation coordinates polynomials reciprocalStart)
    (neighborhoodBank : Neighborhoods input.toCurve) (higherDegree : 1 < input.toCurve.polynomial.natDegree)
    (movementFloor sourceFloor frameRequest : Nat) : Type _ :=
  (orbitFrame : OwnerCorrespondence.OrbitFrame input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor frameRequest) ×
    let frame := OrbitFrameAnchor.frame input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor frameRequest orbitFrame
    SourcePayments frame.1 sourceFloor frameRequest

set_option cleanup.letToHave false in
/-- Prepare the original source payments from the supplied orbit frame and endpoint tables. -/
public def OrbitFrameAnchor.paySources (input : CoprimeCurve sheets) (sheet : Fin sheets)
    (products : RootProducts input.toCurve) (coordinates : ComponentCoordinates products)
    {coefficients : GaussianVector input.toCurve.differentialDimension}
    (polynomials : input.toCurve.RowPolynomials coefficients) (reciprocalStart : Nat)
    (reciprocals : ReciprocalPreparation coordinates polynomials reciprocalStart)
    (neighborhoodBank : Neighborhoods input.toCurve) (higherDegree : 1 < input.toCurve.polynomial.natDegree)
    (movementFloor sourceFloor frameRequest : Nat)
    (orbitFrame : OwnerCorrespondence.OrbitFrame input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor frameRequest) :
    SourcePayments (OrbitFrameAnchor.frame input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor frameRequest orbitFrame).1 sourceFloor frameRequest := by
  let frame := OrbitFrameAnchor.frame input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor frameRequest orbitFrame
  let payments := prepareSourcePayments input.toCurve products coordinates polynomials reciprocals
    frame.1 sourceFloor frameRequest frame.2.1 frame.2.2
  exact payments

/-- The paid source bank uses the supplied orbit frame's exact fibre vector. -/
public theorem OrbitFrameAnchor.paySources_original (input : CoprimeCurve sheets) (sheet : Fin sheets)
    (products : RootProducts input.toCurve) (coordinates : ComponentCoordinates products)
    {coefficients : GaussianVector input.toCurve.differentialDimension}
    (polynomials : input.toCurve.RowPolynomials coefficients) (reciprocalStart : Nat)
    (reciprocals : ReciprocalPreparation coordinates polynomials reciprocalStart)
    (neighborhoodBank : Neighborhoods input.toCurve) (higherDegree : 1 < input.toCurve.polynomial.natDegree)
    (movementFloor sourceFloor frameRequest : Nat)
    (orbitFrame : OwnerCorrespondence.OrbitFrame input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor frameRequest) :
    let frame := OrbitFrameAnchor.frame input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor frameRequest orbitFrame
    let payments := OrbitFrameAnchor.paySources input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor sourceFloor frameRequest orbitFrame
    payments.bank.original = frame.2.1 := by
  let frame := OrbitFrameAnchor.frame input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor frameRequest orbitFrame
  exact prepareSourcePayments_original input.toCurve products coordinates polynomials reciprocals
    frame.1 sourceFloor frameRequest frame.2.1 frame.2.2

/-- The paid sources retain the supplied orbit frame's complete endpoint tables. -/
public theorem OrbitFrameAnchor.paySources_endpoints (input : CoprimeCurve sheets) (sheet : Fin sheets)
    (products : RootProducts input.toCurve) (coordinates : ComponentCoordinates products)
    {coefficients : GaussianVector input.toCurve.differentialDimension}
    (polynomials : input.toCurve.RowPolynomials coefficients) (reciprocalStart : Nat)
    (reciprocals : ReciprocalPreparation coordinates polynomials reciprocalStart)
    (neighborhoodBank : Neighborhoods input.toCurve) (higherDegree : 1 < input.toCurve.polynomial.natDegree)
    (movementFloor sourceFloor frameRequest : Nat)
    (orbitFrame : OwnerCorrespondence.OrbitFrame input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor frameRequest) :
    let frame := OrbitFrameAnchor.frame input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor frameRequest orbitFrame
    let payments := OrbitFrameAnchor.paySources input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor sourceFloor frameRequest orbitFrame
    HEq payments.endpoints frame.2.2 := by
  let frame := OrbitFrameAnchor.frame input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor frameRequest orbitFrame
  exact prepareSourcePayments_endpoints input.toCurve products coordinates polynomials reciprocals
    frame.1 sourceFloor frameRequest frame.2.1 frame.2.2

set_option cleanup.letToHave false in
/-- Prepare the original frame and pay its original retained boundary sources. -/
public def prepareOrbitFrameAnchorPayments (input : CoprimeCurve sheets) (sheet : Fin sheets)
    (products : RootProducts input.toCurve) (coordinates : ComponentCoordinates products)
    {coefficients : GaussianVector input.toCurve.differentialDimension}
    (polynomials : input.toCurve.RowPolynomials coefficients) (reciprocalStart : Nat)
    (reciprocals : ReciprocalPreparation coordinates polynomials reciprocalStart)
    (neighborhoodBank : Neighborhoods input.toCurve) (higherDegree : 1 < input.toCurve.polynomial.natDegree)
    (movementFloor sourceFloor frameRequest : Nat) :
    OrbitFrameAnchor.FramePayments input sheet products coordinates polynomials reciprocalStart reciprocals
      neighborhoodBank higherDegree movementFloor sourceFloor frameRequest := by
  let orbitFrame := OwnerCorrespondence.prepareOrbitFrame input sheet products coordinates polynomials reciprocalStart
    reciprocals neighborhoodBank higherDegree movementFloor frameRequest
  exact ⟨orbitFrame, OrbitFrameAnchor.paySources input sheet products coordinates polynomials reciprocalStart
    reciprocals neighborhoodBank higherDegree movementFloor sourceFloor frameRequest orbitFrame⟩

/-- The prepared source payments retain the original orbit-frame parameter bank. -/
public theorem prepareOrbitFrameAnchorPayments_original (input : CoprimeCurve sheets) (sheet : Fin sheets)
    (products : RootProducts input.toCurve) (coordinates : ComponentCoordinates products)
    {coefficients : GaussianVector input.toCurve.differentialDimension}
    (polynomials : input.toCurve.RowPolynomials coefficients) (reciprocalStart : Nat)
    (reciprocals : ReciprocalPreparation coordinates polynomials reciprocalStart)
    (neighborhoodBank : Neighborhoods input.toCurve) (higherDegree : 1 < input.toCurve.polynomial.natDegree)
    (movementFloor sourceFloor frameRequest : Nat) :
    let ready := prepareOrbitFrameAnchorPayments input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor sourceFloor frameRequest
    let frame := OrbitFrameAnchor.frame input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor frameRequest ready.1
    ready.2.bank.original = frame.2.1 := by
  let orbitFrame := OwnerCorrespondence.prepareOrbitFrame input sheet products coordinates polynomials reciprocalStart
    reciprocals neighborhoodBank higherDegree movementFloor frameRequest
  exact OrbitFrameAnchor.paySources_original input sheet products coordinates polynomials reciprocalStart
    reciprocals neighborhoodBank higherDegree movementFloor sourceFloor frameRequest orbitFrame

/-- The prepared source payments retain the original orbit-frame endpoint tables. -/
public theorem prepareOrbitFrameAnchorPayments_endpoints (input : CoprimeCurve sheets) (sheet : Fin sheets)
    (products : RootProducts input.toCurve) (coordinates : ComponentCoordinates products)
    {coefficients : GaussianVector input.toCurve.differentialDimension}
    (polynomials : input.toCurve.RowPolynomials coefficients) (reciprocalStart : Nat)
    (reciprocals : ReciprocalPreparation coordinates polynomials reciprocalStart)
    (neighborhoodBank : Neighborhoods input.toCurve) (higherDegree : 1 < input.toCurve.polynomial.natDegree)
    (movementFloor sourceFloor frameRequest : Nat) :
    let ready := prepareOrbitFrameAnchorPayments input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor sourceFloor frameRequest
    let frame := OrbitFrameAnchor.frame input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor frameRequest ready.1
    HEq ready.2.endpoints frame.2.2 := by
  let orbitFrame := OwnerCorrespondence.prepareOrbitFrame input sheet products coordinates polynomials reciprocalStart
    reciprocals neighborhoodBank higherDegree movementFloor frameRequest
  exact OrbitFrameAnchor.paySources_endpoints input sheet products coordinates polynomials reciprocalStart
    reciprocals neighborhoodBank higherDegree movementFloor sourceFloor frameRequest orbitFrame

end SourcePayments.Radial

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
