module

import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.Precontact.Preparation
import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.Precontact
import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.Preparation
import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.FramePayments
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Charts.Branch
import Purelib.Curves.Superelliptic.Charts.Infinity.ComponentSeam
import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
import Purelib.Curves.Superelliptic.Charts.Infinity.Components
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Differentials.Polynomial
import Purelib.LinearAlgebra.Gaussian.Energy

/-!
# Paid orbit-frame anchors of the original boundary sources

The retained source frame determines the clocked bottom-right sampler. Its
paid separation and anchored component contact use the same original loop.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib.Curves.Superelliptic.Charts.Infinity.Attachment (OwnerCorrespondence)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

namespace SourcePayments.Radial

variable {sheets : Nat}

/-- Read the original anchored loop from the prepared midpoint and paid sample. -/
private def OrbitFrameAnchor.precontactAnchor (input : CoprimeCurve sheets) (sheet : Fin sheets)
    (products : RootProducts input.toCurve) (coordinates : ComponentCoordinates products)
    {coefficients : GaussianVector input.toCurve.differentialDimension}
    (polynomials : input.toCurve.RowPolynomials coefficients) (reciprocalStart : Nat)
    (reciprocals : ReciprocalPreparation coordinates polynomials reciprocalStart)
    (neighborhoodBank : Neighborhoods input.toCurve) (higherDegree : 1 < input.toCurve.polynomial.natDegree)
    (movementFloor sourceFloor frameRequest samplerStart bankStart comparisonStart : Nat)
    (index : Fin input.toCurve.rootDegree.value)
    (ready : OrbitFrameAnchor.FramePayments.{0} input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor sourceFloor frameRequest)
    (clocked : OrbitFrameAnchor.ClockedSelection ready.2 sheet index samplerStart bankStart comparisonStart)
    (precontact : OrbitFrameAnchor.Precontact input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor sourceFloor frameRequest
      samplerStart bankStart comparisonStart index ready clocked) :
    {value : OwnerCorrespondence.Anchored input sheet // value.val.loop = products.components.loop} :=
  precontact.2.1.2.val

/-- Certified source payments whose retained bank and endpoint tables match the original orbit frame. -/
private def OrbitFrameAnchor.Certified (input : CoprimeCurve sheets) (sheet : Fin sheets)
    (products : RootProducts input.toCurve) (coordinates : ComponentCoordinates products)
    {coefficients : GaussianVector input.toCurve.differentialDimension}
    (polynomials : input.toCurve.RowPolynomials coefficients) (reciprocalStart : Nat)
    (reciprocals : ReciprocalPreparation coordinates polynomials reciprocalStart)
    (neighborhoodBank : Neighborhoods input.toCurve) (higherDegree : 1 < input.toCurve.polynomial.natDegree)
    (movementFloor sourceFloor frameRequest : Nat) : Type 5 :=
  {ready : OrbitFrameAnchor.FramePayments.{0} input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor sourceFloor frameRequest //
    ready.2.bank.original =
        (OrbitFrameAnchor.frame input sheet products coordinates polynomials reciprocalStart
          reciprocals neighborhoodBank higherDegree movementFloor frameRequest ready.1).2.1 ∧
      HEq ready.2.endpoints
        (OrbitFrameAnchor.frame input sheet products coordinates polynomials reciprocalStart
          reciprocals neighborhoodBank higherDegree movementFloor frameRequest ready.1).2.2}

/-- Read the underlying source payments from certified frame payments. -/
private def OrbitFrameAnchor.Certified.payments {input : CoprimeCurve sheets} {sheet : Fin sheets}
    {products : RootProducts input.toCurve} {coordinates : ComponentCoordinates products}
    {coefficients : GaussianVector input.toCurve.differentialDimension}
    {polynomials : input.toCurve.RowPolynomials coefficients} {reciprocalStart : Nat}
    {reciprocals : ReciprocalPreparation coordinates polynomials reciprocalStart}
    {neighborhoodBank : Neighborhoods input.toCurve} {higherDegree : 1 < input.toCurve.polynomial.natDegree}
    {movementFloor sourceFloor frameRequest : Nat}
    (certified : OrbitFrameAnchor.Certified input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor sourceFloor frameRequest) :
    SourcePayments.{0}
      (OrbitFrameAnchor.frame input sheet products coordinates polynomials reciprocalStart
        reciprocals neighborhoodBank higherDegree movementFloor frameRequest certified.val.1).1
      sourceFloor frameRequest :=
  certified.val.2

/-- Read the precontact type from certified frame payments. -/
private def OrbitFrameAnchor.Certified.Precontact {input : CoprimeCurve sheets} {sheet : Fin sheets}
    {products : RootProducts input.toCurve} {coordinates : ComponentCoordinates products}
    {coefficients : GaussianVector input.toCurve.differentialDimension}
    {polynomials : input.toCurve.RowPolynomials coefficients} {reciprocalStart : Nat}
    {reciprocals : ReciprocalPreparation coordinates polynomials reciprocalStart}
    {neighborhoodBank : Neighborhoods input.toCurve} {higherDegree : 1 < input.toCurve.polynomial.natDegree}
    {movementFloor sourceFloor frameRequest samplerStart bankStart comparisonStart : Nat}
    {index : Fin input.toCurve.rootDegree.value}
    (certified : OrbitFrameAnchor.Certified input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor sourceFloor frameRequest)
    (clocked : OrbitFrameAnchor.ClockedSelection certified.payments sheet index samplerStart bankStart
      comparisonStart) :=
  OrbitFrameAnchor.Precontact input sheet products coordinates polynomials reciprocalStart
    reciprocals neighborhoodBank higherDegree movementFloor sourceFloor frameRequest
    samplerStart bankStart comparisonStart index certified.val clocked

/-- Read the anchored contact type from certified frame payments and precontact data. -/
private def OrbitFrameAnchor.Certified.Contact {input : CoprimeCurve sheets} {sheet : Fin sheets}
    {products : RootProducts input.toCurve} {coordinates : ComponentCoordinates products}
    {coefficients : GaussianVector input.toCurve.differentialDimension}
    {polynomials : input.toCurve.RowPolynomials coefficients} {reciprocalStart : Nat}
    {reciprocals : ReciprocalPreparation coordinates polynomials reciprocalStart}
    {neighborhoodBank : Neighborhoods input.toCurve} {higherDegree : 1 < input.toCurve.polynomial.natDegree}
    {movementFloor sourceFloor frameRequest samplerStart bankStart contactStart comparisonStart : Nat}
    {index : Fin input.toCurve.rootDegree.value}
    (certified : OrbitFrameAnchor.Certified input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor sourceFloor frameRequest)
    (clocked : OrbitFrameAnchor.ClockedSelection certified.payments sheet index samplerStart bankStart
      comparisonStart)
    (precontact : certified.Precontact clocked) :=
  OwnerCorrespondence.ComponentAnchorOrdinary products.components
    (OrbitFrameAnchor.precontactAnchor input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor sourceFloor frameRequest
      samplerStart bankStart comparisonStart index certified.val clocked precontact) contactStart

section OrbitFrameAnchorRecord

attribute [local irreducible] OrbitFrameAnchor.Certified OrbitFrameAnchor.Certified.payments
  OrbitFrameAnchor.Certified.Precontact OrbitFrameAnchor.Certified.Contact

variable (input : CoprimeCurve sheets) (sheet : Fin sheets)
  (products : RootProducts input.toCurve) (coordinates : ComponentCoordinates products)

set_option genInjectivity false in
/-- Retain the matched source frame, bottom-right selection, paid anchor and component contact.

The saved source payments retain their original bank and endpoints. The
clocked sampler and the prepared anchor retain the original comparison,
tail, sample, executable agreement and separation.
-/
private structure OrbitFrameAnchor
    {coefficients : GaussianVector input.toCurve.differentialDimension}
    (polynomials : input.toCurve.RowPolynomials coefficients) (reciprocalStart : Nat)
    (reciprocals : ReciprocalPreparation coordinates polynomials reciprocalStart)
    (neighborhoodBank : Neighborhoods input.toCurve) (higherDegree : 1 < input.toCurve.polynomial.natDegree)
    (movementFloor sourceFloor frameRequest samplerStart bankStart contactStart comparisonStart : Nat)
    (index : Fin input.toCurve.rootDegree.value) where
  /-- The frame payments certified to retain the original bank and endpoint tables. -/
  certified : OrbitFrameAnchor.Certified input sheet products coordinates polynomials reciprocalStart
    reciprocals neighborhoodBank higherDegree movementFloor sourceFloor frameRequest
  /-- The clocked bottom-right selection prepared on the retained source payments. -/
  clocked : OrbitFrameAnchor.ClockedSelection certified.payments sheet index samplerStart bankStart comparisonStart
  /-- The precontact anchor data connecting the clocked selection to the component loop. -/
  precontact : certified.Precontact clocked
  /-- The ordinary component-anchor contact paid on the retained anchored loop. -/
  contact : certified.Contact (contactStart := contactStart) clocked precontact

end OrbitFrameAnchorRecord

set_option cleanup.letToHave false in
/-- Prepare the original orbit frame, paid separation and its anchored component contact.

The selected source bank, clocked sample, component anchor and contact are
computed using the retained frame, selection and paid sample.
-/
private def prepareOrbitFrameAnchor (input : CoprimeCurve sheets) (sheet : Fin sheets)
    (products : RootProducts input.toCurve) (coordinates : ComponentCoordinates products)
    {coefficients : GaussianVector input.toCurve.differentialDimension}
    (polynomials : input.toCurve.RowPolynomials coefficients) (reciprocalStart : Nat)
    (reciprocals : ReciprocalPreparation coordinates polynomials reciprocalStart)
    (neighborhoodBank : Neighborhoods input.toCurve) (higherDegree : 1 < input.toCurve.polynomial.natDegree)
    (movementFloor sourceFloor frameRequest samplerStart bankStart contactStart comparisonStart : Nat)
    (index : Fin input.toCurve.rootDegree.value) :
    OrbitFrameAnchor input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor sourceFloor frameRequest
      samplerStart bankStart contactStart comparisonStart index := by
  let ready := prepareOrbitFrameAnchorPayments input sheet products coordinates polynomials reciprocalStart
    reciprocals neighborhoodBank higherDegree movementFloor sourceFloor frameRequest
  let clocked := prepareOrbitFrameClockedSelection ready.2 input.coprime sheet index
    samplerStart bankStart comparisonStart
  let precontact := prepareOrbitFrameAnchorPrecontact input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor sourceFloor frameRequest
      samplerStart bankStart comparisonStart index ready clocked
  let anchored := OrbitFrameAnchor.precontactAnchor input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor sourceFloor frameRequest
      samplerStart bankStart comparisonStart index ready clocked precontact
  let contact := OwnerCorrespondence.prepareComponentAnchorOrdinary products.components anchored contactStart
  have originalRead := prepareOrbitFrameAnchorPayments_original input sheet products coordinates polynomials
    reciprocalStart reciprocals neighborhoodBank higherDegree movementFloor sourceFloor frameRequest
  have endpointsRead := prepareOrbitFrameAnchorPayments_endpoints input sheet products coordinates polynomials
    reciprocalStart reciprocals neighborhoodBank higherDegree movementFloor sourceFloor frameRequest
  exact ⟨⟨ready, originalRead, endpointsRead⟩, clocked, precontact, contact⟩

end SourcePayments.Radial
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
