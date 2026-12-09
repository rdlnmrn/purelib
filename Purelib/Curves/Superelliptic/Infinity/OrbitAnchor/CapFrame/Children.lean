module

public import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.CapFrame.Basic
public import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.CapFrame.Children.Comparison

/-! # Bounded child image comparison on the saved capped frame -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments.Radial.ChartOrbitCapFrame

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Curves.Superelliptic.Charts.Infinity.Attachment (OwnerCorrespondence)
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open BranchGrid (Framed)

variable {sheets : Nat} {input : CoprimeCurve sheets} {anchor : Fin sheets}
  {products : RootProducts input.toCurve} {coordinates : ComponentCoordinates products}
  {coefficients : GaussianVector input.toCurve.differentialDimension}
  {polynomials : input.toCurve.RowPolynomials coefficients} {reciprocalStart : Nat}
  {reciprocals : ReciprocalPreparation coordinates polynomials reciprocalStart}
  {neighborhoodBank : Neighborhoods input.toCurve} {higherDegree : 1 < input.toCurve.polynomial.natDegree}
  {movementFloor frameRequest : Nat}
  {orbit : OwnerCorrespondence.OrbitFrame input anchor products coordinates polynomials reciprocalStart
    reciprocals neighborhoodBank higherDegree movementFloor frameRequest}
  {source : BoundaryGrid.Source neighborhoodBank higherDegree} {domains : Framed.ChartDomains source}

variable {same :
    let frame := OrbitFrameAnchor.frame input anchor products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor frameRequest orbit
    (⟨frame.1.source, frame.1.framed⟩ :
      (base : BoundaryGrid.Source neighborhoodBank higherDegree) × BoundaryGrid.Framing base) =
        ⟨source, domains.val⟩}
  {sourceFloor collarStart : Nat} {collarRequest : Rational}

/-- Compare both named images at one paid clock on a bounded signed child of the saved cap frame.

This reads the original paid grid and the collar, refined mesh and cap
attachment held by the same retained frame. The bounded comparison uses
their exact ordinary-owner identity and the original propagated sheet.
-/
public def compareRefinedChild
    (saved : ChartOrbitCapFrame orbit domains same sourceFloor collarStart collarRequest) :=
  let frame := OrbitFrameAnchor.frame input anchor products coordinates polynomials reciprocalStart
    reciprocals neighborhoodBank higherDegree movementFloor frameRequest orbit
  let grid : BoundaryGrid reciprocals neighborhoodBank higherDegree movementFloor := frame.1
  let ordinary := chartRealization grid domains same
  compareRetainedChild (sheets := sheets) (curve := input.toCurve) (products := products)
    (charts := coordinates) (coefficients := coefficients) (rows := polynomials) (start := reciprocalStart)
    (retained := reciprocals) (neighborhoods := neighborhoodBank) (higher := higherDegree)
    (movementStart := movementFloor) (grid := grid) (source := source) (domains := domains)
    (prepared := ordinary.1) (realized := ordinary.2) (sameOrdinary := chartRealization_owner_eq grid domains same)
    (collarStart := collarStart) (collarRequest := collarRequest)
    (collars := saved.1.1.1) (fine := saved.1.1.2.1) (fineRealized := saved.fineRealized)
    (caps := saved.2.1) (attached := saved.attachment)
    (sourceFloor := sourceFloor) (frameRequest := frameRequest) (payments := saved.payments) input.sheetsAtLeastTwo

end BoundaryGrid.SourcePayments.Radial.ChartOrbitCapFrame
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
