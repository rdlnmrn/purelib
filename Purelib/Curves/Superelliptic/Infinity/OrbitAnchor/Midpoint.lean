module

public import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.FramePayments
public import Purelib.Curves.Superelliptic.Charts.Infinity.Deck.Orbit
public import Purelib.Curves.Superelliptic.Infinity.Reciprocal.OuterRadius.Domain
import Purelib.Curves.Superelliptic.Charts.Infinity.ComponentSeam
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Differentials.Polynomial
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Bisection
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.LinearAlgebra.Gaussian.Energy

/-!
# The certified midpoint square of the original orbit frame

The half-orbit width payment puts the retained parameter square strictly
inside a centered midpoint box, itself strictly inside the same orbit square.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial

open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.Curves.Superelliptic.Charts.Infinity.Attachment (OwnerCorrespondence)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat}

/-- Prepare the midpoint box strictly between the original centered parameter and orbit squares.

The two supplied radii fix the original midpoint. Its strict inclusions
use the half-orbit bound on the same retained parameter radius.
-/
private def OrbitFrameAnchor.middleBox (inner orbit : Rational) (innerPositive : 0 < inner)
    (orbitPositive : 0 < orbit) (innerPaid : inner ≤ orbit / 2) :
    {value : Box //
      (Box.Square.Centered.BoxTransport.centeredBox 0 inner innerPositive.le).StrictInterior value ∧
      value.StrictInterior (Box.Square.Centered.BoxTransport.centeredBox 0 orbit orbitPositive.le)} := by
  have innerSmall := innerPaid.trans_lt (Fraction.Order.Field.half_lt_self orbitPositive)
  let midpoint := (inner + orbit) / 2
  let bounds : Interval.Bounds := ⟨inner, orbit, innerSmall.le⟩
  have innerMidpoint : inner < midpoint := Interval.Bisection.lower_lt_midpoint bounds innerSmall
  have midpointOrbit : midpoint < orbit := Interval.Bisection.midpoint_lt_upper bounds innerSmall
  have midpointPositive := innerPositive.trans innerMidpoint
  exact ⟨Box.Square.Centered.BoxTransport.centeredBox 0 midpoint midpointPositive.le,
    Box.Square.Centered.centeredSquare_strictInterior_of_lt 0 innerPositive.le midpointPositive.le innerMidpoint,
    Box.Square.Centered.centeredSquare_strictInterior_of_lt 0 midpointPositive.le orbitPositive.le midpointOrbit⟩

/-- Transfer strict containment along the original selected orbit radius equation. -/
private theorem OrbitFrameAnchor.middleInterior (middle : Box) {saved actual : Rational}
    (savedPositive : 0 < saved) (actualPositive : 0 < actual) (read : saved = actual)
    (strict : middle.StrictInterior
      (Box.Square.Centered.BoxTransport.centeredBox 0 saved savedPositive.le)) :
    middle.StrictInterior (Box.Square.Centered.BoxTransport.centeredBox 0 actual actualPositive.le) := by
  cases read
  exact strict

/-- Read the original orbit radius retained with the same ordinary frame. -/
private def OrbitFrameAnchor.orbitRadius (input : CoprimeCurve sheets) (sheet : Fin sheets)
    (products : RootProducts input.toCurve) (coordinates : ComponentCoordinates products)
    {coefficients : GaussianVector input.toCurve.differentialDimension}
    (polynomials : input.toCurve.RowPolynomials coefficients) (reciprocalStart : Nat)
    (reciprocals : ReciprocalPreparation coordinates polynomials reciprocalStart)
    (neighborhoodBank : Neighborhoods input.toCurve) (higherDegree : 1 < input.toCurve.polynomial.natDegree)
    (movementFloor frameRequest : Nat)
    (orbitFrame : OwnerCorrespondence.OrbitFrame input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor frameRequest) :
    {value : Rational // value = Deck.Orbit.radius products.components.loop.phase.phase.selected sheet} :=
  orbitFrame.2.2.2.2.2.1

/-- The original frame's parameter width is bounded by half of its retained orbit radius. -/
private theorem OrbitFrameAnchor.inner_le_half_orbit (input : CoprimeCurve sheets) (sheet : Fin sheets)
    (products : RootProducts input.toCurve) (coordinates : ComponentCoordinates products)
    {coefficients : GaussianVector input.toCurve.differentialDimension}
    (polynomials : input.toCurve.RowPolynomials coefficients) (reciprocalStart : Nat)
    (reciprocals : ReciprocalPreparation coordinates polynomials reciprocalStart)
    (neighborhoodBank : Neighborhoods input.toCurve) (higherDegree : 1 < input.toCurve.polynomial.natDegree)
    (movementFloor frameRequest : Nat)
    (orbitFrame : OwnerCorrespondence.OrbitFrame input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor frameRequest) :
    let frame := OrbitFrameAnchor.frame input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor frameRequest orbitFrame
    let radius := OrbitFrameAnchor.orbitRadius input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor frameRequest orbitFrame
    frame.1.payment.inner.val ≤ radius.val / 2 :=
  orbitFrame.2.2.2.2.2.2.property.2

set_option cleanup.letToHave false in
/-- Prepare the certified midpoint box for the original orbit frame.

The original frame and orbit bounds certify strict inclusion on each side.
Both sides retain the same actual frame and phase-orbit squares.
-/
public def prepareOrbitFrameAnchorMiddle (input : CoprimeCurve sheets) (sheet : Fin sheets)
    (products : RootProducts input.toCurve) (coordinates : ComponentCoordinates products)
    {coefficients : GaussianVector input.toCurve.differentialDimension}
    (polynomials : input.toCurve.RowPolynomials coefficients) (reciprocalStart : Nat)
    (reciprocals : ReciprocalPreparation coordinates polynomials reciprocalStart)
    (neighborhoodBank : Neighborhoods input.toCurve) (higherDegree : 1 < input.toCurve.polynomial.natDegree)
    (movementFloor frameRequest : Nat)
    (orbitFrame : OwnerCorrespondence.OrbitFrame input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor frameRequest) :
    let frame := OrbitFrameAnchor.frame input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor frameRequest orbitFrame
    {value : Box // frame.1.payment.box.StrictInterior value ∧
      value.StrictInterior (Deck.Orbit.box products.components.loop.phase.phase.selected sheet)} := by
  let frame := OrbitFrameAnchor.frame input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor frameRequest orbitFrame
  let orbit := OrbitFrameAnchor.orbitRadius input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor frameRequest orbitFrame
  have orbitPositive : 0 < orbit.val := Eq.mpr
    (congrArg (fun value : Rational => 0 < value) orbit.property)
    (Deck.Orbit.radius_positive products.components.loop.phase.phase.selected sheet)
  have innerPaid := OrbitFrameAnchor.inner_le_half_orbit input sheet products coordinates polynomials
    reciprocalStart reciprocals neighborhoodBank higherDegree movementFloor frameRequest orbitFrame
  let middle := OrbitFrameAnchor.middleBox frame.1.payment.inner.val orbit.val
    frame.1.payment.inner.property.2 orbitPositive innerPaid
  have secondStrict := OrbitFrameAnchor.middleInterior middle.val orbitPositive
    (Deck.Orbit.radius_positive products.components.loop.phase.phase.selected sheet) orbit.property middle.property.2
  exact ⟨middle.val, middle.property.1, secondStrict⟩

end SourcePayments.Radial
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
