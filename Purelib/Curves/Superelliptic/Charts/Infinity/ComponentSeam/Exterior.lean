module

public import Purelib.Curves.Superelliptic.Charts.Infinity.ComponentSeam
public import Purelib.Curves.Superelliptic.Charts.Infinity.CollarExterior
public import Purelib.Curves.Superelliptic.Infinity.Reciprocal.OuterRadius.Domain
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Curves.Superelliptic.Charts.Infinity.Deck.Orbit
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Tactic.Ring

namespace Purelib.Curves.Superelliptic.Charts.Infinity.Attachment.OwnerCorrespondence

open Purelib
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
open Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

variable {sheets : Nat} {curve : CoprimeCurve sheets} {sheet : Fin sheets}
  {components : Components curve.toCurve}
  {anchored : {value : Anchored curve sheet // value.val.loop = components.loop}}
  {start : Nat}

namespace ComponentAnchorOrdinary

/-- Both images of the saved ordinary anchor agree with the same original collar connector's start.

The actual cap seam and original ordinary overlap are supplied together.
Their existing paired comparison composes with the original right-strip
connector without another ordinary overlap or inverse preparation.
-/
public def radialStartImages (contact : ComponentAnchorOrdinary components anchored start)
    (radial : contact.2.1.AnchorRadialPreparation 0 (by constructor <;> decide)) :
    let ordinary := contact.2.2.2.1.val
    NamedEquivalent ordinary.overlap.baseSamples.toApproximation.toNamed radial.base.name ×
      NamedEquivalent ordinary.overlap.ordinaryCoordinate.value.name radial.value.name := by
  let paid := contact.2.2.2.2.val
  let startImages := contact.2.1.anchorRadialImages_start contact.2.2.1.val radial
  exact ⟨paid.1.symm.trans startImages.1, paid.2.symm.trans startImages.2⟩

/-- View the exact original symmetric boundary as a square centered at zero. -/
private theorem boundary_box_centered {original : Curve sheets} {label : Fin sheets}
    (outer : Infinity.Boundary original label) : outer.box =
    Box.Square.Centered.BoxTransport.centeredBox 0 outer.radius outer.radius_positive.le := by
  apply Box.ext
  · change -outer.radius = 0 - outer.radius
    ring1
  · change outer.radius = 0 + outer.radius
    ring1
  · change -outer.radius = 0 - outer.radius
    ring1
  · change outer.radius = 0 + outer.radius
    ring1

/-- The original orbit frame's paid parameter square lies strictly inside the prepared collar rim.

The frame pays half its retained orbit radius. The anchored collar uses
the same sheet's original inverse bank, and its outer radius exceeds
half the bank radius by half the actual positive anchor radius.
-/
public theorem orbitFrame_strictInterior_outer (curve : CoprimeCurve sheets) (sheet : Fin sheets)
    (prepared : RootProducts curve.toCurve) (charts : ComponentCoordinates prepared)
    {coefficients : GaussianVector curve.toCurve.differentialDimension}
    (rows : curve.toCurve.RowPolynomials coefficients) (start : Nat)
    (retained : ReciprocalPreparation charts rows start)
    (neighborhoods : Branches.Neighborhoods curve.toCurve)
    (higher : 1 < curve.toCurve.polynomial.natDegree) (movementStart requested : Nat)
    (orbitFrame : OrbitFrame curve sheet prepared charts rows start retained neighborhoods higher
      movementStart requested)
    (anchored : {value : Anchored curve sheet // value.val.loop = prepared.components.loop}) (contactStart : Nat) :
    let contact := prepareComponentAnchorOrdinary prepared.components anchored contactStart
    orbitFrame.2.2.2.2.2.2.val.1.payment.box.StrictInterior contact.2.1.outerBoundary.box := by
  let contact := prepareComponentAnchorOrdinary prepared.components anchored contactStart
  let orbit := orbitFrame.2.2.2.2.2.1
  let payment := orbitFrame.2.2.2.2.2.2.val.1.payment
  let boundary := contact.1.val
  let collar := contact.2.1
  let outer := collar.outerBoundary
  let selected := prepared.components.loop.phase.phase.selected
  have orbitBank : orbit.val ≤ boundary.bank.radius := by
    rw [boundary.bank_eq]
    exact orbit.property.trans_le ((Basic.min_le_left _ _).trans (Deck.radius_le_original selected sheet))
  have innerHalf : payment.inner.val ≤ orbit.val / 2 := orbitFrame.2.2.2.2.2.2.property.2
  have twoPositive : (0 : Rational) < 2 := by decide
  have innerBank : payment.inner.val * 2 ≤ boundary.bank.radius :=
    ((Field.le_div_iff_pos twoPositive).mp innerHalf).trans orbitBank
  have outerRead : outer.radius = (boundary.radius + boundary.bank.radius) / 2 :=
    prepareComponentAnchorOrdinary_outerRadius prepared.components anchored contactStart
  have margin : boundary.bank.radius < boundary.radius + boundary.bank.radius :=
    (Purelib.Data.Rat.Fraction.Field.zero_add _).symm.trans_lt
      (Arithmetic.add_lt_add_right_direct boundary.radius_positive _)
  have smaller : payment.inner.val < outer.radius :=
    ((Field.lt_div_iff_pos twoPositive).mpr (innerBank.trans_lt margin)).trans_eq outerRead.symm
  change payment.box.StrictInterior outer.box
  rw [boundary_box_centered outer]
  exact Box.Square.Centered.centeredSquare_strictInterior_of_lt 0 payment.inner.property.2.le
    outer.radius_positive.le smaller

/-- The same original phase orbit lies strictly inside its prepared component collar rim.

The phase-orbit variation payment bounds its whole box by half the
original inverse bank. The retained collar midpoint formula leaves the
positive component anchor's half-radius as additional outer clearance.
-/
public theorem orbitBox_strictInterior_outer (curve : CoprimeCurve sheets) (sheet : Fin sheets)
    (components : Components curve.toCurve)
    {anchored : {value : Anchored curve sheet // value.val.loop = components.loop}} {contactStart : Nat}
    (contact : ComponentAnchorOrdinary components anchored contactStart)
    (outerRadius : contact.2.1.geometry.outerRadius = (contact.1.val.radius + contact.1.val.bank.radius) / 2) :
    (Deck.Orbit.box components.loop.phase.phase.selected sheet).StrictInterior contact.2.1.outerBoundary.box := by
  let boundary := contact.1.val
  let outer := contact.2.1.outerBoundary
  let selected := components.loop.phase.phase.selected
  let width := Deck.Orbit.radius selected sheet
  have bank : width ≤ boundary.bank.radius / 2 := by
    rw [boundary.bank_eq]
    exact Deck.Orbit.radius_le_half_original selected sheet
  have twoPositive : (0 : Rational) < 2 := by decide
  have widthBank : width * 2 ≤ boundary.bank.radius := (Field.le_div_iff_pos twoPositive).mp bank
  have outerRead : outer.radius = (boundary.radius + boundary.bank.radius) / 2 := outerRadius
  have margin : boundary.bank.radius < boundary.radius + boundary.bank.radius :=
    (Purelib.Data.Rat.Fraction.Field.zero_add _).symm.trans_lt
      (Arithmetic.add_lt_add_right_direct boundary.radius_positive _)
  have smaller : width < outer.radius :=
    ((Field.lt_div_iff_pos twoPositive).mpr (widthBank.trans_lt margin)).trans_eq outerRead.symm
  change (Deck.Orbit.box selected sheet).StrictInterior outer.box
  rw [boundary_box_centered outer]
  exact Box.Square.Centered.centeredSquare_strictInterior_of_lt 0
    (Deck.Orbit.radius_positive selected sheet).le outer.radius_positive.le smaller

end ComponentAnchorOrdinary

end Purelib.Curves.Superelliptic.Charts.Infinity.Attachment.OwnerCorrespondence
