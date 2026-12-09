module

import Purelib.Curves.Superelliptic.Infinity.Parameters.Bounds.ComponentRoot
public import Purelib.Curves.Superelliptic.Infinity.Parameters.Roots
public import Purelib.Geometry.Rational.Box.Neighborhood.Reciprocal
public import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates
import Purelib.RootIsolation.Track.Rebase
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Data.Gaussian.Field

/-! # A fixed affine domain on the retained higher-power infinity root -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial coordinatePolynomial_eval)
open Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box (largeSquareBox)
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods (ObservationNeighborhood)
open Purelib.Riemann.RootContinuation
open Purelib.RootIsolation

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : ComponentCoordinates products} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}

namespace OuterRadius.ParameterRoots

variable {point : Canonical} {outside : payment.radius.val ^ 2 ≤ normSq point} {requested : Nat}

/-- Observe the exact reciprocal radicand of the original retained affine point. -/
@[expose] public def radicandSite (_roots : payment.ParameterRoots point outside requested) :
    ObservationNeighborhood coordinatePolynomial 0 :=
  ObservationNeighborhood.ofPoint coordinatePolynomial 0 point⁻¹
    ((coordinatePolynomial_eval point⁻¹).symm ▸ Gaussian.Field.inv_ne_zero_direct
      (payment.reciprocal_bound outside).1)

/-- The coordinate observation keeps the same exact reciprocal of the original affine anchor. -/
public theorem radicandSite_center (roots : payment.ParameterRoots point outside requested) :
    roots.radicandSite.center = point⁻¹ := rfl

/-- Changing only the scalar radicand index preserves the original complete root track and initial box. -/
private def reindexTrack {first second : Canonical} {degree : Nat.Positive.RootDegree}
    (same : first = second)
    (track : Power.Track second degree (largeSquareBox (Power.Gaussian.rootPolynomial second degree))) :
    {retained : Power.Track first degree (largeSquareBox (Power.Gaussian.rootPolynomial first degree)) //
      retained.initial.box = track.initial.box} := by
  cases same
  exact ⟨track, rfl⟩

set_option cleanup.letToHave false in
/-- Continue the same original winding track from its selected state at the exact affine radicand.

The paid state lies in the selected component coordinate box. The new
observation changes the coordinate polynomial to the identity, preserving
the original root equation and continuation operation.
-/
public def prepareComponentTrack (roots : payment.ParameterRoots point outside requested)
    (component : Fin products.components.components.length) (index : Fin roots.degree.val.value) :
    let radicand := coordinatePolynomial.eval roots.radicandSite.center
    {track : Power.Track radicand roots.degree.val (largeSquareBox (Power.Gaussian.rootPolynomial radicand
      roots.degree.val)) // track.initial.box.Refines (charts.coordinates component).box} := by
  let selected := roots.prepareComponentRoot component index
  let original := (roots.frame.track index).val
  let rebased := original.startingAt selected.val.current
  let same := (coordinatePolynomial_eval roots.radicandSite.center).trans roots.radicandSite_center
  let retained := reindexTrack same rebased
  let owner := (charts.coordinates component).box
  have contained : retained.val.initial.box.Refines owner :=
    (congrArg (fun box : Box => box.Refines owner) retained.property).mpr selected.property
  exact ⟨retained.val, contained⟩

end OuterRadius.ParameterRoots
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
