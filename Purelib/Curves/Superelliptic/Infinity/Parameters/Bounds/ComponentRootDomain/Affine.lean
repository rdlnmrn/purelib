module

public import Purelib.Curves.Superelliptic.Infinity.Parameters.Bounds.ComponentRoot.Domain
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Conjugate.Arithmetic

/-! # A positive affine preimage of one fixed original higher-power parameter bank -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace OuterRadius.ParameterRoots

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Dense.Gaussian.Bounds.RootRadius.Box (largeSquareBox)
open Purelib.RootIsolation

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : ComponentCoordinates products} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {point : Canonical} {outside : payment.radius.val ^ 2 ≤ normSq point} {requested : Nat}

set_option cleanup.letToHave false in
/-- Prepare one fixed affine neighborhood at the exact original boundary point.

Its reciprocal input goes into the same retained parameter-root track's
positive coordinate neighborhood. The starting state is already supplied
by the original component root preparation and stays its numerical owner.
-/
public def prepareComponentAffineDomain (roots : payment.ParameterRoots point outside requested)
    (component : Fin products.components.components.length)
    (saved :
      let radicand := coordinatePolynomial.eval roots.radicandSite.center
      {track : Power.Track radicand roots.degree.val
        (largeSquareBox (Power.Gaussian.rootPolynomial radicand roots.degree.val)) //
          track.initial.box.Refines (charts.coordinates component).box}) :
    (coordinates : Power.Track.Neighborhood.Coordinates
      (Power.Track.Neighborhood.ofTrack roots.radicandSite saved.val roots.degreeTwo)) ×
      {domain : Box.Neighborhood.ReciprocalRegion coordinates.box point⁻¹ // domain.val.StrictContains point} := by
  let coordinates := Power.Track.Neighborhood.Coordinates.ofNeighborhood
    (Power.Track.Neighborhood.ofTrack roots.radicandSite saved.val roots.degreeTwo)
  have strictCenter : coordinates.box.StrictContains roots.radicandSite.center :=
    Box.Square.Centered.centeredBox_strict_center _ coordinates.radius_positive
  have radicandInside : coordinates.box.StrictContains point⁻¹ :=
    (congrArg coordinates.box.StrictContains roots.radicandSite_center).mp strictCenter
  have nonzero := (payment.reciprocal_bound outside).1
  let domain := Box.Neighborhood.reciprocalRegion coordinates.box point⁻¹ radicandInside
    (Gaussian.Field.inv_ne_zero_direct nonzero)
  exact ⟨coordinates, domain,
    (congrArg domain.val.StrictContains (Gaussian.Basic.Canonical.inv_inv_nonzero point nonzero)).mp
      domain.center_inside⟩

end OuterRadius.ParameterRoots
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
