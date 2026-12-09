module

import Purelib.Curves.Superelliptic.Infinity.Parameters.Bounds
public import Purelib.Curves.Superelliptic.Infinity.Parameters.Roots
import Purelib.Riemann.RootContinuation.CoherentRoot.Refinement.Containment
import Purelib.Curves.Superelliptic.Infinity.Reciprocal.OuterRadius.Domain
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.InverseModel

/-! # Fixed selected parameter-root states in their original infinity components -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.RootContinuation

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : ComponentCoordinates products} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}

namespace OuterRadius

/-- The original paid parameter square enjoys a positive inset in each original component coordinate box. -/
public theorem strict_component (payment : OuterRadius retained extra)
    (component : Fin products.components.components.length) :
    payment.box.StrictInterior (charts.coordinates component).box :=
  Box.Refinement.StrictInterior.Boxes.trans_refines (payment.strict_seed component)
    (retained.seed component).domain_refines

namespace ParameterRoots

variable {point : Canonical} {outside : payment.radius.val ^ 2 ≤ normSq point} {requested : Nat}

set_option cleanup.letToHave false in
/-- Select one fixed state of the original parameter root inside the actual component coordinate box.

The radial payment gives a single positive margin for all root samples.
The original root refiner uses that margin after its saved resampling
floor. Its actual winding state stays attached to the same exact affine
reciprocal radicand and to the same original bounded root index.
-/
public def prepareComponentRoot (roots : payment.ParameterRoots point outside requested)
    (component : Fin products.components.components.length) (index : Fin roots.degree.val.value) :
    let paid := (roots.get index).1
    let root := roots.frame.root roots.family index
    {selected : CoherentRoot.Refinement root paid.request.stage //
      selected.current.box.Refines (charts.coordinates component).box} :=
  (roots.get index).1.prepareInside payment.box (charts.coordinates component).box
    (payment.strict_component component) (roots.sample_box index)

end ParameterRoots
end OuterRadius
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
