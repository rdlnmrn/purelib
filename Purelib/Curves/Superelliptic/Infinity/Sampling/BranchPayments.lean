module

public import Purelib.Curves.Superelliptic.Infinity.Parameters.Radius
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Infinity.Coordinates.Powers.Leading
import Purelib.Curves.Superelliptic.Infinity.Coordinates.Powers.Payments
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box

/-!
# Component movement payments of a retained boundary radius

The radius determines the branch once before the signed-source traversal.
A reciprocal seed retains its original leading powers and movement payment
at the supplied floor.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound)

namespace SourceComponentSampling

/-- Pay the original component powers using their saved polynomial, slopes and margins.

The actual retained m-frame powers are supplied once before any source or
sheet callback. The result is the existing PowerPayments value at the
unchanged requested floor. No outer radius, grid, input, root or frame is
prepared by this operation.
-/
private def prepareReciprocalMovement
    (curve : Curve sheets) (prepared : RootProducts curve) (charts : ComponentCoordinates prepared)
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {start : Nat} (retained : ReciprocalPreparation charts rows start)
    (one : curve.infinityBasePower = 1)
    (powers : {value : LeadingPowers charts // value = LeadingPowers.ofRootProducts prepared charts one})
    (requested : Nat) : PowerPayments powers.val requested := by
  let polynomial := retained.polynomial
  let slopes := fun component : Fin prepared.components.components.length =>
    let original := retained.slope component
    (⟨original.val, original.property.1.trans
      (congrArg (fun polynomial : CoefficientPolynomial =>
        denseLipschitzBound polynomial (charts.coordinates component).box)
          polynomial.property).symm, original.property.2⟩ :
      {value : Rational // value = denseLipschitzBound polynomial.val
        (charts.coordinates component).box ∧ 0 < value})
  let margins := fun component : Fin prepared.components.components.length => retained.margin component
  exact preparePowerPayments curve prepared charts powers.val polynomial slopes margins requested

/-- Original component payments retained once for every signed source of the same radius.

A genuine singleton seed needs no separating power family. A reciprocal
seed retains its actual power-one proof, the original m-frame powers and
one movement payment at the original movement floor. An aligned radius
already contains those same kinds of caches and is read without preparing
them again.
-/
@[expose] def BranchPayments
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    (retained : ReciprocalPreparation charts rows start) {movementStart : Nat}
    (radius : ParameterRadius retained movementStart) :=
  match radius with
  | PSum.inl _seed =>
      PSum (PLift (curve.ramificationDivisor = 1))
        (PSigma fun one : curve.infinityBasePower = 1 =>
          (powers : {value : LeadingPowers charts //
            value = LeadingPowers.ofRootProducts prepared charts one}) ×
            PowerPayments powers.val movementStart)
  | PSum.inr _aligned => PUnit

/-- Prepare the source-independent component caches of the same original radius.

The finite singleton test selects data before any signed-source or sheet
callback. In the reciprocal case the original frame is retained by
ofRootProducts and the movement producer runs once at movementStart;
neither operation prepares a new radius, grid, parameter bank or input.
-/
def prepareBranchPayments
    (curve : Curve sheets) (prepared : RootProducts curve) (charts : ComponentCoordinates prepared)
    {coefficients : GaussianVector curve.differentialDimension} (rows : curve.RowPolynomials coefficients)
    {start : Nat} (retained : ReciprocalPreparation charts rows start) {movementStart : Nat}
    (radius : ParameterRadius retained movementStart) : BranchPayments retained radius := by
  cases radius with
  | inl seed =>
    if singleton : curve.ramificationDivisor = 1 then
      exact PSum.inl ⟨singleton⟩
    else
      have one : curve.infinityBasePower = 1 := by
        cases seed.property with
        | inl impossible => exact False.elim (singleton impossible)
        | inr one => exact one
      let powers : {value : LeadingPowers charts //
          value = LeadingPowers.ofRootProducts prepared charts one} :=
        ⟨LeadingPowers.ofRootProducts prepared charts one, rfl⟩
      let movement := prepareReciprocalMovement curve prepared charts retained one powers movementStart
      exact PSum.inr ⟨one, powers, movement⟩
  | inr _aligned => exact PUnit.unit

end SourceComponentSampling

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
