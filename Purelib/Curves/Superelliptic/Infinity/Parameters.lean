module

public import Purelib.Curves.Superelliptic.Infinity.Parameters.Inputs
public import Purelib.Curves.Superelliptic.Infinity.Parameters.Reciprocal
import Purelib.Curves.Superelliptic.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Automatic reciprocal or root parameter preparation

The choice retains either the same reciprocal input bank or the same
complete parameter-root bank and its native-position input caches.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Track.Neighborhood (Coordinates)
open Purelib.RootIsolation.Progressive.Power.Frame
open Purelib.Riemann.RootContinuation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {extra : Option (List Fraction.Rational)}

namespace OuterRadius

/-- The actual automatic reciprocal-or-complete-root preparation with all original component occurrences.

The two branches retain their different original parents rather than
pretending that a reciprocal is a degree-two root isolation. The higher
branch additionally retains every original native position's actual unit
output; neither branch asserts an affine-sheet bijection.
-/
@[expose] def Parameters (payment : OuterRadius retained extra) (point : Canonical)
    (outside : payment.radius.val ^ 2 ≤ normSq point) (requested : Nat) :=
  PSum
    (PSigma fun one : curve.infinityBasePower = 1 => payment.ReciprocalInputs point outside one)
    (PSigma fun _two : 2 ≤ payment.power.val =>
      (roots : payment.ParameterRoots point outside requested) × roots.Inputs)

/-- Choose the genuine reciprocal or original higher-power root branch using the same retained divided power. -/
def prepareParameters (curve : Curve sheets) (prepared : RootProducts curve)
    (charts : ComponentCoordinates prepared) {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (retained : ReciprocalPreparation charts rows start) (payment : OuterRadius retained extra)
    (point : Canonical) (outside : payment.radius.val ^ 2 ≤ normSq point) (requested : Nat) :
    payment.Parameters point outside requested :=
  if one : payment.power.val = 1 then
    let baseOne := payment.power.property.1.symm.trans one
    .inl ⟨baseOne, prepareReciprocalInputs prepared charts rows retained payment point outside baseOne⟩
  else
    have degreeTwo : 2 ≤ payment.power.val := by have positive := payment.power.property.2; omega0
    let roots := prepareParameterRoots curve prepared charts rows retained payment point outside degreeTwo requested
    let inputs := ParameterRoots.prepareInputs prepared charts rows retained payment point outside requested roots
    .inr ⟨degreeTwo, roots, inputs⟩

end OuterRadius

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

end
