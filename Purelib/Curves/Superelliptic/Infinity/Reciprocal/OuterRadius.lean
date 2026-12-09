module

public import Purelib.Curves.Superelliptic.Infinity.Reciprocal.OuterRadius.Preparation
import Purelib.Curves.Superelliptic.Infinity.Reciprocal.Preparation
import Purelib.Data.Rat.List.Minimum
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius
import Purelib.RootIsolation.Power.Track.Value
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.InverseModel

/-! Retained common outer-radius preparations and their scalar cache readings. -/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Dense.Gaussian
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive (ValuePreparation InversePreparation)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Riemann.Normalization
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods (ObservationNeighborhood)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension}

namespace ReciprocalPreparation

variable {charts : ComponentCoordinates prepared} {rows : curve.RowPolynomials coefficients} {start : Nat}

namespace OuterRadius

variable {retained : ReciprocalPreparation charts rows start}
  {extra : Option (List Fraction.Rational)}

/-- Read the SAME ordered half-seed prefix and any actual retained additional widths. -/
@[expose] def radii (payment : OuterRadius retained extra) :
    Radii retained extra := payment.1

/-- Read the same positive divided base power retained before all scalar calculations. -/
@[expose] def power (payment : OuterRadius retained extra) :
    {value : Nat // value = curve.infinityBasePower ∧ 0 < value} := payment.2.1

/-- Read the common positive parameter half-width. -/
@[expose] def inner (payment : OuterRadius retained extra) :
    {value : Fraction.Rational //
      value = Rat.List.Minimum.positiveMinimum payment.radii.val ∧ 0 < value} := payment.2.2.1

/-- Read the common positive reciprocal and power-residual target. -/
@[expose] def target (payment : OuterRadius retained extra) :
    {value : Fraction.Rational //
      value = (payment.inner.val ^ 2) ^ payment.power.val / 4 ∧ 0 < value} := payment.2.2.2.1

/-- Read the one affine radius enclosing both the root bound and the saved infinity-domain payment. -/
@[expose] def radius (payment : OuterRadius retained extra) :
    {radius : Fraction.Rational //
      radius = max (Bounds.RootRadius.denseLargeSquareRadius curve.polynomial) (1 + payment.target.val⁻¹) ∧
      Bounds.RootRadius.denseLargeSquareRadius curve.polynomial ≤ radius ∧
      1 ≤ radius ∧ 1 ≤ radius * payment.target.val} := payment.2.2.2.2

end OuterRadius

end ReciprocalPreparation

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates
