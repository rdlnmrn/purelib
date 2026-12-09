module

public import Purelib.Curves.Superelliptic.Infinity.FibreMatching.AffineSelection
import Purelib.Curves.Superelliptic.Basic
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Dependent
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.RootContinuation.CoherentRoot.Family
import Purelib.RootIsolation.Power.Isolation
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
import Purelib.RootIsolation.Residual.Global.Assignment

open Purelib.RootIsolation.Residual

/-!
# Retained reciprocal fibre matching

A reciprocal fibre matching retains its shared quotient and the ordinary
selection of every original component occurrence.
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
open Purelib.Polynomial
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.RootIsolation
open Purelib.RootIsolation.Progressive.Power.Frame
open Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates (Progressive)
open Purelib.Riemann.RootContinuation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Arithmetic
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

section Matching

attribute [local irreducible] ParameterDivision AffineSelection

namespace ReciprocalInputs

variable {payment : OuterRadius retained extra} {point : Canonical}
  {outside : payment.radius.val ^ 2 ≤ normSq point} {one : curve.infinityBasePower = 1}

/-- The shared actual selection view at one original reciprocal component occurrence. -/
@[expose] def Entry (inputs : payment.ReciprocalInputs point outside one)
    (radicand : Canonical) (nonzero : radicand ≠ 0)
    (ordinary : Preparation.Prepared nonzero curve.rootDegree curve.sheetsAtLeastTwo)
    (family : CoherentRoot.Family ordinary.isolation.tracks) (outputs : ordinary.Outputs family)
    (localized : Global.Assignment.Preparation
      (Power.Isolation.isolationInput nonzero curve.rootDegree curve.sheetsAtLeastTwo))
    (component : Fin prepared.components.components.length) :=
  AffineSelection curve point inputs.parameter.val inputs.apart (inputs.get component).geometric
    radicand nonzero ordinary family outputs localized

/-- One shared reciprocal-parameter quotient cache and actual selections for every original component.

The source of the retained bijection is the actual component occurrence
count. The native packet at each such occurrence has length one; its
parameter is the original saved reciprocal, not a fabricated root bank.
-/
@[expose] def FibreMatching (inputs : payment.ReciprocalInputs point outside one)
    (radicand : Canonical) (nonzero : radicand ≠ 0)
    (ordinary : Preparation.Prepared nonzero curve.rootDegree curve.sheetsAtLeastTwo)
    (family : CoherentRoot.Family ordinary.isolation.tracks) (outputs : ordinary.Outputs family) :=
  (localized : AffineSelection.Localization curve radicand nonzero ordinary) ×
    (_division : ParameterDivision curve point inputs.parameter.val inputs.apart) ×
      (entries : DependentVector (fun component : Fin prepared.components.components.length =>
        Entry inputs radicand nonzero ordinary family outputs localized.val component)) ×
        {matching : Data.Fin.Bijection prepared.components.components.length sheets // ∀ component,
          matching.forward component = AffineSelection.owner (entries.get component)}

end ReciprocalInputs

end Matching

end OuterRadius

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

end
