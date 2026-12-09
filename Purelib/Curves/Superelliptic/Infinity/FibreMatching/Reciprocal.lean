module

public import Purelib.Curves.Superelliptic.Infinity.FibreMatching.Reciprocal.Preparation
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
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Curves.Superelliptic.Charts.Infinity.Map

open Purelib.RootIsolation.Residual

/-!
# Readings of reciprocal fibre matching

Read the cached ordinary selections and their original affine image comparisons.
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

namespace FibreMatching

variable {inputs : payment.ReciprocalInputs point outside one}
  {radicand : Canonical} {nonzero : radicand ≠ 0}
  {ordinary : Preparation.Prepared nonzero curve.rootDegree curve.sheetsAtLeastTwo}
  {family : CoherentRoot.Family ordinary.isolation.tracks} {outputs : ordinary.Outputs family}

/-- Read the same original ordinary localization view. -/
def localized (matching : FibreMatching inputs radicand nonzero ordinary family outputs) :
    AffineSelection.Localization curve radicand nonzero ordinary := matching.1

/-- Read the one actual shared reciprocal-parameter quotient cache. -/
def division (matching : FibreMatching inputs radicand nonzero ordinary family outputs) :
    ParameterDivision curve point inputs.parameter.val inputs.apart := matching.2.1

/-- Read the same actual component image, y program and stored ordinary selection. -/
def get (matching : FibreMatching inputs radicand nonzero ordinary family outputs)
    (component : Fin prepared.components.components.length) :
    Entry inputs radicand nonzero ordinary family outputs matching.localized.val component :=
  matching.2.2.1.get component

/-- Read the actual finite component-to-ordinary-owner bijection. -/
def bijection (matching : FibreMatching inputs radicand nonzero ordinary family outputs) :
    Data.Fin.Bijection prepared.components.components.length sheets := matching.2.2.2.val

/-- The forward map reads exactly the same cached ordinary selection. -/
theorem forward (matching : FibreMatching inputs radicand nonzero ordinary family outputs)
    (component : Fin prepared.components.components.length) :
    matching.bijection.forward component = AffineSelection.owner (matching.get component) :=
  matching.2.2.2.property component

/-- The original reciprocal component image recovers the actual supplied affine point. -/
def base_equivalent (matching : FibreMatching inputs radicand nonzero ordinary family outputs)
    (component : Fin prepared.components.components.length) :
    NamedEquivalent (charts.image component inputs.parameter.val (inputs.get component) inputs.apart).1.name
      (CoherentNamed.Coherence.exact point).name :=
  NamedEquivalent.transport
    (congrArg (fun image : CoherentNamed × CoherentNamed => image.1.name)
      (AffineSelection.image (matching.get component)).property)
    rfl
    (AffineSelection.baseEquivalent (matching.get component))

/-- The original reciprocal image y agrees with its matched actual ordinary Family output. -/
def value_equivalent (outputs : ordinary.Outputs family)
    (matching : FibreMatching inputs radicand nonzero ordinary family outputs)
    (component : Fin prepared.components.components.length) :
    NamedEquivalent (charts.image component inputs.parameter.val (inputs.get component) inputs.apart).2.name
      (outputs.get (matching.bijection.forward component)).val.toApproximation.toNamed :=
  NamedEquivalent.transport
    (congrArg (fun image : CoherentNamed × CoherentNamed => image.2.name)
      (AffineSelection.image (matching.get component)).property)
    (congrArg (fun owner : Fin sheets => (outputs.get owner).val.toApproximation.toNamed)
      (matching.forward component).symm)
    ((AffineSelection.valueEquivalent (matching.get component)).trans
      (AffineSelection.outputEquivalent (matching.get component)))

end FibreMatching

end ReciprocalInputs

end Matching

end OuterRadius

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

end
