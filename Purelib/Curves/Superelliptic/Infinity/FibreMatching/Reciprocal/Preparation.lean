module

public import Purelib.Curves.Superelliptic.Infinity.FibreMatching.Reciprocal.Entries
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Vector.Dependent
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.RootContinuation.CoherentRoot.Family
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Curves.Superelliptic.Basic
import Purelib.RootIsolation.Power.Isolation
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.Geometric
import Purelib.RootIsolation.Residual.Global.Assignment
import Purelib.Approximation.Gaussian.Geometric.Apart
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Search
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius
import Purelib.Curves.Superelliptic.Charts.Infinity.Map

open Purelib.RootIsolation.Residual

/-!
# Preparation of reciprocal fibre matching

The retained reciprocal and component programs determine the original
ordinary-owner bijection.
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

/-- Match actual reciprocal-branch component images to one supplied original ordinary root bank.

The saved reciprocal and original component outputs are reused as values.
One shared quotient cache and exact-point comparison precede all entry
callbacks. Actual quotient/source separation proves owner injectivity before
the original component-count equality is used to construct a finite inverse.
-/
def prepareFibreMatching (curve : Curve sheets) (prepared : RootProducts curve)
    (charts : ComponentCoordinates prepared) {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (retained : ReciprocalPreparation charts rows start) (payment : OuterRadius retained extra)
    (point : Canonical) (outside : payment.radius.val ^ 2 ≤ normSq point) (one : curve.infinityBasePower = 1)
    (inputs : payment.ReciprocalInputs point outside one)
    (radicand : Canonical) (radicand_eq : radicand = curve.polynomial.eval point) (nonzero : radicand ≠ 0)
    (ordinary : Preparation.Prepared nonzero curve.rootDegree curve.sheetsAtLeastTwo)
    (family : CoherentRoot.Family ordinary.isolation.tracks) (outputs : ordinary.Outputs family) :
    FibreMatching inputs radicand nonzero ordinary family outputs := by
  let input := inputs.parameter.val
  let apart := inputs.apart
  let exactPoint := GeometricApproximation.exact point
  let exactApart := GeometricApproximation.exactPossibleApart point (payment.reciprocal_bound outside).1
  have reciprocalSamples : ∀ stage, input.sample stage = 1 / exactPoint.sample stage := by
    intro stage
    exact (congrArg (fun source : GeometricApproximation => source.sample stage) inputs.parameter.property).trans
      (exactPoint.reciprocal_sample exactApart stage)
  let pointBase := (base_equivalent_of_reciprocal curve one exactPoint exactApart input apart reciprocalSamples).trans
    (Polynomial.Approximation.Gaussian.Evaluation.Geometric.exact_equivalent point).symm
  have division : ParameterDivision curve point input apart :=
    prepareParameterDivision curve point input apart pointBase
  let localized : AffineSelection.Localization curve radicand nonzero ordinary := ⟨ordinary.localization, rfl⟩
  have pointValue : AffineSelection.PointValue curve point radicand := NamedEquivalent.transport
    rfl
    (congrArg (fun value : Canonical => (CoherentNamed.Coherence.exact value).name) radicand_eq.symm)
    (Horner.polynomialEval_exact curve.polynomial point)
  let componentCount := prepared.components.components.length
  have entries : DependentVector (fun component : Fin componentCount =>
      Entry inputs radicand nonzero ordinary family outputs localized.val component) :=
    DependentVector.ofFn (fun component : Fin componentCount =>
    let actualCoordinates := charts.coordinates component
    let preparation := inputs.preparation component
    let output := preparation.samples
    let unit := Progressive.InputPreparation.geometric actualCoordinates input preparation
    have sameUnit : unit = output.geometric :=
      Progressive.InputPreparation.geometric_eq actualCoordinates input preparation
    have residual : UnitResidual curve input unit := by
      intro stage
      exact (congrArg (fun stream : GeometricApproximation => normSq (stream.sample stage ^ sheets -
        (curve.infinityPolynomial curve.infinityBasePower).eval (input.sample stage))) sameUnit).trans_le
          (output.sample_power_residual stage)
    let entry := prepareAffineSelectionValues curve point input apart unit residual
      radicand nonzero ordinary family outputs localized.val localized.property pointValue division
    Eq.mp (congrArg (fun stream : GeometricApproximation =>
      AffineSelection curve point input apart stream radicand nonzero ordinary family outputs localized.val)
        sameUnit) entry)
  let owner := fun component : Fin componentCount => AffineSelection.owner (entries.get component)
  have ownerInjective : Function.Injective owner := by
    intro first last same
    have images := AffineSelection.images_of_owner_eq (entries.get first) (entries.get last) same
    exact inputs.component_eq_of_values (input.prepared apart) (input.preparedApart apart) first last images.2
  have count_eq : componentCount = sheets :=
    (Nat.mul_one componentCount).symm.trans
      ((congrArg (fun power : Nat => componentCount * power) one).symm.trans prepared.components.ramification_balance)
  let ordinalOwner := fun ordinal : Fin sheets => owner (Fin.cast count_eq.symm ordinal)
  have ordinalInjective : Function.Injective ordinalOwner := by
    intro first last same
    have componentSame := ownerInjective same
    exact Fin.ext (congrArg (fun component : Fin componentCount => component.val) componentSame)
  let endomap := Data.Fin.Bijection.ofInjectiveEndomap ordinalOwner ordinalInjective
  let matching := Data.Fin.Bijection.comp endomap (Data.Fin.Bijection.cast count_eq)
  have matching_forward : ∀ component, matching.forward component = owner component := by
    intro component
    change owner (Fin.cast count_eq.symm ((Data.Fin.Bijection.cast count_eq).forward component)) = owner component
    exact congrArg owner
      ((congrArg (fun ordinal : Fin sheets => Fin.cast count_eq.symm ordinal)
        (Data.Fin.Bijection.cast_forward count_eq component)).trans (Fin.ext rfl))
  exact ⟨localized, division, entries, ⟨matching, matching_forward⟩⟩

end ReciprocalInputs

end Matching

end OuterRadius

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

end
