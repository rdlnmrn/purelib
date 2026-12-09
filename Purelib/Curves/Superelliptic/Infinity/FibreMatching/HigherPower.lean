module

public import Purelib.Curves.Superelliptic.Infinity.FibreMatching.AffineSelection
import Purelib.Data.Fin.Bijection.Decomposition.Positions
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
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius
import Purelib.Curves.Superelliptic.Charts.Infinity.Map

open Purelib.RootIsolation.Residual

/-!
# Ordinary fibre matching for higher-power parameters

The retained component and native positions index affine selections and the resulting ordinary-owner bijection.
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

namespace ParameterRoots.Inputs

/-- Equal actual paired images identify the original component under either automatic higher-power payment branch.

The seed-only branch must be the genuine one-component case: the retained
higher-power root degree excludes its reciprocal alternative. The mixed
branch uses the original retained leading-power movement and source gaps.
-/
private theorem component_eq_of_images_paid
    {movementStart : Nat} (radius : ParameterRadius retained movementStart)
    (payment : OuterRadius retained radius.extraWidths) (payment_eq : payment = radius.payment)
    (point : Canonical) (outside : payment.radius.val ^ 2 ≤ normSq point) (requested : Nat)
    (roots : payment.ParameterRoots point outside requested) (inputs : roots.Inputs)
    (first last : Fin prepared.components.components.length)
    (firstPosition : Fin (prepared.components.component first).2.labels.length)
    (lastPosition : Fin (prepared.components.component last).2.labels.length)
    (bases : NamedEquivalent
      (charts.image first (roots.parameter (roots.nativeIndex first firstPosition)) (inputs.get first firstPosition)
        (roots.apart (roots.nativeIndex first firstPosition))).1.name
      (charts.image last (roots.parameter (roots.nativeIndex last lastPosition)) (inputs.get last lastPosition)
        (roots.apart (roots.nativeIndex last lastPosition))).1.name)
    (values : NamedEquivalent
      (charts.image first (roots.parameter (roots.nativeIndex first firstPosition)) (inputs.get first firstPosition)
        (roots.apart (roots.nativeIndex first firstPosition))).2.name
      (charts.image last (roots.parameter (roots.nativeIndex last lastPosition)) (inputs.get last lastPosition)
        (roots.apart (roots.nativeIndex last lastPosition))).2.name) : first = last := by
  cases payment_eq
  cases radius with
  | inl seed =>
      rcases seed.property with divisorOne | baseOne
      · exact prepared.components.component_eq_of_ramification_one divisorOne first last
      · have higher : 2 ≤ curve.infinityBasePower :=
          (congrArg (fun value : Nat => 2 ≤ value) roots.degree.property).mp roots.degreeTwo
        have impossible : 2 ≤ 1 := (congrArg (fun value : Nat => 2 ≤ value) baseOne).mp higher
        exact (Nat.not_succ_le_self 1 impossible).elim
  | inr aligned =>
      exact component_eq_of_images (movement := aligned.movement) (additional := aligned.additional)
        aligned.radius point outside requested roots inputs
        first last firstPosition lastPosition bases values

/-- Equal paired images identify their same retained component and bounded native occurrence. -/
private theorem position_eq_of_images
    {movementStart : Nat} (radius : ParameterRadius retained movementStart)
    (payment : OuterRadius retained radius.extraWidths) (payment_eq : payment = radius.payment)
    (point : Canonical) (outside : payment.radius.val ^ 2 ≤ normSq point) (requested : Nat)
    (roots : payment.ParameterRoots point outside requested) (inputs : roots.Inputs)
    (first last : prepared.components.decomposition.Position)
    (bases : NamedEquivalent
      (charts.image first.1 (roots.parameter (roots.nativeIndex first.1 first.2)) (inputs.get first.1 first.2)
        (roots.apart (roots.nativeIndex first.1 first.2))).1.name
      (charts.image last.1 (roots.parameter (roots.nativeIndex last.1 last.2)) (inputs.get last.1 last.2)
        (roots.apart (roots.nativeIndex last.1 last.2))).1.name)
    (values : NamedEquivalent
      (charts.image first.1 (roots.parameter (roots.nativeIndex first.1 first.2)) (inputs.get first.1 first.2)
        (roots.apart (roots.nativeIndex first.1 first.2))).2.name
      (charts.image last.1 (roots.parameter (roots.nativeIndex last.1 last.2)) (inputs.get last.1 last.2)
        (roots.apart (roots.nativeIndex last.1 last.2))).2.name) : first = last := by
  rcases first with ⟨first, firstPosition⟩
  rcases last with ⟨last, lastPosition⟩
  have componentsSame := component_eq_of_images_paid radius payment payment_eq point outside requested roots inputs
    first last firstPosition lastPosition bases values
  cases componentsSame
  have indicesSame := roots.index_eq_of_images first (roots.nativeIndex first firstPosition)
    (roots.nativeIndex first lastPosition) (inputs.get first firstPosition) (inputs.get first lastPosition) bases values
  have positionsSame : firstPosition = lastPosition := Fin.ext
    (congrArg (fun index : Fin roots.degree.val.value => index.val) indicesSame)
  exact congrArg (fun position : Fin (prepared.components.component first).2.labels.length =>
    (⟨first, position⟩ : prepared.components.decomposition.Position)) positionsSame

end ParameterRoots.Inputs

namespace ParameterRoots

variable {payment : OuterRadius retained extra} {point : Canonical}
  {outside : payment.radius.val ^ 2 ≤ normSq point} {requested : Nat}

/-- The shared actual selection view at one original higher-power component/native occurrence. -/
@[expose] def Entry (roots : payment.ParameterRoots point outside requested) (inputs : roots.Inputs)
    (radicand : Canonical) (nonzero : radicand ≠ 0)
    (ordinary : Preparation.Prepared nonzero curve.rootDegree curve.sheetsAtLeastTwo)
    (family : CoherentRoot.Family ordinary.isolation.tracks) (outputs : ordinary.Outputs family)
    (localized : Global.Assignment.Preparation
      (Power.Isolation.isolationInput nonzero curve.rootDegree curve.sheetsAtLeastTwo))
    (position : prepared.components.decomposition.Position) :=
  AffineSelection curve point (roots.parameter (roots.nativeIndex position.1 position.2))
    (roots.apart (roots.nativeIndex position.1 position.2)) (inputs.get position.1 position.2).geometric
    radicand nonzero ordinary family outputs localized

/-- Cached original positions, shared quotient programs and actual selected ordinary-owner bijection. -/
@[expose] def FibreMatching (roots : payment.ParameterRoots point outside requested) (inputs : roots.Inputs)
    (radicand : Canonical) (nonzero : radicand ≠ 0)
    (ordinary : Preparation.Prepared nonzero curve.rootDegree curve.sheetsAtLeastTwo)
    (family : CoherentRoot.Family ordinary.isolation.tracks) (outputs : ordinary.Outputs family) :=
  (positions : prepared.components.decomposition.Positions) ×
    (localized : AffineSelection.Localization curve radicand nonzero ordinary) ×
      (_divisions : DependentVector (fun index : Fin roots.degree.val.value =>
        ParameterDivision curve point (roots.parameter index) (roots.apart index))) ×
        (entries : DependentVector (fun label : Fin sheets =>
          Entry roots inputs radicand nonzero ordinary family outputs localized.val (positions.get label))) ×
          {matching : Data.Fin.Bijection sheets sheets // ∀ label,
            matching.forward label = AffineSelection.owner (entries.get label)}

/-- Match actual higher-power inputs through the same value-consuming backend used by genuine reciprocal inputs. -/
def prepareFibreMatching (curve : Curve sheets) (prepared : RootProducts curve)
    (charts : ComponentCoordinates prepared) {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (retained : ReciprocalPreparation charts rows start) {movementStart : Nat}
    (radius : ParameterRadius retained movementStart)
    (payment : OuterRadius retained radius.extraWidths) (payment_eq : payment = radius.payment)
    (point : Canonical) (outside : payment.radius.val ^ 2 ≤ normSq point) (requested : Nat)
    (roots : payment.ParameterRoots point outside requested) (inputs : roots.Inputs)
    (radicand : Canonical) (radicand_eq : radicand = curve.polynomial.eval point) (nonzero : radicand ≠ 0)
    (ordinary : Preparation.Prepared nonzero curve.rootDegree curve.sheetsAtLeastTwo)
    (family : CoherentRoot.Family ordinary.isolation.tracks) (outputs : ordinary.Outputs family) :
    FibreMatching roots inputs radicand nonzero ordinary family outputs := by
  let positions := prepared.components.decomposition.preparePositions
  let rootCount := roots.degree.val.value
  let localized := ordinary.localization
  let divisions := DependentVector.ofFn (fun index : Fin rootCount =>
    let input := roots.parameter index
    let apart := roots.apart index
    let pointBase := base_equivalent payment point outside requested roots index
    prepareParameterDivision curve point input apart ((preparedBase_equivalent curve input apart).symm.trans pointBase))
  let pointValue := NamedEquivalent.transport
    rfl
    (congrArg (fun value : Canonical => (CoherentNamed.Coherence.exact value).name) radicand_eq.symm)
    (Horner.polynomialEval_exact curve.polynomial point)
  let entries := positions.mapValues
    (target := fun _label located =>
      Entry roots inputs radicand nonzero ordinary family outputs localized located.val)
    (fun _label located =>
      let position := located.val
      let index := roots.nativeIndex position.1 position.2
      let actualCoordinates := charts.coordinates position.1
      let preparation := inputs.preparation position.1 position.2
      let output := preparation.samples
      let unit := Progressive.InputPreparation.geometric actualCoordinates (roots.parameter index) preparation
      have sameUnit : unit = output.geometric :=
        Progressive.InputPreparation.geometric_eq actualCoordinates (roots.parameter index) preparation
      have residual : UnitResidual curve (roots.parameter index) unit := by
        intro stage
        exact (congrArg (fun stream : GeometricApproximation => normSq (stream.sample stage ^ sheets -
          (curve.infinityPolynomial curve.infinityBasePower).eval ((roots.parameter index).sample stage)))
            sameUnit).trans_le (output.sample_power_residual stage)
      let entry := prepareAffineSelectionValues curve point (roots.parameter index) (roots.apart index) unit
        residual radicand nonzero ordinary family outputs localized rfl pointValue (divisions.get index)
      Eq.mp (congrArg (fun stream : GeometricApproximation =>
        AffineSelection curve point (roots.parameter index) (roots.apart index) stream radicand nonzero
          ordinary family outputs localized) sameUnit) entry)
  let forward := fun label : Fin sheets => AffineSelection.owner (entries.get label)
  have injective : Function.Injective forward := by
    intro first last same
    have images := AffineSelection.images_of_owner_eq (entries.get first) (entries.get last) same
    have positionsSame := Inputs.position_eq_of_images radius payment payment_eq point outside requested
      roots inputs (positions.get first) (positions.get last) images.1 images.2
    exact (positions.read_get first).symm.trans
      ((congrArg prepared.components.decomposition.read positionsSame).trans (positions.read_get last))
  let matching := Data.Fin.Bijection.ofInjectiveEndomap forward injective
  exact ⟨positions, ⟨localized, rfl⟩, divisions, entries, ⟨matching, fun _ => rfl⟩⟩

namespace FibreMatching

variable {roots : payment.ParameterRoots point outside requested} {inputs : roots.Inputs}
  {radicand : Canonical} {nonzero : radicand ≠ 0}
  {ordinary : Preparation.Prepared nonzero curve.rootDegree curve.sheetsAtLeastTwo}
  {family : CoherentRoot.Family ordinary.isolation.tracks} {outputs : ordinary.Outputs family}

/-- Read the original stored label-to-position cache. -/
def positions (matching : FibreMatching roots inputs radicand nonzero ordinary family outputs) :
    prepared.components.decomposition.Positions := matching.1

/-- Read the same original ordinary localization view. -/
def localized (matching : FibreMatching roots inputs radicand nonzero ordinary family outputs) :
    AffineSelection.Localization curve radicand nonzero ordinary := matching.2.1

/-- Read one actual quotient cache at its same original higher-power parameter index. -/
def division (matching : FibreMatching roots inputs radicand nonzero ordinary family outputs)
    (index : Fin roots.degree.val.value) :
    ParameterDivision curve point (roots.parameter index) (roots.apart index) := matching.2.2.1.get index

/-- Read the same actual selected entry at one original label's stored position. -/
def get (matching : FibreMatching roots inputs radicand nonzero ordinary family outputs) (label : Fin sheets) :
    Entry roots inputs radicand nonzero ordinary family outputs matching.localized.val (matching.positions.get label) :=
  matching.2.2.2.1.get label

/-- Read the original actual finite ordinary-owner bijection. -/
def bijection (matching : FibreMatching roots inputs radicand nonzero ordinary family outputs) :
    Data.Fin.Bijection sheets sheets := matching.2.2.2.2.val

/-- The forward map reads exactly the original saved selection's ordinary owner. -/
theorem forward (matching : FibreMatching roots inputs radicand nonzero ordinary family outputs) (label : Fin sheets) :
    matching.bijection.forward label = AffineSelection.owner (matching.get label) := matching.2.2.2.2.property label

/-- The same original component/native image has the supplied affine point as its base. -/
def base_equivalent (matching : FibreMatching roots inputs radicand nonzero ordinary family outputs)
    (label : Fin sheets) :
    NamedEquivalent
      (charts.image (matching.positions.get label).1
        (roots.parameter (roots.nativeIndex (matching.positions.get label).1 (matching.positions.get label).2))
        (inputs.get (matching.positions.get label).1 (matching.positions.get label).2)
        (roots.apart (roots.nativeIndex (matching.positions.get label).1 (matching.positions.get label).2))).1.name
      (CoherentNamed.Coherence.exact point).name :=
  NamedEquivalent.transport
    (congrArg (fun image : CoherentNamed × CoherentNamed => image.1.name)
      (AffineSelection.image (matching.get label)).property)
    rfl
    (AffineSelection.baseEquivalent (matching.get label))

/-- The same original image y agrees with its matched actual ordinary Family output. -/
def value_equivalent (outputs : ordinary.Outputs family)
    (matching : FibreMatching roots inputs radicand nonzero ordinary family outputs) (label : Fin sheets) :
    NamedEquivalent
      (charts.image (matching.positions.get label).1
        (roots.parameter (roots.nativeIndex (matching.positions.get label).1 (matching.positions.get label).2))
        (inputs.get (matching.positions.get label).1 (matching.positions.get label).2)
        (roots.apart (roots.nativeIndex (matching.positions.get label).1 (matching.positions.get label).2))).2.name
      (outputs.get (matching.bijection.forward label)).val.toApproximation.toNamed :=
  NamedEquivalent.transport
    (congrArg (fun image : CoherentNamed × CoherentNamed => image.2.name)
      (AffineSelection.image (matching.get label)).property)
    (congrArg (fun owner : Fin sheets => (outputs.get owner).val.toApproximation.toNamed) (matching.forward label).symm)
    ((AffineSelection.valueEquivalent (matching.get label)).trans
      (AffineSelection.outputEquivalent (matching.get label)))

end FibreMatching

end ParameterRoots

end Matching

end OuterRadius

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

end
