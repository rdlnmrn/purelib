module

public import Purelib.Curves.Superelliptic.Infinity.Coordinates.Powers
public import Purelib.Curves.Superelliptic.Infinity.Reciprocal
public import Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Products
public import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial
import Purelib.Curves.Superelliptic.Basic
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
import Purelib.Approximation.Gaussian.Geometric.Apart
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Fin.Bijection.Decomposition.Positions
import Purelib.RootIsolation.Exact.Basic
import Purelib.Approximation.Gaussian.Name.Coherent.Division.Power
import Purelib.Curves.Superelliptic.Charts.Infinity.Map
import Purelib.Curves.Superelliptic.Infinity.Reciprocal.OuterRadius.Parameters

/-!
# Genuine reciprocal parameter inputs

The one-power branch retains its original reciprocal stream, component input
caches and source-separation proofs without a higher-root bank.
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

/-- The actual one-power reciprocal source lies in every original component inverse-coordinate box. -/
theorem reciprocal_input_inside (payment : OuterRadius retained extra) {point : Canonical}
    (outside : payment.radius.val ^ 2 ≤ normSq point) (one : curve.infinityBasePower = 1)
    (parameter : {value : GeometricApproximation // value =
      (GeometricApproximation.exact point).reciprocal
        (GeometricApproximation.exactPossibleApart point (payment.reciprocal_bound outside).1)})
    (component : Fin prepared.components.components.length) (stage : Nat) :
    (charts.coordinates component).box.Contains (parameter.val.sample stage) := by
  have sample : parameter.val.sample stage = point⁻¹ :=
    (congrArg (fun value : GeometricApproximation => value.sample stage) parameter.property).trans
      (((GeometricApproximation.exact point).reciprocal_sample_inv
        (GeometricApproximation.exactPossibleApart point (payment.reciprocal_bound outside).1) stage).trans
          (congrArg (fun value : Canonical => value⁻¹) (GeometricApproximation.exact_sample point stage)))
  exact Eq.mpr (congrArg (fun value : Canonical => (charts.coordinates component).box.Contains value) sample)
    ((retained.seed component).domain_refines.contains
      (payment.reciprocal_inside one outside component).contains)

/-- One genuine reciprocal source and all saved component outputs over that same original source.

The actual input and reciprocal programs are retained before component
callbacks. Each saved component entry also retains its numerical source
context and original sample family. This branch does not construct a
power-root isolation or impose a degree-two premise when the base power is one.
-/
@[expose] def ReciprocalInputs (payment : OuterRadius retained extra) (point : Canonical)
    (outside : payment.radius.val ^ 2 ≤ normSq point) (one : curve.infinityBasePower = 1) :=
  (parameter : {value : GeometricApproximation // value =
    (GeometricApproximation.exact point).reciprocal
      (GeometricApproximation.exactPossibleApart point (payment.reciprocal_bound outside).1)}) ×
    (_apart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation parameter.val.toApproximation).name.process) ×
      DependentVector (fun component : Fin prepared.components.components.length =>
        Coordinates.Progressive.InputPreparation (charts.coordinates component) parameter.val
          (reciprocal_input_inside payment outside one parameter component))

/-- Retain one reciprocal parameter and prepare every original component input from that same value.

The original exact input, reciprocal and apartness precede all component
callbacks. Each callback returns its full input preparation, retaining the
source polynomial, separation and displaced stream before stage queries.
-/
def prepareReciprocalInputs (prepared : RootProducts curve) (charts : ComponentCoordinates prepared)
    (rows : curve.RowPolynomials coefficients) (retained : ReciprocalPreparation charts rows start)
    (payment : OuterRadius retained extra) (point : Canonical)
    (outside : payment.radius.val ^ 2 ≤ normSq point) (one : curve.infinityBasePower = 1) :
    payment.ReciprocalInputs point outside one :=
  let input := GeometricApproximation.exact point
  let apart := GeometricApproximation.exactPossibleApart point (payment.reciprocal_bound outside).1
  let parameter : {value : GeometricApproximation // value = input.reciprocal apart} :=
    ⟨input.reciprocal apart, rfl⟩
  let parameterApart := input.reciprocal_possibleApart_of_samples apart parameter.val (input.reciprocal_sample apart)
  let polynomial := retained.polynomial
  let actualDegree := curve.rootDegree
  let actualSite := charts.site.val
  let componentCount := prepared.components.components.length
  let outputs := DependentVector.ofFn (fun component : Fin componentCount =>
    let actualRealization := charts.realization component
    let actualCoordinates := charts.coordinates component
    let actualAmbient := actualRealization.val.1
    Coordinates.Progressive.prepareInput polynomial.val polynomial.property actualDegree actualSite actualAmbient
      actualCoordinates parameter.val (reciprocal_input_inside payment outside one parameter component))
  ⟨parameter, parameterApart, outputs⟩

namespace ReciprocalInputs

variable {payment : OuterRadius retained extra} {point : Canonical}
  {outside : payment.radius.val ^ 2 ≤ normSq point} {one : curve.infinityBasePower = 1}

/-- Read the one same actual reciprocal parameter before any component lookup. -/
@[expose] def parameter (inputs : payment.ReciprocalInputs point outside one) := inputs.1

/-- Read the original candidate apartness of the same retained reciprocal stream. -/
@[expose] def apart (inputs : payment.ReciprocalInputs point outside one) := inputs.2.1

/-- Read the input preparation retained over the same reciprocal at one component occurrence. -/
@[expose] def preparation (inputs : payment.ReciprocalInputs point outside one)
    (component : Fin prepared.components.components.length) :
    Coordinates.Progressive.InputPreparation (charts.coordinates component) inputs.parameter.val
      (reciprocal_input_inside payment outside one inputs.parameter component) :=
  DependentVector.get inputs.2.2 component

/-- Read the actual saved unit output over the same reciprocal at one original component occurrence. -/
@[expose] def get (inputs : payment.ReciprocalInputs point outside one)
    (component : Fin prepared.components.components.length) :
    (charts.coordinates component).Progressive inputs.parameter.val
      (reciprocal_input_inside payment outside one inputs.parameter component) :=
  (inputs.preparation component).samples

/-- The matched original leading-root owners of distinct actual component packets are distinct. -/
private theorem baseOwner_injective : Function.Injective (baseOwner prepared) := by
  intro first last same
  have labelsSame : baseLabel prepared first = baseLabel prepared last := prepared.matching.forward_injective same
  let firstPosition : prepared.components.decomposition.Position :=
    ⟨first, ⟨0, (prepared.components.component first).2.labels_positive⟩⟩
  let lastPosition : prepared.components.decomposition.Position :=
    ⟨last, ⟨0, (prepared.components.component last).2.labels_positive⟩⟩
  have firstRead : prepared.components.decomposition.read firstPosition = baseLabel prepared first :=
    (prepared.components.component first).2.first
  have lastRead : prepared.components.decomposition.read lastPosition = baseLabel prepared last :=
    (prepared.components.component last).2.first
  have positionsSame := prepared.components.decomposition.read_injective
    (firstRead.trans (labelsSame.trans lastRead.symm))
  exact congrArg (fun position : prepared.components.decomposition.Position => position.1) positionsSame

/-- Distinct actual component sources have the positive separation of their same original leading isolation. -/
private theorem source_separated (first last : Fin prepared.components.components.length) (different : first ≠ last) :
    (charts.realization first).val.2.1.initial.box.Separated (charts.realization last).val.2.1.initial.box := by
  have ownersDifferent : baseOwner prepared first ≠ baseOwner prepared last :=
    fun equal => different (baseOwner_injective equal)
  have original := prepared.frame.isolation.trackAt_pairwiseSeparated
    (Fin.cast (Power.Gaussian.rootPolynomial_degree curve.polynomial.leadingCoeff curve.rootDegree).symm
      (@baseOwner sheets _ curve (Curve.defaultBounds curve) prepared first))
    (Fin.cast (Power.Gaussian.rootPolynomial_degree curve.polynomial.leadingCoeff curve.rootDegree).symm
      (@baseOwner sheets _ curve (Curve.defaultBounds curve) prepared last)) (by
      intro equal
      exact ownersDifferent (Fin.ext (congrArg (fun index => index.val) equal)))
  exact Eq.mpr (congrArg₂ (fun firstBox lastBox => firstBox.Separated lastBox)
    (charts.realization first).property (charts.realization last).property) original

/-- Equal actual y quotients in the reciprocal branch identify the original component occurrence.

The same supplied division-safe parameter and its original power count
cancel both quotients. The original source-owner separation then excludes
distinct retained components, including when every component is a singleton.
-/
theorem component_eq_of_values (inputs : payment.ReciprocalInputs point outside one)
    (parameter : CoherentNamed) (apart : Name.Basic.Named.Apart parameter.name)
    (first last : Fin prepared.components.components.length)
    (same : NamedEquivalent
      (valueOfParameter curve parameter apart (inputs.get first).value).name
      (valueOfParameter curve parameter apart (inputs.get last).value).name) : first = last := by
  if equal : first = last then exact equal else
    have units := CoherentNamed.divPower.numerators_of_equivalent
      (inputs.get first).value (inputs.get last).value parameter apart curve.infinityRootPower same
    exact (Power.Track.Neighborhood.Coordinates.Progressive.values_not_equivalent_of_source_separated
      (inputs.get first) (inputs.get last) (source_separated first last equal) units).elim

end ReciprocalInputs

end OuterRadius

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

end
