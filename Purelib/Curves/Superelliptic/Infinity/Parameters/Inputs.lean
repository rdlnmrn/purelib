module

public import Purelib.Curves.Superelliptic.Infinity.Parameters.Bounds
public import Purelib.Curves.Superelliptic.Infinity.Parameters.Radius
import Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Products
import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial
import Purelib.Curves.Superelliptic.Basic
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
import Purelib.Approximation.Gaussian.Geometric.Apart
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Curves.Superelliptic.Charts.Infinity.Injectivity
import Purelib.Approximation.Gaussian.Name.Coherent.Power

/-!
# Native parameter-root input banks

The retained root bank materializes every original component/native input
once. Paired image comparisons retain both supplied output owners.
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

namespace ParameterRoots

variable {payment : OuterRadius retained extra} {point : Canonical}
  {outside : payment.radius.val ^ 2 ≤ normSq point} {requested : Nat}

/-- Transport an original component's bounded native position to the same original parameter-root index.

Only the two retained dimension equations are used. This identifies the
ordered occurrence, not an unproved relation between its affine sheet and
the original leading-root action label at that position.
-/
@[expose] def nativeIndex (roots : payment.ParameterRoots point outside requested)
    (component : Fin prepared.components.components.length)
    (position : Fin (prepared.components.component component).2.labels.length) : Fin roots.degree.val.value :=
  Fin.cast roots.degree.property.symm (Fin.cast (prepared.components.component_length component) position)

/-- Prepared original input context at every component and native parameter-root occurrence.

The same parameter roots, inverse coordinate banks and bounded positions
remain indices. Each saved entry retains its numerical source context and
original progressive samples before a later stage is requested.
-/
abbrev Inputs (roots : payment.ParameterRoots point outside requested) :=
  DependentVector (fun component : Fin prepared.components.components.length =>
    DependentVector (fun position : Fin (prepared.components.component component).2.labels.length =>
      Coordinates.Progressive.InputPreparation (charts.coordinates component)
        (roots.parameter (roots.nativeIndex component position))
        (roots.input_inside (roots.nativeIndex component position) component)))

/-- Prepare each original component input before its later sample observations.

The actual retained polynomial, observation and degree precede the component
callbacks. Each original coordinate bank and ambient precede its native
positions, whose order and multiplicity remain unchanged. The returned
entries retain preparation data rather than returning bare stage functions.
-/
def prepareInputs (prepared : RootProducts curve) (charts : ComponentCoordinates prepared)
    (rows : curve.RowPolynomials coefficients) (retained : ReciprocalPreparation charts rows start)
    (payment : OuterRadius retained extra) (point : Canonical)
    (outside : payment.radius.val ^ 2 ≤ normSq point) (requested : Nat)
    (roots : payment.ParameterRoots point outside requested) : roots.Inputs :=
  let polynomial := retained.polynomial
  let actualDegree := curve.rootDegree
  let actualSite := charts.site.val
  let componentCount := prepared.components.components.length
  DependentVector.ofFn (fun component : Fin componentCount =>
    let actualRealization := charts.realization component
    let actualCoordinates := charts.coordinates component
    let actualAmbient := actualRealization.val.1
    let positions := (prepared.components.component component).2.labels.length
    DependentVector.ofFn (fun position : Fin positions =>
      let index := roots.nativeIndex component position
      let actualInput := roots.parameter index
      Coordinates.Progressive.prepareInput polynomial.val polynomial.property actualDegree actualSite actualAmbient
        actualCoordinates actualInput (roots.input_inside index component)))

/-- An original progressive unit output over one retained parameter-root occurrence.

The component coordinate bank, parameter stream and its original all-stage
containment proof remain the exact indices of this type. This view adds no
preparation or data and preserves the original progressive output operations.
-/
@[expose] def UnitOutput (roots : payment.ParameterRoots point outside requested)
    (component : Fin prepared.components.components.length) (index : Fin roots.degree.val.value) :=
  (charts.coordinates component).Progressive (roots.parameter index) (roots.input_inside index component)

/-- Operational agreement of the base channels of two actual parameter-root images.

Both original progressive outputs and their independently retained parameter
apartness are supplied as values. The comparison is exactly the original
named agreement of the two base-channel programs, with both owners retained.
-/
@[expose] def BaseAgreement (roots : payment.ParameterRoots point outside requested)
    (first last : Fin prepared.components.components.length) (firstIndex lastIndex : Fin roots.degree.val.value)
    (firstOutput : roots.UnitOutput first firstIndex) (lastOutput : roots.UnitOutput last lastIndex) :=
  NamedEquivalent
    (charts.image first (roots.parameter firstIndex) firstOutput (roots.apart firstIndex)).1.name
    (charts.image last (roots.parameter lastIndex) lastOutput (roots.apart lastIndex)).1.name

/-- Operational agreement of the value channels of two actual parameter-root images.

The same parameter and progressive-output owners determine the original
quotient programs. This type retains their original named comparison rather
than identifying their programs or replacing either of their observations.
-/
@[expose] def ValueAgreement (roots : payment.ParameterRoots point outside requested)
    (first last : Fin prepared.components.components.length) (firstIndex lastIndex : Fin roots.degree.val.value)
    (firstOutput : roots.UnitOutput first firstIndex) (lastOutput : roots.UnitOutput last lastIndex) :=
  NamedEquivalent
    (charts.image first (roots.parameter firstIndex) firstOutput (roots.apart firstIndex)).2.name
    (charts.image last (roots.parameter lastIndex) lastOutput (roots.apart lastIndex)).2.name

/-- Equal actual paired images identify the same retained component on the internally paid outer frame.

The original quotient comparisons first identify the actual powered unit
names. Each independent unit stream stays in its internally selected
leading-power source box at every later paid index. Original positive
separation of those different source owners excludes cross-component
agreement; no component count or caller analytic gap is used.
-/
private theorem component_eq_of_images
    {movementStart : Nat} {powers : LeadingPowers charts} {movement : PowerPayments powers movementStart}
    {additional : Option (List Fraction.Rational)}
    (paidRadius : OuterRadius retained (some (combinedWidths movement.widths.val additional))) (affinePoint : Canonical)
    (affineOutside : paidRadius.radius.val ^ 2 ≤ normSq affinePoint) (rootRequested : Nat)
    (roots : paidRadius.ParameterRoots affinePoint affineOutside rootRequested)
    (first last : Fin prepared.components.components.length) (firstIndex lastIndex : Fin roots.degree.val.value)
    (firstOutput : roots.UnitOutput first firstIndex)
    (lastOutput : roots.UnitOutput last lastIndex)
    (bases : roots.BaseAgreement first last firstIndex lastIndex firstOutput lastOutput)
    (values : roots.ValueAgreement first last firstIndex lastIndex firstOutput lastOutput) : first = last := by
  if same : first = last then exact same else
    have powered := unit_powers_of_images curve
      ((roots.parameter firstIndex).prepared (roots.apart firstIndex))
      ((roots.parameter lastIndex).prepared (roots.apart lastIndex)) firstOutput.value lastOutput.value
      ((roots.parameter firstIndex).preparedApart (roots.apart firstIndex))
      ((roots.parameter lastIndex).preparedApart (roots.apart lastIndex)) bases values
    have firstInside : ∀ index, (movement.outputRequest first).stage ≤ index →
        (powers.frame.track (powers.owner first)).val.initial.box.Contains
          (firstOutput.geometric.sample index ^ curve.infinityBasePower) := by
      intro index later
      exact movement.sample_inside first paidRadius.inner.val paidRadius.inner.property.2.le
        (paidRadius.inner_le_extra (combinedWidths_movement (movement.width_member first)))
        (roots.parameter firstIndex) firstOutput
        (fun stage => roots.sample_box firstIndex stage) later
    have lastInside : ∀ index, (movement.outputRequest last).stage ≤ index →
        (powers.frame.track (powers.owner last)).val.initial.box.Contains
          (lastOutput.geometric.sample index ^ curve.infinityBasePower) := by
      intro index later
      exact movement.sample_inside last paidRadius.inner.val paidRadius.inner.property.2.le
        (paidRadius.inner_le_extra (combinedWidths_movement (movement.width_member last)))
        (roots.parameter lastIndex) lastOutput
        (fun stage => roots.sample_box lastIndex stage) later
    exact (RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.power_values_not_equivalent_of_separated
      firstOutput lastOutput curve.infinityBasePower (movement.outputRequest first).stage
      (movement.outputRequest last).stage
      (powers.frame.track (powers.owner first)).val.initial.box
      (powers.frame.track (powers.owner last)).val.initial.box firstInside lastInside
      (powers.sources_separated first last same) powered).elim

namespace Inputs

/-- Read the original input preparation retained at the same component and native position. -/
@[expose] def preparation {roots : payment.ParameterRoots point outside requested} (inputs : roots.Inputs)
    (component : Fin prepared.components.components.length)
    (position : Fin (prepared.components.component component).2.labels.length) :
    Coordinates.Progressive.InputPreparation (charts.coordinates component)
      (roots.parameter (roots.nativeIndex component position))
      (roots.input_inside (roots.nativeIndex component position) component) :=
  DependentVector.get (DependentVector.get inputs component) position

/-- Read the same actual unit output at its original component and native position. -/
@[expose] def get {roots : payment.ParameterRoots point outside requested} (inputs : roots.Inputs)
    (component : Fin prepared.components.components.length)
    (position : Fin (prepared.components.component component).2.labels.length) :
    (charts.coordinates component).Progressive (roots.parameter (roots.nativeIndex component position))
      (roots.input_inside (roots.nativeIndex component position) component) :=
  (inputs.preparation component position).samples

/-- Equal paired images of saved input entries identify their original components.

The complete quantified statement retains the same radius, parameter bank,
input owners, component positions and two named image comparisons.
-/
@[expose] def ComponentImageEquality : Prop :=
  ∀ {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start}
    {movementStart : Nat} {powers : LeadingPowers charts} {movement : PowerPayments powers movementStart}
    {additional : Option (List Fraction.Rational)}
    (paidRadius : OuterRadius retained (some (combinedWidths movement.widths.val additional)))
    (affinePoint : Canonical) (affineOutside : paidRadius.radius.val ^ 2 ≤ normSq affinePoint)
    (rootRequested : Nat) (roots : paidRadius.ParameterRoots affinePoint affineOutside rootRequested)
    (inputs : roots.Inputs) (first last : Fin prepared.components.components.length)
    (firstPosition : Fin (prepared.components.component first).2.labels.length)
    (lastPosition : Fin (prepared.components.component last).2.labels.length)
    (bases : roots.BaseAgreement first last (roots.nativeIndex first firstPosition)
      (roots.nativeIndex last lastPosition) (inputs.get first firstPosition) (inputs.get last lastPosition))
    (values : roots.ValueAgreement first last (roots.nativeIndex first firstPosition)
      (roots.nativeIndex last lastPosition) (inputs.get first firstPosition) (inputs.get last lastPosition)),
    let _ := bases
    let _ := values
    first = last

/-- Equal actual paired images of the same saved input entries identify their original component occurrences.

Both unit programs are read from the materialized component/native-position
vector. The internally paid outer radius and source selections supply the
cross-component separation, without another inverse cache preparation.
-/
theorem component_eq_of_images : ComponentImageEquality := by
  intro sheets curve prepared charts coefficients rows start retained movementStart powers movement additional
    paidRadius affinePoint affineOutside rootRequested roots inputs first last firstPosition lastPosition bases values
  exact ParameterRoots.component_eq_of_images (movement := movement) (additional := additional)
    paidRadius affinePoint affineOutside rootRequested roots first last
    (roots.nativeIndex first firstPosition) (roots.nativeIndex last lastPosition)
    (inputs.get first firstPosition) (inputs.get last lastPosition) bases values

end Inputs

/-- Equivalent paired images in one actual component identify the original retained parameter-root occurrence.

The original divided-power injectivity theorem retains both parameter and
unit-program owners. The original complete parameter-root isolation then
separates distinct degree indices. No conclusion about different components
or complete affine-sheet coverage is asserted here.
-/
theorem index_eq_of_images (roots : payment.ParameterRoots point outside requested)
    (component : Fin prepared.components.components.length) (first last : Fin roots.degree.val.value)
    (firstOutput : roots.UnitOutput component first)
    (lastOutput : roots.UnitOutput component last)
    (bases : roots.BaseAgreement component component first last firstOutput lastOutput)
    (values : roots.ValueAgreement component component first last firstOutput lastOutput) : first = last :=
  roots.index_eq_of_equivalent first last (Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (charts.parameters_equivalent component (roots.parameter first) (roots.parameter last) firstOutput lastOutput
      (roots.apart first) (roots.apart last) bases values))

end ParameterRoots

end OuterRadius

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

end
