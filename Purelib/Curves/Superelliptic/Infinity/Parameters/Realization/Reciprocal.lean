module

public import Purelib.Curves.Superelliptic.Infinity.Parameters
import Purelib.RootIsolation.Power.Frame
public import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
import Purelib.RootIsolation.Power.Track.Value
import Purelib.Approximation.Gaussian.Geometric.Reciprocal
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Data.Vector.Dependent
import Purelib.Data.Gaussian.Field

/-! Actual cached reciprocal programs and supplied linear parameter-fibre occurrences. -/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace OuterRadius.ReciprocalInputs

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Vector (DependentVector)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Geometry.Rational (Box)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation (Budget)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start} {extra : Option (List Rational)}
  {payment : OuterRadius retained extra} {point : Canonical}
  {outside : payment.radius.val ^ 2 ≤ normSq point} {one : curve.infinityBasePower = 1}

/-- Each actual cached reciprocal sample is the inverse of its same original exact point.

Only the saved parameter identity and the original reciprocal/exact scalar
readbacks are composed. No new parameter or sampling program is prepared.
-/
theorem parameter_sample (inputs : payment.ReciprocalInputs point outside one) (index : Nat) :
    inputs.parameter.val.sample index = point⁻¹ :=
  (congrArg (fun stream : GeometricApproximation => stream.sample index) inputs.parameter.property).trans
    (((GeometricApproximation.exact point).reciprocal_sample_inv
      (GeometricApproximation.exactPossibleApart point (payment.reciprocal_bound outside).1) index).trans
        (congrArg (fun value : Canonical => value⁻¹) (GeometricApproximation.exact_sample point index)))

/-- Each sample of the saved reciprocal lies in the same retained common paid square.

The actual cached reciprocal sample and the genuine base-power-one equation
make its original power residual zero. The existing outer payment supplies
containment; the reciprocal program and observation index are unchanged.
-/
theorem sample_box (inputs : payment.ReciprocalInputs point outside one) (stage : Nat) :
    payment.box.Contains (inputs.parameter.val.sample stage) := by
  let reading := inputs.parameter.val.sample stage
  have powerRead : reading ^ curve.infinityBasePower = point⁻¹ :=
    (congrArg (fun count : Nat => reading ^ count) one).trans
      ((pow_one reading).trans (parameter_sample inputs stage))
  have residual : normSq (reading ^ curve.infinityBasePower - point⁻¹) = 0 :=
    (congrArg (fun value : Canonical => normSq (value - point⁻¹)) powerRead).trans
      ((congrArg normSq (Gaussian.Basic.sub_self point⁻¹)).trans
        Gaussian.Norm.Basic.normSq_zero)
  exact payment.parameter_box outside (residual.trans_le payment.target.property.2.le)

/-- A paid power of the same reciprocal input output lies in its selected leading-power box.

The supplied movement cache and its exact outer-radius width list pay the
original unit-power membership law. The actual reciprocal input preparation,
component output and independently supplied sample index stay unchanged.
-/
theorem power_inside {movementStart : Nat} {powers : LeadingPowers charts}
    {additional : Option (List Rational)}
    (movement : PowerPayments powers movementStart)
    (paidRadius : OuterRadius retained (some (combinedWidths movement.widths.val additional)))
    {point : Canonical} {outside : paidRadius.radius.val ^ 2 ≤ normSq point}
    {one : curve.infinityBasePower = 1}
    (inputs : paidRadius.ReciprocalInputs point outside one)
    (component : Fin prepared.components.components.length) (index : Nat)
    (later : PowerPayments.OutputPaid movement component index) :
    LeadingPowers.Contains powers component
      ((inputs.get component).geometric.sample index ^ curve.infinityBasePower) :=
  PowerPayments.sample_inside (sheets := sheets) (curve := curve) (prepared := prepared)
    (charts := charts) (powers := powers) (requested := movementStart)
    movement component paidRadius.inner.val paidRadius.inner.property.2.le
    (paidRadius.inner_le_extra (combinedWidths_movement (movement.width_member component))) inputs.parameter.val
    (inside := reciprocal_input_inside paidRadius outside one inputs.parameter component)
    (inputs.get component) (fun stage => sample_box inputs stage) (index := index) later

/-- Every actual reciprocal unit power lies in the same retained original leading-frame box.

The supplied powers retain the original m-frame and its selected component
owners. Its scalar source-box identity transports containment of the SAME
progressive output at every index; no extra-width radius is required.
-/
theorem power_inside_original (inputs : payment.ReciprocalInputs point outside one)
    (powers : LeadingPowers charts) (powers_eq : powers = LeadingPowers.ofRootProducts prepared charts one)
    (component : Fin prepared.components.components.length) (index : Nat) :
    LeadingPowers.Contains powers component
      ((inputs.get component).geometric.sample index ^ curve.infinityBasePower) := by
  let reading := (inputs.get component).geometric.sample index
  have sourceBox : (powers.frame.track (powers.owner component)).val.initial.box =
      (charts.realization component).val.2.1.initial.box :=
    (congrArg (fun value : LeadingPowers charts =>
      (value.frame.track (value.owner component)).val.initial.box) powers_eq).trans
        (LeadingPowers.ofRootProducts_sourceBox prepared charts one component)
  have originalInside := (inputs.get component).sample_inside_original index
  have inside : LeadingPowers.Contains powers component reading :=
    Eq.mpr (congrArg (fun box : Box => box.Contains reading) sourceBox) originalInside
  have powerRead : reading ^ curve.infinityBasePower = reading :=
    (congrArg (fun exponent : Nat => reading ^ exponent) one).trans (pow_one reading)
  exact Eq.mpr (congrArg (fun value : Canonical => LeadingPowers.Contains powers component value)
    powerRead) inside

/-- Actual original occurrence names and comparisons from the same supplied reciprocal stream.

The complete q fibre remains the original parent. Each bounded entry
retains its actual coherent value and comparison to that occurrence;
neither a common output nor an exact replacement stream is selected.
-/
@[expose] def FrameEntries {degree : Nat.Positive.RootDegree} {lowerBound ceiling : Rational}
    {budget : Budget lowerBound ceiling degree} {paid : lowerBound ≤ normSq point⁻¹}
    (inputs : payment.ReciprocalInputs point outside one) (fibre : Budget.FibreAt budget point⁻¹ paid) :=
  DependentVector fun index : Fin degree.value =>
    (value : {original : CoherentNamed //
      original = (fibre.original.2.val.owners index).value fibre.original.1}) ×
      NamedEquivalent (CoherentNamed.ofApproximation inputs.parameter.val.toApproximation).name value.val.name

/-- Materialize original linear q-occurrence names from the supplied actual fibre and cached reciprocal.

The original reciprocal stream and its exact-point comparison are retained
before the finite callback. Each callback consumes the actual occurrence's
approximation, raw name and prepared division-safe value. The original
value-indexed power equation gives its genuine first-power name law; no
root, frame, fibre or input preparation is repeated.
-/
def prepareFrameEntries (degree : Nat.Positive.RootDegree) (degree_eq : degree.value = curve.infinityBasePower)
    {lowerBound ceiling : Rational} (budget : Budget lowerBound ceiling degree)
    {paid : lowerBound ≤ normSq point⁻¹} (inputs : payment.ReciprocalInputs point outside one)
    (fibre : Budget.FibreAt budget point⁻¹ paid) : FrameEntries inputs fibre := by
  let parameter := inputs.parameter.val
  let sourceValue := CoherentNamed.ofApproximation parameter.toApproximation
  let toExact : NamedEquivalent sourceValue.name (Name.Basic.Named.exact point⁻¹) :=
    Geometric.Coherent.Comparison.geometricTarget_equivalent_exact point⁻¹ parameter
      (fun index => parameter_sample inputs index)
  let actual := fibre.original
  let frame := actual.2.val
  let nonzero := actual.1
  have degreeOne : degree.value = 1 := degree_eq.trans one
  have countZero : degree.value - 1 = 0 := congrArg (fun count : Nat => count - 1) degreeOne
  let count := degree.value
  let entries := DependentVector.ofFn (size := count) fun index =>
    let occurrence := frame.owners index
    let track := occurrence.2
    let source := track.approximation
    let raw := CoherentNamed.ofApproximation source
    let value := Power.Track.prepareRoot nonzero track source rfl raw rfl
    let equation := Power.Track.root_power_of_values nonzero track source rfl raw rfl value.val value.property
    let linear : NamedEquivalent value.val.name (Name.Basic.Named.exact point⁻¹) :=
      equation.transport
        (congrArg (fun exponent : Nat => (Name.Coherent.Power.positivePower value.val exponent).name) countZero) rfl
    (⟨⟨value.val, value.property⟩, toExact.trans linear.symm⟩ :
      (value : {original : CoherentNamed // original = occurrence.value nonzero}) ×
        NamedEquivalent sourceValue.name value.val.name)
  exact entries

end OuterRadius.ReciprocalInputs
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
