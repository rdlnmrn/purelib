module


import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial
import Purelib.Riemann.Readings.PreparedObservationNeighborhoods
import Purelib.Data.Gaussian.Basic

public import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.RootIsolation.Power.Localization
import Purelib.RootIsolation.Residual.Global.Stability
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Products
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric.Power
import Purelib.Approximation.Gaussian.Name.Coherent.Power.Product
import Purelib.Data.Nat.Division
import Purelib.Riemann.RootContinuation.CoherentRoot.Family
import Purelib.RootIsolation.Residual.Global.Assignment
import Purelib.RootIsolation.Power.Isolation
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Data.Nat.Positive
import Purelib.Data.Vector.Dependent

/-!
# Retained leading powers and their original frame selections

Original component outputs, powered programs, frame selections and their
source-box readbacks remain attached to the same supplied root products.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates

open Purelib
open Purelib.Data
open Purelib.Data.Fin
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Polynomial
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Bounds
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Track.Neighborhood (Coordinates)
open Purelib.RootIsolation.Progressive.Power.Frame
open Purelib.RootIsolation.Residual.Global.Assignment.Preparation (RootSelection)
open Purelib.Riemann.RootContinuation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}

/-- The same retained center-unit name has its original leading-coefficient ramification equation.

The supplied name is the actual original center output, retained with its
exact value readback. The original center comparison and finite power
composition preserve the saved leading product and quotient factorization,
including when the balanced polynomial is constant.
-/
def origin_power_equation (prepared : RootProducts curve) (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length)
    (origin : {value : CoherentNamed // value = (charts.origin component).value}) :
    Provenance.Power.PowerIdentity
      (Name.Coherent.Power.namedPower (charts.origin component).value curve.infinityBasePower)
      curve.ramificationDivisor curve.polynomial.leadingCoeff := by
  let leading := prepared.reading (baseLabel prepared component)
  have agreement : NamedEquivalent origin.val.name leading.name :=
    NamedEquivalent.transport
      (congrArg (fun value : CoherentNamed => value.name) origin.property).symm
      rfl
      (charts.origin_equivalent component)
  have powers := Name.Coherent.Power.namedPower_respects origin.val leading
    agreement curve.infinityBasePower
  have raised := Name.Coherent.Power.namedPower_respects
    (Name.Coherent.Power.namedPower origin.val curve.infinityBasePower)
    (Name.Coherent.Power.namedPower leading curve.infinityBasePower) powers curve.ramificationDivisor
  have factor : curve.infinityBasePower * curve.ramificationDivisor = sheets :=
    Nat.Division.div_mul_cancel curve.ramificationDivisor_dvd_sheets
  have original : Provenance.Power.PowerIdentity leading
      (curve.infinityBasePower * curve.ramificationDivisor) curve.polynomial.leadingCoeff :=
    Eq.mpr (congrArg
      (fun exponent : Nat => Provenance.Power.PowerIdentity leading exponent curve.polynomial.leadingCoeff)
      factor) (prepared.equation (baseLabel prepared component))
  have actual : Provenance.Power.PowerIdentity
      (Name.Coherent.Power.namedPower origin.val curve.infinityBasePower)
      curve.ramificationDivisor curve.polynomial.leadingCoeff :=
    raised.trans ((Name.Coherent.Power.namedPower_compose leading
      curve.infinityBasePower curve.ramificationDivisor).trans original)
  exact Eq.mp (congrArg (fun value : CoherentNamed => Provenance.Power.PowerIdentity
    (Name.Coherent.Power.namedPower value curve.infinityBasePower)
    curve.ramificationDivisor curve.polynomial.leadingCoeff) origin.property) actual

/-- A saved actual origin power, its whole-program power comparison, equation and original complete owner selection. -/
@[expose] def LeadingPowerEntry (charts : ComponentCoordinates prepared)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (localized : Residual.Global.Assignment.Preparation
      (Power.Isolation.isolationInput (Basic.DensePolynomial.leadingCoeff_ne_zero curve.nonzero) degree degreeTwo))
    (component : Fin prepared.components.components.length) :=
  (power : {value : GeometricApproximation // value = (charts.origin component).geometric.power
    curve.infinityBasePower}) ×
    (_comparison : NamedEquivalent power.val.toApproximation.toNamed
      (Name.Coherent.Power.namedPower (charts.origin component).value curve.infinityBasePower).name) ×
      (_equation : Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation power.val.toApproximation)
        degree.value curve.polynomial.leadingCoeff) ×
        localized.RootSelection power.val

/-- Prepare one actual powered origin and select that same geometric value in a supplied original power isolation. -/
private def prepareLeadingPowerEntry
    {parameter : Gaussian.Basic.Canonical} (nonzero : parameter ≠ 0)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (localized : Residual.Global.Assignment.Preparation (Power.Isolation.isolationInput nonzero degree degreeTwo))
    (source : GeometricApproximation) (exponent : Nat)
    (equation : Provenance.Power.PowerIdentity
      (Name.Coherent.Power.namedPower (CoherentNamed.ofApproximation source.toApproximation) exponent)
      degree.value parameter) :=
  let power : {value : GeometricApproximation // value = source.power exponent} := ⟨source.power exponent, rfl⟩
  let comparison := source.power_equivalent_namedPower_of_samples exponent power.val (source.power_sample exponent)
  let actual : Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation power.val.toApproximation)
      degree.value parameter :=
    (Name.Coherent.Power.namedPower_respects (CoherentNamed.ofApproximation power.val.toApproximation)
      (Name.Coherent.Power.namedPower (CoherentNamed.ofApproximation source.toApproximation) exponent)
      comparison degree.value).trans equation
  let selected := Power.Localization.selectRoot nonzero degree degreeTwo localized power.val actual
  (⟨power, comparison, actual, selected⟩ :
    (power : {value : GeometricApproximation // value = source.power exponent}) ×
      (_comparison : NamedEquivalent power.val.toApproximation.toNamed
        (Name.Coherent.Power.namedPower (CoherentNamed.ofApproximation source.toApproximation) exponent).name) ×
        (_equation : Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation power.val.toApproximation)
          degree.value parameter) × localized.RootSelection power.val)

/-- One original ramification-degree frame, Family, outputs and all same saved component-origin power selections. -/
@[expose] def LeadingPowers (charts : ComponentCoordinates prepared) :=
  (degree : {value : RootDegree // value.value = curve.ramificationDivisor}) ×
    PSigma fun degreeTwo : 2 ≤ degree.val.value =>
      (frame : Preparation.Prepared (Basic.DensePolynomial.leadingCoeff_ne_zero curve.nonzero)
        degree.val degreeTwo) ×
        (roots : CoherentRoot.Family frame.isolation.tracks) ×
          (_outputs : frame.Outputs roots) ×
            (localized : {value : Residual.Global.Assignment.Preparation
              (Power.Isolation.isolationInput (Basic.DensePolynomial.leadingCoeff_ne_zero curve.nonzero)
                degree.val degreeTwo) // value = frame.localization}) ×
              DependentVector (LeadingPowerEntry charts degree.val degreeTwo localized.val)

/-- Materialize original leading-power selections once at the actual computed ramification degree.

The actual parameter, exponent, polynomial, ambient, original input and
localization are bound before component callbacks. Each saved origin's
powered stream and selection are produced once. The degree-one case is
not routed through a degree-two root isolation.
-/
def prepareLeadingPowers (prepared : RootProducts curve) (charts : ComponentCoordinates prepared)
    (two : 2 ≤ curve.ramificationDivisor) : LeadingPowers charts :=
  let divisor := curve.ramificationDivisor
  let degree : RootDegree := ⟨divisor, curve.ramificationDivisor_pos⟩
  let exponent := curve.infinityBasePower
  let balancedPolynomial := curve.infinityPolynomial exponent
  let parameter := curve.polynomial.leadingCoeff
  let nonzero := Basic.DensePolynomial.leadingCoeff_ne_zero curve.nonzero
  let polynomial := Power.Gaussian.rootPolynomial parameter degree
  let ambient := RootRadius.Box.largeSquareBox polynomial
  let input := Power.Isolation.isolationInput nonzero degree two
  let localized := Residual.Global.Assignment.Preparation.ofInput input
  let frame := Preparation.fromCachedIsolation nonzero degree two input rfl
    localized.elimination localized.elimination_eq localized.output localized.output_eq
  let roots : CoherentRoot.Family (polynomial := polynomial) (ambient := ambient) frame.isolation.tracks :=
    CoherentRoot.Family.ofTracks (polynomial := polynomial) (ambient := ambient)
      input.degreePositive frame.isolation.tracks
  let outputs := frame.prepareOutputs roots
  let localization := frame.localization
  let componentCount := prepared.components.components.length
  let entries : DependentVector (LeadingPowerEntry charts degree two localization) :=
    DependentVector.ofFn (fun component : Fin componentCount =>
      let source := Coordinates.Progressive.geometric (polynomial := balancedPolynomial) (charts.origin component)
      let origin : {value : CoherentNamed // value = (charts.origin component).value} :=
        ⟨CoherentNamed.ofApproximation source.toApproximation, rfl⟩
      prepareLeadingPowerEntry nonzero degree two localization source exponent
        (origin_power_equation prepared charts component origin))
  ⟨⟨degree, rfl⟩, two, frame, roots, outputs, ⟨localization, rfl⟩, entries⟩

namespace LeadingPowers

/-- Read the retained original ramification root degree and its same computed divisor identity. -/
@[expose] def degree {charts : ComponentCoordinates prepared} (powers : LeadingPowers charts) := powers.1

/-- Read the genuine degree-two condition of the actual retained ramification root family. -/
theorem degreeTwo {charts : ComponentCoordinates prepared} (powers : LeadingPowers charts) :
    2 ≤ powers.degree.val.value := powers.2.1

/-- Read the same original ramification-degree frame and its actual input, elimination and isolation caches. -/
@[expose] def frame {charts : ComponentCoordinates prepared} (powers : LeadingPowers charts) :
    Preparation.Prepared (Basic.DensePolynomial.leadingCoeff_ne_zero curve.nonzero)
      powers.degree.val powers.degreeTwo := powers.2.2.1

/-- Read the same original root Family retained with the ramification-degree frame. -/
@[expose] def roots {charts : ComponentCoordinates prepared} (powers : LeadingPowers charts) :
    CoherentRoot.Family powers.frame.isolation.tracks := powers.2.2.2.1

/-- Read the same materialized original Family outputs without preparing geometric streams again. -/
@[expose] def outputs {charts : ComponentCoordinates prepared} (powers : LeadingPowers charts) :
    powers.frame.Outputs powers.roots := powers.2.2.2.2.1

/-- Read the same original complete localization view sharing the saved frame caches. -/
@[expose] def localization {charts : ComponentCoordinates prepared} (powers : LeadingPowers charts) :
    {value : Residual.Global.Assignment.Preparation
      (Power.Isolation.isolationInput (Basic.DensePolynomial.leadingCoeff_ne_zero curve.nonzero)
        powers.degree.val powers.degreeTwo) // value = powers.frame.localization} := powers.2.2.2.2.2.1

/-- Read one materialized original powered-origin comparison, equation and owner selection. -/
@[expose] def get {charts : ComponentCoordinates prepared} (powers : LeadingPowers charts)
    (component : Fin prepared.components.components.length) :
    LeadingPowerEntry charts powers.degree.val powers.degreeTwo powers.localization.val component :=
  powers.2.2.2.2.2.2.get component

/-- Read the same actual powered-origin geometric stream retained before owner selection. -/
@[expose] def power {charts : ComponentCoordinates prepared} (powers : LeadingPowers charts)
    (component : Fin prepared.components.components.length) : GeometricApproximation := (powers.get component).1.val

/-- Read the original complete selection of the same actual retained powered-origin stream. -/
@[expose] def selection {charts : ComponentCoordinates prepared} (powers : LeadingPowers charts)
    (component : Fin prepared.components.components.length) :
    powers.localization.val.RootSelection (powers.power component) :=
  (powers.get component).2.2.2

/-- Read the original selected ramification-root owner at this same component occurrence. -/
@[expose] def owner {charts : ComponentCoordinates prepared} (powers : LeadingPowers charts)
    (component : Fin prepared.components.components.length) : Fin powers.degree.val.value :=
  Power.Localization.ownerIndex (powers.selection component)

/-- A Gaussian reading belongs to its actual retained leading-power component box.

The original component owner selects the original frame track. This
predicate records that existing box relation at the supplied reading;
its owner index, isolation and separation data remain unchanged.
-/
@[expose] def Contains {charts : ComponentCoordinates prepared} (powers : LeadingPowers charts)
    (component : Fin prepared.components.components.length) (reading : Gaussian.Basic.Canonical) : Prop :=
  (powers.frame.track (powers.owner component)).val.initial.box.Contains reading

/-- Read the retained whole-program comparison from the actual origin power to its original named finite power. -/
@[expose] def comparison {charts : ComponentCoordinates prepared} (powers : LeadingPowers charts)
    (component : Fin prepared.components.components.length) :
    NamedEquivalent (powers.power component).toApproximation.toNamed
      (Name.Coherent.Power.namedPower (charts.origin component).value curve.infinityBasePower).name :=
  (powers.get component).2.1

/-- The original loop action identifies components whenever their saved origin powers select the same original owner. -/
theorem owner_injective {charts : ComponentCoordinates prepared} (powers : LeadingPowers charts) :
    Function.Injective powers.owner := by
  intro first last same
  have firstComparison := powers.frame.selected_output powers.roots powers.outputs powers.localization.val
    powers.localization.property (powers.power first) (powers.selection first)
  have lastComparison := powers.frame.selected_output powers.roots powers.outputs powers.localization.val
    powers.localization.property (powers.power last) (powers.selection last)
  have outputNames : (powers.outputs.get (powers.owner first)).val.toApproximation.toNamed =
      (powers.outputs.get (powers.owner last)).val.toApproximation.toNamed :=
    congrArg (fun index => (powers.outputs.get index).val.toApproximation.toNamed) same
  have powered := (powers.comparison first).symm.trans
    ((firstComparison.transport rfl outputNames).trans (lastComparison.symm.trans (powers.comparison last)))
  have firstOrigin := Name.Coherent.Power.namedPower_respects (charts.origin first).value
    (prepared.reading (baseLabel prepared first)) (charts.origin_equivalent first) curve.infinityBasePower
  have lastOrigin := Name.Coherent.Power.namedPower_respects (charts.origin last).value
    (prepared.reading (baseLabel prepared last)) (charts.origin_equivalent last) curve.infinityBasePower
  exact prepared.component_eq_of_leading_powers first last
    (firstOrigin.symm.trans (powered.trans lastOrigin))

/-- Different actual original component occurrences have separated selected leading-power source boxes. -/
theorem sources_separated {charts : ComponentCoordinates prepared} (powers : LeadingPowers charts)
    (first last : Fin prepared.components.components.length) (different : first ≠ last) :
    (powers.frame.track (powers.owner first)).val.initial.box.Separated
      (powers.frame.track (powers.owner last)).val.initial.box :=
  powers.frame.isolation.trackAt_pairwiseSeparated _ _ (by
    intro same
    exact different (powers.owner_injective (Fin.ext (congrArg
      (fun index : Fin (Power.Gaussian.rootPolynomial curve.polynomial.leadingCoeff powers.degree.val).natDegree =>
        index.val) same))))

/-- Retain the original leading-coefficient frame as the one-power component preparation.

The actual curve RootDegree and its original degree-two proof index the
same frame, Family, outputs and localization. Only component power streams
and selections are prepared; the scalar divided-degree equality transports
the power equation without casting or reconstructing any retained frame.
-/
def ofRootProducts (prepared : RootProducts curve) (charts : ComponentCoordinates prepared)
    (one : curve.infinityBasePower = 1) : LeadingPowers charts := by
  have factor : curve.infinityBasePower * curve.ramificationDivisor = sheets :=
    Nat.Division.div_mul_cancel curve.ramificationDivisor_dvd_sheets
  have divisorRead : curve.ramificationDivisor = sheets :=
    (Nat.one_mul curve.ramificationDivisor).symm.trans
      ((congrArg (fun exponent : Nat => exponent * curve.ramificationDivisor) one).symm.trans factor)
  let degree := curve.rootDegree
  have degreeRead : degree.value = curve.ramificationDivisor := by
    change sheets = curve.ramificationDivisor
    exact divisorRead.symm
  let frame := prepared.frame
  let roots := prepared.roots
  let outputs := prepared.outputs
  let localized := prepared.localization
  let exponent := curve.infinityBasePower
  let balancedPolynomial := curve.infinityPolynomial exponent
  let parameter := curve.polynomial.leadingCoeff
  let nonzero := Basic.DensePolynomial.leadingCoeff_ne_zero curve.nonzero
  let count := prepared.components.components.length
  let entries : DependentVector
      (LeadingPowerEntry charts degree curve.sheetsAtLeastTwo localized.val) :=
    DependentVector.ofFn (fun component : Fin count =>
      let source := Coordinates.Progressive.geometric (polynomial := balancedPolynomial) (charts.origin component)
      let origin : {value : CoherentNamed // value = (charts.origin component).value} :=
        ⟨CoherentNamed.ofApproximation source.toApproximation, rfl⟩
      have equation := origin_power_equation prepared charts component origin
      have actual : Provenance.Power.PowerIdentity
          (Name.Coherent.Power.namedPower origin.val exponent) degree.value parameter :=
        Eq.mpr (congrArg (fun count : Nat => Provenance.Power.PowerIdentity
          (Name.Coherent.Power.namedPower origin.val exponent) count parameter) degreeRead) equation
      prepareLeadingPowerEntry nonzero degree curve.sheetsAtLeastTwo localized.val source exponent actual)
  exact ⟨⟨degree, degreeRead⟩, curve.sheetsAtLeastTwo, frame, roots, outputs, localized, entries⟩

/-- A real first-power program selects the same original owner as its retained component origin.

Both complete selections belong to the same supplied localization. The
original named first-power comparison identifies their actual streams;
original source-owner separation then identifies the stored finite indices.
-/
private theorem first_power_owner (prepared : RootProducts curve) (charts : ComponentCoordinates prepared)
    (one : curve.infinityBasePower = 1) (component : Fin prepared.components.components.length)
    (power : GeometricApproximation) (selected : prepared.localization.val.RootSelection power)
    (comparison : NamedEquivalent power.toApproximation.toNamed
      (Name.Coherent.Power.namedPower (charts.origin component).value curve.infinityBasePower).name) :
    Power.Localization.ownerIndex selected = baseOwner prepared component := by
  have firstPower : NamedEquivalent power.toApproximation.toNamed
      (Name.Coherent.Power.namedPower (charts.origin component).value 1).name :=
    Eq.mp (congrArg (fun exponent : Nat => NamedEquivalent power.toApproximation.toNamed
      (Name.Coherent.Power.namedPower (charts.origin component).value exponent).name) one) comparison
  have names := firstPower.trans (Name.Coherent.Power.namedPower_one (charts.origin component).value)
  have streams := GeometricApproximation.equivalent_of_named power (charts.origin component).geometric names
  have owners := RootSelection.owner_eq_of_equivalent selected (charts.selection component).val streams
  have actual : Power.Localization.ownerIndex selected =
      Power.Localization.ownerIndex (charts.selection component).val :=
    Fin.ext (congrArg (fun index => index.val) owners)
  exact actual.trans (charts.selection component).property

/-- The original-frame constructor keeps the component's same actual leading-root owner value.

The first-power selection is compared with the original retained origin
selection. This scalar law identifies their original finite owner indices;
it does not identify the two geometric programs definitionally.
-/
theorem ofRootProducts_owner (prepared : RootProducts curve) (charts : ComponentCoordinates prepared)
    (one : curve.infinityBasePower = 1) (component : Fin prepared.components.components.length) :
    ((ofRootProducts prepared charts one).owner component).val = (baseOwner prepared component).val := by
  have owner := first_power_owner prepared charts one component
    ((ofRootProducts prepared charts one).power component)
    ((ofRootProducts prepared charts one).selection component)
    ((ofRootProducts prepared charts one).comparison component)
  exact congrArg (fun index : Fin sheets => index.val) owner

/-- The original-frame component box is the same original inverse unit-source box.

The actual frame is retained from RootProducts. The scalar owner readback
and original component realization identify its stored source box, allowing
unit sample containment to be transported without another isolation.
-/
theorem ofRootProducts_sourceBox (prepared : RootProducts curve) (charts : ComponentCoordinates prepared)
    (one : curve.infinityBasePower = 1) (component : Fin prepared.components.components.length) :
    ((ofRootProducts prepared charts one).frame.track
      ((ofRootProducts prepared charts one).owner component)).val.initial.box =
        (charts.realization component).val.2.1.initial.box := by
  have owner : (ofRootProducts prepared charts one).owner component = baseOwner prepared component :=
    Fin.ext (ofRootProducts_owner prepared charts one component)
  exact (congrArg (fun index : Fin sheets => (prepared.frame.track index).val.initial.box) owner).trans
    (charts.realization component).property.symm

end LeadingPowers

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates
