module

public import Purelib.Curves.Superelliptic.Charts.Infinity.Deck
public import Purelib.Data.Vector.Dependent
public import Purelib.RootIsolation.Power.Localization
public import Purelib.Data.Fin.Bijection.Search
import Purelib.Data.Fin.Cyclic.Bijection
import Purelib.Riemann.Readings.PreparedObservationNeighborhoods
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction
open Purelib.RootIsolation.Power
open Purelib.RootIsolation.Power.Track.Neighborhood
open Purelib.RootIsolation.Residual

/-!
# Actual parameter programs for retained finite phase orbits

Every finite power uses the same original unit phase. Its geometric samples,
division preparation and unit equation retain that original owner. A shared
positive parameter square pays all displayed phase powers against the same
original infinity inverse-coordinate region.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.Deck.Orbit

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods

variable {sheets : Nat} {curve : CoprimeCurve sheets}

/-- Retain the original phase's same synchronized geometric samples raised to the displayed finite power. -/
@[expose] def phaseSamples (selected : Phase curve) (power : Nat) : GeometricApproximation :=
  selected.geometric.power power

/-- Every phase-power sample retains the corresponding power of the original phase's positive quadrance floor. -/
@[expose] def phasePossibleApart (selected : Phase curve) (power : Nat) :
    Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation (phaseSamples selected power).toApproximation).name.process :=
  (phaseSamples selected power).possibleApart (selected.apart.certificate.lowerSq ^ power)
    (Order.Arithmetic.pow_pos_direct selected.apart.certificate.positive power) (by
      intro index
      have lower := selected.apart.certificate.lower
        (Process.Sampling.stateAt selected.value.name.process selected.value.name.state index)
        (selected.value.name.process.possible_inside
          (Process.Sampling.witnessAt_possible selected.value.name.process selected.value.name.state index))
      change selected.apart.certificate.lowerSq ≤ Gaussian.Norm.Basic.normSq (selected.geometric.sample index) at lower
      rw [phaseSamples, GeometricApproximation.power_sample, Gaussian.Power.normSq_pow]
      exact Order.Arithmetic.pow_le_pow_direct selected.apart.certificate.positive.le lower power)

/-- Prepare the same retained phase-power sample program for whole-ball division. -/
@[expose] def phaseValue (selected : Phase curve) (power : Nat) : CoherentNamed :=
  (phaseSamples selected power).prepared (phasePossibleApart selected power)

/-- The actual prepared phase-power process retains its own whole-ball apartness certificate. -/
@[expose] def phaseApart (selected : Phase curve) (power : Nat) :
    Name.Basic.Named.Apart (phaseValue selected power).name :=
  (phaseSamples selected power).preparedApart (phasePossibleApart selected power)

/-- The prepared phase-power value agrees with the original retained phase's same finite named power. -/
@[expose] def phase_equivalent (selected : Phase curve) (power : Nat) :
    NamedEquivalent (phaseValue selected power).name (Name.Coherent.Power.namedPower selected.value power).name :=
  ((phaseSamples selected power).preparedEquivalent (phasePossibleApart selected power)).symm.trans
    ((selected.geometric.power_equivalent_namedPower power).trans
      (Name.Coherent.Power.namedPower_respects (CoherentNamed.ofApproximation selected.geometric.toApproximation)
        selected.value (GeometricApproximation.ofNamed_equivalent selected.value.name) power))

/-- Every prepared finite phase power retains the original operational sheet-count unit equation. -/
@[expose] def phase_unit (selected : Phase curve) (power : Nat) :
    NamedEquivalent (Name.Coherent.Power.namedPower (phaseValue selected power) sheets).name
      (CoherentNamed.Coherence.exact 1).name := by
  have unit := selected.namedEquation
  change NamedEquivalent (Name.Coherent.Power.namedPower selected.value sheets).name
    (CoherentNamed.Coherence.exact 1).name at unit
  have multiple := Name.Coherent.Power.namedPower_unit_multiple selected.value sheets unit power
  rw [Nat.mul_comm sheets power] at multiple
  exact (Name.Coherent.Power.namedPower_respects (phaseValue selected power)
    (Name.Coherent.Power.namedPower selected.value power) (phase_equivalent selected power) sheets).trans
      ((Name.Coherent.Power.namedPower_compose selected.value power sheets).trans multiple)

/-- Synchronized differences of the actual prepared phase-power names used by the original parameter programs. -/
@[expose] def phaseDifferenceSamples (selected : Phase curve) (first second : Fin sheets) :
    GeometricApproximation :=
  (GeometricApproximation.ofNamed (phaseValue selected first.val).name).sub
    (GeometricApproximation.ofNamed (phaseValue selected second.val).name)

/-- Distinct cubic phase indices give a retained positive gap for their actual prepared phase-name difference samples.

Both prepared names retain the original selected unit owner and power
programs. Their operational comparisons transport the original cubic
power-difference floor to a finite tail of these actual readings.
-/
def phaseDifferenceTail (selected : Phase curve) (cubic : sheets = 3) (first second : Fin sheets)
    (different : first ≠ second) : GeometricApproximation.ApartTail (phaseDifferenceSamples selected first second) := by
  have firstBound : first.val < 3 := cubic ▸ first.isLt
  have secondBound : second.val < 3 := cubic ▸ second.isLt
  have differentValues : first.val ≠ second.val := fun equal => different (Fin.ext equal)
  have differentRemainders : first.val % 3 ≠ second.val % 3 := by
    rw [Nat.mod_eq_of_lt firstBound, Nat.mod_eq_of_lt secondBound]
    exact differentValues
  let retained := selected.powersDifferenceTail cubic first.val second.val differentRemainders
  let firstSamples := GeometricApproximation.ofNamed (phaseValue selected first.val).name
  let secondSamples := GeometricApproximation.ofNamed (phaseValue selected second.val).name
  have firstEquivalent := (GeometricApproximation.ofNamed_equivalent (phaseValue selected first.val).name).trans
    ((phase_equivalent selected first.val).trans (selected.power_equivalent first.val).symm)
  have secondEquivalent := (GeometricApproximation.ofNamed_equivalent (phaseValue selected second.val).name).trans
    ((phase_equivalent selected second.val).trans (selected.power_equivalent second.val).symm)
  have comparison := GeometricApproximation.sub_equivalent
    firstSamples (selected.geometric.power first.val) secondSamples (selected.geometric.power second.val)
    (GeometricApproximation.equivalent_of_named _ _ firstEquivalent)
    (GeometricApproximation.equivalent_of_named _ _ secondEquivalent)
  exact GeometricApproximation.ApartTail.ofEquivalent _ _ retained.2
    (Equivalent.trans comparison
      (((selected.geometric.power first.val).sub (selected.geometric.power second.val)).tail_equivalent retained.1))

/-- One shared original unit-power isolation preparation with actual localizations of every retained phase name.

The selected original phase, finite index set, starting floor and radius
remain indices. Each entry retains its actual prepared-name reading, chosen
stage, localized winding track and owner of the original unit-root isolation.
-/
@[expose] def PhaseLocalizations (selected : Phase curve) (start : Nat) (epsilon : Fraction.Rational) : Type :=
  let input := Power.Isolation.isolationInput (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0)
    curve.rootDegree curve.sheetsAtLeastTwo
  (prepared : Global.Assignment.Preparation input) ×
    ((index : Fin sheets) → Global.Assignment.LocalizedReading input
      (GeometricApproximation.ofNamed (phaseValue selected index.val).name) start epsilon)

namespace PhaseLocalizations

/-- Localize all actual finite phase readings while retaining one original elimination and complete isolation cache.

The same original phase supplies every named unit equation. The finite
localization bank is materialized before its entry function, and each request
uses the retained preparation directly rather than rebuilding isolation.
-/
def ofPhase (selected : Phase curve) (start : Nat) {epsilon : Fraction.Rational} (positive : 0 < epsilon) :
    PhaseLocalizations selected start epsilon := by
  let input := Power.Isolation.isolationInput (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0)
    curve.rootDegree curve.sheetsAtLeastTwo
  let prepared := Global.Assignment.Preparation.ofInput input
  let bank := Vector.DependentVector.ofFn fun index : Fin sheets =>
    let value := phaseValue selected index.val
    let source := GeometricApproximation.ofNamed value.name
    let equation := (Name.Coherent.Power.namedPower_respects
      (CoherentNamed.ofApproximation source.toApproximation) value
      (GeometricApproximation.ofNamed_equivalent value.name) sheets).trans (phase_unit selected index.val)
    Power.Localization.localize (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) curve.rootDegree
      curve.sheetsAtLeastTwo prepared source equation start positive
  exact ⟨prepared, fun index => bank.get index⟩

end PhaseLocalizations

/-- Original unit-power isolation owners with whole-program comparisons for every actual retained phase name.

One complete original preparation indexes the dependent selection bank.
Each entry keeps its actual initial localization and operational agreement
between the original phase sample program and its fixed original owner.
-/
@[expose] def PhaseOwners (selected : Phase curve) : Type :=
  let input := Power.Isolation.isolationInput (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0)
    curve.rootDegree curve.sheetsAtLeastTwo
  (prepared : Global.Assignment.Preparation input) ×
    ((index : Fin sheets) → prepared.RootSelection
      (GeometricApproximation.ofNamed (phaseValue selected index.val).name))

namespace PhaseOwners

/-- Read the same fixed original isolation track selected for this actual phase program. -/
@[expose] def ownerTrack {selected : Phase curve} (bank : PhaseOwners selected) (index : Fin sheets) :=
  bank.1.ownerTrack (bank.2 index).1.2.owner

/-- The actual prepared phase name agrees operationally with its fixed original owner's complete root-name program. -/
def equivalent {selected : Phase curve} (bank : PhaseOwners selected) (index : Fin sheets) :
    NamedEquivalent (phaseValue selected index.val).name
      (Riemann.RootContinuation.CoherentRoot.named (bank.ownerTrack index)).name :=
  (GeometricApproximation.ofNamed_equivalent (phaseValue selected index.val).name).symm.trans
    (Sequence.Name.Equivalence.approximationEquivalent_toNamed (bank.2 index).2)

/-- Distinct cubic phase programs select distinct original unit-root isolation owners. -/
theorem indices_distinct {selected : Phase curve} (bank : PhaseOwners selected) (cubic : sheets = 3)
    (first second : Fin sheets) (different : first ≠ second) :
    (bank.1.retainedOwner (bank.2 first).1.2.owner).owner ≠
      (bank.1.retainedOwner (bank.2 second).1.2.owner).owner := by
  intro same
  have tracks : bank.ownerTrack first = bank.ownerTrack second :=
    congrArg (fun index => bank.1.output.tracks.get index) same
  have rootNames : NamedEquivalent
      (Riemann.RootContinuation.CoherentRoot.named (bank.ownerTrack first)).name
      (Riemann.RootContinuation.CoherentRoot.named (bank.ownerTrack second)).name :=
    tracks ▸ NamedEquivalent.refl _
  have names := (bank.equivalent first).trans (rootNames.trans (bank.equivalent second).symm)
  let retained := phaseDifferenceTail selected cubic first second different
  apply retained.not_equivalent
  exact GeometricApproximation.equivalent_of_named _ _
    ((GeometricApproximation.ofNamed_equivalent (phaseValue selected first.val).name).trans
      (names.trans (GeometricApproximation.ofNamed_equivalent (phaseValue selected second.val).name).symm))

/-- The retained original unit-root isolation has exactly the displayed phase count. -/
theorem count_eq {selected : Phase curve} (bank : PhaseOwners selected) : bank.1.output.tracks.length = sheets :=
  bank.1.output.tracks_length.trans (Polynomial.Power.Gaussian.rootPolynomial_degree 1 curve.rootDegree)

/-- Transport the actual fixed original owner index through its retained phase-count equality. -/
@[expose] def index {selected : Phase curve} (bank : PhaseOwners selected) (phaseIndex : Fin sheets) : Fin sheets :=
  Fin.cast bank.count_eq (bank.1.retainedOwner (bank.2 phaseIndex).1.2.owner).owner

/-- Distinct cubic phase programs retain distinct transported original owner indices. -/
theorem index_injective {selected : Phase curve} (bank : PhaseOwners selected) (cubic : sheets = 3) :
    Function.Injective bank.index := by
  intro first second equal
  by_cases same : first = second
  · exact same
  · have actualIndices : (bank.1.retainedOwner (bank.2 first).1.2.owner).owner =
        (bank.1.retainedOwner (bank.2 second).1.2.owner).owner :=
      Fin.ext (congrArg (fun index : Fin sheets => index.val) equal)
    exact (bank.indices_distinct cubic first second same actualIndices).elim

/-- The three actual phase programs cover the complete original unit-root isolation through an executable bijection.

Whole-program comparison and positive phase gaps make the retained owner
selection injective. The original degree count identifies both finite index
sets, so bounded preimage search constructs an inverse retaining every
original owner rather than replacing the input family.
-/
@[expose] def matching {selected : Phase curve} (bank : PhaseOwners selected) (cubic : sheets = 3) :
    Fin.Bijection sheets sheets :=
  Fin.Bijection.ofInjectiveEndomap bank.index (bank.index_injective cubic)

/-- The complete phase matching retains the actual original selected owner index as its forward map. -/
theorem matching_forward {selected : Phase curve} (bank : PhaseOwners selected) (cubic : sheets = 3)
    (index : Fin sheets) : (bank.matching cubic).forward index = bank.index index := rfl

/-- One retained phase-power sampler and its original prepared division value. -/
@[expose] def Samples (selected : Phase curve) : Type 1 :=
  (index : Fin sheets) →
    (_samples : { actual : GeometricApproximation // actual = phaseSamples selected index.val }) ×
      { value : CoherentNamed // value = phaseValue selected index.val }

/-- Actual phase-power samplers retained beside their same original complete owner bank. -/
@[expose] def Preparation (selected : Phase curve) : Type 1 :=
  Samples selected × PhaseOwners selected

/-- Equality of the original sampler transports its same whole-ball prepared value. -/
private theorem prepared_eq {actual original : GeometricApproximation} (same : actual = original)
    (possible : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation original.toApproximation).name.process) :
    actual.prepared (Eq.mpr (congrArg (fun samples : GeometricApproximation =>
      Process.Apart.Possible.PossibleApart
        (CoherentNamed.ofApproximation samples.toApproximation).name.process) same) possible) =
      original.prepared possible := by
  cases same
  rfl

/-- Compare the actual saved power sampler and prepared value using the original named-power schedule. -/
private def prepared_power_equivalent (factor : GeometricApproximation) (value : CoherentNamed)
    (same : NamedEquivalent (CoherentNamed.ofApproximation factor.toApproximation).name value.name)
    (power : Nat) (samples : GeometricApproximation) (samples_eq : samples = factor.power power)
    (possible : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation samples.toApproximation).name.process)
    (powerValue : CoherentNamed) (powerValue_eq : powerValue = samples.prepared possible) :
    NamedEquivalent powerValue.name (Name.Coherent.Power.namedPower value power).name :=
  Eq.mpr (congrArg (fun actual : CoherentNamed =>
    NamedEquivalent actual.name (Name.Coherent.Power.namedPower value power).name) powerValue_eq)
    ((samples.preparedEquivalent possible).symm.trans
      ((factor.power_equivalent_namedPower_of_samples power samples (fun index =>
        (congrArg (fun actual : GeometricApproximation => actual.sample index) samples_eq).trans
          (factor.power_sample power index))).trans
        (Name.Coherent.Power.namedPower_respects (CoherentNamed.ofApproximation factor.toApproximation)
          value same power)))

/-- Transport the saved power value through the original compose and unit-multiple comparisons. -/
private def prepared_power_unit (value : CoherentNamed)
    (unit : NamedEquivalent (Name.Coherent.Power.namedPower value sheets).name
      (CoherentNamed.Coherence.exact 1).name)
    (power : Nat) (powerValue : CoherentNamed)
    (equivalent : NamedEquivalent powerValue.name (Name.Coherent.Power.namedPower value power).name) :
    NamedEquivalent (Name.Coherent.Power.namedPower powerValue sheets).name
      (CoherentNamed.Coherence.exact 1).name := by
  have multiple := Name.Coherent.Power.namedPower_unit_multiple value sheets unit power
  rw [Nat.mul_comm sheets power] at multiple
  exact (Name.Coherent.Power.namedPower_respects powerValue
    (Name.Coherent.Power.namedPower value power) equivalent sheets).trans
      ((Name.Coherent.Power.namedPower_compose value power sheets).trans multiple)

/-- Transport the actual original root selection along its whole source-program identity. -/
private def selection_cast
    {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {input : FTA.Squarefree.Input polynomial} (prepared : Global.Assignment.Preparation input)
    {actual original : GeometricApproximation} (same : actual = original)
    (selection : prepared.RootSelection actual) : prepared.RootSelection original := by
  cases same
  exact selection

/-- The default saved-value power comparison retains the original complete finite comparison result. -/
private theorem default_power_comparison (selected : Phase curve) (power : Nat)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :
    (prepared_power_equivalent selected.geometric selected.value
      (GeometricApproximation.ofNamed_equivalent selected.value.name) power
      (phaseSamples selected power) rfl (phasePossibleApart selected power) (phaseValue selected power) rfl).compare
        leftStart rightStart target positive =
      (phase_equivalent selected power).compare leftStart rightStart target positive := by rfl

/-- The default saved-value unit comparison retains the original complete finite comparison result. -/
private theorem default_unit_comparison (selected : Phase curve) (power : Nat)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :
    (prepared_power_unit selected.value selected.namedEquation power (phaseValue selected power)
      (prepared_power_equivalent selected.geometric selected.value
        (GeometricApproximation.ofNamed_equivalent selected.value.name) power
        (phaseSamples selected power) rfl (phasePossibleApart selected power) (phaseValue selected power) rfl)).compare
          leftStart rightStart target positive =
      (phase_unit selected power).compare leftStart rightStart target positive := by rfl

/-- The default supplied-cache entry retains the original complete root selection and its comparison closure. -/
private theorem default_selection (selected : Phase curve)
    (prepared : Global.Assignment.Preparation
      (Power.Isolation.isolationInput (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0)
        curve.rootDegree curve.sheetsAtLeastTwo)) (power : Nat) :
    (let value := phaseValue selected power
     let source := GeometricApproximation.ofNamed value.name
     let equation := (Name.Coherent.Power.namedPower_respects
       (CoherentNamed.ofApproximation source.toApproximation) value
       (GeometricApproximation.ofNamed_equivalent value.name) sheets).trans
         (prepared_power_unit selected.value selected.namedEquation power value
           (prepared_power_equivalent selected.geometric selected.value
             (GeometricApproximation.ofNamed_equivalent selected.value.name) power
             (phaseSamples selected power) rfl (phasePossibleApart selected power) value rfl))
     Power.Localization.selectRoot (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) curve.rootDegree
       curve.sheetsAtLeastTwo prepared source equation) =
      (let value := phaseValue selected power
       let source := GeometricApproximation.ofNamed value.name
       let equation := (Name.Coherent.Power.namedPower_respects
         (CoherentNamed.ofApproximation source.toApproximation) value
         (GeometricApproximation.ofNamed_equivalent value.name) sheets).trans (phase_unit selected power)
       Power.Localization.selectRoot (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) curve.rootDegree
         curve.sheetsAtLeastTwo prepared source equation) := by rfl

/-- Prepare the actual phase samples and original owner selections from one saved factor and unit equation.

Each finite entry computes its power samples, division preparation and
root selection once. The sampler and owner projections close over the
same materialized dependent vector. Original whole-value identities
transport only the indexed result types.
-/
def prepareOfPreparation (selected : Phase curve)
    (prepared : Global.Assignment.Preparation
      (Power.Isolation.isolationInput (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0)
        curve.rootDegree curve.sheetsAtLeastTwo))
    (value : CoherentNamed) (_value_eq : value = selected.value)
    (factor : GeometricApproximation) (factor_eq : factor = selected.geometric)
    (same : NamedEquivalent (CoherentNamed.ofApproximation factor.toApproximation).name value.name)
    (unit : NamedEquivalent (Name.Coherent.Power.namedPower value sheets).name
      (CoherentNamed.Coherence.exact 1).name) : Preparation selected := by
  let bank := Vector.DependentVector.ofFn fun index : Fin sheets =>
    let samples := factor.power index.val
    have samples_eq : samples = phaseSamples selected index.val :=
      congrArg (fun actual : GeometricApproximation => actual.power index.val) factor_eq
    let possible := Eq.mpr (congrArg (fun actual : GeometricApproximation =>
      Process.Apart.Possible.PossibleApart
        (CoherentNamed.ofApproximation actual.toApproximation).name.process) samples_eq)
      (phasePossibleApart selected index.val)
    let powerValue := samples.prepared possible
    have powerValue_eq : powerValue = phaseValue selected index.val :=
      prepared_eq samples_eq (phasePossibleApart selected index.val)
    let source := GeometricApproximation.ofNamed powerValue.name
    have source_eq : source = GeometricApproximation.ofNamed (phaseValue selected index.val).name :=
      congrArg (fun actual : CoherentNamed => GeometricApproximation.ofNamed actual.name) powerValue_eq
    let equation := (Name.Coherent.Power.namedPower_respects
      (CoherentNamed.ofApproximation source.toApproximation) powerValue
      (GeometricApproximation.ofNamed_equivalent powerValue.name) sheets).trans
        (prepared_power_unit value unit index.val powerValue
          (prepared_power_equivalent factor value same index.val samples rfl possible powerValue rfl))
    let selection := Power.Localization.selectRoot
      (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) curve.rootDegree
      curve.sheetsAtLeastTwo prepared source equation
    show ((_samples : { actual : GeometricApproximation // actual = phaseSamples selected index.val }) ×
      { value : CoherentNamed // value = phaseValue selected index.val }) ×
        prepared.RootSelection (GeometricApproximation.ofNamed (phaseValue selected index.val).name) from
      ⟨⟨⟨samples, samples_eq⟩, ⟨powerValue, powerValue_eq⟩⟩, selection_cast prepared source_eq selection⟩
  exact ⟨fun index => (bank.get index).1, prepared, fun index => (bank.get index).2⟩

/-- The retained phase-power preparation keeps the supplied complete isolation value. -/
theorem prepareOfPreparation_preparation (selected : Phase curve)
    (prepared : Global.Assignment.Preparation
      (Power.Isolation.isolationInput (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0)
        curve.rootDegree curve.sheetsAtLeastTwo))
    (value : CoherentNamed) (value_eq : value = selected.value)
    (factor : GeometricApproximation) (factor_eq : factor = selected.geometric)
    (same : NamedEquivalent (CoherentNamed.ofApproximation factor.toApproximation).name value.name)
    (unit : NamedEquivalent (Name.Coherent.Power.namedPower value sheets).name
      (CoherentNamed.Coherence.exact 1).name) :
    (prepareOfPreparation selected prepared value value_eq factor factor_eq same unit).2.1 = prepared := by rfl

/-- Select fixed original phase owners using the supplied retained complete isolation and elimination.

The original default phase sampler and unit comparison specialize the
retained preparation. Every selection keeps its original localization
request and comparison chain; the sampler cache is computed once with it.
-/
@[expose] def ofPreparation (selected : Phase curve)
    (prepared : Global.Assignment.Preparation
      (Power.Isolation.isolationInput (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0)
        curve.rootDegree curve.sheetsAtLeastTwo)) : PhaseOwners selected :=
  (prepareOfPreparation selected prepared selected.value rfl selected.geometric rfl
    (GeometricApproximation.ofNamed_equivalent selected.value.name) selected.namedEquation).2

/-- Construct fixed original phase owners with one complete automatic unit-isolation preparation. -/
def ofPhase (selected : Phase curve) : PhaseOwners selected :=
  let input := Power.Isolation.isolationInput (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0)
    curve.rootDegree curve.sheetsAtLeastTwo
  let prepared := Global.Assignment.Preparation.ofInput input
  ofPreparation selected prepared

/-- Preparing a phase bank retains the supplied original complete isolation preparation exactly. -/
theorem ofPreparation_preparation (selected : Phase curve)
    (prepared : Global.Assignment.Preparation
      (Power.Isolation.isolationInput (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0)
        curve.rootDegree curve.sheetsAtLeastTwo)) :
    (ofPreparation selected prepared).1 = prepared := by rfl

/-- The original phase-bank owner index is the same original power-root localization degree index. -/
theorem index_eq_ownerIndex {selected : Phase curve} (bank : PhaseOwners selected) (index : Fin sheets) :
    bank.index index = Power.Localization.ownerIndex (bank.2 index) := by
  rcases bank with ⟨⟨elimination, output, eliminationSame, outputSame⟩, entries⟩
  cases outputSame
  apply Fin.ext
  rfl

/-- Comparison to an original isolated unit root identifies the actual phase bank's same original owner index. -/
theorem index_of_isolation_equivalent {selected : Phase curve} (bank : PhaseOwners selected)
    (phaseIndex ownerIndex : Fin sheets)
    (same : NamedEquivalent (phaseValue selected phaseIndex.val).name
      (Riemann.RootContinuation.CoherentRoot.named
        (Power.Isolation.Track.isolatedTrack (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0)
          curve.rootDegree curve.sheetsAtLeastTwo ownerIndex)).name) : bank.index phaseIndex = ownerIndex :=
  (bank.index_eq_ownerIndex phaseIndex).trans
    (Power.Localization.ownerIndex_eq_of_named_equivalent (bank.2 phaseIndex) ownerIndex
      ((GeometricApproximation.ofNamed_equivalent (phaseValue selected phaseIndex.val).name).trans same))

/-- The same retained positive-circuit preparation supplies the complete original phase-owner bank. -/
def ofCircuit (prepared : Power.Unit.Circuit.Phase curve.rootDegree curve.sheetsAtLeastTwo) :
    PhaseOwners prepared.selected := ofPreparation prepared.selected prepared.1.1

/-- The actual zeroth circuit-phase program retains its same original exact identity owner index. -/
theorem index_zero_circuit (prepared : Power.Unit.Circuit.Phase curve.rootDegree curve.sheetsAtLeastTwo)
    (bank : PhaseOwners prepared.selected) :
    bank.index ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo⟩ = prepared.1.index := by
  have constant : NamedEquivalent (phaseValue prepared.selected 0).name (CoherentNamed.Coherence.exact 1).name :=
    phase_equivalent prepared.selected 0
  have identity := prepared.1.equivalent
  rw [prepared.1.ownerTrack_eq] at identity
  exact bank.index_of_isolation_equivalent _ prepared.1.index (constant.trans identity)

/-- The actual first phase-power program retains the selected phase's same original isolation owner index. -/
theorem index_one {selected : Phase curve} (bank : PhaseOwners selected) :
    bank.index ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) curve.sheetsAtLeastTwo⟩ = selected.1 := by
  have first : NamedEquivalent (phaseValue selected 1).name selected.value.name :=
    (phase_equivalent selected 1).trans (Arithmetic.Mul.coherentMul_one_left selected.value)
  exact bank.index_of_isolation_equivalent _ selected.1
    (first.trans (Power.Unit.Nonidentity.isolationEquivalent (atLeastTwo := curve.sheetsAtLeastTwo) selected))

/-- The actual first circuit-phase program retains the original positive circuit's successor of the identity index. -/
theorem index_one_circuit (prepared : Power.Unit.Circuit.Phase curve.rootDegree curve.sheetsAtLeastTwo)
    (bank : PhaseOwners prepared.selected) :
    bank.index ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) curve.sheetsAtLeastTwo⟩ =
      (Progressive.Power.Unit.Circuit.Monodromy.permutation curve.rootDegree curve.sheetsAtLeastTwo).forward
        prepared.1.index := bank.index_one.trans prepared.selected_index

/-- Advance the actual original unit-root owners through the retained phase powers' complete matching. -/
def successorPermutation {selected : Phase curve} (bank : PhaseOwners selected) (cubic : sheets = 3) :
    Fin.Bijection sheets sheets :=
  let matching := bank.matching cubic
  matching.conjugate
    (Fin.Cyclic.Successor.bijection (Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo))

/-- The actual unit phase-power programs connect the complete original unit isolation in one finite cycle. -/
theorem successorPermutation_isSingleCycle {selected : Phase curve} (bank : PhaseOwners selected) (cubic : sheets = 3) :
    Fin.Bijection.IsSingleCycle (bank.successorPermutation cubic) :=
  Fin.Bijection.IsSingleCycle.conjugate (bank.matching cubic)
    (Fin.Cyclic.Successor.bijection_isSingleCycle (Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo))

/-- The original phase-power matching intertwines finite successor with the same retained unit-owner action. -/
theorem successorPermutation_forward {selected : Phase curve} (bank : PhaseOwners selected) (cubic : sheets = 3)
    (index : Fin sheets) :
    (bank.successorPermutation cubic).forward (bank.index index) =
      bank.index (Fin.Cyclic.Successor.cyclicSuccessor
        (Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo) index) := by
  have matched := Fin.Bijection.conjugate_forward (bank.matching cubic)
    (Fin.Cyclic.Successor.bijection (Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo)) index
  change (bank.successorPermutation cubic).forward ((bank.matching cubic).forward index) =
    (bank.matching cubic).forward
      (Fin.Cyclic.Successor.cyclicSuccessor
        (Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo) index) at matched
  rw [bank.matching_forward, bank.matching_forward] at matched
  exact matched

/-- Actual cubic phase-power succession agrees on every original index with the retained positive power circuit.

The exact identity program fixes the same original start owner. Its first
successor is the actual circuit-selected phase, and both original actions
are complete three-cycles. Their common directed identity edge therefore
identifies every forward owner transport, preserving the original labels.
-/
theorem successorPermutation_same_circuit (cubic : sheets = 3)
    (prepared : Power.Unit.Circuit.Phase curve.rootDegree curve.sheetsAtLeastTwo)
    (bank : PhaseOwners prepared.selected) :
    Fin.Bijection.Same (bank.successorPermutation cubic)
      (Progressive.Power.Unit.Circuit.Monodromy.permutation curve.rootDegree curve.sheetsAtLeastTwo) := by
  subst sheets
  apply Fin.Bijection.IsSingleCycle.same_of_three_edge (bank.successorPermutation_isSingleCycle rfl)
    (Progressive.Power.Unit.Circuit.Monodromy.permutation_isSingleCycle curve.rootDegree curve.sheetsAtLeastTwo)
    prepared.1.index
  have matched := bank.successorPermutation_forward rfl ⟨0, by decide⟩
  change (bank.successorPermutation rfl).forward (bank.index ⟨0, by decide⟩) = bank.index ⟨1, by decide⟩ at matched
  rw [bank.index_zero_circuit prepared, bank.index_one_circuit prepared] at matched
  exact matched

end PhaseOwners

/-- Multiply the original parameter samples by the same displayed power of the retained phase samples. -/
@[expose] def parameter (selected : Phase curve) (power : Nat) (input : GeometricApproximation) :
    GeometricApproximation :=
  (phaseSamples selected power).mul input

/-- The actual phase-power parameter retains the product of its original phase and input candidate floors. -/
@[expose] def parameterPossibleApart (selected : Phase curve) (power : Nat) (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation (parameter selected power input).toApproximation).name.process :=
  (parameter selected power input).possibleApart (selected.apart.certificate.lowerSq ^ power * apart.lowerSq)
    (Order.Arithmetic.mul_pos_direct
      (Order.Arithmetic.pow_pos_direct selected.apart.certificate.positive power) apart.positive) (by
      intro index
      have phaseLower := (phaseSamples selected power).sample_lower (phasePossibleApart selected power) index
      have inputLower := input.sample_lower apart index
      rw [parameter, GeometricApproximation.mul_sample, Gaussian.Norm.Basic.normSq_mul]
      exact (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct phaseLower apart.positive.le).trans
        (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct inputLower
          (Gaussian.Norm.Basic.normSq_nonneg ((phaseSamples selected power).sample index))))

/-- The prepared phase-power parameter agrees with the product of its same prepared phase and original input. -/
@[expose] def preparedParameter_equivalent (selected : Phase curve) (power : Nat) (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    NamedEquivalent ((parameter selected power input).prepared (parameterPossibleApart selected power input apart)).name
      (CoherentNamed.mul (phaseValue selected power) (input.prepared apart)).name := by
  let phase := phaseSamples selected power
  have product := Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise
    phase.toApproximation input.toApproximation (parameter selected power input).toApproximation
    (fun index => phase.mul_sample input index)
  have originals := Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
    (CoherentNamed.ofApproximation phase.toApproximation) (phaseValue selected power)
    (CoherentNamed.ofApproximation input.toApproximation) (input.prepared apart)
    (phase.preparedEquivalent (phasePossibleApart selected power)) (input.preparedEquivalent apart)
  exact ((parameter selected power input).preparedEquivalent
    (parameterPossibleApart selected power input apart)).symm.trans (product.symm.trans originals)

/-- The original retained phase-power geometry preserves the actual balanced infinity polynomial evaluation. -/
@[expose] def polynomial_invariant (selected : Phase curve) (power : Nat) (input : GeometricApproximation) :
    NamedEquivalent
      (Horner.polynomialEval (curve.toCurve.infinityPolynomial curve.toCurve.infinityBasePower)
        (CoherentNamed.ofApproximation (parameter selected power input).toApproximation)).name
      (Horner.polynomialEval (curve.toCurve.infinityPolynomial curve.toCurve.infinityBasePower)
        (CoherentNamed.ofApproximation input.toApproximation)).name := by
  have unit := phase_unit selected power
  have original := Name.Coherent.Power.namedPower_respects
    (CoherentNamed.ofApproximation (phaseSamples selected power).toApproximation) (phaseValue selected power)
    ((phaseSamples selected power).preparedEquivalent (phasePossibleApart selected power)) sheets
  rw [curve.infinityBasePower_eq]
  exact Substitution.unit_phase (Dense.Gaussian.Reciprocal.reversed curve.polynomial) sheets
    (phaseSamples selected power) input (original.trans unit)

/-- A common sample bound for every displayed finite phase-orbit index. -/
@[expose] def phaseBound (selected : Phase curve) : Fraction.Rational :=
  (selected.geometric.centerBound + 1) ^ sheets

/-- The computed common phase sample bound is nonnegative. -/
theorem phaseBound_nonnegative (selected : Phase curve) : 0 ≤ phaseBound selected :=
  Order.Arithmetic.pow_nonneg_direct
    (Order.Arithmetic.add_le_add_direct selected.geometric.centerBound_nonneg
      (show (0 : Fraction.Rational) ≤ 1 by decide)) sheets

/-- Every indexed original phase-power stream uses at most the same computed common bound. -/
theorem phaseBound_covers (selected : Phase curve) (index : Fin sheets) :
    (phaseSamples selected index.val).centerBound ≤ phaseBound selected :=
  selected.geometric.power_centerBound_le (Nat.le_of_lt index.isLt)

/-- One positive common radius pays the original one-step domain and every displayed phase-power parameter. -/
@[expose] def radius (selected : Phase curve) (sheet : Fin sheets) : Fraction.Rational :=
  min (Deck.radius selected sheet)
    (variationRadius (4 * (curve.toCurve.infinityInverseCoordinates sheet).radius ^ 2) (phaseBound selected))

/-- Compute the original common radius from the supplied inverse bank and saved phase sample bound. -/
def radiusOfFactor (selected : Phase curve) (sheet : Fin sheets)
    (bank : { actual : Track.Neighborhood.Coordinates (curve.toCurve.infinityNeighborhoods sheet).2.2 //
      actual = curve.toCurve.infinityInverseCoordinates sheet })
    (factor : { actual : GeometricApproximation // actual = selected.geometric }) :
    { value : Fraction.Rational // value = radius selected sheet } := by
  let coordinates := bank.val
  let stepRadius := min coordinates.radius
    (variationRadius (4 * coordinates.radius ^ 2) factor.val.centerBound)
  let bound := (factor.val.centerBound + 1) ^ sheets
  let result := min stepRadius (variationRadius (4 * coordinates.radius ^ 2) bound)
  refine ⟨result, ?_⟩
  have factorSame := congrArg (fun actual : GeometricApproximation =>
    min (min coordinates.radius (variationRadius (4 * coordinates.radius ^ 2) actual.centerBound))
      (variationRadius (4 * coordinates.radius ^ 2) ((actual.centerBound + 1) ^ sheets))) factor.property
  have bankSame := congrArg (fun actual : Track.Neighborhood.Coordinates
      (curve.toCurve.infinityNeighborhoods sheet).2.2 =>
    min (min actual.radius (variationRadius (4 * actual.radius ^ 2) selected.geometric.centerBound))
      (variationRadius (4 * actual.radius ^ 2) ((selected.geometric.centerBound + 1) ^ sheets))) bank.property
  exact factorSame.trans bankSame

/-- The shared phase-orbit parameter radius is strictly positive. -/
theorem radius_positive (selected : Phase curve) (sheet : Fin sheets) : 0 < radius selected sheet :=
  Fraction.Order.Basic.lt_min (Deck.radius_positive selected sheet)
    (variationRadius_positive
      (Order.Arithmetic.mul_pos_direct (by decide)
        (Order.Arithmetic.pow_pos_direct
          (curve.toCurve.infinityInverseCoordinates sheet).radius_positive 2)) (phaseBound_nonnegative selected))

/-- The original phase-orbit square has at most half its original inverse bank's radius.

The retained phase sample bound is at least one. The same variation
payment therefore bounds the squared orbit radius by the source bank
radius squared with enough margin to pay the factor two.
-/
theorem radius_le_half_original (selected : Phase curve) (sheet : Fin sheets) :
    radius selected sheet ≤ (curve.toCurve.infinityInverseCoordinates sheet).radius / 2 := by
  let bank := curve.toCurve.infinityInverseCoordinates sheet
  let width := radius selected sheet
  have base : (1 : Rational) ≤ selected.geometric.centerBound + 1 :=
    (Fraction.Field.zero_add 1).symm.trans_le
      (Order.Arithmetic.add_le_add_right_direct selected.geometric.centerBound_nonneg 1)
  have weight : 1 ≤ phaseBound selected := by
    calc
      (1 : Rational) = 1 ^ sheets := (one_pow sheets).symm
      _ ≤ _ := Order.Arithmetic.pow_le_pow_direct (by decide) base sheets
  have widthSq : 0 ≤ width ^ 2 := Order.Arithmetic.sq_nonneg_direct width
  have paid : phaseBound selected * (8 * width ^ 2) ≤ (4 * bank.radius ^ 2) / 4 :=
    variation_error_le_quarter (phaseBound_nonnegative selected) (radius_positive selected sheet).le
      (Fraction.Order.Basic.min_le_right (Deck.radius selected sheet) _)
  have squareBound : (width * 2) ^ 2 ≤ bank.radius ^ 2 := by
    calc
      _ = 4 * width ^ 2 := by ring1
      _ ≤ 8 * width ^ 2 := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide) widthSq
      _ = 1 * (8 * width ^ 2) := (Fraction.Field.one_mul _).symm
      _ ≤ phaseBound selected * (8 * width ^ 2) := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct weight
        (Order.Arithmetic.mul_nonneg_direct (by decide) widthSq)
      _ ≤ (4 * bank.radius ^ 2) / 4 := paid
      _ = bank.radius ^ 2 := by
        apply Fraction.Field.mul_right_cancel_of_ne (show (4 : Rational) ≠ 0 by decide)
        exact (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)).trans (by ring1)
  exact (Order.Field.le_div_iff_pos (by decide : (0 : Rational) < 2)).mpr
    (Order.Arithmetic.le_of_sq_le_sq_direct bank.radius_positive.le squareBound)

/-- The same original infinity origin and computed common phase-orbit radius form its retained parameter square. -/
@[expose] def box (selected : Phase curve) (sheet : Fin sheets) : Box :=
  Box.Square.Centered.BoxTransport.centeredBox 0 (radius selected sheet) (radius_positive selected sheet).le

/-- The shared phase-orbit parameter square contains its original infinity origin. -/
theorem origin_inside (selected : Phase curve) (sheet : Fin sheets) : (box selected sheet).Contains 0 :=
  centeredBox_center 0 (radius_positive selected sheet).le

/-- The shared phase-orbit parameter square is proper. -/
theorem box_proper (selected : Phase curve) (sheet : Fin sheets) : (box selected sheet).Proper :=
  centeredBox_proper 0 (radius_positive selected sheet)

/-- The shared phase-orbit square refines the original retained one-step parameter domain. -/
theorem refines_step (selected : Phase curve) (sheet : Fin sheets) :
    (box selected sheet).Refines (Deck.box selected sheet) :=
  centeredBox_refines 0 (radius_positive selected sheet).le (Deck.radius_positive selected sheet).le
    (Fraction.Order.Basic.min_le_left _ _)

/-- Every original parameter in the common orbit square stays in its original inverse-coordinate region. -/
theorem input_inside (selected : Phase curve) (sheet : Fin sheets) {point : Gaussian.Basic.Canonical}
    (inside : (box selected sheet).Contains point) :
    (curve.toCurve.infinityInverseCoordinates sheet).box.Contains point :=
  Deck.input_inside selected sheet ((refines_step selected sheet).contains inside)

/-- Every retained finite phase-power parameter sample remains in the same original infinity inverse chart. -/
theorem parameter_inside (selected : Phase curve) (sheet index : Fin sheets) (input : GeometricApproximation)
    (position : Nat) (inside : (box selected sheet).Contains (input.sample position)) :
    (curve.toCurve.infinityInverseCoordinates sheet).box.Contains
      ((parameter selected index.val input).sample position) := by
  have distance := (box selected sheet).normSq_sub_le_diagonalSq inside (origin_inside selected sheet)
  rw [Gaussian.Basic.sub_zero, box, Box.Square.Centered.BoxTransport.centeredBox_diagonalSq] at distance
  have phaseBound := ((phaseSamples selected index.val).sample_bounded position).trans
    (phaseBound_covers selected index)
  have movement := (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct phaseBound
    (Gaussian.Norm.Basic.normSq_nonneg (input.sample position))).trans
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct distance (phaseBound_nonnegative selected))
  have paid := variation_error_le_quarter (phaseBound_nonnegative selected) (radius_positive selected sheet).le
    (Fraction.Order.Basic.min_le_right (Deck.radius selected sheet) _)
  have quarter : (4 * (curve.toCurve.infinityInverseCoordinates sheet).radius ^ 2) / 4 =
      (curve.toCurve.infinityInverseCoordinates sheet).radius ^ 2 := by
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.mul_comm 4, Fraction.Field.mul_assoc,
      Fraction.Field.mul_inv_cancel 4 (by decide), Fraction.Field.mul_one_direct]
  apply Box.Square.Centered.centeredBox_contains_of_normSq_sub_le
    (curve.toCurve.infinityInverseCoordinates sheet).radius_positive.le
  change Gaussian.Norm.Basic.normSq ((parameter selected index.val input).sample position - 0) ≤ _
  rw [Gaussian.Basic.sub_zero, parameter, GeometricApproximation.mul_sample, Gaussian.Norm.Basic.normSq_mul]
  exact (movement.trans paid).trans_eq quarter

/-- The original one-step cache pair and all finite phase-power caches on their same shared parameter square.

The exact pair retains the original source, parameter stream and all
computed containment proofs. Its finite bank contains the original
progressive inverse-coordinate families for every displayed phase power.
-/
@[expose] def Coordinates (selected : Phase curve) (sheet : Fin sheets) (input : GeometricApproximation)
    (inside : ∀ position, (box selected sheet).Contains (input.sample position)) : Type 1 :=
  Deck.Coordinates selected sheet input (fun position => (refines_step selected sheet).contains (inside position)) ×
    ((index : Fin sheets) → (curve.toCurve.infinityInverseCoordinates sheet).Progressive
      (parameter selected index.val input)
      (fun position => parameter_inside selected sheet index input position (inside position)))

namespace Coordinates

variable {selected : Phase curve} {sheet : Fin sheets} {input : GeometricApproximation}
  {inside : ∀ position, (box selected sheet).Contains (input.sample position)}

/-- Construct the original cache pair and materialized phase-power bank from one retained inverse-coordinate owner. -/
@[expose] def ofInput (selected : Phase curve) (sheet : Fin sheets) (input : GeometricApproximation)
    (inside : ∀ position, (box selected sheet).Contains (input.sample position)) :
    Coordinates selected sheet input inside :=
  let coordinates := curve.toCurve.infinityInverseCoordinates sheet
  let stepInside := fun position => (refines_step selected sheet).contains (inside position)
  let original := Coordinates.Progressive.ofInput coordinates input
    (fun position => Deck.input_inside selected sheet (stepInside position))
  let successor := Coordinates.Progressive.ofInput coordinates
    (Deck.parameter selected input)
    (fun position => Deck.parameter_inside selected sheet input position (stepInside position))
  let bank := Data.Vector.DependentVector.ofFn fun index =>
    Coordinates.Progressive.ofInput coordinates
      (parameter selected index.val input)
      (fun position => parameter_inside selected sheet index input position (inside position))
  ⟨⟨original, successor⟩, fun index => bank.get index⟩

/-- Prepare the actual input once and transport only the original progressive cache type. -/
private def progressive_input
    {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {degree : Nat.Positive.RootDegree} {count : Nat} {site : ObservationNeighborhood polynomial count}
    {ambient : Box} {track : Power.Track (polynomial.eval site.center) degree ambient}
    {neighborhood : Track.Neighborhood polynomial degree site track}
    (actualPolynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial)
    (polynomialSame : actualPolynomial = polynomial)
    (actualSite : ObservationNeighborhood polynomial count) (siteSame : actualSite = site)
    (coordinates : Track.Neighborhood.Coordinates neighborhood)
    (original actual : GeometricApproximation) (same : actual = original)
    (inside : ∀ position, coordinates.box.Contains (original.sample position)) :
    Track.Neighborhood.Coordinates.Progressive coordinates original inside := by
  subst site
  subst polynomial
  let actualInside := fun position => Eq.mpr
    (congrArg (fun samples : GeometricApproximation => coordinates.box.Contains (samples.sample position)) same)
    (inside position)
  let result := Track.Neighborhood.Coordinates.Progressive.ofInput
    (polynomial := actualPolynomial) (site := actualSite) coordinates actual actualInside
  have transport {first last : GeometricApproximation} (equal : first = last)
      (firstInside : ∀ position, coordinates.box.Contains (first.sample position))
      (lastInside : ∀ position, coordinates.box.Contains (last.sample position))
      (retained : Track.Neighborhood.Coordinates.Progressive coordinates first firstInside) :
      Track.Neighborhood.Coordinates.Progressive coordinates last lastInside := by
    cases equal
    exact retained
  exact transport same actualInside inside result

/-- Transport containment between equal inverse-coordinate owners. -/
private theorem contains_of_same_source
    (firstSource lastSource : curve.toCurve.InfinityNeighborhood)
    (sourceSame : firstSource = lastSource)
    (first : Track.Neighborhood.Coordinates firstSource.2.2)
    (last : Track.Neighborhood.Coordinates lastSource.2.2)
    (bankSame : HEq first last) (point : Gaussian.Basic.Canonical)
    (contained : last.box.Contains point) : first.box.Contains point := by
  cases sourceSame
  cases bankSame
  exact contained

/-- Transport a retained progressive cache between equal inverse-coordinate owners. -/
private def progressive_of_same_source
    (firstSource lastSource : curve.toCurve.InfinityNeighborhood)
    (sourceSame : firstSource = lastSource)
    (first : Track.Neighborhood.Coordinates firstSource.2.2)
    (last : Track.Neighborhood.Coordinates lastSource.2.2)
    (bankSame : HEq first last) (input : GeometricApproximation)
    (firstInside : ∀ position, first.box.Contains (input.sample position))
    (lastInside : ∀ position, last.box.Contains (input.sample position))
    (retained : first.Progressive input firstInside) : last.Progressive input lastInside := by
  cases sourceSame
  cases bankSame
  exact retained

/-- Construct the original inverse-cache bank using the supplied retained source, inverse bank and phase samplers. -/
def ofSamples (selected : Phase curve) (sheet : Fin sheets) (input : GeometricApproximation)
    (inside : ∀ position, (box selected sheet).Contains (input.sample position))
    (source : { actual : curve.toCurve.InfinityNeighborhood // actual = curve.toCurve.infinityNeighborhoods sheet })
    (inverse : { actual : Track.Neighborhood.Coordinates (curve.toCurve.infinityNeighborhoods sheet).2.2 //
      actual = curve.toCurve.infinityInverseCoordinates sheet })
    (polynomial : {actual : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial //
      actual = curve.toCurve.infinityPolynomial curve.toCurve.infinityBasePower})
    (site : {actual : ObservationNeighborhood (curve.toCurve.infinityPolynomial curve.toCurve.infinityBasePower) 0 //
      actual = curve.toCurve.infinityObservation})
    (factor : { actual : GeometricApproximation // actual = selected.geometric })
    (samples : (index : Fin sheets) →
      { actual : GeometricApproximation // actual = phaseSamples selected index.val }) :
    Coordinates selected sheet input inside := by
  let sourceValue := source.val
  let coordinates : Track.Neighborhood.Coordinates sourceValue.2.2 :=
    Eq.mpr (congrArg (fun actual : curve.toCurve.InfinityNeighborhood =>
      Track.Neighborhood.Coordinates actual.2.2) source.property) inverse.val
  have cast_same {first last : curve.toCurve.InfinityNeighborhood} (equal : first = last)
      (bank : Track.Neighborhood.Coordinates last.2.2) :
      HEq (Eq.mpr (congrArg (fun actual : curve.toCurve.InfinityNeighborhood =>
        Track.Neighborhood.Coordinates actual.2.2) equal) bank) bank := by
    cases equal
    rfl
  have bankSame : HEq coordinates (curve.toCurve.infinityInverseCoordinates sheet) :=
    (cast_same source.property inverse.val).trans (heq_of_eq inverse.property)
  let originalBank := curve.toCurve.infinityInverseCoordinates sheet
  let stepInside := fun position => (refines_step selected sheet).contains (inside position)
  let originalInside := fun position => Deck.input_inside selected sheet (stepInside position)
  let successorInside := fun position => Deck.parameter_inside selected sheet input position (stepInside position)
  let phaseInside := fun index position => parameter_inside selected sheet index input position (inside position)
  let moveInside := fun {stream : GeometricApproximation}
      (read : ∀ position, originalBank.box.Contains (stream.sample position)) position =>
    contains_of_same_source sourceValue (curve.toCurve.infinityNeighborhoods sheet) source.property
      coordinates originalBank bankSame (stream.sample position) (read position)
  let original := progressive_input polynomial.val polynomial.property site.val site.property
    coordinates input input rfl (moveInside originalInside)
  let successor := progressive_input polynomial.val polynomial.property site.val site.property
    coordinates (Deck.parameter selected input) (factor.val.mul input)
    (congrArg (fun actual : GeometricApproximation => actual.mul input) factor.property)
    (moveInside successorInside)
  let bank := Vector.DependentVector.ofFn fun index : Fin sheets =>
    progressive_input polynomial.val polynomial.property site.val site.property
      coordinates (parameter selected index.val input) ((samples index).val.mul input)
      (congrArg (fun actual : GeometricApproximation => actual.mul input) (samples index).property)
      (moveInside (phaseInside index))
  let moveCache := fun {stream : GeometricApproximation}
      (read : ∀ position, originalBank.box.Contains (stream.sample position))
      (saved : coordinates.Progressive stream (moveInside read)) =>
    progressive_of_same_source sourceValue (curve.toCurve.infinityNeighborhoods sheet) source.property
      coordinates originalBank bankSame stream (moveInside read) read saved
  exact ⟨⟨moveCache originalInside original, moveCache successorInside successor⟩,
    fun index => moveCache (phaseInside index) (bank.get index)⟩


/-- Read the actual affine y program from the same original inverse-cache bank entry and prepared rotated parameter. -/
@[expose] def value (coordinates : Coordinates selected sheet input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (index : Fin sheets) : CoherentNamed :=
  Infinity.progressiveValue curve.toCurve sheet (parameter selected index.val input)
    (fun position => parameter_inside selected sheet index input position (inside position)) (coordinates.2 index)
    (parameterPossibleApart selected index.val input apart)

/-- The actual phase-power bank entry's unit value agrees with its same original unrotated cache family. -/
@[expose] def unit_equivalent (coordinates : Coordinates selected sheet input inside) (index : Fin sheets) :
    NamedEquivalent (Coordinates.Progressive.value (coordinates.2 index)).name
      (Coordinates.Progressive.value coordinates.1.1).name :=
  Coordinates.Progressive.equivalent_of_parameter_values
    (coordinates.2 index) coordinates.1.1 (polynomial_invariant selected index.val input)

/-- Every actual affine phase-power bank value agrees with its same original algebraic phase-orbit reading.

The original source inverse identifies both unit values. Product division
retains the actual rotated parameter preparation and original phase-power
preparation; its named-power readback then restores the same original phase
and multiplied division count of the retained orbit reading.
-/
@[expose] def value_equivalent (coordinates : Coordinates selected sheet input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (index : Fin sheets) : NamedEquivalent (coordinates.value apart index).name
      (coordinates.1.phaseValue apart index).name := by
  let originalParameter := input.prepared apart
  let rotatedParameter := (parameter selected index.val input).prepared
    (parameterPossibleApart selected index.val input apart)
  let originalUnit := Coordinates.Progressive.value coordinates.1.1
  let rotatedUnit := Coordinates.Progressive.value (coordinates.2 index)
  let rotatedApart := (parameter selected index.val input).preparedApart
    (parameterPossibleApart selected index.val input apart)
  let originalValue := Infinity.progressiveValue curve.toCurve sheet input
    (fun position => Deck.input_inside selected sheet ((refines_step selected sheet).contains (inside position)))
    coordinates.1.1 apart
  have numerators := CoherentNamed.divPower.respects rotatedUnit originalUnit rotatedParameter rotatedParameter
    rotatedApart rotatedApart (coordinates.unit_equivalent index) (NamedEquivalent.refl _)
    curve.toCurve.infinityRootPower
  have separate := CoherentNamed.divPower.by_product originalUnit rotatedParameter (phaseValue selected index.val)
    originalParameter rotatedApart (phaseApart selected index.val) (input.preparedApart apart)
    (preparedParameter_equivalent selected index.val input apart) curve.toCurve.infinityRootPower
  have originalPhase := CoherentNamed.divPower.by_namedPower originalValue (phaseValue selected index.val)
    selected.value
    (phaseApart selected index.val) selected.apart index.val curve.toCurve.infinityRootPower
    (phase_equivalent selected index.val)
  exact numerators.trans (separate.trans originalPhase)

/-- Equivalent retained parameter streams preserve every actual phase-power reading of the original infinity bank.

The same original phase and original inverse source remain fixed. Each
actual bank first compares to its own unrotated cache; the original inverse
comparison and separate parameter preparations identify those readings.
Repeated division by the same retained phase transports every finite entry.
-/
def value_respects {otherInput : GeometricApproximation}
    {otherInside : ∀ position, (box selected sheet).Contains (otherInput.sample position)}
    (first : Coordinates selected sheet input inside) (second : Coordinates selected sheet otherInput otherInside)
    (firstApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (secondApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation otherInput.toApproximation).name.process)
    (parameters : Equivalent input.toApproximation otherInput.toApproximation) (index : Fin sheets) :
    NamedEquivalent (first.value firstApart index).name (second.value secondApart index).name := by
  have originals := Infinity.progressiveValue_respects curve.toCurve sheet input otherInput
    first.1.1 second.1.1 firstApart secondApart parameters
  have orbits := CoherentNamed.divPower.respects
    (Infinity.progressiveValue curve.toCurve sheet input _ first.1.1 firstApart)
    (Infinity.progressiveValue curve.toCurve sheet otherInput _ second.1.1 secondApart)
    selected.value selected.value selected.apart selected.apart originals (NamedEquivalent.refl _)
    (index.val * curve.toCurve.infinityRootPower)
  exact (first.value_equivalent firstApart index).trans
    (orbits.trans (second.value_equivalent secondApart index).symm)

/-- The actual finite infinity bank's successor reading is its same retained phase quotient, including wraparound.

Both readings are reconstructed from their original phase-power inverse
caches. Their comparisons to the common original algebraic orbit retain
the same unrotated cache and parameter preparation. The original phase's
unit period pays the final wrap as well as every ordinary successor step.
-/
def value_successor (coordinates : Coordinates selected sheet input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (index : Fin sheets) :
    NamedEquivalent
      (coordinates.value apart (Fin.Cyclic.Successor.cyclicSuccessor
        (Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo) index)).name
      (CoherentNamed.divPower (coordinates.value apart index) selected.value selected.apart
        curve.toCurve.infinityRootPower).name := by
  let original := Infinity.progressiveValue curve.toCurve sheet input _ coordinates.1.1 apart
  have algebraic := CoherentNamed.divPower.cyclicSuccessor original selected.value selected.apart
    (Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo)
    selected.namedEquation curve.toCurve.infinityRootPower index
  have numerator := CoherentNamed.divPower.respects
    (coordinates.1.phaseValue apart index) (coordinates.value apart index)
    selected.value selected.value selected.apart selected.apart
    (coordinates.value_equivalent apart index).symm (NamedEquivalent.refl _) curve.toCurve.infinityRootPower
  exact (coordinates.value_equivalent apart
    (Fin.Cyclic.Successor.cyclicSuccessor
      (Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo) index)).trans (algebraic.trans numerator)

/-- Every actual prepared phase-power affine x name agrees with its same original unrotated x program. -/
@[expose] def base_equivalent (selected : Phase curve) (index : Fin sheets) (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    NamedEquivalent
      (Infinity.progressiveBase curve.toCurve (parameter selected index.val input)
        (parameterPossibleApart selected index.val input apart)).name
      (Infinity.progressiveBase curve.toCurve input apart).name := by
  let originalParameter := input.prepared apart
  let rotatedParameter := (parameter selected index.val input).prepared
    (parameterPossibleApart selected index.val input apart)
  let originalBase := Infinity.progressiveBase curve.toCurve input apart
  have unit : NamedEquivalent
      (Name.Coherent.Power.namedPower (phaseValue selected index.val) curve.toCurve.infinityBasePower).name
      (CoherentNamed.Coherence.exact 1).name := by
    rw [curve.infinityBasePower_eq]
    exact phase_unit selected index.val
  have separate := CoherentNamed.divPower.by_product (CoherentNamed.Coherence.exact 1) rotatedParameter
    (phaseValue selected index.val) originalParameter
    ((parameter selected index.val input).preparedApart (parameterPossibleApart selected index.val input apart))
    (phaseApart selected index.val) (input.preparedApart apart)
    (preparedParameter_equivalent selected index.val input apart) curve.toCurve.infinityBasePower
  exact separate.trans (CoherentNamed.divPower.by_unit_power originalBase (phaseValue selected index.val)
    (phaseApart selected index.val) curve.toCurve.infinityBasePower unit)

/-- Every actual phase-power cache reconstructs the original curve equation at the same unrotated affine x name. -/
@[expose] def equation (coordinates : Coordinates selected sheet input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (index : Fin sheets) :
    NamedEquivalent (Name.Coherent.Power.positivePower (coordinates.value apart index) (sheets - 1)).name
      (Horner.polynomialEval curve.polynomial (Infinity.progressiveBase curve.toCurve input apart)).name :=
  let rotatedBase := Infinity.progressiveBase curve.toCurve (parameter selected index.val input)
    (parameterPossibleApart selected index.val input apart)
  let originalBase := Infinity.progressiveBase curve.toCurve input apart
  (Infinity.progressiveEquation curve.toCurve sheet (parameter selected index.val input)
    (fun position => parameter_inside selected sheet index input position (inside position)) (coordinates.2 index)
    (parameterPossibleApart selected index.val input apart)).trans
      (Horner.horner_respects rotatedBase originalBase (CoherentNamed.Coherence.exact 0)
        (CoherentNamed.Coherence.exact 0)
        (base_equivalent selected index input apart) (NamedEquivalent.refl _) curve.polynomial.coeffs)

/-- Actual reconstructed cubic phase-power bank values are pairwise distinct in the original coprime curve fibre. -/
theorem values_distinct (cubic : sheets = 3) (coordinates : Coordinates selected sheet input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (first second : Fin sheets) (different : first ≠ second) :
    NamedEquivalent (coordinates.value apart first).name (coordinates.value apart second).name → False := by
  intro equivalent
  let preparation := Coordinates.Progressive.ValuePreparation.ofCoordinates
    (curve.toCurve.infinityInverseCoordinates sheet)
  exact coordinates.1.phaseValue_distinct cubic apart preparation first second different
    ((coordinates.value_equivalent apart first).symm.trans
      (equivalent.trans (coordinates.value_equivalent apart second)))

end Coordinates

end Purelib.Curves.Superelliptic.Charts.Infinity.Deck.Orbit
