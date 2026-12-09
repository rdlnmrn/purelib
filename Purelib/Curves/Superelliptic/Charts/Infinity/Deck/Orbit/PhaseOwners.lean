module

public import Purelib.Curves.Superelliptic.Charts.Infinity.Deck.Orbit
public import Purelib.Curves.Superelliptic.Monodromy
public import Purelib.Data.Fin.Bijection.Power
public import Purelib.Approximation.Gaussian.Name.Coherent.Division.Power
import Purelib.Approximation.Gaussian.Name.Coherent.Power.Unit
public import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Preparation
import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial
import Purelib.RootIsolation.Power.Unit.Circuit.Chain
import Purelib.RootIsolation.Power.Unit.Circuit.Point
import Purelib.Data.Fin.Bijection.Cycle
import Purelib.Data.Fin.Bijection.Basic
import Purelib.RootIsolation.Power.Track.Value

open Purelib.RootIsolation.Progressive.Power.Unit

/-!
# Actual unit-owner readings under the original circuit action

The original complete unit isolation supplies its tracks directly at their
retained degree indices. The phase-owner matching compares those original
root programs to the retained finite phase powers. For the cubic circuit,
forward transport multiplies by its actual successor phase and reverse
transport divides by that same original phase, including every full wrap.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.Deck.Orbit.PhaseOwners

open Purelib
open Purelib.Data
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Riemann.RootContinuation
open Purelib.Data.Fin
open Purelib.Data.Fin.Cyclic.Successor

variable {sheets : Nat} {curve : CoprimeCurve sheets}

/-- Read the actual track at its original unit-owner index from the same retained complete isolation. -/
@[expose] def track {selected : Phase curve} (bank : PhaseOwners selected) (index : Fin sheets) :=
  bank.1.output.tracks.get (Fin.cast bank.count_eq.symm index)

/-- The degree-indexed retained track is the same original track selected by the actual phase program. -/
theorem track_index {selected : Phase curve} (bank : PhaseOwners selected) (index : Fin sheets) :
    bank.track (bank.index index) = bank.ownerTrack index := by
  rfl

/-- The coherent root program at its original unit-owner label, using the same retained track bank. -/
@[expose] def reading {selected : Phase curve} (bank : PhaseOwners selected) (index : Fin sheets) : CoherentNamed :=
  CoherentRoot.named (bank.track index)

/-- The original unit-owner root program agrees with its same retained actual phase power. -/
def reading_at_phase {selected : Phase curve} (bank : PhaseOwners selected) (index : Fin sheets) :
    NamedEquivalent (bank.reading (bank.index index)).name (phaseValue selected index.val).name := by
  rw [reading, bank.track_index]
  exact (bank.equivalent index).symm

variable {prepared : Power.Unit.Circuit.Phase curve.rootDegree curve.sheetsAtLeastTwo}

/-- The actual unit reading at the original identity owner is the exact unit program. -/
def reading_identity (prepared : Power.Unit.Circuit.Phase curve.rootDegree curve.sheetsAtLeastTwo)
    (bank : PhaseOwners prepared.selected) :
    NamedEquivalent (bank.reading prepared.1.index).name (CoherentNamed.Coherence.exact 1).name := by
  rw [← bank.index_zero_circuit prepared]
  exact (bank.reading_at_phase ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo⟩).trans
    (phase_equivalent prepared.selected 0)

/-- One original forward circuit step multiplies the actual retained unit-owner root reading by its original phase. -/
def reading_forward (prepared : Power.Unit.Circuit.Phase curve.rootDegree curve.sheetsAtLeastTwo)
    (bank : PhaseOwners prepared.selected) (cubic : sheets = 3) (index : Fin sheets) :
    NamedEquivalent (bank.reading (curve.toCurve.powerMonodromy.forward index)).name
      (CoherentNamed.mul (bank.reading index) prepared.selected.value).name := by
  let matching := bank.matching cubic
  let phaseIndex := matching.backward index
  let positive := Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo
  let next := cyclicSuccessor positive phaseIndex
  have originalIndex : bank.index phaseIndex = index :=
    (bank.matching_forward cubic phaseIndex).symm.trans (matching.forward_backward index)
  have acted : curve.toCurve.powerMonodromy.forward (bank.index phaseIndex) = bank.index next :=
    (bank.successorPermutation_same_circuit cubic prepared (bank.index phaseIndex)).symm.trans
      (bank.successorPermutation_forward cubic phaseIndex)
  have nextReading := (bank.reading_at_phase next).trans
    ((phase_equivalent prepared.selected next.val).trans
      (Name.Coherent.Power.namedPower_cyclicSuccessor prepared.selected.value positive
        prepared.selected.namedEquation phaseIndex))
  have previousReading := (bank.reading_at_phase phaseIndex).trans (phase_equivalent prepared.selected phaseIndex.val)
  have product := Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
    (Name.Coherent.Power.namedPower prepared.selected.value phaseIndex.val) (bank.reading (bank.index phaseIndex))
    prepared.selected.value prepared.selected.value previousReading.symm (NamedEquivalent.refl _)
  have agreement : NamedEquivalent (bank.reading (curve.toCurve.powerMonodromy.forward (bank.index phaseIndex))).name
      (CoherentNamed.mul (bank.reading (bank.index phaseIndex)) prepared.selected.value).name :=
    acted.symm ▸ (nextReading.trans product)
  exact Eq.mp (congrArg (fun owner => NamedEquivalent
    (bank.reading (curve.toCurve.powerMonodromy.forward owner)).name
    (CoherentNamed.mul (bank.reading owner) prepared.selected.value).name) originalIndex) agreement

/-- One original reverse circuit step divides the actual retained unit-owner reading by the same original phase. -/
def reading_backward (prepared : Power.Unit.Circuit.Phase curve.rootDegree curve.sheetsAtLeastTwo)
    (bank : PhaseOwners prepared.selected) (cubic : sheets = 3) (index : Fin sheets) :
    NamedEquivalent (bank.reading (curve.toCurve.powerMonodromy.backward index)).name
      (CoherentNamed.div (bank.reading index) prepared.selected.value prepared.selected.apart).name := by
  let previous := curve.toCurve.powerMonodromy.backward index
  have forward := bank.reading_forward prepared cubic previous
  rw [Fin.Bijection.forward_backward] at forward
  exact (Division.Cancellation.coherentMul_cancel_right prepared.selected.value
    (CoherentNamed.div (bank.reading index) prepared.selected.value prepared.selected.apart) (bank.reading previous)
    prepared.selected.apart
    ((Division.Cancellation.coherentDiv_mul_cancel (bank.reading index)
      prepared.selected.value prepared.selected.apart).trans forward)).symm

/-- Every original reverse circuit power divides the same actual unit-owner reading by its retained phase power. -/
def reading_reverse_power (prepared : Power.Unit.Circuit.Phase curve.rootDegree curve.sheetsAtLeastTwo)
    (bank : PhaseOwners prepared.selected) (cubic : sheets = 3) (steps : Nat) (index : Fin sheets) :
    NamedEquivalent (bank.reading ((Fin.Bijection.power curve.toCurve.powerMonodromy.reverse steps).forward index)).name
      (CoherentNamed.divPower (bank.reading index) prepared.selected.value prepared.selected.apart steps).name := by
  induction steps with
  | zero => exact NamedEquivalent.refl _
  | succ steps inductionHypothesis =>
      let previous := (Fin.Bijection.power curve.toCurve.powerMonodromy.reverse steps).forward index
      exact (bank.reading_backward prepared cubic previous).trans
        (Name.Coherent.Division.Equivalence.coherentDiv_respects (bank.reading previous)
          (CoherentNamed.divPower (bank.reading index) prepared.selected.value prepared.selected.apart steps)
          prepared.selected.value prepared.selected.value prepared.selected.apart prepared.selected.apart
          inductionHypothesis (NamedEquivalent.refl _))

-- Scalar transports retain the original concrete circuit-start constructors opaquely.
attribute [local irreducible] Power.Unit.Circuit.Chain.unitCircuitChain
  Power.Unit.Circuit.Vertex.unitCircuitVertex Power.Unit.Circuit.Point.unitCircuitPoint
  Power.Unit.Circuit.Subdivision.unitCircuitStepCount

/-- A degree-indexed cached unit track is its original complete-isolation occurrence. -/
private theorem track_original {selected : Phase curve} (bank : PhaseOwners selected) (index : Fin sheets) :
    bank.track index = Power.Isolation.Track.isolatedTrack (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0)
      curve.rootDegree curve.sheetsAtLeastTwo index := by
  have indexed : bank.track index = bank.1.output.trackAt
      (Fin.cast (Polynomial.Power.Gaussian.rootPolynomial_degree 1 curve.rootDegree).symm index) := by
    apply congrArg bank.1.output.tracks.get
    apply Fin.ext
    rfl
  exact indexed.trans (congrArg (fun output => output.trackAt
    (Fin.cast (Polynomial.Power.Gaussian.rootPolynomial_degree 1 curve.rootDegree).symm index)) bank.1.output_eq)

/-- The original bank reading is the same whole named value stored in its retained canonical root certificate. -/
private theorem reading_value {selected : Phase curve} (bank : PhaseOwners selected)
    (frame : Progressive.Power.Frame.Preparation.Prepared
      (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) curve.rootDegree curve.sheetsAtLeastTwo)
    (roots : CoherentRoot.Family frame.isolation.tracks) (index : Fin sheets) :
    bank.reading index = (frame.root roots index).value := by
  have trackEq : bank.track index = (frame.track index).val :=
    (track_original bank index).trans (frame.track index).property.symm
  exact (congrArg CoherentRoot.named trackEq).trans (frame.root roots index).value_eq.symm

/-- A saved canonical root output identifies the same actual target channel by scalar output equality. -/
private def reading_output_transport
    (frame : Progressive.Power.Frame.Preparation.Prepared
      (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) curve.rootDegree curve.sheetsAtLeastTwo)
    (roots : CoherentRoot.Family frame.isolation.tracks) (index : Fin sheets)
    (output : {value : Geometric.GeometricApproximation // value = (frame.root roots index).geometric})
    (target : Geometric.GeometricApproximation) (same : output.val = target) :
    NamedEquivalent (frame.root roots index).value.name target.toApproximation.toNamed :=
  ((frame.root roots index).geometric_agreesWith output.val
    (fun stage => congrArg
      (fun value : Geometric.GeometricApproximation => value.sample stage) output.property)).transport
      rfl (congrArg (fun value : Geometric.GeometricApproximation => value.toApproximation.toNamed) same)

/-- Read the same coherent value already stored by the actual saved exact-unit root certificate. -/
private def reading_named
    (actual : Circuit.Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo)
    (index : Fin sheets) : CoherentNamed :=
  (actual.frames.firstAtOne.canonical.root actual.frames.firstAtOne.roots index).value

/-- The retained exact-unit certificate identifies the original bank name without building that name again. -/
private theorem reading_named_eq
    (actual : Circuit.Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo)
    (bank : PhaseOwners actual.phase.phase.selected) (index : Fin sheets) :
    reading_named actual index = bank.reading index :=
  (reading_value bank actual.frames.firstAtOne.canonical actual.frames.firstAtOne.roots index).symm

/-- The original retained root name compares to the same saved first-root geometric output. -/
private def reading_named_output
    (actual : Circuit.Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo)
    (index : Fin sheets) :
    NamedEquivalent (reading_named actual index).name (actual.reading index).name :=
  reading_output_transport actual.frames.firstAtOne.canonical actual.frames.firstAtOne.roots index
    (actual.programs.products.firstAtOne.canonical.get index).output
    (actual.programs.products.first.canonical.get index).output.val
    (Circuit.Loop.Products.firstAtOne_output actual.programs.products index)

/-- The saved loop action compares its same cached root names after multiplication by its actual retained phase. -/
private def reading_forward_cached
    (actual : Circuit.Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo)
    (index : Fin sheets) :
    NamedEquivalent (reading_named actual (actual.phase.permutation.forward index)).name
      (CoherentNamed.mul (reading_named actual index) actual.programs.values.value.val).name :=
  (reading_named_output actual (actual.phase.permutation.forward index)).trans
    ((actual.reading_forward index).trans
      (Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
        (actual.reading index) (reading_named actual index)
        actual.programs.values.value.val actual.programs.values.value.val
        (reading_named_output actual index).symm (NamedEquivalent.refl _)))

/-- Whole retained name equalities transport only the scalar channel indices of an actual forward comparison. -/
private def transport_forward (source next targetSource targetNext factor : CoherentNamed)
    (sourceEq : source = targetSource) (nextEq : next = targetNext)
    (compared : NamedEquivalent next.name (CoherentNamed.mul source factor).name) :
    NamedEquivalent targetNext.name (CoherentNamed.mul targetSource factor).name :=
  compared.transport (congrArg CoherentNamed.name nextEq)
    (congrArg (fun value : CoherentNamed => (CoherentNamed.mul value factor).name) sourceEq)

/-- The saved next root name identifies the original curve's same original monodromy label. -/
private theorem reading_named_next_eq
    (actual : Circuit.Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo)
    (bank : PhaseOwners actual.phase.phase.selected) (index : Fin sheets) :
    reading_named actual (actual.phase.permutation.forward index) =
      bank.reading (curve.toCurve.powerMonodromy.forward index) :=
  (reading_named_eq actual bank (actual.phase.permutation.forward index)).trans
    (congrArg bank.reading (actual.phase.permutation_agrees index))

/-- The actual saved loop supplies a unit-bank forward reading at every sheet count, without cubic matching. -/
private def reading_forward_of_loop
    (actual : Circuit.Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo)
    (bank : PhaseOwners actual.phase.phase.selected) (index : Fin sheets) :
    NamedEquivalent (bank.reading (curve.toCurve.powerMonodromy.forward index)).name
      (CoherentNamed.mul (bank.reading index) actual.programs.values.value.val).name :=
  transport_forward (reading_named actual index) (reading_named actual (actual.phase.permutation.forward index))
    (bank.reading index) (bank.reading (curve.toCurve.powerMonodromy.forward index)) actual.programs.values.value.val
    (reading_named_eq actual bank index) (reading_named_next_eq actual bank index) (reading_forward_cached actual index)

/-- The actual retained selected value uses the original root-apart certificate under its whole-name equality. -/
private def saved_phase_apart
    (actual : Circuit.Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo) :
    Name.Basic.Named.Apart actual.programs.values.value.val.name :=
  Eq.mpr (congrArg (fun value : CoherentNamed => Name.Basic.Named.Apart value.name)
    actual.programs.values.value.property)
    (Power.Track.rootApart (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) actual.phase.phase.selected.2.val)

/-- A retained forward reading comparison gives the original backward quotient through the same inverse index. -/
private def reverse_step {size : Nat} (permutation : Bijection size size) (values : Fin size → CoherentNamed)
    (phase : CoherentNamed) (apart : Name.Basic.Named.Apart phase.name)
    (forward : ∀ index, NamedEquivalent (values (permutation.forward index)).name
      (CoherentNamed.mul (values index) phase).name) (index : Fin size) :
    NamedEquivalent (values (permutation.backward index)).name (CoherentNamed.div (values index) phase apart).name :=
  (Division.Cancellation.coherentMul_cancel_right phase (CoherentNamed.div (values index) phase apart)
    (values (permutation.backward index)) apart
    ((Division.Cancellation.coherentDiv_mul_cancel (values index) phase apart).trans
      ((forward (permutation.backward index)).transport
        (congrArg (fun position => (values position).name) (permutation.forward_backward index)) rfl))).symm

/-- Original backward comparisons compose over every retained reverse occurrence, including finite wraps. -/
private def reverse_readings {size : Nat} (permutation : Bijection size size) (values : Fin size → CoherentNamed)
    (phase : CoherentNamed) (apart : Name.Basic.Named.Apart phase.name)
    (forward : ∀ index, NamedEquivalent (values (permutation.forward index)).name
      (CoherentNamed.mul (values index) phase).name) :
    (steps : Nat) → (index : Fin size) →
      NamedEquivalent (values (Bijection.iterateForward permutation.reverse steps index)).name
        (CoherentNamed.divPower (values index) phase apart steps).name
  | 0, _ => NamedEquivalent.refl _
  | steps + 1, index =>
    (reverse_step permutation values phase apart forward
      (Bijection.iterateForward permutation.reverse steps index)).trans
        (Name.Coherent.Division.Equivalence.coherentDiv_respects
          (values (Bijection.iterateForward permutation.reverse steps index))
          (CoherentNamed.divPower (values index) phase apart steps) phase phase apart apart
          (reverse_readings permutation values phase apart forward steps index) (NamedEquivalent.refl _))

/-- The reverse fold consumes the actual saved root-name family, phase value and original retained permutation. -/
private def reading_reverse_cached
    (actual : Circuit.Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo)
    (steps : Nat) (index : Fin sheets) :
    NamedEquivalent
      (reading_named actual (Bijection.iterateForward actual.phase.permutation.reverse steps index)).name
      (CoherentNamed.divPower (reading_named actual index) actual.programs.values.value.val
        (saved_phase_apart actual) steps).name :=
  reverse_readings actual.phase.permutation (reading_named actual) actual.programs.values.value.val
    (saved_phase_apart actual) (reading_forward_cached actual) steps index

/-- Whole source and denominator identities preserve every original repeated-division name and its same apart data. -/
private theorem divPower_values (source target value original : CoherentNamed)
    (sourceEq : source = target) (valueEq : value = original) (apart : Name.Basic.Named.Apart original.name)
    (steps : Nat) :
    CoherentNamed.divPower source value
      (Eq.mpr (congrArg (fun actual : CoherentNamed => Name.Basic.Named.Apart actual.name) valueEq) apart) steps =
      CoherentNamed.divPower target original apart steps := by
  cases sourceEq
  cases valueEq
  rfl

/-- Original name and parameter equalities transport the retained reverse comparison without changing its data. -/
private def transport_reverse (source target next targetNext phase original : CoherentNamed)
    (sourceEq : source = target) (nextEq : next = targetNext) (valueEq : phase = original)
    (apart : Name.Basic.Named.Apart original.name) (steps : Nat)
    (compared : NamedEquivalent next.name
      (CoherentNamed.divPower source phase
        (Eq.mpr (congrArg (fun value : CoherentNamed => Name.Basic.Named.Apart value.name) valueEq) apart)
        steps).name) :
    NamedEquivalent targetNext.name (CoherentNamed.divPower target original apart steps).name :=
  compared.transport (congrArg CoherentNamed.name nextEq)
    (congrArg CoherentNamed.name (divPower_values source target phase original sourceEq valueEq apart steps))

/-- Every saved reverse iterate has the original curve's same powered reverse monodromy label. -/
private theorem reading_named_reverse_eq
    (actual : Circuit.Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo)
    (bank : PhaseOwners actual.phase.phase.selected) (steps : Nat) (index : Fin sheets) :
    reading_named actual (Bijection.iterateForward actual.phase.permutation.reverse steps index) =
      bank.reading ((Bijection.power curve.toCurve.powerMonodromy.reverse steps).forward index) :=
  (reading_named_eq actual bank (Bijection.iterateForward actual.phase.permutation.reverse steps index)).trans
    (congrArg bank.reading
      ((Bijection.Iteration.iterateForward_same (Bijection.Basic.reverse_same actual.phase.permutation_agrees)
        steps index).trans (Bijection.power_forward curve.toCurve.powerMonodromy.reverse steps index).symm))

/-- Reverse circuit powers compare the same saved unit-root programs to the original phase quotient.

The actual loop supplies its own action. Whole-name equalities transport
only the original source and phase indices; the executable comparison uses
the saved root-name family, actual phase value and retained permutation.
-/
def reading_reverse_power_of_loop
    (actual : Circuit.Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo)
    (bank : PhaseOwners actual.phase.phase.selected) (steps : Nat) (index : Fin sheets) :
    NamedEquivalent (bank.reading ((Bijection.power curve.toCurve.powerMonodromy.reverse steps).forward index)).name
      (CoherentNamed.divPower (bank.reading index) actual.phase.phase.selected.value
        actual.phase.phase.selected.apart steps).name :=
  transport_reverse (reading_named actual index) (bank.reading index)
    (reading_named actual (Bijection.iterateForward actual.phase.permutation.reverse steps index))
    (bank.reading ((Bijection.power curve.toCurve.powerMonodromy.reverse steps).forward index))
    actual.programs.values.value.val actual.phase.phase.selected.value
    (reading_named_eq actual bank index) (reading_named_reverse_eq actual bank steps index)
    actual.programs.values.value.property actual.phase.phase.selected.apart steps
    (reading_reverse_cached actual steps index)

/-- Each actual finite phase power selects the original saved circuit's same bounded iterate from its identity.

The retained loop supplies every forward program comparison. The selected
phase value has its original whole-name identity, and the original
localization uniqueness law identifies the same isolation owner index.
-/
theorem index_iterate_of_loop
    (actual : Circuit.Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo)
    (bank : PhaseOwners actual.phase.phase.selected) (index : Fin sheets) :
    bank.index index = Bijection.iterateForward curve.toCurve.powerMonodromy index.val actual.phase.phase.1.index := by
  have along : ∀ steps, NamedEquivalent
      (bank.reading (Bijection.iterateForward curve.toCurve.powerMonodromy steps actual.phase.phase.1.index)).name
      (Name.Coherent.Power.namedPower actual.programs.values.value.val steps).name := by
    intro steps
    induction steps with
    | zero => exact reading_identity actual.phase.phase bank
    | succ steps previous =>
      exact (reading_forward_of_loop actual bank
        (Bijection.iterateForward curve.toCurve.powerMonodromy steps actual.phase.phase.1.index)).trans
          (Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
            (bank.reading (Bijection.iterateForward curve.toCurve.powerMonodromy steps actual.phase.phase.1.index))
            (Name.Coherent.Power.namedPower actual.programs.values.value.val steps)
            actual.programs.values.value.val actual.programs.values.value.val previous (NamedEquivalent.refl _))
  let target := Bijection.iterateForward curve.toCurve.powerMonodromy index.val actual.phase.phase.1.index
  have valueEq := congrArg
    (fun value : CoherentNamed => (Name.Coherent.Power.namedPower value index.val).name)
    actual.programs.values.value.property
  have source := (phase_equivalent actual.phase.phase.selected index.val).trans
    ((along index.val).transport rfl valueEq).symm
  have targetEq : (bank.reading target).name =
      (CoherentRoot.named (Power.Isolation.Track.isolatedTrack
        (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) curve.rootDegree curve.sheetsAtLeastTwo target)).name :=
    congrArg CoherentNamed.name (congrArg CoherentRoot.named (track_original bank target))
  exact bank.index_of_isolation_equivalent index target (source.transport rfl targetEq)

/-- Original phase-owner indices are injective for the same automatically retained unit loop at every sheet count. -/
theorem index_injective_of_loop
    (actual : Circuit.Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo)
    (bank : PhaseOwners actual.phase.phase.selected) : Function.Injective bank.index := by
  intro first last same
  exact Fin.Bijection.Cycle.orbit_injective curve.toCurve.powerMonodromy_isSingleCycle actual.phase.phase.1.index
    ((index_iterate_of_loop actual bank first).symm.trans (same.trans (index_iterate_of_loop actual bank last)))

/-- Distinct saved circuit powers cannot agree as original prepared phase names.

The actual loop makes the retained owner indices injective. The original
localization uniqueness proof compares the same complete isolation boxes;
its positive separation gap excludes agreement at different owner indices.
-/
theorem phase_values_distinct_of_loop
    (actual : Circuit.Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo)
    (bank : PhaseOwners actual.phase.phase.selected) (first last : Fin sheets) (different : first ≠ last) :
    NamedEquivalent (phaseValue actual.phase.phase.selected first.val).name
      (phaseValue actual.phase.phase.selected last.val).name → False := by
  intro same
  have target : bank.ownerTrack last = Power.Isolation.Track.isolatedTrack
      (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) curve.rootDegree curve.sheetsAtLeastTwo (bank.index last) :=
    (bank.track_index last).symm.trans (track_original bank (bank.index last))
  have equal := bank.index_of_isolation_equivalent first (bank.index last)
    ((same.trans (bank.equivalent last)).transport rfl
      (congrArg CoherentNamed.name (congrArg CoherentRoot.named target)))
  exact different (index_injective_of_loop actual bank equal)

/-- Match the same original phase-owner indices using the internally derived action of their actual saved circuit. -/
def matching_of_loop
    (actual : Circuit.Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo)
    (bank : PhaseOwners actual.phase.phase.selected) : Bijection sheets sheets :=
  Bijection.ofInjectiveEndomap bank.index (index_injective_of_loop actual bank)

/-- The actual saved-loop matching retains the original bank's same selected owner at each phase index. -/
theorem matching_of_loop_forward
    (actual : Circuit.Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo)
    (bank : PhaseOwners actual.phase.phase.selected) (index : Fin sheets) :
    (matching_of_loop actual bank).forward index = bank.index index :=
  Bijection.ofInjectiveEndomap_forward bank.index (index_injective_of_loop actual bank) index

/-- Prepare the original phase-owner bank from the same saved loop factor, selected value and isolation cache.

The saved phase supplies the actual complete isolation and unit equation.
Its original factor and prepared value are read once before materializing
the phase-power samplers and their owner selections.
-/
def prepareOfLoop
    (actual : Circuit.Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo) :
    Preparation actual.phase.phase.selected :=
  let values := actual.programs.values
  let factor := values.factor
  let value := values.value
  let same := values.factor_equivalent
  let unit := (Name.Coherent.Power.namedPower_respects value.val
    (CoherentNamed.ofApproximation factor.val.toApproximation) same.symm sheets).trans actual.programs.unit
  prepareOfPreparation actual.phase.phase.selected actual.phase.phase.1.1
    value.val value.property factor.val factor.property same unit

/-- The saved-loop phase preparation retains the same original complete isolation value. -/
theorem prepareOfLoop_preparation
    (actual : Circuit.Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo) :
    (prepareOfLoop actual).2.1 = actual.phase.phase.1.1 := by
  unfold prepareOfLoop
  apply prepareOfPreparation_preparation

end Purelib.Curves.Superelliptic.Charts.Infinity.Deck.Orbit.PhaseOwners
