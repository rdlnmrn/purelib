module

public import Purelib.RootIsolation.Power.Track.Value
public import Purelib.RootIsolation.Power.Isolation
public import Purelib.RootIsolation.Power.Localization
public import Purelib.RootIsolation.Owner.Family.Transport
public import Purelib.RootIsolation.Progressive.Power.Frame.Basic
public import Purelib.RootIsolation.Owner.Local.Track
public import Purelib.Geometry.Rational.Box.Outside
public import Purelib.Approximation.Gaussian.Geometric.Power
public import Purelib.Approximation.Gaussian.Geometric.Equivalence
public import Purelib.Approximation.Gaussian.Geometric.Apart
import Purelib.Approximation.Gaussian.Name.Coherent.Power.Unit
import Purelib.RootIsolation.Power.Track.Comparison
import Purelib.Approximation.Gaussian.Process.Sampling
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
import Purelib.Data.Gaussian.Power
import Purelib.Data.Nat.Remainder

open Purelib.Data.Rat.Fraction
open Purelib.RootIsolation.Progressive.Power

/-!
# Nonidentity unit roots from original finite power-owner families

Two separated original owners suffice to select a box excluding the exact
unit. The same retained owner supplies a power-root track, its division-safe
value and a positive finite separation from one. No numerical equality test
on a completed root is used.
-/

public section

namespace Purelib.RootIsolation.Power.Unit

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Geometry.Rational
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence

/-- The original unit power-polynomial owner family, reindexed by its displayed positive degree. -/
@[expose] def owners (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value) :
    Owner.Family.Basic.OwnerFamily (Polynomial.Power.Gaussian.rootPolynomial 1 degree) degree.value :=
  let frame := Frame.Basic.chamberFrame (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0)
    degree atLeastTwo
  Owner.Family.Transport.castOwnerFamilyFull
    (Frame.Basic.chamberFrame_polynomial (by decide) degree atLeastTwo)
    (Frame.Basic.chamberFrame_degree (by decide) degree atLeastTwo) frame.chamber.owners

/-- Every original degree-indexed unit owner retains the initial box of its same complete isolation track. -/
theorem owners_owner_box (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value)
    (index : Fin degree.value) :
    ((owners degree atLeastTwo).owner index).box =
      (Power.Isolation.Track.isolatedTrack (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0)
        degree atLeastTwo index).initial.box := by
  have nonzero : (1 : Gaussian.Basic.Canonical) ≠ 0 := by decide
  have transported := Owner.Family.Transport.castOwnerFamilyFull_owner_box_target
    (Frame.Basic.chamberFrame_polynomial nonzero degree atLeastTwo)
    (Frame.Basic.chamberFrame_degree nonzero degree atLeastTwo)
    (Frame.Basic.chamberFrame nonzero degree atLeastTwo).chamber.owners index
  exact transported.trans (Frame.Basic.chamberFrame_owner_box nonzero degree atLeastTwo index)

/-- One original unit-root owner index with its actual track and a finite exclusion of the exact unit.

The displayed degree and complete original owner family remain indices.
The selected track retains its exact original initial owner box, together
with the box's actual exclusion certificate for one.
-/
@[expose] def Nonidentity (degree : Nat.Positive.RootDegree)
    (family : Owner.Family.Basic.OwnerFamily (Polynomial.Power.Gaussian.rootPolynomial 1 degree) degree.value) : Type :=
  (index : Fin degree.value) ×
    { track : Power.Track 1 degree (family.owner index).box //
      track.initial.box = (family.owner index).box ∧ ¬(family.owner index).box.Contains 1 }

namespace Nonidentity

variable {degree : Nat.Positive.RootDegree}
  {family : Owner.Family.Basic.OwnerFamily (Polynomial.Power.Gaussian.rootPolynomial 1 degree) degree.value}

/-- Construct the specified original nonidentity owner with one retained complete unit isolation preparation.

The supplied original bounded index and box exclusion select the track.
The same retained elimination supplies its Newton builder; no second
complete isolation or alternative owner is selected.
-/
@[expose] def ofIndex (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value)
    (family : Owner.Family.Basic.OwnerFamily (Polynomial.Power.Gaussian.rootPolynomial 1 degree) degree.value)
    (prepared : Residual.Global.Assignment.Preparation
      (Power.Isolation.isolationInput (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) degree atLeastTwo))
    (index : Fin degree.value) (excludes : ¬(family.owner index).box.Contains 1) : Nonidentity degree family :=
  let input := Power.Isolation.isolationInput (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) degree atLeastTwo
  let owner := family.owner index
  let track := RootIsolation.Track.Newton.Build.ofInitial input.degreeAtLeastTwo input.squarefree prepared.elimination
    owner.initialState
  ⟨index, track, rfl, excludes⟩

/-- Construct a nonidentity unit-root track using one original owner and one retained target elimination. -/
@[expose] def ofOwners (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value)
    (family : Owner.Family.Basic.OwnerFamily (Polynomial.Power.Gaussian.rootPolynomial 1 degree) degree.value) :
    Nonidentity degree family :=
  let selected := family.avoidingPoint atLeastTwo 1
  let input := Power.Isolation.isolationInput (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) degree atLeastTwo
  let elimination := input.elimination
  let owner := family.owner selected.val
  let track := RootIsolation.Track.Newton.Build.ofInitial input.degreeAtLeastTwo input.squarefree elimination
    owner.initialState
  ⟨selected.val, track, rfl, selected.property⟩

/-- Read the division-safe unit root from its same original selected track. -/
@[expose] def value (selected : Nonidentity degree family) : CoherentNamed :=
  Power.Track.root (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) selected.2.val

/-- The selected original unit root satisfies its actual positive power equation. -/
@[expose] def equation (selected : Nonidentity degree family) :
    NamedEquivalent (Name.Coherent.Power.positivePower selected.value (degree.value - 1)).name
      (CoherentNamed.Coherence.exact 1).name :=
  Power.Track.root_power (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) selected.2.val

/-- The selected unit root satisfies its actual unit-based named power equation. -/
@[expose] def namedEquation (selected : Nonidentity degree family) :
    NamedEquivalent (Name.Coherent.Power.namedPower selected.value degree.value).name
      (CoherentNamed.Coherence.exact 1).name := by
  have actual := Name.Coherent.Power.positivePower_equivalent_namedPower selected.value (degree.value - 1)
  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt degree.positive)] at actual
  exact actual.symm.trans selected.equation

/-- Retain canonical finite geometric observations of the same original selected unit-root name. -/
@[expose] def geometric (selected : Nonidentity degree family) : Geometric.GeometricApproximation :=
  Geometric.GeometricApproximation.ofNamed selected.value.name

/-- The actual selected-root geometric parameter satisfies its original unit power equation. -/
@[expose] def geometricEquation (selected : Nonidentity degree family) :
    NamedEquivalent
      (Name.Coherent.Power.namedPower
        (CoherentNamed.ofApproximation selected.geometric.toApproximation) degree.value).name
      (CoherentNamed.Coherence.exact 1).name :=
  (Name.Coherent.Power.namedPower_respects (CoherentNamed.ofApproximation selected.geometric.toApproximation)
    selected.value (Geometric.GeometricApproximation.ofNamed_equivalent selected.value.name) degree.value).trans
      selected.namedEquation

section

open Purelib.Riemann.RootContinuation

set_option genInjectivity false in
/-- Retained coherent wrapper, division-safe value and geometric factor over a fixed tail approximation. -/
structure ValuesTail (approximation : Sequence.ApproximationData) (selectedValue : CoherentNamed) : Type 1 where
  /-- The same actual coherent wrapper of the retained tail. -/
  raw : { actual : CoherentNamed // actual = CoherentNamed.ofApproximation approximation }
  /-- The actual saved division-safe selected value. -/
  value : { actual : CoherentNamed // actual = selectedValue }
  /-- The saved geometric factor of the actual retained selected value. -/
  factorData : { factor : Geometric.GeometricApproximation //
    factor = Geometric.GeometricApproximation.ofNamed value.val.name }

/-- Actual cached stages for the same selected nonidentity track and supplied root certificate.

The original base index, cached tail, raw wrapper, division-safe value and
geometric factor are retained as values. Their equations preserve the
original track, CertifiedName and selected phase without a new nominal owner.
-/
@[expose] def Values (selected : Nonidentity degree family)
    (program : CoherentRoot.CertifiedName selected.2.val) : Type 1 :=
  (base : { index : Nat // index = selected.2.val.baseIndex }) ×
  (approximation : { actual : Sequence.ApproximationData // actual = program.approximation.tail base.val }) ×
  ValuesTail approximation.val selected.value

namespace Values

variable {selected : Nonidentity degree family}
  {program : CoherentRoot.CertifiedName selected.2.val}

/-- The original retained apartness-tail index. -/
@[expose] def base (prepared : Values selected program) := prepared.1

/-- The actual tail of the supplied original CertifiedName approximation. -/
@[expose] def approximation (prepared : Values selected program) := prepared.2.1

/-- The same actual coherent wrapper of the retained tail. -/
@[expose] def raw (prepared : Values selected program) := prepared.2.2.raw

/-- The actual saved division-safe selected value. -/
@[expose] def value (prepared : Values selected program) := prepared.2.2.value

/-- The saved geometric factor of the actual retained selected value. -/
@[expose] def factorData (prepared : Values selected program) := prepared.2.2.factorData

end Values

/-- Prepare the selected phase's actual tail, name and factor from one supplied original root cache.

The same CertifiedName supplies the root approximation. Each wrapper is
materialized once in order, and whole-ball preparation uses the original
candidate-apart floor transported to that actual raw tail.
-/
def prepareValues (selected : Nonidentity degree family)
    (program : CoherentRoot.CertifiedName selected.2.val) :
    Values selected program := by
  let base := selected.2.val.baseIndex
  let source := program.approximation.tail base
  have source_eq : source = selected.2.val.approximation :=
    congrArg (fun actual : Sequence.ApproximationData => actual.tail base) program.approximation_eq
  let raw := CoherentNamed.ofApproximation source
  have rawOriginal : raw = selected.2.val.rawRoot :=
    congrArg CoherentNamed.ofApproximation source_eq
  let apart : Process.Apart.Possible.PossibleApart raw.name.process :=
    Eq.mpr (congrArg (fun actual : CoherentNamed =>
      Process.Apart.Possible.PossibleApart actual.name.process) rawOriginal)
      (Power.Track.possibleApart (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) selected.2.val)
  let value := raw.apartify apart
  have value_eq : value = selected.value := by
    have transport (actual : CoherentNamed) (same : actual = selected.2.val.rawRoot) :
        actual.apartify
          (Eq.mpr (congrArg (fun original : CoherentNamed =>
            Process.Apart.Possible.PossibleApart original.name.process) same)
            (Power.Track.possibleApart (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) selected.2.val)) =
          selected.value := by
      cases same
      rfl
    exact transport raw rawOriginal
  let factor := Geometric.GeometricApproximation.ofNamed value.name
  exact ⟨⟨base, rfl⟩, ⟨source, rfl⟩, ⟨⟨raw, rfl⟩, ⟨value, value_eq⟩, ⟨factor, rfl⟩⟩⟩

namespace Values

variable {selected : Nonidentity degree family}
  {program : CoherentRoot.CertifiedName selected.2.val}

/-- Read the saved factor with the original selected-phase identity used by product operations. -/
@[expose] def factor (prepared : Values selected program) :
    { actual : Geometric.GeometricApproximation // actual = selected.geometric } :=
  ⟨prepared.factorData.val, prepared.factorData.property.trans
    (congrArg (fun actual : CoherentNamed => Geometric.GeometricApproximation.ofNamed actual.name)
      prepared.value.property)⟩

/-- The same retained factor is the geometric sampler of the actual saved selected value. -/
theorem factor_value (prepared : Values selected program) :
    prepared.factor.val = Geometric.GeometricApproximation.ofNamed prepared.value.val.name :=
  prepared.factorData.property

/-- The actual retained tail is exactly the original selected track's apartness tail. -/
theorem approximation_eq (prepared : Values selected program) :
    prepared.approximation.val = selected.2.val.approximation :=
  prepared.approximation.property.trans
    ((congrArg (fun actual : Sequence.ApproximationData => actual.tail prepared.base.val)
      program.approximation_eq).trans
        (congrArg (fun index : Nat =>
          (CoherentRoot.approximation selected.2.val).tail index)
          prepared.base.property))

/-- The saved selected value satisfies the original positive-power equation using its actual tail. -/
def equation (prepared : Values selected program) :
    NamedEquivalent (Name.Coherent.Power.positivePower prepared.value.val (degree.value - 1)).name
      (CoherentNamed.Coherence.exact 1).name :=
  Power.Track.root_power_of_values (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) selected.2.val
    prepared.approximation.val prepared.approximation_eq prepared.raw.val prepared.raw.property
    prepared.value.val prepared.value.property

/-- The same saved value satisfies the original unit-based named-power equation. -/
def namedEquation (prepared : Values selected program) :
    NamedEquivalent (Name.Coherent.Power.namedPower prepared.value.val degree.value).name
      (CoherentNamed.Coherence.exact 1).name := by
  have actual := Name.Coherent.Power.positivePower_equivalent_namedPower prepared.value.val (degree.value - 1)
  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt degree.positive)] at actual
  exact actual.symm.trans prepared.equation

/-- The actual saved geometric factor agrees with the same original saved division-safe value.

The comparison consumes the saved sampler and target directly. Scalar
sample readback transports the original canonical-sampling comparison;
neither the selected track name nor its factor is reconstructed.
-/
def factor_equivalent (prepared : Values selected program) :
    NamedEquivalent prepared.factor.val.toApproximation.toNamed prepared.value.val.name := by
  have samples : ∀ index,
      (Name.Sampling.approximation prepared.value.val.name).sample index =
        prepared.factor.val.toApproximation.sample index := by
    intro index
    exact (congrArg (fun actual : Geometric.GeometricApproximation => actual.sample index)
      prepared.factor_value).symm
  have equivalent : NamedEquivalent prepared.factor.val.toApproximation.toNamed prepared.value.val.name :=
    ((Sequence.Name.Equivalence.named_toSamplingNamed prepared.value.val.name).trans
      (Sequence.Name.Equivalence.approximationEquivalent_toNamed
        (Sequence.Equivalence.approximationEquivalentOfSamplesEq
          (Name.Sampling.approximation prepared.value.val.name) prepared.factor.val.toApproximation samples))).symm
  exact equivalent

/-- The original unit power equation for the actual retained geometric factor.

The original canonical-sampling comparison is specialized to the saved
value and supplied factor samples. It retains both actual programs without
constructing another geometric sampler of the selected root.
-/
def geometricEquation (prepared : Values selected program) :
    NamedEquivalent
      (Name.Coherent.Power.namedPower
        (CoherentNamed.ofApproximation prepared.factor.val.toApproximation) degree.value).name
      (CoherentNamed.Coherence.exact 1).name :=
  (Name.Coherent.Power.namedPower_respects
    (CoherentNamed.ofApproximation prepared.factor.val.toApproximation) prepared.value.val
      prepared.factor_equivalent degree.value).trans prepared.namedEquation

end Values

end

/-- The actual retained selected unit root has whole-ball apartness for its own process. -/
@[expose] def apart (selected : Nonidentity degree family) : Name.Basic.Named.Apart selected.value.name :=
  Power.Track.rootApart (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) selected.2.val

/-- A selected canonical unit phase agrees with its same original complete isolation track.

The selected track and the original isolation retain the identical original
owner box and bounded index. Shared winding comparison preserves their
root programs and the selected phase's existing division preparation.
-/
def isolationEquivalent {atLeastTwo : 2 ≤ degree.value}
    (selected : Nonidentity degree (owners degree atLeastTwo)) :
    NamedEquivalent selected.value.name
      (Riemann.RootContinuation.CoherentRoot.named
        (Power.Isolation.Track.isolatedTrack (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0)
          degree atLeastTwo selected.1)).name := by
  have nonzero : (1 : Gaussian.Basic.Canonical) ≠ 0 := by decide
  let original := Power.Isolation.Track.isolatedTrack nonzero degree atLeastTwo selected.1
  have boxes : selected.2.val.initial.box = original.initial.box :=
    selected.2.property.1.trans (owners_owner_box degree atLeastTwo selected.1)
  have compared := Power.Track.rootEquivalent_of_initial_refines nonzero atLeastTwo original selected.2.val
    (boxes ▸ Geometry.Rational.Box.refines_refl original.initial.box)
  exact compared.symm.trans (Power.Track.root_equivalent_named nonzero original)

/-- Every possible selected-root reading stays in its same original owner box. -/
theorem possible_inside (selected : Nonidentity degree family) (state : selected.value.name.process.State)
    {candidate : Gaussian.Basic.Canonical} (possible : selected.value.name.process.Possible state candidate) :
    (family.owner selected.1).box.Contains candidate :=
  Power.Track.root_possible_inside (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) selected.2.val state possible

/-- Every sample of the supplied retained phase factor lies in the same selected original owner box. -/
theorem factor_inside (selected : Nonidentity degree family)
    (factor : {value : Geometric.GeometricApproximation // value = selected.geometric}) (index : Nat) :
    (family.owner selected.1).box.Contains (factor.val.sample index) := by
  have original : (family.owner selected.1).box.Contains (selected.geometric.sample index) :=
    selected.possible_inside (Process.Sampling.stateAt selected.value.name.process selected.value.name.state index)
      (Process.Sampling.witnessAt_possible _ _ _)
  exact Eq.mpr (congrArg (fun value : Geometric.GeometricApproximation =>
    (family.owner selected.1).box.Contains (value.sample index)) factor.property) original

/-- Every actual selected-root geometric sample has squared norm at most five halves.

Canonical sampling supplies a possible reading of the same original
prepared unit-root process. Its retained base tail already pays the
uniform power-residual threshold, so this bound needs no extra request.
-/
theorem geometric_normSq_le (selected : Nonidentity degree family) (index : Nat) :
    Gaussian.Norm.Basic.normSq (selected.geometric.sample index) ≤ (5 / 2 : Fraction.Rational) := by
  exact Power.Track.root_possible_normSq_le (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0)
    (by decide : Gaussian.Norm.Basic.normSq (1 : Gaussian.Basic.Canonical) = 1) selected.2.val
    (Process.Sampling.stateAt selected.value.name.process selected.value.name.state index)
    (Process.Sampling.witnessAt_possible selected.value.name.process selected.value.name.state index)

/-- The original selected-root samples minus one have the excluded owner box's positive candidate floor. -/
@[expose] def differencePossibleApart (selected : Nonidentity degree family) :
    Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation
        (selected.geometric.sub (Geometric.GeometricApproximation.exact 1)).toApproximation).name.process :=
  let side := Box.outsideSide selected.2.property.2
  (selected.geometric.sub (Geometric.GeometricApproximation.exact 1)).possibleApart
    side.margin side.margin_pos (by
      intro index
      rw [Geometric.GeometricApproximation.sub_sample, Geometric.GeometricApproximation.exact_sample]
      exact side.margin_le_normSq_sub (selected.possible_inside
        (Process.Sampling.stateAt selected.value.name.process selected.value.name.state index)
        (Process.Sampling.witnessAt_possible _ _ _)))

/-- Every original geometric phase power agrees with the same selected root's named power program. -/
@[expose] def power_equivalent (selected : Nonidentity degree family) (count : Nat) :
    NamedEquivalent (selected.geometric.power count).toApproximation.toNamed
      (Name.Coherent.Power.namedPower selected.value count).name :=
  (selected.geometric.power_equivalent_namedPower count).trans
    (Name.Coherent.Power.namedPower_respects
      (CoherentNamed.ofApproximation selected.geometric.toApproximation) selected.value
      (Geometric.GeometricApproximation.ofNamed_equivalent selected.value.name) count)

/-- A cubic scalar residual reconstructs the square-minus-one difference from a nonzero phase factor. -/
private theorem cubic_difference_identity (value : Gaussian.Basic.Canonical) :
    (value ^ 2 - 1) - -(value ^ 2 * (value - 1)) = value ^ 3 - 1 := by ring1

/-- Positive root and unit-difference floors pay a cubic residual to bound square-minus-one. -/
private theorem cubic_square_difference_lower (value : Gaussian.Basic.Canonical)
    (rootLower gapLower : Fraction.Rational) (rootNonnegative : 0 ≤ rootLower) (gapNonnegative : 0 ≤ gapLower)
    (rootBound : rootLower ≤ Gaussian.Norm.Basic.normSq value)
    (gapBound : gapLower ≤ Gaussian.Norm.Basic.normSq (value - 1))
    (residual : Gaussian.Norm.Basic.normSq (value ^ 3 - 1) < (rootLower ^ 2 * gapLower) / 4) :
    (rootLower ^ 2 * gapLower) / 4 ≤ Gaussian.Norm.Basic.normSq (value ^ 2 - 1) := by
  let lower := rootLower ^ 2 * gapLower
  have leadingLower : lower ≤ Gaussian.Norm.Basic.normSq (-(value ^ 2 * (value - 1))) := by
    rw [Gaussian.Norm.Basic.normSq_neg, Gaussian.Norm.Basic.normSq_mul, Gaussian.Power.normSq_pow]
    exact (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Order.Arithmetic.pow_le_pow_direct rootNonnegative rootBound 2) gapNonnegative).trans
        (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct gapBound
          (Order.Arithmetic.pow_nonneg_direct (Gaussian.Norm.Basic.normSq_nonneg value) 2))
  have small : 4 * Gaussian.Norm.Basic.normSq ((value ^ 2 - 1) - -(value ^ 2 * (value - 1))) ≤
      Gaussian.Norm.Basic.normSq (-(value ^ 2 * (value - 1))) := by
    rw [cubic_difference_identity]
    calc
      _ ≤ 4 * (lower / 4) := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct residual.le (by decide)
      _ = (lower / 4) * 4 := by ring1
      _ = lower := Fraction.Field.div_mul_cancel_of_ne lower 4 (by decide)
      _ ≤ _ := leadingLower
  exact (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct leadingLower
    (show (0 : Fraction.Rational) ≤ (4 : Fraction.Rational)⁻¹ by decide)).trans
      (Gaussian.Norm.Bounds.lower_of_tail _ _ small)

/-- A cubic nonidentity phase's square-minus-one samples have a computed positive floor after one retained finite index.

The actual cubic power comparison pays the product of the original root
and owner-exclusion floors. Its scalar residual is the difference between
square-minus-one and the negative product of the same original samples.
No negated operational equality is used as an apartness witness.
-/
def squareDifferenceTail (selected : Nonidentity degree family) (cubic : degree.value = 3) :
    Geometric.GeometricApproximation.ApartTail
      ((selected.geometric.power 2).sub (Geometric.GeometricApproximation.exact 1)) := by
  let gap := selected.differencePossibleApart
  let rootApart := selected.apart
  let lower := rootApart.certificate.lowerSq ^ 2 * gap.lowerSq
  have positive : 0 < lower := Order.Arithmetic.mul_pos_direct
    (Order.Arithmetic.pow_pos_direct rootApart.certificate.positive 2) gap.positive
  have targetPositive : 0 < lower / 4 := Fraction.Order.Field.div_pos_direct positive (by decide)
  have cubeUnit := selected.namedEquation
  rw [cubic] at cubeUnit
  have cube : NamedEquivalent (selected.geometric.power 3).toApproximation.toNamed
      (selected.geometric.power 0).toApproximation.toNamed :=
    (selected.power_equivalent 3).trans
      (cubeUnit.trans (selected.geometric.power_equivalent_namedPower 0).symm)
  let comparison := (Geometric.GeometricApproximation.equivalent_of_named _ _ cube).compare
    0 0 (lower / 4) targetPositive
  let floor := comparison.leftIndex
  let difference := (selected.geometric.power 2).sub (Geometric.GeometricApproximation.exact 1)
  apply Geometric.GeometricApproximation.ApartTail.ofLower difference floor (lower / 4) targetPositive
  intro index
  let position := max floor index
  have residual := comparison.close (Data.Nat.Order.le_max_left floor index) (Nat.le_refl comparison.rightIndex)
  change Gaussian.Norm.Basic.normSq
    ((selected.geometric.power 3).sample position - (selected.geometric.power 0).sample comparison.rightIndex) <
      lower / 4 at residual
  rw [Geometric.GeometricApproximation.power_sample, Geometric.GeometricApproximation.power_sample, pow_zero]
    at residual
  have originalLower := rootApart.certificate.lower
    (Process.Sampling.stateAt selected.value.name.process selected.value.name.state position)
    (selected.value.name.process.possible_inside (Process.Sampling.witnessAt_possible _ _ _))
  have differenceLower := (selected.geometric.sub (Geometric.GeometricApproximation.exact 1)).sample_lower gap position
  change gap.lowerSq ≤ Gaussian.Norm.Basic.normSq (selected.geometric.sample position - 1) at differenceLower
  change rootApart.certificate.lowerSq ≤
    Gaussian.Norm.Basic.normSq (selected.geometric.sample position) at originalLower
  change lower / 4 ≤ Gaussian.Norm.Basic.normSq (difference.sample position)
  rw [Geometric.GeometricApproximation.sub_sample, Geometric.GeometricApproximation.power_sample,
    Geometric.GeometricApproximation.exact_sample]
  exact cubic_square_difference_lower _ _ _ rootApart.certificate.positive.le gap.positive.le
    originalLower differenceLower residual

/-- Every nonzero cubic remainder yields a prepared positive gap from one for the original finite phase-power samples.

The cubic equation reduces the named exponent to one or two. Operational
transport keeps the original requested power program and computes a finite
tail from the original owner gap or its residual-paid square gap.
-/
def powerDifferenceTail (selected : Nonidentity degree family) (cubic : degree.value = 3)
    (count : Nat) (remainder : count % 3 ≠ 0) :
    Geometric.GeometricApproximation.ApartTail
      ((selected.geometric.power count).sub (Geometric.GeometricApproximation.exact 1)) := by
  have cube := selected.namedEquation
  rw [cubic] at cube
  have reduced := Name.Coherent.Power.namedPower_mod selected.value 3 cube count
  have comparison := Geometric.GeometricApproximation.sub_exact_equivalent
    (selected.geometric.power count) (selected.geometric.power (count % 3)) 1
    (Geometric.GeometricApproximation.equivalent_of_named _ _
      ((selected.power_equivalent count).trans
        (reduced.trans (selected.power_equivalent (count % 3)).symm)))
  by_cases first : count % 3 = 1
  · rw [first] at comparison
    have firstPower : Equivalent (selected.geometric.power 1).toApproximation selected.geometric.toApproximation :=
      Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ (by
        intro index
        change (selected.geometric.power 1).sample index = selected.geometric.sample index
        rw [Geometric.GeometricApproximation.power_sample, pow_one])
    exact Geometric.GeometricApproximation.ApartTail.ofEquivalent _ _ selected.differencePossibleApart
      (Equivalent.trans comparison (Geometric.GeometricApproximation.sub_exact_equivalent _ _ 1 firstPower))
  · have second : count % 3 = 2 := by
      have bound := Nat.mod_lt count (by decide : 0 < 3)
      omega0
    rw [second] at comparison
    let retained := selected.squareDifferenceTail cubic
    exact Geometric.GeometricApproximation.ApartTail.ofEquivalent _ _ retained.2
      (Equivalent.trans comparison
        (((selected.geometric.power 2).sub (Geometric.GeometricApproximation.exact 1)).tail_equivalent retained.1))

/-- Ordered scalar phase powers factor their difference through the original lower exponent. -/
private theorem power_difference_factor (value : Gaussian.Basic.Canonical) (first second : Nat)
    (order : first ≤ second) :
    value ^ first - value ^ second = -(value ^ first * (value ^ (second - first) - 1)) := by
  have split : first + (second - first) = second := Nat.add_sub_of_le order
  have powered : value ^ second = value ^ first * value ^ (second - first) := by
    rw [← pow_add, split]
  rw [powered]
  ring1

/-- Ordered phase powers with different cubic remainders have a positive gap on one retained original tail. -/
private def powersDifferenceTail_of_le (selected : Nonidentity degree family) (cubic : degree.value = 3)
    (first second : Nat) (order : first ≤ second) (different : first % 3 ≠ second % 3) :
    Geometric.GeometricApproximation.ApartTail
      ((selected.geometric.power first).sub (selected.geometric.power second)) := by
  have remainder : (second - first) % 3 ≠ 0 := by
    intro zero
    have split : first + (second - first) = second := Nat.add_sub_of_le order
    have residues := congrArg (fun count => count % 3) split
    rw [Nat.add_mod, zero, Nat.add_zero,
      Data.Nat.Remainder.mod_eq_of_lt (Nat.mod_lt first (by decide : 0 < 3))] at residues
    exact different residues
  let gap := selected.powerDifferenceTail cubic (second - first) remainder
  let rootApart := selected.apart
  let lower := rootApart.certificate.lowerSq ^ first * gap.2.lowerSq
  have positive : 0 < lower := Order.Arithmetic.mul_pos_direct
    (Order.Arithmetic.pow_pos_direct rootApart.certificate.positive first) gap.2.positive
  apply Geometric.GeometricApproximation.ApartTail.ofLower _ gap.1 lower positive
  intro index
  let position := max gap.1 index
  have originalLower := rootApart.certificate.lower
    (Process.Sampling.stateAt selected.value.name.process selected.value.name.state position)
    (selected.value.name.process.possible_inside (Process.Sampling.witnessAt_possible _ _ _))
  change rootApart.certificate.lowerSq ≤
    Gaussian.Norm.Basic.normSq (selected.geometric.sample position) at originalLower
  have differenceLower := gap.samples.sample_lower gap.2 index
  change gap.2.lowerSq ≤
    Gaussian.Norm.Basic.normSq
      (((selected.geometric.power (second - first)).sub (Geometric.GeometricApproximation.exact 1)).sample
        position) at differenceLower
  rw [Geometric.GeometricApproximation.sub_sample, Geometric.GeometricApproximation.power_sample,
    Geometric.GeometricApproximation.exact_sample] at differenceLower
  change lower ≤ Gaussian.Norm.Basic.normSq
    (((selected.geometric.power first).sub (selected.geometric.power second)).sample position)
  rw [Geometric.GeometricApproximation.sub_sample, Geometric.GeometricApproximation.power_sample,
    Geometric.GeometricApproximation.power_sample, power_difference_factor _ _ _ order,
    Gaussian.Norm.Basic.normSq_neg, Gaussian.Norm.Basic.normSq_mul, Gaussian.Power.normSq_pow]
  exact (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Order.Arithmetic.pow_le_pow_direct rootApart.certificate.positive.le originalLower first)
    gap.2.positive.le).trans
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct differenceLower
        (Order.Arithmetic.pow_nonneg_direct
          (Gaussian.Norm.Basic.normSq_nonneg (selected.geometric.sample position)) first))

/-- Any two original phase powers with different cubic remainders retain a computed positive difference gap.

Finite exponent ordering factors the same sampled difference through its
lower power and the paid gap from one. Reversal preserves squared distance,
so both directions retain the original power programs and finite tail floor.
-/
def powersDifferenceTail (selected : Nonidentity degree family) (cubic : degree.value = 3)
    (first second : Nat) (different : first % 3 ≠ second % 3) :
    Geometric.GeometricApproximation.ApartTail
      ((selected.geometric.power first).sub (selected.geometric.power second)) := by
  by_cases order : first ≤ second
  · exact powersDifferenceTail_of_le selected cubic first second order different
  · let retained := powersDifferenceTail_of_le selected cubic second first
      (Nat.le_of_lt (Nat.lt_of_not_ge order)) (fun reverse => different reverse.symm)
    apply Geometric.GeometricApproximation.ApartTail.ofLower _ retained.1 retained.2.lowerSq retained.2.positive
    intro index
    have lower := retained.samples.sample_lower retained.2 index
    change retained.2.lowerSq ≤ Gaussian.Norm.Basic.normSq
      (((selected.geometric.power second).sub (selected.geometric.power first)).sample
        (max retained.1 index)) at lower
    change retained.2.lowerSq ≤ Gaussian.Norm.Basic.normSq
      (((selected.geometric.power first).sub (selected.geometric.power second)).sample (max retained.1 index))
    rw [Geometric.GeometricApproximation.sub_sample, Gaussian.Norm.Bounds.normSq_sub_symm]
    exact lower

/-- The selected root's original excluded box proves that its operational value differs from the exact unit. -/
theorem not_equivalent_one (selected : Nonidentity degree family) :
    NamedEquivalent selected.value.name (CoherentNamed.Coherence.exact 1).name → False := by
  intro equivalent
  let side := Box.outsideSide selected.2.property.2
  let comparison := equivalent.compare 0 0 side.margin side.margin_pos
  have close := comparison.close (Nat.le_refl comparison.leftIndex) (Nat.le_refl comparison.rightIndex)
  have contained := selected.possible_inside
    (Process.Sampling.stateAt selected.value.name.process selected.value.name.state comparison.leftIndex)
    (Process.Sampling.witnessAt_possible _ _ _)
  have lower := side.margin_le_normSq_sub contained
  exact (not_lt_of_ge lower) close

/-- A nonidentity cubic unit root has a square operationally distinct from the exact unit.

If its square were the unit, the same retained multiplication would identify
its cube with the original root. Its cubic power equation would then
contradict the original owner box's finite exclusion of one.
-/
theorem square_not_equivalent_one (selected : Nonidentity degree family) (cubic : degree.value = 3) :
    NamedEquivalent (Name.Coherent.Power.namedPower selected.value 2).name
      (CoherentNamed.Coherence.exact 1).name → False := by
  intro squareUnit
  have cubeValue : NamedEquivalent (Name.Coherent.Power.namedPower selected.value 3).name selected.value.name :=
    (Arithmetic.Product.Congruence.coherentMul_respects
      (Name.Coherent.Power.namedPower selected.value 2) (CoherentNamed.Coherence.exact 1)
      selected.value selected.value squareUnit (NamedEquivalent.refl _)).trans
        (Purelib.Approximation.Gaussian.Arithmetic.Mul.coherentMul_one_left selected.value)
  have cubeUnit := selected.namedEquation
  rw [cubic] at cubeUnit
  exact selected.not_equivalent_one (cubeValue.symm.trans cubeUnit)

/-- A nonidentity cubic unit root has a square operationally distinct from the root itself.

Multiplication of a proposed square-root comparison by the same original
root identifies its cube with its square. The unit-based first-power law
retains the original multiplication program, so the cubic unit equation
would identify the original root with the excluded exact unit.
-/
theorem square_not_equivalent_self (selected : Nonidentity degree family) (cubic : degree.value = 3) :
    NamedEquivalent (Name.Coherent.Power.namedPower selected.value 2).name selected.value.name → False := by
  intro squareSelf
  have firstPower := Purelib.Approximation.Gaussian.Arithmetic.Mul.coherentMul_one_left selected.value
  have squareExpanded : NamedEquivalent (CoherentNamed.mul selected.value selected.value).name
      (Name.Coherent.Power.namedPower selected.value 2).name :=
    Arithmetic.Product.Congruence.coherentMul_respects selected.value
      (Name.Coherent.Power.namedPower selected.value 1) selected.value selected.value
      firstPower.symm (NamedEquivalent.refl _)
  have cubeSquare : NamedEquivalent (Name.Coherent.Power.namedPower selected.value 3).name
      (Name.Coherent.Power.namedPower selected.value 2).name :=
    (Arithmetic.Product.Congruence.coherentMul_respects (Name.Coherent.Power.namedPower selected.value 2)
      selected.value selected.value selected.value squareSelf (NamedEquivalent.refl _)).trans squareExpanded
  have cubeUnit := selected.namedEquation
  rw [cubic] at cubeUnit
  exact selected.not_equivalent_one ((cubeSquare.trans squareSelf).symm.trans cubeUnit)

/-- A nonzero remainder modulo three makes every finite power of the original nonidentity cubic root distinct from one.

The original cubic unit equation reduces the power to its retained remainder
exponent. A nonzero remainder is one or two; the original owner exclusion
and square-unit exclusion rule out the corresponding operational unit value.
-/
theorem power_not_equivalent_one (selected : Nonidentity degree family) (cubic : degree.value = 3)
    (count : Nat) (remainder : count % 3 ≠ 0) :
    NamedEquivalent (Name.Coherent.Power.namedPower selected.value count).name
      (CoherentNamed.Coherence.exact 1).name → False := by
  intro equivalent
  have cube := selected.namedEquation
  rw [cubic] at cube
  have reduced := Name.Coherent.Power.namedPower_mod selected.value 3 cube count
  have atRemainder := reduced.symm.trans equivalent
  have cases : count % 3 = 1 ∨ count % 3 = 2 := by
    have bound := Nat.mod_lt count (by decide : 0 < 3)
    omega0
  cases cases with
  | inl first =>
      rw [first] at atRemainder
      exact selected.not_equivalent_one
        ((Purelib.Approximation.Gaussian.Arithmetic.Mul.coherentMul_one_left selected.value).symm.trans atRemainder)
  | inr second =>
      rw [second] at atRemainder
      exact selected.square_not_equivalent_one cubic atRemainder

end Nonidentity

end Purelib.RootIsolation.Power.Unit
