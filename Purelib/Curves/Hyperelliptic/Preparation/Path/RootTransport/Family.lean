module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Step
public import Purelib.RootIsolation.Newton.Restart.Separated.Overlap.Separation
public import Purelib.RootIsolation.Owner.Family.Basic
public import Purelib.RootIsolation.Exact.Basic
public import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Integration.Partition.Interval
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Simultaneous transport of the retained degree-indexed root family

The original isolation tracks fix the root indices. Their shared budget
pays exact recentering at the start and moves each root through the same
prepared target fibre. Dependent vectors materialize those steps once.
Pairwise separation refers to the actual resulting owner boxes.
-/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational
open Purelib.Integration
open Purelib.Polynomial.Dense.Bivariate
open Purelib.RootIsolation
open Owner.Family.Basic (OwnerFamily)
open Owner.Bridge.Basic (OwnerBridge)
open Track.Basic (WindingOneTrack)
open Newton.Restart.Separated (uniquenessRadius_paid)

variable {family : Basic.DenseBivariate Canonical} {origin direction : Canonical}
  {interval : Interval.Bounds} {data : Prepared family origin direction interval} {bounds : data.RootBounds}
  {budget : RootStepBudget bounds}

namespace RootStepBudget

/-- A finite family of the original local owners satisfying the common enclosure and boundary payment. -/
public abbrev Family (budget : RootStepBudget bounds) (parameter : Rational) (count : Nat) :=
  {owners : OwnerFamily (data.polynomialAt parameter) count //
    ∀ index, (owners.owner index).box.Refines bounds.fibreBox ∧ budget.floor ≤ (owners.owner index).clearance.bound}

namespace Family

/-- Read the original finite index's owner together with its exact payment. -/
public def atIndex {parameter : Rational} {count : Nat} (family : budget.Family parameter count)
    (index : Fin count) : budget.Carrier parameter :=
  ⟨family.val.owner index, family.property index⟩

/-- Use the original family owner's pairwise separation on the exact stored projections. -/
public theorem separated {parameter : Rational} {count : Nat} (family : budget.Family parameter count)
    {left right : Fin count} (different : left ≠ right) :
    (family.atIndex left).val.box.Separated (family.atIndex right).val.box :=
  family.val.pairwiseSeparated left right different

/-- A paid indexed family reads the identical original owner at that index. -/
public theorem atIndex_owner {parameter : Rational} {count : Nat}
    (family : budget.Family parameter count) (index : Fin count) :
    (family.atIndex index).val = family.val.owner index := by
  unfold atIndex
  rfl

/-- Package paid root readings and their pairwise separation in the original owner-family carrier. -/
public def ofCarriers {parameter : Rational} {count : Nat}
    (owners : Fin count → budget.Carrier parameter)
    (apart : ∀ left right, left ≠ right → (owners left).val.box.Separated (owners right).val.box) :
    budget.Family parameter count :=
  ⟨⟨fun index => (owners index).val, apart⟩, fun index => (owners index).property⟩

/-- Reading a packaged family keeps the complete supplied carrier at its original index. -/
public theorem atIndex_ofCarriers {parameter : Rational} {count : Nat}
    (owners : Fin count → budget.Carrier parameter)
    (apart : ∀ left right, left ≠ right → (owners left).val.box.Separated (owners right).val.box)
    (index : Fin count) :
    (ofCarriers owners apart).atIndex index = owners index := by
  unfold ofCarriers atIndex
  apply Subtype.ext
  rfl

end Family

/-- The actual restarted boxes remain separated when their original track boxes are separated. -/
public theorem Recentered.ownersSeparated {parameter : Rational} {leftBox rightBox : Box}
    {inside : interval.Contains parameter}
    {leftTrack : WindingOneTrack (data.polynomialAt parameter) leftBox}
    {rightTrack : WindingOneTrack (data.polynomialAt parameter) rightBox}
    (left : Recentered budget inside leftTrack) (right : Recentered budget inside rightTrack)
    (degreePositive : 0 < (data.polynomialAt parameter).natDegree)
    (originalApart : leftTrack.initial.box.Separated rightTrack.initial.box) :
    left.owner.val.box.Separated right.owner.val.box := by
  rw [left.owner_box, right.owner_box, left.box_eq, right.box_eq]
  have paid := budget.taylorQuarterPaid inside
  rw [← bounds.atParameter_margin inside] at paid
  exact left.overlap.centeredSeparated_of_initialApart right.overlap degreePositive budget.radiusPositive
    originalApart (uniquenessRadius_paid budget.radiusPositive paid)

end RootStepBudget

set_option genInjectivity false in
/-- The initial paid owner family from the exact original isolation tracks.

The finite indices belong to the original isolation. Each retained Newton
restart carries one actual common refinement from its original track, and
pairwise separation applies to the exact restarted owners.
-/
public structure RootSeed (budget : RootStepBudget bounds) {parameter : Rational} {ambient : Box} {count : Nat}
    (inside : interval.Contains parameter)
    (output : Exact.Basic.Output (data.polynomialAt parameter) ambient count) where
  /-- Each original degree index retains its actual initial restart. -/
  entries : DependentVector (fun index : Fin count => RootStepBudget.Recentered budget inside (output.trackAt index))
  /-- Distinct original indices have separated retained restarted boxes. -/
  separated : ∀ left right : Fin count, left ≠ right →
    (entries.get left).owner.val.box.Separated (entries.get right).owner.val.box

constructive_injectivity RootSeed

/-- Pay the common budget for the original initial isolation without replacing its tracks. -/
public def RootSeed.build (budget : RootStepBudget bounds) {parameter : Rational} {ambient : Box} {count : Nat}
    (inside : interval.Contains parameter) (output : Exact.Basic.Output (data.polynomialAt parameter) ambient count)
    (degreeAtLeastTwo : 2 ≤ (data.polynomialAt parameter).natDegree) : RootSeed budget inside output :=
  let entries := DependentVector.ofFn (fun index : Fin count =>
    budget.recenter inside (output.trackAt index) degreeAtLeastTwo)
  let degreePositive := (show 0 < (2 : Nat) by decide +kernel).trans_le degreeAtLeastTwo
  ⟨entries, fun left right different => (entries.get left).ownersSeparated (entries.get right)
    degreePositive (output.trackAt_pairwiseSeparated left right different)⟩

/-- Read the exact family from the materialized original initial restarts. -/
public def RootSeed.owners {parameter : Rational} {ambient : Box} {count : Nat}
    {inside : interval.Contains parameter} {output : Exact.Basic.Output (data.polynomialAt parameter) ambient count}
    (seed : RootSeed budget inside output) : budget.Family parameter count :=
  RootStepBudget.Family.ofCarriers (fun index => (seed.entries.get index).owner) seed.separated

/-- The initial frame reads the exact original restart box at its retained index. -/
public theorem RootSeed.owners_box {parameter : Rational} {ambient : Box} {count : Nat}
    {inside : interval.Contains parameter} {output : Exact.Basic.Output (data.polynomialAt parameter) ambient count}
    (seed : RootSeed budget inside output) (index : Fin count) :
    (seed.owners.atIndex index).val.box = (seed.entries.get index).owner.val.box := by
  unfold owners RootStepBudget.Family.atIndex RootStepBudget.Family.ofCarriers
  rfl

set_option genInjectivity false in
/-- One root-owner step at every original index on the same two affine endpoint fibres.

The retained steps use the same target fibre input and each has its own
literal source owner and target overlap. Distinct original indices
remain positively separated at the actual restarted target.
-/
public structure RootFamilyStep (budget : RootStepBudget bounds) {start finish : Rational} {count : Nat}
    (source : budget.Family start count) (fibre : RootFibre data finish) (finishInside : interval.Contains finish) where
  /-- The stored step at every original root index, materialized once. -/
  entries : DependentVector (fun index : Fin count => RootStep budget (source.atIndex index) fibre finishInside)
  /-- The actual restarted boxes at distinct original indices are separated. -/
  separated : ∀ left right : Fin count, left ≠ right →
    (entries.get left).restarted.owner.val.box.Separated (entries.get right).restarted.owner.val.box

constructive_injectivity RootFamilyStep

/-- Move and restart the original separated family using one exact target input and the common paid step. -/
public def RootFamilyStep.build (budget : RootStepBudget bounds) (regular : data.Regular)
    {start finish : Rational} {count : Nat} (source : budget.Family start count) (fibre : RootFibre data finish)
    (startInside : interval.Contains start) (finishInside : interval.Contains finish)
    (paid : budget.movement.cost * normSq (Affine.line origin direction finish - Affine.line origin direction start) <
      budget.floor) : RootFamilyStep budget source fibre finishInside := by
  let entries := DependentVector.ofFn (fun index : Fin count =>
    RootStep.build budget regular (source.atIndex index) fibre startInside finishInside paid)
  refine ⟨entries, ?_⟩
  intro left right different
  have initialBox (index : Fin count) :
      (fibre.restartTrack (entries.get index).bridge.rightOwner).initial.box = (source.atIndex index).val.box :=
    (fibre.restartTrack_initialBox _).trans (entries.get index).bridgeBox
  have differentInitials :
      (fibre.restartTrack (entries.get left).bridge.rightOwner).initial.box.Separated
        (fibre.restartTrack (entries.get right).bridge.rightOwner).initial.box := by
    rw [initialBox]
    rw [initialBox]
    exact source.separated different
  exact (entries.get left).restarted.ownersSeparated (entries.get right).restarted fibre.input.degreePositive
    differentInitials

/-- Read the original index family on the exact restarted target boxes. -/
public def RootFamilyStep.target {start finish : Rational} {count : Nat}
    {source : budget.Family start count} {fibre : RootFibre data finish} {finishInside : interval.Contains finish}
    (step : RootFamilyStep budget source fibre finishInside) : budget.Family finish count :=
  RootStepBudget.Family.ofCarriers (fun index => (step.entries.get index).restarted.owner) step.separated

/-- The target frame reads the exact original restarted box at its retained index. -/
public theorem RootFamilyStep.target_box {start finish : Rational} {count : Nat}
    {source : budget.Family start count} {fibre : RootFibre data finish} {finishInside : interval.Contains finish}
    (step : RootFamilyStep budget source fibre finishInside) (index : Fin count) :
    (step.target.atIndex index).val.box = (step.entries.get index).restarted.owner.val.box := by
  unfold target RootStepBudget.Family.atIndex RootStepBudget.Family.ofCarriers
  rfl

/-- Read the original root bridge at any exact parameter of a retained paid cell.

The literal cell endpoint reuses the stored bridge. Every other parameter
uses the same original source owner and the whole-cell movement payment.
-/
public def RootFamilyStep.bridgeAt (regular : data.Regular) {start finish parameter : Rational} {count : Nat}
    {source : budget.Family start count} {fibre : RootFibre data finish} {finishInside : interval.Contains finish}
    (step : RootFamilyStep budget source fibre finishInside)
    (schedule : RootSchedule bounds budget.movement budget.floor)
    (member : (⟨start, finish⟩ : Partition.Interval) ∈ schedule.parts)
    (inside : start ≤ parameter ∧ parameter ≤ finish) (index : Fin count) :
    OwnerBridge (data.polynomialAt start) (data.polynomialAt parameter) :=
  if equal : parameter = finish then
    (step.entries.get index).bridge.castPolynomials rfl (congrArg data.polynomialAt equal.symm)
  else
    budget.bridgeAt regular (source.atIndex index)
      (schedule.inside member ⟨le_rfl, schedule.ordered member⟩)
      (schedule.inside member inside) (schedule.paid budget.floorPositive member inside)

/-- Every retained or intermediate bridge stays in its original indexed source box. -/
public theorem RootFamilyStep.bridgeAt_box (regular : data.Regular) {start finish parameter : Rational} {count : Nat}
    {source : budget.Family start count} {fibre : RootFibre data finish} {finishInside : interval.Contains finish}
    (step : RootFamilyStep budget source fibre finishInside)
    (schedule : RootSchedule bounds budget.movement budget.floor)
    (member : (⟨start, finish⟩ : Partition.Interval) ∈ schedule.parts)
    (inside : start ≤ parameter ∧ parameter ≤ finish) (index : Fin count) :
    (step.bridgeAt regular schedule member inside index).box = (source.atIndex index).val.box := by
  unfold bridgeAt
  split
  · exact (OwnerBridge.castPolynomials_box (step.entries.get index).bridge _ _).trans
      (step.entries.get index).bridgeBox
  · exact budget.bridgeAt_box regular (source.atIndex index) _ _ _

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared
