module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Projection.Transition.Order
public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Projection.Transition.Triple
public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Triple.Collar
public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Triple.Sample
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # A simultaneous phase triangle on the exact original chart collar

The three selected occurrences are the retained entries of one algebraic
phase class. The first strict refinement of the original middle root
track pays the horizontal correction of its common-stage sample.
-/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootFamilyStep.ProjectionCell.Transition

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Coordinates.Rotation (rotate)
open Purelib.Data.Fin.Product
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Rotation
open Purelib.Data.Rat.Fraction.Order
open Purelib.Riemann.RootContinuation
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Polynomial.Dense.Bivariate
open Purelib.RootIsolation.Track
open Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange

variable {family : Basic.DenseBivariate Canonical} {origin direction : Canonical}
  {interval : Interval.Bounds} {data : Prepared family origin direction interval}
  {bounds : data.RootBounds} {budget : RootStepBudget bounds}
  {start middle finish : Rational} {count : Nat}
  {source : budget.Family start count} {startFibre : RootFibre data start}
  {middleFibre : RootFibre data middle} {middleInside : interval.Contains middle}
  {finishFibre : RootFibre data finish} {finishInside : interval.Contains finish}
  {firstStep : RootFamilyStep budget source middleFibre middleInside}
  {nextStep : RootFamilyStep budget firstStep.target finishFibre finishInside}
  {firstChart : Projection.Selection (fun index : Fin count => startFibre.track (source.atIndex index).val)}
  {nextChart : Projection.Selection (fun index : Fin count => middleFibre.track (firstStep.target.atIndex index).val)}
  {firstCell : ProjectionCell firstStep firstChart} {nextCell : ProjectionCell nextStep nextChart}

/-- A phase class of exact original crossing occurrences on this collar. -/
public abbrev PhaseClass (change : Transition firstCell nextCell) (names : change.RootNames)
    (collar : change.Collar) :=
  PhaseOrder.Group (fun item : change.Occurrence names collar => item.2.2.source)

/-- Three actual members of a simultaneous class with their three original incidences. -/
public abbrev PhaseTriangle (change : Transition firstCell nextCell) (names : change.RootNames)
    (collar : change.Collar) (phaseClass : change.PhaseClass names collar) :=
  PhaseOrder.Group.Triangle (count := count) (fun occurrence : change.Occurrence names collar =>
    occurrence.1.val) phaseClass

namespace PhaseTriangle

variable {change : Transition firstCell nextCell} {names : change.RootNames} {collar : change.Collar}
  {phaseClass : change.PhaseClass names collar}

/-- The literal original left owner of the selected three pair rows. -/
@[expose] public def leftOwner (triangle : PhaseTriangle change names collar phaseClass) : Fin count :=
  Code.left (m := count) (n := count) (phaseClass.entries.get triangle.inner).1.1.val

/-- The literal original middle owner of the selected three pair rows. -/
@[expose] public def middleOwner (triangle : PhaseTriangle change names collar phaseClass) : Fin count :=
  Code.right (m := count) (n := count) (phaseClass.entries.get triangle.inner).1.1.val

/-- The literal original right owner of the selected three pair rows. -/
@[expose] public def rightOwner (triangle : PhaseTriangle change names collar phaseClass) : Fin count :=
  Code.right (m := count) (n := count) (phaseClass.entries.get triangle.outer).1.1.val

/-- A strict first refinement gives uniform horizontal room for all retained later samples of this original track. -/
private def horizontalMargin (change : Transition firstCell nextCell) (names : change.RootNames)
    (index : Fin count) :
    {margin : Rational // 0 < margin ∧ ∀ stage, 1 ≤ stage →
      (firstStep.target.atIndex index).val.box.xLower + margin ≤
        ((change.algebraicReading names index).sample stage).re ∧
      ((change.algebraicReading names index).sample stage).re + margin ≤
        (firstStep.target.atIndex index).val.box.xUpper} := by
  let owner := (firstStep.target.atIndex index).val
  let track := middleFibre.track owner
  let root := names.get index
  let box := (root.stateAt 1).box
  have strict : box.StrictInterior owner.box := by
    have original : (CoherentRoot.state track 1).box.StrictInterior track.initial.box :=
      track.strict track.initial _ _
    have index_eq := root.stateAt_eq 1
    exact Eq.mp (congrArg₂ Box.StrictInterior (congrArg (fun state => state.box) index_eq.symm)
      (middleFibre.track_initialBox owner)) original
  let margin := min (box.xLower - owner.box.xLower) (owner.box.xUpper - box.xUpper)
  have positive : 0 < margin := Fraction.Order.Basic.lt_min (Arithmetic.sub_pos_direct strict.left)
    (Arithmetic.sub_pos_direct strict.right)
  refine ⟨margin, positive, ?_⟩
  intro stage later
  have inside : box.Contains ((change.algebraicReading names index).sample stage) := by
    rw [change.algebraicReading_sample, (names.get index).sample_stateAt]
    unfold box root
    rw [CoherentRoot.CertifiedName.stateAt_eq, CoherentRoot.CertifiedName.stateAt_eq]
    exact (CoherentRoot.state_refines_of_le track later).contains
      (CoherentRoot.state track stage).box.contains_anchor
  have leftMargin := Fraction.Order.Basic.min_le_left (box.xLower - owner.box.xLower) (owner.box.xUpper - box.xUpper)
  have rightMargin := Fraction.Order.Basic.min_le_right (box.xLower - owner.box.xLower) (owner.box.xUpper - box.xUpper)
  constructor
  · exact ((Arithmetic.add_le_add_direct (le_refl owner.box.xLower) leftMargin).trans_eq (by ring1)).trans inside.1
  · exact (Arithmetic.add_le_add_direct inside.2.1 rightMargin).trans_eq (by ring1)

/-- The original sample streams, time and signs index the rational geometric resolution of this selected class. -/
public abbrev ResolutionIn (triangle : PhaseTriangle change names collar phaseClass) (window : change.Collar) :=
  FrameTriple.PhaseResolution window change.orders triangle.leftOwner triangle.middleOwner triangle.rightOwner
    (fun index stage => (change.algebraicReading names index).sample stage)
    (fun stage => ((phaseClass.entries.get triangle.outer).1.2.2.source.sample stage).re)
    (phaseClass.entries.get triangle.inner).1.2.1.val.sign (phaseClass.entries.get triangle.outer).1.2.1.val.sign
    (phaseClass.entries.get triangle.final).1.2.1.val.sign

/-- Build the rational same-owner triple from exact agreement of the original algebraic phase entries.

The existing Artin comparison applies after the actual collar quiet check.
The named agreement computes a finite approximation request; the middle
sample is then changed only by the displayed rational correction.
-/
public def resolveIn (triangle : PhaseTriangle change names collar phaseClass) (window : change.Collar)
    (membership : ∀ index : Fin phaseClass.entries.length, (phaseClass.entries.get index).1.1.val ∈ window.indices) :
    triangle.ResolutionIn window := by
  let innerEntry := phaseClass.entries.get triangle.inner
  let outerEntry := phaseClass.entries.get triangle.outer
  let finalEntry := phaseClass.entries.get triangle.final
  let inner := innerEntry.1.2.2
  let outer := outerEntry.1.2.2
  have sharedLeft (stage : Nat) :
      ((change.algebraicReading names (Code.left (m := count) (n := count) outerEntry.1.1.val)).sample stage) =
        (change.algebraicReading names triangle.leftOwner).sample stage :=
    congrArg (fun index : Fin count => (change.algebraicReading names index).sample stage) triangle.sameLeft
  have same : NamedEquivalent inner.value.name outer.value.name :=
    innerEntry.2.trans outerEntry.2.symm
  let margin := horizontalMargin change names triangle.middleOwner
  let sample := tripleSample inner outer same sharedLeft 1 margin.val margin.property.1 margin.property.2
  let parameter := (outer.source.sample sample.stage).re
  have inCollar : window.interval.Contains parameter := by
    have paid := change.phase_in_collar names outerEntry.1.2 window (membership triangle.outer) sample.stage
    exact ⟨paid.1.le, paid.2.le⟩
  let boxes := fun label : Fin count => (firstStep.target.atIndex label).val.box
  have ac : Before firstChart.slope (boxes triangle.leftOwner) (boxes triangle.rightOwner) :=
    Eq.mp (congrArg (fun label => Before firstChart.slope (boxes label) (boxes triangle.rightOwner))
      triangle.sameLeft) outerEntry.1.2.1.val.inversion.initial
  have bc : Before firstChart.slope (boxes triangle.middleOwner) (boxes triangle.rightOwner) :=
    Eq.mp (congrArg₂ (fun a b => Before firstChart.slope (boxes a) (boxes b))
      triangle.sameMiddle triangle.sameRight) finalEntry.1.2.1.val.inversion.initial
  exact FrameTriple.resolveSamples (left := triangle.leftOwner) (middle := triangle.middleOwner)
    (right := triangle.rightOwner) window change.orders inner outer sample ac bc
    finalEntry.1.2.1.val.sign finalEntry.1.2.1.val.sign_eq inCollar
    (fun owner stage => (change.algebraicReading names owner).sample stage) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- Resolve the same class on its original parent collar. -/
public abbrev Resolution (triangle : PhaseTriangle change names collar phaseClass) :=
  triangle.ResolutionIn collar

/-- The saved original occurrence membership pays the same parent collar. -/
public def resolve (triangle : PhaseTriangle change names collar phaseClass) : triangle.Resolution :=
  triangle.resolveIn collar (fun index => (phaseClass.entries.get index).1.1.property)

end PhaseTriangle

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootFamilyStep.ProjectionCell.Transition
