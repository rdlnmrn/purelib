module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Hinge.Phase
public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Triple.Collar
public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Triple.Inspection
public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Triple.Sample
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Resolve actual simultaneous phase triangles on a hinge's shared winding boxes -/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootHinge

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Fin.Product
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Rotation
open Purelib.Data.Rat.Fraction.Order
open Purelib.Riemann.RootContinuation
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Polynomial.Dense.Bivariate
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Owner.Family.Basic (OwnerFamily)
open Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange

variable {family : Basic.DenseBivariate Canonical} {origin direction : Canonical}
  {interval : Interval.Bounds} {data : Prepared family origin direction interval}
  {bounds : data.RootBounds} {budget : RootStepBudget bounds} {count : Nat}
  {polynomial : CoefficientPolynomial} {source : OwnerFamily polynomial count}
  {start : Rational} {same : polynomial = data.polynomialAt start}
  {fibre : RootFibre data start} {inside : interval.Contains start}
  {hinge : RootHinge source same fibre budget inside}
  {first last : Rational} {events : Events hinge.commonBox first last}
  {names : hinge.Names} {collar : Block events} {phaseClass : PhaseClass names collar}

/-- Three literal crossing rows of one simultaneous class and their exact shared incidences. -/
public abbrev Triangle (phaseClass : PhaseClass names collar) :=
  PhaseOrder.Group.Triangle (count := count) (fun item : Occurrence names collar => item.1.val) phaseClass

namespace Triangle

/-- The literal original left owner of the selected three pair rows. -/
@[expose] public def leftOwner (triangle : Triangle phaseClass) : Fin count :=
  Code.left (m := count) (n := count) (phaseClass.entries.get triangle.inner).1.1.val

/-- The literal original middle owner of the selected three pair rows. -/
@[expose] public def middleOwner (triangle : Triangle phaseClass) : Fin count :=
  Code.right (m := count) (n := count) (phaseClass.entries.get triangle.inner).1.1.val

/-- The literal original right owner of the selected three pair rows. -/
@[expose] public def rightOwner (triangle : Triangle phaseClass) : Fin count :=
  Code.right (m := count) (n := count) (phaseClass.entries.get triangle.outer).1.1.val

/-- The first strict common-track refinement supplies room for correcting later rational samples. -/
private def horizontalMargin (names : hinge.Names) (index : Fin count) :
    {margin : Rational // 0 < margin ∧ ∀ stage, 1 ≤ stage →
      (hinge.commonBox index).xLower + margin ≤ ((algebraicReading names index).sample stage).re ∧
      ((algebraicReading names index).sample stage).re + margin ≤ (hinge.commonBox index).xUpper} := by
  let outer := hinge.commonBox index
  let track := hinge.commonTrack index
  let root := names.get index
  let box := (root.stateAt 1).box
  have strict : box.StrictInterior outer := by
    have original : (CoherentRoot.state track 1).box.StrictInterior track.initial.box :=
      track.strict track.initial _ _
    exact Eq.mp (congrArg₂ Box.StrictInterior (congrArg (fun state => state.box) (root.stateAt_eq 1).symm)
      (hinge.commonTrack_box index)) original
  let margin := min (box.xLower - outer.xLower) (outer.xUpper - box.xUpper)
  have positive : 0 < margin := Fraction.Order.Basic.lt_min (Arithmetic.sub_pos_direct strict.left)
    (Arithmetic.sub_pos_direct strict.right)
  refine ⟨margin, positive, ?_⟩
  intro stage later
  have contained : box.Contains ((algebraicReading names index).sample stage) := by
    rw [algebraicReading_sample, root.sample_stateAt]
    unfold box root
    rw [CoherentRoot.CertifiedName.stateAt_eq, CoherentRoot.CertifiedName.stateAt_eq]
    exact (CoherentRoot.state_refines_of_le track later).contains
      (CoherentRoot.state track stage).box.contains_anchor
  have leftMargin := Fraction.Order.Basic.min_le_left (box.xLower - outer.xLower) (outer.xUpper - box.xUpper)
  have rightMargin := Fraction.Order.Basic.min_le_right (box.xLower - outer.xLower) (outer.xUpper - box.xUpper)
  constructor
  · have padded := Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl outer.xLower) leftMargin
    exact (padded.trans_eq (by ring1)).trans contained.1
  · exact (Arithmetic.add_le_add_direct contained.2.1 rightMargin).trans_eq (by ring1)

/-- The original sample streams, time and signs index the rational geometric resolution of this selected class. -/
public abbrev ResolutionIn (triangle : Triangle phaseClass) (window : Block events)
    (orders : Orders hinge.commonBox first last) :=
  FrameTriple.PhaseResolution window orders triangle.leftOwner triangle.middleOwner triangle.rightOwner
    (fun index stage => (algebraicReading names index).sample stage)
    (fun stage => ((phaseClass.entries.get triangle.outer).1.2.2.source.sample stage).re)
    (phaseClass.entries.get triangle.inner).1.2.1.val.sign (phaseClass.entries.get triangle.outer).1.2.1.val.sign
    (phaseClass.entries.get triangle.final).1.2.1.val.sign

/-- Build the rational same-owner triple from exact agreement of the original algebraic phase entries.

The existing Artin comparison applies after the actual collar quiet check.
The named agreement computes a finite approximation request; the middle
sample is then changed only by the displayed rational correction.
-/
public def resolveIn (triangle : Triangle phaseClass) (window : Block events)
    (membership : ∀ index : Fin phaseClass.entries.length, (phaseClass.entries.get index).1.1.val ∈ window.indices)
    (orders : Orders hinge.commonBox first last) : triangle.ResolutionIn window orders := by
  let innerEntry := phaseClass.entries.get triangle.inner
  let outerEntry := phaseClass.entries.get triangle.outer
  let finalEntry := phaseClass.entries.get triangle.final
  let inner := innerEntry.1.2.2
  let outer := outerEntry.1.2.2
  have sharedLeft (stage : Nat) :
      ((algebraicReading names (Code.left (m := count) (n := count) outerEntry.1.1.val)).sample stage) =
        (algebraicReading names triangle.leftOwner).sample stage :=
    congrArg (fun index : Fin count => (algebraicReading names index).sample stage) triangle.sameLeft
  have same : NamedEquivalent inner.value.name outer.value.name :=
    innerEntry.2.trans outerEntry.2.symm
  let margin := horizontalMargin names triangle.middleOwner
  let sample := tripleSample inner outer same sharedLeft 1 margin.val margin.property.1 margin.property.2
  let parameter := (outer.source.sample sample.stage).re
  have inCollar : window.interval.Contains parameter := by
    have paid := phase_in_collar names window outerEntry.1.2 (membership triangle.outer) sample.stage
    exact ⟨paid.1.le, paid.2.le⟩
  let boxes := hinge.commonBox
  have ac : Before first (boxes triangle.leftOwner) (boxes triangle.rightOwner) :=
    Eq.mp (congrArg (fun label => Before first (boxes label) (boxes triangle.rightOwner))
      triangle.sameLeft) outerEntry.1.2.1.val.inversion.initial
  have bc : Before first (boxes triangle.middleOwner) (boxes triangle.rightOwner) :=
    Eq.mp (congrArg₂ (fun a b => Before first (boxes a) (boxes b))
      triangle.sameMiddle triangle.sameRight) finalEntry.1.2.1.val.inversion.initial
  exact FrameTriple.resolveSamples (left := triangle.leftOwner) (middle := triangle.middleOwner)
    (right := triangle.rightOwner) window orders inner outer sample ac bc
    finalEntry.1.2.1.val.sign finalEntry.1.2.1.val.sign_eq inCollar
    (fun owner stage => (algebraicReading names owner).sample stage) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- Resolve the same class on its original parent collar. -/
public abbrev Resolution (triangle : Triangle phaseClass) (orders : Orders hinge.commonBox first last) :=
  triangle.ResolutionIn collar orders

/-- The original class membership pays its parent collar directly. -/
public def resolve (triangle : Triangle phaseClass) (orders : Orders hinge.commonBox first last) :
    triangle.Resolution orders :=
  triangle.resolveIn collar (fun index => (phaseClass.entries.get index).1.1.property) orders

end Triangle

/-- Inspect the original class and compare it at a paid collar in the same original interpolation. -/
public abbrev TriangleOutcomeIn (phaseClass : PhaseClass names collar) (window : Block events)
    (orders : Orders hinge.commonBox first last) :=
  Sum
    (PhaseOrder.Group.Triangle.Rejected (count := count) (fun item : Occurrence names collar => item.1.val) phaseClass)
    ((shape : PhaseOrder.Group.Triangle.Whole (count := count)
        (fun item : Occurrence names collar => item.1.val) phaseClass) ×
      (resolution : Triangle.ResolutionIn shape.triangle window orders) × resolution.located.Comparison)

/-- Inspect the literal original class and apply the original quiet-pair checker on this collar. -/
public def inspectTriangleIn (phaseClass : PhaseClass names collar) (window : Block events)
    (membership : ∀ index : Fin phaseClass.entries.length, (phaseClass.entries.get index).1.1.val ∈ window.indices)
    (orders : Orders hinge.commonBox first last) : TriangleOutcomeIn phaseClass window orders :=
  match PhaseOrder.Group.Triangle.inspect (count := count) (fun item : Occurrence names collar => item.1.val)
      phaseClass with
  | .inl rejected => .inl rejected
  | .inr shape =>
    let triangle : Triangle phaseClass := shape.triangle
    let resolution := triangle.resolveIn window membership orders
    .inr ⟨shape, resolution, resolution.located.compare⟩

/-- Read the result of inspecting the literal original class at the parent collar. -/
public abbrev TriangleOutcome (phaseClass : PhaseClass names collar) (orders : Orders hinge.commonBox first last) :=
  TriangleOutcomeIn phaseClass collar orders

/-- Inspect the original class and its original parent collar. -/
public def inspectTriangle (phaseClass : PhaseClass names collar) (orders : Orders hinge.commonBox first last) :
    TriangleOutcome phaseClass orders :=
  inspectTriangleIn phaseClass collar (fun index => (phaseClass.entries.get index).1.1.property) orders

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootHinge
