module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureConnection
public import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.PatchTrimGreenFilling
import Purelib.Geometry.Surfaces.Implicit.Graph.Connection.Chord.Endpoints
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Transport original boundary connection chords to the common area chart -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.Sample

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open FirstAxisConnection (chordPeriod chordEndpointPeriodAllowance abs_chordPeriod_sub_le_endpoints)

variable {equation trim : Sparse Rational 3} {box ambient : Box} {normal : Fin 3}
variable {patch : Patch equation box normal} {firstClock : Bool}
variable {direction : SolveDirection patch trim firstClock} {request : ReadingRequest patch trim}
variable {solve : Bounds} {start finish : Rational}
variable {atStart : (box.axis (clockAxis normal firstClock)).Contains start}
variable {atFinish : (box.axis (clockAxis normal firstClock)).Contains finish}
variable {first : Sample direction request solve start atStart} {last : Sample direction request solve finish atFinish}

/-- The physical planar tag of this original joint sample in its actual cyclic chart axes. -/
public def projectedTag (sample : Sample direction request solve start atStart) : Canonical :=
  let projected := patch.project sample.retained.first.point
  ⟨projected.x, projected.y⟩

/-- A refining arc chart puts its actual projected sample inside the shared area chart. -/
public theorem projectedTag_inside (sample : Sample direction request solve start atStart)
    (parent : Patch equation ambient normal) (refines : box.Refines ambient) :
    parent.parameterBox.Contains sample.projectedTag :=
  (parent.parameterBox_contains sample.projectedTag).mpr
    (parent.project_inside (refines.contains sample.retained.first.point_inside))

/-- Order the actual joint sample endpoints by the original positive chart clock. -/
public def directedProjection (first : Sample direction request solve start atStart)
    (last : Sample direction request solve finish atFinish) : Canonical × Canonical :=
  let originalEdge := (first.projectedTag, last.projectedTag)
  if (direction.clockSlice start atStart).boundaryForward then originalEdge else originalEdge.swap

/-- Every directed projected sample pair uses its arc's retained solve sign in the original chart axes. -/
public theorem directedProjection_eq_clock (first : Sample direction request solve start atStart)
    (last : Sample direction request solve finish atFinish) :
    first.directedProjection last =
      if Differential.boundaryForward firstClock direction.signed then (first.projectedTag, last.projectedTag)
      else (last.projectedTag, first.projectedTag) := by
  unfold directedProjection
  rw [direction.clockSlice_forward]
  cases Differential.boundaryForward firstClock direction.signed <;> rfl

/-- A cached slope lift of the exact projected tag on the common area patch. -/
public abbrev ParentSlopeAt (sample : Sample direction request solve start atStart)
    (parent : Patch equation ambient normal) (derivatives : DerivativeRanges equation ambient) (depth : Nat) :=
  LiftedSlopeAt parent derivatives depth sample.projectedTag

/-- Prepare the common area chart's slope of the original projected tag once. -/
public def prepareParentSlope (sample : Sample direction request solve start atStart)
    (parent : Patch equation ambient normal) (derivatives : DerivativeRanges equation ambient) (depth : Nat) :
    ParentSlopeAt sample parent derivatives depth :=
  prepareLiftedSlope parent derivatives depth sample.projectedTag

/-- Reversing both original readings preserves their absolute gap. -/
private theorem oriented_gap_abs (forward : Bool) (source target : Rational) :
    Fraction.abs (Differential.directed forward source - Differential.directed forward target) =
      Fraction.abs (source - target) := by
  cases forward
  · change Fraction.abs (-source - -target) = _
    rw [show -source - -target = -(source - target) by ring1, Bounds.Abs.abs_neg_direct]
  · rfl

namespace ConnectionChord

set_option genInjectivity false in
/-- An original connection chord retagged on the common area patch at the exact same projected endpoints. -/
public structure ParentReading (original : ConnectionChord first last)
    (parent : Patch equation ambient normal) (derivatives : DerivativeRanges equation ambient) (depth : Nat) where
  /-- Both original directed endpoint coordinates are in the common parameter box. -/
  source_inside : parent.parameterBox.Contains first.projectedTag
  target_inside : parent.parameterBox.Contains last.projectedTag
  /-- The same directed planar chord is read using the common chart height brackets. -/
  value : Rational
  value_eq : value =
    Differential.directed (direction.clockSlice start atStart).boundaryForward
      (liftedChord parent derivatives request.period depth (first.projectedTag, last.projectedTag))
  /-- The local connection fee and measured retagging fee remain separate. -/
  retagFee : Rational
  chord_gap_le : Fraction.abs (original.chord - value) ≤ retagFee
  weighted_gap_le : Fraction.abs ((finish - start) * first.terms.connection - value) ≤
    original.allowance + retagFee

namespace ParentReading

variable {original : ConnectionChord first last} {parent : Patch equation ambient normal}
variable {derivatives : DerivativeRanges equation ambient} {depth : Nat}

/-- The directed planar edge uses the positive chart orientation of the original signed connection. -/
public def edge (_saved : ParentReading original parent derivatives depth) : Canonical × Canonical :=
  first.directedProjection last

/-- The retained edge uses precisely the original pair of projected joint samples. -/
public theorem edge_read (saved : ParentReading original parent derivatives depth) :
    saved.edge = first.directedProjection last := (rfl)

/-- The common chart's exact lifted reading of this directed edge is the retained parent value. -/
public theorem value_eq_edge (saved : ParentReading original parent derivatives depth) :
    saved.value = liftedChord parent derivatives request.period depth saved.edge := by
  let read := liftedChord parent derivatives request.period depth
  let originalEdge := (first.projectedTag, last.projectedTag)
  rw [saved.value_eq]
  unfold edge directedProjection
  cases originalSign : (direction.clockSlice start atStart).boundaryForward
  · change -(read originalEdge) = read originalEdge.swap
    have opposite := liftedChord_swap parent derivatives request.period depth originalEdge
    symm
    calc
      _ = (read originalEdge.swap + read originalEdge) - read originalEdge := by ring1
      _ = _ := by rw [show read originalEdge.swap + read originalEdge = 0 from opposite]; ring1
  · rfl

end ParentReading

/-- Pay the original chord on the common patch using the exact cached original endpoint slopes. -/
public def readParentFrom (original : ConnectionChord first last) (parent : Patch equation ambient normal)
    (derivatives : DerivativeRanges equation ambient) (depth : Nat) (refines : box.Refines ambient)
    (before : ParentSlopeAt first parent derivatives depth) (after : ParentSlopeAt last parent derivatives depth) :
    ParentReading original parent derivatives depth :=
  let firstTag := first.projectedTag
  let lastTag := last.projectedTag
  let source := before.val
  let target := after.val
  let grid := request.period
  let forward := (direction.clockSlice start atStart).boundaryForward
  let value := Differential.directed forward (chordPeriod grid source target)
  let fee := chordEndpointPeriodAllowance grid original.source original.target source target
  have value_eq : value =
      Differential.directed forward (liftedChord parent derivatives grid depth (firstTag, lastTag)) := by
    unfold value source target
    rw [liftedChord_read, before.property, after.property]
  have gap : Fraction.abs (original.chord - value) ≤ fee := by
    rw [original.chord_eq]
    change Fraction.abs (Differential.directed forward (chordPeriod grid original.source original.target) -
      Differential.directed forward (chordPeriod grid source target)) ≤ fee
    rw [oriented_gap_abs]
    exact abs_chordPeriod_sub_le_endpoints grid original.source original.target source target
  have weighted : Fraction.abs ((finish - start) * first.terms.connection - value) ≤
      original.allowance + fee := by
    rw [show (finish - start) * first.terms.connection - value =
      ((finish - start) * first.terms.connection - original.chord) + (original.chord - value) by ring1]
    exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct original.paid gap)
  ⟨first.projectedTag_inside parent refines, last.projectedTag_inside parent refines,
    value, value_eq, fee, gap, weighted⟩

/-- Read both original projected endpoints on the common area patch and pay the exact retagging. -/
public def readParent (original : ConnectionChord first last) (parent : Patch equation ambient normal)
    (derivatives : DerivativeRanges equation ambient) (depth : Nat) (refines : box.Refines ambient) :
    ParentReading original parent derivatives depth :=
  original.readParentFrom parent derivatives depth refines
    (first.prepareParentSlope parent derivatives depth) (last.prepareParentSlope parent derivatives depth)

end ConnectionChord
end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.Sample
