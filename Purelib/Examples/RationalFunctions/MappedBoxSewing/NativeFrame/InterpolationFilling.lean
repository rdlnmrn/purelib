module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.InterpolationStrips

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Interpolation

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersCore
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersRadialCore

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.NativeFrame
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Source
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Scans

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchorsSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Cycle
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Core
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference

import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Data.List.Permutation
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Reparameterization
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Data.Rat.Interval.Basic
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Polynomial.Bounds.Horner
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Topology.Surface.Triangulation.Edge
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Data.Gaussian.Basic

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
namespace Jacobian.Boundary.SurfaceReference.NativeFrame.Interpolation

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.List
open Traces.Sources.Chords.Anchors
open Purelib.RationalFunctions.Curve.Canonical

/-- The original phase preparation fixes the exact leaf owner of its boundary decomposition. -/
private abbrev Decomposition (kind : Bool) (side : Fin 4) :=
  PreparedBoxPartitions.SideDecomposition (grid kind side).1

/-- Construct only the four absent phase-grid decompositions, once before boundary selectors. -/
private def missingDecompositions : Decomposition false 2 × Decomposition false 3 ×
    Decomposition true 2 × Decomposition true 3 :=
  ⟨PreparedBoxPartitions.decomposeSides (grid false 2).1,
   PreparedBoxPartitions.decomposeSides (grid false 3).1,
   PreparedBoxPartitions.decomposeSides (grid true 2).1,
   PreparedBoxPartitions.decomposeSides (grid true 3).1⟩

/-- Adopt every same complete old decomposition or its genuine saved phase decomposition. -/
private def decomposition (kind : Bool) (side : Fin 4) : Decomposition kind side :=
  Bool.casesOn (motive := fun kind => Decomposition kind side) kind
    (Fin.cases (motive := Decomposition false) (Connectors.decomposition false 0)
      (fun rest => Fin.cases (motive := fun rest => Decomposition false rest.succ) (Connectors.decomposition false 1)
        (fun final => Fin.cases (motive := fun final => Decomposition false final.succ.succ) missingDecompositions.1
          (fun last => Fin.cases (motive := fun last => Decomposition false last.succ.succ.succ)
            missingDecompositions.2.1 (fun empty => Fin.elim0 empty) last) final) rest) side)
    (Fin.cases (motive := Decomposition true) (Connectors.decomposition true 0)
      (fun rest => Fin.cases (motive := fun rest => Decomposition true rest.succ) (Connectors.decomposition true 1)
        (fun final => Fin.cases (motive := fun final => Decomposition true final.succ.succ) missingDecompositions.2.2.1
          (fun last => Fin.cases (motive := fun last => Decomposition true last.succ.succ.succ)
            missingDecompositions.2.2.2 (fun empty => Fin.elim0 empty) last) final) rest) side)

/-- Each adopted decomposition retains its exact original depth construction. -/
private theorem decomposed (kind : Bool) (side : Fin 4) :
    decomposition kind side = PreparedBoxPartitions.decomposeSides (grid kind side).1 := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  all_goals cases kind
  all_goals first
    | exact side_decomposed 0
    | exact side_decomposed 1
    | exact corner_decomposed 0
    | exact corner_decomposed 1
    | rfl

/-- The ordered boundary-code family retains the same actual phase-grid leaf bound. -/
private abbrev Codes (kind : Bool) (side : Fin 4) :=
  VectorData (List (Fin (grid kind side).leaves.length)) 4

/-- Build only the four missing ordered boundary-code banks from the same saved decompositions. -/
private def missingCodes : Codes false 2 × Codes false 3 × Codes true 2 × Codes true 3 :=
  ⟨Grid.sideIndices (grid false 2) (decomposition false 2),
   Grid.sideIndices (grid false 3) (decomposition false 3),
   Grid.sideIndices (grid true 2) (decomposition true 2),
   Grid.sideIndices (grid true 3) (decomposition true 3)⟩

/-- Read each old complete code word or its once-built original phase-grid code bank. -/
private def codes (kind : Bool) (side : Fin 4) : Codes kind side :=
  Bool.casesOn (motive := fun kind => Codes kind side) kind
    (Fin.cases (motive := Codes false) (Connectors.codes false 0)
      (fun rest => Fin.cases (motive := fun rest => Codes false rest.succ) (Connectors.codes false 1)
        (fun final => Fin.cases (motive := fun final => Codes false final.succ.succ) missingCodes.1
          (fun last => Fin.cases (motive := fun last => Codes false last.succ.succ.succ)
            missingCodes.2.1 (fun empty => Fin.elim0 empty) last) final) rest) side)
    (Fin.cases (motive := Codes true) (Connectors.codes true 0)
      (fun rest => Fin.cases (motive := fun rest => Codes true rest.succ) (Connectors.codes true 1)
        (fun final => Fin.cases (motive := fun final => Codes true final.succ.succ) missingCodes.2.2.1
          (fun last => Fin.cases (motive := fun last => Codes true last.succ.succ.succ)
            missingCodes.2.2.2 (fun empty => Fin.elim0 empty) last) final) rest) side)

/-- Every code selector retains the same original supplied-decomposition constructor. -/
private theorem codes_original (kind : Bool) (side : Fin 4) :
    codes kind side = Grid.sideIndices (grid kind side) (decomposition kind side) := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  all_goals cases kind
  all_goals first
    | exact side_codes_original 0
    | exact side_codes_original 1
    | exact corner_codes_original 0
    | exact corner_codes_original 1
    | rfl

/-- Original code words are the actual phase filling's geometric boundary indices. -/
private theorem code_boundary (kind : Bool) (side boundary : Fin 4) :
    codes kind side boundary = Grid.boundaryIndices (grid kind side) boundary :=
  (congrArg (fun actual : Codes kind side => actual boundary) (codes_original kind side)).trans
    (Grid.sideIndices_original (grid kind side) (decomposition kind side) (decomposed kind side) boundary)

/-- The same retained filling mesh is the exact owner of each bounded boundary-slot word. -/
private abbrev Slots (kind : Bool) (side : Fin 4) :=
  VectorData (List (Fin (filling kind side).realization.mesh.triangulation.boundary.length)) 4

/-- Selection retains each original bounded grid-code occurrence and actual checked mesh slot. -/
private def Selection (kind : Bool) (side boundary : Fin 4) (slots : Slots kind side) : Prop :=
  List.Forall₂ (fun code slot =>
    (filling kind side).realization.incidence.slot
      (Grid.boundaryCorner (grid kind side) (filling kind side).realization.mesh code boundary) = .boundary slot)
    (codes kind side boundary) (slots boundary)

/-- Construct the genuinely missing original boundary-slot bank of one retained phase filling. -/
private def slotsAt (kind : Bool) (side : Fin 4) : Slots kind side :=
  Grid.boundarySlots (grid kind side) (filling kind side).realization.mesh
    (filling kind side).realization.incidence Cycle.proper (prepared kind side).property
    (codes kind side) (code_boundary kind side)

/-- Each original filling selects its retained boundary-code and slot occurrences. -/
private theorem slotsAt_selected (kind : Bool) (side boundary : Fin 4) :
    Selection kind side boundary (slotsAt kind side) :=
  Grid.boundarySlots_retained (grid kind side) (filling kind side).realization.mesh
    (filling kind side).realization.incidence Cycle.proper (prepared kind side).property
    (codes kind side) (code_boundary kind side) boundary

/-- Only the four new phase fillings require boundary-slot construction, retained once before selectors. -/
private def missingSlots : Slots false 2 × Slots false 3 × Slots true 2 × Slots true 3 :=
  ⟨slotsAt false 2, slotsAt false 3, slotsAt true 2, slotsAt true 3⟩

/-- Adopt each same old boundary-slot tuple or its genuinely new retained phase-grid tuple. -/
private def slots (kind : Bool) (side : Fin 4) : Slots kind side :=
  Bool.casesOn (motive := fun kind => Slots kind side) kind
    (Fin.cases (motive := Slots false) (Connectors.slots false 0)
      (fun rest => Fin.cases (motive := fun rest => Slots false rest.succ) (Connectors.slots false 1)
        (fun final => Fin.cases (motive := fun final => Slots false final.succ.succ) missingSlots.1
          (fun last => Fin.cases (motive := fun last => Slots false last.succ.succ.succ)
            missingSlots.2.1 (fun empty => Fin.elim0 empty) last) final) rest) side)
    (Fin.cases (motive := Slots true) (Connectors.slots true 0)
      (fun rest => Fin.cases (motive := fun rest => Slots true rest.succ) (Connectors.slots true 1)
        (fun final => Fin.cases (motive := fun final => Slots true final.succ.succ) missingSlots.2.2.1
          (fun last => Fin.cases (motive := fun last => Slots true last.succ.succ.succ)
            missingSlots.2.2.2 (fun empty => Fin.elim0 empty) last) final) rest) side)

/-- The four genuinely new slot selectors retain exactly their original supplied-filling constructions. -/
private theorem missing_slots_original (kind : Bool) (side : Fin 4) (new : side = 2 ∨ side = 3) :
    slots kind side = slotsAt kind side := by
  rcases new with rfl | rfl
  all_goals cases kind
  all_goals rfl

/-- Actual checked incidence identifies every retained old or new code-slot occurrence. -/
private theorem selected (kind : Bool) (side boundary : Fin 4) : Selection kind side boundary (slots kind side) := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  · cases kind
    · exact side_selected 0 boundary
    · exact corner_selected 0 boundary
  · cases kind
    · exact side_selected 1 boundary
    · exact corner_selected 1 boundary
  · cases kind
    · exact Eq.mpr (congrArg (Selection false 2 boundary) (missing_slots_original false 2 (.inl rfl)))
        (slotsAt_selected false 2 boundary)
    · exact Eq.mpr (congrArg (Selection true 2 boundary) (missing_slots_original true 2 (.inl rfl)))
        (slotsAt_selected true 2 boundary)
  · cases kind
    · exact Eq.mpr (congrArg (Selection false 3 boundary) (missing_slots_original false 3 (.inr rfl)))
        (slotsAt_selected false 3 boundary)
    · exact Eq.mpr (congrArg (Selection true 3 boundary) (missing_slots_original true 3 (.inr rfl)))
        (slotsAt_selected true 3 boundary)

/-- All four identity-phase decomposition selectors retain their complete original payloads. -/
private theorem identity_decompositions : HEq (decomposition false 0) (Connectors.decomposition false 0) ∧
    HEq (decomposition false 1) (Connectors.decomposition false 1) ∧
    HEq (decomposition true 0) (Connectors.decomposition true 0) ∧
    HEq (decomposition true 1) (Connectors.decomposition true 1) :=
  ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- All four identity-phase boundary-code words retain their complete original ordered lists. -/
private theorem identity_codes : HEq (codes false 0) (Connectors.codes false 0) ∧
    HEq (codes false 1) (Connectors.codes false 1) ∧ HEq (codes true 0) (Connectors.codes true 0) ∧
    HEq (codes true 1) (Connectors.codes true 1) := ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- All four identity-phase selected boundary words retain their complete original bounded slot payloads. -/
private theorem identity_slots : HEq (slots false 0) (Connectors.slots false 0) ∧
    HEq (slots false 1) (Connectors.slots false 1) ∧ HEq (slots true 0) (Connectors.slots true 0) ∧
    HEq (slots true 1) (Connectors.slots true 1) := ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- The same saved raw reversal keeps its actual descending left boundary at the true reflected parameter. -/
private theorem raw_value (kind : Bool) (side : Fin 4) (time : Rational) :
    Path.value ((whole kind side).edges 3).reverse (1 : Rational) time =
      let parameters := Affine.line (Box.Gaussian.Corners.sideStart Box.unit 3)
        (Box.Gaussian.Corners.sideFinish Box.unit 3 - Box.Gaussian.Corners.sideStart Box.unit 3) (1 - time)
      let image := Grid.image (coordinates kind side 0) (coordinates kind side 1) parameters
      (⟨image.x, image.y⟩ : Pair Rational 1) := by
  change Path.value ((whole kind side).edges 3) (1 : Rational) time = _
  have actual := (whole kind side).value 3 time
  have parameters := Grid.WholeSides.unit_parameters
  rewrite [parameters.2.2.2.2.2.2.1, parameters.2.2.2.2.2.2.2] at actual
  exact actual.trans (congrArg (fun parameters : Canonical =>
    let image := Grid.image (coordinates kind side 0) (coordinates kind side 1) parameters
    (⟨image.x, image.y⟩ : Pair Rational 1))
    (Affine.line_reverse (⟨0, 1⟩ : Canonical) ⟨0, 0⟩ time))

/-- Each same retained native phase filling derives its complete three-side turn against its raw reference. -/
private theorem connector_turn (kind : Bool) (side : Fin 4) :
    Lifted.compose ((whole kind side).comparisons.get 0).traversal.turn
      (Lifted.compose ((whole kind side).comparisons.get 1).traversal.turn
        ((whole kind side).comparisons.get 2).traversal.turn) =
      ((whole kind side).comparisons.get 3).traversal.turn :=
  Grid.Filled.connector_turn (filling kind side) Cycle.proper (prepared kind side).property
    (decomposition kind side) (decomposed kind side) (codes kind side) (codes_original kind side)
    (slots kind side) (selected kind side)
    ((whole kind side).comparisons.get 0) ((whole kind side).comparisons.get 1)
    ((whole kind side).comparisons.get 2) ((whole kind side).comparisons.get 3)
    (whole kind side).backward ((whole kind side).unit 0) ((whole kind side).unit 1)
    ((whole kind side).unit 2) ((whole kind side).unit 3)
    ((whole kind side).value 0) ((whole kind side).value 1) ((whole kind side).value 2)
    (raw_value kind side) (whole kind side).backward_original

/-- The original ordered eight native occurrences retain their complete filled boundary residual.

Every actual grid, filling, selected boundary code and whole independent
scanner remains supplied by its same retained bank. The original ordered
side/corner fold is composed without imposing any cyclic phase equality.
-/
private theorem filled_turn :
    Lifted.compose (Lifted.sum common.positive
      (fun item => ((whole item.1 item.2).comparisons.get 0).traversal.turn) Connectors.word)
      (Lifted.compose (Lifted.sum common.positive
        (fun item => ((whole item.1 item.2).comparisons.get 1).traversal.turn) Connectors.word)
        (Lifted.sum common.positive
          (fun item => ((whole item.1 item.2).comparisons.get 2).traversal.turn) Connectors.word)) =
      Lifted.sum common.positive
        (fun item => ((whole item.1 item.2).comparisons.get 3).traversal.turn) Connectors.word := by
  let bottom := fun item : Bool × Fin 4 => ((whole item.1 item.2).comparisons.get 0).traversal.turn
  let right := fun item : Bool × Fin 4 => ((whole item.1 item.2).comparisons.get 1).traversal.turn
  let top := fun item : Bool × Fin 4 => ((whole item.1 item.2).comparisons.get 2).traversal.turn
  let raw := fun item : Bool × Fin 4 => ((whole item.1 item.2).comparisons.get 3).traversal.turn
  have all := Lifted.sum_congr common.positive Connectors.word
    (fun item => Lifted.compose (bottom item) (Lifted.compose (right item) (top item))) raw
      (fun item _member => connector_turn item.1 item.2)
  have inner := Lifted.sum_compose common.positive right top Connectors.word
  have outer := Lifted.sum_compose common.positive bottom
    (fun item => Lifted.compose (right item) (top item)) Connectors.word
  exact (outer.trans (congrArg
    (Lifted.compose (Lifted.sum common.positive bottom Connectors.word)) inner)).symm.trans all

/-- Read one complete original phase-grid boundary scan's lifted turn. -/
public abbrev boundaryTurn (kind : Bool) (side edge : Fin 4) :=
  ((whole kind side).comparisons.get edge).traversal.turn

/-- The actual outgoing corner connector reverses the preceding side connector with its true clearing ratio. -/
private theorem leaving_turn (side : Fin 4) :
    boundaryTurn true side 0 = (boundaryTurn false side 2).inverse := by
  let before := (whole false side).comparisons.get 2
  let after := (whole true side).comparisons.get 0
  have initial : 1 - after.interval.lower = before.interval.upper := by
    rewrite [(Strips.native_unit true side 0).1, (Strips.native_unit false side 2).2]
    decide
  have terminal : 1 - after.interval.upper = before.interval.lower := by
    rewrite [(Strips.native_unit true side 0).2, (Strips.native_unit false side 2).1]
    decide
  exact before.turn_eq_inverse_of_reflected_scale after 1 (leavingRatio side) initial terminal
    (fun time _ => (leaving side time).1) (fun time _ => (leaving side time).2)

/-- Genuine equal-face incidence keeps the full reflected incoming connector and actual positive ratio. -/
private theorem entering_same (side : Fin 4)
    (same : Source.face (Sewing.following side) = Source.face side) (time : Rational) :
    0 < 1 / enteringRatio side time ∧
    Path.value ((whole false (Sewing.following side)).edges 0) 1 time =
      Pair.scale (1 / enteringRatio side time)
        (Path.value ((whole true side).edges 2) 1 (1 - time)) := by
  have actual := Strips.physical_entering side time
  refine ⟨actual.1, ?_⟩
  rewrite [Strips.native_bottom, Strips.native_top, same]
  exact (congrArg (fun value : Pair Rational 1 => phaseFactors.get (Source.face side) * value)
    actual.2).trans (Pair.mul_scale _ _ _)

/-- Two independent incoming scans reverse only when the original face bank proves the same actual phase. -/
private theorem entering_turn (side : Fin 4)
    (same : Source.face (Sewing.following side) = Source.face side) :
    boundaryTurn false (Sewing.following side) 0 = (boundaryTurn true side 2).inverse := by
  let before := (whole true side).comparisons.get 2
  let after := (whole false (Sewing.following side)).comparisons.get 0
  have initial : 1 - after.interval.lower = before.interval.upper := by
    rewrite [(Strips.native_unit false (Sewing.following side) 0).1, (Strips.native_unit true side 2).2]
    decide
  have terminal : 1 - after.interval.upper = before.interval.lower := by
    rewrite [(Strips.native_unit false (Sewing.following side) 0).2, (Strips.native_unit true side 2).1]
    decide
  exact before.turn_eq_inverse_of_reflected_scale after 1 (fun time => 1 / enteringRatio side time)
    initial terminal (fun time _ => (entering_same side same time).1)
      (fun time _ => (entering_same side same time).2)

/-- A horizontal occurrence retains its original side/corner and lower/upper boundary labels. -/
private abbrev Horizontal := (Bool × Fin 4) × Bool

/-- Read the original complete boundary turn at one labelled horizontal occurrence. -/
private def horizontalTurn (item : Horizontal) : Lifted 1 :=
  boundaryTurn item.1.1 item.1.2 (if item.2 then 2 else 0)

/-- Retain both complete horizontal occurrence words of the same ordered eight-grid bank. -/
private def horizontals : List Horizontal :=
  Connectors.word.map (fun item => (item, false)) ++ Connectors.word.map (fun item => (item, true))

/-- The four true inter-face connector ends remain uncancelled. -/
private def phaseEnds : List Horizontal :=
  [((true, 1), true), ((false, 2), false), ((true, 3), true), ((false, 0), false)]

/-- Only the six actual same-face outgoing or incoming connector pairs are selected for cancellation. -/
private def sameFacePairs : List (Horizontal × Horizontal) :=
  [(((true, 0), false), ((false, 0), true)),
   (((false, 1), false), ((true, 0), true)),
   (((true, 1), false), ((false, 1), true)),
   (((true, 2), false), ((false, 2), true)),
   (((false, 3), false), ((true, 2), true)),
   (((true, 3), false), ((false, 3), true))]

/-- The explicit original occurrence permutation retains all sixteen horizontal labels exactly once. -/
private theorem horizontal_order : List.Perm horizontals
    (phaseEnds ++ sameFacePairs.flatMap (fun pair => [pair.1, pair.2])) := by
  change List.Perm [((false, 0), false), ((true, 0), false), ((false, 1), false), ((true, 1), false), ((false, 2),
        false), ((true, 2), false), ((false, 3), false), ((true, 3), false), ((false, 0), true), ((true, 0), true),
        ((false, 1), true), ((true, 1), true), ((false, 2), true), ((true, 2), true), ((false, 3), true), ((true,
        3), true)]
    [((true, 1), true), ((false, 2), false), ((true, 3), true), ((false, 0), false), ((true, 0), false), ((false,
        0), true), ((false, 1), false), ((true, 0), true), ((true, 1), false), ((false, 1), true), ((true, 2),
        false), ((false, 2), true), ((false, 3), false), ((true, 2), true), ((true, 3), false), ((false, 3), true)]
  let checked := Permutation.certify
    ([((false, 0), false), ((true, 0), false), ((false, 1), false), ((true, 1), false), ((false, 2),
        false), ((true, 2), false), ((false, 3), false), ((true, 3), false), ((false, 0), true), ((true, 0), true),
        ((false, 1), true), ((true, 1), true), ((false, 2), true), ((true, 2), true), ((false, 3), true), ((true,
        3), true)] : List Horizontal)
    [((true, 1), true), ((false, 2), false), ((true, 3), true), ((false, 0), false), ((true, 0), false), ((false,
        0), true), ((false, 1), false), ((true, 0), true), ((true, 1), false), ((false, 1), true), ((true, 2),
        false), ((false, 2), true), ((false, 3), false), ((true, 2), true), ((true, 3), false), ((false, 3), true)]
  have success : (match checked with | .ok _ => true | .error _ => false) = true := by decide
  cases outcome : checked with
  | ok certificate => exact certificate.permutation
  | error invalid => rewrite [outcome] at success; cases success

/-- Every selected same-face pair cancels through its actual full reflected connector scans. -/
private theorem same_face_inverse (pair : Horizontal × Horizontal) (member : pair ∈ sameFacePairs) :
    Lifted.compose (horizontalTurn pair.1) (horizontalTurn pair.2) = Lifted.zero common.positive := by
  rcases Membership.mem_cons.mp member with rfl | member
  · change Lifted.compose (boundaryTurn true 0 0) (boundaryTurn false 0 2) = _
    rewrite [leaving_turn]
    exact Lifted.inverse_compose _
  rcases Membership.mem_cons.mp member with rfl | member
  · change Lifted.compose (boundaryTurn false 1 0) (boundaryTurn true 0 2) = _
    have same : Source.face (Sewing.following 0) = Source.face 0 := rfl
    have actual := entering_turn 0 same
    change boundaryTurn false 1 0 = _ at actual
    rewrite [actual]
    exact Lifted.inverse_compose _
  rcases Membership.mem_cons.mp member with rfl | member
  · change Lifted.compose (boundaryTurn true 1 0) (boundaryTurn false 1 2) = _
    rewrite [leaving_turn]
    exact Lifted.inverse_compose _
  rcases Membership.mem_cons.mp member with rfl | member
  · change Lifted.compose (boundaryTurn true 2 0) (boundaryTurn false 2 2) = _
    rewrite [leaving_turn]
    exact Lifted.inverse_compose _
  rcases Membership.mem_cons.mp member with rfl | member
  · change Lifted.compose (boundaryTurn false 3 0) (boundaryTurn true 2 2) = _
    have same : Source.face (Sewing.following 2) = Source.face 2 := rfl
    have actual := entering_turn 2 same
    change boundaryTurn false 3 0 = _ at actual
    rewrite [actual]
    exact Lifted.inverse_compose _
  rcases Membership.mem_cons.mp member with rfl | member
  · change Lifted.compose (boundaryTurn true 3 0) (boundaryTurn false 3 2) = _
    rewrite [leaving_turn]
    exact Lifted.inverse_compose _
  nomatch member

/-- The actual horizontal fold removes exactly the six same-face pairs and retains both ends of both phase jumps. -/
private theorem horizontal_residual :
    Lifted.compose (Lifted.sum common.positive (fun item => boundaryTurn item.1 item.2 0) Connectors.word)
      (Lifted.sum common.positive (fun item => boundaryTurn item.1 item.2 2) Connectors.word) =
      Lifted.sum common.positive horizontalTurn phaseEnds := by
  have actual := Lifted.sum_sewn_eq common.positive horizontalTurn horizontals phaseEnds sameFacePairs
    horizontal_order same_face_inverse
  have split := Lifted.sum_append common.positive horizontalTurn
    (Connectors.word.map (fun item => (item, false))) (Connectors.word.map (fun item => (item, true)))
  have lower := Lifted.sum_map common.positive horizontalTurn (fun item : Bool × Fin 4 => (item, false))
    Connectors.word
  have upper := Lifted.sum_map common.positive horizontalTurn (fun item : Bool × Fin 4 => (item, true))
    Connectors.word
  exact ((split.trans (congrArg₂ Lifted.compose lower upper)).symm).trans actual

/-- Fold one original boundary selector over the retained native side/corner order. -/
public abbrev nativeFold (edge : Fin 4) := Lifted.sum common.positive
  (fun item => boundaryTurn item.1 item.2 edge) Connectors.word

/-- Fold one original strip boundary selector over its same retained ordered Arc occurrences. -/
public abbrev stripFold (jump : Fin 2) (edge : Fin 4) := Lifted.sum common.positive
  (fun index => Strips.stripTurn jump index edge) (List.ofFn id)

/-- The same eight native filled grids and two actual phase strips retain the exact signed raw-reference residual.

The west and east contributions keep their actual orientations and both
open endpoint connectors. No common face phase, total winding or source
balance is assumed; the six cancelled pairs have full reflected geometry.
-/
public theorem native_filled_residual :
    Lifted.compose (nativeFold 1) (Lifted.compose (stripFold 0 1).inverse (stripFold 1 1)) =
      Lifted.compose (nativeFold 3) (Lifted.compose (stripFold 0 3).inverse (stripFold 1 3)) := by
  let a : Lifted 1 := boundaryTurn true 1 2
  let b : Lifted 1 := boundaryTurn false 2 0
  let c : Lifted 1 := boundaryTurn true 3 2
  let d : Lifted 1 := boundaryTurn false 0 0
  let west : Lifted 1 := Lifted.compose a b
  let east : Lifted 1 := Lifted.compose c d
  let lower : Lifted 1 := nativeFold 0
  let upper : Lifted 1 := nativeFold 2
  let right : Lifted 1 := nativeFold 1
  let raw : Lifted 1 := nativeFold 3
  let wr : Lifted 1 := stripFold 0 1
  let wl : Lifted 1 := stripFold 0 3
  let er : Lifted 1 := stripFold 1 1
  let el : Lifted 1 := stripFold 1 3
  have horizontal : Lifted.compose lower upper = Lifted.compose west east := by
    apply horizontal_residual.trans
    change Lifted.compose a (Lifted.compose b
      (Lifted.compose c (Lifted.compose d (Lifted.zero common.positive)))) = _
    rewrite [Lifted.compose_zero, ← Lifted.compose_assoc a b]
    rfl
  have filled : Lifted.compose right (Lifted.compose west east) = raw := by
    calc
      Lifted.compose right (Lifted.compose west east) = Lifted.compose right (Lifted.compose lower upper) :=
        congrArg (Lifted.compose right) horizontal.symm
      _ = Lifted.compose (Lifted.compose right lower) upper := (Lifted.compose_assoc _ _ _).symm
      _ = Lifted.compose (Lifted.compose lower right) upper :=
        congrArg (fun value => Lifted.compose value upper) (Lifted.compose_comm right lower)
      _ = Lifted.compose lower (Lifted.compose right upper) := Lifted.compose_assoc _ _ _
      _ = raw := filled_turn
  have westActual : Lifted.compose b (Lifted.compose wr a) = wl := Strips.west_oriented
  have westJoined : Lifted.compose west wr = wl := by
    calc
      Lifted.compose west wr = Lifted.compose a (Lifted.compose b wr) := Lifted.compose_assoc _ _ _
      _ = Lifted.compose (Lifted.compose b wr) a := Lifted.compose_comm _ _
      _ = Lifted.compose b (Lifted.compose wr a) := Lifted.compose_assoc _ _ _
      _ = wl := westActual
  have westValue : west = Lifted.compose wl wr.inverse := by
    have actual := congrArg (fun value => Lifted.compose value wr.inverse) westJoined
    rewrite [Lifted.compose_assoc west wr wr.inverse, Lifted.compose_inverse, Lifted.compose_zero] at actual
    exact actual
  have eastActual : Lifted.compose c.inverse (Lifted.compose er d.inverse) = el := Strips.east_oriented
  have eastMoved := congrArg (Lifted.compose c) eastActual
  rewrite [← Lifted.compose_assoc c c.inverse, Lifted.compose_inverse, Lifted.zero_compose] at eastMoved
  have eastJoined : er = Lifted.compose east el := by
    have actual := congrArg (fun value => Lifted.compose value d) eastMoved
    rewrite [Lifted.compose_assoc er d.inverse d, Lifted.inverse_compose, Lifted.compose_zero] at actual
    apply actual.trans
    calc
      Lifted.compose (Lifted.compose c el) d = Lifted.compose c (Lifted.compose el d) :=
        Lifted.compose_assoc _ _ _
      _ = Lifted.compose c (Lifted.compose d el) := congrArg (Lifted.compose c) (Lifted.compose_comm el d)
      _ = Lifted.compose east el := (Lifted.compose_assoc _ _ _).symm
  have eastValue : east = Lifted.compose er el.inverse := by
    have actual := congrArg (fun value => Lifted.compose value el.inverse) eastJoined.symm
    rewrite [Lifted.compose_assoc east el el.inverse, Lifted.compose_inverse, Lifted.compose_zero] at actual
    exact actual
  apply Lifted.compose_right_cancel _ _ (Lifted.compose wl el.inverse)
  calc
    Lifted.compose (Lifted.compose right (Lifted.compose wr.inverse er)) (Lifted.compose wl el.inverse) =
        Lifted.compose right
          (Lifted.compose (Lifted.compose wr.inverse wl) (Lifted.compose er el.inverse)) :=
      (Lifted.compose_assoc _ _ _).trans (congrArg (Lifted.compose right) (Lifted.compose_interchange _ _ _ _))
    _ = Lifted.compose right (Lifted.compose west east) := by
      rewrite [Lifted.compose_comm wr.inverse wl, ← westValue, ← eastValue]
      rfl
    _ = raw := filled
    _ = Lifted.compose raw
        (Lifted.compose (Lifted.compose wl.inverse wl) (Lifted.compose el el.inverse)) := by
      rewrite [Lifted.inverse_compose, Lifted.compose_inverse, Lifted.zero_compose, Lifted.compose_zero]
      rfl
    _ = Lifted.compose (Lifted.compose raw (Lifted.compose wl.inverse el)) (Lifted.compose wl el.inverse) :=
      (congrArg (Lifted.compose raw) (Lifted.compose_interchange _ _ _ _).symm).trans
        (Lifted.compose_assoc _ _ _).symm

/-- The original native side preparation reads its complete actual point with its retained unit denominator. -/
private theorem source_value (side : Fin 4) (time : Rational) :
    Path.value (Source.preparations.get side).edge 1 time = pair ((Source.curves.get side).point time) := by
  have actual := (Source.preparations.get side).value_eq 1 time (Scans.defined side time)
  rewrite [Scans.denominator] at actual
  have norm : (1 : Canonical).normSq = 1 := by decide
  rewrite [norm] at actual
  exact actual.trans (Pair.scale_one _)

/-- The supplied affine corner keeps its exact denominator-one curve index and original point bank. -/
private theorem corner_value (side : Fin 4) (time : Rational) :
    Path.value (Corners.Radial.prepared side).edge 1 time = pair ((Corners.curves.get side).point time) := by
  have denominator := Line.segment_denominator (Corners.Radial.endpoints.get side).1
    (Corners.Radial.endpoints.get side).2 time
  have defined : (Line.segment (Corners.Radial.endpoints.get side).1
      (Corners.Radial.endpoints.get side).2).denominatorAt time ≠ 0 := by
    intro zero
    exact (by decide : (1 : Canonical) ≠ 0) (denominator.symm.trans zero)
  have actual := (Corners.Radial.prepared side).value_eq 1 time defined
  rewrite [denominator] at actual
  have norm : (1 : Canonical).normSq = 1 := by decide
  rewrite [norm] at actual
  apply actual.trans
  apply (Pair.scale_one _).trans
  exact (Corners.preparations.get side).cast_position (Corners.Radial.curve_original side) 1 time

/-- The same original side scan and saved phase-grid right scan retain the identical original unit interval. -/
private theorem source_interval (side : Fin 4) :
    (Scans.scans.get side).interval = ((whole false side).comparisons.get 1).interval :=
  (Scans.scan_interval side).trans (Traces.Sources.interval_original _
    (Strips.native_unit false side 1).1 (Strips.native_unit false side 1).2).symm

/-- The same original corner scan and phase-grid right scan retain the identical original unit interval. -/
private theorem corner_interval (side : Fin 4) :
    (Corners.Radial.scans.get side).interval = ((whole true side).comparisons.get 1).interval :=
  (Corners.Radial.scan_interval side).trans (Traces.Sources.interval_original _
    (Strips.native_unit true side 1).1 (Strips.native_unit true side 1).2).symm

/-- The actual whole right side is the same retained source edge with its genuine varying positive clearing square. -/
private theorem source_right (side : Fin 4) (time : Rational) :
    Path.value ((whole false side).edges 1) 1 time =
      Pair.scale (sideSquare side time) (Path.value (Source.preparations.get side).edge 1 time) := by
  rewrite [source_value]
  exact side_right side time

/-- The actual whole corner right side retains the same complete original prepared affine edge point. -/
private theorem corner_right_original (side : Fin 4) (time : Rational) :
    Path.value ((whole true side).edges 1) 1 time =
      Pair.scale 1 (Path.value (Corners.Radial.prepared side).edge 1 time) := by
  rewrite [corner_value]
  exact (corner_right side time).trans (Pair.scale_one _).symm

/-- Both independent side scans retain full turns, original counts, raw normalization and complete endpoint rays. -/
private theorem source_readings (side : Fin 4) :
    boundaryTurn false side 1 = (Scans.scans.get side).traversal.turn ∧
    ((whole false side).comparisons.get 1).traversal.crossings = (Scans.scans.get side).traversal.crossings ∧
    ((whole false side).edges 1).doubledWinding = (Source.preparations.get side).edge.doubledWinding ∧
    ((whole false side).comparisons.get 1).traversal.initial.direction =
      (Scans.scans.get side).traversal.initial.direction ∧
    ((whole false side).comparisons.get 1).traversal.terminal.direction =
      (Scans.scans.get side).traversal.terminal.direction := by
  let before := Scans.scans.get side
  let after := (whole false side).comparisons.get 1
  have positive := fun (time : Rational) (_inside : before.interval.Contains time) => side_square_positive side time
  have scaled := fun (time : Rational) (_inside : before.interval.Contains time) => source_right side time
  have directions := before.directions_eq_of_positive_scale after (source_interval side) (sideSquare side)
    positive scaled
  exact ⟨before.turn_eq_of_positive_scale after (source_interval side) (sideSquare side) positive scaled,
    before.crossings_eq_of_positive_scale after (source_interval side) (sideSquare side) positive scaled,
    before.raw_eq_of_positive_scale after (source_interval side) (sideSquare side) positive scaled,
    directions.1, directions.2⟩

/-- Both corner scans retain full turns, original counts, raw normalization and complete endpoint rays. -/
private theorem corner_readings (side : Fin 4) :
    boundaryTurn true side 1 = (Corners.Radial.scans.get side).traversal.turn ∧
    ((whole true side).comparisons.get 1).traversal.crossings = (Corners.Radial.scans.get side).traversal.crossings ∧
    ((whole true side).edges 1).doubledWinding = (Corners.Radial.prepared side).edge.doubledWinding ∧
    ((whole true side).comparisons.get 1).traversal.initial.direction =
      (Corners.Radial.scans.get side).traversal.initial.direction ∧
    ((whole true side).comparisons.get 1).traversal.terminal.direction =
      (Corners.Radial.scans.get side).traversal.terminal.direction := by
  let before := Corners.Radial.scans.get side
  let after := (whole true side).comparisons.get 1
  have positive := fun (_time : Rational) (_inside : before.interval.Contains _time) =>
    (by decide : (0 : Rational) < 1)
  have scaled := fun (time : Rational) (_inside : before.interval.Contains time) => corner_right_original side time
  have directions := before.directions_eq_of_positive_scale after (corner_interval side)
    (fun _ => 1) positive scaled
  exact ⟨before.turn_eq_of_positive_scale after (corner_interval side) (fun _ => 1) positive scaled,
    before.crossings_eq_of_positive_scale after (corner_interval side) (fun _ => 1) positive scaled,
    before.raw_eq_of_positive_scale after (corner_interval side) (fun _ => 1) positive scaled,
    directions.1, directions.2⟩

/-- Select the same original native side or corner scan displacement without copying its comparison tuple. -/
@[expose] public def originalTurn (item : Bool × Fin 4) : Lifted 1 :=
  Bool.casesOn item.1 (Scans.scans.get item.2).traversal.turn (Corners.Radial.scans.get item.2).traversal.turn

/-- Full positive-clearing geometry identifies the entire same ordered original native scan fold. -/
public theorem original_eight : nativeFold 1 = Lifted.sum common.positive originalTurn Connectors.word := by
  apply Lifted.sum_congr
  intro item _member
  rcases item with ⟨kind, side⟩
  cases kind
  · exact (source_readings side).1
  · exact (corner_readings side).1

end Jacobian.Boundary.SurfaceReference.NativeFrame.Interpolation

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
