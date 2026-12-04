module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.InterpolationStrips
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.InterpolationFilling
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.InterpolationStripsPhaseReadings

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.RadialFaceOne
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Perimeter

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersRadialPeriod
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.SidesRadialCore
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.SidesRadialPeriod

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersRadialCore
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersRadialProgramme

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Source
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Scans

import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Affine
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Side
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Normalized

import Purelib.Geometry.Rational.Polygon.Turning.Realization
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Data.List.Permutation
import Purelib.RationalFunctions.Curve.Turning.Scale
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Data.Rat.Interval.Basic
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Data.List.Path
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence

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
namespace Jacobian.Boundary.SurfaceReference.NativeFrame.Perimeter

open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Polygon.Turning (Realization)
open Purelib.Geometry.Rational.Polygon.Turning.Realization (Refinement)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Jacobian.Boundary.PhysicalSources
open Traces.Sources.Chords.Anchors
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Traces.Sources.Chords
open Corners.Radial

/-- Whole positive position transport retains the first-face side's full original lifted displacement. -/
private theorem old_side_turn (entry : Fin 2) :
    (Scans.scans.get (Radial.FaceOne.sides.get entry)).traversal.turn =
      (Normalized.sides.get (Radial.FaceOne.sides.get entry)).traversal.turn :=
  (Source.preparations.get (Radial.FaceOne.sides.get entry)).turn_eq_of_position_scale
    (Normalized.sides.get (Radial.FaceOne.sides.get entry)) (Scans.scans.get (Radial.FaceOne.sides.get entry))
    (Radial.FaceOne.side_interval entry) (fun _ => 1)
    (fun time _ => Scans.defined (Radial.FaceOne.sides.get entry) time)
    (fun _ _ => by decide) (fun time _ => Radial.FaceOne.side_position entry time)

/-- Each original first-face segment keeps the same actual independent native scan turn. -/
private theorem old_native_turn (entry : Fin 4) :
    oldTurn entry = Interpolation.originalTurn (oldItem entry) := by
  have cases : ∀ selected : Fin 4, selected = 0 ∨ selected = 1 ∨ selected = 2 ∨ selected = 3 := by decide
  rcases cases entry with rfl | rfl | rfl | rfl
  · exact (old_side_turn 0).symm
  · exact ((Normalized.corners.get 0).cast_turn
      (Corners.Radial.old_edge 0 (.inl rfl)).symm).symm
  · exact (old_side_turn 1).symm
  · exact ((Normalized.corners.get 1).cast_turn
      (Corners.Radial.old_edge 1 (.inr rfl)).symm).symm

/-- The same retained first-face forward envelope preserves its complete original scan displacement. -/
private theorem old_path_turn (entry : Fin 4) :
    (oldPaths.get entry).turn = Interpolation.originalTurn (oldItem entry) := by
  have same : oldPaths.get entry =
      (Refinement.forward (oldOriginal entry) (oldPoints.get entry) (old_points entry)).cast
        (old_first entry) (old_last entry) := DependentVector.ofFn_get _ entry
  have actual := congrArg (fun path : Refinement (by decide : (0 : Rational) < 1)
    (Radial.FaceOne.firstPhases.get entry) (Radial.FaceOne.lastPhases.get entry) (oldPoints.get entry) => path.turn)
      same
  apply actual.trans
  apply (Refinement.turn_cast (old_first entry) (old_last entry)
    (Refinement.forward (oldOriginal entry) (oldPoints.get entry) (old_points entry))).trans
  apply (oldOriginal entry).chain_turn.trans
  exact (Lifted.sum_singleton common.positive (fun _ : Unit => oldTurn entry) ()).trans (old_native_turn entry)

/-- Both saved second-face side envelopes retain the exact same original independent native turns. -/
private theorem side_path_turn (entry : Fin 2) : (sidePaths.get entry).turn =
    (Scans.scans.get (Sides.Radial.shifted.get entry)).traversal.turn := by
  have same : sidePaths.get entry =
      (Refinement.forward (sideOriginal entry) (sidePoints.get entry) (side_points entry)).cast
        (Sides.Radial.Period.first_phase entry) (side_last entry) := DependentVector.ofFn_get _ entry
  have actual := congrArg (fun path : Refinement (by decide : (0 : Rational) < 1)
    (Scans.scans.get (Sides.Radial.shifted.get entry)).traversal.initial.direction
    (Scans.scans.get (Sides.Radial.shifted.get entry)).traversal.terminal.direction (sidePoints.get entry) =>
      path.turn) same
  apply actual.trans
  apply (Refinement.turn_cast (Sides.Radial.Period.first_phase entry) (side_last entry)
    (Refinement.forward (sideOriginal entry) (sidePoints.get entry) (side_points entry))).trans
  apply (sideOriginal entry).chain_turn.trans
  apply (Lifted.sum_singleton common.positive
    (fun _ : Unit => (Sides.Radial.scans.get entry).traversal.turn) ()).trans
  exact congrArg (fun comparison : Path.Winding.Comparison (Sides.Radial.prepared entry).edge 1 =>
    comparison.traversal.turn) (Sides.Radial.Period.scan_original entry)

/-- Both saved second-face corner envelopes preserve their same full original independent corner turns. -/
private theorem corner_path_turn (entry : Fin 2) : (cornerPaths.get entry).turn =
    (Corners.Radial.scans.get (Programme.shifted.get entry)).traversal.turn := by
  have same : cornerPaths.get entry =
      (Refinement.forward (cornerOriginal entry) (cornerPoints.get entry) (corner_points entry)).cast
        (Corners.Radial.Period.first_phase (Programme.shifted.get entry)) (corner_last entry) :=
    DependentVector.ofFn_get _ entry
  have actual := congrArg (fun path : Refinement (by decide : (0 : Rational) < 1)
    (Scans.scans.get (Programme.shifted.get entry)).traversal.terminal.direction
    (cornerLastPhases.get entry) (cornerPoints.get entry) => path.turn) same
  apply actual.trans
  apply (Refinement.turn_cast (Corners.Radial.Period.first_phase (Programme.shifted.get entry))
    (corner_last entry)
    (Refinement.forward (cornerOriginal entry) (cornerPoints.get entry) (corner_points entry))).trans
  apply (cornerOriginal entry).chain_turn.trans
  exact (Lifted.sum_singleton common.positive
    (fun _ : Unit => Corners.Radial.turn (Programme.shifted.get entry)) ()).trans
      (Corners.Radial.turn_original _)

/-- Every old coordinate step retains that same full first-face native turn through its actual endpoint casts. -/
private theorem old_geometry_turn (entry : Fin 4) :
    (oldGeometry entry).2.turn = Interpolation.originalTurn (oldItem entry) :=
  (Refinement.turn_cast (old_first_index entry) (old_last_index entry) (oldPaths.get entry)).trans (old_path_turn entry)

/-- Both genuine side steps retain the same independent native turns through only their actual endpoint casts. -/
private theorem side_geometry_turn (entry : Fin 2) : (sideGeometry entry).2.turn =
    (Scans.scans.get (Sides.Radial.shifted.get entry)).traversal.turn :=
  (Refinement.turn_cast (side_first_index entry) (side_last_index entry) (sidePaths.get entry)).trans
      (side_path_turn entry)

/-- Both genuine corner steps retain their own independent turns through only the actual endpoint casts. -/
private theorem corner_geometry_turn (entry : Fin 2) : (cornerGeometry entry).2.turn =
    (Corners.Radial.scans.get (Programme.shifted.get entry)).traversal.turn := by
  dsimp only [cornerGeometry]
  exact (Refinement.turn_cast (corner_first_index entry) (corner_last_index entry) (cornerPaths.get entry)).trans
    (corner_path_turn entry)

/-- Read each original full native scan or signed shifted seam turn at its same actual ten-word position. -/
private def scanTurn : Fin 10 → Lifted 1 :=
  Fin.cases (Interpolation.originalTurn (false, 0)) (fun rest =>
  Fin.cases (Interpolation.originalTurn (true, 0)) (fun rest =>
  Fin.cases (Interpolation.originalTurn (false, 1)) (fun rest =>
  Fin.cases (Interpolation.originalTurn (true, 1)) (fun rest =>
  Fin.cases Interpolation.Strips.phaseTurn.inverse (fun rest =>
  Fin.cases (Interpolation.originalTurn (false, 2)) (fun rest =>
  Fin.cases (Interpolation.originalTurn (true, 2)) (fun rest =>
  Fin.cases (Interpolation.originalTurn (false, 3)) (fun rest =>
  Fin.cases (Interpolation.originalTurn (true, 3)) (fun rest =>
  Fin.cases Interpolation.Strips.phaseTurn (fun empty => Fin.elim0 empty) rest) rest) rest) rest) rest)
    rest) rest) rest) rest)

/-- Every retained original geometric step reads its same full native or genuinely reversed seam turn. -/
private theorem geometry_turn (entry : Fin 10) : (geometries.get entry).2.turn = scanTurn entry := by
  have cases : ∀ selected : Fin 10, selected = 0 ∨ selected = 1 ∨ selected = 2 ∨ selected = 3 ∨
      selected = 4 ∨ selected = 5 ∨ selected = 6 ∨ selected = 7 ∨ selected = 8 ∨ selected = 9 := by decide
  rcases cases entry with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact old_geometry_turn 0
  · exact old_geometry_turn 1
  · exact old_geometry_turn 2
  · exact old_geometry_turn 3
  · exact west_turn
  · exact side_geometry_turn 0
  · exact corner_geometry_turn 0
  · exact side_geometry_turn 1
  · exact corner_geometry_turn 1
  · exact east_turn

/-- The same bounded adjacent-index adoption preserves every original complete step displacement. -/
private theorem geometry_step_turn (first last : Fin 11) (same : first.val + 1 = last.val) :
    (geometryStep first last same).2.turn = scanTurn (previous last) := by
  dsimp only [geometryStep]
  apply (Refinement.turn_cast
    (congrArg (fun vertex => phases.get vertex) (previous_endpoints first last same).1)
    (congrArg (fun vertex => phases.get vertex) (previous_endpoints first last same).2)
    (geometries.get (previous last)).2).trans
  exact geometry_turn (previous last)

/-- The original shared successor chain reads the full same ten-turn inventory in its actual order. -/
private theorem geometry_path_turns : geometryPath.readSteps (fun step => step.2.turn) =
    vertices.map (fun target => scanTurn (previous target)) :=
  Purelib.Data.List.Path.ofChain_readSteps geometryStep (fun step => step.2.turn)
    (fun target => scanTurn (previous target)) geometry_step_turn 0 vertices ordered True.intro

/-- The saved original whole refinement retains the complete ordered fold of its same ten scanned displacements. -/
private theorem whole_turn_table : whole.2.turn = Lifted.sum common.positive scanTurn (List.ofFn id) := by
  have actual := Refinement.chain_turn (positive := common.positive)
    (fun vertex : Fin 11 => phases.get vertex) geometryPath
  have rows : vertices.map (fun target => scanTurn (previous target)) = List.ofFn scanTurn := rfl
  have read := (congrArg (Lifted.sum common.positive id) geometry_path_turns).trans
    (congrArg (Lifted.sum common.positive id) rows)
  have mapRow := OfFn.Basic.map_ofFn (function := fun index : Fin 10 => index) (transform := scanTurn)
  have folded := (congrArg (Lifted.sum common.positive id) mapRow).symm.trans
    (Lifted.sum_map common.positive id scanTurn (List.ofFn id))
  exact actual.trans (read.trans folded)

/-- The same sixteen physical endpoints and two signed original Arc paths give the complete native ten-word lift.

The explicit permutation only moves the existing west occurrence past the
second-face block. Its genuine reversal and the east forward Arc retain
their original full displacement; isolated crossing carry corrections are
not removed or identified by this lifted equality.
-/
private theorem whole_native_turn : whole.2.turn =
    Lifted.sum common.positive Interpolation.originalTurn Connectors.word := by
  have ordering : List.Perm (List.ofFn (fun index : Fin 10 => index))
      ([0, 1, 2, 3, 5, 6, 7, 8] ++ [4, 9]) := by
    change List.Perm [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [0, 1, 2, 3, 5, 6, 7, 8, 4, 9]
    exact .cons 0 (.cons 1 (.cons 2 (.cons 3 (Permutation.move_head (4 : Fin 10) [5, 6, 7, 8] [9]))))
  have actual := Lifted.sum_permutation common.positive scanTurn ordering
  rewrite [Lifted.sum_append] at actual
  have retained : Lifted.sum common.positive scanTurn [0, 1, 2, 3, 5, 6, 7, 8] =
      Lifted.sum common.positive Interpolation.originalTurn Connectors.word := rfl
  have seams : Lifted.sum common.positive scanTurn [4, 9] = Lifted.zero common.positive := by
    change Lifted.compose Interpolation.Strips.phaseTurn.inverse
      (Lifted.compose Interpolation.Strips.phaseTurn (Lifted.zero common.positive)) = _
    rewrite [Lifted.compose_zero]
    exact Lifted.inverse_compose _
  exact whole_turn_table.trans (actual.trans
    ((congrArg₂ Lifted.compose retained seams).trans (Lifted.compose_zero common.positive _)))

/-- Cache only the three missing full raw-reference folds on their same native and signed-strip scanner banks. -/
@[expose] public def rawTurns : Lifted 1 × Lifted 1 × Lifted 1 :=
  (Interpolation.nativeFold 3, Interpolation.stripFold 0 3, Interpolation.stripFold 1 3)

/-- Retain the exact signed oriented-strip residual from those three same original full raw turn folds once. -/
@[expose]
public def rawResidual : Lifted 1 := Lifted.compose rawTurns.1 (Lifted.compose rawTurns.2.1.inverse rawTurns.2.2)

/-- The actual native ten-occurrence refinement retains the full oriented raw-eight minus west plus east residual. -/
public theorem whole_residual : whole.2.turn = rawResidual :=
  whole_native_turn.trans Interpolation.original_eight_residual

/-- Genuine geometric closure identifies the same independently scanned native whole integer with its full lift. -/
public theorem whole_integer_turn : whole.2.turn = Lifted.integerTurns common.positive whole.2.crossings := by
  have actual := whole.2.branch_eq
  change Lifted.compose (Lifted.positiveTurn common.positive (phases.get 0)) whole.2.turn =
    Lifted.compose (Lifted.positiveTurn common.positive (phases.get geometryPath.terminal))
      (Lifted.integerTurns common.positive whole.2.crossings) at actual
  rewrite [closed] at actual
  exact Lifted.compose_left_cancel _ _ _ actual

/-- The original independently scanned ten-word integer is exactly the winding of its retained full raw correction. -/
public theorem charge_residual : whole.2.crossings = rawResidual.winding :=
  congrArg Lifted.winding (whole_integer_turn.symm.trans whole_residual)

/-- The same original complete native source reading retains the full developed raw correction and original period.

Only the derived integer readback transports the saved completed source
controller. All ten programme heads, complete endpoint observations,
physical/radial sources and both original count inventories stay retained.
-/
private def source_residual : NamedEquivalent output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (rawResidual.winding : Canonical))
      Anchors.canonicalFolds.1).name :=
  Eq.ndrec (motive := fun count : Int => NamedEquivalent output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) Anchors.canonicalFolds.1).name)
      source_period charge_residual

end Jacobian.Boundary.SurfaceReference.NativeFrame.Perimeter

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
