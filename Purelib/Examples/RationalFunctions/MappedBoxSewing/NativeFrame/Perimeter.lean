module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.RadialFaceOne

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersRadialPeriod
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.SidesRadialCore
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.SidesRadialProgramme
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.SidesRadialProgrammeCells
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.SidesRadialPeriod

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.BoundaryWord
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersSeams
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersRadialCore
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersRadialProgramme
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersRadialProgrammeCells

import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.ComponentSources
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Source
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Scans
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Endpoints
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Crossings

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.NormalizedPeriod
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.NormalizedOutput

import Purelib.Data.Int.Arithmetic
import Purelib.Topology.Surface.Triangulation.Boundary.Components
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Arithmetic.Neg
public import Purelib.Geometry.Rational.Polygon.Turning.Realization
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Holonomy
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Angular
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source.Observation
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement.Source
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Data.Rat.Interval.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source
import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Integration.Program.Comparison
public import Purelib.Approximation.Gaussian.Geometric
import Purelib.Polynomial.Bounds.Horner
import Purelib.Integration.Program.Gaussian.Rational.Affine
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
public import Purelib.Data.List.Path
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Surfaces.Triangulation.Face
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Gaussian.Basic
public import Purelib.Approximation.Gaussian.Equivalence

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

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Polygon
open Purelib.Geometry.Rational.Polygon.Turning (Realization)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Geometry.Rational.Polygon.Turning.Realization (Refinement)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Traces.Sources.Chords
open Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement renaming Sources → RefinementSources
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Approximation.Gaussian.Arithmetic
open Jacobian.Boundary.PhysicalSources
open Corners.Radial

/-- The old four bounded occurrences keep their original physical side/corner indices. -/
public abbrev oldItem (entry : Fin 4) := Normalized.Output.occurrence (Radial.FaceOne.rows.get entry)

/-- The same supplied first-face segment retains its original independent initial ray. -/
public abbrev oldBase (entry : Fin 4) := Normalized.Period.initial (oldItem entry)

/-- The same supplied first-face segment retains its original complete scanned lift. -/
public abbrev oldTurn (entry : Fin 4) := Normalized.Period.turns (oldItem entry)

/-- Read the original normalized segment pointer without any source or scanner constructor. -/
private abbrev oldSegment (entry : Fin 4) := Normalized.Period.segment (oldItem entry)

/-- Each missing one-segment geometric wrapper has its same original bounded turn and base index. -/
public abbrev Original (entry : Fin 4) :=
  Realization (by decide : (0 : Rational) < 1) (fun _ : Unit => oldTurn entry) (oldBase entry) [()]

/-- Retain only missing geometric wrappers around the exact four already supplied old Segment payloads. -/
public def oldOriginals : DependentVector Original := .ofFn fun entry =>
  .cons (oldSegment entry) (.nil (oldSegment entry).product)

/-- Read the retained same old one-segment geometric wrapper. -/
public abbrev oldOriginal (entry : Fin 4) := oldOriginals.get entry

/-- The complete new geometric wrapper adopts exactly the original segment and terminal nil. -/
private theorem old_original (entry : Fin 4) : oldOriginal entry =
    @Realization.cons (1 : Rational) Unit (by decide) (fun _ => oldTurn entry) (oldBase entry) () []
      (oldSegment entry) (.nil (oldSegment entry).product) :=
  DependentVector.ofFn_get _ entry

/-- The original one-segment terminal is that same supplied segment's actual product ray. -/
private theorem old_terminal (entry : Fin 4) : (oldOriginal entry).terminal = (oldSegment entry).product :=
  congrArg (fun actual : Original entry => actual.terminal) (old_original entry)

/-- Original retained whole-curve and corner geometry gives the true first native phase. -/
public theorem old_first (entry : Fin 4) : oldBase entry = Radial.FaceOne.firstPhases.get entry :=
  (Radial.FaceOne.source_initial (Radial.FaceOne.rows.get entry)).symm.trans (Radial.FaceOne.first_phase entry)

/-- Original retained source products give the true terminal native or shifted-seam phase. -/
public theorem old_last (entry : Fin 4) : (oldOriginal entry).terminal = Radial.FaceOne.lastPhases.get entry :=
  (old_terminal entry).trans
    ((Radial.FaceOne.source_terminal (Radial.FaceOne.rows.get entry)).symm.trans (Radial.FaceOne.last_phase entry))

/-- The same one-segment geometric chain retains its independently derived original native count. -/
private theorem old_crossings (entry : Fin 4) : (oldOriginal entry).chain.crossings =
    Radial.FaceOne.counts.get entry := by
  have clause {base : Direction (1 : Rational)} {turn : Lifted (1 : Rational)}
      (segment : Turning.Segment base turn) :
      (@Realization.cons (1 : Rational) Unit (by decide) (fun _ => turn) base () []
        segment (.nil segment.product)).chain.crossings = segment.comparison.traversal.crossings := by
    dsimp only [Realization.chain, Turning.Chain.crossings,
      Turning.Segment.compared]
    exact (Int.add_zero _).trans (Comparison.cast_crossings
      segment.comparison segment.edge_eq)
  exact (congrArg (fun original : Original entry => original.chain.crossings) (old_original entry)).trans
    ((clause (oldSegment entry)).trans
      ((Radial.FaceOne.supplied (Radial.FaceOne.rows.get entry)).readings.1.symm.trans
        ((Radial.FaceOne.table_crossings (Radial.FaceOne.rows.get entry)).symm.trans
          (Radial.FaceOne.native_crossings entry))))

/-- Compute only the missing displayed point spines of these four same original segment wrappers once. -/
@[expose] public def oldPoints : VectorData (List Canonical) 4 := vectorOfFn fun entry => (oldOriginal entry).points

/-- Each displayed point spine belongs to the same retained original geometric wrapper. -/
public theorem old_points (entry : Fin 4) : oldPoints.get entry = (oldOriginal entry).points :=
  vectorOfFn_apply _ entry

/-- Retain each same original forward refinement at the true native endpoint phases. -/
@[expose] public def oldPaths : DependentVector fun entry : Fin 4 => Refinement (by decide : (0 : Rational) < 1)
    (Radial.FaceOne.firstPhases.get entry) (Radial.FaceOne.lastPhases.get entry) (oldPoints.get entry) :=
  .ofFn fun entry => (Refinement.forward (oldOriginal entry) (oldPoints.get entry) (old_points entry)).cast
    (old_first entry) (old_last entry)

/-- Endpoint transport retains the same independently scanned geometric integer at every old occurrence. -/
private theorem old_path_crossings (entry : Fin 4) : (oldPaths.get entry).crossings =
    Radial.FaceOne.counts.get entry := by
  have same : oldPaths.get entry =
      (Refinement.forward (oldOriginal entry) (oldPoints.get entry) (old_points entry)).cast
        (old_first entry) (old_last entry) := DependentVector.ofFn_get _ entry
  have actual := congrArg (fun path : Refinement (by decide : (0 : Rational) < 1)
    (Radial.FaceOne.firstPhases.get entry) (Radial.FaceOne.lastPhases.get entry) (oldPoints.get entry) =>
      path.crossings) same
  exact actual.trans ((Refinement.crossings_cast
    (old_first entry) (old_last entry)
    (Refinement.forward (oldOriginal entry) (oldPoints.get entry) (old_points entry))).trans (old_crossings entry))

attribute [local irreducible] Sides.Radial.Programme.Cells.inputs Corners.Radial.Period.inputs

/-- The existing side cache tree retains each actual original one-segment geometric parent. -/
public abbrev SideOriginal (entry : Fin 2) := Realization (by decide : (0 : Rational) < 1)
  (fun _ : Unit => (Sides.Radial.scans.get entry).traversal.turn)
    (Sides.Radial.scans.get entry).traversal.initial.direction [()]

/-- Read that same complete retained side realization pointer from its existing source/observation tuple. -/
public abbrev sideOriginal (entry : Fin 2) : SideOriginal entry :=
  (Sides.Radial.Programme.Cells.inputs.get entry).1

/-- Compute only the missing displayed side point spines from their same retained original realizations. -/
@[expose] public def sidePoints : VectorData (List Canonical) 2 := vectorOfFn fun entry => (sideOriginal entry).points

/-- Every displayed side spine belongs to the exact original cached geometric parent. -/
public theorem side_points (entry : Fin 2) : sidePoints.get entry = (sideOriginal entry).points :=
  vectorOfFn_apply _ entry

/-- Original cached side terminal transport keeps its true independent native endpoint sample. -/
public theorem side_last (entry : Fin 2) : (sideOriginal entry).terminal =
    (Scans.scans.get (Sides.Radial.shifted.get entry)).traversal.terminal.direction :=
  (congrArg (fun original : SideOriginal entry => original.terminal)
    (Sides.Radial.Programme.Cells.input_original entry)).trans (Sides.Radial.Period.terminal_phase entry)

/-- Retain only missing geometric forward envelopes at the actual same native side endpoints. -/
@[expose] public def sidePaths : DependentVector fun entry : Fin 2 => Refinement (by decide : (0 : Rational) < 1)
    (Scans.scans.get (Sides.Radial.shifted.get entry)).traversal.initial.direction
    (Scans.scans.get (Sides.Radial.shifted.get entry)).traversal.terminal.direction (sidePoints.get entry) :=
  .ofFn fun entry => (Refinement.forward (sideOriginal entry) (sidePoints.get entry) (side_points entry)).cast
    (Sides.Radial.Period.first_phase entry) (side_last entry)

/-- The same retained source tuple and original independent side scanner derive the geometric wrapper's count. -/
private theorem side_original_crossings (entry : Fin 2) : (sideOriginal entry).chain.crossings =
    (Scans.scans.get (Sides.Radial.shifted.get entry)).traversal.crossings :=
  (congrArg (fun original : SideOriginal entry => original.chain.crossings)
    (Sides.Radial.Programme.Cells.input_original entry)).trans (Sides.Radial.Period.original_crossings entry)

/-- Exact endpoint casting preserves every complete independently scanned side integer. -/
private theorem side_path_crossings (entry : Fin 2) : (sidePaths.get entry).crossings =
    (Scans.scans.get (Sides.Radial.shifted.get entry)).traversal.crossings := by
  have same : sidePaths.get entry =
      (Refinement.forward (sideOriginal entry) (sidePoints.get entry) (side_points entry)).cast
        (Sides.Radial.Period.first_phase entry) (side_last entry) := DependentVector.ofFn_get _ entry
  have actual := congrArg (fun path : Refinement (by decide : (0 : Rational) < 1)
    (Scans.scans.get (Sides.Radial.shifted.get entry)).traversal.initial.direction
    (Scans.scans.get (Sides.Radial.shifted.get entry)).traversal.terminal.direction (sidePoints.get entry) =>
      path.crossings) same
  exact actual.trans ((Refinement.crossings_cast (Sides.Radial.Period.first_phase entry) (side_last entry)
    (Refinement.forward (sideOriginal entry) (sidePoints.get entry) (side_points entry))).trans
      (side_original_crossings entry))

/-- The existing corner cache tree retains its exact original turn and source-ray indices. -/
public abbrev CornerOriginal (entry : Fin 2) := Realization (by decide : (0 : Rational) < 1)
  (fun _ : Unit => Corners.Radial.turn (Programme.shifted.get entry))
    (Corners.Radial.initial (Programme.shifted.get entry)) [()]

/-- Read the complete original corner realization from its retained path/source/observation tuple. -/
public abbrev cornerOriginal (entry : Fin 2) : CornerOriginal entry :=
  (Corners.Radial.Period.inputs.get entry).1

/-- Compute only the missing displayed corner spines from the same retained original geometric parents. -/
@[expose]
public def cornerPoints : VectorData (List Canonical) 2 := vectorOfFn fun entry => (cornerOriginal entry).points

/-- Every displayed corner spine retains its exact original cached realization. -/
public theorem corner_points (entry : Fin 2) : cornerPoints.get entry = (cornerOriginal entry).points :=
  vectorOfFn_apply _ entry

/-- The actual corner terminal phases retain the next native side and original east-forward seam input. -/
@[expose] public def cornerLastPhases : VectorData (Direction (1 : Rational)) 2 :=
  .cons (Scans.scans.get 3).traversal.initial.direction (.cons BoundaryWord.middle .nil)

/-- Genuine whole corner geometry and actual cached products derive both terminal endpoint phases. -/
public theorem corner_last (entry : Fin 2) : (cornerOriginal entry).terminal = cornerLastPhases.get entry := by
  apply (congrArg (fun original : CornerOriginal entry => original.terminal)
    (Corners.Radial.Period.input_original entry)).trans
  apply (Corners.Radial.Period.terminal_phase entry).trans
  have cases : ∀ selected : Fin 2, selected = 0 ∨ selected = 1 := by decide
  rcases cases entry with rfl | rfl
  · exact Corners.Radial.Period.second_last
  · exact Corners.Radial.Period.third_last

/-- Retain the same two original forward corner parents at their genuinely derived native endpoint phases. -/
@[expose] public def cornerPaths : DependentVector fun entry : Fin 2 => Refinement (by decide : (0 : Rational) < 1)
    (Scans.scans.get (Programme.shifted.get entry)).traversal.terminal.direction
    (cornerLastPhases.get entry) (cornerPoints.get entry) :=
  .ofFn fun entry => (Refinement.forward (cornerOriginal entry) (cornerPoints.get entry) (corner_points entry)).cast
    (Corners.Radial.Period.first_phase (Programme.shifted.get entry)) (corner_last entry)

/-- Original retained corner parents and their own independent raw scans derive the exact geometric integer. -/
private theorem corner_original_crossings (entry : Fin 2) : (cornerOriginal entry).chain.crossings =
    (Corners.Radial.scans.get (Programme.shifted.get entry)).traversal.crossings :=
  (congrArg (fun original : CornerOriginal entry => original.chain.crossings)
    (Corners.Radial.Period.input_original entry)).trans (Corners.Radial.Period.original_crossings entry)

/-- Exact endpoint transport preserves both actual independent raw corner integers. -/
private theorem corner_path_crossings (entry : Fin 2) : (cornerPaths.get entry).crossings =
    (Corners.Radial.scans.get (Programme.shifted.get entry)).traversal.crossings := by
  have same : cornerPaths.get entry =
      (Refinement.forward (cornerOriginal entry) (cornerPoints.get entry) (corner_points entry)).cast
        (Corners.Radial.Period.first_phase (Programme.shifted.get entry))
          (corner_last entry) := DependentVector.ofFn_get _ entry
  have actual := congrArg (fun path : Refinement (by decide : (0 : Rational) < 1)
    (Scans.scans.get (Programme.shifted.get entry)).traversal.terminal.direction
    (cornerLastPhases.get entry) (cornerPoints.get entry) => path.crossings) same
  exact actual.trans ((Refinement.crossings_cast
    (Corners.Radial.Period.first_phase (Programme.shifted.get entry)) (corner_last entry)
    (Refinement.forward (cornerOriginal entry) (cornerPoints.get entry) (corner_points entry))).trans
      (corner_original_crossings entry))

/-- The west-shifted reverse occurrence retains its exact original path and true next native phase. -/
@[expose] public def westPath : Refinement (by decide : (0 : Rational) < 1) Corners.Seams.forward.terminal
    (Scans.scans.get 2).traversal.initial.direction Corners.Seams.backwards.targets :=
  Corners.Seams.reversePath.cast rfl Corners.Seams.native_phase

/-- The east-forward occurrence retains its exact original path and genuine side-zero terminal phase. -/
@[expose] public def eastPath : Refinement (by decide : (0 : Rational) < 1) BoundaryWord.middle
    (Scans.scans.get 0).traversal.initial.direction BoundaryWord.forwardPoints :=
  BoundaryWord.forwardPath.cast rfl Corners.Seams.east_terminal

/-- The same actual shifted reverse source path retains its independent original integer. -/
private theorem west_crossings : westPath.crossings = Corners.Seams.reversePath.crossings :=
  Refinement.crossings_cast rfl Corners.Seams.native_phase Corners.Seams.reversePath

/-- The original east-forward source path retains its complete independent original scanner integer. -/
private theorem east_crossings : eastPath.crossings = BoundaryWord.forward.chain.crossings :=
  Refinement.crossings_cast rfl Corners.Seams.east_terminal BoundaryWord.forwardPath

/-- The actual shifted reverse path retains the full negative displacement of the same original seam arc. -/
public theorem west_turn : westPath.turn =
    (BoundaryWord.arcs.forward.get BoundaryWord.seamCell).displacement.inverse :=
  (Refinement.turn_cast rfl Corners.Seams.native_phase Corners.Seams.reversePath).trans Corners.Seams.reverse_turn

/-- The actual east-forward path retains the same original seam arc's independently realized full displacement. -/
public theorem east_turn : eastPath.turn =
    (BoundaryWord.arcs.forward.get BoundaryWord.seamCell).displacement :=
  (Refinement.turn_cast rfl Corners.Seams.east_terminal BoundaryWord.forwardPath).trans
    ((BoundaryWord.arcs.forward.get BoundaryWord.seamCell).realize_turn BoundaryWord.middle)

/-- Both actual seam occurrences read the original component's signed arc displacement.

The paths have different physical input rays and retain those complete
endpoints. This is a lifted displacement equality; it asserts no equality
of their separately retained source folds or isolated raw counts.
-/
private theorem seam_turns : Lifted.compose westPath.turn eastPath.turn =
    BoundaryWord.component.2.1.displacement BoundaryWord.arcs := by
  apply Eq.trans (b := Lifted.compose
    (BoundaryWord.arcs.forward.get BoundaryWord.seamCell).displacement.inverse
    (BoundaryWord.arcs.forward.get BoundaryWord.seamCell).displacement)
  · exact congrArg₂ Lifted.compose west_turn east_turn
  · exact BoundaryWord.component_displacement.symm

/-- The complete native boundary phase inventory retains both original face changes and the actual closure ray. -/
@[expose] public def phases : VectorData (Direction (1 : Rational)) 11 :=
  .cons (Scans.scans.get 0).traversal.initial.direction
    (.cons (Scans.scans.get 0).traversal.terminal.direction
      (.cons (Scans.scans.get 1).traversal.initial.direction
        (.cons (Scans.scans.get 1).traversal.terminal.direction
          (.cons Corners.Seams.forward.terminal
            (.cons (Scans.scans.get 2).traversal.initial.direction
              (.cons (Scans.scans.get 2).traversal.terminal.direction
                (.cons (Scans.scans.get 3).traversal.initial.direction
                  (.cons (Scans.scans.get 3).traversal.terminal.direction
                    (.cons BoundaryWord.middle
                      (.cons (Scans.scans.get 0).traversal.initial.direction .nil))))))))))

/-- The actual ten independent signed counts retain every physical and shifted seam occurrence in traversal order. -/
@[expose] public def counts : VectorData Int 10 :=
  .cons (Radial.FaceOne.counts.get 0) (.cons (Radial.FaceOne.counts.get 1)
    (.cons (Radial.FaceOne.counts.get 2) (.cons (Radial.FaceOne.counts.get 3)
      (.cons Corners.Seams.reversePath.crossings
        (.cons (Scans.scans.get 2).traversal.crossings
          (.cons (Corners.Radial.scans.get 2).traversal.crossings
            (.cons (Scans.scans.get 3).traversal.crossings
              (.cons (Corners.Radial.scans.get 3).traversal.crossings
                (.cons BoundaryWord.forward.chain.crossings .nil)))))))))

/-- The exact original coordinate step family retains each bounded source and target phase index. -/
@[expose] public def Geometry (entry : Fin 10) := Refinement.Step (positive := (by decide : (0 : Rational) < 1))
  (fun vertex : Fin 11 => phases.get vertex) entry.castSucc entry.succ

/-- The same first-face occurrence keeps its original bounded position in the complete native word. -/
@[expose] public def oldSlot (entry : Fin 4) : Fin 10 := ⟨entry.val, by have bound := entry.isLt; omega0⟩

/-- Read only the two true second-face side positions in the original complete occurrence order. -/
@[expose] public def sideSlots : VectorData (Fin 10) 2 := .cons 5 (.cons 7 .nil)

/-- Read only the two true second-face corner positions in the same original complete occurrence order. -/
@[expose] public def cornerSlots : VectorData (Fin 10) 2 := .cons 6 (.cons 8 .nil)

/-- The old first native phase retains the same exact whole-word source index. -/
public theorem old_first_index (entry : Fin 4) : Radial.FaceOne.firstPhases.get entry =
    phases.get (oldSlot entry).castSucc := by
  have cases : ∀ selected : Fin 4, selected = 0 ∨ selected = 1 ∨ selected = 2 ∨ selected = 3 := by decide
  rcases cases entry with rfl | rfl | rfl | rfl <;> rfl

/-- The old terminal native phase retains the same exact whole-word target index. -/
public theorem old_last_index (entry : Fin 4) : Radial.FaceOne.lastPhases.get entry =
    phases.get (oldSlot entry).succ := by
  have cases : ∀ selected : Fin 4, selected = 0 ∨ selected = 1 ∨ selected = 2 ∨ selected = 3 := by decide
  rcases cases entry with rfl | rfl | rfl | rfl <;>
    dsimp only [Radial.FaceOne.lastPhases, phases, oldSlot, Purelib.Data.Vector.get, Fin.succ, Fin.castSucc]

/-- Each old occurrence is a typed view of the exact retained geometric path and point spine. -/
@[expose] public def oldGeometry (entry : Fin 4) : Geometry (oldSlot entry) :=
  ⟨oldPoints.get entry, (oldPaths.get entry).cast (old_first_index entry) (old_last_index entry)⟩

/-- Both actual side source phases retain their original complete-word positions. -/
public theorem side_first_index (entry : Fin 2) :
    (Scans.scans.get (Sides.Radial.shifted.get entry)).traversal.initial.direction =
      phases.get (sideSlots.get entry).castSucc := by
  have cases : ∀ selected : Fin 2, selected = 0 ∨ selected = 1 := by decide
  rcases cases entry with rfl | rfl <;> rfl

/-- Both actual side terminal phases retain their original complete-word positions. -/
public theorem side_last_index (entry : Fin 2) :
    (Scans.scans.get (Sides.Radial.shifted.get entry)).traversal.terminal.direction =
      phases.get (sideSlots.get entry).succ := by
  have cases : ∀ selected : Fin 2, selected = 0 ∨ selected = 1 := by decide
  rcases cases entry with rfl | rfl <;> rfl

/-- Each same retained side parent is adopted at its exact original whole-word phase indices. -/
@[expose] public def sideGeometry (entry : Fin 2) : Geometry (sideSlots.get entry) :=
  ⟨sidePoints.get entry, (sidePaths.get entry).cast (side_first_index entry) (side_last_index entry)⟩

/-- Both actual corner source phases retain their original complete-word positions. -/
public theorem corner_first_index (entry : Fin 2) :
    (Scans.scans.get (Programme.shifted.get entry)).traversal.terminal.direction =
      phases.get (cornerSlots.get entry).castSucc := by
  have cases : ∀ selected : Fin 2, selected = 0 ∨ selected = 1 := by decide
  rcases cases entry with rfl | rfl <;> rfl

/-- Both actual corner terminal phases retain their original complete-word positions. -/
public theorem corner_last_index (entry : Fin 2) : cornerLastPhases.get entry =
    phases.get (cornerSlots.get entry).succ := by
  have cases : ∀ selected : Fin 2, selected = 0 ∨ selected = 1 := by decide
  rcases cases entry with rfl | rfl <;>
    dsimp only [cornerLastPhases, phases, cornerSlots, Purelib.Data.Vector.get, Fin.succ, Fin.castSucc]

/-- Each same retained corner parent is adopted at its exact original whole-word phase indices. -/
@[expose] public def cornerGeometry (entry : Fin 2) : Geometry (cornerSlots.get entry) :=
  ⟨cornerPoints.get entry, (cornerPaths.get entry).cast (corner_first_index entry) (corner_last_index entry)⟩

/-- The actual shifted west reverse remains the same original geometric step and point payload. -/
@[expose] public def westGeometry : Geometry 4 := ⟨Corners.Seams.backwards.targets, westPath⟩

/-- The actual east forward remains the same original geometric step and point payload. -/
@[expose] public def eastGeometry : Geometry 9 := ⟨BoundaryWord.forwardPoints, eastPath⟩

/-- Original coordinate step tuples retain each existing geometric parent and its exact displayed point spine. -/
@[expose] public def geometries : DependentVector Geometry :=
  .cons (oldGeometry 0) (.cons (oldGeometry 1) (.cons (oldGeometry 2) (.cons (oldGeometry 3)
    (.cons westGeometry (.cons (sideGeometry 0) (.cons (cornerGeometry 0)
      (.cons (sideGeometry 1) (.cons (cornerGeometry 1) (.cons eastGeometry .nil)))))))))

/-- The first-face raw integer cache keeps its same complete-word bounded slot. -/
private theorem counts_old (entry : Fin 4) : counts.get (oldSlot entry) = Radial.FaceOne.counts.get entry := by
  have cases : ∀ selected : Fin 4, selected = 0 ∨ selected = 1 ∨ selected = 2 ∨ selected = 3 := by decide
  rcases cases entry with rfl | rfl | rfl | rfl <;> rfl

/-- Both independent second-face side integer caches keep their same bounded slots. -/
private theorem counts_side (entry : Fin 2) : counts.get (sideSlots.get entry) =
    (Scans.scans.get (Sides.Radial.shifted.get entry)).traversal.crossings := by
  have cases : ∀ selected : Fin 2, selected = 0 ∨ selected = 1 := by decide
  rcases cases entry with rfl | rfl <;> rfl

/-- Both independent second-face corner integer caches keep their same bounded slots. -/
private theorem counts_corner (entry : Fin 2) : counts.get (cornerSlots.get entry) =
    (Corners.Radial.scans.get (Programme.shifted.get entry)).traversal.crossings := by
  have cases : ∀ selected : Fin 2, selected = 0 ∨ selected = 1 := by decide
  rcases cases entry with rfl | rfl <;> rfl

/-- Exact whole-word endpoint transport retains each old path's complete independent signed scan count. -/
private theorem old_geometry_crossings (entry : Fin 4) : (oldGeometry entry).2.crossings =
    counts.get (oldSlot entry) :=
  (Refinement.crossings_cast (old_first_index entry) (old_last_index entry) (oldPaths.get entry)).trans
    ((old_path_crossings entry).trans (counts_old entry).symm)

/-- Exact whole-word endpoint transport retains each actual side's complete independent scan count. -/
private theorem side_geometry_crossings (entry : Fin 2) : (sideGeometry entry).2.crossings =
    counts.get (sideSlots.get entry) :=
  (Refinement.crossings_cast (side_first_index entry) (side_last_index entry) (sidePaths.get entry)).trans
    ((side_path_crossings entry).trans (counts_side entry).symm)

/-- Exact whole-word endpoint transport retains each actual corner's complete independent scan count. -/
private theorem corner_geometry_crossings (entry : Fin 2) : (cornerGeometry entry).2.crossings =
    counts.get (cornerSlots.get entry) := by
  dsimp only [cornerGeometry]
  exact (Refinement.crossings_cast (corner_first_index entry) (corner_last_index entry) (cornerPaths.get entry)).trans
    ((corner_path_crossings entry).trans (counts_corner entry).symm)

/-- Every retained geometric occurrence reads exactly its same independently scanned signed inventory entry. -/
private theorem geometry_crossings (entry : Fin 10) : (geometries.get entry).2.crossings = counts.get entry := by
  have cases : ∀ selected : Fin 10, selected = 0 ∨ selected = 1 ∨ selected = 2 ∨ selected = 3 ∨
      selected = 4 ∨ selected = 5 ∨ selected = 6 ∨ selected = 7 ∨ selected = 8 ∨ selected = 9 := by decide
  rcases cases entry with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact old_geometry_crossings 0
  · exact old_geometry_crossings 1
  · exact old_geometry_crossings 2
  · exact old_geometry_crossings 3
  · exact west_crossings
  · exact side_geometry_crossings 0
  · exact corner_geometry_crossings 0
  · exact side_geometry_crossings 1
  · exact corner_geometry_crossings 1
  · exact east_crossings

/-- The actual ordered boundary vertices retain their bounded source positions once. -/
@[expose] public def vertices : List (Fin 11) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

/-- The true original occurrence order advances through each retained adjacent position exactly once. -/
public theorem ordered : ((0 : Fin 11) :: vertices).IsChain
    (fun first last => first.val + 1 = last.val) := by decide

/-- Read an existing bounded predecessor occurrence from an actual target position. -/
@[expose] public def previous (target : Fin 11) : Fin 10 := ⟨target.val - 1, by have bound := target.isLt; omega0⟩

/-- Genuine adjacent positions identify both indices of that same bounded original occurrence. -/
public theorem previous_endpoints (first last : Fin 11) (same : first.val + 1 = last.val) :
    (previous last).castSucc = first ∧ (previous last).succ = last := by
  constructor
  · apply Fin.ext
    change last.val - 1 = first.val
    omega0
  · apply Fin.ext
    change last.val - 1 + 1 = last.val
    omega0

/-- Adopt each same original coordinate step through only its genuine bounded endpoint-index equalities. -/
@[expose] public def geometryStep (first last : Fin 11) (same : first.val + 1 = last.val) :
    Refinement.Step (positive := (by decide : (0 : Rational) < 1)) (fun vertex : Fin 11 => phases.get vertex)
      first last :=
  let actual := geometries.get (previous last)
  let endpoints := previous_endpoints first last same
  ⟨actual.1, actual.2.cast (congrArg (fun vertex => phases.get vertex) endpoints.1)
    (congrArg (fun vertex => phases.get vertex) endpoints.2)⟩

/-- Endpoint-index adoption preserves that same original geometric occurrence's complete signed raw count. -/
private theorem geometry_step_crossings (first last : Fin 11) (same : first.val + 1 = last.val) :
    (geometryStep first last same).2.crossings = counts.get (previous last) := by
  dsimp only [geometryStep]
  apply (Refinement.crossings_cast
    (congrArg (fun vertex => phases.get vertex) (previous_endpoints first last same).1)
    (congrArg (fun vertex => phases.get vertex) (previous_endpoints first last same).2)
    (geometries.get (previous last)).2).trans
  exact geometry_crossings (previous last)

/-- One original dependent coordinate path adopts the same ten step caches through their true ordered incidences. -/
@[expose] public def geometryPath : Purelib.Data.List.Path
    (Refinement.Step (positive := (by decide : (0 : Rational) < 1)) (fun vertex : Fin 11 => phases.get vertex))
    (fun _ => True) (0 : Fin 11) vertices :=
  Purelib.Data.List.Path.ofChain geometryStep 0 vertices ordered True.intro

/-- The adopted path's signed scan readings follow exactly those same bounded target occurrences. -/
private theorem geometry_path_crossings : geometryPath.readSteps (fun step => step.2.crossings) =
    vertices.map (fun target => counts.get (previous target)) :=
  Purelib.Data.List.Path.ofChain_readSteps geometryStep (fun step => step.2.crossings)
    (fun target => counts.get (previous target)) geometry_step_crossings 0 vertices ordered True.intro

/-- Joining the actual coordinate step path retains all ten original geometric parents and both boundary phases. -/
@[expose] public def whole := Refinement.chain (positive := (by decide : (0 : Rational) < 1))
  (fun vertex : Fin 11 => phases.get vertex) geometryPath

/-- The whole actual boundary coordinate path has genuinely equal initial and terminal rays. -/
public theorem closed : phases.get geometryPath.terminal = phases.get 0 := by
  have terminal := Purelib.Data.List.Path.terminal_eq_getLastD geometryPath
  have readback : vertices.getLastD (0 : Fin 11) = 10 := rfl
  exact (congrArg (fun vertex => phases.get vertex) (terminal.trans readback)).trans rfl

/-- The whole retained native coordinate path reads exactly its independently scanned ordered count sum. -/
public theorem whole_crossings : whole.2.crossings =
    (vertices.map (fun target => counts.get (previous target))).foldr Int.add 0 :=
  (Refinement.chain_crossings (positive := (by decide : (0 : Rational) < 1))
    (fun vertex : Fin 11 => phases.get vertex) geometryPath).trans
      (congrArg (fun readings : List Int => readings.foldr Int.add 0) geometry_path_crossings)

/-- Both endpoint banks retain every complete native and shifted-seam observation in actual traversal order. -/
private def anchors : VectorData CoherentNamed 11 :=
  .cons (Endpoints.initials.get 0).fold.1 (.cons (Endpoints.terminals.get 0).fold.1
    (.cons (Endpoints.initials.get 1).fold.1 (.cons (Endpoints.terminals.get 1).fold.1
      (.cons Corners.Seams.firstAnchor.fold.1 (.cons (Endpoints.initials.get 2).fold.1
        (.cons (Endpoints.terminals.get 2).fold.1 (.cons (Endpoints.initials.get 3).fold.1
          (.cons (Endpoints.terminals.get 3).fold.1 (.cons BoundaryWord.middleAnchor.fold.1
            (.cons (Endpoints.initials.get 0).fold.1 .nil))))))))))

/-- Each old complete first observation keeps its same original whole-word anchor. -/
private theorem old_first_fold (entry : Fin 4) : (Radial.FaceOne.firsts.get entry).fold.1 =
    anchors.get (oldSlot entry).castSucc := by
  have cases : ∀ selected : Fin 4, selected = 0 ∨ selected = 1 ∨ selected = 2 ∨ selected = 3 := by decide
  rcases cases entry with rfl | rfl | rfl | rfl <;>
    dsimp only [Radial.FaceOne.firsts, DependentVector.get, anchors, oldSlot,
      Purelib.Data.Vector.get, Fin.castSucc] <;>
    exact congrArg Prod.fst (Endpoint.Observation.cast_fold _ _)

/-- Each old complete terminal observation keeps the true next native or west-seam anchor. -/
private theorem old_last_fold (entry : Fin 4) : (Radial.FaceOne.lasts.get entry).fold.1 =
    anchors.get (oldSlot entry).succ := by
  have cases : ∀ selected : Fin 4, selected = 0 ∨ selected = 1 ∨ selected = 2 ∨ selected = 3 := by decide
  rcases cases entry with rfl | rfl | rfl | rfl <;>
    dsimp only [Radial.FaceOne.lasts, DependentVector.get, anchors, oldSlot,
      Purelib.Data.Vector.get, Fin.succ] <;>
    exact congrArg Prod.fst (Endpoint.Observation.cast_fold _ _)

/-- Retain the exact already materialized eastern original source tree as the reader input type. -/
@[expose] public def EastInput := RefinementSources.Original false BoundaryWord.forward

/-- The eastern reader retains the same saved complete output, both anchors and its original independent count. -/
@[expose] public def EastReading := Endpoint.Reading BoundaryWord.forwardOriginal.folds.1
  BoundaryWord.middleAnchor.fold.1 BoundaryWord.loopAnchor.fold.1 Anchors.canonicalFolds.1
    BoundaryWord.forward.chain.crossings

/-- Cache only the missing forward controller beside its original source owner and complete saved fold pair. -/
@[expose] public def eastInput : EastInput × (CoherentNamed × GeometricApproximation) ×
    EastReading :=
  let actual : EastInput := BoundaryWord.forwardOriginal
  let compared : EastReading := actual.reading Anchors.canonical Anchors.canonicalFolds
    Anchors.canonicalOutput_original rfl Anchors.canonicalHeads Anchors.canonicalHead_original
      BoundaryWord.middleAnchor BoundaryWord.loopAnchor
  (actual, actual.folds, compared)

/-- Both genuine casts of the original loop endpoint preserve its entire initial saved fold. -/
private theorem east_last_fold : BoundaryWord.loopAnchor.fold.1 = (Endpoints.initials.get 0).fold.1 :=
  congrArg Prod.fst ((((Endpoints.initials.get 0).cast BoundaryWord.initial_phase.symm).cast_fold
    BoundaryWord.terminal.symm).trans ((Endpoints.initials.get 0).cast_fold BoundaryWord.initial_phase.symm))

/-- The saved ten whole outputs retain the exact original physical programmes and both distinct seam occurrences. -/
private def outputs : VectorData CoherentNamed 10 :=
  .cons (Radial.FaceOne.physicalOutputs.get 0) (.cons (Radial.FaceOne.physicalOutputs.get 1)
    (.cons (Radial.FaceOne.physicalOutputs.get 2) (.cons (Radial.FaceOne.physicalOutputs.get 3)
      (.cons Corners.Seams.observed.output (.cons (Sides.Radial.Programme.originalObservation 0).output
        (.cons (Programme.originalObservation 0).output
          (.cons (Sides.Radial.Programme.originalObservation 1).output
            (.cons (Programme.originalObservation 1).output
              (.cons BoundaryWord.forwardOriginal.folds.1 .nil)))))))))

/-- A single occurrence reader retains the original whole head, both exact complete anchors and signed raw count. -/
private def Reader (entry : Fin 10) := Endpoint.Reading (outputs.get entry)
  (anchors.get entry.castSucc) (anchors.get entry.succ) Anchors.canonicalFolds.1 (counts.get entry)

/-- Each saved first-face output retains its exact original whole-word position. -/
private theorem output_old (entry : Fin 4) : outputs.get (oldSlot entry) =
    Radial.FaceOne.physicalOutputs.get entry := by
  have cases : ∀ selected : Fin 4, selected = 0 ∨ selected = 1 ∨ selected = 2 ∨ selected = 3 := by decide
  rcases cases entry with rfl | rfl | rfl | rfl <;>
    dsimp only [outputs, oldSlot, Purelib.Data.Vector.get]

/-- Erased endpoint transport reuses each saved first-face physical controller without rebuilding its sources. -/
private def oldReading (entry : Fin 4) : Reader (oldSlot entry) := by
  have actual := Radial.FaceOne.source_reading entry
  have first := old_first_fold entry
  have last := old_last_fold entry
  have result := Eq.ndrec (motive := fun first : CoherentNamed => Endpoint.Reading
    (Radial.FaceOne.physicalOutputs.get entry) first (Radial.FaceOne.lasts.get entry).fold.1
      Anchors.canonicalFolds.1 (Radial.FaceOne.counts.get entry)) actual first
  have result := Eq.ndrec (motive := fun last : CoherentNamed => Endpoint.Reading
    (Radial.FaceOne.physicalOutputs.get entry) (anchors.get (oldSlot entry).castSucc) last
      Anchors.canonicalFolds.1 (Radial.FaceOne.counts.get entry)) result last
  have result := Eq.ndrec (motive := fun output : CoherentNamed => Endpoint.Reading output
    (anchors.get (oldSlot entry).castSucc) (anchors.get (oldSlot entry).succ)
      Anchors.canonicalFolds.1 (Radial.FaceOne.counts.get entry)) result (output_old entry).symm
  exact Eq.ndrec (motive := fun count : Int => Endpoint.Reading (outputs.get (oldSlot entry))
    (anchors.get (oldSlot entry).castSucc) (anchors.get (oldSlot entry).succ)
      Anchors.canonicalFolds.1 count) result (counts_old entry).symm

/-- Both completed side first observations retain their same original bounded whole-word anchors. -/
private theorem side_first_fold (entry : Fin 2) : (Sides.Radial.Period.firsts.get entry).fold.1 =
    anchors.get (sideSlots.get entry).castSucc := by
  apply (congrArg Prod.fst (Sides.Radial.Period.first_fold entry)).trans
  have cases : ∀ selected : Fin 2, selected = 0 ∨ selected = 1 := by decide
  rcases cases entry with rfl | rfl <;> rfl

/-- Both completed side terminal observations keep the true next whole-word anchors. -/
private theorem side_last_fold (entry : Fin 2) : (Sides.Radial.Period.lasts.get entry).fold.1 =
    anchors.get (sideSlots.get entry).succ := by
  apply (congrArg Prod.fst (Sides.Radial.Period.last_fold entry)).trans
  have cases : ∀ selected : Fin 2, selected = 0 ∨ selected = 1 := by decide
  rcases cases entry with rfl | rfl <;> rfl

/-- The saved side programme outputs retain their original whole-word positions. -/
private theorem output_side (entry : Fin 2) : outputs.get (sideSlots.get entry) =
    (Sides.Radial.Programme.originalObservation entry).output := by
  have cases : ∀ selected : Fin 2, selected = 0 ∨ selected = 1 := by decide
  rcases cases entry with rfl | rfl <;>
    dsimp only [outputs, sideSlots, Purelib.Data.Vector.get]

/-- Erased scalar transport adopts both completed physical-side controllers at their actual whole-word anchors. -/
private def sideReading (entry : Fin 2) : Reader (sideSlots.get entry) := by
  have result := Eq.ndrec (motive := fun first : CoherentNamed => Endpoint.Reading
    (Sides.Radial.Programme.originalObservation entry).output first (Sides.Radial.Period.lasts.get entry).fold.1
      Anchors.canonicalFolds.1 (Scans.scans.get (Sides.Radial.shifted.get entry)).traversal.crossings)
    (Sides.Radial.Period.source_reading entry) (side_first_fold entry)
  have result := Eq.ndrec (motive := fun last : CoherentNamed => Endpoint.Reading
    (Sides.Radial.Programme.originalObservation entry).output (anchors.get (sideSlots.get entry).castSucc) last
      Anchors.canonicalFolds.1 (Scans.scans.get (Sides.Radial.shifted.get entry)).traversal.crossings)
    result (side_last_fold entry)
  have result := Eq.ndrec (motive := fun output : CoherentNamed => Endpoint.Reading output
    (anchors.get (sideSlots.get entry).castSucc) (anchors.get (sideSlots.get entry).succ)
      Anchors.canonicalFolds.1 (Scans.scans.get (Sides.Radial.shifted.get entry)).traversal.crossings)
    result (output_side entry).symm
  exact Eq.ndrec (motive := fun count : Int => Endpoint.Reading (outputs.get (sideSlots.get entry))
    (anchors.get (sideSlots.get entry).castSucc) (anchors.get (sideSlots.get entry).succ)
      Anchors.canonicalFolds.1 count) result (counts_side entry).symm

/-- Both shifted corner input observations retain the preceding original native terminal anchors. -/
private theorem corner_first_fold (entry : Fin 2) :
    (Corners.Radial.Period.firsts.get (Programme.shifted.get entry)).fold.1 =
      anchors.get (cornerSlots.get entry).castSucc := by
  apply (congrArg Prod.fst (Corners.Radial.Period.first_fold (Programme.shifted.get entry))).trans
  have cases : ∀ selected : Fin 2, selected = 0 ∨ selected = 1 := by decide
  rcases cases entry with rfl | rfl <;> rfl

/-- The shifted corner outputs meet the actual next native side and eastern source anchor without Prefix replay. -/
private theorem corner_last_fold (entry : Fin 2) : (Corners.Radial.Period.lasts.get entry).fold.1 =
    anchors.get (cornerSlots.get entry).succ := by
  have cases : ∀ selected : Fin 2, selected = 0 ∨ selected = 1 := by decide
  rcases cases entry with rfl | rfl
  · dsimp only [Corners.Radial.Period.lasts, DependentVector.get, Corners.Radial.Period.secondAnchor,
      anchors, cornerSlots, Purelib.Data.Vector.get, Fin.succ]
    exact congrArg Prod.fst (Endpoint.Observation.cast_fold _ _)
  · dsimp only [Corners.Radial.Period.lasts, DependentVector.get, Corners.Radial.Period.thirdAnchor,
      anchors, cornerSlots, Purelib.Data.Vector.get, Fin.succ]
    exact congrArg Prod.fst (Endpoint.Observation.cast_fold _ _)

/-- The shifted corner programme heads retain their same original complete-word positions. -/
private theorem output_corner (entry : Fin 2) : outputs.get (cornerSlots.get entry) =
    (Programme.originalObservation entry).output := by
  have cases : ∀ selected : Fin 2, selected = 0 ∨ selected = 1 := by decide
  rcases cases entry with rfl | rfl <;>
    dsimp only [outputs, cornerSlots, Purelib.Data.Vector.get]

/-- Both complete physical-corner controllers are reused at their genuine adjacent whole-word anchors. -/
private def cornerReading (entry : Fin 2) : Reader (cornerSlots.get entry) := by
  have result := Eq.ndrec (motive := fun first : CoherentNamed => Endpoint.Reading
    (Programme.originalObservation entry).output first (Corners.Radial.Period.lasts.get entry).fold.1
      Anchors.canonicalFolds.1
        (Corners.Radial.scans.get (Programme.shifted.get entry)).traversal.crossings)
    (Corners.Radial.Period.source_reading entry) (corner_first_fold entry)
  have result := Eq.ndrec (motive := fun last : CoherentNamed => Endpoint.Reading
    (Programme.originalObservation entry).output (anchors.get (cornerSlots.get entry).castSucc) last
      Anchors.canonicalFolds.1
        (Corners.Radial.scans.get (Programme.shifted.get entry)).traversal.crossings)
    result (corner_last_fold entry)
  have result := Eq.ndrec (motive := fun output : CoherentNamed => Endpoint.Reading output
    (anchors.get (cornerSlots.get entry).castSucc) (anchors.get (cornerSlots.get entry).succ)
      Anchors.canonicalFolds.1
        (Corners.Radial.scans.get (Programme.shifted.get entry)).traversal.crossings)
    result (output_corner entry).symm
  exact Eq.ndrec (motive := fun count : Int => Endpoint.Reading (outputs.get (cornerSlots.get entry))
    (anchors.get (cornerSlots.get entry).castSucc) (anchors.get (cornerSlots.get entry).succ)
      Anchors.canonicalFolds.1 count) result (counts_corner entry).symm

/-- The genuine western reversed source retains its own output, shifted input and actual next native anchor. -/
private def westReading : Reader 4 :=
  Corners.Seams.observed.reading_ofFolds Corners.Seams.observed.output Corners.Seams.firstAnchor.fold.1
    (Endpoints.initials.get 2).fold.1 Corners.Seams.reversePath.crossings rfl rfl
      (congrArg Prod.fst Corners.Seams.middle_fold) rfl

/-- The genuine eastern forward source adopts its completed controller and exact original side-zero endpoint. -/
private def eastReading : Reader 9 := by
  dsimp only [Reader, outputs, anchors, counts, Purelib.Data.Vector.get, Fin.castSucc, Fin.succ]
  exact Eq.ndrec (motive := fun last : CoherentNamed => Endpoint.Reading BoundaryWord.forwardOriginal.folds.1
    BoundaryWord.middleAnchor.fold.1 last Anchors.canonicalFolds.1 BoundaryWord.forward.chain.crossings)
    eastInput.2.2 east_last_fold

/-- Cache each genuine completed controller beside its same retained source output, before any requested stage. -/
private def readers : DependentVector fun entry : Fin 10 => CoherentNamed × Reader entry :=
  .cons ⟨outputs.get 0, oldReading 0⟩ (.cons ⟨outputs.get 1, oldReading 1⟩
    (.cons ⟨outputs.get 2, oldReading 2⟩ (.cons ⟨outputs.get 3, oldReading 3⟩
      (.cons ⟨outputs.get 4, westReading⟩ (.cons ⟨outputs.get 5, sideReading 0⟩
        (.cons ⟨outputs.get 6, cornerReading 0⟩ (.cons ⟨outputs.get 7, sideReading 1⟩
          (.cons ⟨outputs.get 8, cornerReading 1⟩ (.cons ⟨outputs.get 9, eastReading⟩ .nil)))))))))

/-- Read only the saved source head at the same actual target occurrence of the original successor chain. -/
private def sourceOutput {first last : Fin 11} (_ : PLift (first.val + 1 = last.val)) : CoherentNamed :=
  outputs.get (previous last)

/-- Read that same occurrence's original complete independent scanner count. -/
private def sourceCount {first last : Fin 11} (_ : PLift (first.val + 1 = last.val)) : Int :=
  counts.get (previous last)

/-- Genuine adjacent indices transport each same cached source controller through its actual two complete anchors. -/
private def sourceReading {first last : Fin 11} (step : PLift (first.val + 1 = last.val)) :
    Endpoint.Reading (sourceOutput step) (anchors.get first) (anchors.get last) Anchors.canonicalFolds.1
      (sourceCount step) := by
  let entry := previous last
  let endpoints := previous_endpoints first last step.down
  have actual : Reader entry := (readers.get entry).2
  have atFirst := Eq.ndrec (motive := fun first : CoherentNamed => Endpoint.Reading
    (outputs.get entry) first (anchors.get entry.succ) Anchors.canonicalFolds.1 (counts.get entry))
      actual (congrArg (fun vertex => anchors.get vertex) endpoints.1)
  exact Eq.ndrec (motive := fun last : CoherentNamed => Endpoint.Reading (outputs.get entry)
    (anchors.get first) last Anchors.canonicalFolds.1 (counts.get entry)) atFirst
      (congrArg (fun vertex => anchors.get vertex) endpoints.2)

/-- The source view adopts the same original bounded successor chain as the independently scanned geometric view. -/
private def sourcePath : Purelib.Data.List.Path
    (fun first last : Fin 11 => PLift (first.val + 1 = last.val)) (fun _ => True) (0 : Fin 11) vertices :=
  Purelib.Data.List.Path.ofChain (fun _ _ same => PLift.up same) 0 vertices ordered True.intro

/-- Every selected source count follows exactly its same geometric target occurrence, with repetitions retained. -/
private theorem source_path_counts : sourcePath.readSteps sourceCount =
    vertices.map (fun target => counts.get (previous target)) :=
  Purelib.Data.List.Path.ofChain_readSteps (fun _ _ same => PLift.up same) sourceCount
    (fun target => counts.get (previous target)) (fun _ _ _ => rfl) 0 vertices ordered True.intro

/-- The two original path views derive one identical signed count from their same actual occurrence inventory. -/
private theorem source_count_geometry : (sourcePath.readSteps sourceCount).foldr Int.add 0 = whole.2.crossings :=
  (congrArg (fun actual : List Int => actual.foldr Int.add 0) source_path_counts).trans whole_crossings.symm

/-- The source terminal meets the exact same original initial observation through the genuine closed chain. -/
private theorem source_closed : anchors.get sourcePath.terminal = anchors.get 0 := by
  have terminal := Purelib.Data.List.Path.terminal_eq_getLastD sourcePath
  have endpoint : vertices.getLastD (0 : Fin 11) = 10 := rfl
  apply (congrArg (fun vertex => anchors.get vertex) (terminal.trans endpoint)).trans
  dsimp only [anchors, Purelib.Data.Vector.get]

/-- Retain the complete ordered ten-head source word once, without rebuilding any programme or inner fold. -/
public def heads : List CoherentNamed := sourcePath.readSteps sourceOutput

/-- Compute only the missing complete whole fold of these same ten retained source heads. -/
@[expose] public def output : CoherentNamed := Sum.sumList heads

/-- The completed native word reading retains the same closed anchor and full independently derived geometric count. -/
private def WholeReading := Endpoint.Reading output (anchors.get 0) (anchors.get 0)
  Anchors.canonicalFolds.1 whole.2.crossings

/-- Adopt the saved whole head through the original shared path fold and retain the finished controller beside it. -/
private def completed : CoherentNamed × WholeReading :=
  let actual := Endpoint.Reading.path_ofObservations (fun vertex => anchors.get vertex) Anchors.canonicalFolds.1
    sourceOutput sourceCount sourceReading sourcePath output rfl
  let atLast := Eq.ndrec (motive := fun last : CoherentNamed => Endpoint.Reading output (anchors.get 0) last
    Anchors.canonicalFolds.1 ((sourcePath.readSteps sourceCount).foldr Int.add 0)) actual source_closed
  let atCount : WholeReading := Eq.ndrec (motive := fun count : Int => Endpoint.Reading output (anchors.get 0)
    (anchors.get 0) Anchors.canonicalFolds.1 count) atLast source_count_geometry
  (output, atCount)

/-- The same closed native source word has its complete computed coefficient of the original retained period.

Both source and geometric views keep every signed occurrence and the actual
face changes. Cancellation uses one shared complete endpoint observation;
the independent count is neither replaced by zero nor identified with Euler.
-/
public def source_period : NamedEquivalent output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (whole.2.crossings : Canonical))
      Anchors.canonicalFolds.1).name := by
  let multiple := CoherentNamed.mul (CoherentNamed.Coherence.exact (whole.2.crossings : Canonical))
    Anchors.canonicalFolds.1
  have residual := Congruence.coherentAdd_respects
    (CoherentNamed.add (anchors.get 0) (CoherentNamed.neg (anchors.get 0))) (CoherentNamed.Coherence.exact 0)
    multiple multiple (Neg.coherentAdd_neg_right (anchors.get 0)) (NamedEquivalent.refl multiple.name)
  exact completed.2.trans (residual.trans (Add.coherentAdd_zero_left multiple))

end Jacobian.Boundary.SurfaceReference.NativeFrame.Perimeter

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
