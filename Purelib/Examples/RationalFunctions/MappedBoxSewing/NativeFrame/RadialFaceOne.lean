module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersRadialPeriod

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.BoundaryWord
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersCore
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersSeams
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersRadialCore
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersRadialWhole

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Source
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Scans
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Endpoints
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Crossings

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Affine
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Side
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Normalized
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.NormalizedPeriod
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.NormalizedOutput
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Relative
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeCornersOutput

import Purelib.Approximation.Gaussian.Coherent.Additive
public import Purelib.Geometry.Rational.Polygon.Turning.Realization
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Angular
import Purelib.Topology.Surface.Triangulation.Quadrilateral
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source.Observation
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.RationalFunctions.Curve.Turning.Scale
public import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Data.Rat.Interval.Basic
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Program.Word
import Purelib.Topology.Chain.PathBoundary
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source
import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Polynomial.Bounds.Horner
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
public import Purelib.Algebra.Quadratic.Pair.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
import Purelib.Integration.Program.Gaussian.Cached.Basic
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
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor Differential)
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Polygon.Turning (Segment Realization)
open Purelib.Geometry.Rational.Polygon.Turning.Realization (Sources)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Polygon.Turning (Segment Realization Chain)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Traces.Sources.Chords
namespace Jacobian.Boundary.SurfaceReference.NativeFrame.Radial.FaceOne

open Purelib.Topology.Chain
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rational.Polygon
open Line.Radial

open Jacobian.Boundary.PhysicalSources

attribute [local irreducible] Normalized.Period.observation

/-- Read the complete already retained physical eight-row observation without any factory. -/
public abbrev observed := Normalized.Period.observation

/-- The four unchanged first-face rows retain their actual original bounded positions in the physical word. -/
@[expose] public def rows : VectorData (Fin Connectors.word.length) 4 :=
  .cons ⟨0, by decide⟩ (.cons ⟨1, by decide⟩ (.cons ⟨2, by decide⟩ (.cons ⟨3, by decide⟩ .nil)))

/-- The same supplied original source tuple remains the execution parent at every bounded word occurrence. -/
public abbrev supplied (row : Fin Connectors.word.length) := Normalized.Period.supplied
  (Normalized.Output.occurrence row)

/-- Genuine curve/preparation cache adoption preserves the exact original source reader's complete edge. -/
private theorem source_edge (row : Fin Connectors.word.length) :
    (Sources.prepared Normalized.Period.original Normalized.Period.sourceSpine row).edge =
      (supplied row).prepared.edge := by
  have curve := Sources.ofSegments_curve (by decide) Normalized.Period.turns Normalized.Period.initial
    Normalized.Period.segment Normalized.Period.supplied Connectors.word Normalized.Period.path row
  have retained := Sources.ofSegments_prepared (by decide) Normalized.Period.turns Normalized.Period.initial
    Normalized.Period.segment Normalized.Period.supplied Connectors.word Normalized.Period.path row
  let original := Sources.prepared Normalized.Period.original Normalized.Period.sourceSpine row
  have same : original.cast curve = (supplied row).prepared :=
    eq_of_heq ((original.cast_original curve).trans retained)
  exact (original.cast_edge curve).symm.trans (congrArg CurvePrepared.edge same)

/-- The complete original comparison readback retains that same independently computed source integer. -/
private theorem source_crossings (row : Fin Connectors.word.length) :
    (Sources.comparison Normalized.Period.original Normalized.Period.sourceSpine row).traversal.crossings =
      (supplied row).comparison.traversal.crossings := by
  let original := Sources.comparison Normalized.Period.original Normalized.Period.sourceSpine row
  have retained := Sources.ofSegments_comparison (by decide) Normalized.Period.turns Normalized.Period.initial
    Normalized.Period.segment Normalized.Period.supplied Connectors.word Normalized.Period.path row
  have same : original.cast (source_edge row) = (supplied row).comparison :=
    eq_of_heq ((original.cast_original (source_edge row)).trans retained)
  exact (original.cast_crossings (source_edge row)).symm.trans
    (congrArg (fun comparison : Comparison (supplied row).prepared.edge 1 => comparison.traversal.crossings) same)

/-- Read the full independent original raw integer at each genuine physical side/corner occurrence. -/
private def rawCrossings (item : Bool × Fin 4) : Int :=
  Bool.casesOn item.1 (Normalized.sides.get item.2).traversal.crossings
    (Normalized.corners.get item.2).traversal.crossings

/-- Genuine normalization identifies each same supplied source scanner with its actual original raw comparison. -/
private theorem supplied_crossings (item : Bool × Fin 4) :
    (Normalized.Period.supplied item).comparison.traversal.crossings = rawCrossings item := by
  rcases item with ⟨kind, side⟩
  cases kind
  · exact Segment.Sources.crossings_eq (Normalized.sides.get side) (Normalized.sideSegments.get side)
      (Normalized.sideSources.get side)
  · exact Segment.Sources.crossings_eq (Normalized.corners.get side) (Normalized.cornerSegments.get side)
      (Normalized.cornerSources.get side)

/-- Retain only the original first-face side indices, without copying either complete independent scanner. -/
@[expose] public def sides : VectorData (Fin 4) 2 := .cons 0 (.cons 1 .nil)

/-- The actual whole native coordinate curve equals the original cleared affine side value with positive factor one. -/
public theorem side_position (entry : Fin 2) (time : Rational) :
    (Source.preparations.get (sides.get entry)).position 1 time =
      Pair.scale 1 (Path.value (Side.edge (sides.get entry)) 1 time) := by
  change (⟨((Source.curves.get (sides.get entry)).point time).re,
    ((Source.curves.get (sides.get entry)).point time).im⟩ : Pair Rational 1) = _
  rewrite [Endpoints.point_value, Side.edge_value, Normalized.side_points]
  have cases : ∀ selected : Fin 2, selected = 0 ∨ selected = 1 := by decide
  rcases cases entry with rfl | rfl
  all_goals apply Pair.ext
  all_goals dsimp only [sides, VectorData.get, Pair.scale]
  all_goals ring1

/-- Both independently retained native and physical scans have exactly the same original unit interval. -/
public theorem side_interval (entry : Fin 2) : (Normalized.sides.get (sides.get entry)).interval =
    (Scans.scans.get (sides.get entry)).interval :=
  (Normalized.side_interval (sides.get entry)).trans (Scans.scan_interval (sides.get entry)).symm

/-- Whole positive position transport identifies both actual independent endpoint sample directions. -/
public theorem side_directions (entry : Fin 2) :
    (Scans.scans.get (sides.get entry)).traversal.initial.direction =
      (Normalized.sides.get (sides.get entry)).traversal.initial.direction ∧
    (Scans.scans.get (sides.get entry)).traversal.terminal.direction =
      (Normalized.sides.get (sides.get entry)).traversal.terminal.direction :=
  (Source.preparations.get (sides.get entry)).directions_eq_of_position_scale
    (Normalized.sides.get (sides.get entry)) (Scans.scans.get (sides.get entry)) (side_interval entry)
    (fun _ => 1) (fun time _ => Scans.defined (sides.get entry) time)
    (fun _ _ => by decide) (fun time _ => side_position entry time)

/-- The same whole-curve relation derives equality of both original independent signed crossing inventories. -/
public theorem side_crossings (entry : Fin 2) : (Scans.scans.get (sides.get entry)).traversal.crossings =
    (Normalized.sides.get (sides.get entry)).traversal.crossings :=
  (Source.preparations.get (sides.get entry)).crossings_eq_of_position_scale
    (Normalized.sides.get (sides.get entry)) (Scans.scans.get (sides.get entry)) (side_interval entry)
    (fun _ => 1) (fun time _ => Scans.defined (sides.get entry) time)
    (fun _ _ => by decide) (fun time _ => side_position entry time)

/-- Positive whole-curve transport retains the complete original raw-four normalization and cut convention. -/
private theorem side_raw (entry : Fin 2) : (Source.preparations.get (sides.get entry)).edge.doubledWinding =
    (Side.edge (sides.get entry)).doubledWinding :=
  (Source.preparations.get (sides.get entry)).raw_eq_of_position_scale
    (Normalized.sides.get (sides.get entry)) (Scans.scans.get (sides.get entry)) (side_interval entry)
    (fun _ => 1) (fun time _ => Scans.defined (sides.get entry) time)
    (fun _ _ => by decide) (fun time _ => side_position entry time)

/-- The selected retained table entry has the same complete original independent crossing cache. -/
public theorem table_crossings (row : Fin Connectors.word.length) :
    (observed.chords.comparisons.get row).traversal.crossings =
      (supplied row).comparison.traversal.crossings :=
  (observed.comparison_readings row).1.trans (source_crossings row)

/-- Read the same original source initial phase at the bounded retained occurrence. -/
public abbrev initial (row : Fin Connectors.word.length) :=
  Sources.initial Normalized.Period.original Normalized.Period.sourceSpine row

/-- Read the same original source terminal phase at the bounded retained occurrence. -/
public abbrev terminal (row : Fin Connectors.word.length) :=
  Sources.terminal Normalized.Period.original Normalized.Period.sourceSpine row

/-- The exact original singleton word uses the same retained radial cell occurrences. -/
private theorem row_cells (row : Fin Connectors.word.length) : Normalized.Output.cellRows row =
    Primitive.wordCells observed.chords.partitions [row] := by
  have expanded := Primitive.wordCells_eq observed.chords.partitions [row]
  change Primitive.wordCells observed.chords.partitions [row] =
    (List.ofFn fun cell : Fin (observed.chords.partitions.get row).count =>
      (⟨row, cell⟩ : Normalized.Output.Cell)) ++ [] at expanded
  exact (Normalized.Output.cellRow_original row).trans
    ((List.append_nil _).symm.trans expanded.symm)

/-- This same singleton occurrence reads its own actual independent table scanner count. -/
private theorem row_crossings (row : Fin Connectors.word.length) :
    Primitive.wordCrossings observed.chords.comparisons [row] =
      (observed.chords.comparisons.get row).traversal.crossings := by
  have expanded := Primitive.wordCrossings_eq observed.chords.comparisons [row]
  change Primitive.wordCrossings observed.chords.comparisons [row] =
    (observed.chords.comparisons.get row).traversal.crossings + 0 at expanded
  exact expanded.trans (Int.add_zero _)

/-- The same saved radial row reads its original scanner and two supplied complete endpoint tuples.

Every preparation, cell, program, head and whole fold comes from the
retained original eight-row observation. The singleton word selects an
existing row and constructs no source, scan, Prefix or fold.
-/
private def row_reading (row : Fin Connectors.word.length)
    (first : Endpoint.Observation Anchors.canonical Anchors.canonicalFolds (initial row))
    (last : Endpoint.Observation Anchors.canonical Anchors.canonicalFolds (terminal row)) :
    Endpoint.Reading (Normalized.Output.rowOutputs row) first.fold.1 last.fold.1 Anchors.canonicalFolds.1
      (observed.chords.comparisons.get row).traversal.crossings := by
  have curvesOriginal entry : observed.chords.curves entry =
      Line.segment (Turning.point (initial entry)) (Turning.point (terminal entry)) :=
    (observed.chords.curves_eq entry).trans (Sources.curve_endpoints Normalized.Period.original
      Normalized.Period.sourceSpine entry)
  have phaseRead (phase : Direction (1 : Rational)) : phase.value = Direction.normalizedPair
      (⟨(Turning.point phase).re, (Turning.point phase).im⟩ : Pair Rational 1) :=
    (congrArg Direction.value (Direction.ofPair_value phase)).symm
  have programs := Normalized.Output.cellPrograms_original row
  change (Normalized.Output.cellRows row).map (fun occurrence =>
    (observed.programRows.programs.get occurrence.1) occurrence.2) = Normalized.Output.rowWords row at programs
  have output := (Normalized.Output.rowOutput_original row).trans
    (congrArg RefinementProgram.outputSum programs).symm
  have geometric := (Normalized.Output.rowGeometric_original row).trans
    (congrArg RefinementProgram.geometricSum programs).symm
  have compared := CellPrograms.word_output_equivalent_of_prefixes 8 (by decide) Anchors.canonical
    Anchors.canonical.periodProgram rfl Turning.point initial terminal observed.chords.curves curvesOriginal
    observed.chords.whole observed.chords.comparisons observed.chords.partitions
    observed.geometry.matrices observed.geometry.restricted
    observed.geometry.minimum observed.chords.cells
    (fun entry => congrArg (fun rows => rows.get entry) observed.geometry.matrices_eq)
    (fun entry => congrArg (fun rows => rows.get entry) observed.geometry.restricted_eq)
    (fun entry => congrArg (fun rows => rows.get entry) observed.geometry.minimum_eq)
    observed.programRows.physical observed.programRows.projected observed.programRows.programs
    (fun entry => congrArg (fun rows => rows.get entry) observed.programRows.physical_eq)
    (fun entry => congrArg (fun rows => rows.get entry) observed.programRows.programs_eq)
    (PathBoundary.PathEndpoints.cons (.nil (terminal row))) (Normalized.Output.cellRows row) (row_cells row)
    (Normalized.Output.rowGeometries row) geometric (initial row) (terminal row)
    first.initial last.initial (initial row).nonzero (terminal row).nonzero
    (phaseRead (initial row)) (phaseRead (terminal row)) first.raw last.raw Anchors.canonicalFolds
    first.fold last.fold first.raw_geometric last.raw_geometric rfl first.fold_eq last.fold_eq
    observed.programRows.heads
    (fun entry => congrArg (fun rows => rows.get entry) observed.programRows.heads_eq)
    Anchors.canonicalHeads Anchors.canonicalHead_original first.head last.head first.head_eq last.head_eq
    (Normalized.Output.rowOutputs row) output first.raw_output last.raw_output Anchors.canonicalOutput_original
  exact Eq.ndrec (motive := fun count => Endpoint.Reading (Normalized.Output.rowOutputs row)
    first.fold.1 last.fold.1 Anchors.canonicalFolds.1 count) compared (row_crossings row)

/-- The same source spine keeps each supplied raw initial direction at its original bounded occurrence. -/
public theorem source_initial (row : Fin Connectors.word.length) : initial row =
    Normalized.Period.initial (Normalized.Output.occurrence row) :=
  Sources.ofSegments_initial (by decide) Normalized.Period.turns Normalized.Period.initial
    Normalized.Period.segment Normalized.Period.supplied Connectors.word Normalized.Period.path row

/-- The same source spine keeps each supplied segment's actual terminal product. -/
public theorem source_terminal (row : Fin Connectors.word.length) : terminal row =
    (Normalized.Period.segment (Normalized.Output.occurrence row)).product :=
  Sources.ofSegments_terminal (by decide) Normalized.Period.turns Normalized.Period.initial
    Normalized.Period.segment Normalized.Period.supplied Connectors.word Normalized.Period.path row

/-- Every retained native corner terminal sample reads its same whole physical point at parameter one. -/
private theorem corner_terminal_value (side : Fin 4) :
    (Corners.Radial.scans.get side).traversal.terminal.direction.value =
      Direction.normalizedPair (⟨((Corners.curves.get side).point 1).re,
        ((Corners.curves.get side).point 1).im⟩ : Pair Rational 1) := by
  have actual := Corners.Radial.Period.sample_value side (Corners.Radial.scans.get side).interval.upper
    (Corners.Radial.scans.get side).traversal.terminal
  have time := congrArg Interval.Bounds.upper (Corners.Radial.scan_interval side)
  exact actual.trans (congrArg (fun time : Rational => Direction.normalizedPair
    (⟨((Corners.curves.get side).point time).re, ((Corners.curves.get side).point time).im⟩ : Pair Rational 1)) time)

/-- Both unchanged native corner scans retain their original raw terminal directions through exact edge casts. -/
private theorem old_corner_terminal (entry : Fin 2) :
    (Corners.Radial.scans.get (sides.get entry)).traversal.terminal.direction =
      (Normalized.corners.get (sides.get entry)).traversal.terminal.direction := by
  have cases : ∀ selected : Fin 2, selected = 0 ∨ selected = 1 := by decide
  rcases cases entry with rfl | rfl
  · exact Comparison.cast_terminal_direction (Normalized.corners.get 0) (Corners.Radial.old_edge 0 (.inl rfl)).symm
  · exact Comparison.cast_terminal_direction (Normalized.corners.get 1) (Corners.Radial.old_edge 1 (.inr rfl)).symm

/-- The unchanged first corner reaches the actual next native side in the same face. -/
private theorem corner_zero_last : (Normalized.corners.get 0).traversal.terminal.direction =
    (Scans.scans.get 1).traversal.initial.direction := by
  apply (old_corner_terminal 0).symm.trans
  apply Direction.ext
  exact (corner_terminal_value 0).trans (Corners.Seams.same_face_terminal 0 (.inl rfl))

/-- The unchanged second corner reaches the true west-shifted reverse seam's retained input ray. -/
private theorem corner_one_last : (Normalized.corners.get 1).traversal.terminal.direction =
    Corners.Seams.forward.terminal := by
  apply (old_corner_terminal 1).symm.trans
  apply Direction.ext
  exact (corner_terminal_value 1).trans Corners.Seams.corner_endpoint

/-- The actual four retained first rays are the two original native side endpoints in their occurrence order. -/
@[expose] public def firstPhases : VectorData (Direction (1 : Rational)) 4 :=
  .cons (Scans.scans.get 0).traversal.initial.direction
    (.cons (Scans.scans.get 0).traversal.terminal.direction
      (.cons (Scans.scans.get 1).traversal.initial.direction
        (.cons (Scans.scans.get 1).traversal.terminal.direction .nil)))

/-- The actual four retained terminal rays include the genuine nontrivial west-shifted seam phase. -/
@[expose] public def lastPhases : VectorData (Direction (1 : Rational)) 4 :=
  .cons (Scans.scans.get 0).traversal.terminal.direction
    (.cons (Scans.scans.get 1).traversal.initial.direction
      (.cons (Scans.scans.get 1).traversal.terminal.direction
        (.cons Corners.Seams.forward.terminal .nil)))

/-- Genuine whole side and corner incidence identifies each selected source's actual first phase. -/
public theorem first_phase (entry : Fin 4) : initial (rows.get entry) = firstPhases.get entry := by
  apply (source_initial (rows.get entry)).trans
  have cases : ∀ selected : Fin 4, selected = 0 ∨ selected = 1 ∨ selected = 2 ∨ selected = 3 := by decide
  rcases cases entry with rfl | rfl | rfl | rfl
  · exact (side_directions 0).1.symm
  · exact Corners.Radial.Period.first_phase 0
  · exact (side_directions 1).1.symm
  · exact Corners.Radial.Period.first_phase 1

/-- Genuine raw products and whole corner incidence identify every actual selected source terminal phase. -/
public theorem last_phase (entry : Fin 4) : terminal (rows.get entry) = lastPhases.get entry := by
  apply (source_terminal (rows.get entry)).trans
  have cases : ∀ selected : Fin 4, selected = 0 ∨ selected = 1 ∨ selected = 2 ∨ selected = 3 := by decide
  rcases cases entry with rfl | rfl | rfl | rfl
  · exact (Normalized.side_product 0).trans (side_directions 0).2.symm
  · exact (Normalized.corner_product 0).trans corner_zero_last
  · exact (Normalized.side_product 1).trans (side_directions 1).2.symm
  · exact (Normalized.corner_product 1).trans corner_one_last

/-- Reuse the same four complete first endpoint observations through only their true phase indices. -/
@[expose] public def firsts : DependentVector fun entry : Fin 4 => Endpoint.Observation Anchors.canonical
    Anchors.canonicalFolds (initial (rows.get entry)) :=
  .cons ((Endpoints.initials.get 0).cast (first_phase 0).symm)
    (.cons ((Endpoints.terminals.get 0).cast (first_phase 1).symm)
      (.cons ((Endpoints.initials.get 1).cast (first_phase 2).symm)
        (.cons ((Endpoints.terminals.get 1).cast (first_phase 3).symm) .nil)))

/-- Reuse all four complete terminal tuples, including the original shifted reverse seam input anchor. -/
@[expose] public def lasts : DependentVector fun entry : Fin 4 => Endpoint.Observation Anchors.canonical
    Anchors.canonicalFolds (terminal (rows.get entry)) :=
  .cons ((Endpoints.terminals.get 0).cast (last_phase 0).symm)
    (.cons ((Endpoints.initials.get 1).cast (last_phase 1).symm)
      (.cons ((Endpoints.terminals.get 1).cast (last_phase 2).symm)
        (.cons (Corners.Seams.firstAnchor.cast (last_phase 3).symm) .nil)))

/-- The same independent native side and corner scanner integers remain in their original selected order. -/
@[expose] public def counts : VectorData Int 4 :=
  .cons (Scans.scans.get 0).traversal.crossings
    (.cons (Corners.Radial.scans.get 0).traversal.crossings
      (.cons (Scans.scans.get 1).traversal.crossings
        (.cons (Corners.Radial.scans.get 1).traversal.crossings .nil)))

/-- The two unchanged native corner scans keep the original raw integer through their exact edge casts. -/
public theorem old_corner_crossings (entry : Fin 2) :
    (Normalized.corners.get (sides.get entry)).traversal.crossings =
      (Corners.Radial.scans.get (sides.get entry)).traversal.crossings := by
  have cases : ∀ selected : Fin 2, selected = 0 ∨ selected = 1 := by decide
  rcases cases entry with rfl | rfl
  · exact (Comparison.cast_crossings _ (Corners.Radial.old_edge 0 (.inl rfl)).symm).symm
  · exact (Comparison.cast_crossings _ (Corners.Radial.old_edge 1 (.inr rfl)).symm).symm

/-- Original source normalization and whole positive transport derive the same independent native integer per row. -/
public theorem native_crossings (entry : Fin 4) :
    (observed.chords.comparisons.get (rows.get entry)).traversal.crossings = counts.get entry := by
  apply ((table_crossings (rows.get entry)).trans
    (supplied_crossings (Normalized.Output.occurrence (rows.get entry)))).trans
  have cases : ∀ selected : Fin 4, selected = 0 ∨ selected = 1 ∨ selected = 2 ∨ selected = 3 := by decide
  rcases cases entry with rfl | rfl | rfl | rfl
  · exact (side_crossings 0).symm
  · exact old_corner_crossings 0
  · exact (side_crossings 1).symm
  · exact old_corner_crossings 1

/-- Each selected canonical reading retains both original complete endpoint tuples and its own independent integer. -/
public abbrev Reading (entry : Fin 4) := Endpoint.Reading (Normalized.Output.rowOutputs (rows.get entry))
  (firsts.get entry).fold.1 (lasts.get entry).fold.1 Anchors.canonicalFolds.1 (counts.get entry)

/-- Cache only the missing canonical row controllers beside their same already retained whole fold pairs. -/
private def readings : DependentVector fun entry : Fin 4 =>
    (CoherentNamed × GeometricApproximation) × Reading entry := .ofFn fun entry =>
  let compared := row_reading (rows.get entry) (firsts.get entry) (lasts.get entry)
  let controller : Reading entry := Eq.ndrec (motive := fun count =>
    Endpoint.Reading (Normalized.Output.rowOutputs (rows.get entry)) (firsts.get entry).fold.1
      (lasts.get entry).fold.1 Anchors.canonicalFolds.1 count) compared (native_crossings entry)
  ((Normalized.Output.rowOutputs (rows.get entry), Normalized.Output.rowGeometries (rows.get entry)), controller)

/-- Read the exact original physical observation outputs in the same first-face side/corner order. -/
@[expose] public def physicalOutputs : VectorData CoherentNamed 4 :=
  .cons (Relative.physicalObservations.get 0).output
    (.cons (Relative.Corners.Output.originalObservation 0).output
      (.cons (Relative.physicalObservations.get 1).output
        (.cons (Relative.Corners.Output.originalObservation 1).output .nil)))

/-- Both owners of each physical-to-radial comparison are the actual old whole output and saved radial row fold. -/
public abbrev PhysicalReading (entry : Fin 4) := NamedEquivalent (physicalOutputs.get entry).name
  (Normalized.Output.rowOutputs (rows.get entry)).name

/-- Complete the genuinely missing first-side composite from the two saved weighted and partition controllers. -/
private def side_zero_meaning : PhysicalReading 0 := by
  have result := Normalized.Output.physicalRowCompared (rows.get 0)
  change NamedEquivalent (Normalized.Output.physicalHead false 0).name
    (Normalized.Output.rowOutputs (rows.get 0)).name at result
  exact Eq.ndrec (motive := fun output : CoherentNamed => NamedEquivalent output.name
    (Normalized.Output.rowOutputs (rows.get 0)).name) result (Relative.physical_observation_head 0).symm

/-- Complete the genuinely missing second-side composite over the same retained whole source and radial row. -/
private def side_one_meaning : PhysicalReading 2 := by
  have result := Normalized.Output.physicalRowCompared (rows.get 2)
  change NamedEquivalent (Normalized.Output.physicalHead false 1).name
    (Normalized.Output.rowOutputs (rows.get 2)).name at result
  exact Eq.ndrec (motive := fun output : CoherentNamed => NamedEquivalent output.name
    (Normalized.Output.rowOutputs (rows.get 2)).name) result (Relative.physical_observation_head 1).symm

/-- Preserve both existing corner comparison controllers and cache only the two missing side composites. -/
private def physicalMeanings : DependentVector fun entry : Fin 4 => CoherentNamed × PhysicalReading entry :=
  .cons ⟨physicalOutputs.get 0, side_zero_meaning⟩
    (.cons ⟨physicalOutputs.get 1, Corners.Radial.Whole.meaning 0⟩
      (.cons ⟨physicalOutputs.get 2, side_one_meaning⟩
        (.cons ⟨physicalOutputs.get 3, Corners.Radial.Whole.meaning 1⟩ .nil)))

/-- Each original first-face physical programme retains both native anchors and its independent scan count. -/
public abbrev SourceReading (entry : Fin 4) := Endpoint.Reading (physicalOutputs.get entry)
  (firsts.get entry).fold.1 (lasts.get entry).fold.1 Anchors.canonicalFolds.1 (counts.get entry)

/-- Retain both supplied controllers beside their once-completed physical-source canonical composition. -/
public def sourceReadings : DependentVector fun entry : Fin 4 =>
    PhysicalReading entry × Reading entry × SourceReading entry := .ofFn fun entry =>
  let physical : PhysicalReading entry := (physicalMeanings.get entry).2
  let canonical : Reading entry := (readings.get entry).2
  ⟨physical, canonical, physical.trans canonical⟩

/-- Read the complete retained physical-source canonical controller without any factory or observation replay. -/
@[expose] public def source_reading (entry : Fin 4) : SourceReading entry := (sourceReadings.get entry).2.2

end Jacobian.Boundary.SurfaceReference.NativeFrame.Radial.FaceOne

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
