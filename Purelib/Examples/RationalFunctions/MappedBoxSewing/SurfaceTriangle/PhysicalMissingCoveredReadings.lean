module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.PhysicalMissingCovered
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.PhysicalMissingCoveredChordSources
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.PhysicalMissingCoveredRadialCells
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.PhysicalMissingCoveredCellWord
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.PhysicalMissingCoveredEndpoints

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Physical

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.ComponentSources

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference

import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Rat.Interval.Basic
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding
public import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Polynomial.Bounds.Horner
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover.Chords
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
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

section

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Jacobian.Boundary.SurfaceReference.Triangle.Physical.Missing

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order.Arithmetic (mul_pos_direct)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat (Interval)
open Purelib.Integration
open Jacobian.Boundary.PhysicalSources
open Purelib.Data.Rat.Geometric
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Data.List.OfFn.Basic
open Purelib.Data.List
open Purelib.Geometry.Plane (Point)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter

namespace Covered
namespace Readings

open Traces.Sources.Chords
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.Geometry.Rational.Plane.Turn.Path

/-- The actual cell reading keeps both endpoint folds, the original period and the independent source scan count. -/
private def CellReading (root : Fin 2) := Endpoint.Reading (CellWord.folds.get root).1
  (Endpoints.initial.get root).1.fold.1 (Endpoints.terminal.get root).fold.1 Anchors.canonicalFolds.1
    (scans.get root).traversal.crossings

/-- The programme vector is the original table column for the same actual retained radial bank. -/
private theorem programs_original (root : Fin 2) (index : Fin (leaves.get root).length) :
    (RadialCells.programs.get root).get index =
      (CellPrograms.Tables.programs (RadialCells.banks.get root) (RadialCells.tables.get root)).get index := by
  dsimp only [RadialCells.programs]
  rewrite [DependentVector.ofFn_get]
  rfl

/-- The canonical reader sees the same original chord positions as the saved whole cell word. -/
private theorem cells_original (root : Fin 2) : CellWord.cells.get root =
    Primitive.wordCells (point := fun point : Canonical => point)
      (starts := (chords.get root).first) (finishes := (chords.get root).last)
      (RadialCells.parts.get root) (chords.get root).positions :=
  (CellWord.cells_original root).trans (congrArg (fun word => Primitive.wordCells
    (point := fun point : Canonical => point) (starts := (chords.get root).first)
    (finishes := (chords.get root).last) (RadialCells.parts.get root) word)
      (DependentVector.ofFn_get _ root))

/-- Actual cell admissions and complete saved observations derive the canonical endpoint/period reading.

The comparison supplies its original strict cover and its independently
computed signed crossing count. No source count, endpoint correction or
winding is supplied as a geometric premise.
-/
private def cellsAt (root : Fin 2) : CellReading root :=
  (chords.get root).reading_ofObservations (scans.get root) rfl rfl (scans.get root)
    (fun time _ => defined (sourceIndex root) time) (RadialCells.parts.get root)
    (RadialCells.banks.get root) (RadialCells.tables.get root) (RadialCells.programs.get root)
    (programs_original root) (CellWord.cells.get root) (cells_original root)
    (CellWord.observation root) (CellWord.folds.get root)
    Anchors.canonical Anchors.canonicalPeriod rfl Anchors.canonicalFolds
    Anchors.canonicalOutput_original rfl (Endpoints.initial.get root).1 (Endpoints.terminal.get root)
    (Endpoints.initial.get root).2 (Endpoints.terminalCompared root)
    ComponentSources.periodCompared

/-- Retain the genuine complete cell readings once. -/
private def cellReadings : DependentVector CellReading := .ofFn cellsAt

/-- The complete retained canonical reading uses the same actual cell/endpoint/scan constructor. -/
private theorem cell_reading_original (root : Fin 2) : cellReadings.get root = cellsAt root :=
  DependentVector.ofFn_get _ root

/-- The original physical source keeps its saved observation and the same actual endpoints and computed count. -/
private def SourceReading (root : Fin 2) := Endpoint.Reading (Missing.observations.get (sourceIndex root)).output
  (Endpoints.initial.get root).1.fold.1 (Endpoints.terminal.get root).fold.1 Anchors.canonicalFolds.1
    (scans.get root).traversal.crossings

/-- Compose the retained whole, leaf, chord, partition and canonical factors in their genuine source order. -/
private def sourceAt (root : Fin 2) : SourceReading root :=
  (leafComparisons.get root).trans
    (((CellWord.paired.get root).onOutputs (leafFolds.get root).1 (ChordSources.folds.get root).1
      (CellWord.paired_outputs root).1 (CellWord.paired_outputs root).2).trans
        (((CellWord.partitions.get root).onOutputs (ChordSources.folds.get root).1 (CellWord.folds.get root).1
          (CellWord.partition_outputs root).1 (CellWord.partition_outputs root).2).trans (cellReadings.get root)))

/-- Retain the two complete source readings before physical-word consumers. -/
private def sourceReadings : DependentVector SourceReading := .ofFn sourceAt

/-- The complete source reading keeps every original factor and the exact association order. -/
private theorem source_original (root : Fin 2) : sourceReadings.get root = sourceAt root :=
  DependentVector.ofFn_get _ root

/-- Both original programme observations are the actual physical six-word entries three and four. -/
private theorem source_observation_original (root : Fin 2) :
    (Missing.observations.get (sourceIndex root)).output =
      (Physical.Perimeter.observations.get (codes.get (sourceIndex root))).output := by
  refine Fin.cases ?_ (fun last => Fin.cases ?_ (fun empty => Fin.elim0 empty) last) root
  all_goals rfl

/-- Each actual physical six-word entry keeps its same programme head, both endpoints, period and signed scan count. -/
public def physicalAt (root : Fin 2) : Endpoint.Reading
    (Physical.Perimeter.observations.get (codes.get (sourceIndex root))).output
    (Endpoints.initial.get root).1.fold.1 (Endpoints.terminal.get root).fold.1 Anchors.canonicalFolds.1
    ((compared.get (codes.get (sourceIndex root))).get 1).traversal.crossings :=
  Eq.mp (congrArg₂ (fun output count => Endpoint.Reading output (Endpoints.initial.get root).1.fold.1
      (Endpoints.terminal.get root).fold.1 Anchors.canonicalFolds.1 count)
    (source_observation_original root) (scan_crossings root)) (sourceReadings.get root)

/-- Retain both original physical per-entry readings once without another programme or observer factory. -/
@[expose] public def physicalReadings : DependentVector fun root : Fin 2 => Endpoint.Reading
    (Physical.Perimeter.observations.get (codes.get (sourceIndex root))).output
    (Endpoints.initial.get root).1.fold.1 (Endpoints.terminal.get root).fold.1 Anchors.canonicalFolds.1
    ((compared.get (codes.get (sourceIndex root))).get 1).traversal.crossings := .ofFn physicalAt

/-- The original raw winding keeps its two endpoint phases and the four-times-crossing normalization. -/
private theorem raw (root : Fin 2) : ((whole.get (codes.get (sourceIndex root))).edges 1).doubledWinding =
    Winding.quarterPhase ((whole.get (codes.get (sourceIndex root))).edges 1)
        ((whole.get (codes.get (sourceIndex root))).edges 1).stop -
      Winding.quarterPhase ((whole.get (codes.get (sourceIndex root))).edges 1)
        ((whole.get (codes.get (sourceIndex root))).edges 1).start +
      4 * ((compared.get (codes.get (sourceIndex root))).get 1).traversal.crossings :=
  ((compared.get (codes.get (sourceIndex root))).get 1).raw_eq

/-- The same physical source reading retains both open-endpoint cut corrections and its actual signed lifted winding. -/
private def cut (root : Fin 2) : Endpoint.Reading
    (Physical.Perimeter.observations.get (codes.get (sourceIndex root))).output
    (Endpoints.initial.get root).1.fold.1 (Endpoints.terminal.get root).fold.1 Anchors.canonicalFolds.1
    (((compared.get (codes.get (sourceIndex root))).get 1).traversal.turn.winding +
      Direction.branchCarry ((compared.get (codes.get (sourceIndex root))).get 1).traversal.initial.direction
        ((compared.get (codes.get (sourceIndex root))).get 1).traversal.terminal.direction) :=
  Eq.mp (congrArg (fun count => Endpoint.Reading
      (Physical.Perimeter.observations.get (codes.get (sourceIndex root))).output
      (Endpoints.initial.get root).1.fold.1 (Endpoints.terminal.get root).fold.1 Anchors.canonicalFolds.1 count)
    ((compared.get (codes.get (sourceIndex root))).get 1).crossings_eq_winding_add_cut)
      (physicalReadings.get root)

end Readings

end Covered

end Jacobian.Boundary.SurfaceReference.Triangle.Physical.Missing

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

end
