module
import Purelib.Approximation.Matrix.Operational.Named

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.RawNormalized
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.RawCovered
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.RawCoveredPayment
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.RawCoveredChordPaths
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.RawCoveredChordComparison
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.RawCoveredCanonicalAnchors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.RawCoveredRadialCells

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Raw

import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.ComponentSources

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors

import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Approximation.Gaussian.Coherent.Additive
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Rat.Interval.Basic
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical
import Purelib.Topology.Chain.PathBoundary
import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding
public import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Polynomial.Bounds.Horner
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover.Chords
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Interval.Partition.Chain
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
import Purelib.Integration.Program.Gaussian.Cached.Basic
import Purelib.Approximation.Gaussian.Equivalence

open Purelib.Approximation.Matrix.Operational.Named (geometricNamed)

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

namespace Jacobian.Boundary.SurfaceReference.Triangle
namespace Raw.Covered.CanonicalReading

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.List
open Purelib.Data.List.OfFn.Basic
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Integration.Partition.Interval
open Purelib.Topology.Chain
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources.Chords
open Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.PhysicalSources

/-- Reuse the already retained chronological leaf word as the exact original chord occurrence word. -/
private def positions (root : Fin 3) := Payment.positions.get root

/-- The saved word view retains the actual original independent chord enumeration. -/
private theorem positions_original (root : Fin 3) : positions root = (ChordPaths.geometry.get root).positions :=
  (Payment.positions_original root).trans (ChordPaths.geometry.get root).positions_original.symm

/-- The actual original chord path maps its saved endpoint indices to the same retained physical cut points. -/
private theorem incidence (root : Fin 3) :
    PathBoundary.PathEndpoints ((ChordPaths.geometry.get root).first) ((ChordPaths.geometry.get root).last)
      (positions root) ((ChordPaths.geometry.get root).points 0)
        ((ChordPaths.geometry.get root).points (Fin.last (ChordPaths.geometry.get root).word.length)) := by
  let actual := ChordPaths.geometry.get root
  have mapped {word : List (Fin (Covered.leaves.get root).length)}
      {first last : Fin (actual.word.length + 1)}
      (path : PathBoundary.PathEndpoints actual.starts actual.finishes word first last) :
      PathBoundary.PathEndpoints actual.first actual.last word (actual.points first) (actual.points last) := by
    induction path with
    | nil point => exact .nil (actual.points point)
    | @cons edge remaining finish path retained =>
      exact (PathBoundary.PathEndpoints.cons
        (retained.castStart (actual.last_original edge).symm)).castStart (actual.first_original edge)
  exact Eq.mp (congrArg (fun word => PathBoundary.PathEndpoints actual.first actual.last word
    (actual.points 0) (actual.points (Fin.last actual.word.length))) (positions_original root).symm)
      (mapped actual.path)

/-- The original shared first cut is the actual whole-curve point at its retained scanner start. -/
private theorem first_point (root : Fin 3) : (ChordPaths.geometry.get root).points 0 =
    (Corners.curves.get root).point (Normalized.scans.get root).interval.lower := by
  have actual := (ChordPaths.geometry.get root).points_original 0
  have zero : (0 : Fin ((ChordPaths.geometry.get root).word.length + 1)) =
      ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext rfl
  exact actual.trans (congrArg (Corners.curves.get root).point
    ((congrArg (Chain.endpoint (ChordPaths.geometry.get root).word (Normalized.scans.get root).interval.upper)
      zero).trans (Chain.endpoint_initial (ChordPaths.geometry.get root).chain)))

/-- The original shared final cut is the actual whole-curve point at its retained scanner finish. -/
private theorem last_point (root : Fin 3) :
    (ChordPaths.geometry.get root).points (Fin.last (ChordPaths.geometry.get root).word.length) =
      (Corners.curves.get root).point (Normalized.scans.get root).interval.upper := by
  have actual := (ChordPaths.geometry.get root).points_original
    (Fin.last (ChordPaths.geometry.get root).word.length)
  rewrite [Chain.endpoint_last] at actual
  exact actual

/-- Materialize only views of the same saved radial matrices, without another matrix or source factory. -/
private def maps := DependentVector.ofFn fun root : Fin 3 => DependentVector.ofFn fun index =>
  CellPrograms.matrices ((RadialCells.banks.get root).get index)

/-- Every matrix view retains the original stored radial matrix. -/
private theorem map_retained (root : Fin 3) (index : Fin (Covered.leaves.get root).length)
    (cell : Fin ((RadialCells.partitions.get root).get index).count) :
    ((maps.get root).get index) cell = CellPrograms.matrix ((RadialCells.banks.get root).get index) cell := by
  dsimp only [maps]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  exact CellPrograms.matrices_get _ cell

/-- The actual matrix view has its original quadrant, endpoint and cell provenance. -/
private theorem map_original (root : Fin 3) (index : Fin (Covered.leaves.get root).length)
    (cell : Fin ((RadialCells.partitions.get root).get index).count) :
    ((maps.get root).get index) cell = parameterMatrix
      (quadrant ((ChordPaths.geometry.get root).first index) ((ChordPaths.geometry.get root).last index)
        (cellAt ((RadialCells.partitions.get root).get index) cell))
      ((ChordPaths.geometry.get root).first index) ((ChordPaths.geometry.get root).last index) :=
  (map_retained root index cell).trans (CellPrograms.matrix_original _ cell)

/-- Retain the original stored affine restriction matrices as one indexed view bank. -/
private def restrictions := DependentVector.ofFn fun root : Fin 3 => DependentVector.ofFn fun index =>
  CellPrograms.restrictions ((RadialCells.banks.get root).get index)

/-- Retain the original stored radial denominator floors as one indexed view bank. -/
private def floors := DependentVector.ofFn fun root : Fin 3 => DependentVector.ofFn fun index =>
  CellPrograms.minima ((RadialCells.banks.get root).get index)

/-- Each restriction view preserves the exact supplied original matrix and physical cell interval. -/
private theorem restriction_original (root : Fin 3) (index : Fin (Covered.leaves.get root).length)
    (cell : Fin ((RadialCells.partitions.get root).get index).count) :
    ((restrictions.get root).get index) cell = Purelib.Geometry.Projective.Homography.Parameter.restrict
      (((maps.get root).get index) cell) (cellAt ((RadialCells.partitions.get root).get index) cell).lower
      (cellAt ((RadialCells.partitions.get root).get index) cell).upper := by
  dsimp only [restrictions]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get, map_retained]
  exact (CellPrograms.restrictions_get _ cell).trans (CellPrograms.restricted_original _ cell)

/-- Each floor view reads the original endpoint/quadrant denominator floor. -/
private theorem floor_original (root : Fin 3) (index : Fin (Covered.leaves.get root).length)
    (cell : Fin ((RadialCells.partitions.get root).get index).count) :
    ((floors.get root).get index) cell = Line.Radial.floor
      (quadrant ((ChordPaths.geometry.get root).first index) ((ChordPaths.geometry.get root).last index)
        (cellAt ((RadialCells.partitions.get root).get index) cell))
      ((ChordPaths.geometry.get root).first index) ((ChordPaths.geometry.get root).last index)
      (cellAt ((RadialCells.partitions.get root).get index) cell) := by
  dsimp only [floors]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  exact CellPrograms.minima_original _ cell

/-- Adopt only the curve index of each original saved projected preparation through its retained matrix equation. -/
private def projected := DependentVector.ofFn fun root : Fin 3 => DependentVector.ofFn fun index =>
  CellPrograms.projections ((RadialCells.banks.get root).get index) ((maps.get root).get index)
    (map_retained root index)

/-- Actual radial cell occurrences retain both original chord and bounded cell indices. -/
private abbrev Cell (root : Fin 3) := (index : Fin (Covered.leaves.get root).length) ×
  Fin ((RadialCells.partitions.get root).get index).count

/-- Retain the actual ordered exhaustive original radial cell word once. -/
private def cells : DependentVector fun root => List (Cell root) := .ofFn fun root =>
  Primitive.wordCells (point := fun point : Canonical => point)
    (starts := (ChordPaths.geometry.get root).first) (finishes := (ChordPaths.geometry.get root).last)
    (RadialCells.partitions.get root) (positions root)

/-- The cell word retains the exact original physical chord word and all its ordered bounded cells. -/
private theorem cells_original (root : Fin 3) : cells.get root =
    Primitive.wordCells (point := fun point : Canonical => point)
      (starts := (ChordPaths.geometry.get root).first) (finishes := (ChordPaths.geometry.get root).last)
      (RadialCells.partitions.get root) (positions root) := DependentVector.ofFn_get _ root

/-- Read the same original cell programme from its retained occurrence pair. -/
private def program (root : Fin 3) (cell : Cell root) := ((RadialCells.programs.get root).get cell.1) cell.2

/-- Read the same completed original cell observation output at its retained occurrence pair. -/
private def head (root : Fin 3) (cell : Cell root) :=
  (((RadialCells.observations.get root).get cell.1).get cell.2).output

/-- Read the same completed original cell geometric observation at its retained occurrence pair. -/
private def view (root : Fin 3) (cell : Cell root) :=
  (((RadialCells.observations.get root).get cell.1).get cell.2).geometric

/-- The saved productive head retains its original actual cell programme. -/
private theorem head_original (root : Fin 3) (cell : Cell root) : head root cell = (program root cell).output :=
  (((RadialCells.observations.get root).get cell.1).get cell.2).output_original

/-- The saved geometric view retains its original actual cell programme. -/
private theorem view_original (root : Fin 3) (cell : Cell root) : view root cell = (program root cell).geometric :=
  (((RadialCells.observations.get root).get cell.1).get cell.2).geometric_original

/-- Cache only absent whole output and geometric folds of the actual saved ordered cell observations. -/
private def folds := vectorOfFn fun root : Fin 3 =>
  (Sum.sumList ((cells.get root).map (head root)), Sum.geometricList ((cells.get root).map (view root)))

/-- The cached productive fold reads the original ordered saved head word. -/
private theorem output_fold (root : Fin 3) : (folds root).1 = Sum.sumList ((cells.get root).map (head root)) :=
  congrArg Prod.fst (vectorOfFn_apply _ root)

/-- The cached geometric fold reads the original ordered saved geometric word. -/
private theorem geometric_fold (root : Fin 3) : (folds root).2 = Sum.geometricList ((cells.get root).map (view root)) :=
  congrArg Prod.snd (vectorOfFn_apply _ root)

/-- The saved productive whole-cell fold is the exact ordered source-programme output fold. -/
private theorem output_original (root : Fin 3) : (folds root).1 =
    RefinementProgram.outputSum ((cells.get root).map (program root)) := by
  have heads := Map.map_congr_left (function := head root)
    (other := fun cell => (program root cell).output) (values := cells.get root)
    (fun cell _ => head_original root cell)
  exact (output_fold root).trans ((congrArg Sum.sumList
    (heads.trans (Map.map_map (fun actual : RefinementProgram => actual.output)
      (program root) (cells.get root)).symm)).trans
      (RefinementProgram.outputSum_eq_sumList _).symm)

/-- The saved geometric whole-cell fold is the exact ordered source-programme geometric fold. -/
private theorem geometric_original (root : Fin 3) : (folds root).2 =
    RefinementProgram.geometricSum ((cells.get root).map (program root)) := by
  have rows (word : List (Cell root)) : Sum.geometricList (word.map (view root)) =
      RefinementProgram.geometricSum (word.map (program root)) := by
    induction word with
    | nil => exact Sum.geometricList_nil
    | cons cell remaining retained =>
      exact (Sum.geometricList_cons _ _).trans (congrArg₂ GeometricApproximation.add (view_original root cell) retained)
  exact (geometric_fold root).trans (rows _)

/-- Complete whole-cell factor types retain both actual saved folded observations. -/
private def FoldMeaning (root : Fin 3) := NamedEquivalent (folds root).1.name
  (geometricNamed (folds root).2).name

/-- Compare the same actual cell folds using the original per-cell observation controllers. -/
private def foldMeaningAt (root : Fin 3) : FoldMeaning root :=
  Sum.equivalent_geometric_ofHeadComparisons (head root) (view root)
    (fun cell => (((RadialCells.observations.get root).get cell.1).get cell.2).comparison)
    (cells.get root) (folds root).1 (folds root).2 (output_fold root) (geometric_fold root)

/-- Retain only the newly required complete whole-cell factors before the canonical consumer. -/
private def foldMeanings : DependentVector FoldMeaning := .ofFn foldMeaningAt

/-- The whole-cell factor keeps its genuine original supplied-head algorithm. -/
private theorem fold_meaning_original (root : Fin 3) : foldMeanings.get root = foldMeaningAt root :=
  DependentVector.ofFn_get _ root

/-- The terminal controller adopts the saved next anchor factor through only its exact original fold equality. -/
private def terminalCompared (root : Fin 3) :
    NamedEquivalent (CanonicalAnchors.terminal root).fold.1.name
      (geometricNamed (CanonicalAnchors.terminal root).fold.2).name :=
  Eq.mp (congrArg (fun pair : CoherentNamed × GeometricApproximation =>
    NamedEquivalent pair.1.name (geometricNamed pair.2).name)
      (CanonicalAnchors.terminal_fold root).symm)
    (CanonicalAnchors.comparisons.get (Purelib.Topology.Surface.Triangulation.Corner.nextPosition root))

/-- Actual canonical readings retain both original endpoint folds, period unit and independently scanned whole count. -/
private def Reading (root : Fin 3) := Endpoint.Reading (folds root).1
  (CanonicalAnchors.observations.get root).fold.1 (CanonicalAnchors.terminal root).fold.1 Anchors.canonicalFolds.1
    (Normalized.scans.get root).traversal.crossings

/-- Derive the canonical period reading from genuine cell admissions and the original independent whole scanner. -/
private def readAt (root : Fin 3) : Reading root :=
  (ChordPaths.geometry.get root).output_equivalent_ofPrefixObservations (Normalized.scans.get root) rfl rfl
    (ChordPaths.domain root) (fun point : Canonical => point)
    (ChordPaths.geometry.get root).first (ChordPaths.geometry.get root).last
    (ChordPaths.geometry.get root).curves (ChordPaths.geometry.get root).curves_original
    (ChordPaths.geometry.get root).preparations (ChordPaths.geometry.get root).comparisons
    (fun _ => rfl) (fun _ => HEq.rfl) (RadialCells.partitions.get root)
    (maps.get root) (restrictions.get root) (floors.get root)
    (map_original root) (restriction_original root) (floor_original root)
    (RadialCells.physical.get root) (projected.get root) (RadialCells.programs.get root) (RadialCells.admitted root)
    (positions root) (positions_original root) ((ChordPaths.geometry.get root).points 0)
    ((ChordPaths.geometry.get root).points (Fin.last (ChordPaths.geometry.get root).word.length)) (incidence root)
    (first_point root) (last_point root) (Corners.defined root _) (Corners.defined root _)
    Anchors.canonical Anchors.canonicalPeriod rfl (cells.get root) (cells_original root)
    (folds root).2 (geometric_original root) Anchors.canonicalFolds rfl Anchors.canonicalOutput_original
    (CanonicalAnchors.observations.get root) (CanonicalAnchors.terminal root)
    (folds root).1 (output_original root) (foldMeanings.get root) (CanonicalAnchors.comparisons.get root)
    (terminalCompared root) ComponentSources.periodCompared

/-- Retain each actual whole-root canonical reading once without rebuilding any source or controller parent. -/
private def readings : DependentVector Reading := .ofFn readAt

/-- The complete retained reading has its genuine original word/endpoint/scan constructor. -/
private theorem reading_original (root : Fin 3) : readings.get root = readAt root :=
  DependentVector.ofFn_get _ root

/-- Read an original physical-leaf programme without rebuilding its source or preparation. -/
private def leafProgram (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :=
  ((Covered.sources.get root).get index).program

/-- Read the original physical-leaf output from its complete saved observer. -/
private def leafHead (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :=
  ((Covered.observations.get root).get index).output

/-- Read a retained endpoint-chord programme in the same original leaf occurrence order. -/
private def chordProgram (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :=
  ((ChordPaths.sources.get root).get index).program

/-- Read the original completed chord head without replaying its output operation. -/
private def chordHead (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :=
  ((ChordPaths.observations.get root).get index).output

/-- The same saved physical-leaf whole fold has its actual original programme-word provenance. -/
private theorem leaf_output (root : Fin 3) : (Payment.folds.get root).1 =
    RefinementProgram.outputSum ((positions root).map (leafProgram root)) := by
  have original := Payment.output_original root
  have heads := Map.map_congr_left (function := leafHead root)
    (other := fun index => (leafProgram root index).output) (values := (positions root))
    (fun index _ => ((Covered.observations.get root).get index).output_original)
  exact original.trans ((congrArg Sum.sumList (heads.trans
    (Map.map_map (fun actual : RefinementProgram => actual.output) (leafProgram root)
      (positions root)).symm)).trans (RefinementProgram.outputSum_eq_sumList _).symm)

/-- Cache only the missing whole-chord head folds over the actual retained original occurrence order. -/
private def chordOutputs := vectorOfFn fun root : Fin 3 =>
  Sum.sumList ((positions root).map (chordHead root))

/-- The saved whole-chord fold retains its actual original programme-word provenance. -/
private theorem chord_output (root : Fin 3) : chordOutputs root =
    RefinementProgram.outputSum ((positions root).map (chordProgram root)) := by
  have heads := Map.map_congr_left (function := chordHead root)
    (other := fun index => (chordProgram root index).output) (values := (positions root))
    (fun index _ => ((ChordPaths.observations.get root).get index).output_original)
  exact (vectorOfFn_apply _ root).trans ((congrArg Sum.sumList (heads.trans
    (Map.map_map (fun actual : RefinementProgram => actual.output) (chordProgram root)
      (positions root)).symm)).trans (RefinementProgram.outputSum_eq_sumList _).symm)

/-- The observed paired-word tuple retains both original programme words and supplied complete whole folds. -/
private abbrev PairedWord (root : Fin 3) := RefinementProgram.OutputSumComparison
  ((positions root).map (leafProgram root))
  ((positions root).map (chordProgram root))

/-- Adopt the actual old leaf and chord whole heads while consuming every saved genuine paired-source relation. -/
private def pairedAt (root : Fin 3) : PairedWord root :=
  RefinementProgram.outputSum_map_compare_ofObservations (leafProgram root) (chordProgram root)
    (leafHead root) (chordHead root)
    (fun index => ((Covered.observations.get root).get index).output_original)
    (fun index => ((ChordPaths.observations.get root).get index).output_original)
    (fun index => (ChordComparison.meanings.get root).get index) (positions root)
    (Payment.folds.get root).1 (chordOutputs root) (leaf_output root) (chord_output root)

/-- Retain the newly required paired whole-word comparisons before the final source reading consumer. -/
private def paired : DependentVector PairedWord := .ofFn pairedAt

/-- Complete paired-word adoption retains both supplied whole output objects literally. -/
private theorem paired_outputs (root : Fin 3) : (paired.get root).first = (Payment.folds.get root).1 ∧
    (paired.get root).last = chordOutputs root := by
  rewrite [show paired.get root = pairedAt root from DependentVector.ofFn_get _ root]
  exact RefinementProgram.outputSum_map_compare_ofObservations_original ..

/-- Each row is the exact bounded cell occurrence list of its same retained original chord. -/
private def row (root : Fin 3) (index : Fin (Covered.leaves.get root).length) : List (Cell root) :=
  List.ofFn fun cell => ⟨index, cell⟩

/-- The actual global cell word is the ordered concatenation of those genuine original per-chord rows. -/
private theorem cells_flat (root : Fin 3) : cells.get root =
    (positions root).flatMap (row root) :=
  (cells_original root).trans (Primitive.wordCells_eq _ _)

/-- The same saved row output keeps the original cell programme word, including its original index pairing. -/
private theorem row_output (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    ((RadialCells.folds.get root).get index).1 = RefinementProgram.outputSum ((row root index).map (program root)) := by
  have original := RadialCells.output_original root index
  rewrite [RadialCells.positions_original, map_ofFn] at original
  change _ = RefinementProgram.outputSum
    ((List.ofFn fun cell : Fin ((RadialCells.partitions.get root).get index).count => (⟨index, cell⟩ : Cell root)).map
      (program root))
  rewrite [map_ofFn]
  exact original.trans (RefinementProgram.outputSum_ofFn_heads
    (fun cell => ((RadialCells.programs.get root).get index) cell)
    (fun cell => (((RadialCells.observations.get root).get index).get cell).output)
    (fun cell => (((RadialCells.observations.get root).get index).get cell).output_original))

/-- The actual supplied whole-cell output adopts the exact flattened original programme word. -/
private theorem flat_output (root : Fin 3) : (folds root).1 = RefinementProgram.outputSum
    (((positions root).flatMap (row root)).map (program root)) :=
  (output_original root).trans (congrArg (fun word => RefinementProgram.outputSum (word.map (program root)))
    (cells_flat root))

/-- Ordered partition-word comparisons retain the original chord word and its true flattened cell word. -/
private abbrev PartitionWord (root : Fin 3) := RefinementProgram.OutputSumComparison
  ((positions root).map (chordProgram root))
  (((positions root).flatMap (row root)).map (program root))

/-- Reassemble the actual paid chord-to-row factors using both supplied complete whole output folds. -/
private def partitionAt (root : Fin 3) : PartitionWord root :=
  RefinementProgram.outputSum_flatMap_compare_ofObservations (chordProgram root) (row root) (program root)
    (chordHead root) (head root) (fun index => ((ChordPaths.observations.get root).get index).output_original)
    (head_original root) (fun index => ((RadialCells.folds.get root).get index).1) (row_output root)
    (fun index => (RadialCells.meanings.get root).get index) (positions root)
    (chordOutputs root) (folds root).1 (chord_output root) (flat_output root)

/-- Retain the missing complete partition-word comparisons once before canonical source reading. -/
private def partitions : DependentVector PartitionWord := .ofFn partitionAt

/-- Complete partition-word adoption retains both supplied whole output objects literally. -/
private theorem partition_outputs (root : Fin 3) : (partitions.get root).first = chordOutputs root ∧
    (partitions.get root).last = (folds root).1 := by
  rewrite [show partitions.get root = partitionAt root from DependentVector.ofFn_get _ root]
  exact RefinementProgram.outputSum_flatMap_compare_ofObservations_original ..

/-- Source readings retain the old root observer, both endpoint folds and the original independent scan count. -/
@[expose] public def SourceReading (root : Fin 3) := Endpoint.Reading (Corners.observations.get root).output
  (CanonicalAnchors.observations.get root).fold.1 (CanonicalAnchors.terminal root).fold.1 Anchors.canonicalFolds.1
    (Normalized.scans.get root).traversal.crossings

/-- Compose the exact retained source, paired, partition and canonical factors in their chronological stage order. -/
public def sourceAt (root : Fin 3) : SourceReading root :=
  (Payment.meanings.get root).trans
    (((paired.get root).onOutputs (Payment.folds.get root).1 (chordOutputs root)
      (paired_outputs root).1 (paired_outputs root).2).trans
        (((partitions.get root).onOutputs (chordOutputs root) (folds root).1
          (partition_outputs root).1 (partition_outputs root).2).trans (readings.get root)))

/-- Cache each actual original raw source's complete canonical endpoint/period reading once. -/
@[expose] public def sourceReadings : DependentVector SourceReading := .ofFn sourceAt

/-- The complete source reading preserves the exact retained ordered comparison composition. -/
private theorem source_original (root : Fin 3) : sourceReadings.get root = sourceAt root :=
  DependentVector.ofFn_get _ root

/-- The same source reading retains the original full-turn winding and its actual endpoint cut carry. -/
private def source_cut (root : Fin 3) : Endpoint.Reading (Corners.observations.get root).output
    (CanonicalAnchors.observations.get root).fold.1 (CanonicalAnchors.terminal root).fold.1 Anchors.canonicalFolds.1
    ((Normalized.scans.get root).traversal.turn.winding +
      Direction.branchCarry (Normalized.scans.get root).traversal.initial.direction
        (Normalized.scans.get root).traversal.terminal.direction) :=
  Eq.mp (congrArg (fun count => Endpoint.Reading (Corners.observations.get root).output
    (CanonicalAnchors.observations.get root).fold.1 (CanonicalAnchors.terminal root).fold.1 Anchors.canonicalFolds.1
      count) (Normalized.scans.get root).crossings_eq_winding_add_cut) (sourceReadings.get root)

/-- The original raw polynomial normalization retains both endpoint quarter phases and this same paid source count. -/
private theorem source_raw (root : Fin 3) : (Corners.edges.get root).doubledWinding =
    Path.Winding.quarterPhase (Corners.edges.get root) (Corners.edges.get root).stop -
      Path.Winding.quarterPhase (Corners.edges.get root) (Corners.edges.get root).start +
        4 * (Normalized.scans.get root).traversal.crossings := by
  have original := Normalized.prepared_edge root
  have raw := (Normalized.scans.get root).raw_eq
  exact (congrArg (fun edge => edge.doubledWinding) original).symm.trans
    (raw.trans (congrArg₂ (fun phases count => phases + 4 * count)
      (congrArg (fun edge => Path.Winding.quarterPhase edge edge.stop - Path.Winding.quarterPhase edge edge.start)
        original) rfl))

end Raw.Covered.CanonicalReading

end Jacobian.Boundary.SurfaceReference.Triangle

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
