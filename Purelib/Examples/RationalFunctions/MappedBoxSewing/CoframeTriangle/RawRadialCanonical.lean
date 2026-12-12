module
public import Purelib.Approximation.Matrix.Operational.Named

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle.Raw
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawNormalized
import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawReadings
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawRadial

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.ComponentSources

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors

import Purelib.Data.Int.Arithmetic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Data.Rat.Interval.Basic
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Path.Output
public import Purelib.Topology.Chain.PathBoundary
import Purelib.Tactic.QuotientFreeOmega
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.List.Map
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
public import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Fraction.Field
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Gaussian.Basic
import Purelib.Integration.Program.Gaussian.Cached.Basic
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

open Purelib.Approximation.Matrix.Operational.Named (geometricNamed)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Coframe.Triangle.Raw.Radial.Canonical

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Topology.Chain
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Curves.Hyperelliptic.Periods
open Jacobian.Boundary
open Traces.Sources

/-- The actual root word retains the original three corner occurrences after separately paid stationary sides. -/
@[expose] public def word : List (Fin 3) := [0, 1, 2]

/-- Original local ray incidence makes the actual endpoint segments a closed ordered vertex word. -/
public theorem path : PathBoundary.PathEndpoints (fun root : Fin 3 => root) Corner.nextPosition word 0 0 := by
  exact .cons (.cons (.cons (.nil 0)))

/-- Every original stationary raw side has zero crossing by its true whole constant-ray values. -/
private theorem side_count (position : Fin 3) :
    ((whole (Sides.codes.get position)).comparisons.get 3).traversal.crossings = 0 :=
  ((whole (Sides.codes.get position)).comparisons.get 3).crossings_of_positive_ray
    (⟨(sourceRay position).x, (sourceRay position).y⟩ : Pair Rational 1) (fun _ => 1)
    (fun _ _ => by decide) (fun time _ => (Sides.value position time).trans (Pair.scale_one _).symm)

/-- The complete original edge-index transport retains each independent raw-corner crossing count. -/
private theorem corner_count (position : Fin 3) :
    (Normalized.scans.get position).traversal.crossings =
      ((whole (Corners.codes.get position)).comparisons.get 3).traversal.crossings :=
  (congrArg (fun comparison => comparison.traversal.crossings) (Normalized.scan_original position)).trans
    (Path.Winding.Comparison.cast_crossings _ _)

/-- The original raw corner word has count one after the proved stationary side contributions are removed. -/
public theorem crossings : Primitive.wordCrossings Normalized.scans word = 1 := by
  have total := Readings.crossings
  change ((((((0 + ((whole 0).comparisons.get 3).traversal.crossings) +
    ((whole 1).comparisons.get 3).traversal.crossings) + ((whole 2).comparisons.get 3).traversal.crossings) +
      ((whole 3).comparisons.get 3).traversal.crossings) + ((whole 4).comparisons.get 3).traversal.crossings) +
        ((whole 5).comparisons.get 3).traversal.crossings) = 1 at total
  have scalar (s a t b u c : Int) (original : ((((((0 + s) + a) + t) + b) + u) + c) = 1)
      (first : s = 0) (second : t = 0) (last : u = 0) : a + (b + (c + 0)) = 1 := by omega0
  rewrite [Primitive.wordCrossings_eq]
  change (Normalized.scans.get 0).traversal.crossings +
    ((Normalized.scans.get 1).traversal.crossings + ((Normalized.scans.get 2).traversal.crossings + 0)) = 1
  rewrite [corner_count 0, corner_count 1, corner_count 2]
  exact scalar _ _ _ _ _ _ total (side_count 0) (side_count 1) (side_count 2)

/-- Read the actual stored radial matrices into a cache-preserving indexed view. -/
@[expose] public def maps := DependentVector.ofFn fun root : Fin 3 => CellPrograms.matrices (banks.get root)

/-- Each matrix view selects the original stored radial matrix. -/
public theorem map_retained (root : Fin 3) (cell : Fin (partitions.get root).count) :
    (maps.get root) cell = CellPrograms.matrix (banks.get root) cell := by
  dsimp only [maps]
  rewrite [DependentVector.ofFn_get]
  exact CellPrograms.matrices_get _ cell

/-- Each matrix retains its true original quadrant and endpoint source operands. -/
public theorem map_original (root : Fin 3) (cell : Fin (partitions.get root).count) :
    (maps.get root) cell = parameterMatrix
      (quadrant (point root) (point (Corner.nextPosition root)) (cellAt (partitions.get root) cell))
      (point root) (point (Corner.nextPosition root)) :=
  (map_retained root cell).trans (CellPrograms.matrix_original _ cell)

/-- Read each same stored restriction matrix. -/
@[expose] public def restrictions := DependentVector.ofFn fun root : Fin 3 => CellPrograms.restrictions (banks.get root)

/-- Read each same stored radial denominator floor. -/
@[expose] public def minima := DependentVector.ofFn fun root : Fin 3 => CellPrograms.minima (banks.get root)

/-- The restriction view keeps the exact original physical cell and radial matrix. -/
public theorem restriction_original (root : Fin 3) (cell : Fin (partitions.get root).count) :
    (restrictions.get root) cell = Purelib.Geometry.Projective.Homography.Parameter.restrict
      ((maps.get root) cell) (cellAt (partitions.get root) cell).lower (cellAt (partitions.get root) cell).upper := by
  dsimp only [restrictions]
  rewrite [DependentVector.ofFn_get, map_retained]
  exact (CellPrograms.restrictions_get _ cell).trans (CellPrograms.restricted_original _ cell)

/-- The stored floor is its genuine original endpoint/quadrant denominator floor. -/
public theorem minimum_original (root : Fin 3) (cell : Fin (partitions.get root).count) :
    (minima.get root) cell = Line.Radial.floor
      (quadrant (point root) (point (Corner.nextPosition root)) (cellAt (partitions.get root) cell))
      (point root) (point (Corner.nextPosition root)) (cellAt (partitions.get root) cell) := by
  dsimp only [minima]
  rewrite [DependentVector.ofFn_get]
  exact CellPrograms.minima_original _ cell

/-- Projected preparations remain exact views over the original stored cell preparations and matrix equations. -/
@[expose] public def projected := DependentVector.ofFn fun root : Fin 3 =>
  CellPrograms.projections (banks.get root) (maps.get root) (map_retained root)

/-- Actual cells retain both their original corner occurrence and bounded radial cell index. -/
public abbrev Cell := (root : Fin 3) × Fin (partitions.get root).count

/-- The actual canonical word enumerates every retained radial cell in the original corner order. -/
@[expose] public def cells : List Cell := Primitive.wordCells (point := point)
  (starts := fun root : Fin 3 => root) (finishes := Corner.nextPosition) partitions word

/-- The exact original bounded-cell constructor remains the word's provenance. -/
public theorem cells_original : cells = Primitive.wordCells (point := point)
    (starts := fun root : Fin 3 => root) (finishes := Corner.nextPosition) partitions word := by rfl

/-- Read the same original programme at its retained corner/cell occurrence. -/
@[expose] public def program (cell : Cell) := (programs.get cell.1) cell.2

/-- Read the same saved productive head without another output factory. -/
@[expose] public def head (cell : Cell) := ((observations.get cell.1).get cell.2).output

/-- Read the same saved geometric observation without another sampler factory. -/
@[expose] public def view (cell : Cell) := ((observations.get cell.1).get cell.2).geometric

/-- The saved head belongs to its exact original programme. -/
private theorem head_original (cell : Cell) : head cell = (program cell).output :=
  ((observations.get cell.1).get cell.2).output_original

/-- The saved view belongs to its exact original programme. -/
private theorem view_original (cell : Cell) : view cell = (program cell).geometric :=
  ((observations.get cell.1).get cell.2).geometric_original

/-- Retain only the missing whole-cell output and geometric folds of the exact observed word. -/
@[expose] public def folds := (Sum.sumList (cells.map head), Sum.geometricList (cells.map view))

/-- The whole productive operand is the exact original programme output fold. -/
public theorem output_original : folds.1 = RefinementProgram.outputSum (cells.map program) := by
  have heads := Map.map_congr_left (function := head) (other := fun cell => (program cell).output)
    (values := cells) (fun cell _ => head_original cell)
  exact (congrArg Sum.sumList (heads.trans (Map.map_map (fun actual : RefinementProgram => actual.output)
    program cells).symm)).trans (RefinementProgram.outputSum_eq_sumList _).symm

/-- The whole geometric operand is the exact original programme sampling fold. -/
public theorem geometric_original : folds.2 = RefinementProgram.geometricSum (cells.map program) := by
  have rows (word : List Cell) : Sum.geometricList (word.map view) =
      RefinementProgram.geometricSum (word.map program) := by
    induction word with
    | nil => exact Sum.geometricList_nil
    | cons cell remaining retained =>
      exact (Sum.geometricList_cons _ _).trans (congrArg₂ GeometricApproximation.add (view_original cell) retained)
  exact rows cells

/-- The missing whole-cell factor consumes the exact saved individual observation controllers. -/
@[expose] public def foldCompared : NamedEquivalent folds.1.name (geometricNamed folds.2).name :=
  Sum.equivalent_geometric_ofHeadComparisons head view
    (fun cell => ((observations.get cell.1).get cell.2).comparison) cells folds.1 folds.2 rfl rfl

/-- Adopt the same original canonical source, period programme and whole period folds. -/
public abbrev canonical := Chords.Anchors.canonical

/-- The original period programme remains the actual shared retained period owner. -/
public abbrev periodProgram := Chords.Anchors.canonicalPeriod

/-- The original output and geometric period fold pair remains retained unchanged. -/
public abbrev period := Chords.Anchors.canonicalFolds

/-- The complete original period controller is adopted directly, without quarter/period factory replay. -/
public abbrev periodCompared := PhysicalSources.ComponentSources.periodCompared

/-- Genuine radial source admissions and the original closed path pay the signed canonical-period comparison.

The analytic primitive/cell theorem supplies the finite discrepancy. The
independent old scanners supply its count. Neither equal endpoints nor
crossing one substitutes for the source admission or its payment.
-/
@[expose] public def compared : NamedEquivalent folds.1.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact
      (Primitive.wordCrossings Normalized.scans word : Canonical)) period.1).name :=
  Primitive.closed_word_output_equivalent_ofComparisons canonical periodProgram rfl point
    (fun root : Fin 3 => root) Corner.nextPosition Corners.curves curve_original
    Corners.preparations Normalized.scans partitions maps restrictions minima
    map_original restriction_original minimum_original physical projected programs cell_admitted
    path cells cells_original folds.1 period.1 folds.2 period.2
    output_original geometric_original Chords.Anchors.canonicalOutput_original rfl
    foldCompared periodCompared

/-- The complete analytic period comparison keeps the old canonical controller and true source-cell inputs. -/
private theorem compared_original : compared =
    Primitive.closed_word_output_equivalent_ofComparisons canonical periodProgram rfl point
      (fun root : Fin 3 => root) Corner.nextPosition Corners.curves curve_original
      Corners.preparations Normalized.scans partitions maps restrictions minima
      map_original restriction_original minimum_original physical projected programs cell_admitted
      path cells cells_original folds.1 period.1 folds.2 period.2
      output_original geometric_original Chords.Anchors.canonicalOutput_original rfl
      foldCompared periodCompared := by rfl

end Coframe.Triangle.Raw.Radial.Canonical

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
