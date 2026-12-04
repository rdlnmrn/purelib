module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.PhysicalMissingCovered
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.PhysicalMissingCoveredChordSources
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.PhysicalMissingCoveredChordComparison
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.PhysicalMissingCoveredRadialCells

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Physical

import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Rat.Interval.Basic
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover.Chords
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Gaussian.Basic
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
namespace CellWord

/-- Cell indices retain their original chord occurrence and original bounded radial cell. -/
public abbrev Cell (root : Fin 2) := (index : Fin (leaves.get root).length) ×
  Fin ((RadialCells.parts.get root).get index).count

/-- Retain the ordered exhaustive radial cells of the actual original chord word. -/
@[expose] public def cells : DependentVector fun root : Fin 2 => List (Cell root) := .ofFn fun root =>
  Primitive.wordCells (point := fun point : Canonical => point)
    (starts := (chords.get root).first) (finishes := (chords.get root).last)
    (RadialCells.parts.get root) (Covered.positions.get root)

/-- The saved cell list keeps the exact original chord order and complete bounded rows. -/
public theorem cells_original (root : Fin 2) : cells.get root =
    Primitive.wordCells (point := fun point : Canonical => point)
      (starts := (chords.get root).first) (finishes := (chords.get root).last)
      (RadialCells.parts.get root) (Covered.positions.get root) := DependentVector.ofFn_get _ root

/-- Read the exact retained radial programme at its original paired index. -/
public def program (root : Fin 2) (cell : Cell root) :=
  ((RadialCells.programs.get root).get cell.1) cell.2

/-- Read the complete saved radial observation at its original paired index. -/
@[expose] public def observation (root : Fin 2) (cell : Cell root) :=
  ((RadialCells.observations.get root).get cell.1).get cell.2

/-- Read the saved productive field without repeating its programme output. -/
@[expose] public def head (root : Fin 2) (cell : Cell root) := (observation root cell).output

/-- Read the saved geometric field without repeating its sampling view. -/
@[expose] public def geometric (root : Fin 2) (cell : Cell root) := (observation root cell).geometric

/-- The original cell observation keeps its exact programme. -/
private theorem head_original (root : Fin 2) (cell : Cell root) :
    head root cell = (program root cell).output := (observation root cell).output_original

/-- Complete the ordered whole-cell fold from the same saved per-cell controller pointers once. -/
@[expose] public def folds : DependentVector fun root : Fin 2 =>
    Sum.ObservedFold (head root) (geometric root) (cells.get root) :=
  .ofFn fun root => Sum.observedFold (head root) (geometric root)
    (fun cell => (observation root cell).comparison) (cells.get root)

/-- The saved whole-cell productive fold keeps its actual programme-word provenance. -/
private theorem output_original (root : Fin 2) : (folds.get root).1 =
    RefinementProgram.outputSum ((cells.get root).map (program root)) := by
  have heads := Map.map_congr_left (function := head root)
    (other := fun cell => (program root cell).output) (values := cells.get root)
    (fun cell _ => head_original root cell)
  exact (folds.get root).2.2.property.1.trans ((congrArg Sum.sumList (heads.trans
    (Map.map_map (fun actual : RefinementProgram => actual.output) (program root)
      (cells.get root)).symm)).trans (RefinementProgram.outputSum_eq_sumList _).symm)

/-- The original leaf fold keeps the same chronological programme word. -/
private theorem leaf_output (root : Fin 2) : (leafFolds.get root).1 =
    RefinementProgram.outputSum ((Covered.positions.get root).map (leafProgram root)) := by
  have heads := Map.map_congr_left (function := leafHead root)
    (other := fun index => (leafProgram root index).output) (values := Covered.positions.get root)
    (fun index _ => ((leafObservations.get root).get index).output_original)
  exact (leafFolds.get root).2.2.property.1.trans ((congrArg Sum.sumList (heads.trans
    (Map.map_map (fun actual : RefinementProgram => actual.output) (leafProgram root)
      (Covered.positions.get root)).symm)).trans (RefinementProgram.outputSum_eq_sumList _).symm)

/-- The saved chord fold keeps the same original occurrence word and programmes. -/
private theorem chord_output (root : Fin 2) : (ChordSources.folds.get root).1 =
    RefinementProgram.outputSum ((Covered.positions.get root).map (ChordSources.program root)) := by
  have heads := Map.map_congr_left (function := ChordSources.head root)
    (other := fun index => (ChordSources.program root index).output) (values := Covered.positions.get root)
    (fun index _ => ((ChordSources.observations.get root).get index).output_original)
  exact (ChordSources.folds.get root).2.2.property.1.trans ((congrArg Sum.sumList (heads.trans
    (Map.map_map (fun actual : RefinementProgram => actual.output) (ChordSources.program root)
      (Covered.positions.get root)).symm)).trans (RefinementProgram.outputSum_eq_sumList _).symm)

/-- The paired comparison preserves both saved complete programme folds. -/
public abbrev Paired (root : Fin 2) := RefinementProgram.OutputSumComparison
  ((Covered.positions.get root).map (leafProgram root))
  ((Covered.positions.get root).map (ChordSources.program root))

/-- Compose only the saved leaf-to-chord factors, adopting both actual output folds. -/
public def pairedAt (root : Fin 2) : Paired root :=
  RefinementProgram.outputSum_map_compare_ofObservations (leafProgram root) (ChordSources.program root)
    (leafHead root) (ChordSources.head root)
    (fun index => ((leafObservations.get root).get index).output_original)
    (fun index => ((ChordSources.observations.get root).get index).output_original)
    (fun index => (ChordComparison.meanings.get root).get index) (Covered.positions.get root)
    (leafFolds.get root).1 (ChordSources.folds.get root).1 (leaf_output root) (chord_output root)

/-- Retain the missing whole paired relation once. -/
@[expose] public def paired : DependentVector Paired := .ofFn pairedAt

/-- The complete paired comparison retains both original supplied fold outputs. -/
public theorem paired_outputs (root : Fin 2) : (paired.get root).first = (leafFolds.get root).1 ∧
    (paired.get root).last = (ChordSources.folds.get root).1 := by
  rewrite [show paired.get root = pairedAt root from DependentVector.ofFn_get _ root]
  exact RefinementProgram.outputSum_map_compare_ofObservations_original ..

/-- Each row retains its same chord index and exhaustive original bounded cells. -/
public def row (root : Fin 2) (index : Fin (leaves.get root).length) : List (Cell root) :=
  List.ofFn fun cell => ⟨index, cell⟩

/-- The whole cell word is the actual ordered concatenation of the original rows. -/
private theorem cells_flat (root : Fin 2) : cells.get root =
    (Covered.positions.get root).flatMap (row root) :=
  (cells_original root).trans (Primitive.wordCells_eq _ _)

/-- Each saved row productive fold reads only its same original cell programmes. -/
private theorem row_output (root : Fin 2) (index : Fin (leaves.get root).length) :
    ((RadialCells.folds.get root).get index).1 =
      RefinementProgram.outputSum ((row root index).map (program root)) := by
  have actual := ((RadialCells.folds.get root).get index).2.2.property.1
  have enumeration : ((RadialCells.positions.get root).get index).map (RadialCells.output root index) =
      List.ofFn (RadialCells.output root index) :=
    (congrArg (fun values => values.map (RadialCells.output root index))
      (RadialCells.positions_original root index)).trans map_ofFn
  have word : (row root index).map (program root) =
      List.ofFn (fun cell => ((RadialCells.programs.get root).get index) cell) := map_ofFn
  exact actual.trans ((congrArg Sum.sumList enumeration).trans
    ((RefinementProgram.outputSum_ofFn_heads
      (fun cell => ((RadialCells.programs.get root).get index) cell)
      (fun cell => (((RadialCells.observations.get root).get index).get cell).output)
      (fun cell => (((RadialCells.observations.get root).get index).get cell).output_original)).trans
        (congrArg RefinementProgram.outputSum word).symm))

/-- The actual flattened fold retains the same chronological programme word. -/
private theorem flat_output (root : Fin 2) : (folds.get root).1 = RefinementProgram.outputSum
    (((Covered.positions.get root).flatMap (row root)).map (program root)) :=
  (output_original root).trans (congrArg (fun word => RefinementProgram.outputSum (word.map (program root)))
    (cells_flat root))

/-- The partition comparison retains the original chord word and its genuine flattened cells. -/
public abbrev Partition (root : Fin 2) := RefinementProgram.OutputSumComparison
  ((Covered.positions.get root).map (ChordSources.program root))
  (((Covered.positions.get root).flatMap (row root)).map (program root))

/-- Compose the saved chord-to-row factors through the two actual complete whole folds. -/
public def partitionAt (root : Fin 2) : Partition root :=
  RefinementProgram.outputSum_flatMap_compare_ofObservations (ChordSources.program root) (row root) (program root)
    (ChordSources.head root) (head root)
    (fun index => ((ChordSources.observations.get root).get index).output_original)
    (head_original root) (fun index => ((RadialCells.folds.get root).get index).1) (row_output root)
    (fun index => (RadialCells.meanings.get root).get index) (Covered.positions.get root)
    (ChordSources.folds.get root).1 (folds.get root).1 (chord_output root) (flat_output root)

/-- Retain each missing complete flattened partition comparison before endpoint reading. -/
@[expose] public def partitions : DependentVector Partition := .ofFn partitionAt

/-- The partition tuple keeps both original supplied productive folds literally. -/
public theorem partition_outputs (root : Fin 2) : (partitions.get root).first = (ChordSources.folds.get root).1 ∧
    (partitions.get root).last = (folds.get root).1 := by
  rewrite [show partitions.get root = partitionAt root from DependentVector.ofFn_get _ root]
  exact RefinementProgram.outputSum_flatMap_compare_ofObservations_original ..

end CellWord

end Covered

end Jacobian.Boundary.SurfaceReference.Triangle.Physical.Missing

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

end
