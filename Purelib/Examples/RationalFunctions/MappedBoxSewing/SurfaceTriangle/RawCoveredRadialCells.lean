module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.RawNormalized
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.RawCovered
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.RawCoveredChordPaths

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Raw

import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
public import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Rat.Interval.Basic
import Purelib.RationalFunctions.Curve.Turning.Program
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Rat.Geometric.Contraction
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover.Chords
import Purelib.Data.List.OfFn.Basic
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Data.Vector.Dependent.Rows
public import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Integration.Program.Gaussian.Admission.Restriction
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Gaussian.Norm.Sum.Basic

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
namespace Raw.Covered.RadialCells

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.DependentVector (ofFn_vectorOfFn_get)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)
open Purelib.Data.List.OfFn.Basic

/-- Each radial partition row retains the same original strict-leaf endpoint chord index. -/
public abbrev PartitionRow (root : Fin 3) := DependentVector fun index : Fin (Covered.leaves.get root).length =>
  AxisPartition 0 1 (Line.Radial.cuts ((ChordPaths.geometry.get root).first index)
    ((ChordPaths.geometry.get root).last index))

/-- Construct only the missing axis partitions of the same retained endpoint chords. -/
@[expose] public def partitions : DependentVector PartitionRow := .ofFn fun root => .ofFn fun index =>
  Line.Radial.partition ((ChordPaths.geometry.get root).first index) ((ChordPaths.geometry.get root).last index)

/-- Every partition keeps its complete original endpoint-table constructor. -/
private theorem partition_original (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    (partitions.get root).get index = Line.Radial.partition
      ((ChordPaths.geometry.get root).first index) ((ChordPaths.geometry.get root).last index) := by
  dsimp only [partitions]
  rewrite [DependentVector.ofFn_get]
  exact DependentVector.ofFn_get _ index

/-- The saved same-parameter chord ceiling is exactly the original two Gaussian endpoint norms. -/
private theorem ceiling_original (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    (ChordPaths.ceilings.get root).get index =
      ((ChordPaths.geometry.get root).first index).normSq + ((ChordPaths.geometry.get root).last index).normSq := by
  apply (ChordPaths.ceiling_original root index).trans
  let first := (ChordPaths.geometry.get root).first index
  let last := (ChordPaths.geometry.get root).last index
  change (first.re * first.re + 1 * first.im * first.im) +
    (last.re * last.re + 1 * last.im * last.im) =
      (first.re * first.re + first.im * first.im) + (last.re * last.re + last.im * last.im)
  ring1

/-- The already retained chord reciprocal is reused by every missing radial source cell. -/
public theorem reciprocal_original (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    (ChordPaths.reciprocals.get root).get index = ((ChordPaths.ceilings.get root).get index)⁻¹ := by
  dsimp only [ChordPaths.reciprocals]
  exact ofFn_vectorOfFn_get
    (lengthAt := fun row => (Covered.leaves.get row).length) _ root index

/-- The original parameter-one contraction schedule retains the same strict endpoint floor and ceiling. -/
private theorem block_original (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    (ChordPaths.blocks.get root).get index = Purelib.Data.Rat.Geometric.Contraction.block
      ((ChordPaths.geometry.get root).minima index) ((ChordPaths.ceilings.get root).get index) := by
  have original : (ChordPaths.blocks.get root).get index = Purelib.Data.Rat.Geometric.Contraction.block
      (min 1 (1 : Rational) * (ChordPaths.geometry.get root).minima index)
      ((ChordPaths.ceilings.get root).get index) := by
    dsimp only [ChordPaths.blocks]
    exact ofFn_vectorOfFn_get
      (lengthAt := fun row => (Covered.leaves.get row).length) _ root index
  have unit : min 1 (1 : Rational) * (ChordPaths.geometry.get root).minima index =
      (ChordPaths.geometry.get root).minima index := by
    rewrite [show min 1 (1 : Rational) = 1 by decide]
    ring1
  exact original.trans (congrArg (fun minimum => Purelib.Data.Rat.Geometric.Contraction.block minimum
    ((ChordPaths.ceilings.get root).get index)) unit)

/-- The existing cell tuple retains its original curve, physical chord, radial partition and source parameter. -/
public abbrev Cells (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :=
  CellPrograms ((ChordPaths.geometry.get root).curves index) ((ChordPaths.geometry.get root).first index)
    ((ChordPaths.geometry.get root).last index) 1 ((partitions.get root).get index)

/-- Genuine old strict-cell endpoint bounds construct only missing radial source rows and completed heads. -/
public def bankAt (root : Fin 3) (index : Fin (Covered.leaves.get root).length) : Cells root index :=
  ((ChordPaths.geometry.get root).source index).halfPlane_segment_cellPrograms
    ((ChordPaths.geometry.get root).cell index)
    ((ChordPaths.geometry.get root).first index) ((ChordPaths.geometry.get root).last index)
    ((ChordPaths.geometry.get root).first_point index) ((ChordPaths.geometry.get root).last_point index)
    (ChordPaths.domain root index) ((ChordPaths.geometry.get root).curves index)
    ((ChordPaths.geometry.get root).curves_original index) ((ChordPaths.geometry.get root).preparations.get index)
    ((ChordPaths.geometry.get root).pivots index) ((ChordPaths.geometry.get root).pivots_source index)
    ((ChordPaths.geometry.get root).minima index) ((ChordPaths.ceilings.get root).get index)
    ((ChordPaths.geometry.get root).minima_source index) (ceiling_original root index)
    ((ChordPaths.reciprocals.get root).get index) ((ChordPaths.blocks.get root).get index)
    (reciprocal_original root index) (block_original root index) ((partitions.get root).get index)
    ⟨(ChordPaths.geometry.get root).curves index, rfl⟩

/-- Actual radial source row types retain every original root and strict-leaf index. -/
public abbrev BankRow (root : Fin 3) := DependentVector (Cells root)

/-- Retain the missing radial preparations, matrices, floors, programmes and completed output heads once. -/
@[expose] public def banks : DependentVector BankRow := .ofFn fun root => .ofFn (bankAt root)

/-- Each actual saved radial row keeps its complete original geometry-derived constructor. -/
private theorem bank_original (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    (banks.get root).get index = bankAt root index := by
  dsimp only [banks]
  rewrite [DependentVector.ofFn_get]
  exact DependentVector.ofFn_get _ index

/-- Cache the actual already stored source programme pointers without rebuilding rational models. -/
@[expose] public def programs := DependentVector.ofFn fun root : Fin 3 => DependentVector.ofFn fun index =>
  CellPrograms.programs ((banks.get root).get index)

/-- Cache the already completed radial head pointers without invoking any programme-output factory. -/
public def heads := DependentVector.ofFn fun root : Fin 3 => DependentVector.ofFn fun index =>
  CellPrograms.heads ((banks.get root).get index)

/-- The saved programme getter returns the original cell's stored programme. -/
private theorem program_original (root : Fin 3) (index : Fin (Covered.leaves.get root).length)
    (cell : Fin ((partitions.get root).get index).count) :
    ((programs.get root).get index) cell = CellPrograms.program ((banks.get root).get index) cell := by
  dsimp only [programs]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  exact CellPrograms.programs_get _ cell

/-- Each saved head is the actual original already completed cell-programme output. -/
public theorem head_original (root : Fin 3) (index : Fin (Covered.leaves.get root).length)
    (cell : Fin ((partitions.get root).get index).count) :
    ((heads.get root).get index) cell = (((programs.get root).get index) cell).output := by
  dsimp only [heads, programs]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get, DependentVector.ofFn_get, DependentVector.ofFn_get]
  exact CellPrograms.heads_original _ cell

/-- Only the missing geometric views are computed for the same retained original radial programmes. -/
public def views := DependentVector.ofFn fun root : Fin 3 => DependentVector.ofFn fun index =>
  vectorOfFn fun cell => (((programs.get root).get index) cell).geometric

/-- The saved view keeps its original stored radial programme owner. -/
public theorem view_original (root : Fin 3) (index : Fin (Covered.leaves.get root).length)
    (cell : Fin ((partitions.get root).get index).count) :
    ((views.get root).get index) cell = (((programs.get root).get index) cell).geometric := by
  dsimp only [views]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  exact vectorOfFn_apply _ cell

/-- Observation rows retain the same original radial programme indices. -/
public abbrev ObservationRow (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :=
  DependentVector fun cell : Fin ((partitions.get root).get index).count =>
    (((programs.get root).get index) cell).Observation

/-- Adopt the stored original radial heads and new views, completing only their missing comparison factors. -/
@[expose]
public def observations : DependentVector fun root => DependentVector (ObservationRow root) := .ofFn fun root =>
  .ofFn fun index => .ofFn fun cell =>
    let compared := Comparison.output_equivalent_geometric_ofObservations (((programs.get root).get index) cell)
      (((heads.get root).get index) cell) (((views.get root).get index) cell)
      (head_original root index cell) (view_original root index cell)
    RefinementProgram.Observation.ofCaches (((programs.get root).get index) cell)
      (((heads.get root).get index) cell) (((views.get root).get index) cell)
      (head_original root index cell) (view_original root index cell) compared rfl

/-- Every retained complete radial observation adopts the original stored output and the one missing factor. -/
private theorem observation_original (root : Fin 3) (index : Fin (Covered.leaves.get root).length)
    (cell : Fin ((partitions.get root).get index).count) :
    ((observations.get root).get index).get cell =
      RefinementProgram.Observation.ofCaches (((programs.get root).get index) cell)
        (((heads.get root).get index) cell) (((views.get root).get index) cell)
        (head_original root index cell) (view_original root index cell)
        (Comparison.output_equivalent_geometric_ofObservations (((programs.get root).get index) cell)
          (((heads.get root).get index) cell) (((views.get root).get index) cell)
          (head_original root index cell) (view_original root index cell)) rfl := by
  dsimp only [observations]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  exact DependentVector.ofFn_get _ cell

/-- The original physical cell preparations are materialized as views over the same saved tuple. -/
@[expose] public def physical := DependentVector.ofFn fun root : Fin 3 => DependentVector.ofFn fun index =>
  CellPrograms.physicals ((banks.get root).get index)

/-- Every physical cell entry returns the original stored whole preparation. -/
private theorem physical_original (root : Fin 3) (index : Fin (Covered.leaves.get root).length)
    (cell : Fin ((partitions.get root).get index).count) :
    ((physical.get root).get index).get cell = CellPrograms.physical ((banks.get root).get index) cell := by
  dsimp only [physical]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  exact CellPrograms.physicals_get _ cell

/-- Genuine radial admissions refer to the exact saved cell programmes and physical preparation views. -/
public theorem admitted (root : Fin 3) (index : Fin (Covered.leaves.get root).length)
    (cell : Fin ((partitions.get root).get index).count) :
    (((programs.get root).get index) cell).Admits
      ((((physical.get root).get index).get cell).turningCoefficient 1) := by
  rewrite [program_original, physical_original]
  exact CellPrograms.admitted _ cell

/-- Original bounded cell indices are retained in their genuine exhaustive partition order. -/
@[expose] public def positions := DependentVector.ofFn fun root : Fin 3 => DependentVector.ofFn fun index =>
  List.ofFn (fun cell : Fin ((partitions.get root).get index).count => cell)

/-- The retained cell word has exactly the original finite partition enumeration. -/
public theorem positions_original (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    (positions.get root).get index = List.ofFn (fun cell : Fin ((partitions.get root).get index).count => cell) := by
  dsimp only [positions]
  rewrite [DependentVector.ofFn_get]
  exact DependentVector.ofFn_get _ index

/-- Ordered programme words read only the saved original per-cell programme pointers. -/
private def words := DependentVector.ofFn fun root : Fin 3 => DependentVector.ofFn fun index =>
  ((positions.get root).get index).map (fun cell => ((programs.get root).get index) cell)

/-- The cached word is its actual retained occurrence map. -/
private theorem word_original (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    ((positions.get root).get index).map (fun cell => ((programs.get root).get index) cell) =
      (words.get root).get index := by
  dsimp only [words]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  rfl

/-- The saved programme word is the exact ordered partition word used by the original finite telescope. -/
private theorem word_enumeration (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    (words.get root).get index = List.ofFn (fun cell => ((programs.get root).get index) cell) := by
  rewrite [← word_original, positions_original]
  exact map_ofFn

/-- Each read returns the saved actual cell output rather than invoking its programme's output operation. -/
@[expose] public def output (root : Fin 3) (index : Fin (Covered.leaves.get root).length)
    (cell : Fin ((partitions.get root).get index).count) := ((observations.get root).get index).get cell |>.output

/-- Each read returns the saved actual cell geometric observation. -/
public def geometric (root : Fin 3) (index : Fin (Covered.leaves.get root).length)
    (cell : Fin ((partitions.get root).get index).count) := ((observations.get root).get index).get cell |>.geometric

/-- Cache only absent ordered whole-cell output and geometric folds from the same retained observations. -/
@[expose] public def folds := DependentVector.ofFn fun root : Fin 3 => DependentVector.ofFn fun index =>
  (Sum.sumList (((positions.get root).get index).map (output root index)),
    Sum.geometricList (((positions.get root).get index).map (geometric root index)))

/-- The actual output fold preserves the same saved chronological head word. -/
public theorem output_original (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    ((folds.get root).get index).1 = Sum.sumList
      (((positions.get root).get index).map (output root index)) := by
  dsimp only [folds]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  rfl

/-- The actual geometric fold preserves the same saved chronological geometric word. -/
private theorem geometric_original (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    ((folds.get root).get index).2 = Sum.geometricList
      (((positions.get root).get index).map (geometric root index)) := by
  dsimp only [folds]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  rfl

/-- The whole-cell factor retains both original complete fold fields. -/
private def FoldMeaning (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :=
  NamedEquivalent ((folds.get root).get index).1.name ((folds.get root).get index).2.toApproximation.toNamed

/-- Complete only missing fold factors from the same supplied cell observation controllers. -/
private def foldMeaningAt (root : Fin 3) (index : Fin (Covered.leaves.get root).length) : FoldMeaning root index :=
  Sum.equivalent_geometric_ofHeadComparisons (output root index) (geometric root index)
    (fun cell => (((observations.get root).get index).get cell).comparison) ((positions.get root).get index)
    ((folds.get root).get index).1 ((folds.get root).get index).2
    (output_original root index) (geometric_original root index)

/-- Retain each completed whole-cell factor before any chord-to-word comparison consumer. -/
private def foldMeanings : DependentVector fun root => DependentVector (FoldMeaning root) :=
  .ofFn fun root => .ofFn (foldMeaningAt root)

/-- Every fold factor keeps its exact supplied-observation algorithm and true ordered folds. -/
private theorem fold_meaning_original (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    (foldMeanings.get root).get index = Sum.equivalent_geometric_ofHeadComparisons
      (output root index) (geometric root index)
      (fun cell => (((observations.get root).get index).get cell).comparison) ((positions.get root).get index)
      ((folds.get root).get index).1 ((folds.get root).get index).2
      (output_original root index) (geometric_original root index) := by
  dsimp only [foldMeanings]
  rewrite [DependentVector.ofFn_get]
  exact DependentVector.ofFn_get _ index

/-- Actual stored programme budgets determine the original finite partition payment. -/
private def payment (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :=
  RefinementProgram.Admits.restrictionScale ((ChordPaths.sources.get root).get index).program.errorScale
    ((words.get root).get index)

/-- The exact original programme error allowance gives a nonnegative payment. -/
private theorem payment_nonnegative (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    0 ≤ payment root index := RefinementProgram.Admits.restrictionScale_nonneg _
      ((ChordPaths.sources.get root).get index).program.errorScale_nonneg _

/-- Genuine original affine partition tangents bound the same saved whole-chord and ordered-cell programme samples. -/
private theorem sample_le (root : Fin 3) (index : Fin (Covered.leaves.get root).length) (stage : Nat) :
    normSq ((((ChordPaths.sources.get root).get index).program.model stage).integralSample -
      gaussianSum (((words.get root).get index).map fun actual => (actual.model stage).integralSample)) ≤
        quarterRadius (payment root index) stage := by
  have actual := ((ChordPaths.geometry.get root).preparations.get index).partition_sample_le 1
    ((partitions.get root).get index) (cellAt ((partitions.get root).get index)) (fun _ => rfl)
    ((physical.get root).get index) ((ChordPaths.sources.get root).get index).program
    (ChordPaths.admitted root index) (fun cell => ((programs.get root).get index) cell) (admitted root index) stage
  rewrite [← word_enumeration root index, RefinementProgram.geometricSum_sample_eq_gaussianSum] at actual
  exact actual

/-- Paid chord meanings retain the old complete whole observer and actual new cell output fold. -/
@[expose] public def Meaning (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :=
  NamedEquivalent ((ChordPaths.observations.get root).get index).output.name ((folds.get root).get index).1.name

/-- Pay the true partition discrepancy using the saved original whole and cell-fold controllers in original order. -/
public def compareAt (root : Fin 3) (index : Fin (Covered.leaves.get root).length) : Meaning root index :=
  RefinementProgram.whole_word_output_equivalent_ofObservations ((ChordPaths.sources.get root).get index).program
    (fun cell => ((programs.get root).get index) cell) ((positions.get root).get index) ((words.get root).get index)
    (word_original root index) (output root index) (geometric root index)
    (fun cell => (((observations.get root).get index).get cell).output_original)
    (fun cell => (((observations.get root).get index).get cell).geometric_original)
    ((ChordPaths.observations.get root).get index).output ((folds.get root).get index).1
    ((ChordPaths.observations.get root).get index).geometric ((folds.get root).get index).2
    ((ChordPaths.observations.get root).get index).output_original
    ((ChordPaths.observations.get root).get index).geometric_original
    (output_original root index) (geometric_original root index)
    (fun cell => (((observations.get root).get index).get cell).comparison)
    (fun cell => (((observations.get root).get index).get cell).comparison_original)
    ((ChordPaths.observations.get root).get index).comparison
    ((ChordPaths.observations.get root).get index).comparison_original
    ((foldMeanings.get root).get index) (fold_meaning_original root index)
    (payment root index) (payment_nonnegative root index) (sample_le root index)

/-- Retain each genuinely paid chord-to-cell relation once outside later canonical consumers. -/
@[expose] public def meanings : DependentVector fun root => DependentVector (Meaning root) :=
  .ofFn fun root => .ofFn (compareAt root)

/-- The complete paid relation keeps its original sample-bound and both supplied controller owners. -/
private theorem meaning_original (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    (meanings.get root).get index = compareAt root index := by
  dsimp only [meanings]
  rewrite [DependentVector.ofFn_get]
  exact DependentVector.ofFn_get _ index

end Raw.Covered.RadialCells

end Jacobian.Boundary.SurfaceReference.Triangle

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
