module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.PhysicalMissingCovered
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.PhysicalMissingCoveredChordSources

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Physical

import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Rat.Interval.Basic
import Purelib.RationalFunctions.Curve.Turning.Program
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Rat.Geometric.Contraction
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover.Chords
import Purelib.Data.List.OfFn.Basic
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Data.Vector.Dependent.Rows
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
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
open Purelib.Data.Vector.DependentVector (ofFn_vectorOfFn_get)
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
namespace RadialCells

open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial

/-- The radial partitions retain each same original physical chord occurrence. -/
@[expose] public def Parts (root : Fin 2) := DependentVector fun index : Fin (leaves.get root).length =>
  AxisPartition 0 1 (Line.Radial.cuts ((chords.get root).first index) ((chords.get root).last index))

/-- Construct only the missing exact axis partitions of the two retained chord words. -/
@[expose] public def parts : DependentVector Parts := .ofFn fun root => .ofFn fun index =>
  Line.Radial.partition ((chords.get root).first index) ((chords.get root).last index)

/-- The original chord ceiling is the true sum of the same two Gaussian endpoint norms. -/
private theorem ceiling_original (root : Fin 2) (index : Fin (leaves.get root).length) :
    (ChordSources.ceilings.get root).get index =
      ((chords.get root).first index).normSq + ((chords.get root).last index).normSq := by
  apply (ChordSources.ceiling_original root index).trans
  let first := (chords.get root).first index
  let last := (chords.get root).last index
  change (first.re * first.re + 1 * first.im * first.im) +
    (last.re * last.re + 1 * last.im * last.im) =
      (first.re * first.re + first.im * first.im) + (last.re * last.re + last.im * last.im)
  ring1

/-- The radial source adopts the same already saved chord reciprocal. -/
private theorem reciprocal_original (root : Fin 2) (index : Fin (leaves.get root).length) :
    (ChordSources.reciprocals.get root).get index = ((ChordSources.ceilings.get root).get index)⁻¹ := by
  dsimp only [ChordSources.reciprocals]
  exact ofFn_vectorOfFn_get (lengthAt := fun row => (leaves.get row).length) _ root index

/-- The radial source adopts the same actual parameter-one chord contraction schedule. -/
private theorem block_original (root : Fin 2) (index : Fin (leaves.get root).length) :
    (ChordSources.blocks.get root).get index =
      Contraction.block ((chords.get root).minima index) ((ChordSources.ceilings.get root).get index) := by
  have original : (ChordSources.blocks.get root).get index =
      Contraction.block (min 1 (1 : Rational) * (chords.get root).minima index)
        ((ChordSources.ceilings.get root).get index) := by
    dsimp only [ChordSources.blocks]
    exact ofFn_vectorOfFn_get (lengthAt := fun row => (leaves.get row).length) _ root index
  exact original.trans (congrArg (fun floor => Contraction.block floor
    ((ChordSources.ceilings.get root).get index)) (by
      rewrite [show min 1 (1 : Rational) = 1 by decide]
      exact Fraction.Field.one_mul _))

/-- The original radial cell tuple keeps the same chord, endpoints, partition and angular parameter. -/
@[expose] public def Cells (root : Fin 2) (index : Fin (leaves.get root).length) :=
  CellPrograms ((chords.get root).curves index) ((chords.get root).first index) ((chords.get root).last index)
    1 ((parts.get root).get index)

/-- Genuine retained chord bounds construct only the missing radial source cells and their saved heads. -/
public def bankAt (root : Fin 2) (index : Fin (leaves.get root).length) : Cells root index :=
  ((chords.get root).source index).halfPlane_segment_cellPrograms ((chords.get root).cell index)
    ((chords.get root).first index) ((chords.get root).last index)
    ((chords.get root).first_point index) ((chords.get root).last_point index) (ChordSources.domain root index)
    ((chords.get root).curves index) ((chords.get root).curves_original index)
    ((chords.get root).preparations.get index) ((chords.get root).pivots index)
    ((chords.get root).pivots_source index) ((chords.get root).minima index)
    ((ChordSources.ceilings.get root).get index) ((chords.get root).minima_source index) (ceiling_original root index)
    ((ChordSources.reciprocals.get root).get index) ((ChordSources.blocks.get root).get index)
    (reciprocal_original root index) (block_original root index) ((parts.get root).get index)
    ⟨(chords.get root).curves index, rfl⟩

/-- Retain each genuinely new radial source cell row once before any observed reader. -/
@[expose] public def banks : DependentVector fun root : Fin 2 => DependentVector (Cells root) :=
  .ofFn fun root => .ofFn (bankAt root)

/-- The saved complete radial row is the same geometry-and-cache constructor. -/
private theorem bank_original (root : Fin 2) (index : Fin (leaves.get root).length) :
    (banks.get root).get index = bankAt root index := by
  dsimp only [banks]
  rewrite [DependentVector.ofFn_get]
  exact DependentVector.ofFn_get _ index

/-- Materialize only original stored column getters, retaining all six actual cache families. -/
@[expose] public def tables : DependentVector fun root : Fin 2 => CellPrograms.Tables (banks.get root) :=
  .ofFn fun root => CellPrograms.Tables.prepare (banks.get root) none
    (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none)

/-- Read the same original programmes through the saved actual table columns. -/
@[expose] public def programs := DependentVector.ofFn fun root : Fin 2 =>
  CellPrograms.Tables.programs (banks.get root) (tables.get root)

/-- The programme reader adopts the actual original stored radial programme. -/
private theorem program_original (root : Fin 2) (index : Fin (leaves.get root).length)
    (cell : Fin ((parts.get root).get index).count) :
    ((programs.get root).get index) cell = CellPrograms.program ((banks.get root).get index) cell := by
  dsimp only [programs]
  rewrite [DependentVector.ofFn_get]
  exact (congrArg (fun row => row cell)
    (CellPrograms.Tables.programs_original (banks.get root) (tables.get root) index)).trans
      (CellPrograms.programs_get _ cell)

/-- Adopt the original already completed radial heads as one retained column view. -/
public def heads := DependentVector.ofFn fun root : Fin 2 => DependentVector.ofFn fun index =>
  CellPrograms.heads ((banks.get root).get index)

/-- Every adopted head remains its same exact original programme output. -/
public theorem head_original (root : Fin 2) (index : Fin (leaves.get root).length)
    (cell : Fin ((parts.get root).get index).count) :
    ((heads.get root).get index) cell = (((programs.get root).get index) cell).output := by
  dsimp only [heads]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get, program_original]
  exact (CellPrograms.heads_original _ cell).trans
    (congrArg (fun program : RefinementProgram => program.output) (CellPrograms.programs_get _ cell))

/-- Cache only missing sampling views of those exact already retained radial programmes. -/
public def views := DependentVector.ofFn fun root : Fin 2 => DependentVector.ofFn fun index =>
  vectorOfFn fun cell => (((programs.get root).get index) cell).geometric

/-- Each saved geometric view keeps its original programme owner. -/
public theorem view_original (root : Fin 2) (index : Fin (leaves.get root).length)
    (cell : Fin ((parts.get root).get index).count) :
    ((views.get root).get index) cell = (((programs.get root).get index) cell).geometric := by
  dsimp only [views]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  exact vectorOfFn_apply _ cell

/-- Observation indices retain both the actual original leaf and bounded radial cell occurrence. -/
@[expose] public def Observations (root : Fin 2) (index : Fin (leaves.get root).length) :=
  DependentVector fun cell : Fin ((parts.get root).get index).count =>
    (((programs.get root).get index) cell).Observation

/-- Complete only absent radial comparisons, adopting every same stored head and sampling view. -/
@[expose] public def observations : DependentVector fun root : Fin 2 => DependentVector (Observations root) :=
  .ofFn fun root => .ofFn fun index => .ofFn fun cell =>
    let program := ((programs.get root).get index) cell
    let head := ((heads.get root).get index) cell
    let view := ((views.get root).get index) cell
    let compared := Program.Comparison.output_equivalent_geometric_ofObservations program head view
      (head_original root index cell) (view_original root index cell)
    RefinementProgram.Observation.ofCaches program head view (head_original root index cell)
      (view_original root index cell) compared rfl

/-- The physical preparations are the original radial cell caches exposed by their retained table. -/
private def physical := DependentVector.ofFn fun root : Fin 2 =>
  CellPrograms.Tables.physicals (banks.get root) (tables.get root)

/-- Each original radial programme admits its same retained physical preparation. -/
private theorem admitted (root : Fin 2) (index : Fin (leaves.get root).length)
    (cell : Fin ((parts.get root).get index).count) :
    (((programs.get root).get index) cell).Admits
      ((((physical.get root).get index).get cell).turningCoefficient 1) := by
  dsimp only [programs, physical]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  exact CellPrograms.Tables.programs_admitted (banks.get root) (tables.get root) index cell

/-- Every cell retains its original exhaustive bounded partition position. -/
@[expose] public def positions := DependentVector.ofFn fun root : Fin 2 => DependentVector.ofFn fun index =>
  List.ofFn (fun cell : Fin ((parts.get root).get index).count => cell)

/-- The original partition order is retained literally. -/
public theorem positions_original (root : Fin 2) (index : Fin (leaves.get root).length) :
    (positions.get root).get index = List.ofFn (fun cell : Fin ((parts.get root).get index).count => cell) := by
  dsimp only [positions]
  rewrite [DependentVector.ofFn_get]
  exact DependentVector.ofFn_get _ index

/-- Read each completed cell observation's actual original head. -/
@[expose] public def output (root : Fin 2) (index : Fin (leaves.get root).length)
    (cell : Fin ((parts.get root).get index).count) := (((observations.get root).get index).get cell).output

/-- Read each completed cell observation's actual original sampling view. -/
@[expose] public def geometric (root : Fin 2) (index : Fin (leaves.get root).length)
    (cell : Fin ((parts.get root).get index).count) := (((observations.get root).get index).get cell).geometric

/-- Cache each ordered cell fold with its complete original observation controllers. -/
@[expose] public def folds : DependentVector fun root : Fin 2 => DependentVector fun index =>
    Sum.ObservedFold (output root index) (geometric root index) ((positions.get root).get index) :=
  .ofFn fun root => .ofFn fun index => Sum.observedFold (output root index) (geometric root index)
    (fun cell => (((observations.get root).get index).get cell).comparison) ((positions.get root).get index)

/-- Programme words retain the actual saved radial cell order. -/
private def words := DependentVector.ofFn fun root : Fin 2 => DependentVector.ofFn fun index =>
  ((positions.get root).get index).map (fun cell => ((programs.get root).get index) cell)

/-- The saved word is exactly the original cell occurrence map. -/
private theorem word_original (root : Fin 2) (index : Fin (leaves.get root).length) :
    ((positions.get root).get index).map (fun cell => ((programs.get root).get index) cell) =
      (words.get root).get index := by
  dsimp only [words]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  rfl

/-- The saved word exhausts precisely the original bounded partition cells. -/
private theorem word_enumeration (root : Fin 2) (index : Fin (leaves.get root).length) :
    (words.get root).get index = List.ofFn (fun cell => ((programs.get root).get index) cell) := by
  rewrite [← word_original, positions_original]
  exact map_ofFn

/-- Whole-to-row factors retain the original chord and its genuine cell fold. -/
@[expose] public def Meaning (root : Fin 2) (index : Fin (leaves.get root).length) :=
  NamedEquivalent ((ChordSources.observations.get root).get index).output.name
    ((folds.get root).get index).1.name

/-- Original whole and cell admissions derive the partition payment through their exact saved observations. -/
public def compareAt (root : Fin 2) (index : Fin (leaves.get root).length) : Meaning root index :=
  ((chords.get root).preparations.get index).partition_output_equivalent_ofObservedFold 1
    ((parts.get root).get index) (cellAt ((parts.get root).get index)) (fun _ => rfl)
    ((physical.get root).get index) (ChordSources.program root index) (ChordSources.admitted root index)
    (fun cell => ((programs.get root).get index) cell) (admitted root index)
    ((positions.get root).get index) ((words.get root).get index) (word_original root index)
    (word_enumeration root index) ((ChordSources.observations.get root).get index)
    (fun cell => ((observations.get root).get index).get cell) ((folds.get root).get index)

/-- Cache each genuinely paid chord-to-cell relation once. -/
@[expose] public def meanings : DependentVector fun root : Fin 2 => DependentVector (Meaning root) :=
  .ofFn fun root => .ofFn (compareAt root)

/-- The retained partition factor has its same complete observed constructor. -/
private theorem meaning_original (root : Fin 2) (index : Fin (leaves.get root).length) :
    (meanings.get root).get index = compareAt root index := by
  dsimp only [meanings]
  rewrite [DependentVector.ofFn_get]
  exact DependentVector.ofFn_get _ index

end RadialCells

end Covered

end Jacobian.Boundary.SurfaceReference.Triangle.Physical.Missing

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

end
