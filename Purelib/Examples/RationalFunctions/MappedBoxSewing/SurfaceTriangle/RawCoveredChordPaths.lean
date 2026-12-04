module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.RawNormalized
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.RawCovered

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Raw

import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
public import Purelib.RationalFunctions.Curve.Turning
public import Purelib.Data.Rat.Interval.Basic
public import Purelib.RationalFunctions.Curve.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding
public import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Integration.Program.Comparison
public import Purelib.Data.Rat.Geometric.Contraction
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover.Chords
import Purelib.Data.Vector.Dependent.Rows
public import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
public import Purelib.RationalFunctions.Curve.Canonical.Line.Program
public import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Polynomial.Ascending.Rational.Reciprocal
import Purelib.Polynomial.Ascending.Rational.Basic
public import Purelib.RationalFunctions.Ascending.Rational.Basic
public import Purelib.Data.Gaussian.Basic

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
namespace Raw.Covered.ChordPaths

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.DependentVector (ofFn_vectorOfFn_get ofFn_ofFn_get)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Geometric
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial.Ascending
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources (Chords)

/-- The same original polynomial curve is defined on every retained physical source leaf. -/
public theorem domain (root : Fin 3) (index : Fin (Covered.leaves.get root).length) (time : Rational)
    (_inside : ((Covered.leaves.get root)[index.val]'index.isLt).1.Contains time) :
    (Corners.curves.get root).denominatorAt time ≠ 0 := Corners.defined root time

/-- Each chord bank retains its exact original cover-source parent and leaf occurrence indices. -/
@[expose] public def Geometry (root : Fin 3) := Chords (Covered.banks.get root)

/-- Construct only missing shared endpoint chords and their independent scans from the original strict covers. -/
@[expose] public def geometry : DependentVector Geometry :=
  .ofFn fun root => Chords.prepare (Covered.banks.get root) (domain root)

/-- Every complete chord bank has the same original finite geometry constructor and source parent. -/
private theorem geometry_original (root : Fin 3) : geometry.get root =
    Chords.prepare (Covered.banks.get root) (domain root) := DependentVector.ofFn_get _ root

/-- Each saved first chord point is the actual original curve value at its strict-leaf start. -/
private theorem initial_point (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    (geometry.get root).first index =
      (Corners.curves.get root).point ((Covered.leaves.get root)[index.val]'index.isLt).1.lower :=
  (geometry.get root).first_point index

/-- Each saved terminal chord point is the actual original curve value at its strict-leaf finish. -/
private theorem terminal_point (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    (geometry.get root).last index =
      (Corners.curves.get root).point ((Covered.leaves.get root)[index.val]'index.isLt).1.upper :=
  (geometry.get root).last_point index

/-- The retained source preparation view keeps the original restricted edge, with no preparation factory replay. -/
private theorem source_edge (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    ((geometry.get root).source index).edge = ((Covered.banks.get root).pieces.get index).edge :=
  (geometry.get root).source_edge index

/-- The new independent chord word has exactly the original independent whole-scan crossing count. -/
private theorem crossings (root : Fin 3) :
    ((geometry.get root).positions.map fun index =>
      ((geometry.get root).comparisons.get index).traversal.crossings).foldr Int.add 0 =
        (Normalized.scans.get root).traversal.crossings :=
  (geometry.get root).crossings (Normalized.scans.get root) rfl rfl (domain root)

/-- The actual original whole winding and endpoint cut give the same retained signed chord count. -/
private theorem cut_count (root : Fin 3) :
    ((geometry.get root).positions.map fun index =>
      ((geometry.get root).comparisons.get index).traversal.crossings).foldr Int.add 0 =
        (Normalized.scans.get root).traversal.turn.winding +
          Direction.branchCarry (Normalized.scans.get root).traversal.initial.direction
            (Normalized.scans.get root).traversal.terminal.direction :=
  (crossings root).trans (Normalized.scans.get root).crossings_eq_winding_add_cut

/-- The full original raw normalization retains both endpoint phases and the same independent chord-count word. -/
private theorem raw (root : Fin 3) :
    (Corners.edges.get root).doubledWinding =
      Path.Winding.quarterPhase (Corners.edges.get root) (Corners.edges.get root).stop -
        Path.Winding.quarterPhase (Corners.edges.get root) (Corners.edges.get root).start +
          4 * ((geometry.get root).positions.map fun index =>
            ((geometry.get root).comparisons.get index).traversal.crossings).foldr Int.add 0 := by
  have original := Normalized.prepared_edge root
  have originalRaw := congrArg (fun edge : PolynomialEdge => edge.doubledWinding) original
  have originalPhase := congrArg (fun edge : PolynomialEdge =>
    Path.Winding.quarterPhase edge edge.stop - Path.Winding.quarterPhase edge edge.start) original
  exact (originalRaw.symm.trans (Normalized.scans.get root).raw_eq).trans
    (congrArg₂ (fun phase count => phase + 4 * count) originalPhase (crossings root).symm)

/-- Exact chord-source coefficient rows retain each original strict-leaf occurrence count. -/
@[expose] public def ExpressionRow (root : Fin 3) := VectorData RationalPolynomial (Covered.leaves.get root).length

/-- Cache only missing angular expressions of the same original saved endpoint chords. -/
@[expose] public def expressions : DependentVector ExpressionRow := .ofFn fun root => vectorOfFn fun index =>
  Line.turningExpression ((geometry.get root).first index) ((geometry.get root).last index) 1 0 1

/-- Every expression reads the actual same endpoint chord and its genuine unit affine parameter. -/
public theorem expression_original (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    (expressions.get root).get index = Line.turningExpression
      ((geometry.get root).first index) ((geometry.get root).last index) 1 0 1 := by
  dsimp only [expressions]
  exact ofFn_vectorOfFn_get (lengthAt := fun row => (Covered.leaves.get row).length) _ root index

/-- Scalar cache rows retain each original strict-leaf occurrence count. -/
@[expose] public def ScalarRow (root : Fin 3) := VectorData Rational (Covered.leaves.get root).length

/-- Cache the genuine same-parameter endpoint norm ceilings once for the missing chord programmes. -/
@[expose] public def ceilings : DependentVector ScalarRow := .ofFn fun root => vectorOfFn fun index =>
  (⟨((geometry.get root).first index).re, ((geometry.get root).first index).im⟩ : Pair Rational 1).norm +
    (⟨((geometry.get root).last index).re, ((geometry.get root).last index).im⟩ : Pair Rational 1).norm

/-- The saved ceiling retains the same two actual endpoint norms. -/
public theorem ceiling_original (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    (ceilings.get root).get index =
      (⟨((geometry.get root).first index).re, ((geometry.get root).first index).im⟩ : Pair Rational 1).norm +
        (⟨((geometry.get root).last index).re, ((geometry.get root).last index).im⟩ : Pair Rational 1).norm := by
  dsimp only [ceilings]
  exact ofFn_vectorOfFn_get (lengthAt := fun row => (Covered.leaves.get row).length) _ root index

/-- Cache the actual determinant numerator budgets from the same saved chord endpoints. -/
@[expose] public def numerators : DependentVector ScalarRow := .ofFn fun root => vectorOfFn fun index =>
  ((1 - 0 : Rational) * (((geometry.get root).first index).re * ((geometry.get root).last index).im -
    ((geometry.get root).first index).im * ((geometry.get root).last index).re)) ^ 2

/-- Each original chord determinant has its actual signed affine source budget. -/
public theorem numerator_original (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    (numerators.get root).get index =
      ((1 - 0 : Rational) * (((geometry.get root).first index).re * ((geometry.get root).last index).im -
        ((geometry.get root).first index).im * ((geometry.get root).last index).re)) ^ 2 := by
  dsimp only [numerators]
  exact ofFn_vectorOfFn_get (lengthAt := fun row => (Covered.leaves.get row).length) _ root index

/-- Cache each missing actual endpoint ceiling reciprocal before source callbacks. -/
@[expose] public def reciprocals : DependentVector ScalarRow :=
  .ofFn fun root => vectorOfFn fun index => ((ceilings.get root).get index)⁻¹

/-- Coefficient cache rows retain each actual original strict-leaf count. -/
private def CoefficientRow (root : Fin 3) := VectorData CoefficientPolynomial (Covered.leaves.get root).length

/-- Cache only missing reciprocal-scaled numerator tables from the same actual chord expressions. -/
private def scaled : DependentVector CoefficientRow := .ofFn fun root => vectorOfFn fun index =>
  Rational.Basic.scale ((reciprocals.get root).get index) ((expressions.get root).get index).numerator

/-- Cache only missing reciprocal residual tables from the same actual chord denominators. -/
private def residuals : DependentVector CoefficientRow := .ofFn fun root => vectorOfFn fun index =>
  Rational.Reciprocal.residual ((expressions.get root).get index).denominator ((reciprocals.get root).get index)

/-- Contraction schedule rows retain each original strict-leaf occurrence count. -/
@[expose] public def BlockRow (root : Fin 3) := VectorData Nat (Covered.leaves.get root).length

/-- Cache each genuinely missing schedule using its actual original strict-axis endpoint minimum. -/
@[expose] public def blocks : DependentVector BlockRow := .ofFn fun root => vectorOfFn fun index =>
  Contraction.block (min 1 (1 : Rational) * (geometry.get root).minima index) ((ceilings.get root).get index)

/-- The exact source type retains the same chord, strict cell, expression, endpoint bounds and proof parents. -/
@[expose] public def Source (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :=
  (geometry.get root).QuadraticSource index (by decide) (domain root index)
    ((expressions.get root).get index) (expression_original root index)
    ((ceilings.get root).get index) (ceiling_original root index)
    ((numerators.get root).get index) (numerator_original root index)

/-- Construct only each absent chord programme from its actual geometry and previously retained numeric caches. -/
public def sourceAt (root : Fin 3) (index : Fin (Covered.leaves.get root).length) : Source root index :=
  (geometry.get root).prepareQuadraticSource index (by decide) (domain root index)
    ((expressions.get root).get index) (expression_original root index)
    ((ceilings.get root).get index) (ceiling_original root index)
    ((numerators.get root).get index) (numerator_original root index)
    ((reciprocals.get root).get index) (by
      dsimp only [reciprocals]
      exact ofFn_vectorOfFn_get (lengthAt := fun row => (Covered.leaves.get row).length) _ root index)
    ((scaled.get root).get index) ((residuals.get root).get index)
    (by
      dsimp only [scaled]
      exact ofFn_vectorOfFn_get (lengthAt := fun row => (Covered.leaves.get row).length) _ root index)
    (by
      dsimp only [residuals]
      exact ofFn_vectorOfFn_get (lengthAt := fun row => (Covered.leaves.get row).length) _ root index)
    ((blocks.get root).get index) (by
      dsimp only [blocks]
      exact ofFn_vectorOfFn_get (lengthAt := fun row => (Covered.leaves.get row).length) _ root index)

/-- Source rows retain the exact actual original chord occurrence indices. -/
@[expose] public def SourceRow (root : Fin 3) := DependentVector (Source root)

/-- Retain each new original chord programme and all its numerical construction caches once. -/
@[expose] public def sources : DependentVector SourceRow := .ofFn fun root => .ofFn (sourceAt root)

/-- Every saved programme keeps its exact same original geometry-and-numeric-cache constructor. -/
private theorem source_original (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    (sources.get root).get index = sourceAt root index := by
  dsimp only [sources]
  exact ofFn_ofFn_get (lengthAt := fun row => (Covered.leaves.get row).length) _ root index

/-- The genuine strict leaf geometry admits the same original prepared endpoint-chord coefficient. -/
public theorem admitted (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    ((sources.get root).get index).program.Admits
      (((geometry.get root).preparations.get index).turningCoefficient 1) :=
  (geometry.get root).quadraticSource_admitted index (by decide) (domain root index)
    ((expressions.get root).get index) (expression_original root index)
    ((ceilings.get root).get index) (ceiling_original root index)
    ((numerators.get root).get index) (numerator_original root index) ((sources.get root).get index)

/-- Each completed chord observation remains indexed by its same actual saved programme. -/
@[expose] public def ObservationRow (root : Fin 3) := DependentVector fun index =>
  ((sources.get root).get index).program.Observation

/-- Complete only missing chord heads, geometric streams and controllers before any source comparisons. -/
@[expose] public def observations : DependentVector ObservationRow := .ofFn fun root => .ofFn fun index =>
  RefinementProgram.Observation.prepare ((sources.get root).get index).program

/-- Each newly retained observation keeps its complete same-programme constructor equation. -/
private theorem observation_original (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    (observations.get root).get index = RefinementProgram.Observation.prepare
      ((sources.get root).get index).program := by
  dsimp only [observations]
  exact ofFn_ofFn_get (lengthAt := fun row => (Covered.leaves.get row).length) _ root index

/-- Each missing chord source keeps all four actual supplied numerical caches under its same original parent. -/
private theorem numerical_original (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    ((sources.get root).get index).reciprocal = (reciprocals.get root).get index ∧
      ((sources.get root).get index).scaledNumerator = (scaled.get root).get index ∧
      ((sources.get root).get index).residual = (residuals.get root).get index ∧
      ((sources.get root).get index).block = (blocks.get root).get index := by
  rewrite [source_original root index]
  exact (geometry.get root).prepareQuadraticSource_original ..

end Raw.Covered.ChordPaths

end Jacobian.Boundary.SurfaceReference.Triangle

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
