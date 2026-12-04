module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.PhysicalMissingCovered

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Physical

import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
public import Purelib.RationalFunctions.Curve.Turning
public import Purelib.Data.Rat.Interval.Basic
public import Purelib.RationalFunctions.Curve.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Integration.Program.Comparison
public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Data.Rat.Geometric.Contraction
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover.Chords
import Purelib.Data.Vector.Dependent.Rows
public import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
public import Purelib.RationalFunctions.Curve.Canonical.Line.Program
public import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Polynomial.Ascending.Rational.Reciprocal
import Purelib.Polynomial.Ascending.Rational.Basic
public import Purelib.RationalFunctions.Ascending.Rational.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent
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
open Purelib.Data.Vector.DependentVector (ofFn_vectorOfFn_get ofFn_ofFn_get)
open Purelib.Data.Vector.Basic (vectorOfFn)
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
namespace ChordSources

open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Polynomial.Ascending
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.RationalFunctions.Curve.Canonical

/-- The same original polynomial curve is defined on every retained physical source leaf. -/
public theorem domain (root : Fin 2) (index : Fin (leaves.get root).length) (time : Rational)
    (_inside : ((leaves.get root)[index.val]'index.isLt).1.Contains time) :
    (Missing.curves.get (sourceIndex root)).denominatorAt time ≠ 0 := Missing.defined (sourceIndex root) time

/-- Each saved first chord point is the actual original curve value at its strict-leaf start. -/
private theorem initial_point (root : Fin 2) (index : Fin (leaves.get root).length) :
    (chords.get root).first index =
      (Missing.curves.get (sourceIndex root)).point ((leaves.get root)[index.val]'index.isLt).1.lower :=
  (chords.get root).first_point index

/-- Each saved terminal chord point is the actual original curve value at its strict-leaf finish. -/
private theorem terminal_point (root : Fin 2) (index : Fin (leaves.get root).length) :
    (chords.get root).last index =
      (Missing.curves.get (sourceIndex root)).point ((leaves.get root)[index.val]'index.isLt).1.upper :=
  (chords.get root).last_point index

/-- The retained source preparation view keeps the original restricted edge, with no preparation factory replay. -/
private theorem source_edge (root : Fin 2) (index : Fin (leaves.get root).length) :
    ((chords.get root).source index).edge = ((banks.get root).pieces.get index).edge :=
  (chords.get root).source_edge index

/-- Exact chord-source coefficient rows retain each original strict-leaf occurrence count. -/
@[expose] public def ExpressionRow (root : Fin 2) := VectorData RationalPolynomial (leaves.get root).length

/-- Cache only missing angular expressions of the same original saved endpoint chords. -/
@[expose] public def expressions : DependentVector ExpressionRow := .ofFn fun root => vectorOfFn fun index =>
  Line.turningExpression ((chords.get root).first index) ((chords.get root).last index) 1 0 1

/-- Every expression reads the actual same endpoint chord and its genuine unit affine parameter. -/
public theorem expression_original (root : Fin 2) (index : Fin (leaves.get root).length) :
    (expressions.get root).get index = Line.turningExpression
      ((chords.get root).first index) ((chords.get root).last index) 1 0 1 := by
  dsimp only [expressions]
  exact ofFn_vectorOfFn_get (lengthAt := fun row => (leaves.get row).length) _ root index

/-- Scalar cache rows retain each original strict-leaf occurrence count. -/
@[expose] public def ScalarRow (root : Fin 2) := VectorData Rational (leaves.get root).length

/-- Cache the genuine same-parameter endpoint norm ceilings once for the missing chord programmes. -/
@[expose] public def ceilings : DependentVector ScalarRow := .ofFn fun root => vectorOfFn fun index =>
  (⟨((chords.get root).first index).re, ((chords.get root).first index).im⟩ : Pair Rational 1).norm +
    (⟨((chords.get root).last index).re, ((chords.get root).last index).im⟩ : Pair Rational 1).norm

/-- The saved ceiling retains the same two actual endpoint norms. -/
public theorem ceiling_original (root : Fin 2) (index : Fin (leaves.get root).length) :
    (ceilings.get root).get index =
      (⟨((chords.get root).first index).re, ((chords.get root).first index).im⟩ : Pair Rational 1).norm +
        (⟨((chords.get root).last index).re, ((chords.get root).last index).im⟩ : Pair Rational 1).norm := by
  dsimp only [ceilings]
  exact ofFn_vectorOfFn_get (lengthAt := fun row => (leaves.get row).length) _ root index

/-- Cache the actual determinant numerator budgets from the same saved chord endpoints. -/
@[expose] public def numerators : DependentVector ScalarRow := .ofFn fun root => vectorOfFn fun index =>
  ((1 - 0 : Rational) * (((chords.get root).first index).re * ((chords.get root).last index).im -
    ((chords.get root).first index).im * ((chords.get root).last index).re)) ^ 2

/-- Each original chord determinant has its actual signed affine source budget. -/
public theorem numerator_original (root : Fin 2) (index : Fin (leaves.get root).length) :
    (numerators.get root).get index =
      ((1 - 0 : Rational) * (((chords.get root).first index).re * ((chords.get root).last index).im -
        ((chords.get root).first index).im * ((chords.get root).last index).re)) ^ 2 := by
  dsimp only [numerators]
  exact ofFn_vectorOfFn_get (lengthAt := fun row => (leaves.get row).length) _ root index

/-- Cache each missing actual endpoint ceiling reciprocal before source callbacks. -/
@[expose] public def reciprocals : DependentVector ScalarRow :=
  .ofFn fun root => vectorOfFn fun index => ((ceilings.get root).get index)⁻¹

/-- Coefficient cache rows retain each actual original strict-leaf count. -/
private def CoefficientRow (root : Fin 2) := VectorData CoefficientPolynomial (leaves.get root).length

/-- Cache only missing reciprocal-scaled numerator tables from the same actual chord expressions. -/
private def scaled : DependentVector CoefficientRow := .ofFn fun root => vectorOfFn fun index =>
  Rational.Basic.scale ((reciprocals.get root).get index) ((expressions.get root).get index).numerator

/-- Cache only missing reciprocal residual tables from the same actual chord denominators. -/
private def residuals : DependentVector CoefficientRow := .ofFn fun root => vectorOfFn fun index =>
  Rational.Reciprocal.residual ((expressions.get root).get index).denominator ((reciprocals.get root).get index)

/-- Contraction schedule rows retain each original strict-leaf occurrence count. -/
@[expose] public def BlockRow (root : Fin 2) := VectorData Nat (leaves.get root).length

/-- Cache each genuinely missing schedule using its actual original strict-axis endpoint minimum. -/
@[expose] public def blocks : DependentVector BlockRow := .ofFn fun root => vectorOfFn fun index =>
  Contraction.block (min 1 (1 : Rational) * (chords.get root).minima index) ((ceilings.get root).get index)

/-- The exact source type retains the same chord, strict cell, expression, endpoint bounds and proof parents. -/
@[expose] public def Source (root : Fin 2) (index : Fin (leaves.get root).length) :=
  (chords.get root).QuadraticSource index (by decide) (domain root index)
    ((expressions.get root).get index) (expression_original root index)
    ((ceilings.get root).get index) (ceiling_original root index)
    ((numerators.get root).get index) (numerator_original root index)

/-- Construct only each absent chord programme from its actual geometry and previously retained numeric caches. -/
public def sourceAt (root : Fin 2) (index : Fin (leaves.get root).length) : Source root index :=
  (chords.get root).prepareQuadraticSource index (by decide) (domain root index)
    ((expressions.get root).get index) (expression_original root index)
    ((ceilings.get root).get index) (ceiling_original root index)
    ((numerators.get root).get index) (numerator_original root index)
    ((reciprocals.get root).get index) (by
      dsimp only [reciprocals]
      exact ofFn_vectorOfFn_get (lengthAt := fun row => (leaves.get row).length) _ root index)
    ((scaled.get root).get index) ((residuals.get root).get index)
    (by
      dsimp only [scaled]
      exact ofFn_vectorOfFn_get (lengthAt := fun row => (leaves.get row).length) _ root index)
    (by
      dsimp only [residuals]
      exact ofFn_vectorOfFn_get (lengthAt := fun row => (leaves.get row).length) _ root index)
    ((blocks.get root).get index) (by
      dsimp only [blocks]
      exact ofFn_vectorOfFn_get (lengthAt := fun row => (leaves.get row).length) _ root index)

/-- Source rows retain the exact actual original chord occurrence indices. -/
@[expose] public def SourceRow (root : Fin 2) := DependentVector (Source root)

/-- Retain each new original chord programme and all its numerical construction caches once. -/
@[expose] public def sources : DependentVector SourceRow := .ofFn fun root => .ofFn (sourceAt root)

/-- Every saved programme keeps its exact same original geometry-and-numeric-cache constructor. -/
private theorem source_original (root : Fin 2) (index : Fin (leaves.get root).length) :
    (sources.get root).get index = sourceAt root index := by
  dsimp only [sources]
  exact ofFn_ofFn_get (lengthAt := fun row => (leaves.get row).length) _ root index

/-- The genuine strict leaf geometry admits the same original prepared endpoint-chord coefficient. -/
public theorem admitted (root : Fin 2) (index : Fin (leaves.get root).length) :
    ((sources.get root).get index).program.Admits
      (((chords.get root).preparations.get index).turningCoefficient 1) :=
  (chords.get root).quadraticSource_admitted index (by decide) (domain root index)
    ((expressions.get root).get index) (expression_original root index)
    ((ceilings.get root).get index) (ceiling_original root index)
    ((numerators.get root).get index) (numerator_original root index) ((sources.get root).get index)

/-- Each completed chord observation remains indexed by its same actual saved programme. -/
@[expose] public def ObservationRow (root : Fin 2) := DependentVector fun index =>
  ((sources.get root).get index).program.Observation

/-- Complete only missing chord heads, geometric streams and controllers before any source comparisons. -/
@[expose] public def observations : DependentVector ObservationRow := .ofFn fun root => .ofFn fun index =>
  RefinementProgram.Observation.prepare ((sources.get root).get index).program

/-- Each newly retained observation keeps its complete same-programme constructor equation. -/
private theorem observation_original (root : Fin 2) (index : Fin (leaves.get root).length) :
    (observations.get root).get index = RefinementProgram.Observation.prepare
      ((sources.get root).get index).program := by
  dsimp only [observations]
  exact ofFn_ofFn_get (lengthAt := fun row => (leaves.get row).length) _ root index

/-- Each missing chord source keeps all four actual supplied numerical caches under its same original parent. -/
private theorem numerical_original (root : Fin 2) (index : Fin (leaves.get root).length) :
    ((sources.get root).get index).reciprocal = (reciprocals.get root).get index ∧
      ((sources.get root).get index).scaledNumerator = (scaled.get root).get index ∧
      ((sources.get root).get index).residual = (residuals.get root).get index ∧
      ((sources.get root).get index).block = (blocks.get root).get index := by
  rewrite [source_original root index]
  exact (chords.get root).prepareQuadraticSource_original ..

/-- Read each actual retained chord programme without reconstructing its source. -/
@[expose] public def program (root : Fin 2) (index : Fin (leaves.get root).length) : RefinementProgram :=
  ((sources.get root).get index).program

/-- Read each complete chord observation's original productive field. -/
@[expose] public def head (root : Fin 2) (index : Fin (leaves.get root).length) : CoherentNamed :=
  ((observations.get root).get index).output

/-- Read each complete chord observation's original geometric field. -/
@[expose] public def geometric (root : Fin 2) (index : Fin (leaves.get root).length) : GeometricApproximation :=
  ((observations.get root).get index).geometric

/-- Cache the same ordered chord folds and their actual original per-chord observation comparisons once. -/
@[expose] public def folds : DependentVector fun root : Fin 2 =>
    Sum.ObservedFold (head root) (geometric root) (positions.get root) :=
  .ofFn fun root => Sum.observedFold (head root) (geometric root)
    (fun index => ((observations.get root).get index).comparison) (positions.get root)

end ChordSources

end Covered

end Jacobian.Boundary.SurfaceReference.Triangle.Physical.Missing

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

end
