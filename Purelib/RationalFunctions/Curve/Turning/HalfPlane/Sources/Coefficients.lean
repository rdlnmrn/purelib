module

public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Ascending.Rational.Basic
import Purelib.Polynomial.Ascending.Rational.Reciprocal
import Purelib.Data.Rat.Geometric.Contraction

/-!
# Retained endpoint-chord source coefficients

Actual shared endpoint and pivot-floor banks determine the original rational
chord expressions and their reciprocal-model caches. This construction does
not prepare or scan a curve. The original strict physical cells subsequently
derive the genuine source bounds and admissions on those same caches.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.SegmentSources

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Geometric
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic renaming CoefficientPolynomial → ScalarPolynomial
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve.Canonical

variable {count : Nat}

set_option genInjectivity false in
/-- Actual endpoint points and retained pivot floors determine seven original chord-source coefficient tables.

The structure retains each computed table with its original scalar equation.
It contains neither a target admission nor a source/output comparison. The
actual geometric curve, preparation and scan banks remain independent supplied owners.
-/
structure Coefficients (first last : Fin count → Canonical) (minima : Fin count → Rational) where
  /-- The same original endpoint quadrance ceiling array. -/
  ceilings : VectorData Rational count
  /-- Every retained ceiling belongs to the same supplied physical endpoint pair. -/
  ceiling_original : ∀ index, ceilings index = (first index).normSq + (last index).normSq
  /-- The actual retained raw chord angular expression array. -/
  expressions : VectorData RationalPolynomial count
  /-- Every retained expression is the original angular quotient of that same endpoint chord. -/
  expression_original : ∀ index, expressions index = Line.turningExpression (first index) (last index) 1 0 1
  /-- The separate original cleared numerator-square allowance array. -/
  numeratorBounds : VectorData Rational count
  /-- Every numerator allowance retains its actual signed endpoint determinant squared. -/
  numerator_original : ∀ index, numeratorBounds index =
    ((1 - 0) * ((first index).re * (last index).im - (first index).im * (last index).re)) ^ 2
  /-- The already computed upper-bound reciprocals. -/
  reciprocals : VectorData Rational count
  /-- Every cached reciprocal belongs to its same actual retained ceiling. -/
  reciprocal_original : ∀ index, reciprocals index = (ceilings index)⁻¹
  /-- The original cached scaled numerator tables. -/
  scaledNumerators : VectorData ScalarPolynomial count
  /-- Every scaled numerator uses its same retained reciprocal and original expression. -/
  scaled_original : ∀ index, scaledNumerators index = Basic.scale (reciprocals index) (expressions index).numerator
  /-- The separate original denominator residual tables. -/
  residuals : VectorData ScalarPolynomial count
  /-- Every residual uses its same retained original denominator and reciprocal. -/
  residual_original : ∀ index, residuals index =
    Reciprocal.residual (expressions index).denominator (reciprocals index)
  /-- The genuine retained contraction blocks. -/
  blocks : VectorData Nat count
  /-- Every block uses the original supplied pivot floor and the same retained endpoint ceiling. -/
  block_original : ∀ index, blocks index = Contraction.block (minima index) (ceilings index)

namespace Coefficients

variable (first last : Fin count → Canonical) (minima : Fin count → Rational)

/-- Adopt the same seven completed coefficient arrays without evaluating an endpoint or rebuilding a source. -/
def ofCaches (ceilings : VectorData Rational count)
    (ceilingOriginal : ∀ index, ceilings index = (first index).normSq + (last index).normSq)
    (expressions : VectorData RationalPolynomial count)
    (expressionOriginal : ∀ index, expressions index = Line.turningExpression (first index) (last index) 1 0 1)
    (numeratorBounds : VectorData Rational count)
    (numeratorOriginal : ∀ index, numeratorBounds index = ((1 - 0) *
      ((first index).re * (last index).im - (first index).im * (last index).re)) ^ 2)
    (reciprocals : VectorData Rational count) (reciprocalOriginal : ∀ index, reciprocals index = (ceilings index)⁻¹)
    (scaledNumerators : VectorData ScalarPolynomial count)
    (scaledOriginal : ∀ index, scaledNumerators index = Basic.scale (reciprocals index) (expressions index).numerator)
    (residuals : VectorData ScalarPolynomial count)
    (residualOriginal : ∀ index, residuals index =
      Reciprocal.residual (expressions index).denominator (reciprocals index))
    (blocks : VectorData Nat count)
    (blockOriginal : ∀ index, blocks index = Contraction.block (minima index) (ceilings index)) :
    Coefficients first last minima :=
  ⟨ceilings, ceilingOriginal, expressions, expressionOriginal, numeratorBounds, numeratorOriginal,
    reciprocals, reciprocalOriginal, scaledNumerators, scaledOriginal, residuals, residualOriginal,
    blocks, blockOriginal⟩

/-- Construct only the seven missing original chord-source coefficient tables, once in their dependency order.

The endpoint and minimum functions read supplied retained geometric banks.
Each reciprocal and contraction block is materialized outside the later
source-entry factory. Neither a curve, differential, preparation, scan,
program, output nor geometric observation is constructed here.
-/
def prepare : Coefficients first last minima := by
  let ceilings := vectorOfFn (fun index => (first index).normSq + (last index).normSq)
  let expressions := vectorOfFn (fun index => Line.turningExpression (first index) (last index) 1 0 1)
  let numeratorBounds := vectorOfFn (fun index => ((1 - 0) *
    ((first index).re * (last index).im - (first index).im * (last index).re)) ^ 2)
  let reciprocals := vectorOfFn (fun index => (ceilings index)⁻¹)
  let scaledNumerators := vectorOfFn (fun index => Basic.scale (reciprocals index) (expressions index).numerator)
  let residuals := vectorOfFn (fun index => Reciprocal.residual (expressions index).denominator (reciprocals index))
  let blocks := vectorOfFn (fun index => Contraction.block (minima index) (ceilings index))
  exact ofCaches first last minima ceilings (vectorOfFn_apply _) expressions (vectorOfFn_apply _)
    numeratorBounds (vectorOfFn_apply _) reciprocals (vectorOfFn_apply _) scaledNumerators
    (vectorOfFn_apply _) residuals (vectorOfFn_apply _) blocks (vectorOfFn_apply _)

/-- Adoption preserves all seven original completed coefficient arrays in their exact dependency order.

The exact tuple branch returns the supplied arrays without polynomial,
reciprocal, contraction or source factory execution.
-/
theorem ofCaches_original (first last : Fin count → Canonical) (minima : Fin count → Rational)
    (ceilings : VectorData Rational count)
    (ceilingOriginal : ∀ index, ceilings index = (first index).normSq + (last index).normSq)
    (expressions : VectorData RationalPolynomial count)
    (expressionOriginal : ∀ index, expressions index = Line.turningExpression (first index) (last index) 1 0 1)
    (numeratorBounds : VectorData Rational count)
    (numeratorOriginal : ∀ index, numeratorBounds index = ((1 - 0) *
      ((first index).re * (last index).im - (first index).im * (last index).re)) ^ 2)
    (reciprocals : VectorData Rational count) (reciprocalOriginal : ∀ index, reciprocals index = (ceilings index)⁻¹)
    (scaledNumerators : VectorData ScalarPolynomial count)
    (scaledOriginal : ∀ index, scaledNumerators index = Basic.scale (reciprocals index) (expressions index).numerator)
    (residuals : VectorData ScalarPolynomial count)
    (residualOriginal : ∀ index, residuals index =
      Reciprocal.residual (expressions index).denominator (reciprocals index))
    (blocks : VectorData Nat count)
    (blockOriginal : ∀ index, blocks index = Contraction.block (minima index) (ceilings index)) :
    let adopted := ofCaches first last minima ceilings ceilingOriginal expressions expressionOriginal
      numeratorBounds numeratorOriginal reciprocals reciprocalOriginal scaledNumerators scaledOriginal
      residuals residualOriginal blocks blockOriginal
    adopted.ceilings = ceilings ∧ adopted.expressions = expressions ∧ adopted.numeratorBounds = numeratorBounds ∧
      adopted.reciprocals = reciprocals ∧ adopted.scaledNumerators = scaledNumerators ∧
        adopted.residuals = residuals ∧ adopted.blocks = blocks := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Coefficients

variable (sourceCurves : Fin count → RationalCurve) (sourceIntervals : Fin count → Interval.Bounds)
variable (originals : ∀ index, Prepared (sourceCurves index)
  (sourceIntervals index).lower (sourceIntervals index).upper)
variable (sourceCells : ∀ index, Path.HalfPlane (originals index).edge (sourceIntervals index))
variable (firstPoints lastPoints : Fin count → Canonical)
variable (firstOriginal : ∀ index, firstPoints index = (sourceCurves index).point (sourceIntervals index).lower)
variable (lastOriginal : ∀ index, lastPoints index = (sourceCurves index).point (sourceIntervals index).upper)
variable (domains : ∀ index time, (sourceIntervals index).Contains time →
  (sourceCurves index).denominatorAt time ≠ 0)
variable (targetCurves : Fin count → RationalCurve)
variable (targetOriginal : ∀ index, targetCurves index = Line.segment (firstPoints index) (lastPoints index))
variable (chords : ∀ index, Prepared (targetCurves index) 0 1)
variable (targetPivots : Fin count → CoordinatePolynomial)
variable (pivotOriginal : ∀ index, targetPivots index =
  if (sourceCells index).axis then (chords index).edge.imagPart else (chords index).edge.realPart)
variable (minima : Fin count → Rational)
variable (minimumOriginal : ∀ index, minima index = min
  ((if (sourceCells index).axis then (firstPoints index).im else (firstPoints index).re) ^ 2)
  ((if (sourceCells index).axis then (lastPoints index).im else (lastPoints index).re) ^ 2))
variable (coefficients : Coefficients firstPoints lastPoints minima)

/-- Genuine supplied physical cells derive original chord sources from the same retained geometric and quotient banks.

The original endpoint equations and source-domain evidence establish actual
positive chord floors and coefficient bounds through `SegmentSources.prepare`.
Only its missing program/source/head stages are constructed. The supplied
curves, preparations, pivot/minimum tables and coefficient arrays remain
unchanged; no target admission, source/output or scan-count relation is input.
-/
def ofCoefficients : SegmentSources sourceCurves sourceIntervals originals sourceCells firstPoints lastPoints
    firstOriginal lastOriginal domains targetCurves targetOriginal chords targetPivots pivotOriginal minima
    coefficients.ceilings minimumOriginal coefficients.ceiling_original coefficients.expressions
    coefficients.expression_original coefficients.numeratorBounds coefficients.numerator_original
    coefficients.reciprocals coefficients.reciprocal_original coefficients.scaledNumerators coefficients.residuals
    coefficients.scaled_original coefficients.residual_original coefficients.blocks coefficients.block_original :=
  prepare sourceCurves sourceIntervals originals sourceCells firstPoints lastPoints firstOriginal lastOriginal domains
    targetCurves targetOriginal chords targetPivots pivotOriginal minima coefficients.ceilings minimumOriginal
    coefficients.ceiling_original coefficients.expressions coefficients.expression_original coefficients.numeratorBounds
    coefficients.numerator_original coefficients.reciprocals coefficients.reciprocal_original
    coefficients.scaledNumerators coefficients.residuals coefficients.scaled_original coefficients.residual_original
    coefficients.blocks coefficients.block_original

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.SegmentSources

end
