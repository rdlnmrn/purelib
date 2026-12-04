module

import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Turning.Composition
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Prefix
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Path
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Product
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Winding
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Product.Winding
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Product.Program
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Product.Output

import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Program
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Period
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Winding
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Path.Sample
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Path.Output
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Path.Observation
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Observation
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.Approximation.Gaussian.Observation.Transcript
import Purelib.Approximation.Gaussian.Division.Prepared.Quotient
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Interval
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Interval
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint
import Purelib.Geometry.Plane.Quadrant
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Winding
import Purelib.Data.Sign.Pair.Cut
import Purelib.Data.Rat.Sign.Typed
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Path.Turning
import Purelib.Geometry.Rational.Plane.Turn.Lifted
import Purelib.Geometry.Rational.Plane.Turn.Path.Cover

import Purelib.Topology.Chain.PathBoundary
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Integration.Polynomial.Gaussian.Cell.Primitive
import Purelib.Integration.CertifiedProgram
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Data.List.Map
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Geometric
import Purelib.RationalFunctions.Curve.Canonical.Line.Program
import Purelib.RationalFunctions.Curve.Canonical.Line.Metric
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Vector
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Projection
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Turning.Program
import Purelib.Integration.Program.Gaussian.Rational
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Geometry.Projective.Homography.Parameter
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Dense.Gaussian.Path.Segment.Coordinate
import Purelib.Data.Gaussian.Basic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius

/-!
# Actual signed radial interval programs

The same original clockwise segment, independently scanned preparation and
actual axis cell produce a descending canonical interval. Three retained
bound-derived programs use their genuine source coefficients in parameter
five. Constant parameter and zero source-width cases use the original
unrestricted matrix operation rather than a fabricated orientation.
-/

namespace TestPurelib.Geometry.Rational.RadialIntervals

open Purelib.Data
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Sign.Pair
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical.Line
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions (Interval)
open Purelib.Geometry.Projective.Homography
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Division.Prepared (Quotient)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Polynomial.Dense.Gaussian.Path
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- Retain the original upper-axis endpoint of a clockwise side. -/
private def start : Canonical := ⟨0, 2⟩

/-- Retain the original right-axis endpoint of that same physical side. -/
private def finish : Canonical := ⟨1, 0⟩

/-- Cache the actual original clockwise rational curve. -/
private def source := segment start finish

/-- Retain the original physical derivative bank once. -/
private def original := Prepared.ofCurve source 0 1

/-- Cache the same original finite coordinate-zero partition. -/
private def actual := Radial.partition start finish

/-- Retain the actual bounded cell from that original partition. -/
private def cell : Interval := Radial.cellAt actual ⟨0, by decide⟩

/-- The retained cell is an actual occurrence in the same original partition. -/
private theorem member : cell ∈ actual.intervals := Radial.cellAt_mem actual ⟨0, by decide⟩

/-- Cache the actual original side-parameter matrix. -/
private def matrix := Radial.parameterMatrix (Radial.quadrant start finish cell) start finish

/-- Materialize its original affine restriction once without normalizing an image width. -/
private def restricted := Parameter.restrict matrix cell.lower cell.upper

/-- Cache the same actual original endpoint denominator floor. -/
private def minimum := Radial.floor (Radial.quadrant start finish cell) start finish cell

/-- Retain the projected original rational curve and its actual derivative/edge bank. -/
private def projected := Prepared.ofCurve (Radial.project source matrix) cell.lower cell.upper

/-- Adopt the physical original derivative and edge on the same retained cell. -/
private def physical := original.restrict cell.lower cell.upper

/-- Retain the original counterclockwise canonical side. -/
private def canonical := Radial.diamondSide 0

/-- Cache the canonical original derivative and whole-side preparation once. -/
private def canonicalWhole := Prepared.ofCurve canonical 0 1

/-- The descending canonical interval adopts that exact same original derivative bank. -/
private def canonicalPart := canonicalWhole.restrict
  (Parameter.value matrix cell.lower) (Parameter.value matrix cell.upper)

/-- Independently scan the actual original physical path in its original non-unit parameter. -/
private def comparison : Path.Winding.Comparison original.edge 5 :=
  let proper : original.edge.start < original.edge.stop := by
    rewrite [original.edge_start, original.edge_stop]
    decide
  let clearance := Segment.affine_clearance original.edge start finish
    (segment_edge_real _ _ original) (segment_edge_imaginary _ _ original) (by decide)
    ⟨original.edge.start, original.edge.stop, proper.le⟩
  Path.Winding.Comparison.scan original.edge (by decide) proper clearance

/-- The actual cached matrix reverses its same canonical side and has negative determinant. -/
example : matrix.determinant = -2 ∧ Parameter.value matrix cell.lower = 1 ∧
    Parameter.value matrix cell.upper = 0 := by decide

/-- The original independent scan supplies genuine whole-cell Cartesian zero exclusion. -/
example (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    Radial.coordinates start finish time ≠ ⟨0, 0⟩ :=
  Radial.coordinates_nonzero_of_comparison start finish source rfl original 5 comparison time inside

/-- The original canonical position has its genuine same-parameter whole-cell norm bounds. -/
private theorem canonical_bounds (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (1 / 2 : Rational) ≤ (canonicalWhole.position 5 time).norm ∧
      (canonicalWhole.position 5 time).norm ≤ 6 :=
  Radial.Diamond.side_norm_bounds 5 (by decide) 0 time lower upper

/-- The actual physical norm reads its genuine original affine coordinates. -/
private theorem physical_norm (time : Rational) :
    (physical.position 5 (cell.lower + (cell.upper - cell.lower) * time)).norm =
      time ^ 2 + 20 * (1 - time) ^ 2 := by
  change (⟨(source.point (cell.lower + (cell.upper - cell.lower) * time)).re,
    (source.point (cell.lower + (cell.upper - cell.lower) * time)).im⟩ : Pair Rational 5).norm = _
  rewrite [show cell.lower = 0 by decide, show cell.upper = 1 by decide]
  dsimp only [source, Pair.norm]
  rewrite [segment_point]
  change (start.re + (0 + (1 - 0) * time) * (finish.re - start.re)) *
      (start.re + (0 + (1 - 0) * time) * (finish.re - start.re)) +
    5 * (start.im + (0 + (1 - 0) * time) * (finish.im - start.im)) *
      (start.im + (0 + (1 - 0) * time) * (finish.im - start.im)) = _
  dsimp only [start, finish]
  ring1

/-- The canonical original norm reads the actual reversed unit-side coordinates. -/
private theorem canonical_norm (time : Rational) :
    (canonicalWhole.position 5 (1 - time)).norm = time ^ 2 + 5 * (1 - time) ^ 2 := by
  change (⟨(canonical.point (1 - time)).re, (canonical.point (1 - time)).im⟩ : Pair Rational 5).norm = _
  dsimp only [canonical, Radial.diamondSide, Pair.norm]
  rewrite [segment_point]
  change (1 + (1 - time) * (0 - 1)) * (1 + (1 - time) * (0 - 1)) +
    5 * (0 + (1 - time) * (1 - 0)) * (0 + (1 - time) * (1 - 0)) = _
  ring1

/-- The actual reversed parameter remains in its genuine original unit domain. -/
private theorem reversed_inside (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ 1 - time ∧ 1 - time ≤ 1 :=
  ⟨Arithmetic.sub_nonneg_direct upper,
    (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)⟩

/-- The same retained physical curve has genuine norm bounds, independent of its turning reading. -/
private theorem physical_bounds (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (1 / 2 : Rational) ≤ (physical.position 5 (cell.lower + (cell.upper - cell.lower) * time)).norm ∧
      (physical.position 5 (cell.lower + (cell.upper - cell.lower) * time)).norm ≤ 24 := by
  have original := canonical_bounds (1 - time) (reversed_inside time lower upper).1
    (reversed_inside time lower upper).2
  rewrite [canonical_norm] at original
  rewrite [physical_norm]
  have additional : 0 ≤ 15 * (1 - time) ^ 2 :=
    Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct _)
  have compared := Arithmetic.add_le_add_direct original.1 additional
  constructor
  · exact compared.trans_eq (by ring1)
  · have extra : 0 ≤ 3 * time ^ 2 :=
      Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct _)
    have top : time ^ 2 + 20 * (1 - time) ^ 2 ≤ 4 * (time ^ 2 + 5 * (1 - time) ^ 2) :=
      Arithmetic.le_of_sub_nonneg_direct (extra.trans_eq (by ring1))
    exact (top.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct original.2
      (by decide : (0 : Rational) ≤ 4))).trans_eq (by decide)

/-- The original canonical subinterval has the same genuine norm bounds at its actual descending coordinate. -/
private theorem interval_bounds (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (1 / 2 : Rational) ≤ (canonicalPart.position 5
      (Parameter.value matrix cell.lower +
        (Parameter.value matrix cell.upper - Parameter.value matrix cell.lower) * time)).norm ∧
      (canonicalPart.position 5
        (Parameter.value matrix cell.lower +
          (Parameter.value matrix cell.upper - Parameter.value matrix cell.lower) * time)).norm ≤ 6 := by
  have coordinate : Parameter.value matrix cell.lower +
      (Parameter.value matrix cell.upper - Parameter.value matrix cell.lower) * time = 1 - time := by
    rewrite [show Parameter.value matrix cell.lower = 1 by decide,
      show Parameter.value matrix cell.upper = 0 by decide]
    ring1
  rewrite [coordinate]
  change (1 / 2 : Rational) ≤ (canonicalWhole.position 5 (1 - time)).norm ∧
    (canonicalWhole.position 5 (1 - time)).norm ≤ 6
  exact canonical_bounds (1 - time) (reversed_inside time lower upper).1 (reversed_inside time lower upper).2

/-- Cache the original canonical whole-side rational coefficient table once. -/
private def canonicalExpression := turningExpression (⟨1, 0⟩ : Canonical) ⟨0, 1⟩ 5 0 1

/-- Cache the actual canonical descending-interval rational coefficient table once. -/
private def intervalExpression := turningExpression (⟨1, 0⟩ : Canonical) ⟨0, 1⟩ 5
  (Parameter.value matrix cell.lower) (Parameter.value matrix cell.upper)

/-- Cache the physical original cell's actual rational coefficient table once. -/
private def sourceExpression := turningExpression start finish 5 cell.lower cell.upper

/-- The retained whole-side coefficient has genuine whole-cell bounds. -/
private theorem canonicalExpression_bounds : RefinementProgram.RationalBounds canonicalExpression (1 / 2) 6
    (((1 - 0) * ((1 : Rational) * 1 - 0 * 0)) ^ 2) :=
  turningExpression_bounds canonical (⟨1, 0⟩ : Canonical) ⟨0, 1⟩ rfl canonicalWhole 5
  canonicalExpression rfl (1 / 2) 6 (by decide)
    (fun time lower upper => by
      rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1]
      exact canonical_bounds time lower upper)

/-- The same actual descending canonical coefficient has its genuine whole-cell bounds. -/
private theorem intervalExpression_bounds : RefinementProgram.RationalBounds intervalExpression (1 / 2) 6
    (((Parameter.value matrix cell.upper - Parameter.value matrix cell.lower) * ((1 : Rational) * 1 - 0 * 0)) ^ 2) :=
  turningExpression_bounds canonical (⟨1, 0⟩ : Canonical) ⟨0, 1⟩ rfl canonicalPart 5
  intervalExpression rfl (1 / 2) 6 (by decide) interval_bounds

/-- The same actual physical coefficient has genuine whole-cell bounds. -/
private theorem sourceExpression_bounds : RefinementProgram.RationalBounds sourceExpression (1 / 2) 24
    (((cell.upper - cell.lower) * (start.re * finish.im - start.im * finish.re)) ^ 2) :=
  turningExpression_bounds source start finish rfl physical 5
  sourceExpression rfl (1 / 2) 24 (by decide) physical_bounds

/-- Retain the original bound-derived whole-side rational program. -/
private def canonicalProgram := RefinementProgram.ofRational canonicalExpression (1 / 2) 6 _ canonicalExpression_bounds

/-- Retain the independently constructed actual descending-interval program. -/
private def intervalProgram := RefinementProgram.ofRational intervalExpression (1 / 2) 6 _ intervalExpression_bounds

/-- Retain the actual physical-cell rational program with its own original samples and payments. -/
private def sourceProgram := RefinementProgram.ofRational sourceExpression (1 / 2) 24 _ sourceExpression_bounds

/-- The original canonical program admits its actual retained preparation's coefficient. -/
private theorem canonicalAdmitted : canonicalProgram.Admits (canonicalWhole.turningCoefficient 5) :=
  turningExpression_admits canonical (⟨1, 0⟩ : Canonical) ⟨0, 1⟩ rfl canonicalWhole 5 canonicalExpression rfl (1 / 2) 6
    (by decide) (fun time lower upper => by
      rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1]
      exact canonical_bounds time lower upper)

/-- The original descending program admits its actual retained canonical interval coefficient. -/
private theorem intervalAdmitted : intervalProgram.Admits (canonicalPart.turningCoefficient 5) :=
  turningExpression_admits canonical (⟨1, 0⟩ : Canonical) ⟨0, 1⟩ rfl canonicalPart 5 intervalExpression rfl (1 / 2) 6
    (by decide) interval_bounds

/-- The original physical program admits its actual retained physical interval coefficient. -/
private theorem sourceAdmitted : sourceProgram.Admits (physical.turningCoefficient 5) :=
  turningExpression_admits source start finish rfl physical 5 sourceExpression rfl (1 / 2) 24
    (by decide) physical_bounds

/-- The actual original clockwise source and descending canonical interval have a derived finite sample comparison. -/
example (stage : Nat) : Gaussian.Norm.Basic.normSq
    ((intervalProgram.model stage).integralSample - (sourceProgram.model stage).integralSample) ≤
      quarterRadius
        (8 * ((restricted.determinant ^ 2 / minimum ^ 4 +
            (Parameter.value matrix cell.upper - Parameter.value matrix cell.lower) ^ 2) *
          canonicalProgram.errorScale + intervalProgram.errorScale + sourceProgram.errorScale)) stage :=
  Radial.restricted_sample_le start finish actual member source canonical matrix restricted minimum rfl rfl rfl rfl
    (by rewrite [show Radial.quadrant start finish cell = 0 by decide]; rfl)
    original physical projected canonicalWhole canonicalPart 5 (by decide) comparison
    canonicalProgram intervalProgram sourceProgram canonicalAdmitted intervalAdmitted sourceAdmitted stage

/-- Retain the actual descending interval's original output observation once. -/
private def intervalOutput := intervalProgram.output

/-- Retain the same actual physical program's original output observation once. -/
private def sourceOutput := sourceProgram.output

/-- Actual signed radial geometry derives the operational comparison of those same supplied output observations. -/
private def operational : NamedEquivalent intervalOutput.name sourceOutput.name :=
  Radial.restricted_output_equivalent start finish actual member source canonical matrix restricted minimum
    rfl rfl rfl rfl
    (by rewrite [show Radial.quadrant start finish cell = 0 by decide]; rfl)
    original physical projected canonicalWhole canonicalPart 5 (by decide) comparison
    canonicalProgram intervalProgram sourceProgram canonicalAdmitted intervalAdmitted sourceAdmitted
    intervalOutput sourceOutput rfl rfl

/-- Genuine comparison requests consume the same actual retained output observations. -/
private def requested (leftStart rightStart : Nat) (target : Rational) (positive : 0 < target) :=
  operational.compare leftStart rightStart target positive

/-- Both independently requested original lower indices remain certified in the paid comparison. -/
example (leftStart rightStart : Nat) (target : Rational) (positive : 0 < target) :
    leftStart ≤ (requested leftStart rightStart target positive).leftIndex ∧
      rightStart ≤ (requested leftStart rightStart target positive).rightIndex :=
  ⟨(requested leftStart rightStart target positive).left_ge,
    (requested leftStart rightStart target positive).right_ge⟩

/-- Zero source width gives a genuinely constant original restricted parameter without a span inverse. -/
example (matrix : Matrix2 Rational) (time first : Rational) :
    Parameter.derivative (Parameter.restrict matrix first first) time = 0 := by
  rewrite [Parameter.restrict_derivative, show first - first = 0 by ring1]
  exact Rat.Fraction.zero_mul _

namespace SourcePrimitives

open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.Integration
open Purelib.Data.Vector (DependentVector)
open Diamond.Source

/-- Retain the original canonical curve as the first side of the actual four-side period geometry. -/
private def curves : Purelib.Data.Vector RationalCurve 4 :=
  .cons canonical (.cons (Radial.diamondSide 1) (.cons (Radial.diamondSide 2) (.cons (Radial.diamondSide 3) .nil)))

/-- Each actual retained original curve has its same bounded quadrant index. -/
private theorem curves_eq (entry : Fin 4) : curves entry = Radial.diamondSide entry := by
  have cases : ∀ index : Fin 4, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide
  rcases cases entry with rfl | rfl | rfl | rfl <;> rfl

/-- Adopt the same original canonical differential/preparation at zero, constructing the other three banks once. -/
private def preparations : DependentVector (fun entry : Fin 4 => Prepared (curves entry) 0 1) :=
  .cons canonicalWhole (.cons (Prepared.ofCurve (Radial.diamondSide 1) 0 1)
    (.cons (Prepared.ofCurve (Radial.diamondSide 2) 0 1)
      (.cons (Prepared.ofCurve (Radial.diamondSide 3) 0 1) .nil)))

/-- Construct the original positive parameter-five period sources over those same actual geometry banks once. -/
private def periodSource := Diamond.Source.ofPrepared 5 (by decide) curves curves_eq preparations

/-- The new period source retains the exact original canonical preparation used by the physical-cell comparison. -/
example : periodSource.preparations.get 0 = canonicalWhole := rfl

/-- Retain the actual original four-cache parameter-five period program once. -/
private def period := periodSource.periodProgram

/-- Read the supplied original period preparation's cells and cache their four actual polynomial primitives once. -/
private def primitives {request : CertifiedProgram.Request} (prepared : period.Prepared request) :=
  Primitive.ofPrepared periodSource period rfl prepared

/-- The genuine nonaffine descending physical cell compares directly with its same retained quarter primitive.

The actual physical program and its existing source admission are adopted.
No intermediate canonical interval program or desired period/scan reading
supplies this finite coefficient-derived sample bound.
-/
example {request : CertifiedProgram.Request} (prepared : period.Prepared request) :
    let entry := Radial.quadrant start finish cell
    Gaussian.Norm.Basic.normSq
      (((primitives prepared).2.get entry).value.eval (⟨Parameter.value matrix cell.upper, 0⟩ : Canonical) -
        ((primitives prepared).2.get entry).value.eval (⟨Parameter.value matrix cell.lower, 0⟩ : Canonical) -
          (sourceProgram.model prepared.index).integralSample) ≤
      quarterRadius
        (4 * (restricted.determinant ^ 2 / minimum ^ 4 * (periodSource.programs entry).errorScale +
          sourceProgram.errorScale)) prepared.index :=
  Primitive.sample_le periodSource period rfl prepared _
    (Primitive.ofPrepared_cells periodSource period rfl prepared) _
    (Primitive.ofPrepared_bank periodSource period rfl prepared) start finish actual member source rfl
    matrix restricted minimum rfl rfl rfl original physical projected comparison sourceProgram sourceAdmitted

/-- The same descending nonaffine path has an exact same-period endpoint residual and independent scanner term. -/
example {request : CertifiedProgram.Request} (prepared : period.Prepared request) :
    Purelib.Data.Gaussian.Norm.Sum.Basic.gaussianSum
        (actual.intervals.map (Primitive.cellValue (primitives prepared).2 start finish)) =
      Primitive.pointValue (primitives prepared).2 prepared (Radial.coordinates start finish 1) -
        Primitive.pointValue (primitives prepared).2 prepared (Radial.coordinates start finish 0) +
          (comparison.traversal.crossings : Canonical) * prepared.cache.sample :=
  Primitive.partition_increment periodSource period rfl prepared (primitives prepared).1
    (Primitive.ofPrepared_cells periodSource period rfl prepared) (primitives prepared).2
    (Primitive.ofPrepared_bank periodSource period rfl prepared)
    start finish source rfl original comparison actual

/-- Every bounded occurrence in the original one-cell physical partition is its retained zero position. -/
private theorem sole_index : ∀ entry : Fin actual.count, entry = ⟨0, by decide⟩ := by decide

/-- Retain the actual original radial matrix in its original bounded-cell bank. -/
private def matrices : Purelib.Data.Vector (Matrix2 Rational) actual.count := .cons (n := 0) matrix .nil

/-- Retain the original unrestricted parameter restriction, including its negative determinant. -/
private def restrictions : Purelib.Data.Vector (Matrix2 Rational) actual.count := .cons (n := 0) restricted .nil

/-- Retain the same original physical-cell denominator floor in its occurrence bank. -/
private def minimums : Purelib.Data.Vector Rational actual.count := .cons (n := 0) minimum .nil

/-- Each supplied matrix reads its same actual original quadrant and source endpoints. -/
private theorem matrices_original (entry : Fin actual.count) : matrices entry = Radial.parameterMatrix
    (Radial.quadrant start finish (Radial.cellAt actual entry)) start finish := by
  cases sole_index entry
  rfl

/-- Each supplied restriction retains the same matrix and actual original cell endpoints. -/
private theorem restrictions_original (entry : Fin actual.count) : restrictions entry =
    Parameter.restrict (matrices entry) (Radial.cellAt actual entry).lower (Radial.cellAt actual entry).upper := by
  cases sole_index entry
  rfl

/-- Each supplied floor reads the same original physical-cell denominator endpoints. -/
private theorem minimums_original (entry : Fin actual.count) : minimums entry = Radial.floor
    (Radial.quadrant start finish (Radial.cellAt actual entry)) start finish (Radial.cellAt actual entry) := by
  cases sole_index entry
  rfl

/-- Adopt the exact original physical preparation in its actual bounded occurrence bank. -/
private def physicalBank : DependentVector fun entry : Fin actual.count =>
    Prepared source (Radial.cellAt actual entry).lower (Radial.cellAt actual entry).upper :=
  .cons (size := 0) physical .nil

/-- Adopt the exact original quotient projection preparation in the same actual occurrence bank. -/
private def projectedBank : DependentVector fun entry : Fin actual.count =>
    Prepared (Radial.project source (matrices entry))
      (Radial.cellAt actual entry).lower (Radial.cellAt actual entry).upper := .cons (size := 0) projected .nil

/-- Adopt the existing genuinely bounded original physical source program, without a program factory. -/
private def programs : Purelib.Data.Vector RefinementProgram actual.count := .cons (n := 0) sourceProgram .nil

/-- The supplied source bank retains its actual original whole-cell admission. -/
private theorem admitted (entry : Fin actual.count) : (programs entry).Admits
    ((physicalBank.get entry).turningCoefficient 5) := by
  cases sole_index entry
  exact sourceAdmitted

/-- Retain the ordered physical source fold once, reading the same original program bank. -/
private def geometric := RefinementProgram.geometricSum
  ((List.ofFn (fun entry : Fin actual.count => entry)).map programs)

/-- The original physical preparation, quotient preparation and admitted program remain the same retained caches. -/
example : physicalBank.get ⟨0, by decide⟩ = physical ∧ projectedBank.get ⟨0, by decide⟩ = projected ∧
    programs ⟨0, by decide⟩ = sourceProgram :=
  ⟨rfl, rfl, rfl⟩

/-- The actual signed physical bank pays its endpoint-residual discrepancy from the same retained period. -/
example {request : CertifiedProgram.Request} (prepared : period.Prepared request) :
    Gaussian.Norm.Basic.normSq
      (Primitive.pointValue (primitives prepared).2 prepared (Radial.coordinates start finish 1) -
        Primitive.pointValue (primitives prepared).2 prepared (Radial.coordinates start finish 0) +
          (comparison.traversal.crossings : Canonical) * prepared.cache.sample - geometric.sample prepared.index) ≤
      quarterRadius
        ((actual.count : Rational) * Purelib.Algebra.FiniteSum.Rational.Squares.coordinateSum
          ((List.ofFn (fun entry : Fin actual.count => entry)).map (fun entry =>
            4 * ((restrictions entry).determinant ^ 2 / minimums entry ^ 4 *
              (periodSource.programs (Radial.quadrant start finish (Radial.cellAt actual entry))).errorScale +
                (programs entry).errorScale)))) prepared.index :=
  Primitive.partition_sample_le periodSource period rfl prepared (primitives prepared).1
    (Primitive.ofPrepared_cells periodSource period rfl prepared) (primitives prepared).2
    (Primitive.ofPrepared_bank periodSource period rfl prepared)
    start finish source rfl original comparison actual matrices restrictions minimums
    matrices_original restrictions_original minimums_original physicalBank projectedBank programs admitted geometric rfl

namespace Words

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Algebra.FiniteSum.Rational
open Purelib.Topology.Chain

/-- Retain the genuine return curve between the same two original physical vertices. -/
private def returningCurve := segment finish start

/-- Retain the original return partition and its actual one bounded cell once. -/
private def returningPartition := Radial.partition finish start

/-- Read the original return cell from that same retained partition. -/
private def returningCell : Interval := Radial.cellAt returningPartition ⟨0, by decide⟩

/-- Retain the actual original return preparation once. -/
private def returning := Prepared.ofCurve returningCurve returningCell.lower returningCell.upper

/-- The return preparation reads the same actual original position at the complementary parameter. -/
private theorem returning_norm (time : Rational) :
    (returning.position 5 time).norm = (physical.position 5 (1 - time)).norm := by
  change (⟨((segment finish start).point time).re, ((segment finish start).point time).im⟩ :
    Pair Rational 5).norm = _
  rewrite [segment_reverse]
  rfl

/-- The genuine return source inherits the same actual whole-cell bounds at its complementary physical position. -/
private theorem returning_bounds (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (1 / 2 : Rational) ≤ (returning.position 5
      (returningCell.lower + (returningCell.upper - returningCell.lower) * time)).norm ∧
      (returning.position 5
        (returningCell.lower + (returningCell.upper - returningCell.lower) * time)).norm ≤ 24 := by
  have bounds := physical_bounds (1 - time) (reversed_inside time lower upper).1
    (reversed_inside time lower upper).2
  have originalTime : cell.lower + (cell.upper - cell.lower) * (1 - time) = 1 - time := by
    change (0 : Rational) + (1 - 0) * (1 - time) = 1 - time
    ring1
  have returnTime : returningCell.lower + (returningCell.upper - returningCell.lower) * time = time := by
    change (0 : Rational) + (1 - 0) * time = time
    ring1
  rewrite [originalTime] at bounds
  rewrite [returnTime, returning_norm]
  exact bounds

/-- Compute the actual return coefficient once, retaining its original physical endpoints and cell. -/
private def returningExpression := turningExpression finish start 5 returningCell.lower returningCell.upper

/-- Its original rational coefficient has genuine whole-cell bounds from the same physical source. -/
private theorem returningExpression_bounds : RefinementProgram.RationalBounds returningExpression (1 / 2) 24
    (((returningCell.upper - returningCell.lower) * (finish.re * start.im - finish.im * start.re)) ^ 2) :=
  turningExpression_bounds returningCurve finish start rfl returning 5 returningExpression rfl
    (1 / 2) 24 (by decide) returning_bounds

/-- Retain the actual bound-derived return program once, independently of its scanner and period. -/
private def returningProgram := RefinementProgram.ofRational returningExpression (1 / 2) 24 _
  returningExpression_bounds

/-- Genuine source bounds derive the actual return coefficient admission. -/
private theorem returningAdmitted : returningProgram.Admits (returning.turningCoefficient 5) :=
  turningExpression_admits returningCurve finish start rfl returning 5 returningExpression rfl
    (1 / 2) 24 (by decide) returning_bounds

/-- The return path's whole preparation retains its same curve derivative and polynomial cache. -/
private def returningWhole := returning.restrict 0 1

/-- Independently scan that actual original return edge with genuine whole-interval clearance. -/
private def returningComparison : Path.Winding.Comparison returningWhole.edge 5 :=
  let proper : returningWhole.edge.start < returningWhole.edge.stop := by
    rewrite [returningWhole.edge_start, returningWhole.edge_stop]
    decide
  let clearance := Segment.affine_clearance returningWhole.edge finish start
    (segment_edge_real _ _ returningWhole) (segment_edge_imaginary _ _ returningWhole) (by decide)
    ⟨returningWhole.edge.start, returningWhole.edge.stop, proper.le⟩
  Path.Winding.Comparison.scan returningWhole.edge (by decide) proper clearance

/-- The actual return radial matrix is computed from its same original cell and vertices once. -/
private def returningMatrix := Radial.parameterMatrix (Radial.quadrant finish start returningCell) finish start

/-- Retain its same actual original parameter restriction. -/
private def returningRestriction := Parameter.restrict returningMatrix returningCell.lower returningCell.upper

/-- Retain the return cell's actual genuine denominator floor. -/
private def returningMinimum := Radial.floor (Radial.quadrant finish start returningCell) finish start returningCell

/-- Retain the actual original return projection and its genuine derivative/preparation caches once. -/
private def returningProjected := Prepared.ofCurve (Radial.project returningCurve returningMatrix)
  returningCell.lower returningCell.upper

/-- The original two bounded edge positions are exhaustive. -/
private theorem positions : ∀ entry : Fin 2, entry = 0 ∨ entry = 1 := by decide

/-- Retain the same two actual original physical vertices. -/
private def points : VectorData Canonical 2 := .cons (n := 1) start (.cons (n := 0) finish .nil)

/-- The actual nominal source incidence of the two original curve occurrences. -/
private def starts (entry : Fin 2) : Fin 2 := entry

/-- Their actual nominal target incidence returns to the same original source vertex. -/
private def finishes : VectorData (Fin 2) 2 := .cons (n := 1) 1 (.cons (n := 0) 0 .nil)

/-- Adopt the exact original first curve and the same retained return curve. -/
private def curves : VectorData RationalCurve 2 := .cons (n := 1) source (.cons (n := 0) returningCurve .nil)

/-- Both original curve occurrences retain their actual nominal endpoint parents. -/
private theorem curves_original (entry : Fin 2) :
    curves entry = segment (points (starts entry)) (points (finishes entry)) := by
  rcases positions entry with rfl | rfl <;> rfl

/-- Retain both actual original whole-curve preparation caches. -/
private def whole : DependentVector fun entry : Fin 2 => Prepared (curves entry) 0 1 :=
  .cons (size := 1) original (.cons (size := 0) returningWhole .nil)

/-- Retain the two independently computed original scanner comparisons. -/
private def comparisons : DependentVector fun entry : Fin 2 => Path.Winding.Comparison (whole.get entry).edge 5 :=
  .cons (size := 1) comparison (.cons (size := 0) returningComparison .nil)

/-- Adopt the exact original first partition and its actual original return partition. -/
private def partitions : DependentVector fun entry : Fin 2 =>
    Purelib.Geometry.Rectangle.AxisPartition 0 1 (Radial.cuts (points (starts entry)) (points (finishes entry))) :=
  .cons (size := 1) actual (.cons (size := 0) returningPartition .nil)

/-- The return partition has exactly its actual original bounded position. -/
private theorem returning_index : ∀ entry : Fin returningPartition.count, entry = ⟨0, by decide⟩ := by decide

/-- Retain the actual two original matrix rows, adopting the whole first-row cache. -/
private def matrixRows : DependentVector fun entry : Fin 2 =>
    VectorData (Matrix2 Rational) (partitions.get entry).count :=
  .cons (size := 1) matrices (.cons (size := 0) (.cons (n := 0) returningMatrix .nil) .nil)

/-- Retain the actual two original restriction rows without rebuilding the original first row. -/
private def restrictionRows : DependentVector fun entry : Fin 2 =>
    VectorData (Matrix2 Rational) (partitions.get entry).count :=
  .cons (size := 1) restrictions (.cons (size := 0) (.cons (n := 0) returningRestriction .nil) .nil)

/-- Adopt the exact same original first floor row and its actual return row. -/
private def minimumRows : DependentVector fun entry : Fin 2 => VectorData Rational (partitions.get entry).count :=
  .cons (size := 1) minimums (.cons (size := 0) (.cons (n := 0) returningMinimum .nil) .nil)

/-- Both supplied matrix rows read their same actual original edge and cell parents. -/
private theorem matrixRows_original (entry : Fin 2) (index : Fin (partitions.get entry).count) :
    (matrixRows.get entry) index = Radial.parameterMatrix
      (Radial.quadrant (points (starts entry)) (points (finishes entry)) (Radial.cellAt (partitions.get entry) index))
      (points (starts entry)) (points (finishes entry)) := by
  rcases positions entry with rfl | rfl
  · exact matrices_original index
  · cases returning_index index
    rfl

/-- Every original restriction keeps the same original matrix and actual cell endpoints. -/
private theorem restrictionRows_original (entry : Fin 2) (index : Fin (partitions.get entry).count) :
    (restrictionRows.get entry) index = Parameter.restrict ((matrixRows.get entry) index)
      (Radial.cellAt (partitions.get entry) index).lower (Radial.cellAt (partitions.get entry) index).upper := by
  rcases positions entry with rfl | rfl
  · exact restrictions_original index
  · cases returning_index index
    rfl

/-- Every original floor is the actual same-cell endpoint floor. -/
private theorem minimumRows_original (entry : Fin 2) (index : Fin (partitions.get entry).count) :
    (minimumRows.get entry) index = Radial.floor
      (Radial.quadrant (points (starts entry)) (points (finishes entry)) (Radial.cellAt (partitions.get entry) index))
      (points (starts entry)) (points (finishes entry)) (Radial.cellAt (partitions.get entry) index) := by
  rcases positions entry with rfl | rfl
  · exact minimums_original index
  · cases returning_index index
    rfl

/-- Adopt the exact existing physical first row and the actual retained return preparation. -/
private def physicalRows : DependentVector fun entry : Fin 2 =>
    DependentVector fun index : Fin (partitions.get entry).count => Prepared (curves entry)
      (Radial.cellAt (partitions.get entry) index).lower (Radial.cellAt (partitions.get entry) index).upper :=
  .cons (size := 1) physicalBank (.cons (size := 0) (.cons (size := 0) returning .nil) .nil)

/-- Adopt the existing original projection first row and retain the actual return projection row. -/
private def projectedRows : DependentVector fun entry : Fin 2 =>
    DependentVector fun index : Fin (partitions.get entry).count =>
      Prepared (Radial.project (curves entry) ((matrixRows.get entry) index))
        (Radial.cellAt (partitions.get entry) index).lower (Radial.cellAt (partitions.get entry) index).upper :=
  .cons (size := 1) projectedBank (.cons (size := 0) (.cons (size := 0) returningProjected .nil) .nil)

/-- Retain the exact existing admitted first program row and the actual independently admitted return row. -/
private def programRows : DependentVector fun entry : Fin 2 =>
    VectorData RefinementProgram (partitions.get entry).count :=
  .cons (size := 1) programs (.cons (size := 0) (.cons (n := 0) returningProgram .nil) .nil)

/-- Each original source occurrence retains its genuine same-coefficient admission. -/
private theorem programRows_admitted (entry : Fin 2) (index : Fin (partitions.get entry).count) :
    ((programRows.get entry) index).Admits (((physicalRows.get entry).get index).turningCoefficient 5) := by
  rcases positions entry with rfl | rfl
  · exact admitted index
  · cases returning_index index
    exact returningAdmitted

/-- The two actual nominal original incidences close at their same physical starting vertex. -/
private theorem closedPath : PathBoundary.PathEndpoints starts finishes [0, 1] 0 0 := .cons (.cons (.nil 0))

/-- Materialize the actual ordered original edge/cell inventory once. -/
private def occurrences := Primitive.wordCells partitions [0, 1]

/-- Fold the same actually admitted original physical program occurrences once. -/
private def fullGeometric := RefinementProgram.geometricSum
  (occurrences.map (fun occurrence => (programRows.get occurrence.1) occurrence.2))

/-- The actual bounded inventory retains both original physical program occurrences in their true order. -/
example : occurrences.map (fun occurrence => (programRows.get occurrence.1) occurrence.2) =
    [sourceProgram, returningProgram] := by
  rewrite [show occurrences = Primitive.wordCells partitions [0, 1] from rfl, Primitive.wordCells_eq]
  rfl

/-- Materialize one original period primitive bank and both actual canonical row readings once. -/
private def realized {request : CertifiedProgram.Request} (prepared : period.Prepared request) :=
  let cached := primitives prepared
  let rows := Primitive.rowValues points starts finishes partitions cached.2
  (cached, rows)

/-- The realized cells remain the actual same supplied original period model's cells. -/
private theorem realized_cells {request : CertifiedProgram.Request} (prepared : period.Prepared request)
    (entry : Purelib.Geometry.Plane.Quadrant) :
    (realized prepared).1.1 entry = periodSource.preparedCell period rfl prepared entry :=
  Primitive.ofPrepared_cells periodSource period rfl prepared entry

/-- Each realized primitive remains the literal original primitive of its same cached period cell. -/
private theorem realized_bank {request : CertifiedProgram.Request} (prepared : period.Prepared request)
    (entry : Purelib.Geometry.Plane.Quadrant) : (realized prepared).1.2.get entry =
      DensePrimitive.ofPolynomial (Cell.Primitive.displacedPolynomial ((realized prepared).1.1 entry))
        Cell.Primitive.unitBox :=
  Primitive.ofPrepared_bank periodSource period rfl prepared entry

/-- Both cached row readings retain their actual original full cell partitions and primitive bank. -/
private theorem realized_rows {request : CertifiedProgram.Request} (prepared : period.Prepared request)
    (entry : Fin 2) : (realized prepared).2 entry = gaussianSum ((partitions.get entry).intervals.map
      (Primitive.cellValue (realized prepared).1.2 (points (starts entry)) (points (finishes entry)))) :=
  Primitive.rowValues_get points starts finishes partitions (realized prepared).1.2 entry

/-- The actual allowance retains every original physical occurrence and its genuine heterogeneous cell payment. -/
private def allowance (stage : Nat) : Rational :=
  (occurrences.length : Rational) * Squares.coordinateSum (occurrences.map (fun occurrence => quarterRadius
    (4 * (((restrictionRows.get occurrence.1) occurrence.2).determinant ^ 2 /
        (minimumRows.get occurrence.1) occurrence.2 ^ 4 *
      (periodSource.programs (Radial.quadrant (points (starts occurrence.1)) (points (finishes occurrence.1))
        (Radial.cellAt (partitions.get occurrence.1) occurrence.2))).errorScale +
        ((programRows.get occurrence.1) occurrence.2).errorScale)) stage))

/-- The actual two-edge physical source fold pays its derived same-period scanner residual. -/
private theorem closed_sample_le {request : CertifiedProgram.Request} (prepared : period.Prepared request) :
    Gaussian.Norm.Basic.normSq ((Primitive.wordCrossings comparisons [0, 1] : Canonical) * prepared.cache.sample -
      fullGeometric.sample prepared.index) ≤ allowance prepared.index := by
  have paid := Primitive.word_sample_le periodSource period rfl prepared (realized prepared).1.1
    (realized_cells prepared) (realized prepared).1.2 (realized_bank prepared)
    points starts finishes curves curves_original whole comparisons partitions
    matrixRows restrictionRows minimumRows matrixRows_original restrictionRows_original minimumRows_original
    physicalRows projectedRows programRows programRows_admitted (realized prepared).2 (realized_rows prepared)
    closedPath occurrences rfl fullGeometric rfl
  have cancellation : Primitive.pointValue (realized prepared).1.2 prepared
        ⟨(points 0).re, (points 0).im⟩ -
      Primitive.pointValue (realized prepared).1.2 prepared ⟨(points 0).re, (points 0).im⟩ +
      (Primitive.wordCrossings comparisons [0, 1] : Canonical) * prepared.cache.sample =
        (Primitive.wordCrossings comparisons [0, 1] : Canonical) * prepared.cache.sample := by ring1
  rewrite [cancellation] at paid
  exact paid

/-- The actual original clockwise whole path derives zero positive-cut crossings from its own cell. -/
private theorem outward_crossings : comparison.traversal.crossings = 0 := by
  have count := Radial.Winding.partition_crossings start finish source rfl original 5 comparison actual
  rewrite [show actual.intervals = [cell] from rfl] at count
  dsimp only [List.foldr] at count
  rewrite [show Radial.quadrant start finish cell = 0 by decide] at count
  exact count.trans (by decide)

/-- The original return scan independently derives zero cut crossings from its actual same-quadrant cell. -/
private theorem returning_crossings : returningComparison.traversal.crossings = 0 := by
  have count := Radial.Winding.partition_crossings finish start returningCurve rfl returningWhole 5
    returningComparison returningPartition
  rewrite [show returningPartition.intervals = [returningCell] from rfl] at count
  dsimp only [List.foldr] at count
  rewrite [show Radial.quadrant finish start returningCell = 0 by decide] at count
  exact count.trans (by decide)

/-- Its two actual independent scanner caches derive zero total signed correction for this closed physical retrace. -/
private theorem closed_crossings : Primitive.wordCrossings comparisons [0, 1] = 0 := by
  rewrite [Primitive.wordCrossings_eq]
  change comparison.traversal.crossings + (returningComparison.traversal.crossings + 0) = (0 : Int)
  rewrite [outward_crossings, returning_crossings]
  decide

/-- Genuine physical admissions pay the actual closed source sample without an assumed source balance. -/
example {request : CertifiedProgram.Request} (prepared : period.Prepared request) :
    Gaussian.Norm.Basic.normSq (fullGeometric.sample prepared.index) ≤ allowance prepared.index := by
  have paid := closed_sample_le prepared
  rewrite [closed_crossings] at paid
  change Gaussian.Norm.Basic.normSq ((0 : Canonical) * prepared.cache.sample -
    fullGeometric.sample prepared.index) ≤ _ at paid
  rewrite [show (0 : Canonical) * prepared.cache.sample - fullGeometric.sample prepared.index =
    -(fullGeometric.sample prepared.index) by ring1, Gaussian.Norm.Basic.normSq_neg] at paid
  exact paid

/-- Retain each original raw edge reading once for the same actual axis-ended physical word. -/
private def raws := Primitive.rawValues whole

/-- Retain each actual original signed scanner displacement once. -/
private def turns := Primitive.turnValues comparisons

/-- Actual original outward source zero exclusion comes from its independent scanner bank. -/
example : points (starts 0) ≠ 0 :=
  Primitive.initial_nonzero points starts finishes curves curves_original whole comparisons 0

/-- The included positive-real endpoint remains nonzero by its same original terminal scanner cache. -/
example : points (finishes 0) ≠ 0 :=
  Primitive.terminal_nonzero points starts finishes curves curves_original whole comparisons 0

/-- The same actual first scan supplies the original open word's zero signed cut count. -/
private theorem open_crossings : Primitive.wordCrossings comparisons [0] = 0 := by
  rewrite [Primitive.wordCrossings_eq]
  change comparison.traversal.crossings + 0 = (0 : Int)
  rewrite [outward_crossings]
  decide

/-- The exact positive-real terminal axis has phase zero, leaving the original clockwise raw quarter reading. -/
example : ([0] : List (Fin 2)).foldr (fun entry total => raws entry + total) 0 = -1 := by
  have path : PathBoundary.PathEndpoints starts finishes [0] 0 1 := .cons (.nil 1)
  have actual := Primitive.word_raw_eq points starts finishes curves curves_original whole comparisons raws
    (Primitive.rawValues_get whole) path
  rewrite [open_crossings] at actual
  change _ = (0 : Int) - 1 + 4 * 0 at actual
  exact actual.trans (by decide)

/-- Original closure makes the actual out-and-return displacement zero without another endpoint normalization. -/
example : Lifted.sum (by decide : (0 : Rational) < 5) turns [0, 1] = Lifted.zero (by decide) := by
  have actual := Primitive.closed_word_turn points starts finishes curves curves_original whole comparisons
    (by decide) turns (Primitive.turnValues_get comparisons) closedPath
  rewrite [closed_crossings] at actual
  exact actual

/-- The same original closed raw sum is four times the winding of that actual retained lifted word. -/
example : ([0, 1] : List (Fin 2)).foldr (fun entry total => raws entry + total) 0 =
    4 * (Lifted.sum (by decide : (0 : Rational) < 5) turns [0, 1]).winding :=
  Primitive.closed_word_raw_eq_four_mul points starts finishes curves curves_original whole comparisons
    (by decide) raws (Primitive.rawValues_get whole) turns (Primitive.turnValues_get comparisons) closedPath

/-- Fold the actual original physical source outputs once over the same stored occurrence word. -/
private def fullOutput := RefinementProgram.outputSum
  (occurrences.map (fun occurrence => (programRows.get occurrence.1) occurrence.2))

/-- Retain the actual original four-side period source output once. -/
private def periodOutput := RefinementProgram.outputSum periodSource.word

/-- Retain the geometric fold of those same original period programs once. -/
private def periodGeometric := RefinementProgram.geometricSum periodSource.word

/-- Retain the same actual closed source's completed whole-output observation controller once. -/
private def fullComparison := RefinementProgram.outputSum_equivalent_geometricSum_ofOutputs
  (occurrences.map (fun occurrence => (programRows.get occurrence.1) occurrence.2))
  fullOutput fullGeometric rfl rfl

/-- Retain the same canonical period's completed whole-output observation controller once. -/
private def periodComparison := RefinementProgram.outputSum_equivalent_geometricSum_ofOutputs
  periodSource.word periodOutput periodGeometric rfl rfl

/-- Genuine cell admissions compare the closed source through both retained whole-observation controllers. -/
private def closedComparison := Primitive.closed_word_output_equivalent_ofComparisons periodSource period rfl
  points starts finishes curves curves_original whole comparisons partitions
  matrixRows restrictionRows minimumRows matrixRows_original restrictionRows_original minimumRows_original
  physicalRows projectedRows programRows programRows_admitted closedPath occurrences rfl
  fullOutput periodOutput fullGeometric periodGeometric rfl rfl rfl rfl
  fullComparison periodComparison

/-- Adopting both exact original whole-observation controllers preserves the complete previous comparison value. -/
private theorem closedComparison_previous : closedComparison =
    Primitive.closed_word_output_equivalent periodSource period rfl
  points starts finishes curves curves_original whole comparisons partitions
  matrixRows restrictionRows minimumRows matrixRows_original restrictionRows_original minimumRows_original
  physicalRows projectedRows programRows programRows_admitted closedPath occurrences rfl
  fullOutput periodOutput fullGeometric periodGeometric rfl rfl rfl rfl :=
  Primitive.closed_word_output_equivalent_ofComparisons_original periodSource period rfl
  points starts finishes curves curves_original whole comparisons partitions
  matrixRows restrictionRows minimumRows matrixRows_original restrictionRows_original minimumRows_original
  physicalRows projectedRows programRows programRows_admitted closedPath occurrences rfl
  fullOutput periodOutput fullGeometric periodGeometric rfl rfl rfl rfl
    fullComparison periodComparison rfl rfl

/-- Retain the genuine original closed word's whole signed displacement once. -/
private def displacement := Lifted.sum (by decide : (0 : Rational) < 5) turns [0, 1]

/-- Adopt the original first scanner's saved initial direction as the source lift. -/
private def initialLift := Lifted.positiveTurn (by decide : (0 : Rational) < 5)
  comparison.traversal.initial.direction

/-- The initial lift is on the genuine original physical base ray, through its retained sample. -/
private theorem initialLift_original : initialLift.direction.value =
    Direction.normalizedPair (⟨(points 0).re, (points 0).im⟩ : Pair Rational 5) :=
  Primitive.initial_direction_value points starts finishes curves curves_original whole comparisons 0

/-- Compose only the missing terminal lift from the same cached initial lift and whole displacement. -/
private def terminalLift := Lifted.compose initialLift displacement

/-- Compute the initial correction from the actual retained closed word and both actual lifted endpoints. -/
private def initialCorrection := Primitive.closed_word_correction
  points starts finishes curves curves_original whole comparisons (by decide) turns
  (Primitive.turnValues_get comparisons) closedPath displacement rfl initialLift terminalLift initialLift_original rfl

/-- The computed correction is the same original independent scanner fold, with no supplied count equation. -/
private theorem initialCorrection_value : initialCorrection.value = Primitive.wordCrossings comparisons [0, 1] :=
  Primitive.closed_word_correction_value points starts finishes curves curves_original whole comparisons
    (by decide) turns (Primitive.turnValues_get comparisons) closedPath displacement rfl
    initialLift terminalLift initialLift_original rfl

/-- Adopt the same completed closed-source controller at its own geometry-derived initial integer. -/
private def initialPeriod := Primitive.closed_word_output_equivalent_ofCorrection periodSource period rfl
  points starts finishes curves curves_original whole comparisons partitions
  matrixRows restrictionRows minimumRows matrixRows_original restrictionRows_original minimumRows_original
  physicalRows projectedRows programRows programRows_admitted closedPath occurrences rfl
  fullOutput periodOutput fullGeometric periodGeometric rfl rfl rfl rfl fullComparison periodComparison
  (by decide) turns (Primitive.turnValues_get comparisons) displacement rfl
  initialLift terminalLift initialLift_original rfl initialCorrection rfl closedComparison rfl

/-- The initial-integer reading retains the complete same prior source comparison after scalar index transport. -/
private theorem initialPeriod_previous : initialPeriod =
    Eq.ndrec (motive := fun integer : Int => NamedEquivalent fullOutput.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (integer : Canonical)) periodOutput).name)
      closedComparison initialCorrection_value.symm :=
  Primitive.closed_word_output_equivalent_ofCorrection_original periodSource period rfl
    points starts finishes curves curves_original whole comparisons partitions
    matrixRows restrictionRows minimumRows matrixRows_original restrictionRows_original minimumRows_original
    physicalRows projectedRows programRows programRows_admitted closedPath occurrences rfl
    fullOutput periodOutput fullGeometric periodGeometric rfl rfl rfl rfl fullComparison periodComparison
    (by decide) turns (Primitive.turnValues_get comparisons) displacement rfl
    initialLift terminalLift initialLift_original rfl initialCorrection rfl closedComparison rfl initialCorrection_value

/-- Request the actual source-period reading from both original chronological observation starts. -/
private def initialRequest (leftStart rightStart : Nat) (tolerance : Rational) (positive : 0 < tolerance) :=
  initialPeriod.compare leftStart rightStart tolerance positive

/-- Both actual chronological lower bounds survive the same retained geometry-selected period comparison. -/
example (leftStart rightStart : Nat) (tolerance : Rational) (positive : 0 < tolerance) :
    leftStart ≤ (initialRequest leftStart rightStart tolerance positive).leftIndex ∧
      rightStart ≤ (initialRequest leftStart rightStart tolerance positive).rightIndex :=
  ⟨(initialRequest leftStart rightStart tolerance positive).left_ge,
    (initialRequest leftStart rightStart tolerance positive).right_ge⟩

/-- The actual independent zero scanner count makes the genuine admitted physical retrace operationally zero. -/
private def closedZero : NamedEquivalent fullOutput.name (CoherentNamed.Coherence.exact 0).name := by
  have comparison := closedComparison
  rewrite [closed_crossings] at comparison
  exact comparison.trans (Purelib.Approximation.Gaussian.Arithmetic.Mul.coherentMul_zero_left periodOutput)

/-- An already sufficient actual stage request adopts the same supplied original period cache. -/
private def adoptedStage (stage : Nat) (cache : CertifiedProgram.CachedModel Diamond.Source.periodOperations)
    (cache_original : cache = period.stage stage) : period.State :=
  let radius := quarterRadius period.errorScale stage
  have fine : radius < radius + 1 := by
    have translated := Arithmetic.add_lt_add_left_direct (by decide : (0 : Rational) < 1) radius
    exact (show radius = radius + 0 by ring1).trans_lt translated
  have positive : 0 < radius + 1 :=
    (quarterRadius_nonneg period.errorScale_nonneg stage).trans_lt fine
  (CertifiedProgram.Program.Prepared.ofCache period stage cache cache_original (radius + 1) positive fine).toState

/-- The actual adopter reads the supplied original cache, rather than executing the stage factory again. -/
example (stage : Nat) (cache : CertifiedProgram.CachedModel Diamond.Source.periodOperations)
    (cache_original : cache = period.stage stage) :
    (adoptedStage stage cache cache_original).1.current = stage ∧
      (adoptedStage stage cache cache_original).2.index = stage ∧
        (adoptedStage stage cache cache_original).2.cache = cache := ⟨rfl, rfl, rfl⟩

end Words

namespace Prefixes

open Purelib.Topology.Chain
open Purelib.Geometry.Plane (Point Quadrant)

/-- Retain the actual non-axis midpoint of the same original physical path. -/
private def point := Radial.coordinates start finish (1 / 2)

/-- Retain the original quadrant selector and its genuine closed-membership witness once. -/
private def selected := Quadrant.select point

/-- Read the actual selected radial fraction once, with its original point and quadrant retained. -/
private def time := (Quadrant.unrotate selected.val point).y /
  ((Quadrant.unrotate selected.val point).x + (Quadrant.unrotate selected.val point).y)

/-- Its original independent physical scanner gives the same actual midpoint's zero exclusion. -/
private theorem nonzero : point ≠ ⟨0, 0⟩ :=
  Radial.coordinates_nonzero_of_comparison start finish source rfl original 5 comparison (1 / 2) (by decide)

/-- The actual selected denominator is positive from the same original nonzero point. -/
example : 0 < (Quadrant.unrotate selected.val point).x + (Quadrant.unrotate selected.val point).y :=
  Quadrant.radius_positive selected.val point selected.property nonzero

/-- The actual original geometric fraction has its genuine unit-side bounds. -/
private theorem inside : 0 ≤ time ∧ time ≤ 1 :=
  Quadrant.parameter_bounds selected.val point selected.property nonzero

/-- Exact original geometric readbacks keep this same non-axis endpoint and its actual selected parameter. -/
example : point = (⟨1 / 2, 1⟩ : Point Rational) ∧ selected.val = 0 ∧ time = 2 / 3 := by decide

/-- The prefix adopts the same original period curve, derivative and cleared coordinate banks. -/
private def initialInterval := (periodSource.preparations.get selected.val).restrict 0 time

/-- Cache the true original non-unit prefix coefficient once. -/
private def expression := periodSource.intervalExpression selected.val 0 time

/-- Retain the genuine bound-derived prefix program using the same source reciprocal and block. -/
private def program := periodSource.intervalProgram selected.val 0 time (by decide) inside
  initialInterval expression rfl

/-- Original whole-cell geometry and tangent identities derive the actual prefix program's admission. -/
private theorem admitted : program.Admits (initialInterval.turningCoefficient 5) :=
  periodSource.interval_admitted selected.val 0 time (by decide) inside initialInterval expression rfl

/-- The prefix sample is paid by the actual same original quarter-cell primitive at its true radial endpoint. -/
example {request : CertifiedProgram.Request} (prepared : period.Prepared request) :
    Gaussian.Norm.Basic.normSq
      (((primitives prepared).2.get selected.val).value.eval (⟨time, 0⟩ : Canonical) -
        ((primitives prepared).2.get selected.val).value.eval 0 - (program.model prepared.index).integralSample) ≤
      quarterRadius (4 * ((time - 0) ^ 2 * (periodSource.programs selected.val).errorScale + program.errorScale))
        prepared.index :=
  Primitive.interval_sample_le periodSource period rfl prepared (primitives prepared).1
    (Primitive.ofPrepared_cells periodSource period rfl prepared) (primitives prepared).2
    (Primitive.ofPrepared_bank periodSource period rfl prepared)
    selected.val 0 time (by decide) inside initialInterval program admitted

/-- The actual descending interval keeps the same original source derivative bank. -/
private def descending := (periodSource.preparations.get selected.val).restrict time 0

/-- Its actual negative-width source coefficient is independently retained. -/
private def descendingExpression := periodSource.intervalExpression selected.val time 0

/-- The same genuine bounds construct an actual descending interval program without an orientation assumption. -/
private def descendingProgram := periodSource.intervalProgram selected.val time 0 inside (by decide)
  descending descendingExpression rfl

/-- The original descending coefficient has its genuine whole-cell admission. -/
example : descendingProgram.Admits (descending.turningCoefficient 5) :=
  periodSource.interval_admitted selected.val time 0 inside (by decide) descending descendingExpression rfl

/-- Equal actual endpoints keep the original source derivative and admit a genuine zero-width coefficient. -/
private def stationary := (periodSource.preparations.get selected.val).restrict time time

/-- Retain that same actual stationary coefficient once. -/
private def stationaryExpression := periodSource.intervalExpression selected.val time time

/-- The actual bound-derived zero-width program retains its genuine source ownership. -/
private def stationaryProgram := periodSource.intervalProgram selected.val time time inside inside
  stationary stationaryExpression rfl

/-- The zero-width program has zero geometric error scale by its original source-width readback. -/
example : stationaryProgram.errorScale = 0 := by
  have actual := periodSource.intervalProgram_errorScale selected.val time time inside inside
    stationary stationaryExpression rfl
  exact actual.trans (by ring1)

/-- A genuine parameter-one source reuses those exact original curve and preparation banks. -/
private def unitSource := Diamond.Source.ofPrepared 1 (by decide) periodSource.curves periodSource.curves_eq
  periodSource.preparations

/-- Cache the actual parameter-one prefix coefficient separately, preserving both original parameter units. -/
private def unitExpression := unitSource.intervalExpression selected.val 0 time

/-- This independent unit-parameter program adopts the exact same physical prefix preparation. -/
private def unitProgram := unitSource.intervalProgram selected.val 0 time (by decide) inside
  initialInterval unitExpression rfl

/-- Both parameters have separately proved admissions on the same original retained prefix geometry. -/
example : unitProgram.Admits (initialInterval.turningCoefficient 1) ∧
    program.Admits (initialInterval.turningCoefficient 5) :=
  ⟨unitSource.interval_admitted selected.val 0 time (by decide) inside initialInterval unitExpression rfl, admitted⟩

/-- Retain each actual original quarter output once for the endpoint occurrence banks. -/
private def quarterOutputs := vectorOfFn fun entry : Quadrant => (periodSource.programs entry).output

/-- Every cached endpoint head observation belongs to that exact original quarter program. -/
private theorem quarterOutputs_original (entry : Quadrant) :
    quarterOutputs entry = (periodSource.programs entry).output := vectorOfFn_apply _ entry

/-- Adopt the two existing original whole-period folds from the actual physical-word client. -/
private def periodFold := (Words.periodOutput, Words.periodGeometric)

/-- Those actual whole folds realize their same original period programs through supplied head observations. -/
private def periodEquivalent := RefinementProgram.outputSum_equivalent_geometricSum_ofObservations
  periodSource.programs quarterOutputs quarterOutputs_original [0, 1, 2, 3]
  periodFold.1 periodFold.2 rfl rfl

/-- The same actual original period geometric fold reads the supplied preparation's retained whole sample. -/
private theorem periodFold_sample {request : CertifiedProgram.Request} (prepared : period.Prepared request) :
    periodFold.2.sample prepared.index = prepared.cache.sample := by
  change (RefinementProgram.geometricSum periodSource.word).sample prepared.index = _
  exact (periodSource.periodProgram_sample prepared.index).symm.trans
    (congrArg (fun cache : CertifiedProgram.CachedModel Diamond.Source.periodOperations => cache.sample)
      prepared.cache_eq).symm

/-- Cache the already admitted original non-axis prefix's actual output once. -/
private def output := program.output

/-- Retain the actual original occurrence output and geometric folds once. -/
private def raw := Endpoint.folds periodSource selected.val program quarterOutputs output

/-- The non-axis endpoint applies the original included-cut branch to those supplied original folds. -/
private def endpoint := Endpoint.ofFolds selected.val time raw periodFold

/-- Every original bounded quarter occurrence is retained before the one real prefix occurrence. -/
example : Endpoint.occurrences 3 = [some 0, some 1, some 2, none] := rfl

/-- The actual first-quadrant prefix preserves its one true source occurrence. -/
example : Endpoint.occurrences 0 = [none] := rfl

/-- The actual supplied non-axis endpoint fold has its own operational source comparison. -/
private def endpointEquivalent := Endpoint.equivalent selected.val time raw periodFold endpoint rfl
  (Endpoint.folds_equivalent periodSource selected.val program quarterOutputs output
    quarterOutputs_original rfl raw
    (Endpoint.folds_output periodSource selected.val program quarterOutputs output
      quarterOutputs_original rfl)
    (Endpoint.folds_geometric periodSource selected.val program quarterOutputs output))
  periodEquivalent

/-- Genuine geometry and admission pay this actual endpoint's sample against the same supplied period primitive. -/
example {request : CertifiedProgram.Request} (prepared : period.Prepared request) :
    Gaussian.Norm.Basic.normSq (Primitive.pointValue (primitives prepared).2 prepared point -
      endpoint.2.sample prepared.index) ≤
      quarterRadius (4 * ((time - 0) ^ 2 * (periodSource.programs selected.val).errorScale + program.errorScale))
        prepared.index :=
  Endpoint.point_sample_le periodSource period rfl prepared (primitives prepared).1
    (Primitive.ofPrepared_cells periodSource period rfl prepared) (primitives prepared).2
    (Primitive.ofPrepared_bank periodSource period rfl prepared)
    point selected.val selected.property nonzero time rfl initialInterval program admitted
    raw periodFold endpoint (Endpoint.folds_geometric periodSource selected.val program
      quarterOutputs output) (periodFold_sample prepared) rfl

/-- The alternate closed-quadrant view of the positive real axis keeps its original quarter-three preparation. -/
private def cutInterval := (periodSource.preparations.get 3).restrict 0 1

/-- Retain the actual original coefficient at that included-cut endpoint once. -/
private def cutExpression := periodSource.intervalExpression 3 0 1

/-- Its true endpoint program reuses the same original period source bounds and polynomial-cache schedule. -/
private def cutProgram := periodSource.intervalProgram 3 0 1 (by decide) (by decide)
  cutInterval cutExpression rfl

/-- The actual original positive-cut prefix has a genuine coefficient admission. -/
private theorem cutAdmitted : cutProgram.Admits (cutInterval.turningCoefficient 5) :=
  periodSource.interval_admitted 3 0 1 (by decide) (by decide) cutInterval cutExpression rfl

/-- Retain the real included-cut prefix output once. -/
private def cutOutput := cutProgram.output

/-- The included-cut raw bank retains three actual preceding quarter occurrences and its actual fourth prefix. -/
private def cutRaw := Endpoint.folds periodSource 3 cutProgram quarterOutputs cutOutput

/-- Both actual source readings apply the literal same-period subtraction at the included positive cut. -/
private def cutEndpoint := Endpoint.ofFolds 3 1 cutRaw periodFold

/-- The correction retains the actual period output and geometric objects on the two branches. -/
example : cutEndpoint.1 = Coherent.Additive.subtractName cutRaw.1 periodFold.1 ∧
    cutEndpoint.2 = cutRaw.2.sub periodFold.2 := ⟨rfl, rfl⟩

/-- Genuine occurrence comparisons justify the actual retained positive-cut endpoint output. -/
private def cutEquivalent := Endpoint.equivalent 3 1 cutRaw periodFold cutEndpoint rfl
  (Endpoint.folds_equivalent periodSource 3 cutProgram quarterOutputs cutOutput
    quarterOutputs_original rfl cutRaw
    (Endpoint.folds_output periodSource 3 cutProgram quarterOutputs cutOutput
      quarterOutputs_original rfl)
    (Endpoint.folds_geometric periodSource 3 cutProgram quarterOutputs cutOutput))
  periodEquivalent

/-- The actual included-cut point has the same primitive/source estimate with its genuine period subtraction. -/
example {request : CertifiedProgram.Request} (prepared : period.Prepared request) :
    Gaussian.Norm.Basic.normSq (Primitive.pointValue (primitives prepared).2 prepared ⟨1, 0⟩ -
      cutEndpoint.2.sample prepared.index) ≤
      quarterRadius (4 * (((1 : Rational) - 0) ^ 2 * (periodSource.programs 3).errorScale + cutProgram.errorScale))
        prepared.index :=
  Endpoint.point_sample_le periodSource period rfl prepared (primitives prepared).1
    (Primitive.ofPrepared_cells periodSource period rfl prepared) (primitives prepared).2
    (Primitive.ofPrepared_bank periodSource period rfl prepared)
    ⟨1, 0⟩ 3 (by decide) (by decide) 1 (by decide) cutInterval cutProgram cutAdmitted
    cutRaw periodFold cutEndpoint (Endpoint.folds_geometric periodSource 3 cutProgram
      quarterOutputs cutOutput) (periodFold_sample prepared) rfl

/-- The original upper-axis source endpoint uses the exact first quarter program and its retained output. -/
private def upperRaw := Endpoint.folds periodSource 0 (periodSource.programs 0) quarterOutputs (quarterOutputs 0)

/-- Its non-cut endpoint reading keeps the same actual source and geometric folds. -/
private def upperEndpoint := Endpoint.ofFolds 0 1 upperRaw periodFold

/-- Enumerate the actual outward physical word's original cell occurrences once. -/
private def openOccurrences := Primitive.wordCells Words.partitions [0]

/-- Retain actual physical output observations by their same original edge and bounded-cell parents. -/
private def physicalOutputs : DependentVector fun entry : Fin 2 =>
    Purelib.Data.Vector CoherentNamed (Words.partitions.get entry).count :=
  DependentVector.ofFn fun entry => vectorOfFn fun cell => ((Words.programRows.get entry) cell).output

/-- Every retained physical head remains the actual output of that exact original source program. -/
private theorem physicalOutputs_original (occurrence : Primitive.CellOccurrence Words.partitions) :
    (physicalOutputs.get occurrence.1) occurrence.2 = ((Words.programRows.get occurrence.1) occurrence.2).output := by
  change ((DependentVector.ofFn (fun entry : Fin 2 => vectorOfFn fun cell =>
    ((Words.programRows.get entry) cell).output)).get occurrence.1) occurrence.2 = _
  rewrite [DependentVector.ofFn_get]
  exact vectorOfFn_apply _ occurrence.2

/-- The actual open whole-output fold reads only the supplied original physical head observations. -/
private def openOutput := Coherent.Additive.Sum.sumList
  (openOccurrences.map (fun occurrence => (physicalOutputs.get occurrence.1) occurrence.2))

/-- The same actual open word retains its independent equal-index geometric fold. -/
private def openGeometric := RefinementProgram.geometricSum
  (openOccurrences.map (fun occurrence => (Words.programRows.get occurrence.1) occurrence.2))

/-- Supplied retained head observations have their exact same original ordered output-fold provenance. -/
private theorem observedOutput_original (occurrences : List (Primitive.CellOccurrence Words.partitions)) :
    Coherent.Additive.Sum.sumList
      (occurrences.map (fun occurrence => (physicalOutputs.get occurrence.1) occurrence.2)) =
    RefinementProgram.outputSum
      (occurrences.map (fun occurrence => (Words.programRows.get occurrence.1) occurrence.2)) := by
  rewrite [RefinementProgram.outputSum_eq_sumList, Purelib.Data.List.Map.map_map]
  apply congrArg Coherent.Additive.Sum.sumList
  exact Purelib.Data.List.Map.map_congr_left (fun occurrence _ => physicalOutputs_original occurrence)

/-- Every actual open-output occurrence has the exact original program-output fold provenance. -/
private theorem openOutput_original : openOutput = RefinementProgram.outputSum
    (openOccurrences.map (fun occurrence => (Words.programRows.get occurrence.1) occurrence.2)) :=
  observedOutput_original openOccurrences

/-- Genuine physical and endpoint admissions derive this actual axis-ended open source's operational residual.

The original clockwise physical word retains its independently computed
zero cut count and raw negative quarter. Its upper-axis prefix and alternate
positive-cut endpoint use the same original period fold and true source
programs, including the literal quadrant-three period subtraction.
-/
private def comparisonFor {word : List (Fin 2)}
    (path : PathBoundary.PathEndpoints Words.starts Words.finishes word 0 1)
    (occurrences : List (Primitive.CellOccurrence Words.partitions))
    (occurrences_original : occurrences = Primitive.wordCells Words.partitions word)
    (output : CoherentNamed) (output_original : output = RefinementProgram.outputSum
      (occurrences.map (fun occurrence => (Words.programRows.get occurrence.1) occurrence.2)))
    (geometric : Geometric.GeometricApproximation)
    (geometric_original : geometric = RefinementProgram.geometricSum
      (occurrences.map (fun occurrence => (Words.programRows.get occurrence.1) occurrence.2))) :=
  Primitive.word_output_equivalent periodSource period rfl
  Words.points Words.starts Words.finishes Words.curves Words.curves_original Words.whole Words.comparisons
  Words.partitions Words.matrixRows Words.restrictionRows Words.minimumRows Words.matrixRows_original
  Words.restrictionRows_original Words.minimumRows_original Words.physicalRows Words.projectedRows
  Words.programRows Words.programRows_admitted
  path occurrences occurrences_original geometric geometric_original
  0 3 (by decide) (by decide) (by decide) (by decide) 1 1 (by decide) (by decide)
  (periodSource.preparations.get 0) cutInterval (periodSource.programs 0) cutProgram
  (periodSource.admitted 0) cutAdmitted upperRaw cutRaw periodFold upperEndpoint cutEndpoint
  (Endpoint.folds_geometric periodSource 0 (periodSource.programs 0) quarterOutputs (quarterOutputs 0))
  (Endpoint.folds_geometric periodSource 3 cutProgram quarterOutputs cutOutput) rfl rfl rfl
  (fun occurrence => (physicalOutputs.get occurrence.1) occurrence.2) physicalOutputs_original
  quarterOutputs quarterOutputs_original (quarterOutputs 0) cutOutput (quarterOutputs_original 0) rfl
  output output_original
  (Endpoint.folds_output periodSource 0 (periodSource.programs 0) quarterOutputs (quarterOutputs 0)
    quarterOutputs_original (quarterOutputs_original 0))
  (Endpoint.folds_output periodSource 3 cutProgram quarterOutputs cutOutput quarterOutputs_original rfl) rfl

/-- The actual one-edge clockwise source retains its genuine endpoint and original source-output caches. -/
private def openComparison := comparisonFor (.cons (.nil 1)) openOccurrences rfl
  openOutput openOutput_original openGeometric rfl

/-- Retain the exhaustive original cell occurrences of a genuine retraced and then open three-edge word. -/
private def repeatedOccurrences := Primitive.wordCells Words.partitions [0, 1, 0]

/-- Repeated physical occurrences read their same retained head observations in actual word order. -/
private def repeatedOutput := Coherent.Additive.Sum.sumList
  (repeatedOccurrences.map (fun occurrence => (physicalOutputs.get occurrence.1) occurrence.2))

/-- The same repeated actual word retains its original equal-index geometric fold once. -/
private def repeatedGeometric := RefinementProgram.geometricSum
  (repeatedOccurrences.map (fun occurrence => (Words.programRows.get occurrence.1) occurrence.2))

/-- The true three-edge open incidence path reuses the same source and endpoint banks without a desired balance. -/
private def repeatedComparison := comparisonFor (.cons (.cons (.cons (.nil 1)))) repeatedOccurrences rfl
  repeatedOutput (observedOutput_original repeatedOccurrences) repeatedGeometric rfl

/-- Every repeated original physical source occurrence remains present in its same admitted ordered program bank. -/
example : repeatedOccurrences.map (fun occurrence => (Words.programRows.get occurrence.1) occurrence.2) =
    [sourceProgram, Words.returningProgram, sourceProgram] := by
  rewrite [show repeatedOccurrences = Primitive.wordCells Words.partitions [0, 1, 0] from rfl,
    Primitive.wordCells_eq]
  rfl

/-- The same canonical period fold is adopted as both sides of its exact original ordered source comparison. -/
private def actualPeriod : RefinementProgram.OutputSumComparison periodSource.word periodSource.word :=
  RefinementProgram.OutputSumComparison.ofOutputs periodFold.1 periodFold.1 rfl rfl
    (NamedEquivalent.refl periodFold.1.name)

/-- Normalize the genuine original open source using one actual supplied period state and its paid preparation. -/
private def normalizeFor {word : List (Fin 2)}
    (path : PathBoundary.PathEndpoints Words.starts Words.finishes word 0 1)
    (occurrences : List (Primitive.CellOccurrence Words.partitions))
    (occurrences_original : occurrences = Primitive.wordCells Words.partitions word)
    (output : CoherentNamed) (output_original : output = RefinementProgram.outputSum
      (occurrences.map (fun occurrence => (Words.programRows.get occurrence.1) occurrence.2)))
    (geometric : Geometric.GeometricApproximation)
    (geometric_original : geometric = RefinementProgram.geometricSum
      (occurrences.map (fun occurrence => (Words.programRows.get occurrence.1) occurrence.2)))
    {request : CertifiedProgram.Request} (prepared : period.Prepared request) :=
  Primitive.normalize_word periodSource period rfl
  Words.points Words.starts Words.finishes Words.curves Words.curves_original Words.whole Words.comparisons
  Words.partitions Words.matrixRows Words.restrictionRows Words.minimumRows Words.matrixRows_original
  Words.restrictionRows_original Words.minimumRows_original Words.physicalRows Words.projectedRows
  Words.programRows Words.programRows_admitted
  path occurrences occurrences_original geometric geometric_original
  0 3 (by decide) (by decide) (by decide) (by decide) 1 1 (by decide) (by decide)
  (periodSource.preparations.get 0) cutInterval (periodSource.programs 0) cutProgram
  (periodSource.admitted 0) cutAdmitted upperRaw cutRaw periodFold upperEndpoint cutEndpoint
  (Endpoint.folds_geometric periodSource 0 (periodSource.programs 0) quarterOutputs (quarterOutputs 0))
  (Endpoint.folds_geometric periodSource 3 cutProgram quarterOutputs cutOutput) rfl rfl rfl
  (fun occurrence => (physicalOutputs.get occurrence.1) occurrence.2) physicalOutputs_original
  quarterOutputs quarterOutputs_original (quarterOutputs 0) cutOutput (quarterOutputs_original 0) rfl
  output output_original
  (Endpoint.folds_output periodSource 0 (periodSource.programs 0) quarterOutputs (quarterOutputs 0)
    quarterOutputs_original (quarterOutputs_original 0))
  (Endpoint.folds_output periodSource 3 cutProgram quarterOutputs cutOutput quarterOutputs_original rfl) rfl

    actualPeriod prepared

/-- A first original normalized-source request uses a positive squared tolerance. -/
private def coarse : Observation.Request := ⟨1, by decide⟩

/-- The next original request asks for a strictly smaller squared tolerance. -/
private def fine : Observation.Request := ⟨1 / 4, by decide⟩

open Purelib.Approximation.Gaussian.Observation.Source

/-- Retain the same open source, actual normalized residual, finite comparison and two requests on each output.

The positive denominator is prepared once from the supplied original state.
All requests use the resulting cached quotient and residual processes. The
finite semantic comparison pays its own actual target; it does not assert
that arbitrary coarse reply centers already satisfy that target.
-/
private def requests {request : CertifiedProgram.Request} (prepared : period.Prepared request)
    (leftStart rightStart : Nat) (target : Rational) (positive : 0 < target) :=
  let actual := normalizeFor (.cons (.cons (.cons (.nil 1)))) repeatedOccurrences rfl
    repeatedOutput (observedOutput_original repeatedOccurrences) repeatedGeometric rfl prepared
  let comparison := actual.equivalent.compare leftStart rightStart target positive
  let sourceInitial := Recording.initial actual.source.output.name.process actual.source.output.name.state
  let sourceBefore := sourceInitial.prepareRequest coarse
  let sourceAfter := sourceBefore.next.prepareRequest fine
  let readingInitial := Recording.initial actual.reading.name.process actual.reading.name.state
  let readingBefore := readingInitial.prepareRequest coarse
  let readingAfter := readingBefore.next.prepareRequest fine
  (actual, comparison, (sourceBefore, sourceAfter), (readingBefore, readingAfter))

/-- All three actual quotient outputs share the same one paid denominator preparation. -/
example {request : CertifiedProgram.Request} (prepared : period.Prepared request)
    (leftStart rightStart : Nat) (target : Rational) (positive : 0 < target) :
    let actual := (requests prepared leftStart rightStart target positive).1
    actual.source.prepared = actual.denominator ∧ actual.initial.prepared = actual.denominator ∧
      actual.terminal.prepared = actual.denominator :=
  (requests prepared leftStart rightStart target positive).1.shared

/-- The normalized open residual retains the independent original scanner factor and both actual endpoint outputs. -/
example {request : CertifiedProgram.Request} (prepared : period.Prepared request)
    (leftStart rightStart : Nat) (target : Rational) (positive : 0 < target) :
    let actual := (requests prepared leftStart rightStart target positive).1
    actual.reading = CoherentNamed.add
      (Coherent.Additive.subtractName actual.terminal.output actual.initial.output)
      (CoherentNamed.Coherence.exact (Primitive.wordCrossings Words.comparisons [0, 1, 0] : Canonical)) :=
  (requests prepared leftStart rightStart target positive).1.reading_eq

/-- The actual operational normalized comparison preserves both requested original lower indices. -/
example {request : CertifiedProgram.Request} (prepared : period.Prepared request)
    (leftStart rightStart : Nat) (target : Rational) (positive : 0 < target) :
    leftStart ≤ (requests prepared leftStart rightStart target positive).2.1.leftIndex ∧
      rightStart ≤ (requests prepared leftStart rightStart target positive).2.1.rightIndex :=
  ⟨(requests prepared leftStart rightStart target positive).2.1.left_ge,
    (requests prepared leftStart rightStart target positive).2.1.right_ge⟩

/-- Every pair of actual later original normalized samples pays the same displayed semantic comparison target. -/
example {request : CertifiedProgram.Request} (prepared : period.Prepared request)
    (leftStart rightStart : Nat) (target : Rational) (positive : 0 < target)
    (leftLater rightLater : Nat)
    (leftOrder : (requests prepared leftStart rightStart target positive).2.1.leftIndex ≤ leftLater)
    (rightOrder : (requests prepared leftStart rightStart target positive).2.1.rightIndex ≤ rightLater) :
    let retained := requests prepared leftStart rightStart target positive
    Purelib.Data.Gaussian.Norm.Basic.normSq
      ((Name.Sampling.approximation retained.1.source.output.name).sample leftLater -
        (Name.Sampling.approximation retained.1.reading.name).sample rightLater) < target :=
  (requests prepared leftStart rightStart target positive).2.1.close leftOrder rightOrder

/-- Both real normalized-source requests pay their original positive squared-error tolerances. -/
example {request : CertifiedProgram.Request} (prepared : period.Prepared request)
    (leftStart rightStart : Nat) (target : Rational) (positive : 0 < target) :
    (requests prepared leftStart rightStart target positive).2.2.1.1.occurrence.reply.radiusSq < 1 ∧
      (requests prepared leftStart rightStart target positive).2.2.1.2.occurrence.reply.radiusSq < 1 / 4 := by
  constructor
  · have accurate := (requests prepared leftStart rightStart target positive).2.2.1.1.occurrence.accurate
    rewrite [(requests prepared leftStart rightStart target positive).2.2.1.1.questionEq] at accurate
    exact accurate
  · have accurate := (requests prepared leftStart rightStart target positive).2.2.1.2.occurrence.accurate
    rewrite [(requests prepared leftStart rightStart target positive).2.2.1.2.questionEq] at accurate
    exact accurate

/-- Both actual endpoint-residual requests independently pay their original squared-error tolerances. -/
example {request : CertifiedProgram.Request} (prepared : period.Prepared request)
    (leftStart rightStart : Nat) (target : Rational) (positive : 0 < target) :
    (requests prepared leftStart rightStart target positive).2.2.2.1.occurrence.reply.radiusSq < 1 ∧
      (requests prepared leftStart rightStart target positive).2.2.2.2.occurrence.reply.radiusSq < 1 / 4 := by
  constructor
  · have accurate := (requests prepared leftStart rightStart target positive).2.2.2.1.occurrence.accurate
    rewrite [(requests prepared leftStart rightStart target positive).2.2.2.1.questionEq] at accurate
    exact accurate
  · have accurate := (requests prepared leftStart rightStart target positive).2.2.2.2.occurrence.accurate
    rewrite [(requests prepared leftStart rightStart target positive).2.2.2.2.questionEq] at accurate
    exact accurate

/-- Both original output processes retain their actual two-request chronology without rebuilding an observation. -/
example {request : CertifiedProgram.Request} (prepared : period.Prepared request)
    (leftStart rightStart : Nat) (target : Rational) (positive : 0 < target) :
    (requests prepared leftStart rightStart target positive).2.2.1.2.next.occurrences =
      [(requests prepared leftStart rightStart target positive).2.2.1.1.occurrence,
        (requests prepared leftStart rightStart target positive).2.2.1.2.occurrence] ∧
    (requests prepared leftStart rightStart target positive).2.2.2.2.next.occurrences =
      [(requests prepared leftStart rightStart target positive).2.2.2.1.occurrence,
        (requests prepared leftStart rightStart target positive).2.2.2.2.occurrence] := by
  constructor
  · exact (requests prepared leftStart rightStart target positive).2.2.1.2.occurrencesEq.trans
      (congrArg (fun entries => entries ++
        [(requests prepared leftStart rightStart target positive).2.2.1.2.occurrence])
        (requests prepared leftStart rightStart target positive).2.2.1.1.occurrencesEq)
  · exact (requests prepared leftStart rightStart target positive).2.2.2.2.occurrencesEq.trans
      (congrArg (fun entries => entries ++
        [(requests prepared leftStart rightStart target positive).2.2.2.2.occurrence])
        (requests prepared leftStart rightStart target positive).2.2.2.1.occurrencesEq)

/-- Retain the same original nonaxis parameter-five direction at the already admitted prefix endpoint. -/
private def phase : Direction 5 := ⟨⟨1 / 3, 2 / 3⟩, by decide⟩

/-- The nonunit physical midpoint and original normalized direction read the same retained primitive potential. -/
example {request : CertifiedProgram.Request} (prepared : period.Prepared request) :
    Primitive.pointValue (primitives prepared).2 prepared ⟨phase.value.re, phase.value.im⟩ =
      Primitive.pointValue (primitives prepared).2 prepared point := by
  have scaled := Primitive.pointValue_scale periodSource period rfl prepared (primitives prepared).1
    (Primitive.ofPrepared_cells periodSource period rfl prepared) (primitives prepared).2
    (Primitive.ofPrepared_bank periodSource period rfl prepared) point nonzero (2 / 3) (by decide)
  exact (congrArg (Primitive.pointValue (primitives prepared).2 prepared)
    (show (⟨phase.value.re, phase.value.im⟩ : Point Rational) =
      Point.Vector.scale (2 / 3) point by decide)).trans scaled

/-- The actual included positive cut keeps the same retained source potential under a positive rescaling. -/
example {request : CertifiedProgram.Request} (prepared : period.Prepared request) :
    Primitive.pointValue (primitives prepared).2 prepared ⟨3, 0⟩ =
      Primitive.pointValue (primitives prepared).2 prepared ⟨1, 0⟩ :=
  Primitive.pointValue_scale periodSource period rfl prepared (primitives prepared).1
    (Primitive.ofPrepared_cells periodSource period rfl prepared) (primitives prepared).2
    (Primitive.ofPrepared_bank periodSource period rfl prepared) ⟨1, 0⟩ (by decide) 3 (by decide)

/-- Retain the actual diagonal original form in the nonunit turning parameter. -/
private def productForm := Purelib.Geometry.Plane.Metric.Gram.ofCoefficients (1 : Rational) 0 5

/-- The original lower-half quadratic factor moves this actual prefix through the included cut. -/
private def productFactor : Pair Rational 5 := ⟨2 / 3, -1 / 3⟩

/-- The actual product curve reuses the original metric-segment operation on the original two canonical endpoints. -/
private def productCurve := metricSegment productForm ⟨productFactor.re, -productFactor.im⟩ ⟨1, 0⟩ ⟨0, 1⟩

/-- Retain the genuine derivative and cleared-edge preparation of the same actual restricted image once. -/
private def productInterval := Prepared.ofCurve productCurve 0 time

/-- The original canonical prefix is nonzero throughout its entire affine line, including both interval endpoints. -/
private theorem prefix_position_nonzero (coordinate : Rational) : initialInterval.position 5 coordinate ≠ 0 := by
  intro zero
  have sum := congrArg (fun value : Pair Rational 5 => value.re + value.im) zero
  change ((segment (⟨1, 0⟩ : Canonical) ⟨0, 1⟩).point coordinate).re +
    ((segment (⟨1, 0⟩ : Canonical) ⟨0, 1⟩).point coordinate).im = 0 at sum
  rewrite [segment_point] at sum
  have unit : (1 : Rational) + coordinate * (0 - 1) + (0 + coordinate * (1 - 0)) = 1 := by ring1
  exact (by decide : (1 : Rational) ≠ 0) (unit.symm.trans sum)

/-- The same original admitted prefix program is a genuine source for its actual nonunit product image. -/
example : program.Admits (productInterval.turningCoefficient 5) :=
  metric_product_admitted productForm rfl productFactor ⟨1, 0⟩ ⟨0, 1⟩ initialInterval productInterval
    (by decide) (by decide) program admitted (fun coordinate _ _ => prefix_position_nonzero _)

/-- True original derivative caches derive identical source coefficients on the same retained oriented interval. -/
example (coordinate : Rational) :
    productInterval.turningCoefficient 5 coordinate = initialInterval.turningCoefficient 5 coordinate :=
  metric_product_coefficient productForm rfl productFactor ⟨1, 0⟩ ⟨0, 1⟩ initialInterval productInterval
    (by decide) (by decide) coordinate (prefix_position_nonzero _)

/-- The source adopter consumes the existing original interval, expression and admitted program unchanged. -/
private def cachedPrefix := Endpoint.Prefix.ofCaches periodSource phase 0 (by decide)
  time rfl initialInterval rfl expression rfl program admitted

/-- This nonunit source view preserves its same original actual interval program literally. -/
private theorem cachedPrefix_program : cachedPrefix.program = program :=
  (Endpoint.Prefix.ofCaches_readback periodSource phase 0 (by decide) time rfl
    initialInterval rfl expression rfl program admitted).2.2.2.2

/-- The same inherited parameter-five side has precisely the actual original direction point. -/
example : (periodSource.curves cachedPrefix.quadrant).point cachedPrefix.time =
    ⟨phase.value.re, phase.value.im⟩ := cachedPrefix.point_eq

/-- A supplied signed lift retains the same nonunit direction and its original integer field. -/
private def phaseTurn : Lifted 5 := ⟨periodSource.positive, phase, -2⟩

/-- Normalize the same existing prefix output without rebuilding its original program or preparation. -/
private def cachedTurn {request : CertifiedProgram.Request} (prepared : period.Prepared request) :=
  let denominator := periodSource.preparePeriod actualPeriod period rfl prepared.toState
  periodSource.observeTurnOfPrefix phaseTurn cachedPrefix actualPeriod quarterOutputs quarterOutputs_original
    output (congrArg RefinementProgram.output cachedPrefix_program.symm) periodFold rfl rfl denominator

/-- The actual nonunit signed reading adds its original minus-two lift after true canonical phase division. -/
example {request : CertifiedProgram.Request} (prepared : period.Prepared request) :
    (cachedTurn prepared).reading = CoherentNamed.add (cachedTurn prepared).quotient.output
      (CoherentNamed.Coherence.exact (-2)) := (cachedTurn prepared).reading_eq

/-- The cached signed observation retains the same actual original prefix-program output. -/
example {request : CertifiedProgram.Request} (prepared : period.Prepared request) :
    (cachedTurn prepared).prefixOutput = output :=
  (periodSource.observeTurnOfPrefix_readback phaseTurn cachedPrefix actualPeriod quarterOutputs
    quarterOutputs_original output (congrArg RefinementProgram.output cachedPrefix_program.symm)
    periodFold rfl rfl (periodSource.preparePeriod actualPeriod period rfl prepared.toState)).2.1

/-- A selected signed turn retains both actual raw and endpoint fold caches without a spurious cut subtraction. -/
example {request : CertifiedProgram.Request} (prepared : period.Prepared request) :
    (cachedTurn prepared).endpoint = (cachedTurn prepared).raw := (cachedTurn prepared).endpoint_eq_raw

namespace Subsegments

/-- The same actual canonical curve retains its original affine endpoint owners. -/
private theorem source_original : periodSource.curves selected.val = segment (⟨1, 0⟩ : Canonical) ⟨0, 1⟩ := by
  have curve := periodSource.curves_eq selected.val
  rewrite [show selected.val = 0 by decide] at curve
  exact curve

/-- Retain the actual original prefix's initial axis point once. -/
private def initial : Canonical := ⟨1, 0⟩

/-- Retain its actual same normalized nonunit endpoint once. -/
private def terminal : Canonical := ⟨phase.value.re, phase.value.im⟩

/-- The initial cache belongs to the same original canonical curve at its actual original parameter. -/
private theorem initial_original : initial = (periodSource.curves selected.val).point 0 :=
  (segment_endpoints (⟨1, 0⟩ : Canonical) ⟨0, 1⟩).1.symm.trans
    (congrArg (fun curve : RationalCurve => curve.point 0) source_original.symm)

/-- The terminal cache reads that same original prefix's actual original parameter. -/
private theorem terminal_original : terminal = (periodSource.curves selected.val).point time := by
  have actual : terminal = (segment (⟨1, 0⟩ : Canonical) ⟨0, 1⟩).point time := by
    rewrite [segment_point, show time = 2 / 3 by decide]
    exact Gaussian.Basic.ext (by decide) (by decide)
  exact actual.trans (congrArg (fun curve : RationalCurve => curve.point time) source_original.symm)

/-- Cache the genuine zero-to-one segment through those same actual original prefix points once. -/
private def forwardCurve := segment initial terminal

/-- Retain its actual original derivative and cleared-edge preparation once. -/
private def forward := Prepared.ofCurve forwardCurve 0 1

/-- The same actual admitted prefix program is a genuine source on this new unit-parameter physical edge. -/
example : program.Admits (forward.turningCoefficient 5) :=
  segment_interval_admitted (periodSource.curves selected.val) ⟨1, 0⟩ ⟨0, 1⟩ source_original
    0 time initial terminal initial_original terminal_original initialInterval forward 5 program admitted

/-- Reversing the actual endpoint caches constructs the true descending physical segment once. -/
private def reverseCurve := segment terminal initial

/-- Retain its independently supplied original derivative/preparation without replacing the source interval cache. -/
private def reversed := Prepared.ofCurve reverseCurve 0 1

/-- The genuine negative-width source admission remains on the same retained descending program. -/
example : descendingProgram.Admits (reversed.turningCoefficient 5) :=
  segment_interval_admitted (periodSource.curves selected.val) ⟨1, 0⟩ ⟨0, 1⟩ source_original
    time 0 terminal initial terminal_original initial_original descending reversed 5 descendingProgram
    (periodSource.interval_admitted selected.val time 0 inside (by decide) descending descendingExpression rfl)

/-- Repeating the same actual endpoint constructs a genuine constant physical segment once. -/
private def stationaryCurve := segment terminal terminal

/-- Its real zero-tangent preparation is retained without invented proper source-width evidence. -/
private def constant := Prepared.ofCurve stationaryCurve 0 1

/-- The same actual zero-width source program admits the actual constant physical edge. -/
example : stationaryProgram.Admits (constant.turningCoefficient 5) :=
  segment_interval_admitted (periodSource.curves selected.val) ⟨1, 0⟩ ⟨0, 1⟩ source_original
    time time terminal terminal terminal_original terminal_original stationary constant 5 stationaryProgram
    (periodSource.interval_admitted selected.val time time inside inside stationary stationaryExpression rfl)

/-- Genuine constant coordinates derive whole-unit clearance for this same actual physical edge. -/
private def constantClearance (interval : Purelib.Data.Rat.Interval.Bounds) :
    Purelib.Polynomial.Clearance.Pair.Basic.Certificate constant.edge.realPart constant.edge.imagPart interval :=
  ⟨1 / 9, by decide, by
    intro coordinate _inside
    have real := segment_edge_real terminal terminal constant coordinate
    have imaginary := segment_edge_imaginary terminal terminal constant coordinate
    change constant.edge.realPart.eval coordinate = (1 / 3 : Rational) + coordinate * (1 / 3 - 1 / 3) at real
    change constant.edge.imagPart.eval coordinate = (2 / 3 : Rational) + coordinate * (2 / 3 - 2 / 3) at imaginary
    have realValue : constant.edge.realPart.eval coordinate = (1 / 3 : Rational) := real.trans (by ring1)
    have imaginaryValue : constant.edge.imagPart.eval coordinate = (2 / 3 : Rational) := imaginary.trans (by ring1)
    rewrite [realValue, imaginaryValue]
    decide⟩

/-- Scan the actual nonzero constant unit-parameter edge once from its genuine whole-interval clearance. -/
private def constantComparison : Path.Winding.Comparison constant.edge 5 :=
  let proper : constant.edge.start < constant.edge.stop := by
    rewrite [constant.edge_start, constant.edge_stop]
    decide
  Path.Winding.Comparison.scan constant.edge (by decide) proper
    (constantClearance ⟨constant.edge.start, constant.edge.stop, proper.le⟩)

/-- Its original cleared polynomial values are genuinely constant for all parameters, not merely equal at endpoints. -/
private theorem constant_values (first last : Rational) :
    Path.value constant.edge 5 first = Path.value constant.edge 5 last := by
  apply Pair.ext
  · change constant.edge.realPart.eval first = constant.edge.realPart.eval last
    rewrite [segment_edge_real terminal terminal constant first, segment_edge_real terminal terminal constant last]
    ring1
  · change constant.edge.imagPart.eval first = constant.edge.imagPart.eval last
    rewrite [segment_edge_imaginary terminal terminal constant first,
      segment_edge_imaginary terminal terminal constant last]
    ring1

/-- The same independent constant-edge scanner has actual signed cut count zero. -/
example : constantComparison.traversal.crossings = 0 :=
  constantComparison.traversal.crossings_of_constant (fun first last _ _ => constant_values first last)

/-- Its actual cached traversal has zero lifted displacement without a fictitious positive sector or source width. -/
example : constantComparison.traversal.turn = Lifted.zero constantComparison.traversal.positive :=
  constantComparison.traversal.turn_of_constant (fun first last _ _ => constant_values first last)

/-- The same actual stationary edge's original real coordinate is its nonzero retained endpoint coordinate. -/
private theorem constant_real (coordinate : Rational) : constant.edge.realPart.eval coordinate = terminal.re :=
  (segment_edge_real terminal terminal constant coordinate).trans (by ring1)

/-- Its actual original imaginary polynomial retains the same constant endpoint coordinate. -/
private theorem constant_imaginary (coordinate : Rational) : constant.edge.imagPart.eval coordinate = terminal.im :=
  (segment_edge_imaginary terminal terminal constant coordinate).trans (by ring1)

/-- The generic original constant-edge constructor consumes this same nonunit physical edge and retained preparation. -/
private def genericConstantComparison := Path.Winding.Comparison.ofConstant constant.edge
  (by decide : (0 : Rational) < 5) terminal constant_real constant_imaginary constant.edge_start constant.edge_stop
  (by decide)

/-- Its independent generic scanner has the same derived zero displacement without a desired turn premise. -/
example : genericConstantComparison.traversal.turn = Lifted.zero genericConstantComparison.traversal.positive :=
  Path.Winding.Comparison.turn_of_constant constant.edge terminal constant_real constant_imaginary
    genericConstantComparison

/-- The actual generic constant-clearance producer reads this same retained nonunit point's exact norm floor. -/
example : (Segment.constant_clearance constant.edge terminal constant_real constant_imaginary
    (by decide) (⟨0, 1, by decide⟩ : Purelib.Data.Rat.Interval.Bounds)).bound = (5 / 9 : Rational) :=
  (Segment.constant_clearance_bound constant.edge terminal constant_real constant_imaginary (by decide)
    ⟨0, 1, by decide⟩).trans (by decide)

namespace Subcells

/-- Retain an actual proper lower cut inside the same unit-parameter physical prefix. -/
private def lower : Rational := 1 / 3

/-- Retain its actual proper upper cut once. -/
private def upper : Rational := 2 / 3

/-- The original canonical preimage lower endpoint comes from the same prefix affine map. -/
private def first : Rational := 0 + (time - 0) * lower

/-- Its original canonical preimage upper endpoint is retained from that same map. -/
private def last : Rational := 0 + (time - 0) * upper

/-- Restrict the same original source preparation without a new derivative or curve owner. -/
private def sourceCell := initialInterval.restrict first last

/-- Compute the true original source-cell expression once. -/
private def cellExpression := periodSource.intervalExpression selected first last

/-- Its actual admitted program shares the same original source floor, reciprocal and contraction block. -/
private def cellProgram := periodSource.intervalProgram selected first last (by decide) (by decide)
  sourceCell cellExpression rfl

/-- This genuine admission is derived from the same original canonical cell geometry and source caches. -/
private theorem cell_admitted : cellProgram.Admits (sourceCell.turningCoefficient 5) :=
  periodSource.interval_admitted selected first last (by decide) (by decide) sourceCell cellExpression rfl

/-- Adopt the same previously constructed physical prefix preparation on the actual retained subcell. -/
private def physicalCell := forward.restrict lower upper

/-- The nested affine derivative law makes the same original canonical cell program a genuine physical-cell source. -/
private theorem physical_admitted : cellProgram.Admits (physicalCell.turningCoefficient 5) :=
  segment_interval_restrict_admitted (periodSource.curves selected) ⟨1, 0⟩ ⟨0, 1⟩ source_original
    0 time initial terminal initial_original terminal_original lower upper sourceCell physicalCell 5 cellProgram
    cell_admitted

/-- Compute the original metric operation on these same retained prefix endpoint caches once. -/
private def imageCurve := metricSegment productForm ⟨productFactor.re, -productFactor.im⟩ initial terminal

/-- The actual image preparation and genuine derivative are materialized once. -/
private def imageWhole := Prepared.ofCurve imageCurve 0 1

/-- The image cell adopts the same whole-image preparation's original derivative and polynomial owners. -/
private def imageCell := imageWhole.restrict lower upper

/-- Every actual physical prefix point remains nonzero by its original affine unit coordinate sum. -/
private theorem physical_nonzero (coordinate : Rational) : physicalCell.position 5 coordinate ≠ 0 := by
  intro zero
  have sum := congrArg (fun value : Pair Rational 5 => value.re + value.im) zero
  change ((segment initial terminal).point coordinate).re + ((segment initial terminal).point coordinate).im = 0 at sum
  rewrite [segment_point] at sum
  change (1 + coordinate * (1 / 3 - 1)) + (0 + coordinate * (2 / 3 - 0)) = (0 : Rational) at sum
  have unit : (1 : Rational) + coordinate * (1 / 3 - 1) + (0 + coordinate * (2 / 3 - 0)) = 1 := by
    rewrite [show (1 / 3 : Rational) = 1 - 2 / 3 by decide]
    ring1
  exact (by decide : (1 : Rational) ≠ 0) (unit.symm.trans sum)

/-- The same actual canonical cell program genuinely admits its retained quadratic-product image cell. -/
example : cellProgram.Admits (imageCell.turningCoefficient 5) :=
  metric_product_admitted productForm rfl productFactor initial terminal physicalCell imageCell
    (by decide) (by decide) cellProgram physical_admitted (fun _ _ _ => physical_nonzero _)

end Subcells

namespace Paths

/-- Materialize the same original D5 cached prefix's actual five endpoint occurrences once. -/
private def pointData := Endpoint.points periodSource phase cachedPrefix

/-- The same actual cached prefix retains its original selected zero quadrant. -/
private theorem quadrant_zero : cachedPrefix.quadrant = 0 :=
  (Endpoint.Prefix.ofCaches_readback periodSource phase 0 (by decide) time rfl
    initialInterval rfl expression rfl program admitted).1

/-- The stored initial point is the same actual original unit-prefix endpoint. -/
private theorem initial_point : pointData (Endpoint.edgeIndex (some cachedPrefix.quadrant)) = initial := by
  have original := Endpoint.points_axis periodSource phase cachedPrefix cachedPrefix.quadrant
  rewrite [quadrant_zero] at original
  rewrite [quadrant_zero]
  exact original

/-- The stored final point is the same previously retained actual prefix endpoint. -/
private theorem terminal_point : pointData 4 = terminal :=
  Endpoint.points_direction periodSource phase cachedPrefix

/-- Adopt the actual previously retained physical prefix curve, without constructing an equal replacement. -/
private def curveData := Endpoint.curvesOfPrefix periodSource forwardCurve

/-- Each actual full-quarter curve retains its same supplied original parent. -/
private theorem quarters_original (entry : Purelib.Geometry.Plane.Quadrant) :
    curveData (Endpoint.edgeIndex (some entry)) = periodSource.curves entry :=
  Endpoint.curvesOfPrefix_quarter periodSource forwardCurve entry

/-- The actual prefix curve is the same cached physical curve between the original retained endpoint values. -/
private theorem prefix_original : curveData 4 =
    segment (pointData (Endpoint.edgeIndex (some cachedPrefix.quadrant))) (pointData 4) :=
  (Endpoint.curvesOfPrefix_prefix periodSource forwardCurve).trans
    (congrArg₂ segment initial_point.symm terminal_point.symm)

/-- Adopt the complete original physical prefix preparation through only its exact actual bank index. -/
private def prefixPreparation : Prepared (curveData 4) 0 1 :=
  Eq.ndrec (motive := fun curve => Prepared curve 0 1) forward
    (Endpoint.curvesOfPrefix_prefix periodSource forwardCurve).symm

/-- The actual path bank adopts all five complete preparation records without a preparation factory. -/
private def preparationData := Endpoint.preparations periodSource curveData quarters_original prefixPreparation

/-- Its same original quarter and cached-prefix programs are retained once. -/
private def programData := Endpoint.programs periodSource phase cachedPrefix

/-- The actual ordered source word has its derived exact original endpoint path. -/
example : PathBoundary.PathEndpoints (Endpoint.start cachedPrefix.quadrant) Endpoint.finish
    (Endpoint.word cachedPrefix.quadrant) 0 4 := Endpoint.path _

/-- Every actual retained source-path slot has genuine admission from the same original program and preparation. -/
example (edge : Fin 5) : (programData edge).Admits ((preparationData.get edge).turningCoefficient 5) :=
  Endpoint.admitted periodSource phase cachedPrefix pointData (fun _ => rfl) curveData quarters_original
    prefix_original prefixPreparation edge

/-- The same actual prefix slot adopts the previous original source program literally. -/
example : programData 4 = program :=
  (Endpoint.programs_original periodSource phase cachedPrefix 4).trans cachedPrefix_program

/-- Every actual unit path curve has its same original stored endpoint occurrence readbacks. -/
example (edge : Fin 5) : curveData edge = segment
    (pointData (Endpoint.start cachedPrefix.quadrant edge)) (pointData (Endpoint.finish edge)) :=
  Endpoint.curves_endpoints periodSource phase cachedPrefix pointData (fun _ => rfl) curveData quarters_original
    prefix_original edge

/-- The same original quarter preparation is adopted as a complete retained record. -/
example (entry : Purelib.Geometry.Plane.Quadrant) :
    HEq (preparationData.get (Endpoint.edgeIndex (some entry))) (periodSource.preparations.get entry) :=
  Endpoint.preparations_quarter periodSource curveData quarters_original prefixPreparation entry

/-- The exact original ordered word preserves all actual cached-prefix and quarter program occurrences. -/
example : (Endpoint.word cachedPrefix.quadrant).map programData =
    (Endpoint.occurrences cachedPrefix.quadrant).map (Endpoint.program periodSource cachedPrefix.program) :=
  Endpoint.word_programs periodSource phase cachedPrefix

/-- Retain an actual lower-half nonunit direction from the same original quadratic factor. -/
private def lowerPhase : Direction 5 := ⟨productFactor, by decide⟩

/-- Construct its genuine same-source quarter-three prefix expression and program once. -/
private def lowerArc := Endpoint.Prefix.ofDirection periodSource lowerPhase

/-- Retain its actual four-quarter-plus-endpoint point bank once. -/
private def lowerPoints := Endpoint.points periodSource lowerPhase lowerArc

/-- Compute only the new actual lower-prefix curve once and adopt the four original quarter curves. -/
private def lowerCurves := Endpoint.curves periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl)

/-- Only this same actual new lower-prefix curve needs its genuine preparation. -/
private def lowerInterval := Prepared.ofCurve (lowerCurves 4) 0 1

/-- Adopt original quarter preparations and this same actual lower-prefix preparation. -/
private def lowerPreparations := Endpoint.preparations periodSource lowerCurves
  (Endpoint.curves_quarter periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl)) lowerInterval

/-- Its same original quarter programs and genuine lower-prefix source program are stored once. -/
private def lowerPrograms := Endpoint.programs periodSource lowerPhase lowerArc

/-- The general admitted source-path construction includes this actual three-full-quarter prefix word. -/
example (edge : Fin 5) : (lowerPrograms edge).Admits ((lowerPreparations.get edge).turningCoefficient 5) :=
  Endpoint.admitted periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl) lowerCurves
    (Endpoint.curves_quarter periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))
    (Endpoint.curves_prefix periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl)) lowerInterval edge

/-- The same actual lower-half source path retains its independently derived exact original incidence. -/
example : PathBoundary.PathEndpoints (Endpoint.start lowerArc.quadrant) Endpoint.finish
    (Endpoint.word lowerArc.quadrant) 0 4 := Endpoint.path _

/-- Construct the actual included-positive-cut prefix from the same original nonunit source. -/
private def cutArc := Endpoint.Prefix.ofDirection periodSource (Direction.one : Direction 5)

/-- Its five stored point occurrences retain original parents even when their actual endpoint values coincide. -/
private def cutPoints := Endpoint.points periodSource Direction.one cutArc

/-- Construct the new actual constant endpoint-prefix curve once while retaining all original quarter curves. -/
private def cutCurves := Endpoint.curves periodSource Direction.one cutArc cutPoints (fun _ => rfl)

/-- Prepare that same actual constant unit-parameter curve once, without a proper source-width premise. -/
private def cutInterval := Prepared.ofCurve (cutCurves 4) 0 1

/-- Adopt original full-quarter caches and that same actual constant prefix preparation. -/
private def cutPreparations := Endpoint.preparations periodSource cutCurves
  (Endpoint.curves_quarter periodSource Direction.one cutArc cutPoints (fun _ => rfl)) cutInterval

/-- Every included-cut slot inherits the same genuine source admission, including its actual constant prefix. -/
example (edge : Fin 5) : (Endpoint.programs periodSource Direction.one cutArc edge).Admits
    ((cutPreparations.get edge).turningCoefficient 5) :=
  Endpoint.admitted periodSource Direction.one cutArc cutPoints (fun _ => rfl) cutCurves
    (Endpoint.curves_quarter periodSource Direction.one cutArc cutPoints (fun _ => rfl))
    (Endpoint.curves_prefix periodSource Direction.one cutArc cutPoints (fun _ => rfl)) cutInterval edge

namespace Products

/-- Retain the actual nonunit imaginary quadratic factor in its original direction owner. -/
private def factor : Direction 5 := Direction.imaginary

/-- Materialize the actual image endpoints of the existing lower-half phase path once. -/
private def imagePoints := Endpoint.Product.points productForm factor lowerPoints

/-- Construct only the five genuinely new actual image curves from that same retained point bank. -/
private def imageCurves := Endpoint.Product.curves lowerArc.quadrant imagePoints

/-- Prepare the same five new image curves once, keeping their original curve indices. -/
private def imagePreparations := Endpoint.Product.preparations imageCurves

/-- Every genuine lower-half source program admits its actual new nonunit quadratic-product image. -/
example (edge : Fin 5) : (lowerPrograms edge).Admits ((imagePreparations.get edge).turningCoefficient 5) :=
  Endpoint.Product.admitted periodSource lowerPhase lowerArc productForm rfl factor lowerPoints (fun _ => rfl)
    lowerCurves (Endpoint.curves_quarter periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))
    (Endpoint.curves_prefix periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl)) imagePoints
    (Endpoint.Product.points_original productForm factor lowerPoints) imageCurves
    (Endpoint.Product.curves_endpoints lowerArc.quadrant imagePoints) edge (lowerPreparations.get edge)
    (imagePreparations.get edge) (lowerPrograms edge)
    (Endpoint.admitted periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl) lowerCurves
      (Endpoint.curves_quarter periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))
      (Endpoint.curves_prefix periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl)) lowerInterval edge)

/-- Both original preparation banks retain the same true coefficients on every signed or zero-width subcell. -/
example (edge : Fin 5) (first last coordinate : Rational) :
    ((imagePreparations.get edge).restrict first last).turningCoefficient 5 coordinate =
      ((lowerPreparations.get edge).restrict first last).turningCoefficient 5 coordinate :=
  Endpoint.Product.coefficient periodSource lowerPhase lowerArc productForm rfl factor lowerPoints (fun _ => rfl)
    lowerCurves (Endpoint.curves_quarter periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))
    (Endpoint.curves_prefix periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl)) imagePoints
    (Endpoint.Product.points_original productForm factor lowerPoints) imageCurves
    (Endpoint.Product.curves_endpoints lowerArc.quadrant imagePoints) edge
    ((lowerPreparations.get edge).restrict first last) ((imagePreparations.get edge).restrict first last) coordinate

/-- The identity product keeps each actual original point, without an image-bank or preparation factory. -/
private theorem cut_images_original (vertex : Fin 5) : cutPoints vertex =
    metricPoint productForm ⟨(Direction.one : Direction 5).value.re, -(Direction.one : Direction 5).value.im⟩
      (cutPoints vertex) := by
  exact (metricPoint_one productForm rfl (cutPoints vertex)).symm

/-- The included-cut constant-prefix bank is adopted unchanged as its own genuine identity-product image. -/
example (edge : Fin 5) : (Endpoint.programs periodSource Direction.one cutArc edge).Admits
    ((cutPreparations.get edge).turningCoefficient 5) :=
  Endpoint.Product.admitted periodSource Direction.one cutArc productForm rfl Direction.one cutPoints (fun _ => rfl)
    cutCurves (Endpoint.curves_quarter periodSource Direction.one cutArc cutPoints (fun _ => rfl))
    (Endpoint.curves_prefix periodSource Direction.one cutArc cutPoints (fun _ => rfl)) cutPoints
    cut_images_original cutCurves
    (Endpoint.curves_endpoints periodSource Direction.one cutArc cutPoints (fun _ => rfl) cutCurves
      (Endpoint.curves_quarter periodSource Direction.one cutArc cutPoints (fun _ => rfl))
      (Endpoint.curves_prefix periodSource Direction.one cutArc cutPoints (fun _ => rfl))) edge
    (cutPreparations.get edge) (cutPreparations.get edge) (Endpoint.programs periodSource Direction.one cutArc edge)
    (Endpoint.admitted periodSource Direction.one cutArc cutPoints (fun _ => rfl) cutCurves
      (Endpoint.curves_quarter periodSource Direction.one cutArc cutPoints (fun _ => rfl))
      (Endpoint.curves_prefix periodSource Direction.one cutArc cutPoints (fun _ => rfl)) cutInterval edge)

/-- Materialize each genuine new product-image scan once from the same original endpoint and preparation banks. -/
private def imageComparisons := Endpoint.Product.comparisons periodSource lowerPhase lowerArc productForm rfl factor
  lowerPoints (fun _ => rfl) imagePoints (Endpoint.Product.points_original productForm factor lowerPoints)
  imageCurves (Endpoint.Product.curves_endpoints lowerArc.quadrant imagePoints) imagePreparations

/-- Every stored product-image comparison retains its same original target preparation and occurrence. -/
example (edge : Fin 5) : imageComparisons.get edge =
    Endpoint.Product.comparison periodSource lowerPhase lowerArc productForm rfl factor lowerPoints (fun _ => rfl)
      imagePoints (Endpoint.Product.points_original productForm factor lowerPoints) imageCurves
      (Endpoint.Product.curves_endpoints lowerArc.quadrant imagePoints) edge (imagePreparations.get edge) :=
  Endpoint.Product.comparisons_original periodSource lowerPhase lowerArc productForm rfl factor lowerPoints
    (fun _ => rfl) imagePoints (Endpoint.Product.points_original productForm factor lowerPoints) imageCurves
    (Endpoint.Product.curves_endpoints lowerArc.quadrant imagePoints) imagePreparations edge

/-- Each actual independent product-image scan derives its true positive endpoint turn or constant displacement. -/
example (edge : Fin 5) : (imageComparisons.get edge).traversal.turn =
    match Endpoint.edgeOccurrence edge with
    | some _ => Lifted.positiveTurn periodSource.positive
        (Direction.multiply periodSource.positive (imageComparisons.get edge).traversal.initial.direction.conjugate
          (imageComparisons.get edge).traversal.terminal.direction)
    | none => if lowerArc.time = 0 then Lifted.zero periodSource.positive else Lifted.positiveTurn periodSource.positive
        (Direction.multiply periodSource.positive (imageComparisons.get edge).traversal.initial.direction.conjugate
          (imageComparisons.get edge).traversal.terminal.direction) :=
  Endpoint.Product.turn periodSource lowerPhase lowerArc productForm rfl factor lowerPoints (fun _ => rfl)
    imagePoints (Endpoint.Product.points_original productForm factor lowerPoints) imageCurves
    (Endpoint.Product.curves_endpoints lowerArc.quadrant imagePoints) edge (imagePreparations.get edge)
    (imageComparisons.get edge)

/-- The included-positive-cut identity image is independently scanned from the same original source curve caches. -/
private def cutComparisons := Endpoint.Product.comparisons periodSource Direction.one cutArc productForm rfl
  Direction.one cutPoints (fun _ => rfl) cutPoints cut_images_original cutCurves
  (Endpoint.curves_endpoints periodSource Direction.one cutArc cutPoints (fun _ => rfl) cutCurves
    (Endpoint.curves_quarter periodSource Direction.one cutArc cutPoints (fun _ => rfl))
    (Endpoint.curves_prefix periodSource Direction.one cutArc cutPoints (fun _ => rfl))) cutPreparations

/-- Its actual constant-prefix scan derives zero signed displacement from genuine original geometry. -/
example : (cutComparisons.get 4).traversal.turn = Lifted.zero periodSource.positive := by
  have actual := Endpoint.Product.turn periodSource Direction.one cutArc productForm rfl Direction.one cutPoints
    (fun _ => rfl) cutPoints cut_images_original cutCurves
    (Endpoint.curves_endpoints periodSource Direction.one cutArc cutPoints (fun _ => rfl) cutCurves
      (Endpoint.curves_quarter periodSource Direction.one cutArc cutPoints (fun _ => rfl))
      (Endpoint.curves_prefix periodSource Direction.one cutArc cutPoints (fun _ => rfl))) 4 (cutPreparations.get 4)
    (cutComparisons.get 4)
  have selected : cutArc.quadrant = 0 := cutArc.quadrant_eq
  have timeZero : cutArc.time = 0 := by
    have original := cutArc.time_eq
    rewrite [selected] at original
    exact original
  change (cutComparisons.get 4).traversal.turn =
    if cutArc.time = 0 then Lifted.zero periodSource.positive else _ at actual
  rewrite [ite_eq_left timeZero] at actual
  exact actual

/-- Each original axis image reads the same supplied source point and metric-factor operation. -/
private theorem image_axis (entry : Purelib.Geometry.Plane.Quadrant) :
    imagePoints (Endpoint.edgeIndex (some entry)) = metricPoint productForm
      ⟨factor.value.re, -factor.value.im⟩ ⟨(entry.axis).x, (entry.axis).y⟩ :=
  (Endpoint.Product.points_original productForm factor lowerPoints _).trans
    (congrArg (metricPoint productForm ⟨factor.value.re, -factor.value.im⟩)
      (Endpoint.points_axis periodSource lowerPhase lowerArc entry))

/-- The same original first axis maps to its actual positive imaginary endpoint. -/
private theorem image_zero : imagePoints 0 = ⟨0, 1⟩ :=
  (image_axis 0).trans (by decide)

/-- The same original second axis maps to its actual nonunit negative real endpoint. -/
private theorem image_one : imagePoints 1 = ⟨-5, 0⟩ :=
  (image_axis 1).trans (by decide)

/-- The same original third axis maps to its actual negative imaginary endpoint. -/
private theorem image_two : imagePoints 2 = ⟨0, -1⟩ :=
  (image_axis 2).trans (by decide)

/-- The same original fourth axis maps to its actual included-positive-cut endpoint. -/
private theorem image_three : imagePoints 3 = ⟨5, 0⟩ :=
  (image_axis 3).trans (by decide)

/-- The same original retained lower-half direction has its genuine selected quadrant three. -/
private theorem lower_quadrant : lowerArc.quadrant = 3 := lowerArc.quadrant_eq

/-- The actual final product point reads the original cached phase, not a newly normalized replacement. -/
private theorem image_four : imagePoints 4 = ⟨5 / 3, 2 / 3⟩ :=
  ((Endpoint.Product.points_original productForm factor lowerPoints 4).trans
    (congrArg (metricPoint productForm ⟨factor.value.re, -factor.value.im⟩)
      (Endpoint.points_direction periodSource lowerPhase lowerArc))).trans (by decide)

/-- Closed membership of the same actual image endpoints derives its original whole-cover crossing formula. -/
private theorem image_crossings (edge : Fin 5) (entry : Purelib.Geometry.Plane.Quadrant)
    (initial : entry.Contains ⟨(imagePoints (Endpoint.start lowerArc.quadrant edge)).re,
      (imagePoints (Endpoint.start lowerArc.quadrant edge)).im⟩)
    (terminal : entry.Contains ⟨(imagePoints (Endpoint.finish edge)).re, (imagePoints (Endpoint.finish edge)).im⟩) :
    (imageComparisons.get edge).traversal.crossings = if entry.val = 3 then
      Cut.lowerIndicator
          (Sign.ofCoordinate (imagePoints (Endpoint.start lowerArc.quadrant edge)).im) -
        Cut.lowerIndicator
          (Sign.ofCoordinate (imagePoints (Endpoint.finish edge)).im) else 0 :=
  Radial.Winding.quadrant_crossings (imagePoints (Endpoint.start lowerArc.quadrant edge))
    (imagePoints (Endpoint.finish edge)) (imageCurves edge)
    (Endpoint.Product.curves_endpoints lowerArc.quadrant imagePoints edge) (imagePreparations.get edge) 5
    (imageComparisons.get edge) entry (fun coordinate lower upper =>
      entry.contains_affine _ _ initial terminal coordinate ⟨lower, upper⟩)

/-- The first actual product quarter stays in its same original closed upper-left quadrant. -/
private theorem first_crossings : (imageComparisons.get 0).traversal.crossings = 0 :=
  image_crossings 0 1 (by
      change (1 : Purelib.Geometry.Plane.Quadrant).Contains ⟨(imagePoints 0).re, (imagePoints 0).im⟩
      rewrite [image_zero]
      decide)
    (by
      change (1 : Purelib.Geometry.Plane.Quadrant).Contains ⟨(imagePoints 1).re, (imagePoints 1).im⟩
      rewrite [image_one]
      decide)

/-- The next actual product quarter stays in its same original closed lower-left quadrant. -/
private theorem second_crossings : (imageComparisons.get 1).traversal.crossings = 0 :=
  image_crossings 1 2 (by
      change (2 : Purelib.Geometry.Plane.Quadrant).Contains ⟨(imagePoints 1).re, (imagePoints 1).im⟩
      rewrite [image_one]
      decide)
    (by
      change (2 : Purelib.Geometry.Plane.Quadrant).Contains ⟨(imagePoints 2).re, (imagePoints 2).im⟩
      rewrite [image_two]
      decide)

/-- The same independently scanned third image quarter counts its genuine included terminal positive-cut event. -/
private theorem third_crossings : (imageComparisons.get 2).traversal.crossings = 1 := by
  have actual := image_crossings 2 3
    (by
      change (3 : Purelib.Geometry.Plane.Quadrant).Contains ⟨(imagePoints 2).re, (imagePoints 2).im⟩
      rewrite [image_two]
      decide)
    (by
      change (3 : Purelib.Geometry.Plane.Quadrant).Contains ⟨(imagePoints 3).re, (imagePoints 3).im⟩
      rewrite [image_three]
      decide)
  change (imageComparisons.get 2).traversal.crossings =
    Cut.lowerIndicator (Sign.ofCoordinate (imagePoints 2).im) -
      Cut.lowerIndicator (Sign.ofCoordinate (imagePoints 3).im) at actual
  rewrite [image_two, image_three] at actual
  exact actual

/-- The actual lower-phase prefix image stays in the original closed first quadrant. -/
private theorem prefix_crossings : (imageComparisons.get 4).traversal.crossings = 0 := by
  apply image_crossings 4 0
  · rewrite [lower_quadrant]
    change (0 : Purelib.Geometry.Plane.Quadrant).Contains ⟨(imagePoints 3).re, (imagePoints 3).im⟩
    rewrite [image_three]
    decide
  · change (0 : Purelib.Geometry.Plane.Quadrant).Contains ⟨(imagePoints 4).re, (imagePoints 4).im⟩
    rewrite [image_four]
    decide

/-- The same original ordered image word has its derived independently scanned signed count one. -/
private theorem image_word_crossings :
    Primitive.wordCrossings imageComparisons (Endpoint.word lowerArc.quadrant) = 1 := by
  rewrite [Primitive.wordCrossings_eq, lower_quadrant]
  change (imageComparisons.get 0).traversal.crossings + ((imageComparisons.get 1).traversal.crossings +
    ((imageComparisons.get 2).traversal.crossings + ((imageComparisons.get 4).traversal.crossings + 0))) = 1
  rewrite [first_crossings, second_crossings, third_crossings, prefix_crossings]
  rfl

/-- The actual scanner correction agrees with the quadratic-product carry of the same original phase inputs. -/
example : Primitive.wordCrossings imageComparisons (Endpoint.word lowerArc.quadrant) =
    Direction.carry periodSource.positive factor lowerPhase :=
  image_word_crossings.trans (by decide)

/-- Adopt the original cut bank's same quarter scan records under their original source preparation edge indices. -/
private def sourceQuarterComparisons : DependentVector fun entry : Purelib.Geometry.Plane.Quadrant =>
    Path.Winding.Comparison (periodSource.preparations.get entry).edge 5 :=
  DependentVector.ofFn fun entry => (cutComparisons.get (Endpoint.edgeIndex (some entry))).cast
    (Endpoint.preparations_quarter_edge periodSource cutCurves
      (Endpoint.curves_quarter periodSource Direction.one cutArc cutPoints (fun _ => rfl)) cutInterval entry)

/-- Only the genuine new lower-source prefix requires a new scan of its actual retained source preparation. -/
private def sourcePrefixComparison := Endpoint.Product.comparison periodSource lowerPhase lowerArc productForm rfl
  Direction.one lowerPoints (fun _ => rfl) lowerPoints
  (fun vertex => (metricPoint_one productForm rfl (lowerPoints vertex)).symm) lowerCurves
  (Endpoint.curves_endpoints periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl) lowerCurves
    (Endpoint.curves_quarter periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))
    (Endpoint.curves_prefix periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))) 4 (lowerPreparations.get 4)

/-- The actual lower-source comparison bank adopts all four existing original quarter scans and that same new prefix. -/
private def sourceComparisons := Endpoint.Winding.ofQuarters periodSource lowerCurves lowerPreparations
  sourceQuarterComparisons
  (Endpoint.preparations_quarter_edge periodSource lowerCurves
    (Endpoint.curves_quarter periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl)) lowerInterval)
  sourcePrefixComparison

/-- Every complete quarter comparison is retained under its exact actual original edge transport. -/
example (entry : Purelib.Geometry.Plane.Quadrant) :
    HEq (sourceComparisons.get (Endpoint.edgeIndex (some entry))) (sourceQuarterComparisons.get entry) :=
  Endpoint.Winding.ofQuarters_quarter periodSource lowerCurves lowerPreparations sourceQuarterComparisons
    (Endpoint.preparations_quarter_edge periodSource lowerCurves
      (Endpoint.curves_quarter periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl)) lowerInterval)
    sourcePrefixComparison entry

/-- The actual original canonical source word has zero scanner crossings on its retained comparison bank. -/
example : Primitive.wordCrossings sourceComparisons (Endpoint.word lowerArc.quadrant) = 0 :=
  Endpoint.Winding.crossings_eq_zero periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl) lowerCurves
    (Endpoint.curves_quarter periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))
    (Endpoint.curves_prefix periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))
    lowerPreparations sourceComparisons

/-- Materialize the same actual source and image traversal displacements once from their supplied scan banks. -/
private def sourceTurns := Primitive.turnValues sourceComparisons

/-- The actual image turn bank reads the same previously retained product comparisons. -/
private def imageTurns := Primitive.turnValues imageComparisons

/-- The nontrivial cached endpoint product is constructed once from the same original factor and phase. -/
private def projectedProduct := Direction.multiply periodSource.positive factor lowerPhase

/-- The general theorem derives the actual D5 image-word carry from both original retained scanner banks. -/
private theorem image_word_carry : Primitive.wordCrossings imageComparisons (Endpoint.word lowerArc.quadrant) =
    Direction.branchCarry factor projectedProduct :=
  Endpoint.Product.Winding.crossings_eq_carry periodSource lowerPhase lowerArc productForm rfl factor lowerPoints
    (fun _ => rfl) lowerCurves
    (Endpoint.curves_quarter periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))
    (Endpoint.curves_prefix periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))
    lowerPreparations sourceComparisons imagePoints (Endpoint.Product.points_original productForm factor lowerPoints)
    imageCurves (Endpoint.Product.curves_endpoints lowerArc.quadrant imagePoints) imagePreparations imageComparisons
    sourceTurns imageTurns (Primitive.turnValues_get sourceComparisons) (Primitive.turnValues_get imageComparisons)
    projectedProduct rfl

namespace Cells

open Purelib.Data.List

/-- Compute each actual image edge's exhaustive original axis partition once. -/
private def partitions := Endpoint.Product.partitions lowerArc.quadrant imagePoints

/-- Cache all original bounded-cell parameter matrices before any per-cell program construction. -/
private def matrices := Endpoint.Product.matrices partitions

/-- Cache each actual affine restriction of those same original matrices once. -/
private def restricted := Endpoint.Product.restrictedMatrices partitions matrices

/-- Cache each actual original image-cell denominator floor once. -/
private def floors := Endpoint.Product.floors partitions

/-- Original image subcells retain the same whole image preparation and its differential bank. -/
private def physical := Endpoint.Product.physicalPreparations partitions imageCurves imagePreparations

/-- Source subcells retain the original canonical phase-word preparation bank. -/
private def sourcePhysical := Endpoint.Product.physicalPreparations partitions lowerCurves lowerPreparations

/-- Each projected image subcell computes its actual new preparation once from the retained matrix. -/
private def projected := Endpoint.Product.projectedPreparations partitions imageCurves matrices

/-- Source-parent subcells retain the same original period preparations under their actual endpoint maps. -/
private def originalPreparations := Endpoint.Product.sourcePreparations partitions periodSource lowerPhase lowerArc

/-- Materialize every actual source-parent rational coefficient table once. -/
private def expressions := Endpoint.Product.sourceExpressions partitions periodSource lowerPhase lowerArc

/-- Construct genuine bounded original programs from those same retained expressions and preparations. -/
private def programs := Endpoint.Product.sourcePrograms partitions periodSource lowerPhase lowerArc
  originalPreparations expressions (Endpoint.Product.sourceExpressions_get partitions periodSource lowerPhase lowerArc)

/-- Every actual product-image bounded source has a genuine admission derived from its original source-parent cell. -/
private theorem admitted (edge : Fin 5) (cell : Fin (partitions.get edge).count) :
    ((programs.get edge) cell).Admits (((physical.get edge).get cell).turningCoefficient 5) :=
  Endpoint.Product.imageCell_admitted partitions periodSource lowerPhase lowerArc productForm rfl factor
    lowerPoints (fun _ => rfl) lowerCurves
    (Endpoint.curves_quarter periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))
    (Endpoint.curves_prefix periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))
    imagePoints (Endpoint.Product.points_original productForm factor lowerPoints)
    imageCurves (Endpoint.Product.curves_endpoints lowerArc.quadrant imagePoints) edge cell
    ((originalPreparations.get edge).get cell) ((sourcePhysical.get edge).get cell)
    ((physical.get edge).get cell) ((programs.get edge) cell)
    (Endpoint.Product.sourcePrograms_admitted partitions periodSource lowerPhase lowerArc
      originalPreparations expressions
      (Endpoint.Product.sourceExpressions_get partitions periodSource lowerPhase lowerArc) edge cell)

/-- Both actual source and image cell preparations retain their same supplied whole-curve differential caches. -/
example (edge : Fin 5) (cell : Fin (partitions.get edge).count) :
    ((physical.get edge).get cell).differential = (imagePreparations.get edge).differential ∧
      ((sourcePhysical.get edge).get cell).differential = (lowerPreparations.get edge).differential := by
  constructor
  · change (((Endpoint.Product.physicalPreparations partitions imageCurves imagePreparations).get edge).get
      cell).differential = _
    rewrite [Endpoint.Product.physicalPreparations_get]
    exact Prepared.restrict_differential _ _ _
  · change (((Endpoint.Product.physicalPreparations partitions lowerCurves lowerPreparations).get edge).get
      cell).differential = _
    rewrite [Endpoint.Product.physicalPreparations_get]
    exact Prepared.restrict_differential _ _ _

/-- The source word enumerates every bounded actual image cell in its unchanged original edge order. -/
private def occurrences := Primitive.wordCells partitions (Endpoint.word lowerArc.quadrant)

/-- The same actual bounded source programs are folded once in their exhaustive original occurrence order. -/
private def geometric := RefinementProgram.geometricSum
  (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2))

/-- Materialize each original image-edge primitive row once from the same retained period primitive bank. -/
private def rows {request : CertifiedProgram.Request} (prepared : period.Prepared request) :=
  Primitive.rowValues imagePoints (Endpoint.start lowerArc.quadrant) Endpoint.finish partitions (primitives prepared).2

/-- The actual new image-cell program bank pays its independently scanned product-carry source residual.

Every actual original axis cell and genuine whole-cell admission is
constructed above. The supplied original period preparation and four
polynomial primitives remain the same caches used by the endpoint terms.
-/
example {request : CertifiedProgram.Request} (prepared : period.Prepared request) :
    Gaussian.Norm.Basic.normSq
      (Primitive.pointValue (primitives prepared).2 prepared ⟨(imagePoints 4).re, (imagePoints 4).im⟩ -
        Primitive.pointValue (primitives prepared).2 prepared ⟨(imagePoints 0).re, (imagePoints 0).im⟩ +
          (Direction.branchCarry factor projectedProduct : Canonical) * prepared.cache.sample -
            geometric.sample prepared.index) ≤
      (occurrences.length : Rational) * Purelib.Algebra.FiniteSum.Rational.Squares.coordinateSum
        (occurrences.map (fun occurrence =>
          quarterRadius
            (4 * (((restricted.get occurrence.1) occurrence.2).determinant ^ 2 /
                (floors.get occurrence.1) occurrence.2 ^ 4 *
              (periodSource.programs (Radial.quadrant
                (imagePoints (Endpoint.start lowerArc.quadrant occurrence.1))
                (imagePoints (Endpoint.finish occurrence.1))
                (Radial.cellAt (partitions.get occurrence.1) occurrence.2))).errorScale +
                  ((programs.get occurrence.1) occurrence.2).errorScale)) prepared.index)) := by
  have estimate := Primitive.word_sample_le periodSource period rfl prepared (primitives prepared).1
    (Primitive.ofPrepared_cells periodSource period rfl prepared) (primitives prepared).2
    (Primitive.ofPrepared_bank periodSource period rfl prepared)
    imagePoints (Endpoint.start lowerArc.quadrant) Endpoint.finish imageCurves
    (Endpoint.Product.curves_endpoints lowerArc.quadrant imagePoints) imagePreparations imageComparisons
    partitions matrices restricted floors (Endpoint.Product.matrices_get partitions)
    (Endpoint.Product.restrictedMatrices_get partitions matrices) (Endpoint.Product.floors_get partitions)
    physical projected programs admitted (rows prepared)
    (Primitive.rowValues_get imagePoints (Endpoint.start lowerArc.quadrant) Endpoint.finish partitions
      (primitives prepared).2) (Endpoint.path lowerArc.quadrant) occurrences rfl geometric rfl
  have carry := Endpoint.Product.Winding.crossings_eq_carry periodSource lowerPhase lowerArc productForm rfl factor
    lowerPoints (fun _ => rfl) lowerCurves
    (Endpoint.curves_quarter periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))
    (Endpoint.curves_prefix periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))
    lowerPreparations sourceComparisons imagePoints (Endpoint.Product.points_original productForm factor lowerPoints)
    imageCurves (Endpoint.Product.curves_endpoints lowerArc.quadrant imagePoints) imagePreparations imageComparisons
    sourceTurns imageTurns (Primitive.turnValues_get sourceComparisons) (Primitive.turnValues_get imageComparisons)
    projectedProduct rfl
  rewrite [carry] at estimate
  exact estimate

/-- The existing whole phase-word programs genuinely admit the same retained image preparations. -/
private theorem wholeAdmitted (edge : Fin 5) :
    (lowerPrograms edge).Admits ((imagePreparations.get edge).turningCoefficient 5) :=
  Endpoint.Product.admitted periodSource lowerPhase lowerArc productForm rfl factor lowerPoints (fun _ => rfl)
    lowerCurves (Endpoint.curves_quarter periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))
    (Endpoint.curves_prefix periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl)) imagePoints
    (Endpoint.Product.points_original productForm factor lowerPoints) imageCurves
    (Endpoint.Product.curves_endpoints lowerArc.quadrant imagePoints) edge (lowerPreparations.get edge)
    (imagePreparations.get edge) (lowerPrograms edge)
    (Endpoint.admitted periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl) lowerCurves
      (Endpoint.curves_quarter periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))
      (Endpoint.curves_prefix periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl)) lowerInterval edge)

/-- Materialize only the missing actual lower-prefix output; all quarter output observations already exist. -/
private def prefixOutput := lowerArc.program.output

/-- The whole-word head bank adopts all four original quarter observations and that same actual prefix output. -/
private def wholeHeads := vectorOfFn fun edge : Fin 5 =>
  match Endpoint.edgeOccurrence edge with
  | some entry => quarterOutputs entry
  | none => prefixOutput

/-- The adopted whole heads retain the same original whole source programs without output factories. -/
private theorem wholeHeads_original (edge : Fin 5) : wholeHeads edge = (lowerPrograms edge).output := by
  have head := vectorOfFn_apply (fun edge : Fin 5 =>
    match Endpoint.edgeOccurrence edge with
    | some entry => quarterOutputs entry
    | none => prefixOutput) edge
  have original := Endpoint.programs_original periodSource lowerPhase lowerArc edge
  cases occurrence : Endpoint.edgeOccurrence edge with
  | some entry =>
      rewrite [occurrence] at head original
      exact head.trans ((quarterOutputs_original entry).trans (congrArg RefinementProgram.output original).symm)
  | none =>
      rewrite [occurrence] at head original
      exact head.trans (congrArg RefinementProgram.output original).symm

/-- Each actual bounded program's output observation is materialized once in its original cell bank. -/
private def heads := DependentVector.ofFn fun edge : Fin 5 =>
  vectorOfFn fun cell : Fin (partitions.get edge).count => ((programs.get edge) cell).output

/-- Every retained actual bounded head belongs to the same supplied original program. -/
private theorem heads_original (edge : Fin 5) (cell : Fin (partitions.get edge).count) :
    (heads.get edge) cell = ((programs.get edge) cell).output := by
  dsimp only [heads]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  rfl

/-- Cache every actual original piece-program row once in the same bounded index order. -/
private def pieceWords := vectorOfFn fun edge : Fin 5 =>
  List.ofFn fun cell : Fin (partitions.get edge).count => (programs.get edge) cell

/-- Read the same original complete bounded program row without constructing another row. -/
private theorem pieceWords_original (edge : Fin 5) :
    pieceWords edge = List.ofFn (fun cell : Fin (partitions.get edge).count => (programs.get edge) cell) :=
  vectorOfFn_apply _ edge

/-- Retain the actual original whole source's output and geometric folds, adopting the existing quarter heads. -/
private def wholeFolds := Endpoint.folds periodSource lowerArc.quadrant lowerArc.program quarterOutputs prefixOutput

/-- The actual whole output fold has its same original bounded phase-word program inventory. -/
private theorem wholeFolds_output : wholeFolds.1 = RefinementProgram.outputSum
    ((Endpoint.word lowerArc.quadrant).map lowerPrograms) :=
  (Endpoint.folds_output periodSource lowerArc.quadrant lowerArc.program quarterOutputs prefixOutput
    quarterOutputs_original rfl).trans
      (congrArg RefinementProgram.outputSum (Endpoint.word_programs periodSource lowerPhase lowerArc).symm)

/-- The same whole geometric fold retains that exact original program word and stage models. -/
private theorem wholeFolds_geometric : wholeFolds.2 = RefinementProgram.geometricSum
    ((Endpoint.word lowerArc.quadrant).map lowerPrograms) :=
  (Endpoint.folds_geometric periodSource lowerArc.quadrant lowerArc.program quarterOutputs prefixOutput).trans
    (congrArg RefinementProgram.geometricSum (Endpoint.word_programs periodSource lowerPhase lowerArc).symm)

/-- Fold only the retained actual bounded head observations in their exhaustive original source-word order. -/
private def output := Coherent.Additive.Sum.sumList
  (occurrences.map fun occurrence => (heads.get occurrence.1) occurrence.2)

/-- The supplied bounded output fold retains every actual original program occurrence, including its order. -/
private theorem output_original : output = RefinementProgram.outputSum
    (occurrences.map fun occurrence => (programs.get occurrence.1) occurrence.2) := by
  rewrite [RefinementProgram.outputSum_eq_sumList]
  change Coherent.Additive.Sum.sumList
    (occurrences.map fun occurrence => (heads.get occurrence.1) occurrence.2) =
      Coherent.Additive.Sum.sumList
        ((occurrences.map fun occurrence => (programs.get occurrence.1) occurrence.2).map RefinementProgram.output)
  rewrite [Map.map_map]
  apply congrArg Coherent.Additive.Sum.sumList
  apply Map.map_congr_left
  intro occurrence _
  exact heads_original occurrence.1 occurrence.2

/-- Adopt every existing original bounded cache, including both whole folds, without another observation. -/
private def cellBank := Endpoint.Product.Cells.ofCaches
  (partitions := partitions) (source := periodSource) (phase := lowerPhase) (arc := lowerArc)
  originalPreparations expressions (Endpoint.Product.sourceExpressions_get partitions periodSource lowerPhase lowerArc)
  programs rfl heads heads_original pieceWords pieceWords_original occurrences rfl geometric rfl output output_original

/-- Same retained source-parent admission derives image-cell admission from the actual product geometry. -/
private theorem cellBank_admitted (edge : Fin 5) (cell : Fin (partitions.get edge).count) :
    ((cellBank.programs.get edge) cell).Admits (((physical.get edge).get cell).turningCoefficient 5) :=
  cellBank.image_admitted productForm rfl factor lowerPoints (fun _ => rfl) lowerCurves
    (Endpoint.curves_quarter periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))
    (Endpoint.curves_prefix periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))
    (Endpoint.Product.points_original productForm factor lowerPoints)
    imageCurves (Endpoint.Product.curves_endpoints lowerArc.quadrant imagePoints) edge cell
    ((sourcePhysical.get edge).get cell) ((physical.get edge).get cell)

/-- Genuine partition admissions compare the same retained whole source fold with its exhaustive image-cell fold.

The original four quarter heads and actual prefix head are adopted. Both
whole output/geometric folds and every bounded head remain supplied caches;
the finite sample telescope derives the operational payments, with no
desired output balance or scanner equality as a premise.
-/
private def reassembly := Prepared.partition_word_compare imageCurves
  (fun edge => Radial.cuts (imagePoints (Endpoint.start lowerArc.quadrant edge)) (imagePoints (Endpoint.finish edge)))
  partitions (fun edge cell => Radial.cellAt (partitions.get edge) cell) (fun _ _ => rfl)
  imagePreparations physical lowerPrograms cellBank.programs 5 wholeAdmitted cellBank_admitted
  cellBank.pieceWords cellBank.pieceWords_original
  (Endpoint.word lowerArc.quadrant) cellBank.occurrences
  (cellBank.occurrences_original.trans (Primitive.wordCells_eq partitions (Endpoint.word lowerArc.quadrant)))
  wholeHeads wholeHeads_original cellBank.heads cellBank.heads_original
  wholeFolds.1 cellBank.output wholeFolds.2 cellBank.geometric
  wholeFolds_output cellBank.output_original wholeFolds_geometric cellBank.geometric_original

/-- The cache-consuming reassembly retains its complete previous factory value on all original arguments. -/
private theorem reassembly_previous : reassembly = Prepared.partition_word_compare imageCurves
  (fun edge => Radial.cuts (imagePoints (Endpoint.start lowerArc.quadrant edge)) (imagePoints (Endpoint.finish edge)))
  partitions (fun edge cell => Radial.cellAt (partitions.get edge) cell) (fun _ _ => rfl)
  imagePreparations physical lowerPrograms programs 5 wholeAdmitted admitted pieceWords pieceWords_original
  (Endpoint.word lowerArc.quadrant) occurrences
  (Primitive.wordCells_eq partitions (Endpoint.word lowerArc.quadrant))
  wholeHeads wholeHeads_original heads heads_original wholeFolds.1 output wholeFolds.2 geometric
  wholeFolds_output output_original wholeFolds_geometric rfl := rfl

/-- The actual reassembly retains its same original whole and bounded-cell source occurrence words. -/
example : reassembly.first = RefinementProgram.outputSum ((Endpoint.word lowerArc.quadrant).map lowerPrograms) ∧
    reassembly.last = RefinementProgram.outputSum
      (occurrences.map fun occurrence => (programs.get occurrence.1) occurrence.2) :=
  ⟨reassembly.source_eq, reassembly.target_eq⟩

/-- Both complete actual output observations are retained by the real source reassembly constructor. -/
private theorem reassembly_outputs : reassembly.first = wholeFolds.1 ∧ reassembly.last = output :=
  Prepared.partition_word_compare_original imageCurves
    (fun edge => Radial.cuts
      (imagePoints (Endpoint.start lowerArc.quadrant edge)) (imagePoints (Endpoint.finish edge)))
    partitions (fun edge cell => Radial.cellAt (partitions.get edge) cell) (fun _ _ => rfl)
    imagePreparations physical lowerPrograms programs 5 wholeAdmitted admitted pieceWords pieceWords_original
    (Endpoint.word lowerArc.quadrant) occurrences
    (Primitive.wordCells_eq partitions (Endpoint.word lowerArc.quadrant))
    wholeHeads wholeHeads_original heads heads_original wholeFolds.1 output wholeFolds.2 geometric
    wholeFolds_output output_original wholeFolds_geometric rfl

/-- Select the actual original factor prefix once on the same retained canonical source. -/
private def factorArc := Endpoint.Prefix.ofDirection periodSource factor

/-- Select the genuine normalized product prefix once, retaining its original product direction. -/
private def productArc := Endpoint.Prefix.ofDirection periodSource projectedProduct

/-- Retain the original factor prefix's actual output observation once. -/
private def factorOutput := factorArc.program.output

/-- Retain the original product prefix's actual output observation once. -/
private def productOutput := productArc.program.output

/-- Both endpoint raw folds adopt the same four previously retained canonical quarter heads. -/
private def factorRaw := Endpoint.folds periodSource factorArc.quadrant factorArc.program
  quarterOutputs factorOutput

/-- The actual product raw fold reads its original program and the same retained quarter heads. -/
private def productRaw := Endpoint.folds periodSource productArc.quadrant productArc.program
  quarterOutputs productOutput

/-- The actual factor endpoint preserves the original included-cut branch operation and same period fold. -/
private def factorEndpoint := Endpoint.ofFolds factorArc.quadrant factorArc.time factorRaw periodFold

/-- The actual product endpoint preserves that same branch operation and retained period owner. -/
private def productEndpoint := Endpoint.ofFolds productArc.quadrant productArc.time productRaw periodFold

/-- The same genuine physical initial endpoint is the retained nonzero original factor pair. -/
private theorem initialNonzero : (⟨(imagePoints 0).re, (imagePoints 0).im⟩ : Pair Rational 5) ≠ 0 := by
  rewrite [image_zero]
  decide

/-- The actual final product point is nonzero independently of any output or scanner reading. -/
private theorem terminalNonzero : (⟨(imagePoints 4).re, (imagePoints 4).im⟩ : Pair Rational 5) ≠ 0 := by
  rewrite [image_four]
  decide

/-- The same original factor is the genuine normalization of the retained physical initial point. -/
private theorem initialPhase : factor.value = Direction.normalizedPair ⟨(imagePoints 0).re, (imagePoints 0).im⟩ := by
  rewrite [image_zero]
  exact (congrArg Direction.value (Direction.ofPair_value factor)).symm

/-- The original computed product normalizes the same retained physical terminal point. -/
private theorem terminalPhase : projectedProduct.value =
    Direction.normalizedPair ⟨(imagePoints 4).re, (imagePoints 4).im⟩ := by
  rewrite [image_four]
  change Direction.normalizedPair (factor.value * lowerPhase.value) = Direction.normalizedPair ⟨5 / 3, 2 / 3⟩
  apply congrArg Direction.normalizedPair
  decide

/-- The original product prefix contains its actual unnormalized endpoint in the selected closed quadrant. -/
example : productArc.quadrant.Contains ⟨(imagePoints 4).re, (imagePoints 4).im⟩ :=
  productArc.contains_pair _ terminalNonzero terminalPhase

/-- The nonunit physical product point has the same retained prefix parameter and its original coordinates. -/
example : productArc.time =
    (Purelib.Geometry.Plane.Quadrant.unrotate productArc.quadrant ⟨(imagePoints 4).re, (imagePoints 4).im⟩).y /
      ((Purelib.Geometry.Plane.Quadrant.unrotate productArc.quadrant ⟨(imagePoints 4).re, (imagePoints 4).im⟩).x +
        (Purelib.Geometry.Plane.Quadrant.unrotate productArc.quadrant ⟨(imagePoints 4).re, (imagePoints 4).im⟩).y) :=
  productArc.parameter_eq_pair _ terminalNonzero terminalPhase

/-- The actual selected lower prefix excludes only its genuine terminal-positive-axis presentation. -/
example : lowerArc.time ≠ 1 := lowerArc.time_ne_one_of_last lower_quadrant

/-- The selected factor endpoint adopts its same supplied raw folds literally. -/
example : factorEndpoint = factorRaw := Endpoint.ofFolds_prefix periodSource factor factorArc factorRaw periodFold

/-- Genuine admitted cell sources realize both actual endpoint sources and their independently retained word count.

The source, factor and product preparations/programs remain distinct
original banks. Both endpoint folds adopt the same four quarter heads and
period fold. The primitive estimate derives the operational relation; no
source reading, desired count or output balance is a premise.
-/
private def sourceEndpointComparison := Primitive.word_output_equivalent_of_prefixes periodSource period rfl
  imagePoints (Endpoint.start lowerArc.quadrant) Endpoint.finish imageCurves
  (Endpoint.Product.curves_endpoints lowerArc.quadrant imagePoints) imagePreparations imageComparisons
  partitions matrices restricted floors (Endpoint.Product.matrices_get partitions)
  (Endpoint.Product.restrictedMatrices_get partitions matrices) (Endpoint.Product.floors_get partitions)
  physical projected programs admitted (Endpoint.path lowerArc.quadrant) occurrences rfl geometric rfl
  factor projectedProduct factorArc productArc initialNonzero terminalNonzero initialPhase terminalPhase
  factorRaw productRaw periodFold factorEndpoint productEndpoint
  (Endpoint.folds_geometric periodSource factorArc.quadrant factorArc.program quarterOutputs factorOutput)
  (Endpoint.folds_geometric periodSource productArc.quadrant productArc.program quarterOutputs productOutput)
  rfl rfl rfl (fun occurrence => (heads.get occurrence.1) occurrence.2)
  (fun occurrence => heads_original occurrence.1 occurrence.2) quarterOutputs quarterOutputs_original
  factorOutput productOutput rfl rfl output output_original
  (Endpoint.folds_output periodSource factorArc.quadrant factorArc.program quarterOutputs factorOutput
    quarterOutputs_original rfl)
  (Endpoint.folds_output periodSource productArc.quadrant productArc.program quarterOutputs productOutput
    quarterOutputs_original rfl) rfl

/-- Adopt the same saved source prefix, completed head and both retained whole folds. -/
private def sourceObservation : Endpoint.Observation periodSource periodFold lowerPhase :=
  Endpoint.Observation.ofCaches lowerArc prefixOutput rfl wholeFolds
    (Endpoint.folds_output periodSource lowerArc.quadrant lowerArc.program
      quarterOutputs prefixOutput quarterOutputs_original rfl)
    (Endpoint.folds_geometric periodSource lowerArc.quadrant lowerArc.program quarterOutputs prefixOutput)
    wholeFolds (Endpoint.ofFolds_prefix periodSource lowerPhase lowerArc wholeFolds periodFold).symm

/-- Every adopted source cache is the same supplied original tuple field. -/
private theorem sourceObservation_original :
    sourceObservation.initial = lowerArc ∧ sourceObservation.head = prefixOutput ∧
      sourceObservation.raw = wholeFolds ∧ sourceObservation.fold = wholeFolds :=
  Endpoint.Observation.ofCaches_readback lowerArc prefixOutput rfl wholeFolds
    (Endpoint.folds_output periodSource lowerArc.quadrant lowerArc.program
      quarterOutputs prefixOutput quarterOutputs_original rfl)
    (Endpoint.folds_geometric periodSource lowerArc.quadrant lowerArc.program quarterOutputs prefixOutput)
    wholeFolds (Endpoint.ofFolds_prefix periodSource lowerPhase lowerArc wholeFolds periodFold).symm

/-- Adopt the same saved factor prefix, completed head and both retained whole folds. -/
private def factorObservation : Endpoint.Observation periodSource periodFold factor :=
  Endpoint.Observation.ofCaches factorArc factorOutput rfl factorRaw
    (Endpoint.folds_output periodSource factorArc.quadrant factorArc.program
      quarterOutputs factorOutput quarterOutputs_original rfl)
    (Endpoint.folds_geometric periodSource factorArc.quadrant factorArc.program quarterOutputs factorOutput)
    factorEndpoint rfl

/-- Every adopted factor cache is the same supplied original tuple field. -/
private theorem factorObservation_original :
    factorObservation.initial = factorArc ∧ factorObservation.head = factorOutput ∧
      factorObservation.raw = factorRaw ∧ factorObservation.fold = factorEndpoint :=
  Endpoint.Observation.ofCaches_readback factorArc factorOutput rfl factorRaw
    (Endpoint.folds_output periodSource factorArc.quadrant factorArc.program
      quarterOutputs factorOutput quarterOutputs_original rfl)
    (Endpoint.folds_geometric periodSource factorArc.quadrant factorArc.program quarterOutputs factorOutput)
    factorEndpoint rfl

/-- Adopt the same saved product prefix, completed head and both retained whole folds. -/
private def productObservation : Endpoint.Observation periodSource periodFold projectedProduct :=
  Endpoint.Observation.ofCaches productArc productOutput rfl productRaw
    (Endpoint.folds_output periodSource productArc.quadrant productArc.program
      quarterOutputs productOutput quarterOutputs_original rfl)
    (Endpoint.folds_geometric periodSource productArc.quadrant productArc.program quarterOutputs productOutput)
    productEndpoint rfl

/-- Every adopted product cache is the same supplied original tuple field. -/
private theorem productObservation_original :
    productObservation.initial = productArc ∧ productObservation.head = productOutput ∧
      productObservation.raw = productRaw ∧ productObservation.fold = productEndpoint :=
  Endpoint.Observation.ofCaches_readback productArc productOutput rfl productRaw
    (Endpoint.folds_output periodSource productArc.quadrant productArc.program
      quarterOutputs productOutput quarterOutputs_original rfl)
    (Endpoint.folds_geometric periodSource productArc.quadrant productArc.program quarterOutputs productOutput)
    productEndpoint rfl

/-- The original whole phase source realizes its genuine factor/product endpoint residual and independent carry.

Actual whole and bounded folds are those already retained by the source
reassembly. The all-factor scanner theorem derives the correction from
both actual supplied scan banks. No second winding term is added to the
full source, and both endpoint included-cut operations remain unchanged.
-/
private def composition : NamedEquivalent wholeFolds.1.name
    (CoherentNamed.add (Coherent.Additive.subtractName productEndpoint.1 factorEndpoint.1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact
        (Direction.branchCarry factor projectedProduct : Canonical)) periodFold.1)).name := by
  let compared := Endpoint.Product.source_composition_ofObservations
      (source := periodSource) (phase := lowerPhase) (arc := lowerArc)
      (form := productForm) (diagonal := rfl) (factor := factor)
      (pointData := lowerPoints) (points_original := fun _ => rfl)
      (curveData := lowerCurves)
      (curves_quarter_original := Endpoint.curves_quarter periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))
      (prefix_original := Endpoint.curves_prefix periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))
      (whole := lowerPreparations) (originalComparisons := sourceComparisons)
      (imagePoints := imagePoints) (images_original := Endpoint.Product.points_original productForm factor lowerPoints)
      (imageCurves := imageCurves)
      (curves_original := Endpoint.Product.curves_endpoints lowerArc.quadrant imagePoints)
      (imageWhole := imagePreparations) (imageComparisons := imageComparisons)
      (originalTurns := sourceTurns) (imageTurns := imageTurns)
      (original_readback := Primitive.turnValues_get sourceComparisons)
      (image_readback := Primitive.turnValues_get imageComparisons)
      (product := projectedProduct) (product_original := rfl)
      (partitions := partitions) (matrices := matrices) (restricted := restricted) (minimum := floors)
      (matrices_original := Endpoint.Product.matrices_get partitions)
      (restricted_original := Endpoint.Product.restrictedMatrices_get partitions matrices)
      (minimum_original := Endpoint.Product.floors_get partitions)
      (physical := physical) (projected := projected) (wholePrograms := lowerPrograms) (programs := programs)
      (wholeAdmitted := wholeAdmitted) (admitted := admitted) (pieceWords := pieceWords)
      (pieceWords_original := pieceWords_original) (occurrences := occurrences) (inventory := rfl)
      (wholeHeads := wholeHeads) (wholeHeads_original := wholeHeads_original)
      (heads := heads) (heads_original := heads_original)
      (sourceFold := wholeFolds) (cellOutput := output) (geometric := geometric)
      (source_output := wholeFolds_output) (cell_output := output_original)
      (source_geometric := wholeFolds_geometric) (cell_geometric := rfl)
      (reassembly := reassembly) (reassembly_original := rfl)
      (period := period) (period_original := rfl) (initial := factorArc) (terminal := productArc)
      (firstRaw := factorRaw) (lastRaw := productRaw) (periodFold := periodFold)
      (firstFold := factorEndpoint) (lastFold := productEndpoint)
      (firstRaw_original := Endpoint.folds_geometric periodSource factorArc.quadrant factorArc.program
        quarterOutputs factorOutput)
      (lastRaw_original := Endpoint.folds_geometric periodSource productArc.quadrant productArc.program
        quarterOutputs productOutput)
      (periodGeometric_original := rfl) (firstFold_original := rfl) (lastFold_original := rfl)
      (quarterOutputs := quarterOutputs) (quarters_original := quarterOutputs_original)
      (firstOutput := factorOutput) (lastOutput := productOutput)
      (firstOutput_original := rfl) (lastOutput_original := rfl)
      (firstRaw_output := Endpoint.folds_output periodSource factorArc.quadrant factorArc.program
        quarterOutputs factorOutput quarterOutputs_original rfl)
      (lastRaw_output := Endpoint.folds_output periodSource productArc.quadrant productArc.program
        quarterOutputs productOutput quarterOutputs_original rfl)
      (periodOutput_original := rfl)
      sourceObservation sourceObservation_original.1 sourceObservation_original.2.2.1
      factorObservation factorObservation_original.2.2.2 productObservation productObservation_original.2.2.2
      initialNonzero terminalNonzero initialPhase terminalPhase sourceEndpointComparison rfl
  let before := Eq.ndrec
    (motive := fun name => NamedEquivalent name
      (CoherentNamed.add (Coherent.Additive.subtractName productObservation.fold.1 factorObservation.fold.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact
          (Direction.branchCarry factor projectedProduct : Canonical)) periodFold.1)).name)
    compared (congrArg (fun pair : CoherentNamed × Geometric.GeometricApproximation => pair.1.name)
      sourceObservation_original.2.2.2)
  exact Eq.ndrec (motive := fun name => NamedEquivalent wholeFolds.1.name name) before
    (congrArg₂ (fun first last : CoherentNamed × Geometric.GeometricApproximation =>
      (CoherentNamed.add (Coherent.Additive.subtractName last.1 first.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact
          (Direction.branchCarry factor projectedProduct : Canonical)) periodFold.1)).name)
      factorObservation_original.2.2.2 productObservation_original.2.2.2)

/-- Adopt the existing four period heads and both folds at the original requested period state. -/
private def periodInputs {request : CertifiedProgram.Request} (prepared : period.Prepared request) :
    periodSource.PeriodInputs quarterOutputs periodFold :=
  periodSource.preparePeriodInputs quarterOutputs periodFold quarterOutputs_original rfl rfl prepared.toState none

/-- Read the retained open numerator at the count independently computed from the physical image scans. -/
private def scannedReading : Endpoint.Reading wholeFolds.1 factorEndpoint.1 productEndpoint.1 periodFold.1
    (Primitive.wordCrossings imageComparisons (Endpoint.word lowerArc.quadrant)) := by
  rewrite [image_word_carry]
  exact composition

/-- Pay the physical image-cell quotient against the signed open reading in the same period units.

The actual source reassembly compares the distinct image-cell and whole
numerator folds. Its finite payment is requested at the tolerance reserved
by the saved denominator, and both endpoint quotients use that same paid
period. The count is the independently scanned open word's positive-cut
crossing.
-/
private def compareImageInPeriod {request : CertifiedProgram.Request} (prepared : period.Prepared request)
    (target : Rational) (positive : 0 < target) (sourceStart wordStart leftStart rightStart : Nat) := by
  let input := periodInputs prepared
  let actual := Primitive.Normalized.ofPeriodReading input scannedReading
  let numeratorTarget := Primitive.Normalized.numeratorTarget actual.denominator target
  have numeratorPositive := Primitive.Normalized.numeratorTarget_positive actual.denominator positive
  let reassembled := reassembly.onOutputs wholeFolds.1 output reassembly_outputs.1 reassembly_outputs.2
  let paid := reassembled.symm.compare sourceStart wordStart numeratorTarget numeratorPositive
  let physical := Quotient.quotient output actual.denominator
  let compared := actual.comparePhysical physical rfl target positive paid leftStart rightStart
  exact (⟨actual, ⟨physical, rfl⟩, compared⟩ :
    (normalized : type_of% actual) ×
      (quotient : { cache : type_of% physical // cache.prepared = normalized.denominator }) ×
      Equivalence.Comparison (Name.Sampling.approximation quotient.val.output.name)
        (Name.Sampling.approximation normalized.reading.name) leftStart rightStart target)

/-- The entire reading shares the paid denominator and retains both signed endpoints with the computed count one. -/
example {request : CertifiedProgram.Request} (prepared : period.Prepared request)
    (target : Rational) (positive : 0 < target) (sourceStart wordStart leftStart rightStart : Nat) :
    let actual := (compareImageInPeriod prepared target positive sourceStart wordStart leftStart rightStart).1
    actual.denominator = (periodInputs prepared).denominator ∧
      actual.reading = CoherentNamed.add (Coherent.Additive.subtractName actual.terminal.output actual.initial.output)
        (CoherentNamed.Coherence.exact 1) := by
  let input := periodInputs prepared
  let actual := Primitive.Normalized.ofPeriodReading input scannedReading
  change actual.denominator = input.denominator ∧
    actual.reading = CoherentNamed.add (Coherent.Additive.subtractName actual.terminal.output actual.initial.output)
      (CoherentNamed.Coherence.exact 1)
  refine ⟨Primitive.Normalized.ofPeriodReading_denominator input scannedReading, actual.reading_eq.trans ?_⟩
  exact congrArg (fun count : Int => CoherentNamed.add
    (Coherent.Additive.subtractName actual.terminal.output actual.initial.output)
    (CoherentNamed.Coherence.exact (count : Canonical))) image_word_crossings

/-- Both original starts and the all-later squared error bound follow from the actual physical comparison. -/
example {request : CertifiedProgram.Request} (prepared : period.Prepared request)
    (target : Rational) (positive : 0 < target) (sourceStart wordStart leftStart rightStart : Nat) :
    let retained := compareImageInPeriod prepared target positive sourceStart wordStart leftStart rightStart
    leftStart ≤ retained.2.2.leftIndex ∧ rightStart ≤ retained.2.2.rightIndex ∧
      ∀ leftLater rightLater, retained.2.2.leftIndex ≤ leftLater → retained.2.2.rightIndex ≤ rightLater →
        Gaussian.Norm.Basic.normSq
          ((Name.Sampling.approximation retained.2.1.val.output.name).sample leftLater -
            (Name.Sampling.approximation retained.1.reading.name).sample rightLater) < target :=
  let compared := (compareImageInPeriod prepared target positive sourceStart wordStart leftStart rightStart).2.2
  ⟨compared.left_ge, compared.right_ge, fun _ _ left right => compared.close left right⟩

/-- The migrated complete comparison retains the same original primitive and reassembly controller value. -/
private theorem composition_previous : composition =
    Endpoint.Product.source_composition_ofCaches
      (source := periodSource) (phase := lowerPhase) (arc := lowerArc)
      (form := productForm) (diagonal := rfl) (factor := factor)
      (pointData := lowerPoints) (points_original := fun _ => rfl)
      (curveData := lowerCurves)
      (curves_quarter_original := Endpoint.curves_quarter periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))
      (prefix_original := Endpoint.curves_prefix periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))
      (whole := lowerPreparations) (originalComparisons := sourceComparisons)
      (imagePoints := imagePoints) (images_original := Endpoint.Product.points_original productForm factor lowerPoints)
      (imageCurves := imageCurves)
      (curves_original := Endpoint.Product.curves_endpoints lowerArc.quadrant imagePoints)
      (imageWhole := imagePreparations) (imageComparisons := imageComparisons)
      (originalTurns := sourceTurns) (imageTurns := imageTurns)
      (original_readback := Primitive.turnValues_get sourceComparisons)
      (image_readback := Primitive.turnValues_get imageComparisons)
      (product := projectedProduct) (product_original := rfl)
      (partitions := partitions) (matrices := matrices) (restricted := restricted) (minimum := floors)
      (matrices_original := Endpoint.Product.matrices_get partitions)
      (restricted_original := Endpoint.Product.restrictedMatrices_get partitions matrices)
      (minimum_original := Endpoint.Product.floors_get partitions)
      (physical := physical) (projected := projected) (wholePrograms := lowerPrograms) (programs := programs)
      (wholeAdmitted := wholeAdmitted) (admitted := admitted) (pieceWords := pieceWords)
      (pieceWords_original := pieceWords_original) (occurrences := occurrences) (inventory := rfl)
      (wholeHeads := wholeHeads) (wholeHeads_original := wholeHeads_original)
      (heads := heads) (heads_original := heads_original)
      (sourceFold := wholeFolds) (cellOutput := output) (geometric := geometric)
      (source_output := wholeFolds_output) (cell_output := output_original)
      (source_geometric := wholeFolds_geometric) (cell_geometric := rfl)
      (reassembly := reassembly) (reassembly_original := rfl)
      (period := period) (period_original := rfl) (initial := factorArc) (terminal := productArc)
      (firstRaw := factorRaw) (lastRaw := productRaw) (periodFold := periodFold)
      (firstFold := factorEndpoint) (lastFold := productEndpoint)
      (firstRaw_original := Endpoint.folds_geometric periodSource factorArc.quadrant factorArc.program
        quarterOutputs factorOutput)
      (lastRaw_original := Endpoint.folds_geometric periodSource productArc.quadrant productArc.program
        quarterOutputs productOutput)
      (periodGeometric_original := rfl) (firstFold_original := rfl) (lastFold_original := rfl)
      (quarterOutputs := quarterOutputs) (quarters_original := quarterOutputs_original)
      (firstOutput := factorOutput) (lastOutput := productOutput)
      (firstOutput_original := rfl) (lastOutput_original := rfl)
      (firstRaw_output := Endpoint.folds_output periodSource factorArc.quadrant factorArc.program
        quarterOutputs factorOutput quarterOutputs_original rfl)
      (lastRaw_output := Endpoint.folds_output periodSource productArc.quadrant productArc.program
        quarterOutputs productOutput quarterOutputs_original rfl)
      (periodOutput_original := rfl)
      initialNonzero terminalNonzero initialPhase terminalPhase sourceEndpointComparison rfl := by
  dsimp only [composition]
  rewrite (config := {transparency := .default}) [Endpoint.Product.source_composition_ofObservations_original]
  dsimp only []
  have left {first last target : Named} (same : first = last)
      (value : NamedEquivalent first target) :
      HEq (Eq.ndrec (motive := fun name => NamedEquivalent name target) value same) value := by
    cases same
    rfl
  have right {source first last : Named} (same : first = last)
      (value : NamedEquivalent source first) :
      HEq (Eq.ndrec (motive := fun name => NamedEquivalent source name) value same) value := by
    cases same
    rfl
  apply eq_of_heq
  apply HEq.trans (right _ _)
  apply HEq.trans (left _ _)
  apply HEq.trans (right _ _)
  apply HEq.trans (left _ _)
  rfl

/-- The actual D5 source composition uses the independently derived nonzero carry and original output names. -/
example : NamedEquivalent wholeFolds.1.name
    (CoherentNamed.add (Coherent.Additive.subtractName productEndpoint.1 factorEndpoint.1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact
        (Direction.branchCarry factor projectedProduct : Canonical)) periodFold.1)).name := composition

/-- Retain both signed original lifts whose genuine projected product crosses the included cut. -/
private def firstTurn : Lifted 5 := ⟨periodSource.positive, factor, -2⟩

/-- The second signed lift keeps its original lower-half direction and positive winding. -/
private def secondTurn : Lifted 5 := ⟨periodSource.positive, lowerPhase, 1⟩

/-- The actual independently computed carry is one, while the complete original composed winding is zero. -/
example : Direction.branchCarry firstTurn.direction (Lifted.compose firstTurn secondTurn).direction = 1 ∧
    (Lifted.compose firstTurn secondTurn).winding = 0 := by decide

/-- Three completed individual quotient caches normalize the original nonunit product source without replay.

The actual individual observations are shallow original cache adopters of
those quotients, original raw/endpoint banks and separately supplied
readings. The previously retained physical source composition is reused;
its original constructor provenance derives the normalized reading sum.
-/
private def normalizedComposition (denominator : Division.Prepared actualPeriod.first)
    (firstQuotient : Quotient factorEndpoint.1 actualPeriod.first)
    (secondQuotient : Quotient wholeFolds.1 actualPeriod.first)
    (productQuotient : Quotient productEndpoint.1 actualPeriod.first)
    (firstPrepared : firstQuotient.prepared = denominator)
    (secondPrepared : secondQuotient.prepared = denominator)
    (productPrepared : productQuotient.prepared = denominator)
    (firstReading secondReading productReading : CoherentNamed)
    (firstReading_original : firstReading = CoherentNamed.add firstQuotient.output
      (CoherentNamed.Coherence.exact (firstTurn.winding : Canonical)))
    (secondReading_original : secondReading = CoherentNamed.add secondQuotient.output
      (CoherentNamed.Coherence.exact (secondTurn.winding : Canonical)))
    (productReading_original : productReading = CoherentNamed.add productQuotient.output
      (CoherentNamed.Coherence.exact ((Lifted.compose firstTurn secondTurn).winding : Canonical))) :
    NamedEquivalent (CoherentNamed.add firstReading secondReading).name productReading.name :=
  let first : TurnObservation periodSource firstTurn actualPeriod quarterOutputs periodFold denominator :=
    TurnObservation.ofCaches factorArc factorOutput factorRaw factorEndpoint firstQuotient firstReading
      quarterOutputs_original rfl rfl rfl firstPrepared firstReading_original rfl rfl
  let second : TurnObservation periodSource secondTurn actualPeriod quarterOutputs periodFold denominator :=
    TurnObservation.ofCaches lowerArc prefixOutput wholeFolds wholeFolds secondQuotient secondReading
      quarterOutputs_original rfl rfl
      (Endpoint.ofFolds_prefix periodSource lowerPhase lowerArc wholeFolds periodFold).symm
      secondPrepared secondReading_original rfl rfl
  let product : TurnObservation periodSource (Lifted.compose firstTurn secondTurn)
      actualPeriod quarterOutputs periodFold denominator :=
    TurnObservation.ofCaches productArc productOutput productRaw productEndpoint productQuotient productReading
      quarterOutputs_original rfl rfl rfl productPrepared productReading_original rfl rfl
  (TurnObservation.composeOfSourceCaches
    (first := first) (second := second) (product := product)
    (form := productForm) (diagonal := rfl)
    (pointData := lowerPoints) (points_original := fun _ => rfl)
    (curveData := lowerCurves)
    (curves_quarter_original := Endpoint.curves_quarter periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))
    (prefix_original := Endpoint.curves_prefix periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))
    (whole := lowerPreparations) (originalComparisons := sourceComparisons)
    (imagePoints := imagePoints) (images_original := Endpoint.Product.points_original productForm factor lowerPoints)
    (imageCurves := imageCurves)
    (curves_original := Endpoint.Product.curves_endpoints lowerArc.quadrant imagePoints)
    (imageWhole := imagePreparations) (imageComparisons := imageComparisons)
    (originalTurns := sourceTurns) (imageTurns := imageTurns)
    (original_readback := Primitive.turnValues_get sourceComparisons)
    (image_readback := Primitive.turnValues_get imageComparisons)
    (partitions := partitions) (matrices := matrices) (restricted := restricted) (minimum := floors)
    (matrices_original := Endpoint.Product.matrices_get partitions)
    (restricted_original := Endpoint.Product.restrictedMatrices_get partitions matrices)
    (minimum_original := Endpoint.Product.floors_get partitions)
    (physical := physical) (projected := projected) (wholePrograms := lowerPrograms)
    (wholePrograms_original := fun _ => rfl) (programs := programs)
    (wholeAdmitted := wholeAdmitted) (admitted := admitted) (pieceWords := pieceWords)
    (pieceWords_original := pieceWords_original) (occurrences := occurrences) (inventory := rfl)
    (wholeHeads := wholeHeads) (wholeHeads_original := wholeHeads_original)
    (heads := heads) (heads_original := heads_original)
    (cellOutput := output) (geometric := geometric)
    (cell_output := output_original) (cell_geometric := rfl)
    (reassembly := reassembly) (reassembly_original := rfl)
    (periodProgram := period) (period_original := rfl)
    composition (by
      exact composition_previous.trans (Endpoint.Product.source_composition_ofCaches_eq
          (source := periodSource) (phase := lowerPhase) (arc := lowerArc)
          (form := productForm) (diagonal := rfl) (factor := factor)
          (pointData := lowerPoints) (points_original := fun _ => rfl)
          (curveData := lowerCurves)
          (curves_quarter_original := Endpoint.curves_quarter
          periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))
          (prefix_original := Endpoint.curves_prefix periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))
          (whole := lowerPreparations) (originalComparisons := sourceComparisons)
          (imagePoints := imagePoints)
          (images_original := Endpoint.Product.points_original productForm factor lowerPoints)
          (imageCurves := imageCurves)
          (curves_original := Endpoint.Product.curves_endpoints lowerArc.quadrant imagePoints)
          (imageWhole := imagePreparations) (imageComparisons := imageComparisons)
          (originalTurns := sourceTurns) (imageTurns := imageTurns)
          (original_readback := Primitive.turnValues_get sourceComparisons)
          (image_readback := Primitive.turnValues_get imageComparisons)
          (product := projectedProduct) (product_original := rfl)
          (partitions := partitions) (matrices := matrices) (restricted := restricted) (minimum := floors)
          (matrices_original := Endpoint.Product.matrices_get partitions)
          (restricted_original := Endpoint.Product.restrictedMatrices_get partitions matrices)
          (minimum_original := Endpoint.Product.floors_get partitions)
          (physical := physical) (projected := projected) (wholePrograms := lowerPrograms) (programs := programs)
          (wholeAdmitted := wholeAdmitted) (admitted := admitted) (pieceWords := pieceWords)
          (pieceWords_original := pieceWords_original) (occurrences := occurrences) (inventory := rfl)
          (wholeHeads := wholeHeads) (wholeHeads_original := wholeHeads_original)
          (heads := heads) (heads_original := heads_original)
          (sourceFold := wholeFolds) (cellOutput := output) (geometric := geometric)
          (source_output := wholeFolds_output) (cell_output := output_original)
          (source_geometric := wholeFolds_geometric) (cell_geometric := rfl)
          (reassembly := reassembly) (reassembly_original := rfl)
          (period := period) (period_original := rfl) (initial := factorArc) (terminal := productArc)
          (firstRaw := factorRaw) (lastRaw := productRaw) (periodFold := periodFold)
          (firstFold := factorEndpoint) (lastFold := productEndpoint)
          (firstRaw_original := Endpoint.folds_geometric periodSource factorArc.quadrant factorArc.program
            quarterOutputs factorOutput)
          (lastRaw_original := Endpoint.folds_geometric periodSource productArc.quadrant productArc.program
            quarterOutputs productOutput)
          (periodGeometric_original := rfl) (firstFold_original := rfl) (lastFold_original := rfl)
          (quarterOutputs := quarterOutputs) (quarters_original := quarterOutputs_original)
          (firstOutput := factorOutput) (lastOutput := productOutput)
          (firstOutput_original := rfl) (lastOutput_original := rfl)
          (firstRaw_output := Endpoint.folds_output periodSource factorArc.quadrant factorArc.program
            quarterOutputs factorOutput quarterOutputs_original rfl)
          (lastRaw_output := Endpoint.folds_output periodSource productArc.quadrant productArc.program
            quarterOutputs productOutput quarterOutputs_original rfl)
          (periodOutput_original := rfl)
          initialNonzero terminalNonzero initialPhase terminalPhase sourceEndpointComparison rfl))).2

/-- Each actual quotient and reading is materialized once before the original cache-adopting composition client. -/
private def computedComposition (denominator : Division.Prepared actualPeriod.first) :=
  let first := Quotient.quotient factorEndpoint.1 denominator
  let second := Quotient.quotient wholeFolds.1 denominator
  let product := Quotient.quotient productEndpoint.1 denominator
  let firstReading := CoherentNamed.add first.output (CoherentNamed.Coherence.exact (firstTurn.winding : Canonical))
  let secondReading := CoherentNamed.add second.output (CoherentNamed.Coherence.exact (secondTurn.winding : Canonical))
  let productReading := CoherentNamed.add product.output
    (CoherentNamed.Coherence.exact ((Lifted.compose firstTurn secondTurn).winding : Canonical))
  normalizedComposition denominator first second product rfl rfl rfl
    firstReading secondReading productReading rfl rfl rfl

end Cells

namespace Identity

/-- The identity factor retains its original parameter-five direction. -/
private def factor : Direction 5 := Direction.one

/-- Every actual original point is its same identity-product image, without an image-point factory. -/
private theorem imagePoints_original (vertex : Fin 5) : lowerPoints vertex =
    metricPoint productForm ⟨factor.value.re, -factor.value.im⟩ (lowerPoints vertex) :=
  (metricPoint_one productForm rfl (lowerPoints vertex)).symm

/-- Original canonical curves retain the same actual endpoint coordinates under the identity image. -/
private theorem imageCurves_original (edge : Fin 5) : lowerCurves edge =
    segment (lowerPoints (Endpoint.start lowerArc.quadrant edge)) (lowerPoints (Endpoint.finish edge)) :=
  Endpoint.curves_endpoints periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl) lowerCurves
    (Endpoint.curves_quarter periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))
    (Endpoint.curves_prefix periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl)) edge

open Purelib.Data.List

/-- Compute each actual image edge's exhaustive original axis partition once. -/
private def partitions := Endpoint.Product.partitions lowerArc.quadrant lowerPoints

/-- Cache all original bounded-cell parameter matrices before any per-cell program construction. -/
private def matrices := Endpoint.Product.matrices partitions

/-- Cache each actual affine restriction of those same original matrices once. -/
private def restricted := Endpoint.Product.restrictedMatrices partitions matrices

/-- Cache each actual original image-cell denominator floor once. -/
private def floors := Endpoint.Product.floors partitions

/-- Original image subcells retain the same whole image preparation and its differential bank. -/
private def physical := Endpoint.Product.physicalPreparations partitions lowerCurves lowerPreparations

/-- Source subcells retain the original canonical phase-word preparation bank. -/
private def sourcePhysical := physical

/-- Each projected image subcell computes its actual new preparation once from the retained matrix. -/
private def projected := Endpoint.Product.projectedPreparations partitions lowerCurves matrices

/-- Source-parent subcells retain the same original period preparations under their actual endpoint maps. -/
private def originalPreparations := Endpoint.Product.sourcePreparations partitions periodSource lowerPhase lowerArc

/-- Materialize every actual source-parent rational coefficient table once. -/
private def expressions := Endpoint.Product.sourceExpressions partitions periodSource lowerPhase lowerArc

/-- Construct genuine bounded original programs from those same retained expressions and preparations. -/
private def programs := Endpoint.Product.sourcePrograms partitions periodSource lowerPhase lowerArc
  originalPreparations expressions (Endpoint.Product.sourceExpressions_get partitions periodSource lowerPhase lowerArc)

/-- Every actual product-image bounded source has a genuine admission derived from its original source-parent cell. -/
private theorem admitted (edge : Fin 5) (cell : Fin (partitions.get edge).count) :
    ((programs.get edge) cell).Admits (((physical.get edge).get cell).turningCoefficient 5) :=
  Endpoint.Product.imageCell_admitted partitions periodSource lowerPhase lowerArc productForm rfl factor
    lowerPoints (fun _ => rfl) lowerCurves
    (Endpoint.curves_quarter periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))
    (Endpoint.curves_prefix periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))
    lowerPoints imagePoints_original
    lowerCurves imageCurves_original edge cell
    ((originalPreparations.get edge).get cell) ((sourcePhysical.get edge).get cell)
    ((physical.get edge).get cell) ((programs.get edge) cell)
    (Endpoint.Product.sourcePrograms_admitted partitions periodSource lowerPhase lowerArc
      originalPreparations expressions
      (Endpoint.Product.sourceExpressions_get partitions periodSource lowerPhase lowerArc) edge cell)

/-- The source word enumerates every bounded actual image cell in its unchanged original edge order. -/
private def occurrences := Primitive.wordCells partitions (Endpoint.word lowerArc.quadrant)

/-- The same actual bounded source programs are folded once in their exhaustive original occurrence order. -/
private def geometric := RefinementProgram.geometricSum
  (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2))

/-- The existing whole phase-word programs genuinely admit the same retained image preparations. -/
private theorem wholeAdmitted (edge : Fin 5) :
    (lowerPrograms edge).Admits ((lowerPreparations.get edge).turningCoefficient 5) :=
  Endpoint.Product.admitted periodSource lowerPhase lowerArc productForm rfl factor lowerPoints (fun _ => rfl)
    lowerCurves (Endpoint.curves_quarter periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))
    (Endpoint.curves_prefix periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl)) lowerPoints
    imagePoints_original lowerCurves
    imageCurves_original edge (lowerPreparations.get edge)
    (lowerPreparations.get edge) (lowerPrograms edge)
    (Endpoint.admitted periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl) lowerCurves
      (Endpoint.curves_quarter periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))
      (Endpoint.curves_prefix periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl)) lowerInterval edge)

/-- Adopt the same original whole-prefix head instead of observing its program again. -/
private def prefixOutput := Cells.prefixOutput

/-- All five original whole heads remain the exact existing observation bank. -/
private def wholeHeads := Cells.wholeHeads

/-- The retained original whole heads preserve the same actual program indices. -/
private theorem wholeHeads_original (edge : Fin 5) : wholeHeads edge = (lowerPrograms edge).output :=
  Cells.wholeHeads_original edge

/-- The original complete raw output and geometric fold are reused as one exact cache pair. -/
private def wholeFolds := Cells.wholeFolds

/-- The adopted original output fold reads the same exhaustive lower-prefix word. -/
private theorem wholeFolds_output : wholeFolds.1 =
    RefinementProgram.outputSum ((Endpoint.word lowerArc.quadrant).map lowerPrograms) := Cells.wholeFolds_output

/-- The adopted original geometric fold keeps the same actual whole-program models. -/
private theorem wholeFolds_geometric : wholeFolds.2 =
    RefinementProgram.geometricSum ((Endpoint.word lowerArc.quadrant).map lowerPrograms) := Cells.wholeFolds_geometric

/-- Each actual bounded program's output observation is materialized once in its original cell bank. -/
private def heads := DependentVector.ofFn fun edge : Fin 5 =>
  vectorOfFn fun cell : Fin (partitions.get edge).count => ((programs.get edge) cell).output

/-- Every retained actual bounded head belongs to the same supplied original program. -/
private theorem heads_original (edge : Fin 5) (cell : Fin (partitions.get edge).count) :
    (heads.get edge) cell = ((programs.get edge) cell).output := by
  dsimp only [heads]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  rfl

/-- Cache every actual original piece-program row once in the same bounded index order. -/
private def pieceWords := vectorOfFn fun edge : Fin 5 =>
  List.ofFn fun cell : Fin (partitions.get edge).count => (programs.get edge) cell

/-- Read the same original complete bounded program row without constructing another row. -/
private theorem pieceWords_original (edge : Fin 5) :
    pieceWords edge = List.ofFn (fun cell : Fin (partitions.get edge).count => (programs.get edge) cell) :=
  vectorOfFn_apply _ edge

/-- Fold only the retained actual bounded head observations in their exhaustive original source-word order. -/
private def output := Coherent.Additive.Sum.sumList
  (occurrences.map fun occurrence => (heads.get occurrence.1) occurrence.2)

/-- The supplied bounded output fold retains every actual original program occurrence, including its order. -/
private theorem output_original : output = RefinementProgram.outputSum
    (occurrences.map fun occurrence => (programs.get occurrence.1) occurrence.2) := by
  rewrite [RefinementProgram.outputSum_eq_sumList]
  change Coherent.Additive.Sum.sumList
    (occurrences.map fun occurrence => (heads.get occurrence.1) occurrence.2) =
      Coherent.Additive.Sum.sumList
        ((occurrences.map fun occurrence => (programs.get occurrence.1) occurrence.2).map RefinementProgram.output)
  rewrite [Map.map_map]
  apply congrArg Coherent.Additive.Sum.sumList
  apply Map.map_congr_left
  intro occurrence _
  exact heads_original occurrence.1 occurrence.2

/-- Adopt every existing original bounded cache, including both whole folds, without another observation. -/
private def cellBank := Endpoint.Product.Cells.ofCaches
  (partitions := partitions) (source := periodSource) (phase := lowerPhase) (arc := lowerArc)
  originalPreparations expressions (Endpoint.Product.sourceExpressions_get partitions periodSource lowerPhase lowerArc)
  programs rfl heads heads_original pieceWords pieceWords_original occurrences rfl geometric rfl output output_original

/-- Same retained source-parent admission derives image-cell admission from the actual product geometry. -/
private theorem cellBank_admitted (edge : Fin 5) (cell : Fin (partitions.get edge).count) :
    ((cellBank.programs.get edge) cell).Admits (((physical.get edge).get cell).turningCoefficient 5) :=
  cellBank.image_admitted productForm rfl factor lowerPoints (fun _ => rfl) lowerCurves
    (Endpoint.curves_quarter periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))
    (Endpoint.curves_prefix periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))
    imagePoints_original
    lowerCurves imageCurves_original edge cell
    ((sourcePhysical.get edge).get cell) ((physical.get edge).get cell)

/-- Genuine partition admissions compare the same retained whole source fold with its exhaustive image-cell fold.

The original four quarter heads and actual prefix head are adopted. Both
whole output/geometric folds and every bounded head remain supplied caches;
the finite sample telescope derives the operational payments, with no
desired output balance or scanner equality as a premise.
-/
private def reassembly := Prepared.partition_word_compare lowerCurves
  (fun edge => Radial.cuts (lowerPoints (Endpoint.start lowerArc.quadrant edge)) (lowerPoints (Endpoint.finish edge)))
  partitions (fun edge cell => Radial.cellAt (partitions.get edge) cell) (fun _ _ => rfl)
  lowerPreparations physical lowerPrograms cellBank.programs 5 wholeAdmitted cellBank_admitted
  cellBank.pieceWords cellBank.pieceWords_original
  (Endpoint.word lowerArc.quadrant) cellBank.occurrences
  (cellBank.occurrences_original.trans (Primitive.wordCells_eq partitions (Endpoint.word lowerArc.quadrant)))
  wholeHeads wholeHeads_original cellBank.heads cellBank.heads_original
  wholeFolds.1 cellBank.output wholeFolds.2 cellBank.geometric
  wholeFolds_output cellBank.output_original wholeFolds_geometric cellBank.geometric_original

/-- The cache-consuming reassembly retains its complete previous factory value on all original arguments. -/
private theorem reassembly_previous : reassembly = Prepared.partition_word_compare lowerCurves
  (fun edge => Radial.cuts (lowerPoints (Endpoint.start lowerArc.quadrant edge)) (lowerPoints (Endpoint.finish edge)))
  partitions (fun edge cell => Radial.cellAt (partitions.get edge) cell) (fun _ _ => rfl)
  lowerPreparations physical lowerPrograms programs 5 wholeAdmitted admitted pieceWords pieceWords_original
  (Endpoint.word lowerArc.quadrant) occurrences
  (Primitive.wordCells_eq partitions (Endpoint.word lowerArc.quadrant))
  wholeHeads wholeHeads_original heads heads_original wholeFolds.1 output wholeFolds.2 geometric
  wholeFolds_output output_original wholeFolds_geometric rfl := rfl

/-- Retain the identity factor's original negative complete turn. -/
private def firstTurn : Lifted 5 := ⟨periodSource.positive, factor, -1⟩

/-- Retain the original lower-half direction and its independent positive signed winding. -/
private def secondTurn : Lifted 5 := ⟨periodSource.positive, lowerPhase, 3⟩

/-- This actual identity product has zero carry and preserves the signed winding sum of two. -/
example : Direction.branchCarry firstTurn.direction (Lifted.compose firstTurn secondTurn).direction = 0 ∧
    (Lifted.compose firstTurn secondTurn).winding = 2 := by decide

/-- Materialize only the genuinely missing selected included-cut prefix head. -/
private def initialOutput := cutArc.program.output

/-- Retain the actual zero-width selected-prefix raw folds once, preserving its original constant program. -/
private def initialRaw := Endpoint.folds periodSource cutArc.quadrant cutArc.program quarterOutputs initialOutput

/-- Adopt completed original observations with a shared right/product quotient and actual zero carry.

Both right and product observations retain the SAME quotient object and
raw/endpoint folds. Their signed reading fields remain distinct. Actual
identity geometry, exhaustive original cells, genuine admissions and the
retained reassembly derive the source relation; no balance is a premise.
-/
private def normalizedComposition (denominator : Division.Prepared actualPeriod.first)
    (firstQuotient : Quotient initialRaw.1 actualPeriod.first)
    (phaseQuotient : Quotient wholeFolds.1 actualPeriod.first)
    (firstPrepared : firstQuotient.prepared = denominator)
    (phasePrepared : phaseQuotient.prepared = denominator)
    (firstReading secondReading productReading : CoherentNamed)
    (firstReading_original : firstReading = CoherentNamed.add firstQuotient.output
      (CoherentNamed.Coherence.exact (firstTurn.winding : Canonical)))
    (secondReading_original : secondReading = CoherentNamed.add phaseQuotient.output
      (CoherentNamed.Coherence.exact (secondTurn.winding : Canonical)))
    (productReading_original : productReading = CoherentNamed.add phaseQuotient.output
      (CoherentNamed.Coherence.exact ((Lifted.compose firstTurn secondTurn).winding : Canonical))) :
    NamedEquivalent (CoherentNamed.add firstReading secondReading).name productReading.name :=
  let first : TurnObservation periodSource firstTurn actualPeriod quarterOutputs periodFold denominator :=
    TurnObservation.ofCaches cutArc initialOutput initialRaw initialRaw firstQuotient firstReading
      quarterOutputs_original rfl rfl
      (Endpoint.ofFolds_prefix periodSource Direction.one cutArc initialRaw periodFold).symm
      firstPrepared firstReading_original rfl rfl
  let second : TurnObservation periodSource secondTurn actualPeriod quarterOutputs periodFold denominator :=
    TurnObservation.ofCaches lowerArc prefixOutput wholeFolds wholeFolds phaseQuotient secondReading
      quarterOutputs_original rfl rfl
      (Endpoint.ofFolds_prefix periodSource lowerPhase lowerArc wholeFolds periodFold).symm
      phasePrepared secondReading_original rfl rfl
  let product : TurnObservation periodSource (Lifted.compose firstTurn secondTurn)
      actualPeriod quarterOutputs periodFold denominator :=
    TurnObservation.ofCaches lowerArc prefixOutput wholeFolds wholeFolds phaseQuotient productReading
      quarterOutputs_original rfl rfl
      (Endpoint.ofFolds_prefix periodSource lowerPhase lowerArc wholeFolds periodFold).symm
      phasePrepared productReading_original rfl rfl
  (TurnObservation.compose
    (first := first) (second := second) (product := product)
    (form := productForm) (diagonal := rfl)
    (pointData := lowerPoints) (points_original := fun _ => rfl)
    (curveData := lowerCurves)
    (curves_quarter_original := Endpoint.curves_quarter periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))
    (prefix_original := Endpoint.curves_prefix periodSource lowerPhase lowerArc lowerPoints (fun _ => rfl))
    (whole := lowerPreparations) (originalComparisons := sourceComparisons)
    (imagePoints := lowerPoints) (images_original := imagePoints_original)
    (imageCurves := lowerCurves) (curves_original := imageCurves_original)
    (imageWhole := lowerPreparations) (imageComparisons := sourceComparisons)
    (originalTurns := sourceTurns) (imageTurns := sourceTurns)
    (original_readback := Primitive.turnValues_get sourceComparisons)
    (image_readback := Primitive.turnValues_get sourceComparisons)
    (partitions := partitions) (matrices := matrices) (restricted := restricted) (minimum := floors)
    (matrices_original := Endpoint.Product.matrices_get partitions)
    (restricted_original := Endpoint.Product.restrictedMatrices_get partitions matrices)
    (minimum_original := Endpoint.Product.floors_get partitions)
    (physical := physical) (projected := projected) (wholePrograms := lowerPrograms)
    (wholePrograms_original := fun _ => rfl) (programs := programs)
    (wholeAdmitted := wholeAdmitted) (admitted := admitted) (pieceWords := pieceWords)
    (pieceWords_original := pieceWords_original) (occurrences := occurrences) (inventory := rfl)
    (wholeHeads := wholeHeads) (wholeHeads_original := wholeHeads_original)
    (heads := heads) (heads_original := heads_original)
    (cellOutput := output) (geometric := geometric)
    (cell_output := output_original) (cell_geometric := rfl)
    (reassembly := reassembly) (reassembly_original := rfl)
    (periodProgram := period) (period_original := rfl)).2

/-- Construct each missing quotient once, sharing the actual right/product quotient before shallow adoption. -/
private def computedComposition (denominator : Division.Prepared actualPeriod.first) :=
  let first := Quotient.quotient initialRaw.1 denominator
  let phase := Quotient.quotient wholeFolds.1 denominator
  let firstReading := CoherentNamed.add first.output (CoherentNamed.Coherence.exact (firstTurn.winding : Canonical))
  let secondReading := CoherentNamed.add phase.output (CoherentNamed.Coherence.exact (secondTurn.winding : Canonical))
  let productReading := CoherentNamed.add phase.output
    (CoherentNamed.Coherence.exact ((Lifted.compose firstTurn secondTurn).winding : Canonical))
  normalizedComposition denominator first phase rfl rfl firstReading secondReading productReading rfl rfl rfl

end Identity

end Products

end Paths

end Subsegments

/-- Adopt a supplied original signed observation with its same completed caches and paid denominator. -/
private def adoptedTurn {request : CertifiedProgram.Request} (prepared : period.Prepared request)
    (actual : TurnObservation periodSource phaseTurn actualPeriod quarterOutputs periodFold
      (periodSource.preparePeriod actualPeriod period rfl prepared.toState)) :=
  TurnObservation.ofCaches actual.arc actual.prefixOutput actual.raw actual.endpoint actual.quotient actual.reading
    actual.outputs_eq actual.prefixOutput_eq actual.raw_eq actual.endpoint_eq actual.preparation_eq actual.reading_eq
    actual.period_output_eq actual.period_geometric_eq

/-- The adopter preserves the complete actual quotient and its same owned output without another quotient factory. -/
example {request : CertifiedProgram.Request} (prepared : period.Prepared request) :
    HEq (adoptedTurn prepared (cachedTurn prepared)).quotient (cachedTurn prepared).quotient ∧
      (adoptedTurn prepared (cachedTurn prepared)).quotient.output = (cachedTurn prepared).quotient.output := by
  have actual := TurnObservation.ofCaches_readback (cachedTurn prepared).arc (cachedTurn prepared).prefixOutput
    (cachedTurn prepared).raw (cachedTurn prepared).endpoint (cachedTurn prepared).quotient
    (cachedTurn prepared).reading (cachedTurn prepared).outputs_eq (cachedTurn prepared).prefixOutput_eq
    (cachedTurn prepared).raw_eq (cachedTurn prepared).endpoint_eq (cachedTurn prepared).preparation_eq
    (cachedTurn prepared).reading_eq (cachedTurn prepared).period_output_eq (cachedTurn prepared).period_geometric_eq
  exact ⟨actual.2.2.2.2.1, actual.2.2.2.2.2.1⟩

end Prefixes

end SourcePrimitives

end TestPurelib.Geometry.Rational.RadialIntervals
