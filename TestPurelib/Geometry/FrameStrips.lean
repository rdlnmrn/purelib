module

import Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation

import Purelib.Geometry.Surfaces.Triangulation.Turning.Evaluation

import Purelib.Topology.Surface.Triangulation.Incidence.Permutation

import Purelib.Geometry.Rational.Plane.Turn.Lifted

import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum

import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Plane.Metric.Frame.Segment
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.Affine
import Purelib.Geometry.Rational.Plane.Turn.Path.Filling
import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Affine
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Reversal
import Purelib.Topology.Surface.Triangulation.Corner
import Purelib.Topology.Surface.Triangulation.Corners
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Topology.Surface.Triangulation.Link.Orbit
import Purelib.Topology.Surface.Triangulation.Preparation
import Purelib.Geometry.Triangles.Metric
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Geometry.Surfaces.Triangulation.Turning.Path
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Differential
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Path.Segment.Coordinate
import Purelib.Polynomial.Clearance.Pair.Basic
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Rational.Pair.Path.Affine
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Sign.Typed.Compatibility
import Purelib.Data.List.Permutation
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Fin.Bijection.Decomposition
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.List.Attach
import Purelib.Data.List.Map
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Geometry.Triangles.SignedArea

open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)

/-!
# Actual nonconstant diagonal-frame strips

The original metric is `diag((1+x²)²,1)` with density `1+x²`.
Its retained coordinate frame sends the reference vector `(1,t-1/2)` to
`((1+t²)²,(1+t²)(t-1/2))`. The same original two-triangle topology
retains both scanned curves, genuine endpoint connectors and an independently
scanned reversed diagonal. Actual coordinate products derive cancellation.
-/

namespace TestPurelib.Geometry.FrameStrips

open Purelib.Polynomial.Dense.Rational.Substitution

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat (Interval)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Algebra
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.Geometry.Rational.Plane.Turn
open Path.Winding (Comparison Reversal)
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Path
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Clearance.Pair.Basic renaming Certificate → PairClearance
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Topology.Surface.Triangulation

/-- The actual positive, nonconstant coefficient retains its original sparse polynomial owner. -/
private def density : RationalFunction 2 := RationalFunction.ofPolynomial
  (Sparse.add (Sparse.constant 1) (Sparse.pow (Sparse.atom 0) 2))

/-- Both axes retain the actual anisotropic original coefficient expressions. -/
private def metric : Field :=
  ⟨RationalFunction.mul density density, RationalFunction.constant 0, RationalFunction.constant 1⟩

/-- The actual density is defined throughout the original rational plane. -/
private theorem density_defined (point : Point Rational) : density.Defined (Point.environment point) :=
  RationalFunction.defined_ofPolynomial _ _

/-- The original sparse coefficient reads the genuine nonconstant positive quadratic. -/
private theorem density_value (point : Point Rational) : density.eval (Point.environment point) = 1 + point.x ^ 2 := by
  rewrite [density, RationalFunction.eval_ofPolynomial, Sparse.eval_add, Sparse.eval_constant,
    Sparse.eval_pow, Sparse.eval_atom, Point.environment_zero]
  rfl

/-- The actual density has positive value at every original point. -/
private theorem density_positive (point : Point Rational) : 0 < density.eval (Point.environment point) := by
  rewrite [density_value]
  exact Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct point.x)

/-- The same original metric coefficients read the actual diagonal Gram form. -/
private theorem metric_form (point : Point Rational) : metric.formAt point =
    Gram.ofCoefficients ((1 + point.x ^ 2) ^ 2) 0 1 := by
  dsimp only [Field.formAt, metric]
  rewrite [RationalFunction.eval_mul, density_value, RationalFunction.eval_constant,
    RationalFunction.eval_constant]
  exact congrArg (fun first => Gram.ofCoefficients first 0 1) (by ring1)

/-- All original points satisfy the actual coefficient domains and both positive principal minors. -/
private theorem admitted (point : Point Rational) : metric.Admitted point := by
  constructor
  · exact ⟨RationalFunction.defined_mul _ _ _ (density_defined point) (density_defined point),
      RationalFunction.defined_constant _ _, RationalFunction.defined_constant _ _⟩
  · rewrite [metric_form]
    have positive : 0 < (1 + point.x ^ 2) ^ 2 := by
      have original := density_positive point
      rewrite [density_value] at original
      exact (Arithmetic.mul_pos_direct original original).trans_eq (by ring1)
    constructor
    · exact positive
    · change 0 < (1 + point.x ^ 2) ^ 2 * 1 - 0 * 0
      exact positive.trans_eq (by ring1)

/-- The original canonical coefficient identity supplies the density factor without selecting a square root. -/
private theorem factor : Field.DeterminantFactor metric 1 density :=
  .ofIdentity (by decide) (fun point _ => density_defined point) (fun point _ => density_positive point) (by decide)

/-- The original metric first and second coefficient banks are materialized once. -/
private def metricExpressions := Field.Expressions.ofMetric metric

/-- Both original endpoint metric differentials are retained separately outside any path reader. -/
private def initialData := Field.Differential.ofPoint metricExpressions (⟨0, 0⟩ : Point Rational) (admitted _)

/-- The terminal original metric differential keeps the same nonconstant field and all derivative caches. -/
private def terminalData := Field.Differential.ofPoint metricExpressions (⟨1, 0⟩ : Point Rational) (admitted _)

/-- Both actual endpoint coordinate frames consume those same retained metric caches. -/
private def initialFrame := factor.frame initialData

/-- The terminal frame is a genuinely anisotropic scale at its original point. -/
private def terminalFrame := factor.frame terminalData

/-- The same metric is nonconstant and its terminal frame has distinct positive coordinate factors. -/
theorem frame_caches : initialFrame.map.matrix = ⟨1, 0, 0, 1⟩ ∧
    terminalFrame.map.matrix = ⟨4, 0, 0, 2⟩ := by
  constructor <;> decide

section CanonicalInterpolation

open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- The SAME far-from-identity terminal frame has a genuine uniform interpolation floor on every supplied ray.

The original metric differential, frame matrix and its finite coefficient
bound stay retained. The first ray coordinate supplies its true squared
floor; no new frame, scan or proposed winding is used.
-/
theorem terminal_interpolation_floor (scale time : Rational) (inside : 0 ≤ scale ∧ scale ≤ 1) :
    (1 / 22 : Rational) ≤
      (Point.Vector.transform (Matrix2.identityInterpolation terminalFrame.map.matrix scale)
        (⟨1, time - 1 / 2⟩ : Point Rational)).x ^ 2 +
      (Point.Vector.transform (Matrix2.identityInterpolation terminalFrame.map.matrix scale)
        (⟨1, time - 1 / 2⟩ : Point Rational)).y ^ 2 := by
  have coefficients := factor.frame_matrix terminalData terminalFrame
  have actual := frame_caches.2
  have first : terminalData.form.matrix.a = 4 :=
    (congrArg Matrix2.a coefficients).symm.trans (congrArg Matrix2.a actual)
  have mixed : terminalData.form.matrix.b = 0 :=
    (congrArg Matrix2.b coefficients).symm.trans (congrArg Matrix2.b actual)
  have last : (factor.parameterMap terminalData).factor = 2 :=
    (congrArg Matrix2.d coefficients).symm.trans (congrArg Matrix2.d actual)
  have floor : (1 : Rational) ≤ (1 : Rational) ^ 2 + (time - 1 / 2) ^ 2 :=
    (show (1 : Rational) = 1 ^ 2 by decide).trans_le
      (le_add_of_nonneg_right (Arithmetic.sq_nonneg_direct _))
  have lowerFirst : (1 : Rational) ≤ terminalData.form.matrix.a :=
    (by decide : (1 : Rational) ≤ 4).trans_eq first.symm
  have lowerLast : (1 : Rational) ≤ (factor.parameterMap terminalData).factor :=
    (by decide : (1 : Rational) ≤ 2).trans_eq last.symm
  have bounded : terminalData.form.matrix.a ^ 2 + terminalData.form.matrix.b ^ 2 +
      (factor.parameterMap terminalData).factor ^ 2 ≤ (20 : Rational) := by
    rewrite [first, mixed, last]
    decide
  have paid := factor.frame_interpolation_normSq_lower terminalData terminalFrame
    (⟨1, time - 1 / 2⟩ : Point Rational) scale 1 1 1 20 inside (by decide) (by decide)
    (by decide) (by decide) lowerFirst lowerLast (by decide) floor bounded
  exact (show (1 / 22 : Rational) = (1 * 1) ^ 2 * 1 / (2 + 20) by decide).trans_le paid

end CanonicalInterpolation

/-- The original physical polynomial curve retains both nonconstant frame-coordinate tables. -/
private def physicalCurve : RationalCurve :=
  ⟨⟨[⟨1, 0⟩, ⟨0, 1⟩, ⟨2, -1 / 2⟩, ⟨0, 1⟩, ⟨1, -1 / 2⟩]⟩, ⟨[1]⟩⟩

/-- The original quotient derivative banks for the physical curve are materialized once. -/
private def physicalDifferential := RationalCurve.Differential.ofCurve physicalCurve

/-- The original preparation adopts that same actual derivative cache without rebuilding it. -/
private def prepared := RationalCurve.Turning.Prepared.ofDifferential physicalDifferential 0 1

/-- The physical path is the original retained cleared edge of that exact preparation. -/
private def physical : PolynomialEdge := prepared.edge

/-- The original cleared coordinate caches are the actual quartic and cubic frame images. -/
private theorem physical_tables : physical.realPart = ⟨[1, 0, 2, 0, 1]⟩ ∧
    physical.imagPart = ⟨[1, -1 / 2, 1, -1 / 2]⟩ := by constructor <;> decide

/-- The original physical coordinate readings are the genuine nonconstant diagonal-frame action. -/
private theorem physical_value (time : Rational) : physical.realPart.eval time = (1 + time ^ 2) ^ 2 ∧
    physical.imagPart.eval time = (1 + time ^ 2) * (time - 1 / 2) := by
  rewrite [physical_tables.1, physical_tables.2]
  constructor
  · change ((((0 * time + 1) * time + 0) * time + 2) * time + 0) * time + 1 = _
    ring1
  · change (((0 * time + 1) * time + -1 / 2) * time + 1) * time + -1 / 2 = _
    rewrite [show (-1 : Rational) / 2 = -(1 / 2) by decide]
    ring1

/-- Every supplied original frame over the same physical point has exactly those retained path-coordinate readings. -/
theorem actual_frame_path (time : Rational)
    (data : Field.Differential metric (⟨time, 0⟩ : Point Rational) (admitted _))
    (frame : Gram.Frame data.form (factor.parameterMap data) (⟨1, 0⟩ : Point Rational)) :
    Point.Vector.transform frame.map.matrix (⟨1, time - 1 / 2⟩ : Point Rational) =
      ⟨physical.realPart.eval time, physical.imagPart.eval time⟩ := by
  have first := congrArg (fun form : Gram Rational => form.matrix.a)
    (data.form_eq.trans (metric_form (⟨time, 0⟩ : Point Rational)))
  have mixed := congrArg (fun form : Gram Rational => form.matrix.b)
    (data.form_eq.trans (metric_form (⟨time, 0⟩ : Point Rational)))
  change data.form.matrix.a = (1 + time ^ 2) ^ 2 at first
  change data.form.matrix.b = 0 at mixed
  have last : (factor.parameterMap data).factor = 1 + time ^ 2 := density_value _
  rewrite [factor.frame_matrix data frame]
  rewrite [(physical_value time).1, (physical_value time).2]
  change (⟨data.form.matrix.a * 1 + data.form.matrix.b * (time - 1 / 2),
    0 * 1 + (factor.parameterMap data).factor * (time - 1 / 2)⟩ : Point Rational) = _
  rewrite [first, mixed, last]
  apply Point.ext <;> ring1

/-- The original positive diagonal frame preserves the genuine reference coordinate sign at every point. -/
theorem actual_frame_pivot (time : Rational)
    (data : Field.Differential metric (⟨time, 0⟩ : Point Rational) (admitted _))
    (frame : Gram.Frame data.form (factor.parameterMap data) (⟨1, 0⟩ : Point Rational)) :
    0 < (Point.Vector.transform frame.map.matrix (⟨1, time - 1 / 2⟩ : Point Rational)).x := by
  have mixed := congrArg (fun form : Gram Rational => form.matrix.b)
    (data.form_eq.trans (metric_form (⟨time, 0⟩ : Point Rational)))
  change data.form.matrix.b = 0 at mixed
  have retained := factor.frame_coordinate_product_positive data frame mixed
    (⟨1, time - 1 / 2⟩ : Point Rational) false 1 (by change (0 : Rational) < 1 * 1; decide)
  change 0 < 1 * (Point.Vector.transform frame.map.matrix (⟨1, time - 1 / 2⟩ : Point Rational)).x at retained
  rewrite [one_mul] at retained
  exact retained

/-- The actual real coordinate stays above one, so the original physical path has a genuine uniform floor. -/
private theorem physical_real_lower (time : Rational) : 1 ≤ physical.realPart.eval time := by
  rewrite [(physical_value time).1]
  have nonnegative := Arithmetic.sq_nonneg_direct time
  have base : (1 : Rational) ≤ 1 + time ^ 2 := by
    simpa only [add_zero] using Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) nonnegative
  exact (Arithmetic.mul_le_mul_direct base base (by decide)
    ((by decide : (0 : Rational) ≤ 1).trans base)).trans_eq (by ring1)

/-- The real floor proves quantitative clearance for the same retained original physical polynomial path. -/
private def physicalClearance : PairClearance physical.realPart
    physical.imagPart ⟨0, 1, by decide⟩ where
  bound := 1
  positive := by decide
  lower := by
    intro time _
    have lower := physical_real_lower time
    have square := Arithmetic.mul_le_mul_direct lower lower (by decide) ((by decide : (0 : Rational) ≤ 1).trans lower)
    have paid : (1 : Rational) ≤ physical.realPart.eval time ^ 2 := square.trans_eq (by ring1)
    exact paid.trans (le_add_of_nonneg_right (Arithmetic.sq_nonneg_direct _))

/-- The original finite scanner constructs the physical comparison from that genuine retained clearance. -/
private def physicalComparison : Comparison physical (1 : Rational) :=
  Comparison.scan physical (by decide) (by decide) physicalClearance

/-- The same original physical quotient has its actual nonzero denominator on the complete unit interval. -/
private theorem physical_denominator (time : Rational) : physicalCurve.denominatorAt time ≠ 0 := by
  change (0 : Canonical) * Purelib.Data.Gaussian.Cast.Path.ofCoordinate time + 1 ≠ 0
  rewrite [Purelib.Data.Gaussian.Basic.zero_mul, Purelib.Data.Gaussian.Basic.zero_add]
  decide

/-- The original physical curve is genuinely zero-excluding by its same independently retained comparison. -/
theorem physical_nonzero (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) : physicalCurve.point time ≠ 0 :=
  prepared.point_nonzero_of_comparison 1 physicalComparison time inside (physical_denominator time)

/-- The original reference curve is the affine vector before the actual diagonal-frame action. -/
private def referenceStart : Canonical := ⟨1, -1 / 2⟩

/-- The reference terminal ray remains its original endpoint owner. -/
private def referenceFinish : Canonical := ⟨1, 1 / 2⟩

/-- The physical terminal ray reads the same quartic/cubic endpoint. -/
private def physicalFinish : Canonical := ⟨4, 1⟩

/-- The actual retained diagonal polynomial is used by both independently scanned seam occurrences. -/
private def diagonal := Segment.segment coordinatePolynomial referenceFinish referenceStart

/-- Retain the six actual original strip occurrences in the original quadrilateral slot order. -/
private def paths : Path.Filling.Paths Quadrilateral.disk :=
  .cons physical (.cons (Segment.segment coordinatePolynomial physicalFinish referenceFinish)
    (.cons (Segment.segment coordinatePolynomial referenceFinish referenceStart)
      (.cons (Segment.segment coordinatePolynomial referenceStart referenceStart)
        (.cons diagonal (.cons (diagonal.affine 1 (-1) 0 1) .nil)))))

/-- The separately retained original reference path is traversed in its own forward direction. -/
private def reference :=
  (paths ⟨2, by decide⟩).affine 1 (-1) 0 1

/-- Actual reverse substitution preserves the same original constant real coordinate. -/
private theorem reversed_real (time : Rational) : reference.realPart.eval time = 1 := by
  change ((Segment.segment coordinatePolynomial referenceFinish referenceStart).affine 1 (-1) 0 1).realPart.eval
    time = 1
  rewrite [PolynomialEdge.affine_real, Segment.coordinate_real]
  change (1 : Rational) + (1 + -1 * time) * (1 - 1) = 1
  ring1

/-- A true constant real reading gives clearance on the same supplied polynomial pair. -/
private def realOneClearance (edge : PolynomialEdge) (interval : Interval.Bounds)
    (realOne : ∀ time, edge.realPart.eval time = 1) :
    PairClearance edge.realPart edge.imagPart interval where
  bound := 1
  positive := by decide
  lower := by
    intro time _
    rewrite [realOne]
    exact (show (1 : Rational) = 1 ^ 2 by decide).trans_le
      (le_add_of_nonneg_right (Arithmetic.sq_nonneg_direct _))

/-- The original reference scan is constructed independently from its true coordinate floor. -/
private def referenceComparison : Comparison reference (1 : Rational) :=
  Comparison.scan reference (by decide) (by decide)
    (realOneClearance reference ⟨0, 1, by decide⟩ reversed_real)

/-- Retain the physical scan and all five independent original connector/diagonal scans once. -/
private def comparisons : Path.Filling.Comparisons paths (1 : Rational) :=
  .cons physicalComparison
    (.cons (Comparison.ofSegmentPivot (by decide) (paths ⟨1, by decide⟩) physicalFinish referenceFinish rfl false 1
      (by decide) (by decide) (by decide) (by decide))
      (.cons (Comparison.ofSegmentPivot (by decide) (paths ⟨2, by decide⟩) referenceFinish referenceStart rfl false 1
        (by decide) (by decide) (by decide) (by decide))
        (.cons (Comparison.ofSegmentPivot (by decide) (paths ⟨3, by decide⟩) referenceStart referenceStart rfl false 1
          (by decide) (by decide) (by decide) (by decide))
          (.cons (Comparison.ofSegmentPivot (by decide) (paths ⟨4, by decide⟩)
            referenceFinish referenceStart rfl false 1
            (by decide) (by decide) (by decide) (by decide))
            (.cons (Comparison.scan (paths ⟨5, by decide⟩) (by decide) (by decide)
              (realOneClearance _ ⟨0, 1, by decide⟩ reversed_real)) .nil)))))

/-- All original slot edges retain their actual unit parameter endpoints. -/
private theorem unit_parameters : Path.Filling.UnitParameters paths := by
  intro slot
  have all : ∀ index : Fin 6, (paths index).start = 0 ∧ (paths index).stop = 1 := by decide
  exact all slot.code

/-- The physical strip retains all four original vertices, including its genuine stationary initial connector. -/
private def vertices (index : Fin 4) : Pair Rational 1 :=
  if index.val = 0 then ⟨1, 1 / 2⟩ else if index.val = 2 then ⟨4, 1⟩ else ⟨1, -1 / 2⟩

/-- Every actual original endpoint agrees with the original incidence-selected vertex bank. -/
private theorem endpoints : Path.Filling.Endpoints paths vertices := by
  intro slot
  have all : ∀ index : Fin 6,
      Path.value (Path.Filling.path paths (Slot.ofCode Quadrilateral.disk index)) (1 : Rational)
        (Path.Filling.path paths (Slot.ofCode Quadrilateral.disk index)).start =
          vertices (Slot.ofCode Quadrilateral.disk index).edge.start ∧
      Path.value (Path.Filling.path paths (Slot.ofCode Quadrilateral.disk index)) (1 : Rational)
        (Path.Filling.path paths (Slot.ofCode Quadrilateral.disk index)).stop =
          vertices (Slot.ofCode Quadrilateral.disk index).edge.finish := by decide
  have actual := all slot.code
  rewrite [Slot.ofCode_code] at actual
  exact actual

/-- The original diagonal occurrences are genuine reversed polynomial parameterizations. -/
private theorem opposite : Path.Filling.Opposite paths := by decide

/-- The independently scanned physical polynomial remains in the genuine right half-plane. -/
private theorem physical_products : Comparison.CoordinateProducts physicalComparison false := by
  intro time _
  change 0 < physical.realPart.eval 0 * physical.realPart.eval time
  have initial : physical.realPart.eval 0 = 1 := by rewrite [(physical_value 0).1]; decide
  rewrite [initial, one_mul]
  exact (show (0 : Rational) < 1 by decide).trans_le (physical_real_lower time)

/-- Each actual retained connector scan inherits its true same-sign coordinate products. -/
private theorem slot_products (index : Fin 6) :
    Comparison.CoordinateProducts (comparisons.get index) false := by
  refine Fin.cases physical_products ?_ index
  intro index
  refine Fin.cases ?_ ?_ index
  · exact Comparison.coordinate_products_of_segment physicalFinish referenceFinish
              (comparisons.get ⟨1, by decide⟩) false (by decide)
  · intro index
    refine Fin.cases ?_ ?_ index
    · exact Comparison.coordinate_products_of_segment referenceFinish referenceStart
              (comparisons.get ⟨2, by decide⟩) false (by decide)
    · intro index
      refine Fin.cases ?_ ?_ index
      · exact Comparison.coordinate_products_of_segment referenceStart referenceStart
              (comparisons.get ⟨3, by decide⟩) false (by decide)
      · intro index
        refine Fin.cases ?_ ?_ index
        · exact Comparison.coordinate_products_of_segment referenceFinish referenceStart
              (comparisons.get ⟨4, by decide⟩) false (by decide)
        · intro index
          refine Fin.cases ?_ ?_ index
          · intro time _
            change 0 < reference.realPart.eval _ * reference.realPart.eval time
            rewrite [reversed_real, reversed_real]
            decide
          · intro empty
            exact Fin.elim0 empty

/-- Actual incidence selects the same genuine coordinate products on each original triangular face. -/
private theorem products :
    Path.Filling.CoordinateProducts Quadrilateral.surface.incidence comparisons (fun _ => false) :=
  fun corner => slot_products (Quadrilateral.surface.incidence.slot corner).code

/-- The original six scans and genuine reversed diagonal derive zero boundary winding through actual incidence. -/
theorem boundary_turn_zero :
    Lifted.sum (by decide) (fun slot => (Path.Filling.comparison comparisons slot).traversal.turn)
      (Slot.boundaryOccurrences Quadrilateral.disk) = Lifted.zero (by decide) :=
  Path.Filling.boundary_turn_eq_zero_of_coordinate_products (by decide) Quadrilateral.surface.incidence comparisons
    endpoints unit_parameters opposite (fun _ => false) products

/-- The actual ordered outer path contains the original nonlinear physical path followed by its terminal connector. -/
private def forwardSlots : List (Slot Quadrilateral.disk) := [.boundary ⟨0, by decide⟩, .boundary ⟨1, by decide⟩]

/-- The reference keeps its own stationary initial occurrence and independently scanned forward affine path. -/
private def referencePaths (index : Fin 2) : PolynomialEdge := if index.val = 0 then paths ⟨3, by decide⟩ else reference

/-- Both separately retained reference scans are adopted without replacing either original endpoint cache. -/
private def referenceComparisons (index : Fin 2) : Comparison (referencePaths index) (1 : Rational) :=
  if zero : index.val = 0 then by
    rewrite [referencePaths, ite_eq_left zero]
    exact comparisons.get ⟨3, by decide⟩
  else by
    rewrite [referencePaths, ite_eq_right zero]
    exact referenceComparison

/-- The actual boundary pairs keep the original reverse order of the two reference occurrences. -/
private def pairs : List (Slot Quadrilateral.disk × Fin 2) :=
  [(.boundary ⟨3, by decide⟩, 0), (.boundary ⟨2, by decide⟩, 1)]

/-- The same actual four boundary slots partition constructively into the retained outer words. -/
private theorem partition : List.Perm (Slot.boundaryOccurrences Quadrilateral.disk)
    (forwardSlots ++ pairs.map Prod.fst) := by
  change List.Perm [_, _, _, _] [_, _, _, _]
  exact .cons _ (.cons _ (.swap _ _ []))

/-- Actual affine tables identify both retained reference occurrences with reversed boundary paths. -/
private theorem reference_opposite : ∀ pair ∈ pairs,
    referencePaths pair.2 = (Path.Filling.path paths pair.1).affine 1 (-1) 0 1 := by
  intro pair member
  cases member with
  | head => decide
  | tail _ member =>
      cases member with
      | head => decide
      | tail _ never => cases never

/-- The genuine two-face filling identifies the full independently scanned physical and reference words.

The nonconstant anisotropic frame relation is proved by `actual_frame_path`.
Both outer words keep their original comparisons and endpoint owners; the
local products and actual diagonal/incidence cancellation derive equality
of the full lifted readings rather than an endpoint-only displacement.
-/
theorem outer_turns_agree :
    Lifted.sum (by decide) (fun slot => (Path.Filling.comparison comparisons slot).traversal.turn) forwardSlots =
      Lifted.sum (by decide) (fun index => (referenceComparisons index).traversal.turn) [0, 1] :=
  Path.Filling.outer_turns_eq_of_coordinate_products (by decide) Quadrilateral.surface.incidence comparisons
    endpoints unit_parameters opposite (fun _ => false) products forwardSlots referencePaths referenceComparisons
    pairs [0, 1] rfl partition reference_opposite

/-- The same actual physical and reference paths both cross the included positive-real cut at their genuine midpoint. -/
theorem actual_cut_points : Path.value physical (1 : Rational) (1 / 2) = ⟨25 / 16, 0⟩ ∧
    Path.value reference (1 : Rational) (1 / 2) = ⟨1, 0⟩ := by constructor <;> decide

/-- Genuine whole-path coordinate signs derive the physical scan's positive cut count. -/
theorem physical_crossings : physicalComparison.traversal.crossings = 1 := by
  have reading := physicalComparison.traversal.cover.crossings_eq_of_real_sign .positive
    (fun time _ => Purelib.Data.Sign.ofCoordinate_of_pos
      ((show (0 : Rational) < 1 by decide).trans_le (physical_real_lower time)))
  change physicalComparison.traversal.cover.crossings = 1 at reading
  exact physicalComparison.traversal.crossings_eq.trans reading

/-- The separately retained reference scan has its own independently derived positive cut count. -/
theorem reference_crossings : referenceComparison.traversal.crossings = 1 := by
  have reading := referenceComparison.traversal.cover.crossings_eq_of_real_sign .positive
    (fun time _ => Purelib.Data.Sign.ofCoordinate_of_pos
      ((show (0 : Rational) < 1 by decide).trans_eq (reversed_real time).symm))
  change referenceComparison.traversal.cover.crossings = 1 at reading
  exact referenceComparison.traversal.crossings_eq.trans reading

/-- Raw original boundary programs retain their actual endpoint phases and the same factor-four scan normalization. -/
theorem boundary_raw_normalization :
    FiniteSum.Fin.sumFin (fun index =>
      (Path.Filling.path paths (.boundary index)).doubledWinding) =
      FiniteSum.Fin.sumFin (fun index =>
        Path.Winding.quarterPhase (Path.Filling.path paths (.boundary index))
          (Path.Filling.path paths (.boundary index)).stop -
        Path.Winding.quarterPhase (Path.Filling.path paths (.boundary index))
          (Path.Filling.path paths (.boundary index)).start) + 4 * Path.Filling.boundaryCrossings comparisons :=
  Path.Filling.boundary_raw_eq comparisons

/-- Original endpoint phases and the derived incidence crossing cancellation make the actual raw boundary sum zero. -/
theorem boundary_raw_zero : FiniteSum.Fin.sumFin (fun index =>
    (Path.Filling.path paths (.boundary index)).doubledWinding) = 0 := by
  have raw := boundary_raw_normalization
  rewrite [Path.Filling.boundary_phases_eq_zero Quadrilateral.surface.incidence endpoints,
    Path.Filling.boundary_crossings_eq_zero_of_coordinate_products Quadrilateral.surface.incidence
      comparisons endpoints unit_parameters opposite (fun _ => false) products] at raw
  exact raw

section

open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction.Cast (natCast_eq_fromInt)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- The genuine base curve retains the same endpoint points and the varying reference velocity. -/
private def baseCurve : RationalCurve :=
  ⟨⟨[⟨0, 1 / 2⟩, ⟨1, -1 / 2⟩, 0]⟩, ⟨[1]⟩⟩

/-- The original base-curve derivative tables are computed once outside all point and frame readers. -/
private def baseDifferential := RationalCurve.Differential.ofCurve baseCurve

/-- The original tangent curve is materialized once from those same retained derivative tables. -/
private def baseTangent := baseDifferential.tangentCurve

/-- The actual constant denominator is one at every original base parameter. -/
private theorem base_denominator (time : Rational) : baseCurve.denominatorAt time = 1 := by
  change (0 : Canonical) * Cast.Path.ofCoordinate time + 1 = 1
  rewrite [Basic.zero_mul, Basic.zero_add]
  rfl

/-- The original base curve is defined throughout its actual parameter interval. -/
private theorem base_defined (time : Rational) : baseCurve.denominatorAt time ≠ 0 := by
  rewrite [base_denominator]
  decide

/-- Both retained derivative tables read the actual formal derivative of the supplied quadratic base curve. -/
private theorem base_derivative_tables : baseDifferential.numeratorDerivative = ⟨[⟨0, 1⟩, ⟨1, -1 / 2⟩]⟩ ∧
    baseDifferential.denominatorDerivative = 0 := by
  constructor <;> decide

/-- The genuine base position has the original quadratic ordinate and unchanged abscissa. -/
private theorem base_position (time : Rational) : baseCurve.point time = ⟨time, (time ^ 2 - time) / 2⟩ := by
  have original := baseCurve.numeratorAt_eq_point_mul_denominatorAt time (base_defined time)
  rewrite [base_denominator, Basic.mul_one] at original
  rewrite [← original]
  change (((0 : Canonical) * Cast.Path.ofCoordinate time + ⟨0, 1 / 2⟩) *
      Cast.Path.ofCoordinate time + ⟨1, -1 / 2⟩) * Cast.Path.ofCoordinate time + 0 = _
  rewrite [show (-1 : Rational) / 2 = -(1 / 2) by decide]
  have half : (time ^ 2 - time) / 2 = (time ^ 2 - time) * (1 / 2) := rfl
  rewrite [half]
  apply Basic.ext <;>
    simp only [Basic.mul_re, Basic.mul_im, Basic.add_re, Basic.add_im,
      Cast.ofCoordinate_re, Cast.ofCoordinate_im, Basic.zero_re, Basic.zero_im] <;>
    ring1

/-- The supplied original differential has the genuine reference velocity at every original parameter. -/
private theorem base_velocity (time : Rational) : baseDifferential.tangent time = ⟨1, time - 1 / 2⟩ := by
  have original := baseDifferential.tangent_mul_denominator time (base_defined time)
  rewrite [base_denominator, Basic.mul_one, base_derivative_tables.1,
    base_derivative_tables.2, Purelib.Polynomial.Dense.Basic.DensePolynomial.eval_zero,
    Basic.mul_zero] at original
  have subtract : (⟨[⟨0, 1⟩, ⟨1, -1 / 2⟩]⟩ : Purelib.Polynomial.Dense.Basic.DensePolynomial Canonical).eval
      (Cast.Path.ofCoordinate time) - 0 =
      (⟨[⟨0, 1⟩, ⟨1, -1 / 2⟩]⟩ : Purelib.Polynomial.Dense.Basic.DensePolynomial Canonical).eval
        (Cast.Path.ofCoordinate time) := by
    apply Basic.ext <;> simp only [Basic.sub_re, Basic.sub_im,
      Basic.zero_re, Basic.zero_im] <;> ring1
  exact (original.trans subtract).trans (by
    change ((0 : Canonical) * Cast.Path.ofCoordinate time + ⟨0, 1⟩) *
      Cast.Path.ofCoordinate time + ⟨1, -1 / 2⟩ = _
    rewrite [show (-1 : Rational) / 2 = -(1 / 2) by decide]
    apply Basic.ext <;>
      simp only [Basic.mul_re, Basic.mul_im, Basic.add_re, Basic.add_im,
        Cast.ofCoordinate_re, Cast.ofCoordinate_im, Basic.zero_re, Basic.zero_im] <;>
      ring1)

/-- The same materialized original tangent curve reads the actual cached velocity and has no poles. -/
private theorem base_tangent_readback (time : Rational) : baseTangent.point time = ⟨1, time - 1 / 2⟩ ∧
    baseTangent.denominatorAt time ≠ 0 :=
  ⟨(baseDifferential.tangentCurve_point time).trans (base_velocity time),
    baseDifferential.tangentCurve_defined time (base_defined time)⟩

/-- The independently scanned original reference path reads the genuine cached velocity on its full parameter interval.

This is a pointwise geometric readback of the same original edge and tangent
curve. It does not identify their different polynomial representations or
replace the independently retained original comparison.
-/
theorem reference_velocity (time : Rational) : Path.value reference 1 time =
    (⟨(baseTangent.point time).re, (baseTangent.point time).im⟩ : Pair Rational 1) := by
  have imaginary : reference.imagPart.eval time = time - 1 / 2 := by
    change ((Segment.segment coordinatePolynomial referenceFinish referenceStart).affine 1 (-1) 0 1).imagPart.eval
      time = _
    rewrite [PolynomialEdge.affine_imaginary, Segment.coordinate_imaginary]
    change (1 / 2 : Rational) + (1 + -1 * time) * (-1 / 2 - 1 / 2) = time - 1 / 2
    rewrite [show (-1 : Rational) / 2 = -(1 / 2) by decide]
    have scalar (original half : Rational) :
        half + (1 + -1 * original) * (-half - half) = original * (2 * half) - half := by ring1
    exact (scalar time (1 / 2)).trans (by
      rewrite [show (2 : Rational) * (1 / 2) = 1 by decide]
      ring1)
  rewrite [(base_tangent_readback time).1]
  apply Pair.ext
  · exact reversed_real time
  · exact imaginary

/-- The genuine quadratic base curve meets exactly the original retained endpoint metric points. -/
theorem base_endpoints : baseCurve.point 0 = (⟨0, 0⟩ : Canonical) ∧
    baseCurve.point 1 = (⟨1, 0⟩ : Canonical) := by
  constructor <;> decide

/-- The actual retained coordinate-frame matrix is read at the genuine quadratic base point. -/
private theorem frame_matrix_at_base (time : Rational)
    (data : Field.Differential metric (⟨(baseCurve.point time).re, (baseCurve.point time).im⟩ : Point Rational)
      (admitted _))
    (frame : Gram.Frame data.form (factor.parameterMap data) (⟨1, 0⟩ : Point Rational)) :
    frame.map.matrix = ⟨(1 + time ^ 2) ^ 2, 0, 0, 1 + time ^ 2⟩ := by
  have first := congrArg (fun form : Gram Rational => form.matrix.a)
    (data.form_eq.trans (metric_form (⟨(baseCurve.point time).re, (baseCurve.point time).im⟩ : Point Rational)))
  have mixed := congrArg (fun form : Gram Rational => form.matrix.b)
    (data.form_eq.trans (metric_form (⟨(baseCurve.point time).re, (baseCurve.point time).im⟩ : Point Rational)))
  change data.form.matrix.a = (1 + (baseCurve.point time).re ^ 2) ^ 2 at first
  change data.form.matrix.b = 0 at mixed
  have abscissa : (baseCurve.point time).re = time := congrArg Basic.re (base_position time)
  have firstReading := first.trans (congrArg (fun x : Rational => (1 + x ^ 2) ^ 2) abscissa)
  have last : (factor.parameterMap data).factor = 1 + time ^ 2 :=
    (density_value _).trans (congrArg (fun x : Rational => 1 + x ^ 2) abscissa)
  rewrite [factor.frame_matrix data frame, firstReading, mixed, last]
  rfl

/-- The actual frame action uses the velocity of the same retained base curve at its genuine metric point.

The original metric differential and frame remain supplied caches. The base
curve's original formal differential supplies the velocity; the actual
quartic/cubic cleared path remains the independently scanned physical owner.
-/
theorem actual_velocity_frame (time : Rational)
    (data : Field.Differential metric (⟨(baseCurve.point time).re, (baseCurve.point time).im⟩ : Point Rational)
      (admitted _))
    (frame : Gram.Frame data.form (factor.parameterMap data) (⟨1, 0⟩ : Point Rational)) :
    Point.Vector.transform frame.map.matrix
      (⟨(baseTangent.point time).re, (baseTangent.point time).im⟩ : Point Rational) =
        ⟨physical.realPart.eval time, physical.imagPart.eval time⟩ := by
  rewrite [(base_tangent_readback time).1, frame_matrix_at_base time data frame,
    (physical_value time).1, (physical_value time).2]
  apply Point.ext <;> dsimp only [Point.Vector.transform] <;> ring1

/-- The retained scalar four has exact square sixteen under the original rational cast. -/
private theorem square_four : (4 : Rational) ^ 2 = 16 := by
  change (((4 : Nat) : Rational) ^ 2) = ((16 : Nat) : Rational)
  rewrite [natCast_eq_fromInt 4, natCast_eq_fromInt 16]
  decide

/-- The original finite coefficient budgets add to the retained rational twenty. -/
private theorem sixteen_add_four : (16 : Rational) + 4 = 20 := by
  change ((16 : Nat) : Rational) + ((4 : Nat) : Rational) = ((20 : Nat) : Rational)
  rewrite [natCast_eq_fromInt 16, natCast_eq_fromInt 4,
    natCast_eq_fromInt 20]
  decide

/-- Actual nonconstant coordinate factors have coefficient and determinant-square bounds on the unit interval. -/
private theorem frame_square_bounds (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    ((1 + time ^ 2) ^ 2) ^ 2 + (1 + time ^ 2) ^ 2 ≤ (20 : Rational) ∧
      (1 : Rational) ≤ ((1 + time ^ 2) ^ 2 * (1 + time ^ 2)) ^ 2 := by
  have timeUpper : time ^ 2 ≤ (1 : Rational) :=
    (Arithmetic.pow_le_pow_direct inside.1 inside.2 2).trans_eq (by decide)
  have baseLower : (1 : Rational) ≤ 1 + time ^ 2 :=
    (show (1 : Rational) = 1 + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct (by decide : (1 : Rational) ≤ 1) (Arithmetic.sq_nonneg_direct time))
  have baseUpper : 1 + time ^ 2 ≤ (2 : Rational) :=
    (Arithmetic.add_le_add_direct (by decide : (1 : Rational) ≤ 1) timeUpper).trans_eq (by decide)
  have baseNonnegative := (show (0 : Rational) ≤ 1 by decide).trans baseLower
  have firstUpper : (1 + time ^ 2) ^ 2 ≤ (4 : Rational) :=
    (Arithmetic.pow_le_pow_direct baseNonnegative baseUpper 2).trans_eq (by decide)
  have squareUpper : ((1 + time ^ 2) ^ 2) ^ 2 ≤ (16 : Rational) :=
    (Arithmetic.pow_le_pow_direct (Arithmetic.sq_nonneg_direct _) firstUpper 2).trans_eq square_four
  have firstLower : (1 : Rational) ≤ (1 + time ^ 2) ^ 2 :=
    (show (1 : Rational) = 1 ^ 2 by decide).trans_le
      (Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) baseLower 2)
  have determinantLower : (1 : Rational) ≤ (1 + time ^ 2) ^ 2 * (1 + time ^ 2) :=
    (show (1 : Rational) = 1 * 1 by decide).trans_le
      (Arithmetic.mul_le_mul_direct firstLower baseLower (by decide : (0 : Rational) ≤ 1)
        (Arithmetic.sq_nonneg_direct _))
  constructor
  · exact (Arithmetic.add_le_add_direct squareUpper firstUpper).trans_eq
      sixteen_add_four
  · exact (show (1 : Rational) = 1 ^ 2 by decide).trans_le
      (Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) determinantLower 2)

/-- The actual cached tangent has a whole-parameter squared floor before any frame action. -/
private theorem base_velocity_lower (time : Rational) :
    (1 : Rational) ≤ (baseTangent.point time).re ^ 2 + (baseTangent.point time).im ^ 2 := by
  have reading := congrArg (fun value : Canonical => value.re ^ 2 + value.im ^ 2) (base_tangent_readback time).1
  exact (show (1 : Rational) = 1 ^ 2 by decide).trans_le
    ((le_add_of_nonneg_right (Arithmetic.sq_nonneg_direct (time - 1 / 2))).trans_eq reading.symm)

/-- Whole-unit bounds on the actual retained frame give a genuine squared floor for its transformed velocity.

The determinant and four coefficient bounds concern the same original
frame map. The original matrix lower-bound law consumes those bounds and
the genuine velocity cache, so nonvanishing is quantitatively uniform.
-/
theorem actual_velocity_floor (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1)
    (data : Field.Differential metric (⟨(baseCurve.point time).re, (baseCurve.point time).im⟩ : Point Rational)
      (admitted _))
    (frame : Gram.Frame data.form (factor.parameterMap data) (⟨1, 0⟩ : Point Rational)) :
    1 / 20 ≤
      (Point.Vector.transform frame.map.matrix
        (⟨(baseTangent.point time).re, (baseTangent.point time).im⟩ : Point Rational)).x ^ 2 +
      (Point.Vector.transform frame.map.matrix
        (⟨(baseTangent.point time).re, (baseTangent.point time).im⟩ : Point Rational)).y ^ 2 := by
  have bounds := frame_square_bounds time inside
  have coefficientReading : frame.map.matrix.a ^ 2 + frame.map.matrix.b ^ 2 +
      frame.map.matrix.c ^ 2 + frame.map.matrix.d ^ 2 = ((1 + time ^ 2) ^ 2) ^ 2 + (1 + time ^ 2) ^ 2 := by
    have original := congrArg (fun matrix : Matrix2 Rational =>
      matrix.a ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + matrix.d ^ 2) (frame_matrix_at_base time data frame)
    have scalar (first last : Rational) : first ^ 2 + 0 ^ 2 + 0 ^ 2 + last ^ 2 = first ^ 2 + last ^ 2 := by
      ring1
    exact original.trans (scalar _ _)
  have determinantReading : frame.map.matrix.determinant ^ 2 =
      ((1 + time ^ 2) ^ 2 * (1 + time ^ 2)) ^ 2 := by
    have original := congrArg (fun matrix : Matrix2 Rational => matrix.determinant ^ 2)
      (frame_matrix_at_base time data frame)
    have scalar (first last : Rational) : (⟨first, 0, 0, last⟩ : Matrix2 Rational).determinant ^ 2 =
        (first * last) ^ 2 := by
      dsimp only [Matrix2.determinant]
      ring1
    exact original.trans (scalar _ _)
  exact Point.Vector.transform_normSq_lower frame.map.matrix
    (⟨(baseTangent.point time).re, (baseTangent.point time).im⟩ : Point Rational)
    1 1 20 (by decide) (base_velocity_lower time) (bounds.2.trans_eq determinantReading.symm)
      (by decide) (coefficientReading.trans_le bounds.1)

end

namespace Moving

open TestPurelib.Geometry
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Data.Rat.Bounds
open Purelib.Data.Rat.Fraction.Field (div_eq_mul_inv_direct)
open Purelib.Data.Rat.Fraction.Cast (natCast_eq_fromInt)

/-- The actual moving-axis frame image over the same original metric and base tangent. -/
private def image (scale time : Rational) : Point Rational :=
  ⟨(1 + time ^ 2) ^ 2 - (scale * time) * (1 / 2 - time),
    -(1 + time ^ 2) * (1 / 2 - (1 - scale) * time)⟩

/-- The same supplied original frame with its genuinely varying axis reads the displayed two-parameter image. -/
private theorem frame_image (scale time : Rational)
    (data : Field.Differential metric (⟨time, (time ^ 2 - time) / 2⟩ : Point Rational) (admitted _))
    (frame : Gram.Frame data.form (factor.parameterMap data) (⟨1, scale * time⟩ : Point Rational)) :
    Point.Vector.transform frame.map.matrix
      (⟨(baseTangent.point time).re, (baseTangent.point time).im⟩ : Point Rational) = image scale time := by
  have first := congrArg (fun form : Gram Rational => form.matrix.a)
    (data.form_eq.trans (metric_form _))
  have mixed := congrArg (fun form : Gram Rational => form.matrix.b)
    (data.form_eq.trans (metric_form _))
  have mixedOther := congrArg (fun form : Gram Rational => form.matrix.c)
    (data.form_eq.trans (metric_form _))
  have last := congrArg (fun form : Gram Rational => form.matrix.d)
    (data.form_eq.trans (metric_form _))
  change data.form.matrix.a = (1 + time ^ 2) ^ 2 at first
  change data.form.matrix.b = 0 at mixed
  change data.form.matrix.c = 0 at mixedOther
  change data.form.matrix.d = 1 at last
  have densityReading : (factor.parameterMap data).factor = 1 + time ^ 2 := density_value _
  rewrite [frame.map_eq]
  dsimp only [Gram.Frame.coordinateMatrix, Point.Vector.transform]
  rewrite [first, mixed, mixedOther, last, densityReading, (base_tangent_readback time).1]
  apply Point.ext <;> dsimp only [image] <;> ring1

/-- Exact scalar endpoint bounds use the original rational integer-cast readback. -/
private theorem numerical_bounds :
    (1 / 8 : Rational) * (1 / 8) = 1 / 64 ∧ 1 + (1 / 64 : Rational) = 65 / 64 ∧
      (0 : Rational) ≤ 65 / 64 ∧ (65 / 64 : Rational) * (65 / 64) ≤ 9 / 8 ∧
      (65 / 64 : Rational) * (1 / 2) ≤ 5 / 8 := by
  change (((1 : Nat) : Rational) / ((8 : Nat) : Rational)) *
      (((1 : Nat) : Rational) / ((8 : Nat) : Rational)) =
        ((1 : Nat) : Rational) / ((64 : Nat) : Rational) ∧
    ((1 : Nat) : Rational) + (((1 : Nat) : Rational) / ((64 : Nat) : Rational)) =
      ((65 : Nat) : Rational) / ((64 : Nat) : Rational) ∧
    ((0 : Nat) : Rational) ≤ ((65 : Nat) : Rational) / ((64 : Nat) : Rational) ∧
    (((65 : Nat) : Rational) / ((64 : Nat) : Rational)) *
      (((65 : Nat) : Rational) / ((64 : Nat) : Rational)) ≤
        ((9 : Nat) : Rational) / ((8 : Nat) : Rational) ∧
    (((65 : Nat) : Rational) / ((64 : Nat) : Rational)) *
      (((1 : Nat) : Rational) / ((2 : Nat) : Rational)) ≤
        ((5 : Nat) : Rational) / ((8 : Nat) : Rational)
  rewrite [natCast_eq_fromInt 0, natCast_eq_fromInt 1, natCast_eq_fromInt 2,
    natCast_eq_fromInt 5, natCast_eq_fromInt 8, natCast_eq_fromInt 9,
    natCast_eq_fromInt 64, natCast_eq_fromInt 65]
  decide

/-- True parameter bounds keep every actual rotating-frame image in a small rational rectangle. -/
private theorem image_bounds (scale time : Rational) (scaleInside : 0 ≤ scale ∧ scale ≤ 1)
    (timeInside : 0 ≤ time ∧ time ≤ 1 / 8) :
    7 / 8 ≤ (image scale time).x ∧ (image scale time).x ≤ 9 / 8 ∧
      -(5 / 8) ≤ (image scale time).y ∧ (image scale time).y ≤ -(3 / 8) := by
  have timeSquare := Arithmetic.mul_le_mul_direct timeInside.2 timeInside.2
    timeInside.1 (by decide : (0 : Rational) ≤ 1 / 8)
  have squareUpper : time ^ 2 ≤ 1 / 64 :=
    (show time ^ 2 = time * time by ring1).trans_le (timeSquare.trans_eq numerical_bounds.1)
  have qLower : (1 : Rational) ≤ 1 + time ^ 2 :=
    (show (1 : Rational) = 1 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) (Arithmetic.sq_nonneg_direct time))
  have qUpper : 1 + time ^ 2 ≤ 65 / 64 :=
    (Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) squareUpper).trans_eq numerical_bounds.2.1
  have qNonnegative : 0 ≤ 1 + time ^ 2 := (by decide : (0 : Rational) ≤ 1).trans qLower
  have qSquareLower := Arithmetic.mul_le_mul_direct qLower qLower (by decide) qNonnegative
  have qSquareUpper := Arithmetic.mul_le_mul_direct qUpper qUpper qNonnegative numerical_bounds.2.2.1
  have qSquaredLower : (1 : Rational) ≤ (1 + time ^ 2) ^ 2 :=
    (show (1 : Rational) = 1 * 1 by decide).trans_le (qSquareLower.trans_eq (by ring1))
  have qSquaredUpper : (1 + time ^ 2) ^ 2 ≤ 9 / 8 :=
    (show (1 + time ^ 2) ^ 2 = (1 + time ^ 2) * (1 + time ^ 2) by ring1).trans_le
      (qSquareUpper.trans numerical_bounds.2.2.2.1)
  have scaledNonnegative := Arithmetic.mul_nonneg_direct scaleInside.1 timeInside.1
  have scaledUpper : scale * time ≤ 1 / 8 :=
    (Arithmetic.mul_le_mul_direct scaleInside.2 timeInside.2 timeInside.1 (by decide)).trans_eq (by ring1)
  have halfGapNonnegative : 0 ≤ 1 / 2 - time := Arithmetic.sub_nonneg_direct
    (timeInside.2.trans (by decide))
  have halfGapUpper : 1 / 2 - time ≤ 1 / 2 :=
    (Arithmetic.sub_le_sub_left_direct timeInside.1 (1 / 2)).trans_eq (by ring1)
  have correctionNonnegative := Arithmetic.mul_nonneg_direct scaledNonnegative halfGapNonnegative
  have correctionUpper : (scale * time) * (1 / 2 - time) ≤ 1 / 16 :=
    (Arithmetic.mul_le_mul_direct scaledUpper halfGapUpper halfGapNonnegative (by decide)).trans_eq (by decide)
  have otherNonnegative : 0 ≤ 1 - scale := Arithmetic.sub_nonneg_direct scaleInside.2
  have otherUpper : 1 - scale ≤ 1 :=
    (Arithmetic.sub_le_sub_left_direct scaleInside.1 1).trans_eq (by ring1)
  have widthNonnegative := Arithmetic.mul_nonneg_direct otherNonnegative timeInside.1
  have widthUpper : (1 - scale) * time ≤ 1 / 8 :=
    (Arithmetic.mul_le_mul_direct otherUpper timeInside.2 timeInside.1 (by decide)).trans_eq (by ring1)
  have verticalLower : 3 / 8 ≤ 1 / 2 - (1 - scale) * time :=
    (show (3 / 8 : Rational) = 1 / 2 - 1 / 8 by decide).trans_le
      (Arithmetic.sub_le_sub_left_direct widthUpper (1 / 2))
  have verticalUpper : 1 / 2 - (1 - scale) * time ≤ 1 / 2 :=
    (Arithmetic.sub_le_sub_left_direct widthNonnegative (1 / 2)).trans_eq (by ring1)
  have verticalNonnegative : 0 ≤ 1 / 2 - (1 - scale) * time :=
    (by decide : (0 : Rational) ≤ 3 / 8).trans verticalLower
  have verticalProductLower := Arithmetic.mul_le_mul_direct qLower verticalLower
    (by decide) qNonnegative
  have verticalProductUpper := Arithmetic.mul_le_mul_direct qUpper verticalUpper
    verticalNonnegative numerical_bounds.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 7 / 8 ≤ (1 + time ^ 2) ^ 2 - (scale * time) * (1 / 2 - time)
    exact (by decide : (7 / 8 : Rational) ≤ 1 - 1 / 16).trans
      (Arithmetic.sub_le_sub_direct qSquaredLower correctionUpper)
  · change (1 + time ^ 2) ^ 2 - (scale * time) * (1 / 2 - time) ≤ 9 / 8
    exact (Arithmetic.sub_le_sub_direct qSquaredUpper correctionNonnegative).trans_eq (by ring1)
  · change -(5 / 8) ≤ -(1 + time ^ 2) * (1 / 2 - (1 - scale) * time)
    have bound : (1 + time ^ 2) * (1 / 2 - (1 - scale) * time) ≤ 5 / 8 :=
      verticalProductUpper.trans numerical_bounds.2.2.2.2
    exact (Arithmetic.neg_le_neg_direct bound).trans_eq (by ring1)
  · change -(1 + time ^ 2) * (1 / 2 - (1 - scale) * time) ≤ -(3 / 8)
    have bound : (3 / 8 : Rational) ≤ (1 + time ^ 2) * (1 / 2 - (1 - scale) * time) :=
      (show (3 / 8 : Rational) = 1 * (3 / 8) by decide).trans_le verticalProductLower
    exact (show -(1 + time ^ 2) * (1 / 2 - (1 - scale) * time) =
      -((1 + time ^ 2) * (1 / 2 - (1 - scale) * time)) by ring1).trans_le
      (Arithmetic.neg_le_neg_direct bound)

/-- The same genuine image is within a strict quarter-floor neighborhood of the actual initial frame vector. -/
private theorem image_near (scale time : Rational) (scaleInside : 0 ≤ scale ∧ scale ≤ 1)
    (timeInside : 0 ≤ time ∧ time ≤ 1 / 8) :
    ((image scale time).x - 1) ^ 2 + ((image scale time).y - -(1 / 2)) ^ 2 < (1 : Rational) / 4 := by
  have box := image_bounds scale time scaleInside timeInside
  have realLower : -(1 / 8 : Rational) ≤ (image scale time).x - 1 :=
    (show -(1 / 8 : Rational) = 7 / 8 - 1 by decide).trans_le
      (Arithmetic.sub_le_sub_right_direct box.1 1)
  have realUpper : (image scale time).x - 1 ≤ 1 / 8 :=
    (Arithmetic.sub_le_sub_right_direct box.2.1 1).trans_eq (by decide)
  have imaginaryLower : -(1 / 8 : Rational) ≤ (image scale time).y - -(1 / 2) :=
    (show -(1 / 8 : Rational) = -(5 / 8) - -(1 / 2) by decide).trans_le
      (Arithmetic.sub_le_sub_right_direct box.2.2.1 (-(1 / 2)))
  have imaginaryUpper : (image scale time).y - -(1 / 2) ≤ 1 / 8 :=
    (Arithmetic.sub_le_sub_right_direct box.2.2.2 (-(1 / 2))).trans_eq (by decide)
  exact (Arithmetic.add_le_add_direct (Square.square_le_of_two_sided realLower realUpper)
    (Square.square_le_of_two_sided imaginaryLower imaginaryUpper)).trans_lt (by decide)

/-- Original dense polynomial operations realize the actual two-parameter frame image along supplied polynomial data. -/
private def edge (scale time : CoordinatePolynomial) : PolynomialEdge :=
  let q := DensePolynomial.constant 1 + time * time
  let axis := scale * time
  let halfGap := DensePolynomial.constant (1 / 2) - time
  let verticalGap := DensePolynomial.constant (1 / 2) - (DensePolynomial.constant 1 - scale) * time
  ⟨q * q - axis * halfGap, DensePolynomial.scale (-1) (q * verticalGap), 0, 1⟩

/-- Both retained original coordinate tables read the same actual moving-frame image. -/
private theorem edge_value (scale time : CoordinatePolynomial) (parameter : Rational) :
    (edge scale time).realPart.eval parameter = (image (scale.eval parameter) (time.eval parameter)).x ∧
    (edge scale time).imagPart.eval parameter = (image (scale.eval parameter) (time.eval parameter)).y := by
  dsimp only [edge]
  rewrite [DensePolynomial.eval_sub, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
    DensePolynomial.eval_add, DensePolynomial.eval_constant, DensePolynomial.eval_mul,
    DensePolynomial.eval_mul, DensePolynomial.eval_sub, DensePolynomial.eval_constant,
    DensePolynomial.eval_scale, DensePolynomial.eval_mul, DensePolynomial.eval_add,
    DensePolynomial.eval_constant, DensePolynomial.eval_mul, DensePolynomial.eval_sub,
    DensePolynomial.eval_constant, DensePolynomial.eval_mul, DensePolynomial.eval_sub,
    DensePolynomial.eval_constant]
  constructor <;> dsimp only [image] <;> ring1

/-- The original unit polynomial is retained once for all moving-frame parameter sides. -/
private def unit : CoordinatePolynomial := ⟨[1, 0]⟩

/-- The actual small physical parameter reuses the retained original unit polynomial. -/
private def small : CoordinatePolynomial := DensePolynomial.scale (1 / 8) unit

/-- The retained unit polynomial has its actual parameter as value. -/
private theorem unit_value (time : Rational) : unit.eval time = time := by
  change ((0 : Rational) * time + 1) * time + 0 = time
  ring1

/-- The original side realization keeps its same coordinate tables and actual whole-interval parameter witnesses. -/
private abbrev Realized (original : PolynomialEdge) : Prop := ∀ time, 0 ≤ time ∧ time ≤ 1 →
  ∃ scale parameter, (0 ≤ scale ∧ scale ≤ 1) ∧ (0 ≤ parameter ∧ parameter ≤ 1 / 8) ∧
    Path.value original (1 : Rational) time =
      ⟨(image scale parameter).x, (image scale parameter).y⟩

/-- Actual parameter bounds realize the original polynomial image edge without altering its coefficient owner. -/
private theorem edge_realized (scale time : CoordinatePolynomial)
    (bounds : ∀ parameter, 0 ≤ parameter ∧ parameter ≤ 1 →
      (0 ≤ scale.eval parameter ∧ scale.eval parameter ≤ 1) ∧
        (0 ≤ time.eval parameter ∧ time.eval parameter ≤ 1 / 8)) : Realized (edge scale time) := by
  intro parameter inside
  have actual := bounds parameter inside
  refine ⟨scale.eval parameter, time.eval parameter, actual.1, actual.2, ?_⟩
  apply Pair.ext
  · exact (edge_value scale time parameter).1
  · exact (edge_value scale time parameter).2

/-- The genuine unit-parameter reversal preserves the same image range with its actual transformed parameters. -/
private theorem reverse_realized (original : PolynomialEdge) (realized : Realized original) :
    Realized (original.affine 1 (-1) 0 1) := by
  intro time inside
  have reversedLower : 0 ≤ 1 - time := Arithmetic.sub_nonneg_direct inside.2
  have reversedUpper : 1 - time ≤ 1 :=
    (Arithmetic.sub_le_sub_left_direct inside.1 1).trans_eq (by ring1)
  obtain ⟨scale, parameter, scaleInside, parameterInside, point⟩ :=
    realized (1 - time) ⟨reversedLower, reversedUpper⟩
  refine ⟨scale, parameter, scaleInside, parameterInside, ?_⟩
  apply Pair.ext
  · change (original.affine 1 (-1) 0 1).realPart.eval time = _
    rewrite [PolynomialEdge.affine_real, show (1 : Rational) + -1 * time = 1 - time by ring1]
    exact congrArg Pair.re point
  · change (original.affine 1 (-1) 0 1).imagPart.eval time = _
    rewrite [PolynomialEdge.affine_imaginary, show (1 : Rational) + -1 * time = 1 - time by ring1]
    exact congrArg Pair.im point

/-- The source frame side retains the genuine cached physical parameter polynomial. -/
private def source := edge (DensePolynomial.constant 0) small

/-- The target frame side has an actual varying original axis along the same physical base curve. -/
private def target := edge (DensePolynomial.constant 1) small

/-- The terminal connector retains the true nonconstant original frame-axis interpolation. -/
private def terminal := edge unit (DensePolynomial.constant (1 / 8))

/-- The original inner diagonal simultaneously varies both actual frame parameters. -/
private def diagonal := edge unit small

/-- The initial side is stationary because the actual axis variation vanishes at the original base endpoint. -/
private def initial := edge (DensePolynomial.constant 1) (DensePolynomial.constant 0)

/-- The same original unit parameter gives the genuine small physical range. -/
private theorem small_bounds (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    0 ≤ small.eval time ∧ small.eval time ≤ 1 / 8 := by
  rewrite [small, DensePolynomial.eval_scale, unit_value]
  exact ⟨Arithmetic.mul_nonneg_direct (by decide) inside.1,
    (Arithmetic.mul_le_mul_of_nonneg_left_direct inside.2 (by decide)).trans_eq (by ring1)⟩

/-- The actual source side is realized throughout its retained original interval. -/
private theorem source_realized : Realized source := edge_realized _ _ (by
  intro time inside
  rewrite [DensePolynomial.eval_constant]
  exact ⟨⟨Basic.le_refl _, by decide⟩, small_bounds time inside⟩)

/-- The actual target side has the same physical range and its own retained original frame-axis owner. -/
private theorem target_realized : Realized target := edge_realized _ _ (by
  intro time inside
  rewrite [DensePolynomial.eval_constant]
  exact ⟨⟨by decide, Basic.le_refl _⟩, small_bounds time inside⟩)

/-- The genuine terminal interpolation remains in the same actual two-parameter frame image. -/
private theorem terminal_realized : Realized terminal := edge_realized _ _ (by
  intro time inside
  rewrite [unit_value, DensePolynomial.eval_constant]
  exact ⟨inside, ⟨by decide, Basic.le_refl _⟩⟩)

/-- The original diagonal is realized with both actual parameters varying together. -/
private theorem diagonal_realized : Realized diagonal := edge_realized _ _ (by
  intro time inside
  rewrite [unit_value]
  exact ⟨inside, small_bounds time inside⟩)

/-- The retained initial side has its true stationary image throughout the original interval. -/
private theorem initial_realized : Realized initial := edge_realized _ _ (by
  intro time _
  rewrite [DensePolynomial.eval_constant, DensePolynomial.eval_constant]
  exact ⟨⟨by decide, Basic.le_refl _⟩, ⟨Basic.le_refl _, by decide⟩⟩)

/-- Six actual original occurrences retain both frame sides, both endpoint connectors and opposite inner diagonals. -/
private def paths : Path.Filling.Paths Quadrilateral.disk :=
  let backwardDiagonal := diagonal.affine 1 (-1) 0 1
  .cons source (.cons terminal (.cons (target.affine 1 (-1) 0 1)
    (.cons initial (.cons backwardDiagonal (.cons (backwardDiagonal.affine 1 (-1) 0 1) .nil)))))

/-- Every same retained slot has a genuine original frame-image realization, including both reversed occurrences. -/
private theorem realized (index : Fin 6) : Realized (paths index) := by
  refine Fin.cases source_realized ?_ index
  intro index
  refine Fin.cases terminal_realized ?_ index
  intro index
  refine Fin.cases (reverse_realized target target_realized) ?_ index
  intro index
  refine Fin.cases initial_realized ?_ index
  intro index
  refine Fin.cases (reverse_realized diagonal diagonal_realized) ?_ index
  intro index
  refine Fin.cases (reverse_realized _ (reverse_realized diagonal diagonal_realized)) ?_ index
  intro empty
  exact Fin.elim0 empty

/-- The actual image rectangle supplies a genuine squared floor for every same retained original edge. -/
private def clearance (original : PolynomialEdge) (realized : Realized original) :
    PairClearance original.realPart original.imagPart ⟨0, 1, by decide⟩ where
  bound := 1 / 4
  positive := by decide
  lower := by
    intro time inside
    obtain ⟨scale, parameter, scaleInside, parameterInside, point⟩ := realized time inside
    have bounds := image_bounds scale parameter scaleInside parameterInside
    have realReading := congrArg Pair.re point
    have lower : (1 / 2 : Rational) ≤ original.realPart.eval time :=
      (by decide : (1 / 2 : Rational) ≤ 7 / 8).trans (bounds.1.trans_eq realReading.symm)
    have square := Arithmetic.mul_le_mul_direct lower lower (by decide)
      ((by decide : (0 : Rational) ≤ 1 / 2).trans lower)
    exact (show (1 / 4 : Rational) = (1 / 2) * (1 / 2) by decide).trans_le
      ((square.trans_eq (by ring1)).trans
        (le_add_of_nonneg_right (Arithmetic.sq_nonneg_direct _)))

/-- All six independently constructed original scans consume the same stored edge occurrences and true clearances. -/
private def comparisons : Path.Filling.Comparisons paths (1 : Rational) :=
  .cons (Comparison.scan (paths ⟨0, by decide⟩) (by decide) (by decide) (clearance _ (realized 0)))
    (.cons (Comparison.scan (paths ⟨1, by decide⟩) (by decide) (by decide) (clearance _ (realized 1)))
      (.cons (Comparison.scan (paths ⟨2, by decide⟩) (by decide) (by decide) (clearance _ (realized 2)))
        (.cons (Comparison.scan (paths ⟨3, by decide⟩) (by decide) (by decide) (clearance _ (realized 3)))
          (.cons (Comparison.scan (paths ⟨4, by decide⟩) (by decide) (by decide) (clearance _ (realized 4)))
            (.cons (Comparison.scan (paths ⟨5, by decide⟩) (by decide) (by decide)
              (clearance _ (realized 5))) .nil)))))

/-- Actual unit endpoints are retained by all original coefficient-bank and reverse-substitution operations. -/
private theorem unit_parameters : Path.Filling.UnitParameters paths := by
  intro slot
  have all : ∀ index : Fin 6, (paths index).start = 0 ∧ (paths index).stop = 1 := by decide
  exact all slot.code

/-- The actual original vertex values retain the source/target orientations and both endpoint connectors. -/
private def vertices (index : Fin 4) : Pair Rational 1 :=
  let point := if index.val = 0 then image 1 (1 / 8) else if index.val = 2 then image 0 (1 / 8) else image 0 0
  ⟨point.x, point.y⟩

/-- Every actual original edge endpoint meets the same original topology vertex. -/
private theorem endpoints : Path.Filling.Endpoints paths vertices := by
  intro slot
  have all : ∀ index : Fin 6,
      Path.value (Path.Filling.path paths (Slot.ofCode Quadrilateral.disk index)) (1 : Rational)
        (Path.Filling.path paths (Slot.ofCode Quadrilateral.disk index)).start =
          vertices (Slot.ofCode Quadrilateral.disk index).edge.start ∧
      Path.value (Path.Filling.path paths (Slot.ofCode Quadrilateral.disk index)) (1 : Rational)
        (Path.Filling.path paths (Slot.ofCode Quadrilateral.disk index)).stop =
          vertices (Slot.ofCode Quadrilateral.disk index).edge.finish := by decide
  have actual := all slot.code
  rewrite [Slot.ofCode_code] at actual
  exact actual

/-- The original two inner occurrences retain genuine reverse polynomial geometry. -/
private theorem opposite : Path.Filling.Opposite paths := by decide

/-- The original actual initial image is retained as both face-center caches. -/
private def centers : VectorData (Point Rational) 2 := .cons (image 0 0) (.cons (image 0 0) .nil)

/-- Genuine center floors and true whole-edge image displacements derive every original face's coordinate products. -/
private theorem products : Path.Filling.CoordinateProducts Quadrilateral.surface.incidence comparisons
    (fun face => Point.Vector.Pivot.axis (centers face)) := by
  apply Path.Filling.coordinateProducts_of_displacement Quadrilateral.surface.incidence comparisons centers
    (fun _ => 1) (by intro _; decide) (by
      intro face
      have all : ∀ index : Fin 2,
          (1 : Rational) ≤ (centers index).x ^ 2 + (centers index).y ^ 2 := by decide
      exact all face)
  intro corner time inside
  let slot := Quadrilateral.surface.incidence.slot corner
  let original := Path.Filling.comparison comparisons slot
  have lower : 0 ≤ time := by
    have actual := inside.1
    rewrite [original.start_eq, (unit_parameters slot).1] at actual
    exact actual
  have upper : time ≤ 1 := by
    have actual := inside.2
    rewrite [original.stop_eq, (unit_parameters slot).2] at actual
    exact actual
  obtain ⟨scale, parameter, scaleInside, parameterInside, point⟩ := realized slot.code time ⟨lower, upper⟩
  have near := image_near scale parameter scaleInside parameterInside
  have first := congrArg Pair.re point
  have last := congrArg Pair.im point
  have centerReading : centers corner.face = (⟨1, -(1 / 2)⟩ : Point Rational) := by
    have all : ∀ face : Fin 2, centers face = (⟨1, -(1 / 2)⟩ : Point Rational) := by decide
    exact all corner.face
  rewrite [centerReading]
  change ((Path.value (paths slot.code) (1 : Rational) time).re - 1) ^ 2 +
    ((Path.value (paths slot.code) (1 : Rational) time).im - -(1 / 2)) ^ 2 < 1 / 4
  rewrite [first, last]
  exact near

/-- The actual moving frame's two-face strip has zero total lifted boundary turn by independent scans and incidence. -/
theorem boundary_turn_zero :
    Lifted.sum (by decide) (fun slot => (Path.Filling.comparison comparisons slot).traversal.turn)
      (Slot.boundaryOccurrences Quadrilateral.disk) = Lifted.zero (by decide) :=
  Path.Filling.boundary_turn_eq_zero_of_coordinate_products (by decide) Quadrilateral.surface.incidence comparisons
    endpoints unit_parameters opposite (fun face => Point.Vector.Pivot.axis (centers face)) products

/-- The actual independent raw programs retain factor four and cancel only after the full genuine strip boundary. -/
theorem boundary_raw_zero :
    FiniteSum.Fin.sumFin (fun index =>
      (Path.Filling.path paths (.boundary index)).doubledWinding) = 0 :=
  Path.Filling.boundary_raw_eq_zero_of_coordinate_products Quadrilateral.surface.incidence comparisons
    endpoints unit_parameters opposite (fun face => Point.Vector.Pivot.axis (centers face)) products

/-- The actual terminal frame-axis change moves the endpoint ray, so its genuine connector cannot be omitted. -/
theorem terminal_rays_differ : image 0 (1 / 8) ≠ image 1 (1 / 8) := by decide

/-- The target word retains its own genuine reversed initial connector polynomial. -/
private def initialReverse := initial.affine 1 (-1) 0 1

/-- The target-side scan is constructed independently once from its actual original coefficient clearance. -/
private def targetComparison : Comparison target (1 : Rational) :=
  Comparison.scan target (by decide) (by decide) (clearance target target_realized)

/-- The initial reversed connector retains an independent original scan and its same true image evidence. -/
private def initialReverseComparison : Comparison initialReverse (1 : Rational) :=
  Comparison.scan initialReverse (by decide) (by decide) (clearance _ (reverse_realized initial initial_realized))

/-- The target word retains the actual connector reversal followed by its original moving-frame side. -/
private def referencePaths (index : Fin 2) : PolynomialEdge :=
  if index.val = 0 then initialReverse else target

/-- Bounded target-word reads return the two original retained comparison caches without invoking a scanner. -/
private def referenceComparisons (index : Fin 2) : Comparison (referencePaths index) (1 : Rational) :=
  if zero : index.val = 0 then by
    rewrite [referencePaths, ite_eq_left zero]
    exact initialReverseComparison
  else by
    rewrite [referencePaths, ite_eq_right zero]
    exact targetComparison

/-- Reversing a polynomial's unit parameter twice preserves its original normalized table. -/
private theorem substitute_reversal_twice (polynomial : CoordinatePolynomial)
    (normalized : polynomial.normalize = polynomial) :
    polynomial = Affine.subst
      (Affine.subst polynomial 1 (-1)) 1 (-1) := by
  have nonzero : (-1 : Rational) ≠ 0 := by decide
  have original := Affine.subst_inverse polynomial 1 (-1) nonzero
  have origin : -(1 : Rational) / -1 = 1 := by decide
  have slope : (-1 : Rational)⁻¹ = -1 := by decide
  rewrite [origin, slope] at original
  exact (original.trans normalized).symm

/-- Parameter reversal twice recovers the actual target edge's original coordinate tables. -/
private theorem target_reversed_twice : target = (target.affine 1 (-1) 0 1).affine 1 (-1) 0 1 := by
  have real : target.realPart.normalize = target.realPart := by
    unfold target edge
    exact DensePolynomial.normalize_sub _ _
  have imaginary : target.imagPart.normalize = target.imagPart := by
    unfold target edge
    exact DensePolynomial.normalize_scale _ _
  exact congrArg₂ (fun real imaginary => (⟨real, imaginary, 0, 1⟩ : PolynomialEdge))
    (substitute_reversal_twice target.realPart real) (substitute_reversal_twice target.imagPart imaginary)

/-- The two actual target occurrences retain the genuine reverse polynomial relationship to their boundary slots. -/
private theorem reference_opposite : ∀ pair ∈ FrameStrips.pairs,
    referencePaths pair.2 = (Path.Filling.path paths pair.1).affine 1 (-1) 0 1 := by
  intro pair member
  cases member with
  | head => rfl
  | tail _ member =>
      cases member with
      | head => exact target_reversed_twice
      | tail _ never => cases never

/-- The actual source and moving-frame words agree only with their genuine endpoint connectors retained.

The same original topology and ordered outer occurrence permutation are
reused. True small-image bounds construct the local half-planes, and both
independently retained diagonal scans cancel by actual reverse geometry.
The conclusion concerns complete lifted turns, not endpoint displacements.
-/
theorem outer_turns_agree :
    Lifted.sum (by decide) (fun slot => (Path.Filling.comparison comparisons slot).traversal.turn)
      FrameStrips.forwardSlots =
    Lifted.sum (by decide) (fun index => (referenceComparisons index).traversal.turn) [0, 1] :=
  Path.Filling.outer_signed_turns_eq_of_values (by decide) Quadrilateral.surface.incidence comparisons
    endpoints unit_parameters (by
      intro index time
      rewrite [opposite index, Path.Winding.affine_value]
      exact congrArg (Path.value (Path.Filling.path paths (.interior index false)) (1 : Rational)) (by ring1))
    (fun face => Point.Vector.Pivot.axis (centers face)) products
    FrameStrips.forwardSlots referencePaths referenceComparisons (fun _ => true) FrameStrips.pairs
    [0, 1] rfl FrameStrips.partition
    (fun pair member => ⟨congrArg PolynomialEdge.start (reference_opposite pair member),
      congrArg PolynomialEdge.stop (reference_opposite pair member)⟩)
    (by
      intro pair member time
      change Path.value (referencePaths pair.2) (1 : Rational) time =
        Path.value (Path.Filling.path paths pair.1) (1 : Rational) (1 - time)
      rewrite [reference_opposite pair member, Path.Winding.affine_value]
      exact congrArg (Path.value (Path.Filling.path paths pair.1) (1 : Rational)) (by ring1))

/-- Both actual moving-frame sides use the same genuine cached tangent curve at their original physical points. -/
theorem actual_velocity_sides (parameter : Rational)
    (data : Field.Differential metric
      (⟨small.eval parameter, ((small.eval parameter) ^ 2 - small.eval parameter) / 2⟩ : Point Rational) (admitted _))
    (sourceFrame : Gram.Frame data.form (factor.parameterMap data) (⟨1, 0 * small.eval parameter⟩ : Point Rational))
    (targetFrame : Gram.Frame data.form (factor.parameterMap data) (⟨1, 1 * small.eval parameter⟩ : Point Rational)) :
    Point.Vector.transform sourceFrame.map.matrix
      (⟨(baseTangent.point (small.eval parameter)).re,
        (baseTangent.point (small.eval parameter)).im⟩ : Point Rational) =
        ⟨source.realPart.eval parameter, source.imagPart.eval parameter⟩ ∧
    Point.Vector.transform targetFrame.map.matrix
      (⟨(baseTangent.point (small.eval parameter)).re,
        (baseTangent.point (small.eval parameter)).im⟩ : Point Rational) =
        ⟨target.realPart.eval parameter, target.imagPart.eval parameter⟩ := by
  constructor
  · have realized := edge_value (DensePolynomial.constant 0) small parameter
    rewrite [DensePolynomial.eval_constant] at realized
    exact (frame_image 0 (small.eval parameter) data sourceFrame).trans
      (Point.ext realized.1.symm realized.2.symm)
  · have realized := edge_value (DensePolynomial.constant 1) small parameter
    rewrite [DensePolynomial.eval_constant] at realized
    exact (frame_image 1 (small.eval parameter) data targetFrame).trans
      (Point.ext realized.1.symm realized.2.symm)

/-- The actual terminal metric differential is computed once at the same original base-curve endpoint. -/
private def terminalData := Field.Differential.ofPoint metricExpressions
  (⟨1 / 8, ((1 / 8) ^ 2 - 1 / 8) / 2⟩ : Point Rational) (admitted _)

/-- The actual terminal moving axis retains its original nonzero coordinate witness. -/
private theorem terminal_axis_nonzero : (⟨1, (1 : Rational) * (1 / 8)⟩ : Point Rational) ≠ ⟨0, 0⟩ := by
  intro zero
  exact (by decide : (1 : Rational) ≠ 0) (congrArg Point.x zero)

/-- One original moving-axis frame adopts the same retained terminal metric differential and density factor. -/
private def terminalFrame := Gram.Frame.ofAxis terminalData.positive (factor.parameterMap terminalData)
  (factor.density_positive _ (admitted _)) (⟨1, (1 : Rational) * (1 / 8)⟩ : Point Rational) terminal_axis_nonzero

/-- The actual retained terminal frame acts on the same cached genuine tangent to give the target image endpoint. -/
theorem terminal_cache_readback :
    Point.Vector.transform terminalFrame.map.matrix
      (⟨(baseTangent.point (1 / 8)).re, (baseTangent.point (1 / 8)).im⟩ : Point Rational) = image 1 (1 / 8) :=
  frame_image 1 (1 / 8) terminalData terminalFrame

namespace CoefficientGrid

open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Integration.Partition renaming Interval → EndpointInterval
open Purelib.Geometry.Rectangle.Partition
open Purelib.Data.List
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Cyclic

/-- Both original sparse coefficient tables retain the same moving-frame image data. -/
private def polynomials : VectorData (Sparse Rational 2) 2 :=
  let scale := Sparse.atom (0 : Fin 2)
  let time := Sparse.atom (1 : Fin 2)
  let one := Sparse.constant 1
  let half := Sparse.constant (1 / 2)
  let square := Sparse.mul time time
  let radial := Sparse.add one square
  let axis := Sparse.mul scale time
  let halfGap := Sparse.sub half time
  let verticalGap := Sparse.sub half (Sparse.mul (Sparse.sub one scale) time)
  let horizontal := Sparse.sub (Sparse.mul radial radial) (Sparse.mul axis halfGap)
  let vertical := Sparse.neg (Sparse.mul radial verticalGap)
  .cons horizontal (.cons vertical .nil)

/-- The same retained sparse tables read the actual nonconstant original Gram-frame image. -/
private theorem polynomials_image (point : Canonical) : Grid.image (polynomials 0) (polynomials 1) point =
    image point.re point.im := by
  apply Point.ext
  all_goals
    dsimp only [Grid.image, polynomials, Purelib.Data.Vector.get]
    repeat first
      | rewrite [Sparse.eval_sub]
      | rewrite [Sparse.eval_mul]
      | rewrite [Sparse.eval_add]
      | rewrite [Sparse.eval_neg]
      | rewrite [Sparse.eval_constant]
      | rewrite [Sparse.eval_atom]
      | rewrite [Point.environment_zero]
      | rewrite [Point.environment_one]
    dsimp only [image]
    ring1

/-- This original rational parameter box retains a genuinely varying frame axis and physical base parameter. -/
private def box : Box := ⟨0, 1 / 8, 0, 1 / 8, by decide, by decide⟩

/-- The actual polynomial image has a genuine uniform squared floor over the whole original parameter box. -/
private theorem image_floor : Grid.ImageFloor (polynomials 0) (polynomials 1) box (1 / 2) := by
  intro point inside
  have scaleInside : 0 ≤ point.re ∧ point.re ≤ 1 :=
    ⟨inside.1, inside.2.1.trans (by decide : (1 / 8 : Rational) ≤ 1)⟩
  have timeInside : 0 ≤ point.im ∧ point.im ≤ 1 / 8 := inside.2.2
  have actual := (image_bounds point.re point.im scaleInside timeInside).1
  have nonnegative := (by decide : (0 : Rational) ≤ 7 / 8).trans actual
  have square := Arithmetic.mul_le_mul_direct actual actual (by decide) nonnegative
  rewrite [polynomials_image]
  exact (by decide : (1 / 2 : Rational) ≤ (7 / 8) * (7 / 8)).trans
    ((square.trans_eq (by ring1)).trans (le_add_of_nonneg_right (Arithmetic.sq_nonneg_direct _)))

/-- The first original Horner cache is computed once before any leaf entry is produced. -/
private def horizontalBounds : Horner := Sparse.Bounds.bounds (polynomials 0) box.normSqBound

/-- The second original Horner cache is computed once before any original grid or scan entry. -/
private def verticalBounds : Horner := Sparse.Bounds.bounds (polynomials 1) box.normSqBound

/-- One executable preparation retains every actual original dyadic leaf and all independent geometric scan caches. -/
private def prepared := Grid.ofBounds box (polynomials 0) (polynomials 1) horizontalBounds verticalBounds
  rfl rfl (1 / 2) (by decide) image_floor

/-- The SAME retained grid constructor derives its exact canonical parameter-corner provenance. -/
private theorem prepared_vertices : Grid.CanonicalVertices prepared :=
  Grid.ofBounds_vertices box (polynomials 0) (polynomials 1) horizontalBounds verticalBounds
    rfl rfl (1 / 2) (by decide) image_floor

/-- One retained canonical parent vertex bank supplies the actual independently scanned whole sides. -/
private def parentParameters := Grid.vertices box

/-- The actual parent polynomial occurrences are constructed once outside every side or leaf reader. -/
private def parentPaths := Grid.paths (polynomials 0) (polynomials 1) parentParameters

/-- The same retained parent occurrences have their original unit parameter domains. -/
private theorem parent_unit : Path.Filling.UnitParameters parentPaths :=
  Grid.paths_unit (polynomials 0) (polynomials 1) parentParameters

/-- The same parent occurrence bank retains its genuine polynomial image, including both diagonal orientations. -/
private theorem parent_realized : Grid.Realization (polynomials 0) (polynomials 1) parentParameters parentPaths :=
  Grid.paths_value (polynomials 0) (polynomials 1) parentParameters

/-- Six genuine parent scans consume the same original paths and the proved whole-box image floor once. -/
private def parentComparisons := Grid.scans (polynomials 0) (polynomials 1) box parentParameters parentPaths
  parent_unit parent_realized (Grid.vertices_inside box) (1 / 2) (by decide) image_floor

/-- One original recursive decomposition retains the four outer code words and every genuine internal side pair. -/
private def sideDecomposition := PreparedBoxPartitions.decomposeSides prepared.actualDepth

/-- The four original boundary-code banks adopt the same retained decomposition vector. -/
private def boundaryIndices : VectorData (List (Fin prepared.leaves.length)) 4 :=
  Grid.sideIndices prepared sideDecomposition

/-- Each stored original side-code bank is the exact actual dyadic boundary inventory. -/
private theorem boundaryIndices_original (side : Fin 4) :
    boundaryIndices side = Grid.boundaryIndices prepared side :=
  Grid.sideIndices_original prepared sideDecomposition rfl side

/-- All four same-cache leaf-side words read their actual independently scanned whole moving-frame side.

The nonlinear moving-frame image and all original signed orientations are
retained. Genuine whole-box clearance constructs each whole scan, while
the original dyadic endpoint chain derives each exact restriction.
-/
theorem whole_side_readbacks (side : Fin 4) :
    ((boundaryIndices side).map (fun code =>
      (Grid.boundaryComparison prepared side code).traversal.crossings)).foldl Int.add 0 =
        (Path.Filling.comparison parentComparisons (Grid.sideSlot side)).traversal.crossings ∧
      Lifted.sum (Path.Filling.comparison parentComparisons (Grid.sideSlot side)).traversal.positive
        (fun code => (Grid.boundaryComparison prepared side code).traversal.turn) (boundaryIndices side) =
          (Path.Filling.comparison parentComparisons (Grid.sideSlot side)).traversal.turn := by
  have values := Grid.side_value box parentParameters parentPaths rfl parent_realized side
  have actual := Grid.boundary_side_readbacks prepared prepared_vertices ⟨by decide, by decide⟩ side
    (.inl (Path.Filling.comparison parentComparisons (Grid.sideSlot side)))
    (parent_unit (Grid.sideSlot side)) values
  rewrite [← boundaryIndices_original side] at actual
  exact actual

/-- The same stored side word partitions all original four-side occurrences into outer sides and computed pairs. -/
theorem computed_side_occurrences :
    List.Perm (PreparedBoxPartitions.sideOccurrences sideDecomposition.width)
      ((List.ofFn (fun side : Fin 4 =>
        (sideDecomposition.sides side).map (fun code => (code, side)))).flatten ++
        sideDecomposition.pairs.flatMap (fun pair => [pair.1, pair.2])) :=
  PreparedBoxPartitions.decomposeSides_permutation prepared.actualDepth

/-- The actual same prepared side occurrences retain their independent original comparison pointers. -/
theorem boundary_scans_retained (side : Fin 4) (index : Fin prepared.leaves.length) :
    HEq (Grid.boundaryComparison prepared side index)
      (Path.Filling.comparison (Grid.getLeaf prepared index).originalComparisons (Grid.sideSlot side)) :=
  Grid.boundaryComparison_original prepared side index

/-- The same moving-frame boundary word chains the original physical images of its parent-side endpoints. -/
theorem boundary_chain (reading : Pair Rational 1 → Rational) (side : Fin 4) :
    EndpointInterval.Chain
      (reading ⟨(Grid.image (polynomials 0) (polynomials 1)
        (Corners.sideStart box side)).x,
        (Grid.image (polynomials 0) (polynomials 1)
          (Corners.sideStart box side)).y⟩)
      (reading ⟨(Grid.image (polynomials 0) (polynomials 1)
        (Corners.sideFinish box side)).x,
        (Grid.image (polynomials 0) (polynomials 1)
          (Corners.sideFinish box side)).y⟩)
      ((boundaryIndices side).map (fun index =>
        (⟨reading (Path.value (Grid.boundaryPath prepared side index) 1
            (Grid.boundaryPath prepared side index).start),
          reading (Path.value (Grid.boundaryPath prepared side index) 1
            (Grid.boundaryPath prepared side index).stop)⟩ : EndpointInterval))) := by
  have original := Grid.boundary_paths_chain prepared prepared_vertices reading side
  rewrite [← boundaryIndices_original side] at original
  exact original

/-- Every actual physical parameter point is covered by the same stored original finite leaf list. -/
theorem covers (point : Canonical) (inside : box.Contains point) :
    ∃ leaf ∈ prepared.leaves, leaf.Contains point := Grid.prepared_covers prepared point inside

/-- Every same stored leaf has its independently scanned geometric lifted boundary zero. -/
theorem leaf_turn (index : Fin prepared.leaves.length) :
    Lifted.sum (by decide : (0 : Rational) < 1)
      (fun slot => (Path.Filling.comparison (Grid.getLeaf prepared index).originalComparisons slot).traversal.turn)
      (Slot.boundaryOccurrences Quadrilateral.disk) = Lifted.zero (by decide : (0 : Rational) < 1) :=
  Grid.leaf_turn_zero (Grid.getLeaf prepared index)

/-- The same actual original grid scan banks retain raw-factor-four boundary cancellation. -/
theorem leaf_raw (index : Fin prepared.leaves.length) :
    FiniteSum.Fin.sumFin
      (fun boundary =>
        (Path.Filling.path (Grid.getLeaf prepared index).originalPaths (.boundary boundary)).doubledWinding) = 0 :=
  Grid.leaf_raw_zero (Grid.getLeaf prepared index)

/-- The polynomial grid image retains the genuine original frame and actual cached tangent parent. -/
theorem actual_frame (point : Canonical)
    (data : Field.Differential metric (⟨point.im, (point.im ^ 2 - point.im) / 2⟩ : Point Rational) (admitted _))
    (frame : Gram.Frame data.form (factor.parameterMap data) (⟨1, point.re * point.im⟩ : Point Rational)) :
    Point.Vector.transform frame.map.matrix
      (⟨(baseTangent.point point.im).re, (baseTangent.point point.im).im⟩ : Point Rational) =
      Grid.image (polynomials 0) (polynomials 1) point :=
  (frame_image point.re point.im data frame).trans (polynomials_image point).symm

/-- The same original prepared moving-frame grid retains one active mesh and certified occurrence tables. -/
private def triangulated := Grid.triangulate prepared ⟨by decide, by decide⟩

/-- The same original active mesh adopts its actual inverse-matched leaf polynomial occurrences once. -/
private def globalPaths := Grid.pathsOfMesh prepared triangulated.mesh triangulated.gluing

/-- The same global occurrence bank adopts the original independent leaf comparison pointers once. -/
private def globalComparisons := Grid.comparisonsOfPaths prepared triangulated.mesh triangulated.gluing globalPaths
  (Grid.pathsOfMesh_original prepared triangulated.mesh triangulated.gluing)

/-- The same global side-corner embedding retains both actual original polynomial and independent scan caches. -/
theorem boundary_corners_retained (side : Fin 4) (index : Fin prepared.leaves.length) :
    Grid.cornerPath prepared triangulated.mesh (Grid.boundaryCorner prepared triangulated.mesh index side) =
      Grid.boundaryPath prepared side index ∧
    HEq (Grid.cornerComparison prepared triangulated.mesh (Grid.boundaryCorner prepared triangulated.mesh index side))
      (Grid.boundaryComparison prepared side index) :=
  ⟨Grid.boundaryCorner_path prepared triangulated.mesh index side,
    Grid.boundaryCorner_comparison prepared triangulated.mesh index side⟩

/-- The same actual original global side-corner vertices read their genuine parameter-box side endpoints. -/
theorem boundary_corner_vertices (side : Fin 4) (index : Fin prepared.leaves.length) :
    triangulated.mesh.coordinate (Grid.boundaryCorner prepared triangulated.mesh index side).edge.start =
      Corners.sideStart (prepared.leaves[index.val]'index.isLt) side ∧
    triangulated.mesh.coordinate (Grid.boundaryCorner prepared triangulated.mesh index side).edge.finish =
      Corners.sideFinish (prepared.leaves[index.val]'index.isLt) side :=
  Grid.boundaryCorner_vertices prepared triangulated.mesh prepared_vertices index side

/-- The actual side-code attachment retains its same original geometric boundary membership. -/
private theorem boundary_member (side : Fin 4) (entry : {index // index ∈ boundaryIndices side}) :
    entry.val ∈ Grid.boundaryIndices prepared side :=
  Eq.ndrec (motive := fun values : List (Fin prepared.leaves.length) => entry.val ∈ values)
    entry.property (boundaryIndices_original side)

/-- One original checked boundary slot is derived for each actual supplied side-code occurrence. -/
private def boundarySelection (side : Fin 4) (entry : {index // index ∈ boundaryIndices side}) :=
  Grid.boundarySlot prepared triangulated.mesh triangulated.incidence
    ⟨by decide, by decide⟩ prepared_vertices side entry.val (boundary_member side entry)

/-- Four ordered original boundary-index words retain the actual checked incidence results once. -/
private def boundarySlots : VectorData (List (Fin triangulated.mesh.triangulation.boundary.length)) 4 :=
  vectorOfFn fun side => (boundaryIndices side).attach.map fun entry => (boundarySelection side entry).val

/-- The four actual supplied boundary-side words are concatenated once in their original perimeter order. -/
private def boundaryWord : List (Fin triangulated.mesh.triangulation.boundary.length) :=
  (List.ofFn (fun side : Fin 4 => boundarySlots side)).flatten

/-- The retained boundary-index word preserves ordered side occurrences and their actual slot equations. -/
theorem boundary_slots_retained (side : Fin 4) :
    List.Forall₂ (fun code boundary =>
      triangulated.incidence.slot (Grid.boundaryCorner prepared triangulated.mesh code side) =
        Slot.boundary boundary) (boundaryIndices side) (boundarySlots side) := by
  let entries := (boundaryIndices side).attach
  have ordered : List.Forall₂ (fun code boundary =>
      triangulated.incidence.slot (Grid.boundaryCorner prepared triangulated.mesh code side) =
        Slot.boundary boundary) (entries.map Subtype.val)
        (entries.map fun entry => (boundarySelection side entry).val) := by
    induction entries with
    | nil => exact .nil
    | cons entry remaining retained => exact .cons (boundarySelection side entry).property retained
  change List.Forall₂ _ ((boundaryIndices side).attach.map Subtype.val)
    ((boundaryIndices side).attach.map fun entry => (boundarySelection side entry).val) at ordered
  have slots : boundarySlots side =
      (boundaryIndices side).attach.map (fun entry => (boundarySelection side entry).val) :=
    vectorOfFn_apply _ side
  rewrite [Purelib.Data.List.attach_map_subtype_val (boundaryIndices side), ← slots] at ordered
  exact ordered

/-- Every adopted global comparison is the same original inverse-matched leaf scan cache. -/
theorem global_scans_retained :
    Grid.ComparisonReadback prepared triangulated.mesh triangulated.gluing globalComparisons :=
  Grid.comparisonsOfPaths_original prepared triangulated.mesh triangulated.gluing globalPaths
    (Grid.pathsOfMesh_original prepared triangulated.mesh triangulated.gluing)

/-- The same actual grid constructor retains its original reduced global boundary certificate. -/
theorem global_boundary_reduced :
    triangulated.mesh.triangulation.boundary.Pairwise (fun left right => left ≠ right.reverse) :=
  Grid.triangulate_noReversePair prepared ⟨by decide, by decide⟩

/-- Every same retained boundary slot has a genuine original parent-side occurrence and exact slot reading. -/
private theorem boundary_occurrence (boundary : Fin triangulated.mesh.triangulation.boundary.length) :
    ∃ side : Fin 4, ∃ code : Fin prepared.leaves.length,
      code ∈ boundaryIndices side ∧
        triangulated.incidence.slot (Grid.boundaryCorner prepared triangulated.mesh code side) =
          .boundary boundary :=
  @Grid.boundary_occurrences_complete box (polynomials 0) (polynomials 1) horizontalBounds verticalBounds
    (1 / 2) prepared triangulated.mesh triangulated.gluing triangulated.incidence
    ⟨by decide, by decide⟩ prepared_vertices triangulated.vertices_nodup global_boundary_reduced
    sideDecomposition rfl boundary

/-- Every actual saved original boundary index occurs in one of the same four retained side-slot banks. -/
theorem boundary_slots_complete (boundary : Fin triangulated.mesh.triangulation.boundary.length) :
    ∃ side : Fin 4, boundary ∈ boundarySlots side := by
  obtain ⟨side, code, member, reading⟩ := boundary_occurrence boundary
  let entry : {code // code ∈ boundaryIndices side} := ⟨code, member⟩
  have same : (boundarySelection side entry).val = boundary :=
    Slot.boundary.inj ((boundarySelection side entry).property.symm.trans reading)
  refine ⟨side, ?_⟩
  have original : boundarySlots side =
      (boundaryIndices side).attach.map (fun item => (boundarySelection side item).val) := vectorOfFn_apply _ side
  rewrite [original]
  exact Map.mem_map.mpr ⟨entry, Attach.mem_attach (boundaryIndices side) entry, same⟩

/-- The same four retained side-slot words exhaust the original boundary bank with every occurrence exactly once. -/
theorem boundary_permutation :
    List.Perm ((List.ofFn (fun side : Fin 4 => boundarySlots side)).flatten)
      (List.ofFn (fun index : Fin triangulated.mesh.triangulation.boundary.length => index)) :=
  @Grid.boundary_slots_permutation box (polynomials 0) (polynomials 1) horizontalBounds verticalBounds
    (1 / 2) prepared triangulated.mesh triangulated.gluing triangulated.incidence
    ⟨by decide, by decide⟩ prepared_vertices triangulated.vertices_nodup global_boundary_reduced
    sideDecomposition rfl boundarySlots boundary_slots_retained

/-- The same saved full boundary word chains the actual original coordinate endpoints around the parameter box. -/
theorem boundary_coordinate_chain (reading : Canonical → Rational) :
    EndpointInterval.Chain (reading (Corners.lowerLeft box)) (reading (Corners.lowerLeft box))
      (boundaryWord.map (fun boundary =>
        (⟨reading (triangulated.mesh.coordinate
            (triangulated.incidence.corner (.boundary boundary)).edge.start),
          reading (triangulated.mesh.coordinate
            (triangulated.incidence.corner (.boundary boundary)).edge.finish)⟩ : EndpointInterval))) :=
  @Grid.boundary_word_chain box (polynomials 0) (polynomials 1) horizontalBounds verticalBounds
    (1 / 2) prepared triangulated.mesh triangulated.gluing triangulated.incidence
    prepared_vertices sideDecomposition rfl boundarySlots boundary_slots_retained boundaryWord rfl reading

/-- The actual original proper box makes the same retained boundary word nonempty. -/
private theorem boundary_word_positive : 0 < boundaryWord.length :=
  @Grid.boundary_word_nonempty box (polynomials 0) (polynomials 1) horizontalBounds verticalBounds
    (1 / 2) prepared triangulated.mesh triangulated.gluing triangulated.incidence
    ⟨by decide, by decide⟩ prepared_vertices sideDecomposition rfl boundarySlots boundary_slots_retained
    boundaryWord rfl

/-- The original bounded boundary index enumeration is retained once for actual occurrence matching. -/
private def boundaryCanonical := List.ofFn fun index : Fin triangulated.mesh.triangulation.boundary.length => index

/-- The actual retained canonical boundary enumeration has its original bounded carrier length. -/
private theorem boundary_canonical_length :
    boundaryCanonical.length = triangulated.mesh.triangulation.boundary.length := OfFn.Basic.length_ofFn

/-- Original deterministic occurrence matching consumes the same saved ordered and canonical boundary words. -/
private def boundaryMatching := Permutation.bijection boundaryWord boundaryCanonical boundary_permutation

/-- One original bounded bijection identifies the retained perimeter positions with their actual boundary indices. -/
private def boundaryOrder : Bijection boundaryWord.length triangulated.mesh.triangulation.boundary.length :=
  (Bijection.cast (boundary_canonical_length)).comp boundaryMatching

/-- Every position of the actual boundary-order cache reads the same retained boundary-word occurrence. -/
private theorem boundary_order_value (position : Fin boundaryWord.length) :
    boundaryOrder.forward position = boundaryWord.get position := by
  have matching := Permutation.bijection_value boundaryWord boundaryCanonical boundary_permutation position
  have canonical := OfFn.Basic.getElem_ofFn
    (fun index : Fin triangulated.mesh.triangulation.boundary.length => index)
    (Fin.cast (boundary_canonical_length) (boundaryMatching.forward position))
    (boundaryMatching.forward position).isLt
  have adopted : boundaryOrder.forward position =
      Fin.cast (boundary_canonical_length) (boundaryMatching.forward position) :=
    Bijection.cast_forward _ (boundaryMatching.forward position)
  exact adopted.trans (canonical.symm.trans matching)

/-- The actual original boundary cycle retains its supplied matching and cyclic position controller once. -/
private def boundaryCycle := boundaryOrder.comp
  ((Predecessor.cyclicBijection boundary_word_positive).comp boundaryOrder.reverse)

/-- Consecutive original boundary-cycle occurrences meet in the same retained active mesh vertex bank. -/
theorem boundary_cycle_endpoints (index : Fin triangulated.mesh.triangulation.boundary.length) :
    (triangulated.mesh.triangulation.boundary[(boundaryCycle.forward index).val]'
      (boundaryCycle.forward index).isLt).start =
        (triangulated.mesh.triangulation.boundary[index.val]'index.isLt).finish :=
  @Grid.boundary_cycle_meeting box (polynomials 0) (polynomials 1) horizontalBounds verticalBounds
    (1 / 2) prepared triangulated.mesh triangulated.gluing triangulated.incidence
    prepared_vertices triangulated.vertices_nodup sideDecomposition rfl boundarySlots boundary_slots_retained
    boundaryWord rfl boundary_word_positive boundaryOrder boundary_order_value boundaryCycle rfl index

/-- The original incidence rotation retains the same boundary-cycle cache and its original internal branch. -/
private def cornerRotation := triangulated.incidence.rotation boundaryCycle

/-- The same original corner rotation preserves each genuine retained mesh vertex. -/
theorem corner_rotation_vertex (index : Fin ((PreparedBoxTriangulation.boxTriangles prepared.leaves).length * 3)) :
    (Corner.ofCode triangulated.mesh.triangulation (cornerRotation.forward index)).vertex =
      (Corner.ofCode triangulated.mesh.triangulation index).vertex :=
  triangulated.incidence.rotation_vertex boundaryCycle boundary_cycle_endpoints index

/-- The same retained original leaf list supplies its exact six-corner carrier count once. -/
private def cornerCount := 6 * prepared.leaves.length

/-- The retained leaf-count cache is the genuine original bounded face-corner count. -/
private theorem corner_count_original :
    cornerCount = (PreparedBoxTriangulation.boxTriangles prepared.leaves).length * 3 := by
  rewrite [PreparedBoxTriangulation.boxTriangles_length]
  change 6 * prepared.leaves.length = 2 * prepared.leaves.length * 3
  omega0

/-- Actual first-return orbits partition the same saved rotation using its supplied original count once. -/
private def cornerComponents :=
  Bijection.Decomposition.ofPermutationWithCount cornerRotation cornerCount corner_count_original

/-- Every same original bounded corner occurs in the retained actual rotation-component bank. -/
theorem corner_components_complete (index : Fin ((PreparedBoxTriangulation.boxTriangles prepared.leaves).length * 3)) :
    index ∈ cornerComponents.components.flatMap Bijection.Component.nodes :=
  (cornerComponents.covered index).mpr (OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩)

/-- Every active label in the same original deduplicated moving-frame grid has a genuine original corner. -/
theorem active_vertex_incident (vertex : Fin triangulated.mesh.vertices.length) :
    ∃ corner : Corner triangulated.mesh.triangulation, corner.vertex = vertex :=
  Grid.vertex_incident prepared triangulated vertex

/-- The actual retained component starts materialize their same original active-vertex labels once. -/
private def componentVertices := cornerComponents.components.map fun component =>
  (Corner.ofCode triangulated.mesh.triangulation component.start).vertex

/-- The same original active-vertex index enumeration is retained once. -/
private def vertexCanonical := List.ofFn fun vertex : Fin triangulated.mesh.vertices.length => vertex

/-- The retained component-start word genuinely enumerates every same active vertex exactly once. -/
theorem component_vertex_permutation : List.Perm componentVertices vertexCanonical :=
  @Grid.component_vertices_permutation box (polynomials 0) (polynomials 1) horizontalBounds verticalBounds
    (1 / 2) prepared triangulated ⟨by decide, by decide⟩ prepared_vertices global_boundary_reduced
    sideDecomposition rfl boundaryCycle boundary_cycle_endpoints cornerComponents

/-- Original deterministic occurrence matching retains both actual component-vertex words once. -/
private def componentMatching := Permutation.bijection componentVertices vertexCanonical component_vertex_permutation

/-- The actual mapped component-vertex cache has the same retained component count. -/
private theorem component_vertices_length : componentVertices.length = cornerComponents.components.length :=
  Map.length_map _ _

/-- The saved canonical active-vertex enumeration has its actual original carrier length. -/
private theorem vertex_canonical_length : vertexCanonical.length = triangulated.mesh.vertices.length :=
  OfFn.Basic.length_ofFn

/-- The actual original component matching retains both endpoint count transports once. -/
private def componentOrder : Bijection cornerComponents.components.length triangulated.mesh.vertices.length :=
  (Bijection.cast vertex_canonical_length).comp
    (componentMatching.comp (Bijection.cast component_vertices_length.symm))

/-- The same matching controller reads the original active vertex of each stored component start. -/
private theorem component_order_value (position : Fin cornerComponents.components.length) :
    componentOrder.forward position =
      (Corner.ofCode triangulated.mesh.triangulation
        (cornerComponents.components[position.val]'position.isLt).start).vertex := by
  let mapped := Fin.cast component_vertices_length.symm position
  have matching := Permutation.bijection_value componentVertices vertexCanonical
    component_vertex_permutation mapped
  have canonical := OfFn.Basic.getElem_ofFn (fun vertex : Fin triangulated.mesh.vertices.length => vertex)
    (Fin.cast vertex_canonical_length (componentMatching.forward mapped))
    (componentMatching.forward mapped).isLt
  have entry := Map.getElem_map
    (fun component : Bijection.Component cornerRotation =>
      (Corner.ofCode triangulated.mesh.triangulation component.start).vertex)
    cornerComponents.components position.val position.isLt mapped.isLt
  have adopted : componentOrder.forward position =
      Fin.cast vertex_canonical_length (componentMatching.forward mapped) := by
    change (Bijection.cast vertex_canonical_length).forward
      (componentMatching.forward ((Bijection.cast component_vertices_length.symm).forward position)) = _
    rewrite [Bijection.cast_forward, Bijection.cast_forward]
    rfl
  exact adopted.trans (canonical.symm.trans (matching.trans entry))

/-- Read the same original stored rotation component at its supplied bounded position. -/
private def cornerComponent (index : Fin cornerComponents.components.length) : Bijection.Component cornerRotation :=
  cornerComponents.components[index.val]'index.isLt

/-- Every node of the actual saved rotation component has its original start vertex. -/
theorem corner_component_vertex (index : Fin cornerComponents.components.length)
    (entry : Fin ((PreparedBoxTriangulation.boxTriangles prepared.leaves).length * 3))
    (member : entry ∈ (cornerComponent index).orbit.nodes) :
    (Corner.ofCode triangulated.mesh.triangulation entry).vertex =
      (Corner.ofCode triangulated.mesh.triangulation (cornerComponent index).start).vertex :=
  triangulated.incidence.rotation_orbit_vertex boundaryCycle boundary_cycle_endpoints
    (cornerComponent index).orbit entry member

/-- Each actual saved rotation component exhausts all genuine original corners at its retained start vertex. -/
theorem corner_component_covered (index : Fin cornerComponents.components.length)
    (corner : Corner triangulated.mesh.triangulation)
    (vertex : corner.vertex =
      (Corner.ofCode triangulated.mesh.triangulation (cornerComponent index).start).vertex) :
    corner.code ∈ (cornerComponent index).orbit.nodes :=
  @Grid.rotation_orbit_covered box (polynomials 0) (polynomials 1) horizontalBounds verticalBounds
    (1 / 2) prepared triangulated.mesh triangulated.gluing triangulated.incidence
    ⟨by decide, by decide⟩ prepared_vertices triangulated.vertices_nodup global_boundary_reduced
    sideDecomposition rfl boundaryCycle boundary_cycle_endpoints (cornerComponent index).start
    (cornerComponent index).orbit corner vertex

/-- Read the same original cached component selected by the actual inverse active-vertex matching. -/
private def vertexComponent (vertex : Fin triangulated.mesh.vertices.length) : Bijection.Component cornerRotation :=
  cornerComponent (componentOrder.backward vertex)

/-- The actual selected original component starts at its supplied active vertex. -/
theorem vertex_component_start (vertex : Fin triangulated.mesh.vertices.length) :
    (Corner.ofCode triangulated.mesh.triangulation (vertexComponent vertex).start).vertex = vertex :=
  (component_order_value (componentOrder.backward vertex)).symm.trans
    (componentOrder.forward_backward vertex)

/-- The retained active-vertex lookup returns a component containing every original incident corner. -/
theorem vertex_component_covered (vertex : Fin triangulated.mesh.vertices.length)
    (corner : Corner triangulated.mesh.triangulation) (incident : corner.vertex = vertex) :
    corner.code ∈ (vertexComponent vertex).orbit.nodes :=
  corner_component_covered (componentOrder.backward vertex) corner
    (incident.trans (vertex_component_start vertex).symm)

/-- Retain each actual original vertex component once using the saved inverse occurrence matching. -/
private def componentsByVertex := vectorOfFn fun vertex => vertexComponent vertex

/-- The retained active-vertex component vector reads its same original cached component. -/
private theorem components_by_vertex_original (vertex : Fin triangulated.mesh.vertices.length) :
    componentsByVertex vertex = vertexComponent vertex := vectorOfFn_apply _ vertex

/-- Check outgoing steps once on each same original retained active-vertex orbit. -/
private def linkStepBank := DependentVector.ofFn fun vertex : Fin triangulated.mesh.vertices.length =>
  triangulated.incidence.orbitSteps boundaryCycle (componentsByVertex vertex).orbit

/-- Construct actual original link orders from the saved component and successor-check banks once. -/
private def linkOrders := vectorOfFn fun vertex : Fin triangulated.mesh.vertices.length =>
  LinkOrder.ofOrbit triangulated.incidence boundaryCycle (componentsByVertex vertex).orbit
    (linkStepBank.get vertex)

/-- The same actual original moving-frame grid has a genuine checked link at every active vertex. -/
theorem active_vertex_link (vertex : Fin triangulated.mesh.vertices.length) :
    VertexLink triangulated.incidence vertex (linkOrders vertex) := by
  have component := components_by_vertex_original vertex
  have startVertex := (congrArg (fun entry : Bijection.Component cornerRotation =>
    (Corner.ofCode triangulated.mesh.triangulation entry.start).vertex) component).trans
      (vertex_component_start vertex)
  have derived := @Grid.vertexLink_of_orbit box (polynomials 0) (polynomials 1)
    horizontalBounds verticalBounds (1 / 2) prepared triangulated ⟨by decide, by decide⟩
    prepared_vertices global_boundary_reduced sideDecomposition rfl boundaryCycle boundary_cycle_endpoints
    (componentsByVertex vertex).start (componentsByVertex vertex).orbit (linkStepBank.get vertex) vertex startVertex
  have retained : linkOrders vertex =
      LinkOrder.ofOrbit triangulated.incidence boundaryCycle (componentsByVertex vertex).orbit
        (linkStepBank.get vertex) := vectorOfFn_apply _ vertex
  exact Eq.ndrec (motive := fun order : LinkOrder triangulated.mesh.triangulation =>
    VertexLink triangulated.incidence vertex order) derived retained.symm

/-- The same original incidence and actual constructed active-vertex links give its original manifold certificate. -/
theorem active_manifold : Manifold triangulated.gluing linkOrders :=
  Manifold.ofChecks triangulated.incidence active_vertex_link

section Reference

open Purelib.Geometry.Surfaces.Triangulation (FaceData)
open Purelib.Data.Rat
open Purelib.Geometry.Surfaces.Triangulation.Turning (CommonParameter Expression)

/-- The original active coordinate bank materializes the parameter-plane positions once without relabeling vertices. -/
private def referencePositions : VectorData (Point Rational) triangulated.mesh.vertices.length :=
  vectorOfFn fun vertex =>
    let original := triangulated.mesh.coordinate vertex
    ⟨original.re, original.im⟩

/-- Each stored reference position reads its same original active parameter coordinate. -/
private theorem reference_position (vertex : Fin triangulated.mesh.vertices.length) :
    referencePositions vertex =
      ⟨(triangulated.mesh.coordinate vertex).re, (triangulated.mesh.coordinate vertex).im⟩ :=
  vectorOfFn_apply _ vertex

/-- The independent parameter-cell reference uses one retained Euclidean Gram form. -/
private def referenceForm : Gram Rational := Gram.ofCoefficients 1 0 1

/-- Every same-grid reference face has positive area from its actual proper leaf geometry. -/
private theorem reference_oriented (index : Fin (PreparedBoxTriangulation.boxTriangles prepared.leaves).length) :
    0 < (FaceData.ofPlanar triangulated.mesh.triangulation referencePositions index referenceForm).area := by
  rewrite [FaceData.ofPlanar_area, reference_position, reference_position, reference_position]
  have positive := Grid.corner_area_pos prepared triangulated.mesh ⟨by decide, by decide⟩ ⟨index, 0⟩
  have doubled := Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 2) positive
  have twice (value : Rational) : 2 * (value / 2) = value := by
    rewrite [Fraction.Field.div_eq_mul_inv_direct]
    calc
      _ = value * ((2 : Rational) * 2⁻¹) := by ring1
      _ = value := (congrArg (fun factor : Rational => value * factor)
        (by decide : (2 : Rational) * 2⁻¹ = 1)).trans (Fraction.Field.mul_one_direct value)
  have same :
      2 * coordinateTriangleArea
        (triangulated.mesh.coordinate (triangulated.mesh.triangulation.faces index).first)
        (triangulated.mesh.coordinate (triangulated.mesh.triangulation.faces index).second)
        (triangulated.mesh.coordinate (triangulated.mesh.triangulation.faces index).third) =
      Point.Determinant.positionDeterminant
        (Point.Vector.displacement
          (⟨(triangulated.mesh.coordinate (triangulated.mesh.triangulation.faces index).first).re,
            (triangulated.mesh.coordinate (triangulated.mesh.triangulation.faces index).first).im⟩ : Point Rational)
          ⟨(triangulated.mesh.coordinate (triangulated.mesh.triangulation.faces index).second).re,
            (triangulated.mesh.coordinate (triangulated.mesh.triangulation.faces index).second).im⟩)
        (Point.Vector.displacement
          ⟨(triangulated.mesh.coordinate (triangulated.mesh.triangulation.faces index).first).re,
            (triangulated.mesh.coordinate (triangulated.mesh.triangulation.faces index).first).im⟩
          ⟨(triangulated.mesh.coordinate (triangulated.mesh.triangulation.faces index).third).re,
            (triangulated.mesh.coordinate (triangulated.mesh.triangulation.faces index).third).im⟩) := by
    dsimp only [coordinateTriangleArea]
    rewrite [twice]
    dsimp only [Point.Vector.displacement, Point.Determinant.positionDeterminant]
    ring1
  exact doubled.trans_eq same

/-- The same retained leaf list supplies its original face dimension once without rebuilding triangle data. -/
private def referenceFaceCount := 2 * prepared.leaves.length

/-- The retained scalar dimension is the exact original bounded mesh face count. -/
private theorem reference_face_count :
    referenceFaceCount = (PreparedBoxTriangulation.boxTriangles prepared.leaves).length :=
  (PreparedBoxTriangulation.boxTriangles_length prepared.leaves).symm

/-- Transport the one original constructor function through its genuine cached face dimension.

Only the type index is transported. The same original mesh, manifold and
positions are applied afterward; no parent record or coordinate is rebuilt.
-/
private def referenceConstructor : Expression.PlanarReference.Constructor triangulated.mesh.vertices.length
    (PreparedBoxTriangulation.boxTriangles prepared.leaves).length :=
  Eq.ndrec (motive := fun count : Nat =>
    Expression.PlanarReference.Constructor triangulated.mesh.vertices.length count)
    (Expression.PlanarReference.build triangulated.mesh.vertices.length referenceFaceCount)
    reference_face_count

/-- The original common reference metric has genuinely positive leading minors. -/
private theorem reference_positive : referenceForm.Positive := by constructor <;> decide

/-- One original constructor retains the actual reference faces, maps, corner lists and independent scans. -/
private def referenceCache := referenceConstructor triangulated.mesh.triangulation triangulated.gluing linkOrders
  active_manifold referencePositions referenceForm reference_positive reference_oriented

/-- The exact original retained reference face input bank. -/
private def referenceInputs := referenceCache.inputs

/-- Original unit-factor maps are read from the same completed reference cache. -/
private def referenceCommon := referenceCache.common

/-- The actual independent signed reference scan is read from the same stored reference cache. -/
private def referencePath := referenceCache.path

/-- The same original coordinate inputs are retained under the genuine cached-count function transport. -/
theorem reference_inputs_retained (index : Fin (PreparedBoxTriangulation.boxTriangles prepared.leaves).length) :
    referenceInputs index = FaceData.ofPlanar triangulated.mesh.triangulation referencePositions index referenceForm :=
  referenceCache.inputs_eq index

/-- Each reference frame retains its actual original corner, common map and cached outgoing axis. -/
private abbrev ReferenceFrame :=
  (occurrence : Corner triangulated.mesh.triangulation) ×
    Gram.Frame (referenceCache.inputs occurrence.face).form (referenceCommon.maps.get occurrence.face)
      ((referenceCache.realization.face occurrence.face).triangle.edgeVectorAt occurrence.position)

/-- Adopt every original outgoing-ray frame once in the same retained face-major corner order.

The original constructor consumes the actual cached outgoing quadrance and
vector. The stored Corner is the existing occurrence itself, with its actual
face and position fields; no erased edge index or new mesh is reconstructed.
-/
private def referenceFrames : List ReferenceFrame := referenceCache.enumeration.faces.map fun occurrence =>
  ⟨occurrence, referenceCommon.frame occurrence⟩

/-- The completed original frame bank preserves exactly the actual retained corner occurrence order. -/
theorem reference_frames_original : referenceFrames.map (fun entry => entry.1) = referenceCache.enumeration.faces := by
  have original (values : List (Corner triangulated.mesh.triangulation)) :
      (values.map (fun occurrence => (⟨occurrence, referenceCommon.frame occurrence⟩ : ReferenceFrame))).map
        (fun entry => entry.1) = values := by
    induction values with
    | nil => rfl
    | cons head tail retained => exact congrArg (List.cons head) retained
  exact original _

/-- Every same retained corner frame derives its actual normalized coordinate reading from the original corner cache.

The actual frame and both original dissection vectors are retained. The
reading is pointwise; the full signed lift, path, connectors and source
comparison remain distinct obligations.
-/
theorem reference_frames_geometry : ∀ entry ∈ referenceFrames,
    let face := referenceCache.realization.face entry.1.face
    let left := Point.Vector.transform entry.2.map.matrix (face.triangle.edgeVectorAt entry.1.position)
    let right := Point.Vector.transform entry.2.map.matrix (face.triangle.rightVectorAt entry.1.position)
    (referenceCommon.corner entry.1).direction =
      Direction.ofPair ((⟨left.x, left.y⟩ : Pair Rational referenceForm.determinant).conjugate * ⟨right.x, right.y⟩)
        (entry.2.turn_coordinates_nonzero face.positive _ _
          (face.triangle.edgeVectorAt_nonzero entry.1.position)
          (face.triangle.rightVectorAt_nonzero entry.1.position)) := by
  intro entry _
  exact referenceCommon.corner_frame_direction entry.1 entry.2

/-- Each actual corner path retains its same frame occurrence, original edge and independently computed comparison. -/
private abbrev ReferenceCornerPath :=
  (entry : ReferenceFrame) ×
    let face := referenceCache.realization.face entry.1.face
    let left := Point.Vector.transform entry.2.map.matrix (face.triangle.edgeVectorAt entry.1.position)
    let right := Point.Vector.transform entry.2.map.matrix (face.triangle.rightVectorAt entry.1.position)
    (edge : PolynomialEdge) ×
      {comparison : Path.Winding.Comparison edge referenceForm.determinant //
        edge = Segment.segment coordinatePolynomial (⟨left.x, left.y⟩ : Canonical) ⟨right.x, right.y⟩ ∧
          comparison.traversal.turn = referenceCommon.corner entry.1}

/-- Construct one actual affine corner edge and pass that same edge to its genuine finite scanner.

Both frame-coordinate rays are computed once from the original retained
vectors. The same original Corner and Frame are adopted; true orientation
supplies clearance, and the shared signed-sector theorem proves the turn.
-/
private def referenceCornerPath (entry : ReferenceFrame) : ReferenceCornerPath :=
  let face := referenceCache.realization.face entry.1.face
  let left := Point.Vector.transform entry.2.map.matrix (face.triangle.edgeVectorAt entry.1.position)
  let right := Point.Vector.transform entry.2.map.matrix (face.triangle.rightVectorAt entry.1.position)
  let start : Canonical := ⟨left.x, left.y⟩
  let finish : Canonical := ⟨right.x, right.y⟩
  let edge := Segment.segment coordinatePolynomial start finish
  let comparison := entry.2.comparisonOfCorner referenceCommon.positive face.triangle entry.1.position
    (face.triangle.edgeVectorAt entry.1.position) (face.triangle.rightVectorAt entry.1.position)
    rfl rfl start finish rfl rfl edge rfl
  ⟨entry, edge, comparison, rfl, referenceCommon.corner_frame_segment_turn entry.1 entry.2 comparison⟩

/-- Materialize the independent original corner comparisons once in the same retained frame-bank order. -/
private def referenceCornerPaths : List ReferenceCornerPath := referenceFrames.map referenceCornerPath

/-- The independently scanned corner paths retain the same actual original frame occurrences in their original order. -/
theorem reference_corner_paths_original : referenceCornerPaths.map (fun item => item.1) = referenceFrames := by
  have original (values : List ReferenceFrame) :
      (values.map referenceCornerPath).map (fun item => item.1) = values := by
    induction values with
    | nil => rfl
    | cons head tail retained => exact congrArg (List.cons head) retained
  exact original _

/-- Each actual retained corner scan derives its complete signed local corner turn. -/
theorem reference_corner_paths_turn : ∀ item ∈ referenceCornerPaths,
    item.2.2.val.traversal.turn = referenceCommon.corner item.1.1 := by
  intro item _
  exact item.2.2.property.2

/-- Every independent corner scan keeps its actual included-cut endpoint phases and original raw factor four. -/
theorem reference_corner_paths_raw : ∀ item ∈ referenceCornerPaths,
    item.2.1.doubledWinding =
      Path.Winding.quarterPhase item.2.1 item.2.1.stop - Path.Winding.quarterPhase item.2.1 item.2.1.start +
        4 * item.2.2.val.traversal.crossings := by
  intro item _
  exact item.2.2.val.raw_eq

/-- The genuine original corner permutation derives the reference's full lifted Euler turn. -/
theorem reference_turn : referencePath.original.turn =
    Lifted.integerTurns referenceCommon.positive triangulated.mesh.triangulation.eulerCharacteristic :=
  referenceCache.turn

/-- The independently constructed original reference closes at its same positive real source ray. -/
theorem reference_terminal : referencePath.terminal = Direction.one := referenceCache.terminal

/-- The actual reference scanner derives the original active mesh's Euler coefficient. -/
theorem reference_crossings : referencePath.original.crossings = triangulated.mesh.triangulation.eulerCharacteristic :=
  referenceCache.crossings

/-- The same reference retains raw factor four and the independently derived Euler coefficient. -/
theorem reference_raw :
    Purelib.Polynomial.Winding.Polygon.Basic.chainRaw coordinatePolynomial
      (Purelib.Geometry.Rational.Polygon.Turning.point (Direction.one : Direction referenceForm.determinant))
      referencePath.points = 4 * triangulated.mesh.triangulation.eulerCharacteristic := referenceCache.raw

end Reference

/-- Recover the same saved grid's internal cell from genuine opposite original corner geometry.

The original proper parameter box derives directed-occurrence uniqueness.
The actual cancellation constructor supplies the reduced boundary, so the
same checked incidence can return its existing internal slot and both
orientations without a boundary or count hypothesis.
-/
private def neighborSlots (first second : Corner triangulated.mesh.triangulation)
    (opposite : first.edge = second.edge.reverse) :=
  triangulated.incidence.internalOfOpposite global_boundary_reduced
    (Grid.corner_eq_of_edge_eq prepared triangulated.mesh ⟨by decide, by decide⟩ prepared_vertices)
    first second opposite

/-- Derive the original saved internal slot of one actual retained leaf diagonal. -/
private def diagonalSelection (index : Fin prepared.leaves.length) :=
  neighborSlots (Grid.ofLeafCorner prepared triangulated.mesh index ⟨0, 0⟩)
    (Grid.ofLeafCorner prepared triangulated.mesh index ⟨1, 2⟩)
    (Grid.leaf_diagonal_opposite prepared triangulated.mesh prepared_vertices
      triangulated.vertices_nodup index)

/-- One original bounded bank stores the actual internal index and orientation of every same-leaf diagonal. -/
private def diagonalSlots : VectorData (Fin triangulated.mesh.triangulation.internalEdges.length × Bool)
    prepared.leaves.length := vectorOfFn fun index => (diagonalSelection index).val

/-- Both original diagonal corners read their same stored internal slot with opposite original orientations. -/
theorem diagonal_slots_retained (index : Fin prepared.leaves.length) :
    let selected := diagonalSlots index
    triangulated.incidence.slot (Grid.ofLeafCorner prepared triangulated.mesh index ⟨0, 0⟩) =
      .interior selected.1 selected.2 ∧
    triangulated.incidence.slot (Grid.ofLeafCorner prepared triangulated.mesh index ⟨1, 2⟩) =
      .interior selected.1 (!selected.2) := by
  have original : diagonalSlots index = (diagonalSelection index).val := vectorOfFn_apply _ index
  rewrite [original]
  exact (diagonalSelection index).property

/-- The actual same-leaf diagonal scans retain independent opposite full turns, crossings and raw factor four. -/
theorem diagonal_scan_readbacks (index : Fin prepared.leaves.length) :
    let first := Grid.ofLeafCorner prepared triangulated.mesh index ⟨0, 0⟩
    let last := Grid.ofLeafCorner prepared triangulated.mesh index ⟨1, 2⟩
    (Grid.cornerComparison prepared triangulated.mesh first).traversal.crossings +
        (Grid.cornerComparison prepared triangulated.mesh last).traversal.crossings = 0 ∧
      (Grid.cornerComparison prepared triangulated.mesh last).traversal.turn =
        (Grid.cornerComparison prepared triangulated.mesh first).traversal.turn.inverse ∧
      (Grid.cornerPath prepared triangulated.mesh first).doubledWinding +
        (Grid.cornerPath prepared triangulated.mesh last).doubledWinding = 0 :=
  Grid.corner_reversal_readbacks prepared triangulated.mesh prepared_vertices _ _
    (Grid.leaf_diagonal_opposite prepared triangulated.mesh prepared_vertices
      triangulated.vertices_nodup index)

/-- Both original bounded leaf-side occurrences belong to the same retained computed pair bank. -/
private abbrev SidePair :=
  PreparedBoxPartitions.SideOccurrence sideDecomposition.width ×
    PreparedBoxPartitions.SideOccurrence sideDecomposition.width

/-- Actual checked slots of one computed pair retain their same internal index and opposite stored orientations. -/
private abbrev PairSlotReading (pair : SidePair)
    (selected : Fin triangulated.mesh.triangulation.internalEdges.length × Bool) : Prop :=
  triangulated.incidence.slot
      (Grid.boundaryCorner prepared triangulated.mesh
        (Grid.leafIndex prepared sideDecomposition.width_eq pair.1.1) pair.1.2) =
    Slot.interior selected.1 selected.2 ∧
  triangulated.incidence.slot
      (Grid.boundaryCorner prepared triangulated.mesh
        (Grid.leafIndex prepared sideDecomposition.width_eq pair.2.1) pair.2.2) =
    Slot.interior selected.1 (!selected.2)

/-- Derive one actual retained internal-slot reading from the computed pair's genuine original corner reversal. -/
private def pairSelection (entry : {pair : SidePair // pair ∈ sideDecomposition.pairs}) :=
  neighborSlots
    (Grid.boundaryCorner prepared triangulated.mesh
      (Grid.leafIndex prepared sideDecomposition.width_eq entry.val.1.1) entry.val.1.2)
    (Grid.boundaryCorner prepared triangulated.mesh
      (Grid.leafIndex prepared sideDecomposition.width_eq entry.val.2.1) entry.val.2.2)
    (Grid.decomposedPair_corners prepared triangulated.mesh prepared_vertices
      triangulated.vertices_nodup sideDecomposition rfl entry.val entry.property)

/-- One ordered internal-slot bank adopts every actual computed pair once alongside the original outer side banks. -/
private def pairedSlots : List (Fin triangulated.mesh.triangulation.internalEdges.length × Bool) :=
  sideDecomposition.pairs.attach.map (fun entry => (pairSelection entry).val)

/-- The retained computed pair word and saved internal-slot bank have their actual ordered incidence readbacks. -/
theorem paired_slots_retained : List.Forall₂ PairSlotReading sideDecomposition.pairs pairedSlots := by
  let entries := sideDecomposition.pairs.attach
  have ordered : List.Forall₂ PairSlotReading (entries.map Subtype.val)
      (entries.map (fun entry => (pairSelection entry).val)) := by
    induction entries with
    | nil => exact .nil
    | cons entry remaining retained => exact .cons (pairSelection entry).property retained
  change List.Forall₂ PairSlotReading (sideDecomposition.pairs.attach.map Subtype.val) pairedSlots at ordered
  rewrite [Purelib.Data.List.attach_map_subtype_val] at ordered
  exact ordered

/-- Every computed pair retains the original independent full-turn, crossing and raw-factor-four reversal readings. -/
theorem computed_pair_scan_readbacks (entry : {pair : SidePair // pair ∈ sideDecomposition.pairs}) :
    let first := Grid.boundaryCorner prepared triangulated.mesh
      (Grid.leafIndex prepared sideDecomposition.width_eq entry.val.1.1) entry.val.1.2
    let second := Grid.boundaryCorner prepared triangulated.mesh
      (Grid.leafIndex prepared sideDecomposition.width_eq entry.val.2.1) entry.val.2.2
    (Grid.cornerComparison prepared triangulated.mesh first).traversal.crossings +
        (Grid.cornerComparison prepared triangulated.mesh second).traversal.crossings = 0 ∧
      (Grid.cornerComparison prepared triangulated.mesh second).traversal.turn =
        (Grid.cornerComparison prepared triangulated.mesh first).traversal.turn.inverse ∧
      (Grid.cornerPath prepared triangulated.mesh first).doubledWinding +
        (Grid.cornerPath prepared triangulated.mesh second).doubledWinding = 0 :=
  Grid.corner_reversal_readbacks prepared triangulated.mesh prepared_vertices _ _
    (Grid.decomposedPair_corners prepared triangulated.mesh prepared_vertices
      triangulated.vertices_nodup sideDecomposition rfl entry.val entry.property)

/-- The geometric pair adopter returns the original saved internal index and its original forward orientation. -/
theorem internal_slots_retained (index : Fin triangulated.mesh.triangulation.internalEdges.length) :
    let checked := triangulated.incidence
    (neighborSlots (checked.corner (.interior index false)) (checked.corner (.interior index true))
      (by rewrite [checked.corner_edge, checked.corner_edge]; rfl)).val = (index, false) := by
  let checked := triangulated.incidence
  have opposite : (checked.corner (.interior index false)).edge =
      (checked.corner (.interior index true)).edge.reverse := by
    rewrite [checked.corner_edge, checked.corner_edge]
    rfl
  have same := (checked.slot_corner (.interior index false)).symm.trans
    (neighborSlots (checked.corner (.interior index false)) (checked.corner (.interior index true)) opposite).property.1
  have fields := Slot.interior.inj same
  exact Prod.ext fields.1.symm fields.2.symm

/-- Each actual internal grid pair retains opposite original scan readings, including its full turn and raw phase.

The same saved global comparison bank is read at both genuine incidence
slots. The independently retained leaf scans are identified through their
original cache readbacks, while actual mesh reversal supplies the geometric
relation; no count or winding equality is an input.
-/
theorem internal_scan_readbacks (index : Fin triangulated.mesh.triangulation.internalEdges.length) :
    (Path.Filling.comparison globalComparisons (.interior index false)).traversal.crossings +
        (Path.Filling.comparison globalComparisons (.interior index true)).traversal.crossings = 0 ∧
      (Path.Filling.comparison globalComparisons (.interior index true)).traversal.turn =
        (Path.Filling.comparison globalComparisons (.interior index false)).traversal.turn.inverse ∧
      (Path.Filling.path globalPaths (.interior index false)).doubledWinding +
        (Path.Filling.path globalPaths (.interior index true)).doubledWinding = 0 := by
  let checked := triangulated.incidence
  have opposite : (checked.corner (.interior index false)).edge =
      (checked.corner (.interior index true)).edge.reverse := by
    rewrite [checked.corner_edge, checked.corner_edge]
    rfl
  have reversed := Grid.corner_reversal_readbacks prepared triangulated.mesh prepared_vertices
    (checked.corner (.interior index false)) (checked.corner (.interior index true)) opposite
  have forward := Grid.comparison_readbacks prepared triangulated.mesh triangulated.gluing globalPaths
    (Grid.pathsOfMesh_original prepared triangulated.mesh triangulated.gluing) globalComparisons
    global_scans_retained (Slot.interior index false).code
  have backward := Grid.comparison_readbacks prepared triangulated.mesh triangulated.gluing globalPaths
    (Grid.pathsOfMesh_original prepared triangulated.mesh triangulated.gluing) globalComparisons
    global_scans_retained (Slot.interior index true).code
  have firstPath : Path.Filling.path globalPaths (.interior index false) =
      Grid.cornerPath prepared triangulated.mesh (checked.corner (.interior index false)) :=
    Grid.pathsOfMesh_original prepared triangulated.mesh triangulated.gluing (Slot.interior index false).code
  have secondPath : Path.Filling.path globalPaths (.interior index true) =
      Grid.cornerPath prepared triangulated.mesh (checked.corner (.interior index true)) :=
    Grid.pathsOfMesh_original prepared triangulated.mesh triangulated.gluing (Slot.interior index true).code
  dsimp only [Path.Filling.comparison]
  constructor
  · rewrite [forward.2.2, backward.2.2]
    exact reversed.1
  constructor
  · exact backward.2.1.trans (reversed.2.1.trans
      (congrArg (fun turn : Lifted (1 : Rational) => turn.inverse) forward.2.1).symm)
  · rewrite [firstPath, secondPath]
    exact reversed.2.2

/-- Genuine vertical sibling sides retain equal endpoint images under the same original nonconstant frame tables.

Both actual child banks use the original prepared depth. The equality
comes from their true dyadic endpoints before applying the retained
image; it does not assume a scan, source or boundary-count equation.
-/
theorem vertical_sibling_images :
    let first := PreparedBoxPartitions.child box false false
    let second := PreparedBoxPartitions.child box true false
    (PreparedBoxPartitions.boundaryIndices prepared.actualDepth first 1).map (fun index =>
      let leaf := (PreparedBoxPartitions.cells prepared.actualDepth first)[index.val]'index.isLt
      (Grid.image (polynomials 0) (polynomials 1) (Corners.sideStart leaf 1),
        Grid.image (polynomials 0) (polynomials 1) (Corners.sideFinish leaf 1))) =
    (PreparedBoxPartitions.boundaryIndices prepared.actualDepth second 3).reverse.map (fun index =>
      let leaf := (PreparedBoxPartitions.cells prepared.actualDepth second)[index.val]'index.isLt
      (Grid.image (polynomials 0) (polynomials 1) (Corners.sideFinish leaf 3),
        Grid.image (polynomials 0) (polynomials 1) (Corners.sideStart leaf 3))) := by
  have shared := PreparedBoxPartitions.boundary_vertical_reversed prepared.actualDepth
    (PreparedBoxPartitions.child box false false) (PreparedBoxPartitions.child box true false) rfl rfl rfl
  have actual := congrArg (fun values => values.map (fun endpoints : Canonical × Canonical =>
    (Grid.image (polynomials 0) (polynomials 1) endpoints.1,
      Grid.image (polynomials 0) (polynomials 1) endpoints.2))) shared
  rewrite [Map.map_map, Map.map_map] at actual
  exact actual

/-- Genuine horizontal sibling sides retain reversed endpoint images under those same original frame tables.

The actual upper and lower side orders are opposite. Their original
uniform widths and endpoint chains derive the relation before the
nonconstant polynomial image is read, retaining the signed orientation.
-/
theorem horizontal_sibling_images :
    let first := PreparedBoxPartitions.child box false false
    let second := PreparedBoxPartitions.child box false true
    (PreparedBoxPartitions.boundaryIndices prepared.actualDepth first 2).map (fun index =>
      let leaf := (PreparedBoxPartitions.cells prepared.actualDepth first)[index.val]'index.isLt
      (Grid.image (polynomials 0) (polynomials 1) (Corners.sideStart leaf 2),
        Grid.image (polynomials 0) (polynomials 1) (Corners.sideFinish leaf 2))) =
    (PreparedBoxPartitions.boundaryIndices prepared.actualDepth second 0).reverse.map (fun index =>
      let leaf := (PreparedBoxPartitions.cells prepared.actualDepth second)[index.val]'index.isLt
      (Grid.image (polynomials 0) (polynomials 1) (Corners.sideFinish leaf 0),
        Grid.image (polynomials 0) (polynomials 1) (Corners.sideStart leaf 0))) := by
  have shared := PreparedBoxPartitions.boundary_horizontal_reversed prepared.actualDepth
    (PreparedBoxPartitions.child box false false) (PreparedBoxPartitions.child box false true) rfl rfl rfl
  have actual := congrArg (fun values => values.map (fun endpoints : Canonical × Canonical =>
    (Grid.image (polynomials 0) (polynomials 1) endpoints.1,
      Grid.image (polynomials 0) (polynomials 1) endpoints.2))) shared
  rewrite [Map.map_map, Map.map_map] at actual
  exact actual

/-- An actually selected boundary occurrence returns the same original retained physical polynomial. -/
theorem boundary_paths_retained (side : Fin 4) (entry : {index // index ∈ boundaryIndices side}) :
    Path.Filling.path globalPaths (.boundary (boundarySelection side entry).val) =
      Grid.boundaryPath prepared side entry.val :=
  Grid.boundarySlot_path prepared triangulated.mesh triangulated.incidence globalPaths
    (Grid.pathsOfMesh_original prepared triangulated.mesh triangulated.gluing)
    side entry.val (boundarySelection side entry).val (boundarySelection side entry).property

/-- An actually selected boundary occurrence retains its same complete independent original leaf-side scan. -/
theorem boundary_comparisons_retained (side : Fin 4) (entry : {index // index ∈ boundaryIndices side}) :
    HEq (Path.Filling.comparison globalComparisons (.boundary (boundarySelection side entry).val))
      (Grid.boundaryComparison prepared side entry.val) :=
  Grid.boundarySlot_comparison prepared triangulated.mesh triangulated.incidence globalPaths
    globalComparisons global_scans_retained side entry.val
    (boundarySelection side entry).val (boundarySelection side entry).property

/-- Genuine whole-face geometry and actual reverse incidence derive the SAME retained global boundary turn zero. -/
theorem global_turn :
    Lifted.sum (by decide : (0 : Rational) < 1)
      (fun slot => (Path.Filling.comparison globalComparisons slot).traversal.turn)
      (Slot.boundaryOccurrences triangulated.mesh.triangulation) =
        Lifted.zero (by decide : (0 : Rational) < 1) :=
  Grid.boundary_turn_zero prepared triangulated.mesh triangulated.gluing
    triangulated.incidence globalPaths
    (Grid.pathsOfMesh_original prepared triangulated.mesh triangulated.gluing)
    globalComparisons global_scans_retained prepared_vertices

/-- All four actual whole moving-frame sides have zero full turn from the same retained filled grid.

Their independent scans remain distinct from the leaf scans. Actual
physical restrictions and original occurrence sewing derive the result;
no boundary count or reference Euler value is supplied.
-/
theorem whole_side_turn_zero :
    Lifted.sum (by decide : (0 : Rational) < 1)
      (fun side : Fin 4 => (Path.Filling.comparison parentComparisons (Grid.sideSlot side)).traversal.turn)
      (List.ofFn (fun side : Fin 4 => side)) = Lifted.zero (by decide) :=
  Grid.boundary_whole_turn_zero prepared triangulated.mesh triangulated.gluing
    triangulated.incidence globalPaths
    (Grid.pathsOfMesh_original prepared triangulated.mesh triangulated.gluing)
    globalComparisons global_scans_retained ⟨by decide, by decide⟩ prepared_vertices
    triangulated.vertices_nodup global_boundary_reduced sideDecomposition rfl boundaryIndices rfl
    boundarySlots boundary_slots_retained (fun side => Path.Filling.path parentPaths (Grid.sideSlot side))
    (fun side => .inl (Path.Filling.comparison parentComparisons (Grid.sideSlot side)))
    (fun side => parent_unit (Grid.sideSlot side))
    (fun side => Grid.side_value box parentParameters parentPaths rfl parent_realized side)

/-- The SAME actual global polynomial occurrence bank retains its derived raw factor-four boundary cancellation. -/
theorem global_raw :
    FiniteSum.Fin.sumFin
      (fun index => (Path.Filling.path globalPaths (.boundary index)).doubledWinding) = 0 :=
  Grid.boundary_raw_zero prepared triangulated.mesh triangulated.gluing
    triangulated.incidence globalPaths
    (Grid.pathsOfMesh_original prepared triangulated.mesh triangulated.gluing)
    globalComparisons global_scans_retained prepared_vertices

/-- Every actual retained active vertex uses the same original metric differential, moving frame and physical tangent.

The original mesh supplies the genuine parameter point. Its source leaf
bank and independently scanned paths remain the same prepared parent;
this readback neither assigns an Euler value nor replaces any scan.
-/
theorem triangulated_frame (vertex : Fin triangulated.mesh.vertices.length)
    (data : Field.Differential metric
      (⟨(triangulated.mesh.coordinate vertex).im,
        ((triangulated.mesh.coordinate vertex).im ^ 2 - (triangulated.mesh.coordinate vertex).im) / 2⟩ : Point Rational)
      (admitted _))
    (frame : Gram.Frame data.form (factor.parameterMap data)
      (⟨1, (triangulated.mesh.coordinate vertex).re * (triangulated.mesh.coordinate vertex).im⟩ : Point Rational)) :
    Point.Vector.transform frame.map.matrix
      (⟨(baseTangent.point (triangulated.mesh.coordinate vertex).im).re,
        (baseTangent.point (triangulated.mesh.coordinate vertex).im).im⟩ : Point Rational) =
      Grid.image (polynomials 0) (polynomials 1) (triangulated.mesh.coordinate vertex) :=
  actual_frame (triangulated.mesh.coordinate vertex) data frame

end CoefficientGrid

namespace Physical

open Purelib.Data.Gaussian.Cast (ofCoordinate_re ofCoordinate_im)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Data.Rat.Fraction.Order.Field (div_pos_direct)
open Purelib.Data.Gaussian.Basic (add_re add_im mul_re mul_im sub_re sub_im)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Data.Rat.Bounds
open Purelib.Geometry.Rational

/-- The physical-coordinate moving frame has the same actual anisotropic metric and axis `(1,XY)`. -/
private def matrix (point : Canonical) : Matrix2 Rational :=
  let radial := 1 + point.re ^ 2
  ⟨radial ^ 2, point.re * point.im, -radial * point.re * point.im, radial⟩

/-- Every supplied original frame at this actual physical point reads that same coefficient matrix. -/
private theorem frame_matrix (point : Canonical)
    (data : Field.Differential metric (⟨point.re, point.im⟩ : Point Rational) (admitted _))
    (frame : Gram.Frame data.form (factor.parameterMap data) (⟨1, point.re * point.im⟩ : Point Rational)) :
    frame.map.matrix = matrix point := by
  have first := congrArg (fun form : Gram Rational => form.matrix.a) (data.form_eq.trans (metric_form _))
  have mixed := congrArg (fun form : Gram Rational => form.matrix.b) (data.form_eq.trans (metric_form _))
  have other := congrArg (fun form : Gram Rational => form.matrix.c) (data.form_eq.trans (metric_form _))
  have last := congrArg (fun form : Gram Rational => form.matrix.d) (data.form_eq.trans (metric_form _))
  change data.form.matrix.a = (1 + point.re ^ 2) ^ 2 at first
  change data.form.matrix.b = 0 at mixed
  change data.form.matrix.c = 0 at other
  change data.form.matrix.d = 1 at last
  have densityReading : (factor.parameterMap data).factor = 1 + point.re ^ 2 := density_value _
  rewrite [frame.map_eq]
  apply Matrix2.ext <;> dsimp only [Gram.Frame.coordinateMatrix, matrix]
  all_goals simp only [first, mixed, other, last, densityReading]
  all_goals ring1

/-- Interpolate actual physical frame coordinates from the original untransformed vector. -/
private def image (point : Canonical) (vector : Point Rational) (scale : Rational) : Point Rational :=
  let target := Point.Vector.transform (matrix point) vector
  ⟨vector.x + scale * (target.x - vector.x), vector.y + scale * (target.y - vector.y)⟩

/-- The same physical interpolation reads the original matrix interpolation on its retained vector. -/
private theorem image_interpolation (point : Canonical) (vector : Point Rational) (scale : Rational) :
    image point vector scale = Point.Vector.transform (Matrix2.identityInterpolation (matrix point) scale) vector := by
  apply Point.ext
  all_goals
    dsimp only [image, Point.Vector.transform, Matrix2.identityInterpolation, Matrix2.add,
      Matrix2.scalarScale, Matrix2.identity]
    ring1

/-- The actual retained small physical box controls both coordinates independently. -/
private def box : Box := ⟨0, 1 / 8, 0, 1 / 8, by decide, by decide⟩

/-- Closed rational bounds for the original retained frame coefficients. -/
private theorem constants :
    (65 / 64 : Rational) ^ 2 ≤ 17 / 16 ∧ (65 / 64 : Rational) * (1 / 64) ≤ 1 / 16 ∧
      (1 / 64 : Rational) ≤ 1 / 16 ∧ 4 * (1 / 16 : Rational) ^ 2 = 1 / 64 ∧
      (1 / 64 : Rational) < 1 / 16 := by
  change (((65 : Nat) : Rational) / ((64 : Nat) : Rational)) ^ 2 ≤
      ((17 : Nat) : Rational) / ((16 : Nat) : Rational) ∧
    (((65 : Nat) : Rational) / ((64 : Nat) : Rational)) *
      (((1 : Nat) : Rational) / ((64 : Nat) : Rational)) ≤
        ((1 : Nat) : Rational) / ((16 : Nat) : Rational) ∧
    (((1 : Nat) : Rational) / ((64 : Nat) : Rational)) ≤
      ((1 : Nat) : Rational) / ((16 : Nat) : Rational) ∧
    ((4 : Nat) : Rational) * (((1 : Nat) : Rational) / ((16 : Nat) : Rational)) ^ 2 =
      ((1 : Nat) : Rational) / ((64 : Nat) : Rational) ∧
    (((1 : Nat) : Rational) / ((64 : Nat) : Rational)) <
      ((1 : Nat) : Rational) / ((16 : Nat) : Rational)
  rewrite [natCast_eq_fromInt 1, natCast_eq_fromInt 4, natCast_eq_fromInt 16,
    natCast_eq_fromInt 17, natCast_eq_fromInt 64, natCast_eq_fromInt 65]
  decide

/-- Every actual entry of the physical frame's displacement from identity has square at most `1/256`. -/
private theorem coefficient_bounds (point : Canonical) (inside : box.Contains point) :
    ((matrix point).a - 1) ^ 2 + (matrix point).b ^ 2 + (matrix point).c ^ 2 +
      ((matrix point).d - 1) ^ 2 ≤ 1 / 64 := by
  change 0 ≤ point.re ∧ point.re ≤ 1 / 8 ∧ 0 ≤ point.im ∧ point.im ≤ 1 / 8 at inside
  have square := Arithmetic.mul_le_mul_direct inside.2.1 inside.2.1 inside.1
    (by decide : (0 : Rational) ≤ 1 / 8)
  have squareUpper : point.re ^ 2 ≤ 1 / 64 :=
    (show point.re ^ 2 = point.re * point.re by ring1).trans_le
      (square.trans_eq numerical_bounds.1)
  have radialLower : (1 : Rational) ≤ 1 + point.re ^ 2 :=
    (show (1 : Rational) = 1 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) (Arithmetic.sq_nonneg_direct _))
  have radialNonnegative : 0 ≤ 1 + point.re ^ 2 := (by decide : (0 : Rational) ≤ 1).trans radialLower
  have radialUpper : 1 + point.re ^ 2 ≤ 65 / 64 :=
    (Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) squareUpper).trans_eq numerical_bounds.2.1
  have radialSquareLower : (1 : Rational) ≤ (1 + point.re ^ 2) ^ 2 :=
    (show (1 : Rational) = 1 * 1 by decide).trans_le
      ((Arithmetic.mul_le_mul_direct radialLower radialLower (by decide) radialNonnegative).trans_eq (by ring1))
  have radialSquareUpper : (1 + point.re ^ 2) ^ 2 ≤ 17 / 16 :=
    ((show (1 + point.re ^ 2) ^ 2 = (1 + point.re ^ 2) * (1 + point.re ^ 2) by ring1).trans_le
      (Arithmetic.mul_le_mul_direct radialUpper radialUpper radialNonnegative numerical_bounds.2.2.1)).trans
        ((show (65 / 64 : Rational) * (65 / 64) = (65 / 64 : Rational) ^ 2 by ring1).trans_le constants.1)
  have productNonnegative := Arithmetic.mul_nonneg_direct inside.1 inside.2.2.1
  have productUpper : point.re * point.im ≤ 1 / 64 :=
    (Arithmetic.mul_le_mul_direct inside.2.1 inside.2.2.2 inside.2.2.1 (by decide : (0 : Rational) ≤ 1 / 8)).trans_eq
      numerical_bounds.1
  have mixedUpper : (1 + point.re ^ 2) * (point.re * point.im) ≤ 1 / 16 :=
    (Arithmetic.mul_le_mul_direct radialUpper productUpper productNonnegative
      numerical_bounds.2.2.1).trans constants.2.1
  have aLower : -(1 / 16 : Rational) ≤ (1 + point.re ^ 2) ^ 2 - 1 :=
    (by decide : -(1 / 16 : Rational) ≤ 0).trans (Arithmetic.sub_nonneg_direct radialSquareLower)
  have aUpper : (1 + point.re ^ 2) ^ 2 - 1 ≤ 1 / 16 :=
    (Arithmetic.sub_le_sub_right_direct radialSquareUpper 1).trans_eq (by decide)
  have bLower : -(1 / 16 : Rational) ≤ point.re * point.im :=
    (by decide : -(1 / 16 : Rational) ≤ 0).trans productNonnegative
  have bUpper : point.re * point.im ≤ 1 / 16 := productUpper.trans constants.2.2.1
  have cLower : -(1 / 16 : Rational) ≤ -(1 + point.re ^ 2) * point.re * point.im :=
    (Arithmetic.neg_le_neg_direct mixedUpper).trans_eq (by ring1)
  have cUpper : -(1 + point.re ^ 2) * point.re * point.im ≤ 1 / 16 :=
    ((show -(1 + point.re ^ 2) * point.re * point.im = -((1 + point.re ^ 2) * (point.re * point.im)) by
      ring1).trans_le (Arithmetic.neg_le_neg_direct
        (Arithmetic.mul_nonneg_direct radialNonnegative productNonnegative))).trans (by decide)
  have dLower : -(1 / 16 : Rational) ≤ (1 + point.re ^ 2) - 1 :=
    (by decide : -(1 / 16 : Rational) ≤ 0).trans (Arithmetic.sub_nonneg_direct radialLower)
  have dUpper : (1 + point.re ^ 2) - 1 ≤ 1 / 16 :=
    (show (1 + point.re ^ 2) - 1 = point.re ^ 2 by ring1).trans_le (squareUpper.trans constants.2.2.1)
  have paid := Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct (Square.square_le_of_two_sided aLower aUpper)
        (Square.square_le_of_two_sided bLower bUpper))
      (Square.square_le_of_two_sided cLower cUpper))
    (Square.square_le_of_two_sided dLower dUpper)
  exact paid.trans_eq ((show (1 / 16 : Rational) ^ 2 + (1 / 16 : Rational) ^ 2 +
    (1 / 16 : Rational) ^ 2 + (1 / 16 : Rational) ^ 2 = 4 * (1 / 16 : Rational) ^ 2 by ring1).trans
      constants.2.2.2.1)

/-- The genuine moving physical frame and every actual interpolation stay inside the same original pivot budget. -/
private theorem image_near (point : Canonical) (vector : Point Rational) (scale : Rational)
    (inside : box.Contains point) (scaleInside : 0 ≤ scale ∧ scale ≤ 1) :
    ((image point vector scale).x - vector.x) ^ 2 + ((image point vector scale).y - vector.y) ^ 2 ≤
      (1 / 64 : Rational) * (vector.x ^ 2 + vector.y ^ 2) := by
  have reading := congrArg (fun target : Point Rational =>
    (target.x - vector.x) ^ 2 + (target.y - vector.y) ^ 2) (image_interpolation point vector scale)
  exact reading.trans_le (Matrix2.identityInterpolation_displacement_sq_le (matrix point) vector scale
    (1 / 64) scaleInside (coefficient_bounds point inside))

/-- The original physical interpolation starts at the supplied actual vector. -/
private theorem image_zero (point : Canonical) (vector : Point Rational) : image point vector 0 = vector := by
  apply Point.ext <;> dsimp only [image] <;> ring1

/-- The original physical interpolation ends at the same supplied frame's actual matrix action. -/
private theorem image_one (point : Canonical) (vector : Point Rational) :
    image point vector 1 = Point.Vector.transform (matrix point) vector := by
  apply Point.ext <;> dsimp only [image] <;> ring1

/-- A nonzero actual tangent has a strictly positive original sum of coordinate squares. -/
private theorem vector_positive (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    0 < vector.x ^ 2 + vector.y ^ 2 := by
  by_cases horizontal : vector.x = 0
  · have vertical : vector.y ≠ 0 := by
      intro zero
      exact nonzero (Point.ext horizontal zero)
    exact Square.sum_sq_pos_of_ne_zero (Or.inr vertical)
  · exact Square.sum_sq_pos_of_ne_zero (Or.inl horizontal)

/-- The actual physical interpolation has a strict original quarter-floor displacement budget. -/
private theorem image_near_strict (point : Canonical) (vector : Point Rational) (scale : Rational)
    (nonzero : vector ≠ ⟨0, 0⟩) (inside : box.Contains point) (scaleInside : 0 ≤ scale ∧ scale ≤ 1) :
    ((image point vector scale).x - vector.x) ^ 2 + ((image point vector scale).y - vector.y) ^ 2 <
      (vector.x ^ 2 + vector.y ^ 2) / 4 := by
  have strict := Arithmetic.mul_lt_mul_of_pos_right_direct
    (constants.2.2.2.2.trans (by decide : (1 / 16 : Rational) < 1 / 4))
      (vector_positive vector nonzero)
  exact (image_near point vector scale inside scaleInside).trans_lt
    (strict.trans_eq (by
      change (1 / 4 : Rational) * (vector.x ^ 2 + vector.y ^ 2) =
        (vector.x ^ 2 + vector.y ^ 2) * (4 : Rational)⁻¹
      exact (mul_comm _ _).trans (congrArg (fun coefficient : Rational =>
        (vector.x ^ 2 + vector.y ^ 2) * coefficient) (by decide : (1 / 4 : Rational) = (4 : Rational)⁻¹))))

/-- The original affine point operation retains the two actual corner rays at its rational parameter. -/
private def cornerVector (left right : Point Rational) (time : Rational) : Point Rational :=
  Point.Affine.affineCombination (1 - time) left time right

/-- Restrict the actual physical frame interpolation along its retained original affine physical edge.

The two independent sparse coordinates are the frame interpolation and
edge parameter. Both physical endpoint coordinates and the actual
supplied tangent are cached before any of the six edge producers runs.
-/
private def polynomials (first last : Canonical) (vector : Point Rational) : VectorData (Sparse Rational 2) 2 :=
  let scale := Sparse.atom (0 : Fin 2)
  let time := Sparse.atom (1 : Fin 2)
  let x := Sparse.add (Sparse.constant first.re) (Sparse.mul time (Sparse.constant (last.re - first.re)))
  let y := Sparse.add (Sparse.constant first.im) (Sparse.mul time (Sparse.constant (last.im - first.im)))
  let radial := Sparse.add (Sparse.constant 1) (Sparse.mul x x)
  let axis := Sparse.mul x y
  let left := Sparse.constant vector.x
  let right := Sparse.constant vector.y
  let horizontal := Sparse.add (Sparse.mul (Sparse.mul radial radial) left) (Sparse.mul axis right)
  let vertical := Sparse.add (Sparse.neg (Sparse.mul (Sparse.mul radial axis) left)) (Sparse.mul radial right)
  .cons (Sparse.add left (Sparse.mul scale (Sparse.sub horizontal left)))
    (.cons (Sparse.add right (Sparse.mul scale (Sparse.sub vertical right))) .nil)

/-- Both retained original sparse coordinate tables read the genuine physical point and frame interpolation. -/
private theorem polynomials_image (first last : Canonical) (vector : Point Rational) (point : Canonical) :
    Grid.image (polynomials first last vector 0) (polynomials first last vector 1) point =
      image (Affine.line first (last - first) point.im) vector point.re := by
  apply Point.ext
  all_goals
    dsimp only [Grid.image, polynomials, Purelib.Data.Vector.get]
    repeat first
      | rewrite [Sparse.eval_sub]
      | rewrite [Sparse.eval_mul]
      | rewrite [Sparse.eval_add]
      | rewrite [Sparse.eval_neg]
      | rewrite [Sparse.eval_constant]
      | rewrite [Sparse.eval_atom]
      | rewrite [Point.environment_zero]
      | rewrite [Point.environment_one]
    dsimp only [image, matrix, Point.Vector.transform]
    simp only [Affine.line, add_re, add_im,
      mul_re, mul_im,
      sub_re, sub_im,
      Purelib.Data.Gaussian.Cast.ofCoordinate_re, Purelib.Data.Gaussian.Cast.ofCoordinate_im]
    ring1

/-- The actual interpolation rectangle retains both complete unit parameter intervals. -/
private def parameterBox : Box := ⟨0, 1, 0, 1, by decide, by decide⟩

/-- The same supplied coefficient pair retains the exact original leaf data and its literal polynomial provenance. -/
private abbrev Strip (first last : Canonical) (vector : Point Rational) :=
  (coefficients : VectorData (Sparse Rational 2) 2) ×
    {data : Grid.LeafData (coefficients 0) (coefficients 1) parameterBox (vector.x ^ 2 + vector.y ^ 2) //
      coefficients = polynomials first last vector ∧ data.vertices = Grid.vertices parameterBox}

/-- Materialize the actual six original strip occurrences and independent scans once.

The original nonzero physical tangent and actual endpoint containment
supply a genuine whole-strip displacement bound. Original pivot products,
endpoint readbacks and the cached reversed diagonal certify the same
existing two-triangle filling; no winding or Euler reading is supplied.
-/
private def strip (first last : Canonical) (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (firstInside : box.Contains first) (lastInside : box.Contains last) : Strip first last vector :=
  let coefficients := polynomials first last vector
  let floor := vector.x ^ 2 + vector.y ^ 2
  have positive : 0 < floor := vector_positive vector nonzero
  have realized : Grid.Matrix.Strip.Realization
      (fun time => matrix (Affine.line first (last - first) time)) vector coefficients := by
    intro point
    exact (polynomials_image first last vector point).trans
      (image_interpolation (Affine.line first (last - first) point.im) vector point.re)
  have bounded (point : Canonical) (inside : parameterBox.Contains point) :
      let frame := matrix (Affine.line first (last - first) point.im)
      (frame.a - 1) ^ 2 + frame.b ^ 2 + frame.c ^ 2 + (frame.d - 1) ^ 2 ≤ 1 / 64 :=
    coefficient_bounds _ (Box.contains_line firstInside lastInside inside.2.2)
  let retained := Grid.Matrix.Strip.prepare parameterBox
    (fun time => matrix (Affine.line first (last - first) time)) vector coefficients realized floor rfl positive
    rfl (Basic.le_refl _) (1 / 64) bounded
    (constants.2.2.2.2.trans (by decide : (1 / 16 : Rational) < 1 / 4))
  ⟨coefficients, retained.val, rfl, retained.property⟩

open CoefficientGrid
open Purelib.Geometry.Surfaces.Triangulation (FaceData)

/-- The same original reference dissection vector is the genuine outgoing physical mesh displacement. -/
private theorem edge_vector (entry : ReferenceFrame) :
    (referenceCache.realization.face entry.1.face).triangle.edgeVectorAt entry.1.position =
      Point.Vector.displacement
        (⟨(triangulated.mesh.coordinate entry.1.edge.start).re,
          (triangulated.mesh.coordinate entry.1.edge.start).im⟩ : Point Rational)
        ⟨(triangulated.mesh.coordinate entry.1.edge.finish).re,
          (triangulated.mesh.coordinate entry.1.edge.finish).im⟩ := by
  exact (referenceCache.edgeVector_eq entry.1).trans
    (congrArg₂ Point.Vector.displacement (reference_position entry.1.vertex)
      (reference_position entry.1.next.vertex))

set_option genInjectivity false in
/-- Each same retained corner keeps its original endpoint coordinates, tangent cache and complete physical strip. -/
private structure TangentStrip where
  /-- The retained reference frame occurrence. -/
  entry : ReferenceFrame
  /-- The start and finish endpoint coordinates of the mesh edge. -/
  endpoints : Canonical × Canonical
  /-- The cached physical tangent vector at this corner. -/
  vector : Point Rational
  /-- The retained physical strip spanning the endpoints along the cached vector. -/
  strip : Strip endpoints.1 endpoints.2 vector
  /-- Proof that the start endpoint matches the mesh start coordinate. -/
  start_eq : endpoints.1 = triangulated.mesh.coordinate entry.1.edge.start
  /-- Proof that the finish endpoint matches the mesh finish coordinate. -/
  finish_eq : endpoints.2 = triangulated.mesh.coordinate entry.1.edge.finish
  /-- Proof that the cached vector matches the face triangle's edge vector. -/
  vector_eq : vector = (referenceCache.realization.face entry.1.face).triangle.edgeVectorAt entry.1.position

/-- Build the genuine physical-frame strip on one original mesh occurrence, adopting its same cached tangent. -/
private def tangentStrip (entry : ReferenceFrame) : TangentStrip :=
  let face := referenceCache.realization.face entry.1.face
  let vector := face.triangle.edgeVectorAt entry.1.position
  let first := triangulated.mesh.coordinate entry.1.edge.start
  let last := triangulated.mesh.coordinate entry.1.edge.finish
  let retained := strip first last vector (face.triangle.edgeVectorAt_nonzero entry.1.position)
    (Grid.corner_inside CoefficientGrid.prepared triangulated.mesh prepared_vertices entry.1)
    (Grid.corner_inside CoefficientGrid.prepared triangulated.mesh prepared_vertices entry.1.next)
  { entry := entry
    endpoints := (first, last)
    vector := vector
    strip := retained
    start_eq := rfl
    finish_eq := rfl
    vector_eq := rfl }

/-- Materialize actual physical tangent strips once in the same retained reference occurrence order. -/
private def tangentStrips : List TangentStrip := referenceFrames.map tangentStrip

/-- The actual physical strip family retains every original complete frame/corner entry in its original order. -/
theorem tangent_strips_original : tangentStrips.map (fun item => item.entry) = referenceFrames := by
  have original (values : List ReferenceFrame) :
      (values.map tangentStrip).map (fun item => item.entry) = values := by
    induction values with
    | nil => rfl
    | cons head tail retained => exact congrArg (List.cons head) retained
  exact original _

/-- Every actual retained tangent strip derives signed cancellation with both original endpoint connectors present. -/
theorem tangent_strip_turns : ∀ item ∈ tangentStrips,
    Lifted.sum (by decide : (0 : Rational) < 1)
      (fun slot => (Path.Filling.comparison item.strip.2.val.originalComparisons slot).traversal.turn)
      (Slot.boundaryOccurrences Quadrilateral.disk) = Lifted.zero (by decide) := by
  intro item _
  exact Grid.leaf_turn_zero item.strip.2.val

/-- The supplied actual strip coordinates read their same retained varying frame family everywhere. -/
private theorem strip_realized (first last : Canonical) (vector : Point Rational)
    (retained : Strip first last vector) :
    Grid.Matrix.Strip.Realization (fun time => matrix (Affine.line first (last - first) time)) vector retained.1 := by
  intro point
  have original := congrArg (fun coordinates : VectorData (Sparse Rational 2) 2 =>
    Grid.image (coordinates 0) (coordinates 1) point) retained.2.property.1
  exact original.trans ((polynomials_image first last vector point).trans
    (image_interpolation (Affine.line first (last - first) point.im) vector point.re))

/-- The same retained physical strip's forward side is the original matrix action along its actual physical edge. -/
private theorem strip_physical_value (first last : Canonical) (vector : Point Rational)
    (retained : Strip first last vector) (time : Rational) :
    Path.value (Path.Filling.path retained.2.val.originalPaths (.boundary ⟨3, by decide⟩)) (1 : Rational) time =
      let target := Point.Vector.transform (matrix (Affine.line first (last - first) time)) vector
      (⟨target.x, target.y⟩ : Pair Rational 1) := by
  have actual := Grid.Matrix.Strip.physical_value (strip_realized first last vector retained)
    retained.2.val retained.2.property.2 rfl time
  have parameter : parameterBox.yLower + time * (parameterBox.yUpper - parameterBox.yLower) = time := by
    change 0 + time * (1 - 0) = time
    ring1
  exact actual.trans (congrArg (fun value : Rational =>
    let target := Point.Vector.transform (matrix (Affine.line first (last - first) value)) vector
    (⟨target.x, target.y⟩ : Pair Rational 1)) parameter)

/-- Select the original forward initial or reverse final connector occurrence of one retained strip. -/
private def connectorSlot (reversed : Bool) : Slot Quadrilateral.disk :=
  .boundary (if reversed then ⟨0, by decide⟩ else ⟨2, by decide⟩)

/-- Both retained connector occurrences keep the original unit parameter endpoints. -/
private theorem strip_connector_unit (first last : Canonical) (vector : Point Rational)
    (retained : Strip first last vector) (reversed : Bool) :
    (Path.Filling.path retained.2.val.originalPaths (connectorSlot reversed)).start = 0 ∧
      (Path.Filling.path retained.2.val.originalPaths (connectorSlot reversed)).stop = 1 :=
  retained.2.val.law.2.1 (connectorSlot reversed)

/-- The same independently scanned connector is the actual affine interpolation at its retained physical endpoint.

The original polynomial and parameter-bank readbacks identify the complete
path value for every rational parameter. Both actual orientations and their
supplied comparison banks remain unchanged.
-/
private theorem strip_connector_value (first last : Canonical) (vector : Point Rational)
    (retained : Strip first last vector) (reversed : Bool) (time : Rational) :
    Path.value (Path.Filling.path retained.2.val.originalPaths (connectorSlot reversed)) (1 : Rational) time =
      let target := image (if reversed then last else first) vector (if reversed then 1 - time else time)
      (⟨target.x, target.y⟩ : Pair Rational 1) := by
  have actual := Grid.Matrix.Strip.connector_value (strip_realized first last vector retained)
    retained.2.val retained.2.property.2 rfl rfl reversed time
  have endpoint : Affine.line first (last - first)
      (if reversed then parameterBox.yUpper else parameterBox.yLower) = if reversed then last else first := by
    cases reversed with
    | false => exact Affine.line_zero first (last - first)
    | true => exact Affine.line_one first last
  have pointReading := congrArg (fun point : Canonical =>
    let target := Point.Vector.transform
      (Matrix2.identityInterpolation (matrix point) (if reversed then 1 - time else time)) vector
    (⟨target.x, target.y⟩ : Pair Rational 1)) endpoint
  have interpolation := congrArg (fun target : Point Rational => (⟨target.x, target.y⟩ : Pair Rational 1))
    (image_interpolation (if reversed then last else first) vector (if reversed then 1 - time else time))
  exact actual.trans (pointReading.trans interpolation.symm)

/-- Every same saved strip occurrence inherits its actual original whole-edge coordinate products. -/
private theorem strip_products (first last : Canonical) (vector : Point Rational)
    (retained : Strip first last vector) (slot : Slot Quadrilateral.disk) :
    Path.Winding.Comparison.CoordinateProducts (Path.Filling.comparison retained.2.val.originalComparisons slot)
      (Point.Vector.Pivot.axis (retained.2.val.centers
        (Quadrilateral.surface.incidence.corner slot).face)) := by
  exact Grid.leaf_coordinate_products retained.2.val slot

/-- The actual frame interpolation sends an opposite supplied vector to its opposite at every parameter. -/
private theorem image_opposite (point : Canonical) (vector : Point Rational) (scale : Rational) :
    image point (Point.Vector.opposite vector) scale = Point.Vector.opposite (image point vector scale) := by
  apply Point.ext
  all_goals dsimp only [image, Point.Vector.opposite, Point.Vector.transform]
  all_goals ring1

/-- Each actual physical side uses its same original metric differential and moving-axis frame at the true point.

The original strip path, cached tangent and physical mesh endpoints are
retained. Actual matrix provenance identifies the same original frame;
no open-turn equality, scanner count or source interpretation is assumed.
-/
theorem tangent_strip_frame (item : TangentStrip) (time : Rational)
    (data : Field.Differential metric
      (let point := Affine.line item.endpoints.1 (item.endpoints.2 - item.endpoints.1) time
       (⟨point.re, point.im⟩ : Point Rational)) (admitted _))
    (frame : Gram.Frame data.form (factor.parameterMap data)
      (let point := Affine.line item.endpoints.1 (item.endpoints.2 - item.endpoints.1) time
       (⟨1, point.re * point.im⟩ : Point Rational))) :
    Path.value (Path.Filling.path item.strip.2.val.originalPaths (.boundary ⟨3, by decide⟩)) (1 : Rational) time =
      let target := Point.Vector.transform frame.map.matrix item.vector
      (⟨target.x, target.y⟩ : Pair Rational 1) := by
  have original := strip_physical_value item.endpoints.1 item.endpoints.2 item.vector item.strip time
  have target := congrArg (fun matrix : Matrix2 Rational =>
    let point := Point.Vector.transform matrix item.vector
    (⟨point.x, point.y⟩ : Pair Rational 1)) (frame_matrix _ data frame)
  exact original.trans target.symm

/-- The actual retained tangent in every strip is the genuine displacement of its same physical mesh endpoints. -/
theorem tangent_strip_displacement (item : TangentStrip) :
    item.vector = Point.Vector.displacement
      (⟨item.endpoints.1.re, item.endpoints.1.im⟩ : Point Rational)
      ⟨item.endpoints.2.re, item.endpoints.2.im⟩ := by
  have original := item.vector_eq.trans (edge_vector item.entry)
  have first := congrArg (fun point : Canonical => (⟨point.re, point.im⟩ : Point Rational))
    item.start_eq
  have last := congrArg (fun point : Canonical => (⟨point.re, point.im⟩ : Point Rational))
    item.finish_eq
  exact original.trans (congrArg₂ Point.Vector.displacement first.symm last.symm)

/-- The actual physical metric differential and moving-axis frame remain indexed by their same original point. -/
private abbrev PointFrame (point : Canonical) :=
  (data : Field.Differential metric (⟨point.re, point.im⟩ : Point Rational) (admitted _)) ×
    Gram.Frame data.form (factor.parameterMap data) (⟨1, point.re * point.im⟩ : Point Rational)

/-- Construct the genuine original metric differential and its positive moving-axis frame once. -/
private def pointFrame (point : Canonical) : PointFrame point :=
  let data := Field.Differential.ofPoint metricExpressions (⟨point.re, point.im⟩ : Point Rational) (admitted _)
  let axis : Point Rational := ⟨1, point.re * point.im⟩
  have nonzero : axis ≠ ⟨0, 0⟩ := by
    intro zero
    have impossible := congrArg Point.x zero
    exact (by decide : (1 : Rational) ≠ 0) impossible
  let frame := Gram.Frame.ofAxis data.positive (factor.parameterMap data)
    (factor.density_positive _ (admitted _)) axis nonzero
  ⟨data, frame⟩

/-- All actual physical vertex differentials and frames are materialized once on the SAME retained active mesh. -/
private def vertexFrames : DependentVector (fun vertex : Fin triangulated.mesh.vertices.length =>
    PointFrame (triangulated.mesh.coordinate vertex)) :=
  DependentVector.ofFn fun vertex => pointFrame (triangulated.mesh.coordinate vertex)

/-- Each actual saved original physical frame reads its same point-dependent anisotropic coordinate matrix. -/
theorem vertex_frame_matrix (vertex : Fin triangulated.mesh.vertices.length) :
    (vertexFrames.get vertex).2.map.matrix = matrix (triangulated.mesh.coordinate vertex) :=
  frame_matrix _ (vertexFrames.get vertex).1 (vertexFrames.get vertex).2

/-- Adopt the SAME physical strip and both already cached original endpoint frames. -/
private abbrev FramedStrip :=
  (item : TangentStrip) ×
    PointFrame (triangulated.mesh.coordinate item.entry.1.edge.start) ×
      PointFrame (triangulated.mesh.coordinate item.entry.1.edge.finish)

/-- Both true physical endpoint frame pointers are adopted from the original vertex bank in occurrence order. -/
private def framedStrips : List FramedStrip := tangentStrips.map fun item =>
  ⟨item, vertexFrames.get item.entry.1.edge.start, vertexFrames.get item.entry.1.edge.finish⟩

/-- The endpoint-frame adopter preserves every SAME complete physical strip and its independent scans. -/
theorem framed_strips_original : framedStrips.map (fun entry => entry.1) = tangentStrips := by
  have original (values : List TangentStrip) :
      (values.map (fun item => (⟨item, vertexFrames.get item.entry.1.edge.start,
        vertexFrames.get item.entry.1.edge.finish⟩ : FramedStrip))).map (fun entry => entry.1) = values := by
    induction values with
    | nil => rfl
    | cons head tail retained => exact congrArg (List.cons head) retained
  exact original _

section CornerLookup

open Purelib.Data.List
open Purelib.Geometry.Rectangle.Partition

/-- The actual three retained bank projections recover the SAME original face-major corner occurrence list. -/
private theorem framed_occurrences_original :
    framedStrips.map (fun entry => entry.1.entry.1) = referenceCache.enumeration.faces := by
  have middle := @Map.map_comp_eq TangentStrip ReferenceFrame
    (Corner triangulated.mesh.triangulation) (fun item => item.entry) (fun entry => entry.1)
    tangentStrips referenceFrames referenceCache.enumeration.faces
    tangent_strips_original reference_frames_original
  exact @Map.map_comp_eq FramedStrip TangentStrip (Corner triangulated.mesh.triangulation)
    (fun entry => entry.1) (fun item => item.entry.1) framedStrips tangentStrips
    referenceCache.enumeration.faces framed_strips_original middle

/-- The exact original face-corner carrier of the retained physical strip bank. -/
private abbrev PhysicalCorner := Corner triangulated.mesh.triangulation

/-- A retained physical entry reads its supplied original corner occurrence. -/
private def FramedAt (corner : PhysicalCorner) := {entry : FramedStrip // entry.1.entry.1 = corner}

/-- Adopt the saved physical occurrence through the original map and corner-enumeration reader. -/
private def framedStripAt (corner : PhysicalCorner) : FramedAt corner :=
  @CornerEnumeration.getOfMap triangulated.mesh.vertices.length
    (PreparedBoxTriangulation.boxTriangles CoefficientGrid.prepared.leaves).length triangulated.mesh.triangulation
    triangulated.gluing linkOrders FramedStrip active_manifold referenceCache.enumeration
    framedStrips (fun entry => entry.1.entry.1) framed_occurrences_original corner

/-- The same original internal-cell index selects its two retained physical occurrences. -/
private abbrev InternalStripPair (index : Fin triangulated.mesh.triangulation.internalEdges.length) :=
  FramedAt (triangulated.incidence.corner (.interior index false)) ×
    FramedAt (triangulated.incidence.corner (.interior index true))

/-- Read both original physical entries once through the same checked internal-slot banks. -/
private def internalStrips : DependentVector InternalStripPair :=
  DependentVector.ofFn fun index =>
    ⟨framedStripAt (triangulated.incidence.corner (.interior index false)),
      framedStripAt (triangulated.incidence.corner (.interior index true))⟩

/-- The same retained internal pair has genuinely reversed original mesh-edge endpoints. -/
private theorem internal_strip_edges (index : Fin triangulated.mesh.triangulation.internalEdges.length) :
    (internalStrips.get index).2.val.1.entry.1.edge =
      (internalStrips.get index).1.val.1.entry.1.edge.reverse := by
  let checked := triangulated.incidence
  have paired := checked.mate_edge (checked.corner (.interior index false))
    (checked.corner (.interior index true)) (checked.mate_internal_corner index false)
  exact (congrArg Corner.edge (internalStrips.get index).2.property).trans
    (paired.trans (congrArg (fun corner : PhysicalCorner => corner.edge.reverse)
      (internalStrips.get index).1.property.symm))

/-- Both actual physical endpoint caches meet in reverse order at the same original internal cell. -/
private theorem internal_strip_endpoints (index : Fin triangulated.mesh.triangulation.internalEdges.length) :
    (internalStrips.get index).2.val.1.endpoints.1 = (internalStrips.get index).1.val.1.endpoints.2 ∧
      (internalStrips.get index).2.val.1.endpoints.2 = (internalStrips.get index).1.val.1.endpoints.1 := by
  have first := congrArg Purelib.Topology.Polygon.Stokes.OrientedEdge.start (internal_strip_edges index)
  have last := congrArg Purelib.Topology.Polygon.Stokes.OrientedEdge.finish (internal_strip_edges index)
  change (internalStrips.get index).2.val.1.entry.1.edge.start =
    (internalStrips.get index).1.val.1.entry.1.edge.finish at first
  change (internalStrips.get index).2.val.1.entry.1.edge.finish =
    (internalStrips.get index).1.val.1.entry.1.edge.start at last
  exact ⟨(internalStrips.get index).2.val.1.start_eq.trans
    ((congrArg triangulated.mesh.coordinate first).trans
      (internalStrips.get index).1.val.1.finish_eq.symm),
    (internalStrips.get index).2.val.1.finish_eq.trans
    ((congrArg triangulated.mesh.coordinate last).trans
      (internalStrips.get index).1.val.1.start_eq.symm)⟩

/-- Actual internal pairing negates the same retained physical tangent rather than assuming turn cancellation. -/
private theorem internal_strip_vectors (index : Fin triangulated.mesh.triangulation.internalEdges.length) :
    (internalStrips.get index).2.val.1.vector =
      Point.Vector.opposite (internalStrips.get index).1.val.1.vector := by
  have endpoints := internal_strip_endpoints index
  have actual := tangent_strip_displacement (internalStrips.get index).2.val.1
  have meetings := congrArg₂ (fun first last : Purelib.Data.Gaussian.Basic.Canonical =>
    Point.Vector.displacement (⟨first.re, first.im⟩ : Point Purelib.Data.Rat.Fraction.Rational)
      ⟨last.re, last.im⟩) endpoints.1 endpoints.2
  exact actual.trans (meetings.trans ((Point.Vector.displacement_reverse _ _).trans
    (congrArg Point.Vector.opposite
      (tangent_strip_displacement (internalStrips.get index).1.val.1).symm)))

/-- Read the same saved physical strip at its original checked slot, reusing each retained internal-pair entry. -/
private def physicalStrip (slot : Slot triangulated.mesh.triangulation) :
    FramedAt (triangulated.incidence.corner slot) :=
  match slot with
  | .boundary index => framedStripAt (triangulated.incidence.corner (.boundary index))
  | .interior index false => (internalStrips.get index).1
  | .interior index true => (internalStrips.get index).2

/-- The original checked slot reads the complete turn of its same independently scanned physical side. -/
private def physicalTurn (slot : Slot triangulated.mesh.triangulation) : Lifted (1 : Rational) :=
  let entry := (physicalStrip slot).val.1
  (Path.Filling.comparison entry.strip.2.val.originalComparisons (.boundary ⟨3, by decide⟩)).traversal.turn

end CornerLookup

/-- Every adopted endpoint pair has the actual original physical frame matrices at its SAME mesh vertices. -/
theorem framed_strip_matrices (entry : FramedStrip) :
    entry.2.1.2.map.matrix = matrix (triangulated.mesh.coordinate entry.1.entry.1.edge.start) ∧
      entry.2.2.2.map.matrix = matrix (triangulated.mesh.coordinate entry.1.entry.1.edge.finish) :=
  ⟨frame_matrix _ entry.2.1.1 entry.2.1.2, frame_matrix _ entry.2.2.1 entry.2.2.2⟩

open Purelib.RationalFunctions.Curve.Canonical

/-- Cache the true bilinear corner homotopy from the SAME supplied original physical frame matrix and both rays. -/
private def cornerPolynomials (retainedMatrix : Matrix2 Rational) (left right : Point Rational) :
    VectorData (Sparse Rational 2) 2 :=
  let scale := Sparse.atom (0 : Fin 2)
  let time := Sparse.atom (1 : Fin 2)
  let horizontal := Sparse.add (Sparse.constant left.x)
    (Sparse.mul time (Sparse.constant (right.x - left.x)))
  let vertical := Sparse.add (Sparse.constant left.y)
    (Sparse.mul time (Sparse.constant (right.y - left.y)))
  let transformedHorizontal := Sparse.add (Sparse.mul (Sparse.constant retainedMatrix.a) horizontal)
    (Sparse.mul (Sparse.constant retainedMatrix.b) vertical)
  let transformedVertical := Sparse.add (Sparse.mul (Sparse.constant retainedMatrix.c) horizontal)
    (Sparse.mul (Sparse.constant retainedMatrix.d) vertical)
  .cons (Sparse.add horizontal (Sparse.mul scale (Sparse.sub transformedHorizontal horizontal)))
    (.cons (Sparse.add vertical (Sparse.mul scale (Sparse.sub transformedVertical vertical))) .nil)

/-- The original retained coefficient producer reads the supplied actual matrix and both original rays. -/
private theorem corner_polynomials_realized (retainedMatrix : Matrix2 Rational) (left right : Point Rational) :
    Grid.Matrix.Corner.Realization retainedMatrix left right (cornerPolynomials retainedMatrix left right) := by
  intro parameter
  apply Point.ext
  all_goals
    dsimp only [Grid.image, cornerPolynomials, Purelib.Data.Vector.get]
    repeat first
      | rewrite [Sparse.eval_sub]
      | rewrite [Sparse.eval_mul]
      | rewrite [Sparse.eval_add]
      | rewrite [Sparse.eval_constant]
      | rewrite [Sparse.eval_atom]
      | rewrite [Point.environment_zero]
      | rewrite [Point.environment_one]
    dsimp only [Point.Vector.transform, Matrix2.identityInterpolation, Matrix2.add,
      Matrix2.scalarScale, Matrix2.identity, Point.Affine.affineCombination]
    ring1

/-- The retained polynomial pair reads the SAME actual frame interpolation over the whole original corner chord. -/
private theorem corner_polynomials_image (point : Canonical) (retainedMatrix : Matrix2 Rational)
    (left right : Point Rational) (original : retainedMatrix = matrix point) (parameter : Canonical) :
    Grid.image (cornerPolynomials retainedMatrix left right 0)
      (cornerPolynomials retainedMatrix left right 1) parameter =
        image point (cornerVector left right parameter.im) parameter.re := by
  rewrite [original]
  apply Point.ext
  all_goals
    dsimp only [Grid.image, cornerPolynomials, Purelib.Data.Vector.get]
    repeat first
      | rewrite [Sparse.eval_sub]
      | rewrite [Sparse.eval_mul]
      | rewrite [Sparse.eval_add]
      | rewrite [Sparse.eval_constant]
      | rewrite [Sparse.eval_atom]
      | rewrite [Point.environment_zero]
      | rewrite [Point.environment_one]
    dsimp only [image, Point.Vector.transform, cornerVector, Point.Affine.affineCombination]
    ring1

set_option genInjectivity false in
set_option genInjectivity false in
/-- Ray, coefficient, Horner-bound and canonical-vertex laws for `CornerGrid`. -/
private structure CornerGridLaws (entry : FramedStrip) (right : Point Rational)
    (coefficients : VectorData (Sparse Rational 2) 2) (horizontalBounds verticalBounds : Horner)
    (prepared : Grid.Prepared parameterBox (coefficients 0) (coefficients 1)
      horizontalBounds verticalBounds (Point.Vector.affineNormSqFloor entry.1.vector right / 4)) : Prop where
  /-- Proof that the right ray matches the face triangle's right vector. -/
  right_eq : right =
    (referenceCache.realization.face entry.1.entry.1.face).triangle.rightVectorAt entry.1.entry.1.position
  /-- Proof that the coefficient tables match the corner polynomial builder. -/
  coefficients_eq : coefficients = cornerPolynomials entry.2.1.2.map.matrix entry.1.vector right
  /-- Proof that the horizontal bounds match the sparse Horner bound producer. -/
  horizontalBounds_eq : horizontalBounds = Sparse.Bounds.bounds (coefficients 0) parameterBox.normSqBound
  /-- Proof that the vertical bounds match the sparse Horner bound producer. -/
  verticalBounds_eq : verticalBounds = Sparse.Bounds.bounds (coefficients 1) parameterBox.normSqBound
  /-- Proof that the prepared grid retains canonical leaf vertices. -/
  canonicalVertices : Grid.CanonicalVertices prepared

set_option genInjectivity false in
/-- The original corner owns its two real rays, coefficient caches and complete genuinely prepared grid.

The SAME physical strip and supplied endpoint frame remain indices. The
right ray and both Horner caches are retained before any grid leaf runs;
canonical leaf vertices remain certified by the original constructor.
-/
private structure CornerGrid (entry : FramedStrip) where
  /-- The cached right edge vector at this corner. -/
  right : Point Rational
  /-- The two sparse polynomial coefficient tables for the corner homotopy. -/
  coefficients : VectorData (Sparse Rational 2) 2
  /-- Horner bound cache for the horizontal coordinate polynomial. -/
  horizontalBounds : Horner
  /-- Horner bound cache for the vertical coordinate polynomial. -/
  verticalBounds : Horner
  /-- The prepared parameter-box grid certified on these bounds. -/
  prepared : Grid.Prepared parameterBox (coefficients 0) (coefficients 1)
    horizontalBounds verticalBounds (Point.Vector.affineNormSqFloor entry.1.vector right / 4)
  /-- Ray, coefficient, Horner-bound and canonical-vertex laws. -/
  laws : CornerGridLaws entry right coefficients horizontalBounds verticalBounds prepared

/-- Proof that the right ray matches the face triangle's right vector. -/
private theorem CornerGrid.right_eq {entry : FramedStrip} (grid : CornerGrid entry) :
    grid.right =
      (referenceCache.realization.face entry.1.entry.1.face).triangle.rightVectorAt entry.1.entry.1.position :=
  grid.laws.right_eq

/-- Proof that the coefficient tables match the corner polynomial builder. -/
private theorem CornerGrid.coefficients_eq {entry : FramedStrip} (grid : CornerGrid entry) :
    grid.coefficients = cornerPolynomials entry.2.1.2.map.matrix entry.1.vector grid.right :=
  grid.laws.coefficients_eq

/-- Proof that the horizontal bounds match the sparse Horner bound producer. -/
private theorem CornerGrid.horizontalBounds_eq {entry : FramedStrip} (grid : CornerGrid entry) :
    grid.horizontalBounds = Sparse.Bounds.bounds (grid.coefficients 0) parameterBox.normSqBound :=
  grid.laws.horizontalBounds_eq

/-- Proof that the vertical bounds match the sparse Horner bound producer. -/
private theorem CornerGrid.verticalBounds_eq {entry : FramedStrip} (grid : CornerGrid entry) :
    grid.verticalBounds = Sparse.Bounds.bounds (grid.coefficients 1) parameterBox.normSqBound :=
  grid.laws.verticalBounds_eq

/-- Proof that the prepared grid retains canonical leaf vertices. -/
private theorem CornerGrid.canonicalVertices {entry : FramedStrip} (grid : CornerGrid entry) :
    Grid.CanonicalVertices grid.prepared :=
  grid.laws.canonicalVertices

/-- Construct the genuine whole-corner grid using the SAME original frame and separately cached true coefficient bounds.

The positive dissection determinant gives the actual chord floor. The
proved physical-frame displacement preserves one quarter of that floor,
so the original finite coefficient schedule constructs every leaf and
its independent scans without a candidate winding or balance premise.
-/
private def cornerGrid (entry : FramedStrip) : CornerGrid entry :=
  let face := referenceCache.realization.face entry.1.entry.1.face
  let right := face.triangle.rightVectorAt entry.1.entry.1.position
  let left := entry.1.vector
  let point := triangulated.mesh.coordinate entry.1.entry.1.edge.start
  let coefficients := cornerPolynomials entry.2.1.2.map.matrix left right
  let horizontalBounds := Sparse.Bounds.bounds (coefficients 0) parameterBox.normSqBound
  let verticalBounds := Sparse.Bounds.bounds (coefficients 1) parameterBox.normSqBound
  let floor := Point.Vector.affineNormSqFloor left right / 4
  have left_eq : left = face.triangle.edgeVectorAt entry.1.entry.1.position :=
    entry.1.vector_eq
  have oriented : 0 < left.x * right.y - left.y * right.x := by
    rewrite [left_eq]
    have actual := face.triangle.edge_orientation entry.1.entry.1.position
    exact actual.trans_eq (by dsimp only [Point.Determinant.positionDeterminant, right]; ring1)
  have pointInside : box.Contains point :=
    Grid.corner_inside CoefficientGrid.prepared triangulated.mesh prepared_vertices entry.1.entry.1
  have frameReading : entry.2.1.2.map.matrix = matrix point := frame_matrix point entry.2.1.1 entry.2.1.2
  have bounded : (entry.2.1.2.map.matrix.a - 1) ^ 2 + entry.2.1.2.map.matrix.b ^ 2 +
      entry.2.1.2.map.matrix.c ^ 2 + (entry.2.1.2.map.matrix.d - 1) ^ 2 ≤ 1 / 4 :=
    (congrArg (fun actual : Matrix2 Rational =>
      (actual.a - 1) ^ 2 + actual.b ^ 2 + actual.c ^ 2 + (actual.d - 1) ^ 2) frameReading).trans_le
      ((coefficient_bounds point pointInside).trans
        (constants.2.2.2.2.le.trans (by decide : (1 / 16 : Rational) ≤ 1 / 4)))
  let prepared := Grid.Matrix.Corner.prepare parameterBox entry.2.1.2.map.matrix left right coefficients
    (corner_polynomials_realized entry.2.1.2.map.matrix left right) horizontalBounds verticalBounds
    rfl rfl floor rfl oriented.ne' (by decide) (by decide) bounded
  { right := right
    coefficients := coefficients
    horizontalBounds := horizontalBounds
    verticalBounds := verticalBounds
    prepared := prepared.val
    laws :=
      { right_eq := rfl
        coefficients_eq := rfl
        horizontalBounds_eq := rfl
        verticalBounds_eq := rfl
        canonicalVertices := prepared.property } }

/-- Retain every SAME physical occurrence and its genuine prepared corner grid in the original signed order. -/
private def cornerGrids : List ((entry : FramedStrip) × CornerGrid entry) :=
  framedStrips.map fun entry => ⟨entry, cornerGrid entry⟩

/-- The true corner-grid producer preserves all original physical strips and their retained endpoint frame owners. -/
theorem corner_grids_original : cornerGrids.map (fun entry => entry.1) = framedStrips := by
  have retained (values : List FramedStrip) :
      (values.map fun entry => (⟨entry, cornerGrid entry⟩ : (item : FramedStrip) × CornerGrid item)).map
        (fun entry => entry.1) = values := by
    induction values with
    | nil => rfl
    | cons head tail previous => exact congrArg (List.cons head) previous
  exact retained _

/-- The same prepared corner grid retains its genuine physical interpolation at every original parameter. -/
theorem corner_grid_value (entry : FramedStrip) (retained : CornerGrid entry) (parameter : Canonical) :
    Grid.image (retained.coefficients 0) (retained.coefficients 1) parameter =
      image (triangulated.mesh.coordinate entry.1.entry.1.edge.start)
        (cornerVector entry.1.vector retained.right parameter.im) parameter.re := by
  have original := congrArg (fun coefficients : VectorData (Sparse Rational 2) 2 =>
    Grid.image (coefficients 0) (coefficients 1) parameter) retained.coefficients_eq
  exact original.trans (corner_polynomials_image _ _ _ _
    (frame_matrix _ entry.2.1.1 entry.2.1.2) parameter)

/-- The same original complete corner cache reads its actual retained frame and both original rays. -/
private theorem corner_grid_realized (entry : FramedStrip) (retained : CornerGrid entry) :
    Grid.Matrix.Corner.Realization entry.2.1.2.map.matrix entry.1.vector retained.right retained.coefficients := by
  intro parameter
  have original := congrArg (fun coefficients : VectorData (Sparse Rational 2) 2 =>
    Grid.image (coefficients 0) (coefficients 1) parameter) retained.coefficients_eq
  exact original.trans (corner_polynomials_realized entry.2.1.2.map.matrix entry.1.vector retained.right parameter)

/-- The same retained corner coefficients start at the actual original untransformed pair of rays. -/
theorem corner_grid_reference (entry : FramedStrip) (retained : CornerGrid entry) (time : Rational) :
    Grid.image (retained.coefficients 0) (retained.coefficients 1) (⟨0, time⟩ : Canonical) =
      cornerVector entry.1.vector retained.right time := by
  have actual := corner_grid_realized entry retained (⟨0, time⟩ : Canonical)
  have identity := congrArg (fun coefficient : Matrix2 Rational =>
    Point.Vector.transform coefficient (cornerVector entry.1.vector retained.right time))
    (Matrix2.identityInterpolation_zero entry.2.1.2.map.matrix)
  exact actual.trans (identity.trans (Point.Vector.transform_identity _))

/-- The same retained corner coefficients end at its supplied actual moving-frame action on both original rays. -/
theorem corner_grid_frame (entry : FramedStrip) (retained : CornerGrid entry) (time : Rational) :
    Grid.image (retained.coefficients 0) (retained.coefficients 1) (⟨1, time⟩ : Canonical) =
      Point.Vector.transform entry.2.1.2.map.matrix (cornerVector entry.1.vector retained.right time) :=
  Grid.Matrix.Corner.right (corner_grid_realized entry retained) time

/-- The original triangulated corner filling retains its true mesh, paths and independent original leaf comparisons. -/
private abbrev CornerFilling {entry : FramedStrip} (retained : CornerGrid entry) :=
  Grid.Filled retained.prepared

/-- Adopt the actual prepared corner's SAME scans under its genuine original incidence and mesh occurrence tables.

The original grid constructor supplies positive leaf geometry, actual
reverse pairs and inverse occurrence matching. The two adopters retain
all same polynomial and scan caches, transporting only their indices.
-/
private def cornerFilling {entry : FramedStrip} (retained : CornerGrid entry) : CornerFilling retained :=
  Grid.fill retained.prepared ⟨by decide, by decide⟩

/-- All genuine prepared corner parents are retained once with their original occurrence-adopting filling caches. -/
private def cornerFillings : List ((retained : (entry : FramedStrip) × CornerGrid entry) × CornerFilling retained.2) :=
  cornerGrids.map fun retained => ⟨retained, cornerFilling retained.2⟩

/-- The actual corner filling bank preserves every SAME prepared grid and its full physical parent entry. -/
theorem corner_fillings_original : cornerFillings.map (fun entry => entry.1) = cornerGrids := by
  have retained (values : List ((entry : FramedStrip) × CornerGrid entry)) :
      (values.map fun item => (⟨item, cornerFilling item.2⟩ :
        (parent : (entry : FramedStrip) × CornerGrid entry) × CornerFilling parent.2)).map
          (fun item => item.1) = values := by
    induction values with
    | nil => rfl
    | cons head tail previous => exact congrArg (List.cons head) previous
  exact retained _

/-- Actual whole-corner geometry and its retained original reverse incidence derive the true outer signed turn zero. -/
private theorem corner_filling_turn {entry : FramedStrip} (retained : CornerGrid entry)
    (filling : CornerFilling retained) :
    Lifted.sum (by decide : (0 : Rational) < 1)
      (fun slot => (Path.Filling.comparison filling.originalComparisons slot).traversal.turn)
      (Slot.boundaryOccurrences filling.realization.mesh.triangulation) = Lifted.zero (by decide) :=
  Grid.boundary_turn_zero retained.prepared filling.realization.mesh filling.realization.gluing
    filling.realization.incidence filling.originalPaths filling.pathReadback filling.originalComparisons
    filling.comparisonReadback retained.canonicalVertices

/-- The same retained original corner constructor has its actual reduced boundary from finite edge cancellation. -/
private theorem corner_filling_reduced {entry : FramedStrip} (retained : CornerGrid entry)
    (filling : CornerFilling retained) :
    filling.realization.mesh.triangulation.boundary.Pairwise (fun first last => first ≠ last.reverse) :=
  filling.noReversePair

/-- Every SAME physical corner has independently scanned zero boundary from its actual filled grid. -/
theorem corner_fillings_turn : ∀ item ∈ cornerFillings,
    Lifted.sum (by decide : (0 : Rational) < 1)
      (fun slot => (Path.Filling.comparison item.2.originalComparisons slot).traversal.turn)
      (Slot.boundaryOccurrences item.2.realization.mesh.triangulation) = Lifted.zero (by decide) := by
  intro item _
  exact corner_filling_turn item.1.2 item.2

section CornerBoundary

open Purelib.Geometry.Triangles.Metric (Dissection)
open Purelib.Data.List
open Purelib.Integration.Partition renaming Interval → EndpointInterval
open Purelib.Geometry.Rectangle.Partition
open Purelib.Geometry.Rational.Box.Gaussian

/-- The original corner preparation retains one original side decomposition and its exact four adopted code words. -/
private abbrev CornerSides {entry : FramedStrip} (retained : CornerGrid entry) :=
  let prepared := retained.prepared
  (decomposition : PreparedBoxPartitions.SideDecomposition prepared.actualDepth) ×
    {codes : VectorData (List (Fin prepared.leaves.length)) 4 //
      decomposition = PreparedBoxPartitions.decomposeSides prepared.actualDepth ∧
        codes = Grid.sideIndices prepared decomposition}

/-- Compute the original four side words once from the stored corner depth and adopt their exact bounded codes. -/
private def cornerSides {entry : FramedStrip} (retained : CornerGrid entry) : CornerSides retained :=
  let prepared := retained.prepared
  let decomposition := PreparedBoxPartitions.decomposeSides prepared.actualDepth
  let codes := Grid.sideIndices prepared decomposition
  ⟨decomposition, codes, rfl, rfl⟩

/-- The saved code word at each original side is the same ordered original boundary-index word. -/
private theorem corner_side_codes {entry : FramedStrip} (retained : CornerGrid entry)
    (sides : CornerSides retained) (side : Fin 4) :
    sides.2.val side = Grid.boundaryIndices retained.prepared side :=
  (congrArg (fun codes : VectorData (List (Fin retained.prepared.leaves.length)) 4 => codes side)
    sides.2.property.2).trans
    (Grid.sideIndices_original retained.prepared sides.1 sides.2.property.1 side)

/-- Every saved corner filling keeps its same original parent and all four original ordered boundary-code banks. -/
private def cornerSideCaches : List ((filling :
    (retained : (entry : FramedStrip) × CornerGrid entry) × CornerFilling retained.2) × CornerSides filling.1.2) :=
  cornerFillings.map fun item => ⟨item, cornerSides item.1.2⟩

/-- The same nonzero cached physical tangent controls a genuine common pivot throughout its actual frame connector. -/
private theorem tangent_connector_product (item : TangentStrip) (scale : Rational) (inside : 0 ≤ scale ∧ scale ≤ 1) :
    0 < Point.Vector.Pivot.coordinate (Point.Vector.Pivot.axis item.vector) item.vector *
      Point.Vector.Pivot.coordinate (Point.Vector.Pivot.axis item.vector)
        (image item.endpoints.1 item.vector scale) := by
  have nonzero : item.vector ≠ ⟨0, 0⟩ := by
    intro zero
    exact (referenceCache.realization.face item.entry.1.face).triangle.edgeVectorAt_nonzero item.entry.1.position
      (item.vector_eq.symm.trans zero)
  have pointInside : box.Contains item.endpoints.1 :=
    item.start_eq.symm ▸
      Grid.corner_inside CoefficientGrid.prepared triangulated.mesh prepared_vertices item.entry.1
  exact Point.Vector.Pivot.product_positive_of_displacement item.vector
    (image item.endpoints.1 item.vector scale) (item.vector.x ^ 2 + item.vector.y ^ 2)
    (vector_positive item.vector nonzero) (Basic.le_refl _)
    (image_near_strict item.endpoints.1 item.vector scale nonzero pointInside inside)

/-- Every bounded code of the saved bottom word belongs to the actual parent bottom side. -/
private theorem corner_bottom_side {entry : FramedStrip} (retained : CornerGrid entry)
    (sides : CornerSides retained) (index : Fin (sides.2.val 0).length) :
    let prepared := retained.prepared
    let code := (sides.2.val 0)[index.val]'index.isLt
    (prepared.leaves[code.val]'code.isLt).yLower = 0 := by
  let prepared := retained.prepared
  have words := corner_side_codes retained sides 0
  let selected := Fin.cast (congrArg List.length words) index
  have code := getElem_congr words (Eq.refl index.val) index.isLt
  have actual := Grid.boundaryIndices_on_side prepared 0 selected
  exact (congrArg (fun code : Fin prepared.leaves.length =>
    (prepared.leaves[code.val]'code.isLt).yLower) code).trans actual

/-- The actual coordinate interval of every retained corner leaf stays inside the original unit parameter box. -/
private theorem corner_horizontal_inside {entry : FramedStrip} (retained : CornerGrid entry)
    (index : Fin retained.prepared.leaves.length) (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    let leaf := retained.prepared.leaves[index.val]'index.isLt
    0 ≤ leaf.xLower + time * (leaf.xUpper - leaf.xLower) ∧
      leaf.xLower + time * (leaf.xUpper - leaf.xLower) ≤ 1 := by
  let prepared := retained.prepared
  let leaf := prepared.leaves[index.val]'index.isLt
  have member : leaf ∈ PreparedBoxPartitions.cells prepared.actualDepth parameterBox :=
    Grid.leaf_mem_cells prepared index
  have refined := PreparedBoxPartitions.cells_refine prepared.actualDepth parameterBox member
  exact Box.coordinate_between ⟨refined.1, leaf.x_valid.trans refined.2.1⟩
    ⟨refined.1.trans leaf.x_valid, refined.2.1⟩ inside

/-- The original corner interpolation starts at its actual supplied first ray. -/
private theorem cornerVector_zero (left right : Point Rational) : cornerVector left right 0 = left := by
  have scalar (first last : Rational) : (1 - 0) * first + 0 * last = first := by ring1
  exact Point.ext (scalar left.x right.x) (scalar left.y right.y)

/-- Every complete bottom leaf path reads the same connector on its actual retained coordinate interval. -/
private theorem corner_bottom_value (entry : FramedStrip) (retained : CornerGrid entry)
    (sides : CornerSides retained) (index : Fin (sides.2.val 0).length) (time : Rational) :
    let prepared := retained.prepared
    let code := (sides.2.val 0)[index.val]'index.isLt
    let leaf := prepared.leaves[code.val]'code.isLt
    let target := image entry.1.endpoints.1 entry.1.vector (leaf.xLower + time * (leaf.xUpper - leaf.xLower))
    Path.value (Grid.boundaryPath prepared 0 code) (1 : Rational) time =
      (⟨target.x, target.y⟩ : Pair Rational 1) := by
  let prepared := retained.prepared
  let code := (sides.2.val 0)[index.val]'index.isLt
  let leaf := prepared.leaves[code.val]'code.isLt
  let point := Affine.line (Corners.sideStart leaf 0) (Corners.sideFinish leaf 0 - Corners.sideStart leaf 0) time
  have original := Grid.boundaryPath_value prepared retained.canonicalVertices 0 code time
  have horizontal : point.re = leaf.xLower + time * (leaf.xUpper - leaf.xLower) := by
    change leaf.xLower + (time * (leaf.xUpper - leaf.xLower) - 0 * (leaf.yLower - leaf.yLower)) = _
    ring1
  have vertical : point.im = 0 := by
    have bottom : leaf.yLower = 0 := corner_bottom_side retained sides index
    change leaf.yLower + (time * (leaf.yLower - leaf.yLower) + 0 * (leaf.xUpper - leaf.xLower)) = 0
    exact (show leaf.yLower + (time * (leaf.yLower - leaf.yLower) +
      0 * (leaf.xUpper - leaf.xLower)) = leaf.yLower by ring1).trans bottom
  have vector : cornerVector entry.1.vector retained.right point.im = entry.1.vector :=
    (congrArg (cornerVector entry.1.vector retained.right) vertical).trans
      (cornerVector_zero entry.1.vector retained.right)
  have reading := (corner_grid_value entry retained point).trans
    (congrArg₂ (fun vector scale => image (triangulated.mesh.coordinate entry.1.entry.1.edge.start) vector scale)
      vector horizontal)
  have endpoint := congrArg (fun location => image location entry.1.vector
    (leaf.xLower + time * (leaf.xUpper - leaf.xLower))) entry.1.start_eq.symm
  exact original.trans (congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Pair Rational 1))
    (reading.trans endpoint))

/-- True unit endpoints transport the same retained comparison interval to the unit parameter bounds. -/
private theorem comparison_unit_time {edge : PolynomialEdge} (comparison : Comparison edge (1 : Rational))
    (unit : edge.start = 0 ∧ edge.stop = 1) (time : Rational) (inside : comparison.interval.Contains time) :
    0 ≤ time ∧ time ≤ 1 := by
  have lower := inside.1
  have upper := inside.2
  rewrite [comparison.start_eq.trans unit.1] at lower
  rewrite [comparison.stop_eq.trans unit.2] at upper
  exact ⟨lower, upper⟩

/-- An actual point-value reading transports its same selected original polynomial coordinate. -/
private theorem pivot_value {edge : PolynomialEdge} (time : Rational) (target : Point Rational)
    (reading : Path.value edge (1 : Rational) time = (⟨target.x, target.y⟩ : Pair Rational 1)) (imaginary : Bool) :
    (if imaginary then edge.imagPart else edge.realPart).eval time =
      Point.Vector.Pivot.coordinate imaginary target := by
  cases imaginary with
  | false => exact congrArg (fun value : Pair Rational 1 => value.re) reading
  | true => exact congrArg (fun value : Pair Rational 1 => value.im) reading

/-- The exact complete-turn comparison of the same cached bottom side word and its original physical connector. -/
private def BottomTurn (entry : FramedStrip) (retained : CornerGrid entry) (sides : CornerSides retained) : Prop :=
  let prepared := retained.prepared
  let codes := sides.2.val 0
  Lifted.sum (by decide : (0 : Rational) < 1)
    (fun index : Fin codes.length =>
      (Grid.boundaryComparison prepared 0 (codes[index.val]'index.isLt)).traversal.turn)
    (List.ofFn (fun index : Fin codes.length => index)) =
      (Path.Filling.comparison entry.1.strip.2.val.originalComparisons (connectorSlot false)).traversal.turn

/-- The genuine original bottom leaf word has the same complete turn as its saved whole endpoint connector.

The original box-side chain supplies every meeting parameter. Actual
all-time path readbacks and the physical frame displacement bound keep
both retained scans in the same selected coordinate half-plane.
-/
private theorem corner_bottom_turn (entry : FramedStrip) (retained : CornerGrid entry)
    (sides : CornerSides retained) : BottomTurn entry retained sides := by
  let prepared := retained.prepared
  let codes := sides.2.val 0
  let edges := fun index : Fin codes.length => Grid.boundaryPath prepared 0 (codes[index.val]'index.isLt)
  let comparisons := fun index : Fin codes.length =>
    Grid.boundaryComparison prepared 0 (codes[index.val]'index.isLt)
  let intervalRead := fun code : Fin prepared.leaves.length =>
    let leaf := prepared.leaves[code.val]'code.isLt
    (⟨leaf.xLower, leaf.xUpper⟩ : EndpointInterval)
  let intervals := fun index : Fin codes.length => intervalRead (codes[index.val]'index.isLt)
  let position := fun scale : Rational =>
    let target := image entry.1.endpoints.1 entry.1.vector scale
    (⟨target.x, target.y⟩ : Pair Rational 1)
  let whole := Path.Filling.comparison entry.1.strip.2.val.originalComparisons (connectorSlot false)
  have chain : EndpointInterval.Chain 0 1 (List.ofFn intervals) := by
    have original := Grid.boundary_cells_chain prepared (fun point => point.re) 0
    change EndpointInterval.Chain 0 1 ((Grid.boundaryIndices prepared 0).map intervalRead) at original
    have words : codes.map intervalRead = (Grid.boundaryIndices prepared 0).map intervalRead :=
      congrArg (List.map intervalRead) (corner_side_codes retained sides 0)
    have ordered : List.ofFn intervals = (Grid.boundaryIndices prepared 0).map intervalRead :=
      (OfFn.Basic.ofFn_map_cast codes rfl intervalRead).trans words
    exact ordered.symm ▸ original
  have wholeUnit := strip_connector_unit entry.1.endpoints.1 entry.1.endpoints.2 entry.1.vector entry.1.strip false
  have wholeValue (time : Rational) : Path.value _ (1 : Rational) time = position time :=
    strip_connector_value entry.1.endpoints.1 entry.1.endpoints.2 entry.1.vector entry.1.strip false time
  have wholeInitial : Path.value _ (1 : Rational) whole.interval.lower = position 0 :=
    (wholeValue whole.interval.lower).trans (congrArg position (whole.start_eq.trans wholeUnit.1))
  have wholeTerminal : Path.value _ (1 : Rational) whole.interval.upper = position 1 :=
    (wholeValue whole.interval.upper).trans (congrArg position (whole.stop_eq.trans wholeUnit.2))
  have pieceValue (index : Fin codes.length) (time : Rational) :
      Path.value (edges index) (1 : Rational) time =
        position ((intervals index).start + time * ((intervals index).finish - (intervals index).start)) :=
    corner_bottom_value entry retained sides index time
  have pieceInitial (index : Fin codes.length) :
      Path.value (edges index) (1 : Rational) (comparisons index).interval.lower =
        position (intervals index).start := by
    have unit := Grid.boundaryPath_unit prepared 0 (codes[index.val]'index.isLt)
    have parameter := (comparisons index).start_eq.trans unit.1
    have scalar (first last : Rational) : first + 0 * (last - first) = first := by ring1
    exact (pieceValue index _).trans (congrArg position
      ((congrArg (fun time : Rational => (intervals index).start +
        time * ((intervals index).finish - (intervals index).start)) parameter).trans (scalar _ _)))
  have pieceTerminal (index : Fin codes.length) :
      Path.value (edges index) (1 : Rational) (comparisons index).interval.upper =
        position (intervals index).finish := by
    have unit := Grid.boundaryPath_unit prepared 0 (codes[index.val]'index.isLt)
    have parameter := (comparisons index).stop_eq.trans unit.2
    have scalar (first last : Rational) : first + 1 * (last - first) = last := by ring1
    exact (pieceValue index _).trans (congrArg position
      ((congrArg (fun time : Rational => (intervals index).start +
        time * ((intervals index).finish - (intervals index).start)) parameter).trans (scalar _ _)))
  let axis := Point.Vector.Pivot.axis entry.1.vector
  let pivot := Point.Vector.Pivot.coordinate axis entry.1.vector
  have wholeProducts (time : Rational) (inside : whole.interval.Contains time) :
      0 < pivot * (if axis then
        (Path.Filling.path entry.1.strip.2.val.originalPaths (connectorSlot false)).imagPart
      else (Path.Filling.path entry.1.strip.2.val.originalPaths (connectorSlot false)).realPart).eval time := by
    have physical := tangent_connector_product entry.1 time (comparison_unit_time whole wholeUnit time inside)
    have reading := pivot_value time (image entry.1.endpoints.1 entry.1.vector time) (wholeValue time) axis
    exact physical.trans_eq (congrArg (fun coordinate : Rational => pivot * coordinate) reading.symm)
  have pieceProducts (index : Fin codes.length) (time : Rational)
      (inside : (comparisons index).interval.Contains time) :
      0 < pivot * (if axis then (edges index).imagPart else (edges index).realPart).eval time := by
    have unit := Grid.boundaryPath_unit prepared 0 (codes[index.val]'index.isLt)
    have parameter := comparison_unit_time (comparisons index) unit time inside
    let scale := (intervals index).start + time * ((intervals index).finish - (intervals index).start)
    have scaleInside : 0 ≤ scale ∧ scale ≤ 1 :=
      corner_horizontal_inside retained (codes[index.val]'index.isLt) time parameter
    have physical := tangent_connector_product entry.1 scale scaleInside
    have reading := pivot_value time (image entry.1.endpoints.1 entry.1.vector scale) (pieceValue index time) axis
    exact physical.trans_eq (congrArg (fun coordinate : Rational => pivot * coordinate) reading.symm)
  exact Comparison.sum_turns_eq_of_chain (by decide) whole edges comparisons intervals 0 1 chain position
    wholeInitial wholeTerminal pieceInitial pieceTerminal axis pivot wholeProducts pieceProducts

/-- Every actual saved corner-side cache supplies its same independent bottom-word/physical-connector comparison. -/
private theorem corner_bottom_turns : ∀ item ∈ cornerSideCaches,
    BottomTurn item.1.1.1 item.1.1.2 item.2 := by
  intro item _member
  exact corner_bottom_turn item.1.1.1 item.1.1.2 item.2

/-- The original position determinant reads the same rational oriented coordinate product. -/
private theorem position_cross (first last : Point Rational) :
    Point.Determinant.positionDeterminant first last = first.x * last.y - first.y * last.x := by
  dsimp only [Point.Determinant.positionDeterminant]
  ring1

/-- The same retained corner rays have positive determinant from the original dissection. -/
private theorem corner_rays_oriented (entry : FramedStrip) (retained : CornerGrid entry) :
    0 < entry.1.vector.x * retained.right.y - entry.1.vector.y * retained.right.x := by
  let face := referenceCache.realization.face entry.1.entry.1.face
  have original := face.triangle.edge_orientation entry.1.entry.1.position
  have vectors := congrArg₂ (fun first last : Point Rational => first.x * last.y - first.y * last.x)
    entry.1.vector_eq retained.right_eq
  exact original.trans_eq ((position_cross _ _).trans vectors.symm)

/-- The actual physical frame preserves the genuine orientation of its same supplied corner rays. -/
private theorem corner_physical_oriented (entry : FramedStrip) (retained : CornerGrid entry) :
    let first := Point.Vector.transform entry.2.1.2.map.matrix entry.1.vector
    let last := Point.Vector.transform entry.2.1.2.map.matrix retained.right
    0 < first.x * last.y - first.y * last.x :=
  entry.2.1.2.corner_orientation
    (referenceCache.realization.face entry.1.entry.1.face).triangle entry.1.entry.1.position
    entry.1.vector retained.right entry.1.vector_eq retained.right_eq

/-- The same physical frame corner retains both transformed endpoints, its original chord and an independent scan. -/
private abbrev CornerChord (entry : FramedStrip) (retained : CornerGrid entry) :=
  (first last : Canonical) × (edge : PolynomialEdge) ×
    {_comparison : Comparison edge (1 : Rational) //
      first = (let vector := Point.Vector.transform entry.2.1.2.map.matrix entry.1.vector
        (⟨vector.x, vector.y⟩ : Canonical)) ∧
      last = (let vector := Point.Vector.transform entry.2.1.2.map.matrix retained.right
        (⟨vector.x, vector.y⟩ : Canonical)) ∧
      edge = Segment.segment coordinatePolynomial first last}

/-- Construct the genuine original physical corner chord once from its same retained metric frame and two rays.

The determinant comes from the actual frame and dissection. The original
segment scanner receives the same materialized chord and endpoint caches;
its independently retained scan is not the Euclidean reference scan.
-/
private def cornerChord (entry : FramedStrip) (retained : CornerGrid entry) : CornerChord entry retained :=
  let firstVector := Point.Vector.transform entry.2.1.2.map.matrix entry.1.vector
  let lastVector := Point.Vector.transform entry.2.1.2.map.matrix retained.right
  let first : Canonical := ⟨firstVector.x, firstVector.y⟩
  let last : Canonical := ⟨lastVector.x, lastVector.y⟩
  let edge := Segment.segment coordinatePolynomial first last
  let comparison := entry.2.1.2.comparisonOfCorner (by decide)
    (referenceCache.realization.face entry.1.entry.1.face).triangle entry.1.entry.1.position
    entry.1.vector retained.right entry.1.vector_eq retained.right_eq
    first last rfl rfl edge rfl
  ⟨first, last, edge, comparison, rfl, rfl, rfl⟩

/-- Adopt every same saved physical corner and its actual independently scanned complete physical chord once. -/
private def cornerChordCaches : List ((saved :
    ((filling : (retained : (entry : FramedStrip) × CornerGrid entry) × CornerFilling retained.2) ×
      CornerSides filling.1.2)) × CornerChord saved.1.1.1 saved.1.1.2) :=
  cornerSideCaches.map fun saved => ⟨saved, cornerChord saved.1.1.1 saved.1.1.2⟩

/-- Every bounded code of the same right-side bank retains its genuine original parent right coordinate. -/
private theorem corner_right_side {entry : FramedStrip} (retained : CornerGrid entry)
    (sides : CornerSides retained) (index : Fin (sides.2.val 1).length) :
    let prepared := retained.prepared
    let code := (sides.2.val 1)[index.val]'index.isLt
    (prepared.leaves[code.val]'code.isLt).xUpper = 1 := by
  let prepared := retained.prepared
  have words := corner_side_codes retained sides 1
  let selected := Fin.cast (congrArg List.length words) index
  have code := getElem_congr words (Eq.refl index.val) index.isLt
  have actual := Grid.boundaryIndices_on_side prepared 1 selected
  exact (congrArg (fun code : Fin prepared.leaves.length =>
    (prepared.leaves[code.val]'code.isLt).xUpper) code).trans actual

/-- The same supplied physical matrix carries the actual corner interpolation to the retained physical chord. -/
private theorem corner_frame_affine (entry : FramedStrip) (retained : CornerGrid entry)
    (chord : CornerChord entry retained) (time : Rational) :
    Point.Vector.transform entry.2.1.2.map.matrix (cornerVector entry.1.vector retained.right time) =
      (⟨chord.1.re + time * (chord.2.1.re - chord.1.re),
        chord.1.im + time * (chord.2.1.im - chord.1.im)⟩ : Point Rational) := by
  have scalar (a b c d x y t : Rational) :
      a * ((1 - t) * x + t * c) + b * ((1 - t) * y + t * d) =
        (a * x + b * y) + t * ((a * c + b * d) - (a * x + b * y)) := by ring1
  have first := chord.2.2.2.property.1
  have last := chord.2.2.2.property.2.1
  have firstX := congrArg Canonical.re first
  have firstY := congrArg Canonical.im first
  have lastX := congrArg Canonical.re last
  have lastY := congrArg Canonical.im last
  apply Point.ext
  · have actual := scalar entry.2.1.2.map.matrix.a entry.2.1.2.map.matrix.b retained.right.x retained.right.y
      entry.1.vector.x entry.1.vector.y time
    exact actual.trans (congrArg₂ (fun first last : Rational => first + time * (last - first)) firstX.symm lastX.symm)
  · have actual := scalar entry.2.1.2.map.matrix.c entry.2.1.2.map.matrix.d retained.right.x retained.right.y
      entry.1.vector.x entry.1.vector.y time
    exact actual.trans (congrArg₂ (fun first last : Rational => first + time * (last - first)) firstY.symm lastY.symm)

/-- Every same right-side leaf path reads the retained complete physical chord at its actual original coordinate. -/
private theorem corner_right_value (entry : FramedStrip) (retained : CornerGrid entry)
    (sides : CornerSides retained) (chord : CornerChord entry retained)
    (index : Fin (sides.2.val 1).length) (time : Rational) :
    let prepared := retained.prepared
    let code := (sides.2.val 1)[index.val]'index.isLt
    let leaf := prepared.leaves[code.val]'code.isLt
    let coordinate := leaf.yLower + time * (leaf.yUpper - leaf.yLower)
    Path.value (Grid.boundaryPath prepared 1 code) (1 : Rational) time =
      ⟨chord.1.re + coordinate * (chord.2.1.re - chord.1.re),
        chord.1.im + coordinate * (chord.2.1.im - chord.1.im)⟩ := by
  let prepared := retained.prepared
  let code := (sides.2.val 1)[index.val]'index.isLt
  let leaf := prepared.leaves[code.val]'code.isLt
  let point := Affine.line (Corners.sideStart leaf 1) (Corners.sideFinish leaf 1 - Corners.sideStart leaf 1) time
  have original := Grid.boundaryPath_value prepared retained.canonicalVertices 1 code time
  have horizontal : point.re = 1 := by
    have right : leaf.xUpper = 1 := corner_right_side retained sides index
    change leaf.xUpper + (time * (leaf.xUpper - leaf.xUpper) - 0 * (leaf.yUpper - leaf.yLower)) = 1
    exact (show leaf.xUpper + (time * (leaf.xUpper - leaf.xUpper) -
      0 * (leaf.yUpper - leaf.yLower)) = leaf.xUpper by ring1).trans right
  have vertical : point.im = leaf.yLower + time * (leaf.yUpper - leaf.yLower) := by
    change leaf.yLower + (time * (leaf.yUpper - leaf.yLower) + 0 * (leaf.xUpper - leaf.xUpper)) = _
    ring1
  have parameter : point = (⟨1, leaf.yLower + time * (leaf.yUpper - leaf.yLower)⟩ : Canonical) :=
    Canonical.ext horizontal vertical
  have actual := (congrArg (Grid.image (retained.coefficients 0) (retained.coefficients 1)) parameter).trans
    ((corner_grid_frame entry retained _).trans (corner_frame_affine entry retained chord _))
  exact original.trans (congrArg (fun target : Point Rational => (⟨target.x, target.y⟩ : Pair Rational 1)) actual)

/-- The exact affine value proposition keeps its original edge and endpoint caches as scalar parameters. -/
private def SegmentValue (edge : PolynomialEdge) (first last : Canonical) (time : Rational) : Prop :=
  Path.value edge (1 : Rational) time =
    ⟨first.re + time * (last.re - first.re), first.im + time * (last.im - first.im)⟩

/-- A supplied original affine edge reads its retained endpoint interpolation through its exact provenance. -/
private theorem segment_edge_value (edge : PolynomialEdge) (first last : Canonical)
    (original : edge = Segment.segment coordinatePolynomial first last) (time : Rational) :
    SegmentValue edge first last time :=
  (congrArg (fun path : PolynomialEdge => Path.value path (1 : Rational) time) original).trans
    (Comparison.segment_value (parameter := (1 : Rational)) first last time)

/-- The independently retained full physical chord reads its exact original affine endpoint interpolation. -/
private theorem corner_chord_value (entry : FramedStrip) (retained : CornerGrid entry)
    (chord : CornerChord entry retained) (time : Rational) :
    SegmentValue chord.2.2.1 chord.1 chord.2.1 time :=
  segment_edge_value chord.2.2.1 chord.1 chord.2.1 chord.2.2.2.property.2.2 time

/-- The complete physical chord keeps its same original unit parameters. -/
private theorem corner_chord_unit (entry : FramedStrip) (retained : CornerGrid entry)
    (chord : CornerChord entry retained) : chord.2.2.1.start = 0 ∧ chord.2.2.1.stop = 1 :=
  ⟨(congrArg PolynomialEdge.start chord.2.2.2.property.2.2).trans (Segment.coordinate_parameters chord.1 chord.2.1).1,
    (congrArg PolynomialEdge.stop chord.2.2.2.property.2.2).trans (Segment.coordinate_parameters chord.1 chord.2.1).2⟩

/-- Both actual materialized physical endpoint caches keep their genuine positive determinant. -/
private theorem corner_chord_oriented (entry : FramedStrip) (retained : CornerGrid entry)
    (chord : CornerChord entry retained) :
    0 < chord.1.re * chord.2.1.im - chord.1.im * chord.2.1.re := by
  have points := congrArg₂ (fun first last : Canonical => first.re * last.im - first.im * last.re)
    chord.2.2.2.property.1 chord.2.2.2.property.2.1
  exact (corner_physical_oriented entry retained).trans_eq points.symm

/-- The exact original right-leaf word is compared with its same independently retained complete physical chord. -/
private def RightTurn (entry : FramedStrip) (retained : CornerGrid entry) (sides : CornerSides retained)
    (chord : CornerChord entry retained) : Prop :=
  let prepared := retained.prepared
  let codes := sides.2.val 1
  Lifted.sum (by decide : (0 : Rational) < 1)
    (fun index : Fin codes.length =>
      (Grid.boundaryComparison prepared 1 (codes[index.val]'index.isLt)).traversal.turn)
    (List.ofFn (fun index : Fin codes.length => index)) = chord.2.2.2.val.traversal.turn

/-- Genuine affine sector geometry identifies all saved right-side scans with their complete physical chord.

The side endpoints lie on the original parent right side. Every actual
leaf interval has positive width and stays in the unit box. Its physical
value is read from the same cached frame and chord endpoints, so the
retained covers derive their cut telescope even at exact axis endpoints.
-/
private theorem corner_right_turn (entry : FramedStrip) (retained : CornerGrid entry)
    (sides : CornerSides retained) (chord : CornerChord entry retained) : RightTurn entry retained sides chord := by
  let prepared := retained.prepared
  let codes := sides.2.val 1
  let edges := fun index : Fin codes.length => Grid.boundaryPath prepared 1 (codes[index.val]'index.isLt)
  let comparisons := fun index : Fin codes.length =>
    Grid.boundaryComparison prepared 1 (codes[index.val]'index.isLt)
  let intervalRead := fun code : Fin prepared.leaves.length =>
    let leaf := prepared.leaves[code.val]'code.isLt
    (⟨leaf.yLower, leaf.yUpper⟩ : EndpointInterval)
  let intervals := fun index : Fin codes.length => intervalRead (codes[index.val]'index.isLt)
  have chain : EndpointInterval.Chain 0 1 (List.ofFn intervals) := by
    have original := Grid.boundary_cells_chain prepared (fun point => point.im) 1
    change EndpointInterval.Chain 0 1 ((Grid.boundaryIndices prepared 1).map intervalRead) at original
    have words : codes.map intervalRead = (Grid.boundaryIndices prepared 1).map intervalRead :=
      congrArg (List.map intervalRead) (corner_side_codes retained sides 1)
    have ordered : List.ofFn intervals = (Grid.boundaryIndices prepared 1).map intervalRead :=
      (OfFn.Basic.ofFn_map_cast codes rfl intervalRead).trans words
    exact ordered.symm ▸ original
  let first : Pair Rational 1 := ⟨chord.1.re, chord.1.im⟩
  let last : Pair Rational 1 := ⟨chord.2.1.re, chord.2.1.im⟩
  have pieceUnit (index : Fin codes.length) : (edges index).start = 0 ∧ (edges index).stop = 1 :=
    Grid.boundaryPath_unit prepared 1 (codes[index.val]'index.isLt)
  have pieceNonnegative (index : Fin codes.length) : 0 ≤ (intervals index).start :=
    (PreparedBoxPartitions.cells_refine prepared.actualDepth parameterBox
      (Grid.leaf_mem_cells prepared (codes[index.val]'index.isLt))).2.2.1
  have pieceProper (index : Fin codes.length) : (intervals index).start < (intervals index).finish :=
    (PreparedBoxPartitions.cells_proper prepared.actualDepth (box := parameterBox) ⟨by decide, by decide⟩
      (Grid.leaf_mem_cells prepared (codes[index.val]'index.isLt))).2
  exact Comparison.sum_turns_eq_of_affine_chain (parameter := (1 : Rational)) (by decide)
    chord.2.2.2.val edges comparisons intervals chain first last
    (corner_chord_oriented entry retained chord) (corner_chord_unit entry retained chord) pieceUnit
    (corner_chord_value entry retained chord)
    (corner_right_value entry retained sides chord) pieceNonnegative pieceProper

/-- Every actual saved physical corner uses its same retained right-leaf word and independently scanned whole chord. -/
private theorem corner_right_turns : ∀ item ∈ cornerChordCaches,
    RightTurn item.1.1.1.1 item.1.1.1.2 item.1.2 item.2 := by
  intro item _member
  exact corner_right_turn item.1.1.1.1 item.1.1.1.2 item.1.2 item.2

/-- The original untransformed corner chord retains its actual two rays, edge and independently scanned cover. -/
private abbrev CornerRawChord (entry : FramedStrip) (retained : CornerGrid entry) :=
  (first last : Canonical) × (edge : PolynomialEdge) ×
    {_comparison : Comparison edge (1 : Rational) //
      first = (⟨entry.1.vector.x, entry.1.vector.y⟩ : Canonical) ∧
        last = (⟨retained.right.x, retained.right.y⟩ : Canonical) ∧
          edge = Segment.segment coordinatePolynomial first last}

/-- Construct one original raw chord and scan from the same genuinely oriented dissection rays. -/
private def cornerRawChord (entry : FramedStrip) (retained : CornerGrid entry) : CornerRawChord entry retained :=
  let first : Canonical := ⟨entry.1.vector.x, entry.1.vector.y⟩
  let last : Canonical := ⟨retained.right.x, retained.right.y⟩
  let edge := Segment.segment coordinatePolynomial first last
  let comparison := Comparison.ofSegmentEdge (by decide : (0 : Rational) < 1) edge first last rfl
    (corner_rays_oriented entry retained).ne'
  ⟨first, last, edge, comparison, rfl, rfl, rfl⟩

/-- The exact saved corner/chord tuple retains its original filling, side bank and physical scan. -/
private abbrev CornerWithChord :=
  (saved : ((filling : (retained : (entry : FramedStrip) × CornerGrid entry) × CornerFilling retained.2) ×
    CornerSides filling.1.2)) × CornerChord saved.1.1.1 saved.1.1.2

/-- Retain the same physical corner parents while constructing each distinct original raw chord once. -/
private def cornerRawCaches : List ((saved : CornerWithChord) ×
    CornerRawChord saved.1.1.1.1 saved.1.1.1.2) :=
  cornerChordCaches.map fun saved => ⟨saved, cornerRawChord saved.1.1.1.1 saved.1.1.1.2⟩

/-- The same retained raw chord reads its original affine endpoint interpolation. -/
private theorem corner_raw_chord_value (entry : FramedStrip) (retained : CornerGrid entry)
    (chord : CornerRawChord entry retained) (time : Rational) :
    SegmentValue chord.2.2.1 chord.1 chord.2.1 time :=
  segment_edge_value chord.2.2.1 chord.1 chord.2.1 chord.2.2.2.property.2.2 time

/-- The retained original raw chord has the same actual unit parameter endpoints. -/
private theorem corner_raw_chord_unit (entry : FramedStrip) (retained : CornerGrid entry)
    (chord : CornerRawChord entry retained) : chord.2.2.1.start = 0 ∧ chord.2.2.1.stop = 1 :=
  ⟨(congrArg PolynomialEdge.start chord.2.2.2.property.2.2).trans (Segment.coordinate_parameters chord.1 chord.2.1).1,
    (congrArg PolynomialEdge.stop chord.2.2.2.property.2.2).trans (Segment.coordinate_parameters chord.1 chord.2.1).2⟩

/-- The raw endpoint caches retain the genuine original positive corner determinant. -/
private theorem corner_raw_chord_oriented (entry : FramedStrip) (retained : CornerGrid entry)
    (chord : CornerRawChord entry retained) :
    0 < chord.1.re * chord.2.1.im - chord.1.im * chord.2.1.re := by
  have points := congrArg₂ (fun first last : Canonical => first.re * last.im - first.im * last.re)
    chord.2.2.2.property.1 chord.2.2.2.property.2.1
  exact (corner_rays_oriented entry retained).trans_eq points.symm

/-- Every saved left-side leaf has its genuine original parent left coordinate. -/
private theorem corner_left_side {entry : FramedStrip} (retained : CornerGrid entry)
    (sides : CornerSides retained) (index : Fin (sides.2.val 3).length) :
    let prepared := retained.prepared
    let code := (sides.2.val 3)[index.val]'index.isLt
    (prepared.leaves[code.val]'code.isLt).xLower = 0 := by
  let prepared := retained.prepared
  have words := corner_side_codes retained sides 3
  let selected := Fin.cast (congrArg List.length words) index
  have code := getElem_congr words (Eq.refl index.val) index.isLt
  have actual := Grid.boundaryIndices_on_side prepared 3 selected
  exact (congrArg (fun code : Fin prepared.leaves.length =>
    (prepared.leaves[code.val]'code.isLt).xLower) code).trans actual

/-- The raw corner interpolation reads its same cached affine endpoint pair. -/
private theorem corner_raw_affine (entry : FramedStrip) (retained : CornerGrid entry)
    (chord : CornerRawChord entry retained) (time : Rational) :
    cornerVector entry.1.vector retained.right time =
      (⟨chord.1.re + time * (chord.2.1.re - chord.1.re),
        chord.1.im + time * (chord.2.1.im - chord.1.im)⟩ : Point Rational) := by
  have scalar (first last time : Rational) : (1 - time) * first + time * last =
      first + time * (last - first) := by ring1
  have firstX := congrArg Canonical.re chord.2.2.2.property.1
  have firstY := congrArg Canonical.im chord.2.2.2.property.1
  have lastX := congrArg Canonical.re chord.2.2.2.property.2.1
  have lastY := congrArg Canonical.im chord.2.2.2.property.2.1
  apply Point.ext
  · exact (scalar entry.1.vector.x retained.right.x time).trans
      (congrArg₂ (fun first last : Rational => first + time * (last - first)) firstX.symm lastX.symm)
  · exact (scalar entry.1.vector.y retained.right.y time).trans
      (congrArg₂ (fun first last : Rational => first + time * (last - first)) firstY.symm lastY.symm)

/-- The same independently scanned left leaves traverse their actual raw corner chord in decreasing order. -/
private theorem corner_left_value (entry : FramedStrip) (retained : CornerGrid entry)
    (sides : CornerSides retained) (chord : CornerRawChord entry retained)
    (index : Fin (sides.2.val 3).length) (time : Rational) :
    let prepared := retained.prepared
    let code := (sides.2.val 3)[index.val]'index.isLt
    let leaf := prepared.leaves[code.val]'code.isLt
    let coordinate := leaf.yUpper + time * (leaf.yLower - leaf.yUpper)
    Path.value (Grid.boundaryPath prepared 3 code) (1 : Rational) time =
      ⟨chord.1.re + coordinate * (chord.2.1.re - chord.1.re),
        chord.1.im + coordinate * (chord.2.1.im - chord.1.im)⟩ := by
  let prepared := retained.prepared
  let code := (sides.2.val 3)[index.val]'index.isLt
  let leaf := prepared.leaves[code.val]'code.isLt
  let point := Affine.line (Corners.sideStart leaf 3) (Corners.sideFinish leaf 3 - Corners.sideStart leaf 3) time
  have original := Grid.boundaryPath_value prepared retained.canonicalVertices 3 code time
  have horizontal : point.re = 0 := by
    have left : leaf.xLower = 0 := corner_left_side retained sides index
    change leaf.xLower + (time * (leaf.xLower - leaf.xLower) - 0 * (leaf.yLower - leaf.yUpper)) = 0
    exact (show leaf.xLower + (time * (leaf.xLower - leaf.xLower) -
      0 * (leaf.yLower - leaf.yUpper)) = leaf.xLower by ring1).trans left
  have vertical : point.im = leaf.yUpper + time * (leaf.yLower - leaf.yUpper) := by
    change leaf.yUpper + (time * (leaf.yLower - leaf.yUpper) + 0 * (leaf.xLower - leaf.xLower)) = _
    ring1
  have parameter : point = (⟨0, leaf.yUpper + time * (leaf.yLower - leaf.yUpper)⟩ : Canonical) :=
    Canonical.ext horizontal vertical
  have actual := (congrArg (Grid.image (retained.coefficients 0) (retained.coefficients 1)) parameter).trans
    ((corner_grid_reference entry retained _).trans (corner_raw_affine entry retained chord _))
  exact original.trans (congrArg (fun target : Point Rational => (⟨target.x, target.y⟩ : Pair Rational 1)) actual)

/-- The exact left-leaf turn uses the inverse of its same retained raw whole-chord comparison. -/
private def LeftTurn (entry : FramedStrip) (retained : CornerGrid entry) (sides : CornerSides retained)
    (chord : CornerRawChord entry retained) : Prop :=
  let prepared := retained.prepared
  let codes := sides.2.val 3
  Lifted.sum (by decide : (0 : Rational) < 1)
    (fun index : Fin codes.length =>
      (Grid.boundaryComparison prepared 3 (codes[index.val]'index.isLt)).traversal.turn)
    (List.ofFn (fun index : Fin codes.length => index)) = chord.2.2.2.val.traversal.turn.inverse

/-- Genuine decreasing affine geometry derives the complete left word from its original retained raw chord. -/
private theorem corner_left_turn (entry : FramedStrip) (retained : CornerGrid entry)
    (sides : CornerSides retained) (chord : CornerRawChord entry retained) : LeftTurn entry retained sides chord := by
  let prepared := retained.prepared
  let codes := sides.2.val 3
  let edges := fun index : Fin codes.length => Grid.boundaryPath prepared 3 (codes[index.val]'index.isLt)
  let comparisons := fun index : Fin codes.length =>
    Grid.boundaryComparison prepared 3 (codes[index.val]'index.isLt)
  let intervalRead := fun code : Fin prepared.leaves.length =>
    let leaf := prepared.leaves[code.val]'code.isLt
    (⟨leaf.yUpper, leaf.yLower⟩ : EndpointInterval)
  let intervals := fun index : Fin codes.length => intervalRead (codes[index.val]'index.isLt)
  have chain : EndpointInterval.Chain 1 0 (List.ofFn intervals) := by
    have original := Grid.boundary_cells_chain prepared (fun point => point.im) 3
    change EndpointInterval.Chain 1 0 ((Grid.boundaryIndices prepared 3).map intervalRead) at original
    have words : codes.map intervalRead = (Grid.boundaryIndices prepared 3).map intervalRead :=
      congrArg (List.map intervalRead) (corner_side_codes retained sides 3)
    have ordered : List.ofFn intervals = (Grid.boundaryIndices prepared 3).map intervalRead :=
      (OfFn.Basic.ofFn_map_cast codes rfl intervalRead).trans words
    exact ordered.symm ▸ original
  let first : Pair Rational 1 := ⟨chord.1.re, chord.1.im⟩
  let last : Pair Rational 1 := ⟨chord.2.1.re, chord.2.1.im⟩
  have pieceUnit (index : Fin codes.length) : (edges index).start = 0 ∧ (edges index).stop = 1 :=
    Grid.boundaryPath_unit prepared 3 (codes[index.val]'index.isLt)
  have pieceNonnegative (index : Fin codes.length) : 0 ≤ (intervals index).finish :=
    (PreparedBoxPartitions.cells_refine prepared.actualDepth parameterBox
      (Grid.leaf_mem_cells prepared (codes[index.val]'index.isLt))).2.2.1
  have pieceProper (index : Fin codes.length) : (intervals index).finish < (intervals index).start :=
    (PreparedBoxPartitions.cells_proper prepared.actualDepth (box := parameterBox) ⟨by decide, by decide⟩
      (Grid.leaf_mem_cells prepared (codes[index.val]'index.isLt))).2
  exact Comparison.sum_turns_eq_inverse_of_affine_chain (parameter := (1 : Rational)) (by decide)
    chord.2.2.2.val edges comparisons intervals chain first last
    (corner_raw_chord_oriented entry retained chord) (corner_raw_chord_unit entry retained chord) pieceUnit
    (corner_raw_chord_value entry retained chord)
    (corner_left_value entry retained sides chord) pieceNonnegative pieceProper

/-- Each actual saved corner keeps both distinct whole chords while deriving its same left-word inverse turn. -/
private theorem corner_left_turns : ∀ item ∈ cornerRawCaches,
    let parent := item.1
    LeftTurn parent.1.1.1.1 parent.1.1.1.2 parent.1.2 item.2 := by
  intro item _member
  exact corner_left_turn item.1.1.1.1.1 item.1.1.1.1.2 item.1.1.2 item.2

/-- The same retained original Euclidean Gram constructor has its exact unit determinant. -/
private theorem reference_determinant : referenceForm.determinant = (1 : Rational) :=
  (Gram.ofCoefficients_determinant (1 : Rational) 0 1).trans (by decide)

/-- The same retained original reference Gram matrix has its genuine canonical parameter coefficients. -/
private theorem reference_canonical :
    referenceForm.matrix = (⟨1, 0, 0, referenceForm.determinant⟩ : Matrix2 Rational) :=
  (Gram.ofCoefficients_matrix (1 : Rational) 0 1).trans
    (congrArg (fun value : Rational => (⟨1, 0, 0, value⟩ : Matrix2 Rational)) reference_determinant.symm)

/-- The exact reference-turn proposition retains both the original comparison and corner-frame parent. -/
private def ReferenceTurn (entry : ReferenceFrame) {edge : PolynomialEdge}
    (comparison : Comparison edge (1 : Rational)) : Prop :=
  @HEq (Lifted (1 : Rational)) comparison.traversal.turn
    (Lifted referenceForm.determinant) (referenceCommon.corner entry.1)

/-- An independently retained affine segment derives the same original positive reference corner lift. -/
private theorem reference_segment_turn (entry : ReferenceFrame) (edge : PolynomialEdge)
    (first last : Canonical) (comparison : Comparison edge (1 : Rational))
    (original : edge = Segment.segment coordinatePolynomial first last)
    (first_eq : first =
      (let vector := (referenceCache.realization.face entry.1.face).triangle.edgeVectorAt entry.1.position
       (⟨vector.x, vector.y⟩ : Canonical)))
    (last_eq : last =
      (let vector := (referenceCache.realization.face entry.1.face).triangle.rightVectorAt entry.1.position
       (⟨vector.x, vector.y⟩ : Canonical))) : ReferenceTurn entry comparison := by
  let adopted : Comparison edge referenceForm.determinant :=
    comparison.castParameter reference_determinant.symm
  have reading := referenceCache.corner_segment_turn reference_canonical entry.1 entry.2 first last first_eq last_eq
    edge adopted original
  have retained : HEq comparison.traversal.turn adopted.traversal.turn :=
    (Comparison.castParameter_turn reference_determinant.symm comparison).symm
  exact retained.trans (heq_of_eq reading)

/-- The SAME independently scanned raw corner chord derives its original reference corner reading. -/
private theorem corner_raw_reference_turn (entry : FramedStrip) (retained : CornerGrid entry)
    (chord : CornerRawChord entry retained) : ReferenceTurn entry.1.entry chord.2.2.2.val := by
  have first := chord.2.2.2.property.1.trans
    (congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Canonical)) entry.1.vector_eq)
  have last := chord.2.2.2.property.2.1.trans
    (congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Canonical)) retained.right_eq)
  exact reference_segment_turn entry.1.entry chord.2.2.1 chord.1 chord.2.1 chord.2.2.2.val
    chord.2.2.2.property.2.2 first last

/-- The same independent reference scan bank reads its original retained corner enumeration. -/
private theorem reference_corner_occurrences : referenceCornerPaths.map (fun entry => entry.1.1) =
    referenceCache.enumeration.faces :=
  @Map.map_comp_eq ReferenceCornerPath ReferenceFrame PhysicalCorner
    (fun item => item.1) (fun item => item.1) referenceCornerPaths referenceFrames
    referenceCache.enumeration.faces reference_corner_paths_original reference_frames_original

/-- Read the original saved reference path at its same bounded corner code without reconstructing the frame or scan. -/
private def referenceCornerAt (corner : PhysicalCorner) :=
  @CornerEnumeration.getOfMap triangulated.mesh.vertices.length
    (PreparedBoxTriangulation.boxTriangles CoefficientGrid.prepared.leaves).length triangulated.mesh.triangulation
    triangulated.gluing linkOrders ReferenceCornerPath active_manifold referenceCache.enumeration
    referenceCornerPaths (fun entry => entry.1.1) reference_corner_occurrences corner

/-- Read the same independently retained reference comparison at its proved unit parameter index. -/
private def referenceCornerOne (corner : PhysicalCorner) :
    Comparison (referenceCornerAt corner).val.2.1 (1 : Rational) :=
  (referenceCornerAt corner).val.2.2.val.castParameter reference_determinant

/-- Both independently retained scans of the same raw/reference corner derive identical complete turns. -/
private theorem corner_raw_scan_reference (entry : FramedStrip) (retained : CornerGrid entry)
    (chord : CornerRawChord entry retained) :
    chord.2.2.2.val.traversal.turn = (referenceCornerOne entry.1.entry.1).traversal.turn := by
  let actual := referenceCornerAt entry.1.entry.1
  have reading : actual.val.2.2.val.traversal.turn = referenceCommon.corner entry.1.entry.1 :=
    actual.val.2.2.property.2.trans (congrArg referenceCommon.corner actual.property)
  have same : HEq chord.2.2.2.val.traversal.turn actual.val.2.2.val.traversal.turn :=
    (corner_raw_reference_turn entry retained chord).trans (heq_of_eq reading.symm)
  exact eq_of_heq (same.trans (Comparison.castParameter_turn reference_determinant actual.val.2.2.val).symm)

/-- Every same retained raw corner is compared with the original independent reference scan at its actual code. -/
private theorem corner_raw_reference_turns : ∀ item ∈ cornerRawCaches,
    let parent := item.1
    item.2.2.2.2.val.traversal.turn =
      (referenceCornerOne parent.1.1.1.1.1.entry.1).traversal.turn := by
  intro item _member
  exact corner_raw_scan_reference item.1.1.1.1.1 item.1.1.1.1.2 item.2

/-- A genuine positive scalar product gives a positive shared floor for both actual coordinate squares. -/
private theorem minimum_sq_positive (first last : Rational) (product : 0 < first * last) :
    0 < min (first ^ 2) (last ^ 2) := by
  have firstNonzero : first ≠ 0 := by
    intro zero
    exact product.ne' ((congrArg (fun value : Rational => value * last) zero).trans
      (by ring1 : (0 : Rational) * last = 0))
  have lastNonzero : last ≠ 0 := by
    intro zero
    exact product.ne' ((congrArg (fun value : Rational => first * value) zero).trans
      (by ring1 : first * (0 : Rational) = 0))
  change 0 < if first ^ 2 ≤ last ^ 2 then first ^ 2 else last ^ 2
  by_cases ordered : first ^ 2 ≤ last ^ 2
  · rewrite [ite_eq_left ordered]
    exact Arithmetic.exact_rational_sq_pos firstNonzero
  · rewrite [ite_eq_right ordered]
    exact Arithmetic.exact_rational_sq_pos lastNonzero

/-- Every point of the same actual right-ray connector stays in its genuine selected-coordinate half-plane. -/
private theorem corner_right_connector_product (entry : FramedStrip) (retained : CornerGrid entry)
    (scale : Rational) (inside : 0 ≤ scale ∧ scale ≤ 1) :
    let point := triangulated.mesh.coordinate entry.1.entry.1.edge.start
    let axis := Point.Vector.Pivot.axis retained.right
    0 < Point.Vector.Pivot.coordinate axis retained.right *
      Point.Vector.Pivot.coordinate axis (image point retained.right scale) := by
  let point := triangulated.mesh.coordinate entry.1.entry.1.edge.start
  have nonzero : retained.right ≠ ⟨0, 0⟩ := by
    intro zero
    exact (referenceCache.realization.face entry.1.entry.1.face).triangle.rightVectorAt_nonzero entry.1.entry.1.position
      (retained.right_eq.symm.trans zero)
  have pointInside : box.Contains point :=
    Grid.corner_inside CoefficientGrid.prepared triangulated.mesh prepared_vertices entry.1.entry.1
  exact Point.Vector.Pivot.product_positive_of_displacement retained.right
    (image point retained.right scale) (retained.right.x ^ 2 + retained.right.y ^ 2)
    (vector_positive retained.right nonzero) (Basic.le_refl _)
    (image_near_strict point retained.right scale nonzero pointInside inside)

/-- The actual right ray and its same retained physical frame image have genuine selected-coordinate product. -/
private theorem corner_right_product (entry : FramedStrip) (retained : CornerGrid entry) :
    let axis := Point.Vector.Pivot.axis retained.right
    0 < Point.Vector.Pivot.coordinate axis
      (Point.Vector.transform entry.2.1.2.map.matrix retained.right) *
      Point.Vector.Pivot.coordinate axis retained.right := by
  let point := triangulated.mesh.coordinate entry.1.entry.1.edge.start
  have product := corner_right_connector_product entry retained 1 ⟨by decide, by decide⟩
  have target : image point retained.right 1 = Point.Vector.transform entry.2.1.2.map.matrix retained.right :=
    (image_one point retained.right).trans
      (congrArg (fun matrix : Matrix2 Rational => Point.Vector.transform matrix retained.right)
        (frame_matrix point entry.2.1.1 entry.2.1.2).symm)
  exact product.trans_eq ((congrArg (fun value : Point Rational =>
    Point.Vector.Pivot.coordinate (Point.Vector.Pivot.axis retained.right) retained.right *
      Point.Vector.Pivot.coordinate (Point.Vector.Pivot.axis retained.right) value) target).trans (by ring1))

/-- The same saved corner retains one actual reversed right-ray frame connector and its independent original scan. -/
private abbrev CornerTopChord (entry : FramedStrip) (retained : CornerGrid entry) :=
  (first last : Canonical) × (edge : PolynomialEdge) ×
    {_comparison : Comparison edge (1 : Rational) //
      first = (let vector := Point.Vector.transform entry.2.1.2.map.matrix retained.right
        (⟨vector.x, vector.y⟩ : Canonical)) ∧
      last = (⟨retained.right.x, retained.right.y⟩ : Canonical) ∧
      edge = Segment.segment coordinatePolynomial first last}

/-- Construct the original top connector once from the supplied frame image and its same nonzero right ray. -/
private def cornerTopChord (entry : FramedStrip) (retained : CornerGrid entry) : CornerTopChord entry retained :=
  let firstVector := Point.Vector.transform entry.2.1.2.map.matrix retained.right
  let first : Canonical := ⟨firstVector.x, firstVector.y⟩
  let last : Canonical := ⟨retained.right.x, retained.right.y⟩
  let axis := Point.Vector.Pivot.axis retained.right
  let firstCoordinate := if axis then first.im else first.re
  let lastCoordinate := if axis then last.im else last.re
  let initialSquare := firstCoordinate ^ 2
  let terminalSquare := lastCoordinate ^ 2
  let floor := min initialSquare terminalSquare
  have product : 0 < firstCoordinate * lastCoordinate := corner_right_product entry retained
  let edge := Segment.segment coordinatePolynomial first last
  let comparison := Comparison.ofSegmentPivot (by decide) edge first last rfl axis floor
    (minimum_sq_positive firstCoordinate lastCoordinate product)
    (Basic.min_le_left initialSquare terminalSquare) (Basic.min_le_right initialSquare terminalSquare) product.le
  ⟨first, last, edge, comparison, rfl, rfl, rfl⟩

/-- Preserve every complete saved physical/raw corner parent while constructing its one original whole top connector. -/
private def cornerTopCaches : List ((saved : (parent : CornerWithChord) ×
    CornerRawChord parent.1.1.1.1 parent.1.1.1.2) ×
      CornerTopChord saved.1.1.1.1.1 saved.1.1.1.1.2) :=
  cornerRawCaches.map fun saved => ⟨saved, cornerTopChord saved.1.1.1.1.1 saved.1.1.1.1.2⟩

/-- The original affine interpolation ends at its same retained second corner ray. -/
private theorem cornerVector_one (left right : Point Rational) : cornerVector left right 1 = right := by
  have scalar (first last : Rational) : (1 - 1) * first + 1 * last = last := by ring1
  exact Point.ext (scalar left.x right.x) (scalar left.y right.y)

/-- The top of the same original corner grid is its actual whole right-ray frame connector. -/
private theorem corner_grid_top (entry : FramedStrip) (retained : CornerGrid entry) (scale : Rational) :
    Grid.image (retained.coefficients 0) (retained.coefficients 1) (⟨scale, 1⟩ : Canonical) =
      image (triangulated.mesh.coordinate entry.1.entry.1.edge.start) retained.right scale :=
  (corner_grid_value entry retained ⟨scale, 1⟩).trans
    (congrArg (fun vector : Point Rational =>
      image (triangulated.mesh.coordinate entry.1.entry.1.edge.start) vector scale)
        (cornerVector_one entry.1.vector retained.right))

/-- Independent scalar endpoints read the reversed frame interpolation without opening a parent cache. -/
private theorem reverse_segment_value (edge : PolynomialEdge) (first last : Canonical)
    (source target : Point Rational) (original : edge = Segment.segment coordinatePolynomial first last)
    (first_eq : first = (⟨target.x, target.y⟩ : Canonical))
    (last_eq : last = (⟨source.x, source.y⟩ : Canonical)) (time : Rational) :
    Path.value edge (1 : Rational) time =
      ⟨source.x + (1 - time) * (target.x - source.x), source.y + (1 - time) * (target.y - source.y)⟩ := by
  have reading := segment_edge_value edge first last original time
  have points := congrArg₂ (fun first last : Canonical =>
    (⟨first.re + time * (last.re - first.re), first.im + time * (last.im - first.im)⟩ : Pair Rational 1))
      first_eq last_eq
  have scalar (source target time : Rational) : target + time * (source - target) =
      source + (1 - time) * (target - source) := by ring1
  exact reading.trans (points.trans (Pair.ext (scalar source.x target.x time) (scalar source.y target.y time)))

/-- The retained whole top chord reads the same original physical interpolation in reversed scale. -/
private theorem corner_top_chord_value (entry : FramedStrip) (retained : CornerGrid entry)
    (chord : CornerTopChord entry retained) (time : Rational) :
    Path.value chord.2.2.1 (1 : Rational) time =
      let target := image (triangulated.mesh.coordinate entry.1.entry.1.edge.start) retained.right (1 - time)
      (⟨target.x, target.y⟩ : Pair Rational 1) := by
  have reading := reverse_segment_value chord.2.2.1 chord.1 chord.2.1 retained.right
    (Point.Vector.transform entry.2.1.2.map.matrix retained.right) chord.2.2.2.property.2.2
    chord.2.2.2.property.1 chord.2.2.2.property.2.1 time
  have frameReading := congrArg (fun matrix : Matrix2 Rational => Point.Vector.transform matrix retained.right)
    (frame_matrix _ entry.2.1.1 entry.2.1.2)
  exact reading.trans (congrArg (fun target : Point Rational =>
    (⟨retained.right.x + (1 - time) * (target.x - retained.right.x),
      retained.right.y + (1 - time) * (target.y - retained.right.y)⟩ : Pair Rational 1)) frameReading)

/-- The original top chord retains its genuine original unit parameter endpoints. -/
private theorem corner_top_chord_unit (entry : FramedStrip) (retained : CornerGrid entry)
    (chord : CornerTopChord entry retained) : chord.2.2.1.start = 0 ∧ chord.2.2.1.stop = 1 :=
  ⟨(congrArg PolynomialEdge.start chord.2.2.2.property.2.2).trans (Segment.coordinate_parameters chord.1 chord.2.1).1,
    (congrArg PolynomialEdge.stop chord.2.2.2.property.2.2).trans (Segment.coordinate_parameters chord.1 chord.2.1).2⟩

/-- Every code of the same retained top word lies on its original parent upper side. -/
private theorem corner_top_side {entry : FramedStrip} (retained : CornerGrid entry)
    (sides : CornerSides retained) (index : Fin (sides.2.val 2).length) :
    let prepared := retained.prepared
    let code := (sides.2.val 2)[index.val]'index.isLt
    (prepared.leaves[code.val]'code.isLt).yUpper = 1 := by
  let prepared := retained.prepared
  have words := corner_side_codes retained sides 2
  let selected := Fin.cast (congrArg List.length words) index
  have code := getElem_congr words (Eq.refl index.val) index.isLt
  have actual := Grid.boundaryIndices_on_side prepared 2 selected
  exact (congrArg (fun code : Fin prepared.leaves.length =>
    (prepared.leaves[code.val]'code.isLt).yUpper) code).trans actual

/-- Each actual top leaf reads the same original reversed right-ray connector on its retained interval. -/
private theorem corner_top_value (entry : FramedStrip) (retained : CornerGrid entry)
    (sides : CornerSides retained) (index : Fin (sides.2.val 2).length) (time : Rational) :
    let prepared := retained.prepared
    let code := (sides.2.val 2)[index.val]'index.isLt
    let leaf := prepared.leaves[code.val]'code.isLt
    let target := image (triangulated.mesh.coordinate entry.1.entry.1.edge.start) retained.right
      (leaf.xUpper + time * (leaf.xLower - leaf.xUpper))
    Path.value (Grid.boundaryPath prepared 2 code) (1 : Rational) time =
      (⟨target.x, target.y⟩ : Pair Rational 1) := by
  let prepared := retained.prepared
  let code := (sides.2.val 2)[index.val]'index.isLt
  let leaf := prepared.leaves[code.val]'code.isLt
  let point := Affine.line (Corners.sideStart leaf 2) (Corners.sideFinish leaf 2 - Corners.sideStart leaf 2) time
  have original := Grid.boundaryPath_value prepared retained.canonicalVertices 2 code time
  have horizontal : point.re = leaf.xUpper + time * (leaf.xLower - leaf.xUpper) := by
    change leaf.xUpper + (time * (leaf.xLower - leaf.xUpper) - 0 * (leaf.yUpper - leaf.yUpper)) = _
    ring1
  have vertical : point.im = 1 := by
    have top : leaf.yUpper = 1 := corner_top_side retained sides index
    change leaf.yUpper + (time * (leaf.yUpper - leaf.yUpper) + 0 * (leaf.xLower - leaf.xUpper)) = 1
    exact (show leaf.yUpper + (time * (leaf.yUpper - leaf.yUpper) +
      0 * (leaf.xLower - leaf.xUpper)) = leaf.yUpper by ring1).trans top
  have parameter : point = (⟨leaf.xUpper + time * (leaf.xLower - leaf.xUpper), 1⟩ : Canonical) :=
    Canonical.ext horizontal vertical
  have actual := (congrArg (Grid.image (retained.coefficients 0) (retained.coefficients 1)) parameter).trans
    (corner_grid_top entry retained _)
  exact original.trans (congrArg (fun target : Point Rational => (⟨target.x, target.y⟩ : Pair Rational 1)) actual)

/-- Reversing a true unit parameter retains both actual unit interval inequalities. -/
private theorem reverse_unit {time : Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    0 ≤ 1 - time ∧ 1 - time ≤ 1 := by
  exact ⟨Arithmetic.sub_nonneg_direct inside.2,
    (Arithmetic.sub_le_sub_left_direct inside.1 1).trans_eq (by decide : (1 : Rational) - 0 = 1)⟩

/-- The exact top-word reading retains the same original leaf scans and independently scanned whole connector. -/
private def TopTurn (entry : FramedStrip) (retained : CornerGrid entry) (sides : CornerSides retained)
    (chord : CornerTopChord entry retained) : Prop :=
  let prepared := retained.prepared
  let codes := sides.2.val 2
  Lifted.sum (by decide : (0 : Rational) < 1)
    (fun index : Fin codes.length =>
      (Grid.boundaryComparison prepared 2 (codes[index.val]'index.isLt)).traversal.turn)
    (List.ofFn (fun index : Fin codes.length => index)) = chord.2.2.2.val.traversal.turn

/-- Genuine top-leaf geometry identifies the complete retained top word with its independent whole connector. -/
private theorem corner_top_turn (entry : FramedStrip) (retained : CornerGrid entry)
    (sides : CornerSides retained) (chord : CornerTopChord entry retained) : TopTurn entry retained sides chord := by
  let prepared := retained.prepared
  let codes := sides.2.val 2
  let edges := fun index : Fin codes.length => Grid.boundaryPath prepared 2 (codes[index.val]'index.isLt)
  let comparisons := fun index : Fin codes.length =>
    Grid.boundaryComparison prepared 2 (codes[index.val]'index.isLt)
  let intervalRead := fun code : Fin prepared.leaves.length =>
    let leaf := prepared.leaves[code.val]'code.isLt
    (⟨leaf.xUpper, leaf.xLower⟩ : EndpointInterval)
  let intervals := fun index : Fin codes.length => intervalRead (codes[index.val]'index.isLt)
  let point := triangulated.mesh.coordinate entry.1.entry.1.edge.start
  let position := fun scale : Rational =>
    let target := image point retained.right scale
    (⟨target.x, target.y⟩ : Pair Rational 1)
  let whole := chord.2.2.2.val
  have chain : EndpointInterval.Chain 1 0 (List.ofFn intervals) := by
    have original := Grid.boundary_cells_chain prepared (fun point => point.re) 2
    change EndpointInterval.Chain 1 0 ((Grid.boundaryIndices prepared 2).map intervalRead) at original
    have words : codes.map intervalRead = (Grid.boundaryIndices prepared 2).map intervalRead :=
      congrArg (List.map intervalRead) (corner_side_codes retained sides 2)
    have ordered : List.ofFn intervals = (Grid.boundaryIndices prepared 2).map intervalRead :=
      (OfFn.Basic.ofFn_map_cast codes rfl intervalRead).trans words
    exact ordered.symm ▸ original
  have wholeUnit := corner_top_chord_unit entry retained chord
  have wholeValue (time : Rational) : Path.value chord.2.2.1 (1 : Rational) time = position (1 - time) :=
    corner_top_chord_value entry retained chord time
  have wholeInitial : Path.value chord.2.2.1 (1 : Rational) whole.interval.lower = position 1 :=
    (wholeValue whole.interval.lower).trans (congrArg position
      ((congrArg (fun time : Rational => 1 - time) (whole.start_eq.trans wholeUnit.1)).trans
        (by decide : (1 : Rational) - 0 = 1)))
  have wholeTerminal : Path.value chord.2.2.1 (1 : Rational) whole.interval.upper = position 0 :=
    (wholeValue whole.interval.upper).trans (congrArg position
      ((congrArg (fun time : Rational => 1 - time) (whole.stop_eq.trans wholeUnit.2)).trans
        (by decide : (1 : Rational) - 1 = 0)))
  have pieceValue (index : Fin codes.length) (time : Rational) :
      Path.value (edges index) (1 : Rational) time =
        position ((intervals index).start + time * ((intervals index).finish - (intervals index).start)) :=
    corner_top_value entry retained sides index time
  have pieceInitial (index : Fin codes.length) :
      Path.value (edges index) (1 : Rational) (comparisons index).interval.lower =
        position (intervals index).start := by
    have unit := Grid.boundaryPath_unit prepared 2 (codes[index.val]'index.isLt)
    have parameter := (comparisons index).start_eq.trans unit.1
    have scalar (first last : Rational) : first + 0 * (last - first) = first := by ring1
    exact (pieceValue index _).trans (congrArg position
      ((congrArg (fun time : Rational => (intervals index).start +
        time * ((intervals index).finish - (intervals index).start)) parameter).trans (scalar _ _)))
  have pieceTerminal (index : Fin codes.length) :
      Path.value (edges index) (1 : Rational) (comparisons index).interval.upper =
        position (intervals index).finish := by
    have unit := Grid.boundaryPath_unit prepared 2 (codes[index.val]'index.isLt)
    have parameter := (comparisons index).stop_eq.trans unit.2
    have scalar (first last : Rational) : first + 1 * (last - first) = last := by ring1
    exact (pieceValue index _).trans (congrArg position
      ((congrArg (fun time : Rational => (intervals index).start +
        time * ((intervals index).finish - (intervals index).start)) parameter).trans (scalar _ _)))
  let axis := Point.Vector.Pivot.axis retained.right
  let pivot := Point.Vector.Pivot.coordinate axis retained.right
  have wholeProducts (time : Rational) (inside : whole.interval.Contains time) :
      0 < pivot * (if axis then chord.2.2.1.imagPart else chord.2.2.1.realPart).eval time := by
    have parameter := reverse_unit (comparison_unit_time whole wholeUnit time inside)
    have physical := corner_right_connector_product entry retained (1 - time) parameter
    have reading := pivot_value time (image point retained.right (1 - time)) (wholeValue time) axis
    exact physical.trans_eq (congrArg (fun coordinate : Rational => pivot * coordinate) reading.symm)
  have pieceProducts (index : Fin codes.length) (time : Rational)
      (inside : (comparisons index).interval.Contains time) :
      0 < pivot * (if axis then (edges index).imagPart else (edges index).realPart).eval time := by
    let code := codes[index.val]'index.isLt
    let leaf := prepared.leaves[code.val]'code.isLt
    have unit := Grid.boundaryPath_unit prepared 2 code
    have parameter := comparison_unit_time (comparisons index) unit time inside
    have refined := PreparedBoxPartitions.cells_refine prepared.actualDepth parameterBox
      (Grid.leaf_mem_cells prepared code)
    have scaleInside : 0 ≤ leaf.xUpper + time * (leaf.xLower - leaf.xUpper) ∧
        leaf.xUpper + time * (leaf.xLower - leaf.xUpper) ≤ 1 :=
      Box.coordinate_between ⟨refined.1.trans leaf.x_valid, refined.2.1⟩
        ⟨refined.1, leaf.x_valid.trans refined.2.1⟩ parameter
    have physical := corner_right_connector_product entry retained _ scaleInside
    have reading := pivot_value time
      (image point retained.right (leaf.xUpper + time * (leaf.xLower - leaf.xUpper)))
      (corner_top_value entry retained sides index time) axis
    exact physical.trans_eq (congrArg (fun coordinate : Rational => pivot * coordinate) reading.symm)
  exact Comparison.sum_turns_eq_of_chain (by decide) whole edges comparisons intervals 1 0 chain position
    wholeInitial wholeTerminal pieceInitial pieceTerminal axis pivot wholeProducts pieceProducts

/-- Every same retained top cache derives its actual complete top-word turn from genuine whole-path geometry. -/
private theorem corner_top_turns : ∀ item ∈ cornerTopCaches,
    let parent := item.1.1
    TopTurn parent.1.1.1.1 parent.1.1.1.2 parent.1.2 item.2 := by
  intro item _member
  exact corner_top_turn item.1.1.1.1.1.1 item.1.1.1.1.1.2 item.1.1.1.2 item.2

/-- The same original segment provenance transports genuine endpoint products to its retained independent comparison. -/
private theorem segment_edge_products (edge : PolynomialEdge) (first last : Canonical)
    (comparison : Comparison edge (1 : Rational))
    (original : edge = Segment.segment coordinatePolynomial first last) (axis : Bool)
    (product : 0 < (if axis then first.im else first.re) * (if axis then last.im else last.re)) :
    Comparison.CoordinateProducts comparison axis := by
  have initialTime : comparison.interval.lower = 0 := comparison.start_eq.trans
    ((congrArg PolynomialEdge.start original).trans (Segment.coordinate_parameters first last).1)
  have terminalTime : comparison.interval.upper = 1 := comparison.stop_eq.trans
    ((congrArg PolynomialEdge.stop original).trans (Segment.coordinate_parameters first last).2)
  intro time inside
  have lower := inside.1
  have upper := inside.2
  rewrite [initialTime] at lower
  rewrite [terminalTime] at upper
  have paid := Segment.coordinate_product_pos first last axis product time ⟨lower, upper⟩
  have coordinate := congrArg (fun edge : PolynomialEdge =>
    (if axis then edge.imagPart else edge.realPart).eval time) original
  have initialCoordinate : (if axis then edge.imagPart else edge.realPart).eval comparison.interval.lower =
      (if axis then first.im else first.re) := by
    have edgeReading := congrArg (fun edge : PolynomialEdge =>
      (if axis then edge.imagPart else edge.realPart).eval comparison.interval.lower) original
    have timeReading := congrArg (fun time : Rational =>
      (if axis then (Segment.segment coordinatePolynomial first last).imagPart
        else (Segment.segment coordinatePolynomial first last).realPart).eval time) initialTime
    cases axis with
    | false =>
        have scalar : first.re + 0 * (last.re - first.re) = first.re := by ring1
        exact edgeReading.trans (timeReading.trans ((Segment.coordinate_real first last 0).trans scalar))
    | true =>
        have scalar : first.im + 0 * (last.im - first.im) = first.im := by ring1
        exact edgeReading.trans (timeReading.trans ((Segment.coordinate_imaginary first last 0).trans scalar))
  exact paid.trans_eq (congrArg₂ (fun first last : Rational => first * last)
    initialCoordinate.symm coordinate.symm)

/-- The same independently scanned whole top connector inherits true whole-interval coordinate products. -/
private theorem corner_top_products (entry : FramedStrip) (retained : CornerGrid entry)
    (chord : CornerTopChord entry retained) :
    Comparison.CoordinateProducts chord.2.2.2.val (Point.Vector.Pivot.axis retained.right) := by
  let axis := Point.Vector.Pivot.axis retained.right
  have first := congrArg (fun point : Canonical => if axis then point.im else point.re) chord.2.2.2.property.1
  have last := congrArg (fun point : Canonical => if axis then point.im else point.re) chord.2.2.2.property.2.1
  have product : 0 < (if axis then chord.1.im else chord.1.re) *
      (if axis then chord.2.1.im else chord.2.1.re) :=
    (corner_right_product entry retained).trans_eq (congrArg₂ (fun first last : Rational => first * last)
      first.symm last.symm)
  exact segment_edge_products chord.2.2.1 chord.1 chord.2.1 chord.2.2.2.val
    chord.2.2.2.property.2.2 axis product

/-- The actual cyclic dissection right ray is opposite the same preceding outgoing cached ray. -/
private theorem dissection_right_previous {form : Gram Rational} {a b c : Point Rational}
    (triangle : Dissection form a b c) (position : Fin 3) :
    triangle.rightVectorAt position = Point.Vector.opposite
      (triangle.edgeVectorAt (Corner.previousPosition position)) := by
  have positions := (by decide : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2) position
  rcases positions with first | second | third
  · cases first
    exact triangle.seams.1.symm
  · cases second
    exact triangle.seams.2.2
  · cases third
    exact (Point.Vector.opposite_opposite triangle.third.right).symm.trans
      (congrArg Point.Vector.opposite triangle.seams.2.1)

/-- The same saved previous strip ends at this actual corner's original physical vertex. -/
private theorem corner_previous_endpoint (entry : FramedStrip) (other : FramedAt entry.1.entry.1.previous) :
    other.val.1.endpoints.2 = triangulated.mesh.coordinate entry.1.entry.1.edge.start := by
  have next := (congrArg Corner.next other.property).trans (Corner.next_previous entry.1.entry.1)
  have endpoint := congrArg Corner.vertex next
  change other.val.1.entry.1.edge.finish = entry.1.entry.1.edge.start at endpoint
  exact other.val.1.finish_eq.trans (congrArg triangulated.mesh.coordinate endpoint)

/-- The original previous physical tangent is the genuine opposite of this same retained incoming corner ray. -/
private theorem corner_previous_vector (entry : FramedStrip) (retained : CornerGrid entry)
    (other : FramedAt entry.1.entry.1.previous) : other.val.1.vector = Point.Vector.opposite retained.right := by
  let triangle := (referenceCache.realization.face entry.1.entry.1.face).triangle
  have previous : other.val.1.vector = triangle.edgeVectorAt (Corner.previousPosition entry.1.entry.1.position) :=
    other.val.1.vector_eq.trans
      (congrArg (fun occurrence : PhysicalCorner =>
        (referenceCache.realization.face occurrence.face).triangle.edgeVectorAt occurrence.position) other.property)
  have right : retained.right = Point.Vector.opposite other.val.1.vector :=
    retained.right_eq.trans ((dissection_right_previous triangle entry.1.entry.1.position).trans
      (congrArg Point.Vector.opposite previous.symm))
  exact ((congrArg Point.Vector.opposite right).trans
    (Point.Vector.opposite_opposite other.val.1.vector)).symm

/-- The exact original top and preceding connector comparisons retain their own complete signed turns. -/
private def PreviousTopTurn (entry : FramedStrip) (retained : CornerGrid entry)
    (chord : CornerTopChord entry retained) (other : FramedAt entry.1.entry.1.previous) : Prop :=
  chord.2.2.2.val.traversal.turn =
    (Path.Filling.comparison other.val.1.strip.2.val.originalComparisons (connectorSlot true)).traversal.turn

/-- The same preceding physical connector is the actual all-time negative of the retained top chord.

Original endpoint meetings, opposite dissection rays and the linear
frame action derive this point reading. Both original path and scan
owners remain unchanged; no turn or winding equation is assumed.
-/
private theorem corner_top_opposite (entry : FramedStrip) (retained : CornerGrid entry)
    (chord : CornerTopChord entry retained) (other : FramedAt entry.1.entry.1.previous) (time : Rational) :
    Path.value (Path.Filling.path other.val.1.strip.2.val.originalPaths (connectorSlot true)) (1 : Rational) time =
      -Path.value chord.2.2.1 (1 : Rational) time := by
  let source := other.val.1
  let point := triangulated.mesh.coordinate entry.1.entry.1.edge.start
  have oldValue := strip_connector_value source.endpoints.1 source.endpoints.2 source.vector source.strip true time
  have newValue := corner_top_chord_value entry retained chord time
  have pointReading := (congrArg₂ (fun point vector => image point vector (1 - time))
    (corner_previous_endpoint entry other) (corner_previous_vector entry retained other)).trans
      (image_opposite point retained.right (1 - time))
  have pairs := congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Pair Rational 1)) pointReading
  exact oldValue.trans (pairs.trans (congrArg (fun value : Pair Rational 1 => -value) newValue).symm)

/-- Actual opposite rays and physical endpoint meetings identify both full independently scanned affine connectors. -/
private theorem corner_top_previous_turn (entry : FramedStrip) (retained : CornerGrid entry)
    (chord : CornerTopChord entry retained) (other : FramedAt entry.1.entry.1.previous) :
    PreviousTopTurn entry retained chord other := by
  let source := other.val.1
  let oldPath := Path.Filling.path source.strip.2.val.originalPaths (connectorSlot true)
  let oldComparison := Path.Filling.comparison source.strip.2.val.originalComparisons (connectorSlot true)
  have firstUnit := corner_top_chord_unit entry retained chord
  have secondUnit := strip_connector_unit source.endpoints.1 source.endpoints.2 source.vector source.strip true
  have real (time : Rational) : chord.2.2.1.realPart.eval time =
      chord.1.re + time * (chord.2.1.re - chord.1.re) :=
    congrArg (fun value : Pair Rational 1 => value.re)
      (segment_edge_value chord.2.2.1 chord.1 chord.2.1 chord.2.2.2.property.2.2 time)
  have imaginary (time : Rational) : chord.2.2.1.imagPart.eval time =
      chord.1.im + time * (chord.2.1.im - chord.1.im) :=
    congrArg (fun value : Pair Rational 1 => value.im)
      (segment_edge_value chord.2.2.1 chord.1 chord.2.1 chord.2.2.2.property.2.2 time)
  have opposite (time : Rational) : Path.value oldPath (1 : Rational) time =
      -Path.value chord.2.2.1 (1 : Rational) time := corner_top_opposite entry retained chord other time
  have actual := Comparison.turn_eq_of_opposite_affine (parameter := (1 : Rational))
    chord.2.2.2.val oldComparison chord.1 chord.2.1 real imaginary
    firstUnit.1 firstUnit.2 secondUnit.1 secondUnit.2 opposite
    _ _ (corner_top_products entry retained chord)
    (strip_products source.endpoints.1 source.endpoints.2 source.vector source.strip (connectorSlot true))
  exact actual.symm

/-- The exact saved top cache retains the complete physical, filling, raw and original top-scan parents. -/
private abbrev CornerTopCache :=
  (saved : (parent : CornerWithChord) × CornerRawChord parent.1.1.1.1 parent.1.1.1.2) ×
    CornerTopChord saved.1.1.1.1.1 saved.1.1.1.1.2

/-- Adopt each original previous physical occurrence once while preserving every same complete saved top parent. -/
private def cornerPreviousCaches : List ((saved : CornerTopCache) ×
    FramedAt saved.1.1.1.1.1.1.1.entry.1.previous) :=
  cornerTopCaches.map fun saved => ⟨saved, framedStripAt saved.1.1.1.1.1.1.1.entry.1.previous⟩

/-- Every actual saved top connector derives agreement with its same retained original preceding physical connector. -/
private theorem corner_previous_turns : ∀ item ∈ cornerPreviousCaches,
    let saved := item.1
    PreviousTopTurn saved.1.1.1.1.1.1 saved.1.1.1.1.1.2 saved.2 item.2 := by
  intro item _member
  exact corner_top_previous_turn item.1.1.1.1.1.1.1 item.1.1.1.1.1.1.2 item.1.2 item.2

/-- The same corner parent retains its four actual original incidence-selected slot words. -/
private abbrev CornerSlots {entry : FramedStrip} (retained : CornerGrid entry)
    (filling : CornerFilling retained) (sides : CornerSides retained) :=
  let prepared := retained.prepared
  {slots : VectorData (List (Fin filling.realization.mesh.triangulation.boundary.length)) 4 //
    ∀ side, List.Forall₂ (fun code boundary =>
      filling.realization.incidence.slot (Grid.boundaryCorner prepared filling.realization.mesh code side) =
        .boundary boundary)
        (sides.2.val side) (slots side)}

/-- Adopt each supplied actual corner side-code bank through its same original checked slot reader once. -/
private def cornerSlots {entry : FramedStrip} (retained : CornerGrid entry)
    (filling : CornerFilling retained) (sides : CornerSides retained) : CornerSlots retained filling sides :=
  let prepared := retained.prepared
  let slots := Grid.boundarySlots prepared filling.realization.mesh filling.realization.incidence
    ⟨by decide, by decide⟩ retained.canonicalVertices sides.2.val (corner_side_codes retained sides)
  ⟨slots, Grid.boundarySlots_retained prepared filling.realization.mesh filling.realization.incidence
    ⟨by decide, by decide⟩ retained.canonicalVertices sides.2.val (corner_side_codes retained sides)⟩

/-- The same previous-corner cache preserves every complete top, physical, raw and reference parent. -/
private abbrev CornerPreviousCache :=
  (saved : CornerTopCache) × FramedAt saved.1.1.1.1.1.1.1.entry.1.previous

/-- The exact slot-cache family is indexed by its same retained original corner side and filling owners. -/
private abbrev CornerPreviousSlots (saved : CornerPreviousCache) :=
  let parent := saved.1.1.1.1
  CornerSlots parent.1.1.2 parent.1.2 parent.2

/-- Retain all original corner parents while materializing each actual four-word slot bank once. -/
private def cornerSlotCaches : List ((saved : CornerPreviousCache) × CornerPreviousSlots saved) :=
  cornerPreviousCaches.map fun saved =>
    let parent := saved.1.1.1.1
    ⟨saved, cornerSlots parent.1.1.2 parent.1.2 parent.2⟩

/-- The exact four-word zero reading uses the same retained leaf comparisons in their actual ordered side banks. -/
private def FourSideTurnZero {entry : FramedStrip} (retained : CornerGrid entry)
    (sides : CornerSides retained) : Prop :=
  let prepared := retained.prepared
  Lifted.sum (by decide : (0 : Rational) < 1)
    (fun side : Fin 4 => Lifted.sum (by decide)
      (fun code => (Grid.boundaryComparison prepared side code).traversal.turn) (sides.2.val side))
    (List.ofFn (fun side : Fin 4 => side)) = Lifted.zero (by decide)

/-- Genuine original side-slot permutation identifies all four saved words with the same filled corner boundary. -/
private theorem corner_four_side_zero {entry : FramedStrip} (retained : CornerGrid entry)
    (filling : CornerFilling retained) (sides : CornerSides retained) (slots : CornerSlots retained filling sides) :
    FourSideTurnZero retained sides :=
  Grid.boundary_sides_turn_zero retained.prepared filling.realization.mesh filling.realization.gluing
    filling.realization.incidence filling.originalPaths filling.pathReadback filling.originalComparisons
    filling.comparisonReadback ⟨by decide, by decide⟩ retained.canonicalVertices
    filling.realization.vertices_nodup (corner_filling_reduced retained filling)
    sides.1 sides.2.property.1 sides.2.val sides.2.property.2 slots.val slots.property

/-- Every saved actual four-word occurrence bank derives zero from its same original corner filling. -/
private theorem corner_four_side_turns : ∀ item ∈ cornerSlotCaches,
    let parent := item.1.1.1.1.1
    FourSideTurnZero parent.1.1.2 parent.2 := by
  intro item _member
  let parent := item.1.1.1.1.1
  exact corner_four_side_zero parent.1.1.2 parent.1.2 parent.2 item.2

/-- The original unit parameter box reads its bottom interpolation without opening a physical cache. -/
private theorem parameter_bottom (time : Rational) :
    Affine.line (Corners.sideStart parameterBox 0)
      (Corners.sideFinish parameterBox 0 - Corners.sideStart parameterBox 0) time = (⟨time, 0⟩ : Canonical) := by
  apply Canonical.ext
  · change (0 : Rational) + (time * (1 - 0) - 0 * (0 - 0)) = time
    ring1
  · change (0 : Rational) + (time * (0 - 0) + 0 * (1 - 0)) = 0
    ring1

/-- The original unit parameter box reads its right interpolation in increasing corner time. -/
private theorem parameter_right (time : Rational) :
    Affine.line (Corners.sideStart parameterBox 1)
      (Corners.sideFinish parameterBox 1 - Corners.sideStart parameterBox 1) time = (⟨1, time⟩ : Canonical) := by
  apply Canonical.ext
  · change (1 : Rational) + (time * (1 - 1) - 0 * (1 - 0)) = 1
    ring1
  · change (0 : Rational) + (time * (1 - 0) + 0 * (1 - 1)) = time
    ring1

/-- The original unit parameter box reads its top interpolation in decreasing scale. -/
private theorem parameter_top (time : Rational) :
    Affine.line (Corners.sideStart parameterBox 2)
      (Corners.sideFinish parameterBox 2 - Corners.sideStart parameterBox 2) time = (⟨1 - time, 1⟩ : Canonical) := by
  apply Canonical.ext
  · change (1 : Rational) + (time * (0 - 1) - 0 * (1 - 1)) = 1 - time
    ring1
  · change (1 : Rational) + (time * (1 - 1) + 0 * (0 - 1)) = 1
    ring1

/-- The original unit parameter box reads its left interpolation in decreasing corner time. -/
private theorem parameter_left (time : Rational) :
    Affine.line (Corners.sideStart parameterBox 3)
      (Corners.sideFinish parameterBox 3 - Corners.sideStart parameterBox 3) time = (⟨0, 1 - time⟩ : Canonical) := by
  apply Canonical.ext
  · change (0 : Rational) + (time * (0 - 0) - 0 * (0 - 1)) = 0
    ring1
  · change (1 : Rational) + (time * (0 - 1) + 0 * (0 - 0)) = 1 - time
    ring1

/-- The actual initial connector reads the bottom of its same retained physical corner homotopy. -/
private theorem corner_whole_bottom (entry : FramedStrip) (retained : CornerGrid entry) (time : Rational) :
    Path.value (Path.Filling.path entry.1.strip.2.val.originalPaths (connectorSlot false)) (1 : Rational) time =
      let point := Affine.line (Corners.sideStart parameterBox 0)
        (Corners.sideFinish parameterBox 0 - Corners.sideStart parameterBox 0) time
      let actual := Grid.image (retained.coefficients 0) (retained.coefficients 1) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1) := by
  have actual := strip_connector_value entry.1.endpoints.1 entry.1.endpoints.2 entry.1.vector entry.1.strip false time
  have grid := (congrArg (Grid.image (retained.coefficients 0) (retained.coefficients 1)) (parameter_bottom time)).trans
    (corner_grid_value entry retained ⟨time, 0⟩)
  have vector := congrArg (fun vector : Point Rational =>
    image (triangulated.mesh.coordinate entry.1.entry.1.edge.start) vector time)
    (cornerVector_zero entry.1.vector retained.right)
  have endpoint := congrArg (fun point : Canonical => image point entry.1.vector time)
    entry.1.start_eq.symm
  exact actual.trans (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1))
    (grid.trans (vector.trans endpoint)).symm)

/-- The same independently scanned physical corner chord reads the right side of its actual homotopy. -/
private theorem corner_whole_right (entry : FramedStrip) (retained : CornerGrid entry)
    (chord : CornerChord entry retained) (time : Rational) :
    Path.value chord.2.2.1 (1 : Rational) time =
      let point := Affine.line (Corners.sideStart parameterBox 1)
        (Corners.sideFinish parameterBox 1 - Corners.sideStart parameterBox 1) time
      let actual := Grid.image (retained.coefficients 0) (retained.coefficients 1) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1) := by
  have grid := (congrArg (Grid.image (retained.coefficients 0) (retained.coefficients 1)) (parameter_right time)).trans
    ((corner_grid_value entry retained ⟨1, time⟩).trans
      (image_one (triangulated.mesh.coordinate entry.1.entry.1.edge.start)
        (cornerVector entry.1.vector retained.right time)))
  have matrixReading := congrArg (fun matrix : Matrix2 Rational =>
    Point.Vector.transform matrix (cornerVector entry.1.vector retained.right time))
    (frame_matrix (triangulated.mesh.coordinate entry.1.entry.1.edge.start) entry.2.1.1 entry.2.1.2)
  have actual := grid.trans (matrixReading.symm.trans (corner_frame_affine entry retained chord time))
  exact (corner_chord_value entry retained chord time).trans
    (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1)) actual.symm)

/-- The retained whole top chord reads its same counterclockwise homotopy side. -/
private theorem corner_whole_top (entry : FramedStrip) (retained : CornerGrid entry)
    (chord : CornerTopChord entry retained) (time : Rational) :
    Path.value chord.2.2.1 (1 : Rational) time =
      let point := Affine.line (Corners.sideStart parameterBox 2)
        (Corners.sideFinish parameterBox 2 - Corners.sideStart parameterBox 2) time
      let actual := Grid.image (retained.coefficients 0) (retained.coefficients 1) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1) := by
  have grid := (congrArg (Grid.image (retained.coefficients 0) (retained.coefficients 1)) (parameter_top time)).trans
    (corner_grid_top entry retained (1 - time))
  exact (corner_top_chord_value entry retained chord time).trans
    (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1)) grid.symm)

/-- The raw chord's original descending owner reads the actual reversed left-side parameter. -/
private theorem corner_whole_left (entry : FramedStrip) (retained : CornerGrid entry)
    (chord : CornerRawChord entry retained) (time : Rational) :
    Path.value chord.2.2.1.reverse (1 : Rational) time =
      let point := Affine.line (Corners.sideStart parameterBox 3)
        (Corners.sideFinish parameterBox 3 - Corners.sideStart parameterBox 3) (1 - time)
      let actual := Grid.image (retained.coefficients 0) (retained.coefficients 1) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1) := by
  have endpoint : (⟨0, 1 - (1 - time)⟩ : Canonical) = ⟨0, time⟩ := by
    apply Canonical.ext
    · rfl
    · change 1 - (1 - time) = time
      ring1
  have parameter := (parameter_left (1 - time)).trans endpoint
  have grid := (congrArg (Grid.image (retained.coefficients 0) (retained.coefficients 1)) parameter).trans
    ((corner_grid_value entry retained ⟨0, time⟩).trans
      (image_zero (triangulated.mesh.coordinate entry.1.entry.1.edge.start)
        (cornerVector entry.1.vector retained.right time)))
  have actual := grid.trans (corner_raw_affine entry retained chord time)
  exact (corner_raw_chord_value entry retained chord time).trans
    (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1)) actual.symm)

/-- Four actual independently retained corner sides inherit zero full turn from their same original filled grid. -/
private theorem corner_signed_whole_zero (entry : FramedStrip) (retained : CornerGrid entry)
    (filling : CornerFilling retained) (sides : CornerSides retained) (slots : CornerSlots retained filling sides)
    (chord : CornerChord entry retained) (raw : CornerRawChord entry retained) (top : CornerTopChord entry retained)
    (reversed : Reversal raw.2.2.1.reverse (1 : Rational)) :
    Lifted.compose
      (Path.Filling.comparison entry.1.strip.2.val.originalComparisons (connectorSlot false)).traversal.turn
      (Lifted.compose chord.2.2.2.val.traversal.turn
        (Lifted.compose top.2.2.2.val.traversal.turn reversed.turn)) = Lifted.zero (by decide) := by
  exact Grid.Filled.signed_turn_zero filling ⟨by decide, by decide⟩
    retained.canonicalVertices sides.1 sides.2.property.1 sides.2.val sides.2.property.2
    slots.val slots.property
    (Path.Filling.comparison entry.1.strip.2.val.originalComparisons (connectorSlot false))
    chord.2.2.2.val top.2.2.2.val reversed
    (strip_connector_unit entry.1.endpoints.1 entry.1.endpoints.2 entry.1.vector entry.1.strip false)
    (corner_chord_unit entry retained chord) (corner_top_chord_unit entry retained top)
    (corner_raw_chord_unit entry retained raw) (corner_whole_bottom entry retained)
    (corner_whole_right entry retained chord) (corner_whole_top entry retained top)
    (corner_whole_left entry retained raw)

/-- The exact original grid cache pairs each same physical entry with its actual retained preparation. -/
private abbrev CornerGridCache := (entry : FramedStrip) × CornerGrid entry

/-- The exact original filling cache retains its complete same prepared parent. -/
private abbrev CornerFillingCache := (retained : CornerGridCache) × CornerFilling retained.2

/-- The exact original side cache retains its same filling and ordered code words. -/
private abbrev CornerSidesCache := (filling : CornerFillingCache) × CornerSides filling.1.2

/-- The exact raw cache retains its same physical chord, filling and original raw comparison. -/
private abbrev CornerRawCache := (saved : CornerWithChord) × CornerRawChord saved.1.1.1.1 saved.1.1.1.2

/-- The complete retained local corner cache keeps every original physical, scan, filling and slot parent. -/
private abbrev CornerCache := (saved : CornerPreviousCache) × CornerPreviousSlots saved

/-- Read the same original physical entry from its retained complete local corner cache. -/
private def cornerEntry (cache : CornerCache) : FramedStrip :=
  let parent := cache.1.1.1.1.1
  parent.1.1.1

/-- The same complete corner cache retains the original descending view of its actual raw chord. -/
private abbrev CornerReversal (cache : CornerCache) :=
  {reversed : Reversal cache.1.1.1.2.2.2.1.reverse (1 : Rational) //
    reversed = Reversal.ofComparison cache.1.1.1.2.2.2.2.val}

/-- The signed cache index retains its original complete parent and exact original reversal provenance. -/
private abbrev SignedCornerCache := (cache : CornerCache) × CornerReversal cache

/-- Adopt one original raw comparison once without changing its endpoint, normalization or scanner caches. -/
private def cornerReversal (cache : CornerCache) : CornerReversal cache :=
  ⟨Reversal.ofComparison cache.1.1.1.2.2.2.2.val, rfl⟩

/-- Each same saved corner receives one retained original reversal beside its unchanged complete physical parent. -/
private def cornerSignedCaches : List ((cache : CornerCache) × CornerReversal cache) :=
  cornerSlotCaches.map fun cache => ⟨cache, cornerReversal cache⟩

/-- The new signed bank retains exactly the same original complete corner cache list in its actual order. -/
private theorem corner_signed_original : cornerSignedCaches.map (fun cache => cache.1) = cornerSlotCaches :=
  Map.map_sigma_fst cornerReversal cornerSlotCaches

/-- Actual saved initial, physical, top and backward raw owners sew through their same independently scanned filling. -/
theorem corner_signed_boundary_turns : ∀ item ∈ cornerSignedCaches,
    let saved := item.1.1
    let parent := saved.1.1.1.1
    Lifted.compose
      (Path.Filling.comparison parent.1.1.1.1.strip.2.val.originalComparisons (connectorSlot false)).traversal.turn
      (Lifted.compose saved.1.1.1.2.2.2.2.val.traversal.turn
        (Lifted.compose saved.1.2.2.2.2.val.traversal.turn item.2.val.turn)) = Lifted.zero (by decide) := by
  intro item _member
  let saved := item.1.1
  let parent := saved.1.1.1.1
  exact corner_signed_whole_zero parent.1.1.1 parent.1.1.2 parent.1.2 parent.2 item.1.2
    saved.1.1.1.2 saved.1.1.2 saved.1.2 item.2.val

/-- Every local cache projection preserves the same original physical occurrence bank in its complete order. -/
private theorem corner_entries_original : cornerSlotCaches.map cornerEntry = framedStrips := by
  have sides : cornerSideCaches.map (fun item : CornerSidesCache => item.1) = cornerFillings :=
    Map.map_sigma_fst (fun item : CornerFillingCache => cornerSides item.1.2) cornerFillings
  have chords : cornerChordCaches.map (fun item : CornerWithChord => item.1) = cornerSideCaches :=
    Map.map_sigma_fst (fun item : CornerSidesCache => cornerChord item.1.1.1 item.1.1.2) cornerSideCaches
  have raw : cornerRawCaches.map (fun item : CornerRawCache => item.1) = cornerChordCaches :=
    Map.map_sigma_fst (fun item : CornerWithChord => cornerRawChord item.1.1.1.1 item.1.1.1.2) cornerChordCaches
  have top : cornerTopCaches.map (fun item : CornerTopCache => item.1) = cornerRawCaches :=
    Map.map_sigma_fst (fun item : CornerRawCache => cornerTopChord item.1.1.1.1.1 item.1.1.1.1.2) cornerRawCaches
  have previous : cornerPreviousCaches.map (fun item : CornerPreviousCache => item.1) = cornerTopCaches :=
    Map.map_sigma_fst (fun item : CornerTopCache => framedStripAt item.1.1.1.1.1.1.1.entry.1.previous) cornerTopCaches
  have slots : cornerSlotCaches.map (fun item : CornerCache => item.1) = cornerPreviousCaches :=
    Map.map_sigma_fst (fun item : CornerPreviousCache =>
      let parent := item.1.1.1.1
      cornerSlots parent.1.1.2 parent.1.2 parent.2) cornerPreviousCaches
  have grids := corner_grids_original
  have fillings := Map.map_comp_eq (Alpha := CornerFillingCache) (Beta := CornerGridCache) (Gamma := FramedStrip)
    (fun item => item.1) (fun item => item.1) corner_fillings_original grids
  have allSides := Map.map_comp_eq (Alpha := CornerSidesCache) (Beta := CornerFillingCache) (Gamma := FramedStrip)
    (fun item => item.1) (fun item => item.1.1) sides fillings
  have allChords := Map.map_comp_eq (Alpha := CornerWithChord) (Beta := CornerSidesCache) (Gamma := FramedStrip)
    (fun item => item.1) (fun item => item.1.1.1) chords allSides
  have allRaw := Map.map_comp_eq (Alpha := CornerRawCache) (Beta := CornerWithChord) (Gamma := FramedStrip)
    (fun item => item.1) (fun item => item.1.1.1.1) raw allChords
  have allTop := Map.map_comp_eq (Alpha := CornerTopCache) (Beta := CornerRawCache) (Gamma := FramedStrip)
    (fun item => item.1) (fun item => item.1.1.1.1.1) top allRaw
  have allPrevious := Map.map_comp_eq (Alpha := CornerPreviousCache) (Beta := CornerTopCache) (Gamma := FramedStrip)
    (fun item => item.1) (fun item => item.1.1.1.1.1.1) previous allTop
  exact Map.map_comp_eq (Alpha := CornerCache) (Beta := CornerPreviousCache) (Gamma := FramedStrip)
    (fun item => item.1) (fun item => item.1.1.1.1.1.1.1) slots allPrevious

/-- The same complete corner cache retains exactly the original face-major bounded corner occurrences. -/
private theorem corner_occurrences_original :
    cornerSlotCaches.map (fun item => (cornerEntry item).1.entry.1) = referenceCache.enumeration.faces :=
  Map.map_comp_eq cornerEntry (fun entry : FramedStrip => entry.1.entry.1)
    corner_entries_original framed_occurrences_original

/-- The same original physical corner reader returns an entry of its actual retained bank. -/
private theorem framed_strip_at_mem (corner : PhysicalCorner) : (framedStripAt corner).val ∈ framedStrips :=
  CornerEnumeration.getOfMap_mem referenceCache.enumeration framedStrips (fun entry : FramedStrip => entry.1.entry.1)
    framed_occurrences_original corner

/-- A same-corner member of the original unique physical bank is its exact retained bounded reading. -/
private theorem framed_strip_at_eq (entry : FramedStrip) (member : entry ∈ framedStrips) :
    (framedStripAt entry.1.entry.1).val = entry := by
  have unique : (framedStrips.map (fun item : FramedStrip => item.1.entry.1)).Nodup :=
    framed_occurrences_original.symm ▸
      (referenceCache.enumeration.faces_eq.symm ▸ Corner.enumeration_unique triangulated.mesh.triangulation)
  exact Map.equal_of_map_unique (fun item : FramedStrip => item.1.entry.1) unique
    (framed_strip_at_mem entry.1.entry.1) member (framedStripAt entry.1.entry.1).property

/-- Every original checked slot reuses its same retained physical corner entry, including both internal orientations. -/
private theorem physical_strip_at (slot : Slot triangulated.mesh.triangulation) :
    (physicalStrip slot).val = (framedStripAt (triangulated.incidence.corner slot)).val := by
  cases slot with
  | boundary index => rfl
  | interior index reversed =>
      have retained := DependentVector.ofFn_get
        (fun index => (⟨framedStripAt (triangulated.incidence.corner (.interior index false)),
          framedStripAt (triangulated.incidence.corner (.interior index true))⟩ :
            InternalStripPair index)) index
      cases reversed with
      | false => exact congrArg (fun pair : InternalStripPair index => pair.1.val) retained
      | true => exact congrArg (fun pair : InternalStripPair index => pair.2.val) retained

/-- Every complete corner cache retains its original previous-occurrence reader. -/
private theorem corner_saved_previous (cache : CornerCache) (member : cache ∈ cornerSlotCaches) :
    cache.1.2.val = (framedStripAt (cornerEntry cache).1.entry.1.previous).val := by
  have retained := Map.map_sigma_fst
    (fun saved : CornerPreviousCache =>
      let parent := saved.1.1.1.1
      cornerSlots parent.1.1.2 parent.1.2 parent.2) cornerPreviousCaches
  have projected : cache.1 ∈ cornerPreviousCaches :=
    Eq.ndrec (motive := fun values => cache.1 ∈ values)
      (Map.mem_map_of_mem (f := fun saved : CornerCache => saved.1) member) retained
  let previous := fun saved : CornerTopCache =>
    (⟨saved, framedStripAt saved.1.1.1.1.1.1.1.entry.1.previous⟩ : CornerPreviousCache)
  let reading := fun saved : CornerPreviousCache => saved.2.val
  let original := fun saved : CornerPreviousCache =>
    (framedStripAt saved.1.1.1.1.1.1.1.1.entry.1.previous).val
  have first := Map.map_map reading previous cornerTopCaches
  have last := Map.map_map original previous cornerTopCaches
  have same : cornerPreviousCaches.map reading = cornerPreviousCaches.map original := first.trans last.symm
  exact Map.maps_pointwise reading original cornerPreviousCaches same cache.1 projected
/-- The same retained cache reads its independently scanned complete physical corner turn. -/
private def physicalCorner (cache : CornerCache) : Lifted (1 : Rational) :=
  cache.1.1.1.1.2.2.2.2.val.traversal.turn

open Purelib.Geometry.Surfaces.Triangulation.Turning (Expression Balance)

/-- The genuine checked link conventions supply the actual retained half-unit count. -/
private def vertexUnits : Int :=
  2 * (active_manifold.interiorVertices.length : Int) + (active_manifold.boundaryVertices.length : Int)

/-- Equality of two retained physical strips adopts the same independently scanned comparison without reconstruction. -/
private theorem strip_comparison_retained (first last : TangentStrip) (same : first = last)
    (slot : Slot Quadrilateral.disk) :
    HEq (Path.Filling.comparison first.strip.2.val.originalComparisons slot)
      (Path.Filling.comparison last.strip.2.val.originalComparisons slot) := by
  cases same
  rfl

/-- Physical outer turn plus actual half-units minus physical corners has the independently derived Euler turn.

Local filled corner words and real physical seam pairs retain complete
winding. The original checked vertex links and reference triangle
realizations supply the half-unit and Euler normalization independently;
no count, scanner total or source interpretation is an input.
-/
private theorem physical_euler_turn :
    let outer := Lifted.sum (by decide) physicalTurn (Slot.boundaryOccurrences triangulated.mesh.triangulation)
    let corners := Lifted.sum (by decide) physicalCorner cornerSlotCaches
    let units := Lifted.multiple (Lifted.halfTurn (by decide : (0 : Rational) < 1)) vertexUnits
    Lifted.compose outer (Lifted.compose units corners.inverse) =
      Lifted.integerTurns (by decide) triangulated.mesh.triangulation.eulerCharacteristic := by
  dsimp only [vertexUnits]
  let saved (item : SignedCornerCache) := item.1.1
  let parent (item : SignedCornerCache) := (saved item).1.1.1.1
  let entry (item : SignedCornerCache) : FramedStrip := (parent item).1.1.1
  let retained (item : SignedCornerCache) : CornerGrid (entry item) := (parent item).1.1.2
  let filling (item : SignedCornerCache) : CornerFilling (retained item) := (parent item).1.2
  let sides (item : SignedCornerCache) : CornerSides (retained item) := (parent item).2
  let chord (item : SignedCornerCache) : CornerChord (entry item) (retained item) := (saved item).1.1.1.2
  let raw (item : SignedCornerCache) : CornerRawChord (entry item) (retained item) := (saved item).1.1.2
  let top (item : SignedCornerCache) : CornerTopChord (entry item) (retained item) := (saved item).1.2
  let previous (item : SignedCornerCache) : FramedAt (entry item).1.entry.1.previous := (saved item).2
  let source (item : SignedCornerCache) : TangentStrip := (previous item).val.1
  let entries := fun slot : Slot triangulated.mesh.triangulation => (physicalStrip slot).val.1
  let stripBoxes := fun _ : Slot triangulated.mesh.triangulation => parameterBox
  let stripCoordinates := fun slot => (entries slot).strip.1
  let stripFloors := fun slot => (entries slot).vector.x ^ 2 + (entries slot).vector.y ^ 2
  let matrices := fun slot time => matrix
    (Affine.line (entries slot).endpoints.1 ((entries slot).endpoints.2 - (entries slot).endpoints.1) time)
  let vectors := fun slot => (entries slot).vector
  let strips := fun slot => (entries slot).strip.2.val
  have realized (slot : Slot triangulated.mesh.triangulation) :
      Grid.Matrix.Strip.Realization (matrices slot) (vectors slot) (stripCoordinates slot) :=
    strip_realized (entries slot).endpoints.1 (entries slot).endpoints.2 (entries slot).vector (entries slot).strip
  have stripCanonical (slot : Slot triangulated.mesh.triangulation) :
      (strips slot).vertices = Grid.vertices (stripBoxes slot) := (entries slot).strip.2.property.2
  have initialMeeting (index : Fin triangulated.mesh.triangulation.internalEdges.length) :
      matrices (.interior index true) (stripBoxes (.interior index true)).yLower =
        matrices (.interior index false) (stripBoxes (.interior index false)).yUpper :=
    congrArg matrix
      ((Affine.line_zero (entries (.interior index true)).endpoints.1
        ((entries (.interior index true)).endpoints.2 - (entries (.interior index true)).endpoints.1)).trans
        ((internal_strip_endpoints index).1.trans
          (Affine.line_one (entries (.interior index false)).endpoints.1
            (entries (.interior index false)).endpoints.2).symm))
  have terminalMeeting (index : Fin triangulated.mesh.triangulation.internalEdges.length) :
      matrices (.interior index true) (stripBoxes (.interior index true)).yUpper =
        matrices (.interior index false) (stripBoxes (.interior index false)).yLower :=
    congrArg matrix
      ((Affine.line_one (entries (.interior index true)).endpoints.1 (entries (.interior index true)).endpoints.2).trans
        ((internal_strip_endpoints index).2.trans
          (Affine.line_zero (entries (.interior index false)).endpoints.1
            ((entries (.interior index false)).endpoints.2 - (entries (.interior index false)).endpoints.1)).symm))
  let code : SignedCornerCache → PhysicalCorner := fun item => (entry item).1.entry.1
  have occurrences : cornerSignedCaches.map code = referenceCache.enumeration.faces :=
    Map.map_comp_eq (fun item : SignedCornerCache => item.1)
      (fun cache : CornerCache => (cornerEntry cache).1.entry.1) corner_signed_original corner_occurrences_original
  have firstEntry (item : SignedCornerCache) (member : item ∈ cornerSignedCaches) :
      (physicalStrip (triangulated.incidence.slot (code item))).val = entry item := by
    have savedMember : item.1 ∈ cornerSlotCaches := Eq.ndrec
      (motive := fun values => item.1 ∈ values)
      (Map.mem_map_of_mem (f := fun value : SignedCornerCache => value.1) member) corner_signed_original
    have entryMember : entry item ∈ framedStrips := Eq.ndrec
      (motive := fun values => entry item ∈ values)
      (Map.mem_map_of_mem (f := cornerEntry) savedMember) corner_entries_original
    exact (physical_strip_at _).trans
      ((congrArg (fun corner => (framedStripAt corner).val)
        (triangulated.incidence.corner_slot (code item))).trans
          (framed_strip_at_eq (entry item) entryMember))
  have previousEntry (item : SignedCornerCache) (member : item ∈ cornerSignedCaches) :
      (physicalStrip (triangulated.incidence.slot (code item).previous)).val = (previous item).val := by
    have savedMember : item.1 ∈ cornerSlotCaches := Eq.ndrec
      (motive := fun values => item.1 ∈ values)
      (Map.mem_map_of_mem (f := fun value : SignedCornerCache => value.1) member) corner_signed_original
    exact (physical_strip_at _).trans
      ((congrArg (fun corner => (framedStripAt corner).val)
        (triangulated.incidence.corner_slot (code item).previous)).trans
          (corner_saved_previous item.1 savedMember).symm)
  have assembled := referenceCache.physical_euler_turn reference_canonical reference_determinant
    triangulated.incidence stripBoxes stripCoordinates stripFloors
    matrices vectors strips realized stripCanonical (fun _ => rfl) (fun _ => rfl)
    initialMeeting terminalMeeting (fun index => internal_strip_vectors index)
    cornerSignedCaches code occurrences (fun _ => parameterBox)
    (fun item => (retained item).coefficients 0) (fun item => (retained item).coefficients 1)
    (fun item => (retained item).horizontalBounds) (fun item => (retained item).verticalBounds)
    (fun item => Point.Vector.affineNormSqFloor (entry item).1.vector (retained item).right / 4)
    (fun item => (retained item).prepared) filling (fun _ => ⟨by decide, by decide⟩)
    (fun item => (retained item).canonicalVertices)
    (fun item => (sides item).1) (fun item => (sides item).2.property.1)
    (fun item => (sides item).2.val) (fun item => (sides item).2.property.2)
    (fun item => item.1.2.val) (fun item => item.1.2.property) _ _ _ _ _
    (fun item => Path.Filling.comparison (entry item).1.strip.2.val.originalComparisons (connectorSlot false))
    (fun item => (chord item).2.2.2.val) (fun item => (top item).2.2.2.val)
    (fun item => (raw item).2.2.2.val)
    (fun item => Path.Filling.comparison (source item).strip.2.val.originalComparisons (connectorSlot true))
    (fun item => item.2.val)
    (fun item => strip_connector_unit (entry item).1.endpoints.1 (entry item).1.endpoints.2
      (entry item).1.vector (entry item).1.strip false)
    (fun item => corner_chord_unit (entry item) (retained item) (chord item))
    (fun item => corner_top_chord_unit (entry item) (retained item) (top item))
    (fun item => corner_raw_chord_unit (entry item) (retained item) (raw item))
    (fun item => strip_connector_unit (source item).endpoints.1 (source item).endpoints.2
      (source item).vector (source item).strip true)
    (fun item => corner_whole_bottom (entry item) (retained item))
    (fun item => corner_whole_right (entry item) (retained item) (chord item))
    (fun item => corner_whole_top (entry item) (retained item) (top item))
    (fun item => corner_whole_left (entry item) (retained item) (raw item))
    (fun item => (top item).1) (fun item => (top item).2.1)
    (fun item time => congrArg (fun value : Pair Rational 1 => value.re)
      (segment_edge_value (top item).2.2.1 (top item).1 (top item).2.1 (top item).2.2.2.property.2.2 time))
    (fun item time => congrArg (fun value : Pair Rational 1 => value.im)
      (segment_edge_value (top item).2.2.1 (top item).1 (top item).2.1 (top item).2.2.2.property.2.2 time))
    (fun item => corner_top_opposite (entry item) (retained item) (top item) (previous item))
    (fun item => Point.Vector.Pivot.axis (retained item).right) _
    (fun item => corner_top_products (entry item) (retained item) (top item))
    (fun item => strip_products (source item).endpoints.1 (source item).endpoints.2
      (source item).vector (source item).strip (connectorSlot true)) (fun item => item.2.property)
    (fun item member => congrArg
      (fun entry : FramedStrip => Path.Filling.path entry.1.strip.2.val.originalPaths (connectorSlot false))
      (firstEntry item member).symm)
    (fun item member => strip_comparison_retained (entry item).1
      (entries (triangulated.incidence.slot (code item)))
      (congrArg (fun entry : FramedStrip => entry.1) (firstEntry item member).symm) (connectorSlot false))
    (fun item member => congrArg
      (fun entry : FramedStrip => Path.Filling.path entry.1.strip.2.val.originalPaths (connectorSlot true))
      (previousEntry item member).symm)
    (fun item member => strip_comparison_retained (source item)
      (entries (triangulated.incidence.slot (code item).previous))
      (congrArg (fun entry : FramedStrip => entry.1) (previousEntry item member).symm) (connectorSlot true))
    (fun item => (referenceCache.realization.face (code item).face).triangle.edgeVectorAt (code item).position)
    (fun item => (entry item).1.entry.2) (fun item => (raw item).1) (fun item => (raw item).2.1)
    (fun item => (raw item).2.2.2.property.1.trans
      (congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Canonical))
        (entry item).1.vector_eq))
    (fun item => (raw item).2.2.2.property.2.1.trans
      (congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Canonical))
        (retained item).right_eq))
    (fun item => (raw item).2.2.2.property.2.2)
  have outerReading : Lifted.sum (by decide : (0 : Rational) < 1)
      (fun slot =>
        (Path.Filling.comparison (strips slot).originalComparisons (.boundary ⟨3, by decide⟩)).traversal.turn)
      (Slot.boundaryOccurrences triangulated.mesh.triangulation) =
        Lifted.sum (by decide) physicalTurn (Slot.boundaryOccurrences triangulated.mesh.triangulation) :=
    Lifted.sum_congr (by decide) (Slot.boundaryOccurrences triangulated.mesh.triangulation)
      _ physicalTurn (fun _slot _member => rfl)
  have physicalReading : Lifted.sum (Item := SignedCornerCache) (by decide : (0 : Rational) < 1)
      (fun item => (chord item).2.2.2.val.traversal.turn) cornerSignedCaches =
        Lifted.sum (by decide) physicalCorner cornerSlotCaches := by
    have each := Lifted.sum_congr (by decide) cornerSignedCaches
      (fun item => (chord item).2.2.2.val.traversal.turn)
      (fun item => physicalCorner item.1) (fun _item _member => rfl)
    have projected := (Lifted.sum_map (Item := CornerCache) (Source := SignedCornerCache) (by decide)
      physicalCorner (fun item => item.1) cornerSignedCaches).symm.trans
        (congrArg (Lifted.sum (by decide) physicalCorner) corner_signed_original)
    exact each.trans projected
  dsimp only at assembled
  have transported := congrArg₂
    (fun (outer corners : Lifted (1 : Rational)) => Lifted.compose outer
      (Lifted.compose (Lifted.multiple (Lifted.halfTurn (by decide))
        (2 * (active_manifold.interiorVertices.length : Int) + (active_manifold.boundaryVertices.length : Int)))
        corners.inverse)) outerReading physicalReading
  exact transported.symm.trans assembled

end CornerBoundary

/-- Retain the SAME physical strip and its original affine curve with both actual derivative tables. -/
private abbrev CurveStrip :=
  (item : TangentStrip) × (curve : RationalCurve) ×
    {_differential : RationalCurve.Differential curve // curve = Line.segment item.endpoints.1 item.endpoints.2}

/-- Construct the original physical segment and its two derivative caches once before any tangent reading. -/
private def curveStrip (item : TangentStrip) : CurveStrip :=
  let curve := Line.segment item.endpoints.1 item.endpoints.2
  let differential := RationalCurve.Differential.ofCurve curve
  ⟨item, curve, differential, rfl⟩

/-- Materialize actual physical curve/differential parents on all SAME retained signed mesh occurrences. -/
private def curveStrips : List CurveStrip := tangentStrips.map curveStrip

/-- Every retained physical curve has its genuine original unit-domain denominator certificate. -/
theorem curve_strip_defined (entry : CurveStrip) (time : Rational) : entry.2.1.denominatorAt time ≠ 0 := by
  have original := congrArg (fun curve : RationalCurve => curve.denominatorAt time) entry.2.2.property
  exact fun zero => Line.segment_defined entry.1.endpoints.1 entry.1.endpoints.2 time (original.symm.trans zero)

/-- Each retained original curve point is the actual physical endpoint interpolation used by the SAME strip. -/
theorem curve_strip_point (entry : CurveStrip) (time : Rational) :
    entry.2.1.point time = Affine.line entry.1.endpoints.1 (entry.1.endpoints.2 - entry.1.endpoints.1) time := by
  have original := congrArg (fun curve : RationalCurve => curve.point time) entry.2.2.property
  exact original.trans ((Line.segment_point entry.1.endpoints.1 entry.1.endpoints.2 time).trans (by
    apply Canonical.ext
    · change _ = entry.1.endpoints.1.re + (time * (entry.1.endpoints.2.re - entry.1.endpoints.1.re) -
        0 * (entry.1.endpoints.2.im - entry.1.endpoints.1.im))
      ring1
    · change _ = entry.1.endpoints.1.im + (time * (entry.1.endpoints.2.im - entry.1.endpoints.1.im) +
        0 * (entry.1.endpoints.2.re - entry.1.endpoints.1.re))
      ring1))

/-- The same original retained derivative banks read the actual physical tangent stored in the strip. -/
theorem curve_strip_tangent (entry : CurveStrip) (time : Rational) :
    entry.2.2.val.tangent time = (⟨entry.1.vector.x, entry.1.vector.y⟩ : Canonical) := by
  let adopted := entry.2.2.val.cast entry.2.2.property
  have actual := Line.segment_tangent entry.1.endpoints.1 entry.1.endpoints.2 adopted time
  have retained := entry.2.2.val.cast_tangent entry.2.2.property time
  have vector := tangent_strip_displacement entry.1
  have horizontal := congrArg Point.x vector
  have vertical := congrArg Point.y vector
  have same : entry.1.endpoints.2 - entry.1.endpoints.1 = (⟨entry.1.vector.x, entry.1.vector.y⟩ : Canonical) :=
    Canonical.ext horizontal.symm vertical.symm
  exact retained.symm.trans (actual.trans same)

/-- The curve-cache adopter retains each SAME complete original strip and its independent comparison bank in order. -/
theorem curve_strips_original : curveStrips.map (fun entry => entry.1) = tangentStrips := by
  have original (values : List TangentStrip) :
      (values.map curveStrip).map (fun entry => entry.1) = values := by
    induction values with
    | nil => rfl
    | cons head tail retained => exact congrArg (List.cons head) retained
  exact original _

/-- The SAME physical curve tangent is read in its genuine original point-dependent metric frame.

Both original derivative banks and the supplied point metric differential
remain retained inputs. True physical point and tangent readbacks identify
the already scanned strip side by scalar transport; no curve, frame or
scan factory runs in this reading.
-/
theorem curve_strip_frame (entry : CurveStrip) (time : Rational)
    (data : Field.Differential metric
      (⟨(entry.2.1.point time).re, (entry.2.1.point time).im⟩ : Point Rational) (admitted _))
    (frame : Gram.Frame data.form (factor.parameterMap data)
      (⟨1, (entry.2.1.point time).re * (entry.2.1.point time).im⟩ : Point Rational)) :
    Path.value (Path.Filling.path entry.1.strip.2.val.originalPaths (.boundary ⟨3, by decide⟩))
      (1 : Rational) time =
      let actualTangent : Point Rational := ⟨(entry.2.2.val.tangent time).re, (entry.2.2.val.tangent time).im⟩
      let target := Point.Vector.transform frame.map.matrix actualTangent
      (⟨target.x, target.y⟩ : Pair Rational 1) := by
  have matrixReading := (frame_matrix (entry.2.1.point time) data frame).trans
    (congrArg matrix (curve_strip_point entry time))
  have vectorReading :
      (⟨(entry.2.2.val.tangent time).re, (entry.2.2.val.tangent time).im⟩ : Point Rational) = entry.1.vector :=
    congrArg (fun tangent : Canonical => (⟨tangent.re, tangent.im⟩ : Point Rational))
      (curve_strip_tangent entry time)
  have targetReading := congrArg₂ (fun coefficient : Matrix2 Rational => fun vector : Point Rational =>
    let point := Point.Vector.transform coefficient vector
    (⟨point.x, point.y⟩ : Pair Rational 1)) matrixReading vectorReading
  exact (strip_physical_value entry.1.endpoints.1 entry.1.endpoints.2 entry.1.vector entry.1.strip time).trans
    targetReading.symm

/-- Each retained physical tangent also has the genuine six-direction rectangular coordinate sign relation. -/
theorem tangent_strip_coordinate_product (item : TangentStrip) : 0 ≤ item.vector.x * item.vector.y := by
  have original := item.vector_eq.trans (edge_vector item.entry)
  have horizontal := congrArg Point.x original
  have vertical := congrArg Point.y original
  have reading := congrArg₂ (fun first last : Rational => first * last) horizontal vertical
  exact (Grid.corner_displacement_product_nonneg CoefficientGrid.prepared triangulated.mesh
    prepared_vertices item.entry.1).trans_eq reading.symm

/-- A retained corner keeps its whole original scan and the exact shared-sample midpoint subdivision. -/
private abbrev SplitCorner :=
  (item : ReferenceCornerPath) × Comparison.Split item.2.2.val (1 / 2)

/-- Construct the requested corner subdivision from genuine constant-cofactor clearance and the SAME whole cache.

Both original corner rays and the retained whole comparison stay owned
by the same entry. The original split constructor adopts its endpoint
samples and shares one new midpoint sample between its two resolutions.
-/
private def splitCorner (item : ReferenceCornerPath) : SplitCorner :=
  let face := referenceCache.realization.face item.1.1.face
  let first := Point.Vector.transform item.1.2.map.matrix (face.triangle.edgeVectorAt item.1.1.position)
  let last := Point.Vector.transform item.1.2.map.matrix (face.triangle.rightVectorAt item.1.1.position)
  let start : Canonical := ⟨first.x, first.y⟩
  let finish : Canonical := ⟨last.x, last.y⟩
  let original := item.2.1
  let comparison := item.2.2.val
  have edge_eq : original = Segment.segment coordinatePolynomial start finish := item.2.2.property.1
  have first_eq : original.start = 0 := (congrArg PolynomialEdge.start edge_eq).trans
    (Segment.coordinate_parameters start finish).1
  have last_eq : original.stop = 1 := (congrArg PolynomialEdge.stop edge_eq).trans
    (Segment.coordinate_parameters start finish).2
  have oriented : 0 < start.re * finish.im - start.im * finish.re :=
    referenceCommon.corner_frame_orientation item.1.1 item.1.2
  let clearance := Segment.coordinate_clearance start finish oriented.ne' (⟨0, 1, by decide⟩ : Interval.Bounds)
  have interval_eq : comparison.interval = (⟨0, 1, by decide⟩ : Interval.Bounds) :=
    (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
      ⟨comparison.start_eq.trans first_eq, comparison.stop_eq.trans last_eq⟩
  let intervalClearance := Eq.ndrec
    (motive := fun interval => PairClearance
      (Segment.segment coordinatePolynomial start finish).realPart
      (Segment.segment coordinatePolynomial start finish).imagPart interval)
    clearance interval_eq.symm
  let sourceClearance := Eq.ndrec
    (motive := fun edge : PolynomialEdge => PairClearance
      edge.realPart edge.imagPart comparison.interval)
    intervalClearance edge_eq.symm
  have afterStart : original.start < (1 / 2 : Rational) := by rewrite [first_eq]; decide
  have beforeStop : (1 / 2 : Rational) < original.stop := by rewrite [last_eq]; decide
  ⟨item, comparison.splitOfClearance (1 / 2) afterStart beforeStop sourceClearance⟩

/-- Materialize the actual subinterval comparisons in the SAME retained original corner occurrence order. -/
private def splitCorners : List SplitCorner := referenceCornerPaths.map splitCorner

/-- The two independently scanned original restrictions compose to the SAME retained whole corner turn. -/
theorem split_corner_turn (entry : SplitCorner) :
    Lifted.compose entry.2.leftComparison.traversal.turn entry.2.rightComparison.traversal.turn =
      entry.1.2.2.val.traversal.turn :=
  Comparison.split_turn entry.1.2.2.val (1 / 2) entry.2

/-- The midpoint adopter retains every original whole corner, frame and independent whole scan exactly in order. -/
theorem split_corners_original : splitCorners.map (fun entry => entry.1) = referenceCornerPaths := by
  have original (values : List ReferenceCornerPath) :
      (values.map splitCorner).map (fun entry => entry.1) = values := by
    induction values with
    | nil => rfl
    | cons head tail retained => exact congrArg (List.cons head) retained
  exact original _

section RefinedStrips

open Purelib.Data.List
open Purelib.Geometry.Rectangle.Partition
open Purelib.Geometry.Rational.Box.Gaussian

/-- Each same retained physical strip has a genuine whole-box squared image floor. -/
private theorem strip_image_floor (first last : Canonical) (vector : Point Rational)
    (retained : Strip first last vector) (firstInside : box.Contains first) (lastInside : box.Contains last) :
    Grid.ImageFloor (retained.1 0) (retained.1 1) parameterBox ((vector.x ^ 2 + vector.y ^ 2) / 4) := by
  apply Grid.Matrix.Strip.image_floor (strip_realized first last vector retained) (by decide) (by decide)
  intro point inside
  have physical := Box.contains_line firstInside lastInside inside.2.2
  have relaxed : (1 / 64 : Rational) ≤ 1 / 4 := by
    change ((1 : Nat) : Rational) / ((64 : Nat) : Rational) ≤
      ((1 : Nat) : Rational) / ((4 : Nat) : Rational)
    rewrite [natCast_eq_fromInt 1, natCast_eq_fromInt 64, natCast_eq_fromInt 4]
    decide
  exact (coefficient_bounds (Affine.line first (last - first) point.im) physical).trans relaxed

/-- The same cached actual physical vector supplies its strictly positive squared norm. -/
private theorem strip_vector_positive (item : TangentStrip) : 0 < item.vector.x ^ 2 + item.vector.y ^ 2 :=
  vector_positive item.vector (fun zero =>
    (referenceCache.realization.face item.entry.1.face).triangle.edgeVectorAt_nonzero item.entry.1.position
      (item.vector_eq.symm.trans zero))

/-- A whole-grid refinement retains the same original strip's coordinate bank and two new Horner caches. -/
private abbrev RefinedGrid (item : TangentStrip) :=
  (horizontal : Horner) × (vertical : Horner) ×
    {prepared : Grid.Prepared parameterBox (item.strip.1 0) (item.strip.1 1) horizontal vertical
      ((item.vector.x ^ 2 + item.vector.y ^ 2) / 4) // Grid.CanonicalVertices prepared}

/-- Construct only the newly requested whole grid from the same cached coordinate tables and true image floor. -/
private def refinedGrid (item : TangentStrip) : RefinedGrid item :=
  let horizontal := Sparse.Bounds.bounds (item.strip.1 0) parameterBox.normSqBound
  let vertical := Sparse.Bounds.bounds (item.strip.1 1) parameterBox.normSqBound
  let floor : Rational := (item.vector.x ^ 2 + item.vector.y ^ 2) / 4
  have positive : 0 < floor := div_pos_direct (strip_vector_positive item) (by decide)
  have firstInside : box.Contains item.endpoints.1 :=
    item.start_eq.symm ▸
      Grid.corner_inside CoefficientGrid.prepared triangulated.mesh prepared_vertices item.entry.1
  have lastInside : box.Contains item.endpoints.2 :=
    item.finish_eq.symm ▸
      Grid.corner_inside CoefficientGrid.prepared triangulated.mesh prepared_vertices item.entry.1.next
  have bounded := strip_image_floor item.endpoints.1 item.endpoints.2 item.vector item.strip firstInside lastInside
  let prepared := Grid.ofBounds parameterBox (item.strip.1 0) (item.strip.1 1) horizontal vertical
    rfl rfl floor positive bounded
  ⟨horizontal, vertical, prepared, Grid.ofBounds_vertices parameterBox
    (item.strip.1 0) (item.strip.1 1) horizontal vertical rfl rfl floor positive bounded⟩

/-- The original filled refinement remains indexed by its same supplied whole-grid parent. -/
private abbrev RefinedFilling {item : TangentStrip} (grid : RefinedGrid item) := Grid.Filled grid.2.2.val

/-- The retained original side decomposition and four code words share the same whole-grid depth. -/
private abbrev RefinedSides {item : TangentStrip} (grid : RefinedGrid item) :=
  let prepared := grid.2.2.val
  (decomposition : PreparedBoxPartitions.SideDecomposition prepared.actualDepth) ×
    {codes : VectorData (List (Fin prepared.leaves.length)) 4 //
      decomposition = PreparedBoxPartitions.decomposeSides prepared.actualDepth ∧
        codes = Grid.sideIndices prepared decomposition}

/-- The actual checked incidence adopts exactly those same retained ordered code words. -/
private abbrev RefinedSlots {item : TangentStrip} (grid : RefinedGrid item)
    (filling : RefinedFilling grid) (sides : RefinedSides grid) :=
  {slots : VectorData (List (Fin filling.realization.mesh.triangulation.boundary.length)) 4 //
    ∀ side, List.Forall₂ (fun code boundary =>
      filling.realization.incidence.slot (Grid.boundaryCorner grid.2.2.val filling.realization.mesh code side) =
        .boundary boundary)
        (sides.2.val side) (slots side)}

set_option genInjectivity false in
/-- A saved whole-grid strip retains its new refinement caches beside the exact original left-side reversal. -/
private structure RefinedStrip (item : TangentStrip) where
  /-- The newly prepared whole-grid refinement for the strip. -/
  grid : RefinedGrid item
  /-- The filled triangulation on the refined grid. -/
  filling : RefinedFilling grid
  /-- The side decomposition and boundary-code words of the refined grid. -/
  sides : RefinedSides grid
  /-- The checked boundary-slot assignments matching the side code words. -/
  slots : RefinedSlots grid filling sides
  /-- Reversal comparison for the original left-side scan. -/
  backward : Reversal (Path.Filling.path item.strip.2.val.originalPaths (Grid.sideSlot 3)).reverse (1 : Rational)
  /-- Proof that the reversal is built from the original left-side comparison. -/
  backward_eq : backward = Reversal.ofComparison
    (Path.Filling.comparison item.strip.2.val.originalComparisons (Grid.sideSlot 3))

/-- Materialize one new refinement while adopting every original whole-side scan unchanged.

The same coordinate tables are read once, both Horner caches precede the
original grid's leaf producer, and the filled mesh and four side banks are
built once. Only the required original left reversal is new; no whole
comparison, physical strip, frame or reference factory is replayed.
-/
private def refinedStrip (item : TangentStrip) : RefinedStrip item :=
  let grid := refinedGrid item
  let prepared := grid.2.2.val
  let filling := Grid.fill prepared ⟨by decide, by decide⟩
  let decomposition := PreparedBoxPartitions.decomposeSides prepared.actualDepth
  let codes := Grid.sideIndices prepared decomposition
  let sides : RefinedSides grid := ⟨decomposition, codes, rfl, rfl⟩
  have code_eq (side : Fin 4) : codes side = Grid.boundaryIndices prepared side :=
    Grid.sideIndices_original prepared decomposition rfl side
  let slots := Grid.boundarySlots prepared filling.realization.mesh filling.realization.incidence
    ⟨by decide, by decide⟩ grid.2.2.property codes code_eq
  let selected : RefinedSlots grid filling sides :=
    ⟨slots, Grid.boundarySlots_retained prepared filling.realization.mesh filling.realization.incidence
      ⟨by decide, by decide⟩ grid.2.2.property codes code_eq⟩
  let backward := Reversal.ofComparison
    (Path.Filling.comparison item.strip.2.val.originalComparisons (Grid.sideSlot 3))
  { grid := grid
    filling := filling
    sides := sides
    slots := selected
    backward := backward
    backward_eq := rfl }

/-- Refine the same original ordered physical occurrence bank once, retaining each complete parent pointer. -/
private def refinedStrips : List ((item : TangentStrip) × RefinedStrip item) :=
  tangentStrips.map fun item => ⟨item, refinedStrip item⟩

/-- Reading the refined bank recovers the exact original ordered physical strip bank. -/
theorem refined_strips_original : refinedStrips.map (fun saved => saved.1) = tangentStrips :=
  Map.map_sigma_fst refinedStrip tangentStrips

/-- The whole filled refinement derives the same retained original side and endpoint-connector reading. -/
private theorem refined_strip_turn (item : TangentStrip) (saved : RefinedStrip item) :
    Lifted.compose
      (Path.Filling.comparison item.strip.2.val.originalComparisons (Grid.sideSlot 0)).traversal.turn
      (Path.Filling.comparison item.strip.2.val.originalComparisons (Grid.sideSlot 1)).traversal.turn =
        (Path.Filling.comparison item.strip.2.val.originalComparisons
          (Grid.sideSlot 2)).traversal.turn.inverse := by
  let grid := saved.grid
  let filling := saved.filling
  let sides := saved.sides
  let original := item.strip.2.val
  have canonical := item.strip.2.property.2
  have rawValue (time : Rational) :
      Path.value (Path.Filling.path original.originalPaths (Grid.sideSlot 3)).reverse (1 : Rational) time =
        let point := Affine.line (Corners.sideStart parameterBox 3)
          (Corners.sideFinish parameterBox 3 - Corners.sideStart parameterBox 3) (1 - time)
        let actual := Grid.image (item.strip.1 0) (item.strip.1 1) point
        (⟨actual.x, actual.y⟩ : Pair Rational 1) := by
    have before := Grid.Matrix.Strip.reference_value
      (strip_realized item.endpoints.1 item.endpoints.2 item.vector item.strip) original canonical rfl time
    have after := Grid.Matrix.Strip.reference_value
      (strip_realized item.endpoints.1 item.endpoints.2 item.vector item.strip) original canonical rfl (1 - time)
    exact before.trans (after.symm.trans (Grid.side_value parameterBox original.vertices original.originalPaths
      canonical original.law.2.2.1 3 (1 - time)))
  exact Grid.Matrix.Strip.filled_connector_turn filling ⟨by decide, by decide⟩ grid.2.2.property
    sides.1 sides.2.property.1 sides.2.val sides.2.property.2 saved.slots.val saved.slots.property
    (Path.Filling.comparison original.originalComparisons (Grid.sideSlot 0))
    (Path.Filling.comparison original.originalComparisons (Grid.sideSlot 1))
    (Path.Filling.comparison original.originalComparisons (Grid.sideSlot 2))
    (Path.Filling.comparison original.originalComparisons (Grid.sideSlot 3)) saved.backward
    (original.law.2.1 (Grid.sideSlot 0))
    (original.law.2.1 (Grid.sideSlot 1))
    (original.law.2.1 (Grid.sideSlot 2))
    (original.law.2.1 (Grid.sideSlot 3))
    (Grid.side_value parameterBox original.vertices original.originalPaths canonical original.law.2.2.1 0)
    (Grid.side_value parameterBox original.vertices original.originalPaths canonical original.law.2.2.1 1)
    (Grid.side_value parameterBox original.vertices original.originalPaths canonical original.law.2.2.1 2) rawValue
    (fun time => matrix (Affine.line item.endpoints.1 (item.endpoints.2 - item.endpoints.1) time)) item.vector
    (strip_realized item.endpoints.1 item.endpoints.2 item.vector item.strip) rfl saved.backward_eq

/-- Every saved physical occurrence uses its independently filled refinement and the same four original whole scans. -/
theorem refined_strips_turn : ∀ saved ∈ refinedStrips,
    Lifted.compose
      (Path.Filling.comparison saved.1.strip.2.val.originalComparisons (Grid.sideSlot 0)).traversal.turn
      (Path.Filling.comparison saved.1.strip.2.val.originalComparisons (Grid.sideSlot 1)).traversal.turn =
        (Path.Filling.comparison saved.1.strip.2.val.originalComparisons
          (Grid.sideSlot 2)).traversal.turn.inverse := by
  intro saved _member
  exact refined_strip_turn saved.1 saved.2

end RefinedStrips

end Physical

end Moving

section CanonicalCornerGrid

open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Path.Filling
open Purelib.Polynomial.Bounds (Horner)

/-- The original saved terminal frame supplies all four retained polynomial matrix entries once. -/
private def terminalCornerMatrix : Matrix2 (Sparse Rational 2) :=
  Matrix2.map Sparse.constant terminalFrame.map.matrix

/-- The same two original reference rays supply the actual polynomial tangent chord. -/
private def terminalCornerVector : Point (Sparse Rational 2) :=
  let time := Sparse.atom (1 : Fin 2)
  ⟨Sparse.add (Sparse.constant referenceStart.re)
      (Sparse.mul time (Sparse.constant (referenceFinish.re - referenceStart.re))),
    Sparse.add (Sparse.constant referenceStart.im)
      (Sparse.mul time (Sparse.constant (referenceFinish.im - referenceStart.im)))⟩

/-- The four adopted polynomial entries read the SAME retained original frame matrix. -/
private theorem terminal_corner_matrix_value (input : Fin 2 → Rational) :
    Matrix2.map (fun table : Sparse Rational 2 => table.eval input) terminalCornerMatrix =
      terminalFrame.map.matrix := by
  apply Matrix2.ext
  all_goals
    dsimp only [terminalCornerMatrix, Matrix2.map]
    exact Sparse.eval_constant input _

/-- The actual reference-ray tables retain the original nonconstant affine chord. -/
private theorem terminal_corner_vector_value (input : Fin 2 → Rational) :
    (⟨terminalCornerVector.x.eval input, terminalCornerVector.y.eval input⟩ : Point Rational) =
      ⟨1, input 1 - 1 / 2⟩ := by
  apply Point.ext
  all_goals
    dsimp only [terminalCornerVector]
    rewrite [Sparse.eval_add, Sparse.eval_constant, Sparse.eval_mul, Sparse.eval_atom,
      Sparse.eval_constant]
  · change (1 : Rational) + input 1 * (1 - 1) = 1
    ring1
  · change (-1 / 2 : Rational) + input 1 * (1 / 2 - (-1 / 2)) = input 1 - 1 / 2
    rewrite [show (1 / 2 : Rational) - (-1 / 2) = 1 by decide]
    rewrite [show (-1 : Rational) / 2 = -(1 / 2) by decide]
    ring1

/-- The genuine corner-homotopy parameter box retains both original unit intervals. -/
private def terminalCornerBox : Box := ⟨0, 1, 0, 1, by decide, by decide⟩

/-- Both original matrix/tangent parents produce the two cached interpolation-coordinate tables once. -/
private def terminalCornerCoordinates := Grid.Matrix.coefficients terminalCornerMatrix terminalCornerVector

/-- Both actual Horner bounds are retained outside the original leaf-entry producer. -/
private def terminalCornerBounds : VectorData Horner 2 :=
  .cons (Sparse.Bounds.bounds (terminalCornerCoordinates 0) terminalCornerBox.normSqBound)
    (.cons (Sparse.Bounds.bounds (terminalCornerCoordinates 1) terminalCornerBox.normSqBound) .nil)

/-- The SAME terminal frame and reference rays have genuine whole-box diagonal, coefficient and tangent bounds. -/
private theorem terminal_corner_bounds :
    Grid.Matrix.Bounds terminalCornerBox terminalCornerMatrix terminalCornerVector 1 1 1 20 := by
  intro point _inside
  dsimp only
  have horizontal := congrArg Point.x
    (terminal_corner_vector_value (Point.environment (⟨point.re, point.im⟩ : Point Rational)))
  have vertical := congrArg Point.y
    (terminal_corner_vector_value (Point.environment (⟨point.re, point.im⟩ : Point Rational)))
  change terminalCornerVector.x.eval _ = 1 at horizontal
  change terminalCornerVector.y.eval _ = Point.environment
    (⟨point.re, point.im⟩ : Point Rational) 1 - 1 / 2 at vertical
  rewrite [terminal_corner_matrix_value, frame_caches.2, horizontal, vertical, Point.environment_one]
  constructor
  · decide
  constructor
  · decide
  constructor
  · decide
  constructor
  · exact (show (1 : Rational) = 1 ^ 2 by decide).trans_le
      (le_add_of_nonneg_right (Arithmetic.sq_nonneg_direct _))
  · decide

/-- The original grid constructor derives every independent leaf scan from the actual far-from-identity corner frame.

The same saved frame and reference rays supply the polynomial parents.
Both coordinate caches and Horner caches remain supplied objects; the
positive floor follows from genuine matrix bounds. Original canonical
parameter corners remain certified on the returned original preparation.
-/
private def terminalCornerGrid :=
  Grid.Matrix.prepare terminalCornerBox terminalCornerMatrix terminalCornerVector terminalCornerCoordinates
    (Grid.Matrix.coefficients_value terminalCornerMatrix terminalCornerVector)
    (terminalCornerBounds 0) (terminalCornerBounds 1) rfl rfl 1 1 1 20
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) terminal_corner_bounds

/-- The actual terminal boundary of the homotopy is the SAME supplied frame acting on its retained reference chord. -/
theorem terminal_corner_frame_value (time : Rational) :
    Grid.image (terminalCornerCoordinates 0) (terminalCornerCoordinates 1) (⟨1, time⟩ : Canonical) =
      Point.Vector.transform terminalFrame.map.matrix (⟨1, time - 1 / 2⟩ : Point Rational) := by
  have actual := Grid.Matrix.coefficients_value terminalCornerMatrix terminalCornerVector (⟨1, time⟩ : Canonical)
  change Grid.image (terminalCornerCoordinates 0) (terminalCornerCoordinates 1) (⟨1, time⟩ : Canonical) = _ at actual
  dsimp only at actual
  rewrite [terminal_corner_matrix_value, terminal_corner_vector_value, Point.environment_one,
    Matrix2.identityInterpolation_one] at actual
  exact actual

/-- Every SAME actual retained corner-grid leaf has full signed boundary cancellation from its original incidence.

The computed depth, true geometric products and independent forward and
reverse comparisons remain retained by the original leaf tuple. No turn,
integer, reference agreement or Euler reading is supplied.
-/
theorem terminal_corner_leaf_turn (index : Fin terminalCornerGrid.val.leaves.length) :
    let leaf := Grid.getLeaf terminalCornerGrid.val index
    Lifted.sum (by decide : (0 : Rational) < 1)
      (fun slot => (Path.Filling.comparison leaf.originalComparisons slot).traversal.turn)
      (Slot.boundaryOccurrences Quadrilateral.disk) = Lifted.zero (by decide) :=
  Grid.leaf_turn_zero (Grid.getLeaf terminalCornerGrid.val index)

section WholeBoundary

open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Geometry.Rational.Box.Gaussian

/-- The same saved far-from-identity matrix grid has a simple exact polynomial image. -/
private theorem terminal_corner_image (point : Canonical) :
    Grid.image (terminalCornerCoordinates 0) (terminalCornerCoordinates 1) point =
      (⟨1 + 3 * point.re, (1 + point.re) * (point.im - 1 / 2)⟩ : Point Rational) := by
  have actual := Grid.Matrix.coefficients_value terminalCornerMatrix terminalCornerVector point
  dsimp only at actual
  rewrite [terminal_corner_matrix_value, terminal_corner_vector_value,
    Point.environment_one, frame_caches.2] at actual
  apply actual.trans
  apply Point.ext <;> dsimp only [Point.Vector.transform, Matrix2.identityInterpolation,
    Matrix2.add, Matrix2.scalarScale, Matrix2.identity] <;> ring1

/-- Cache the actual original terminal frame's image of its same first reference ray once. -/
private def terminalCornerFirst : Canonical :=
  let actual := Point.Vector.transform terminalFrame.map.matrix
    (⟨referenceStart.re, referenceStart.im⟩ : Point Rational)
  ⟨actual.x, actual.y⟩

/-- The saved endpoint is the same genuine anisotropic frame image. -/
private theorem terminal_corner_first : terminalCornerFirst = ⟨4, -1⟩ := by
  dsimp only [terminalCornerFirst]
  rewrite [frame_caches.2]
  decide

/-- Only the missing original bottom chord is constructed from its same two actual endpoint caches. -/
private def terminalCornerBottom := Segment.segment coordinatePolynomial referenceStart terminalCornerFirst

/-- Only the missing terminal frame chord is constructed from its two actual physical endpoint caches. -/
private def terminalCornerRight := Segment.segment coordinatePolynomial terminalCornerFirst physicalFinish

/-- The genuine positive physical coordinates supply one independent original bottom scan. -/
private def terminalCornerBottomComparison : Comparison terminalCornerBottom (1 : Rational) :=
  Comparison.ofSegmentPivot (by decide) terminalCornerBottom referenceStart terminalCornerFirst rfl false 1
    (by decide) (by decide) (by rewrite [terminal_corner_first]; decide)
    (by rewrite [terminal_corner_first]; decide)

/-- The terminal physical chord has its own independently computed original positive-pivot scan. -/
private def terminalCornerRightComparison : Comparison terminalCornerRight (1 : Rational) :=
  Comparison.ofSegmentPivot (by decide) terminalCornerRight terminalCornerFirst physicalFinish rfl false 1
    (by decide) (by rewrite [terminal_corner_first]; decide) (by decide)
    (by rewrite [terminal_corner_first]; decide)

/-- The left traversal adopts the SAME independently retained original reference comparison once. -/
private def terminalCornerBackward := Reversal.ofComparison referenceComparison

/-- Fill only the newly needed original complete corner-grid incidence from its same cached preparation. -/
private def terminalCornerFilling := Grid.fill terminalCornerGrid.val ⟨by decide, by decide⟩

/-- Retain one original recursive side decomposition for the same complete corner grid. -/
private def terminalCornerSides := PreparedBoxPartitions.decomposeSides terminalCornerGrid.val.actualDepth

/-- The four original code words are computed once from the same saved decomposition. -/
private def terminalCornerCodes := Grid.sideIndices terminalCornerGrid.val terminalCornerSides

/-- Every retained side code is the original bounded boundary word of that same preparation. -/
private theorem terminal_corner_codes (side : Fin 4) :
    terminalCornerCodes side = Grid.boundaryIndices terminalCornerGrid.val side :=
  Grid.sideIndices_original terminalCornerGrid.val terminalCornerSides rfl side

/-- The original checked incidence retains the actual four side occurrence banks once. -/
private def terminalCornerSlots := Grid.boundarySlots terminalCornerGrid.val terminalCornerFilling.realization.mesh
  terminalCornerFilling.realization.incidence ⟨by decide, by decide⟩ terminalCornerGrid.property
  terminalCornerCodes terminal_corner_codes

/-- The same newly filled grid uses the actual cached bottom chord in its original orientation. -/
private theorem terminal_corner_bottom_value (time : Rational) :
    Path.value terminalCornerBottom (1 : Rational) time =
      let point := Affine.line (Corners.sideStart terminalCornerBox 0)
        (Corners.sideFinish terminalCornerBox 0 - Corners.sideStart terminalCornerBox 0) time
      let actual := Grid.image (terminalCornerCoordinates 0) (terminalCornerCoordinates 1) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1) := by
  have actual := Comparison.segment_value (parameter := (1 : Rational)) referenceStart terminalCornerFirst time
  apply actual.trans
  dsimp only
  rewrite [terminal_corner_first, terminal_corner_image]
  apply Pair.ext
  · change (1 : Rational) + time * (4 - 1) = 1 + 3 * (0 + (time * (1 - 0) - 0 * (0 - 0)))
    ring1
  · change (-1 / 2 : Rational) + time * (-1 - (-1 / 2)) =
      (1 + (0 + (time * (1 - 0) - 0 * (0 - 0)))) *
        ((0 + (time * (0 - 0) + 0 * (1 - 0))) - 1 / 2)
    rewrite [show (-1 : Rational) / 2 = -(1 / 2) by decide,
      show (-1 : Rational) - (-(1 / 2)) = -(1 / 2) by decide]
    ring1

/-- The same complete grid's right side is its actual terminal-frame chord, with its own retained scan. -/
private theorem terminal_corner_right_value (time : Rational) :
    Path.value terminalCornerRight (1 : Rational) time =
      let point := Affine.line (Corners.sideStart terminalCornerBox 1)
        (Corners.sideFinish terminalCornerBox 1 - Corners.sideStart terminalCornerBox 1) time
      let actual := Grid.image (terminalCornerCoordinates 0) (terminalCornerCoordinates 1) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1) := by
  have actual := Comparison.segment_value (parameter := (1 : Rational)) terminalCornerFirst physicalFinish time
  apply actual.trans
  dsimp only
  rewrite [terminal_corner_first, terminal_corner_image]
  apply Pair.ext
  · change (4 : Rational) + time * (4 - 4) = 1 + 3 * (1 + (time * (1 - 1) - 0 * (1 - 0)))
    ring1
  · change (-1 : Rational) + time * (1 - (-1)) =
      (1 + (1 + (time * (1 - 1) - 0 * (1 - 0)))) *
        ((0 + (time * (1 - 0) + 0 * (1 - 1))) - 1 / 2)
    calc
      _ = 2 * time - 1 := by ring1
      _ = 2 * time - 2 * (1 / 2) :=
        congrArg (fun value : Rational => 2 * time - value) (by decide : (1 : Rational) = 2 * (1 / 2))
      _ = _ := by ring1

/-- The actual top image reuses the SAME original saved terminal-to-reference connector. -/
private theorem terminal_corner_top_value (time : Rational) :
    Path.value (Path.Filling.path paths (.boundary ⟨1, by decide⟩)) (1 : Rational) time =
      let point := Affine.line (Corners.sideStart terminalCornerBox 2)
        (Corners.sideFinish terminalCornerBox 2 - Corners.sideStart terminalCornerBox 2) time
      let actual := Grid.image (terminalCornerCoordinates 0) (terminalCornerCoordinates 1) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1) := by
  have actual := Comparison.segment_value (parameter := (1 : Rational)) physicalFinish referenceFinish time
  apply actual.trans
  dsimp only
  rewrite [terminal_corner_image]
  apply Pair.ext
  · change (4 : Rational) + time * (1 - 4) = 1 + 3 * (1 + (time * (0 - 1) - 0 * (1 - 1)))
    ring1
  · change (1 : Rational) + time * (1 / 2 - 1) =
      (1 + (1 + (time * (0 - 1) - 0 * (1 - 1)))) *
        ((1 + (time * (1 - 1) + 0 * (0 - 1))) - 1 / 2)
    simp only [sub_self, mul_zero, zero_mul, add_zero]
    rewrite [show (1 / 2 : Rational) - 1 = -(1 / 2) by decide,
      show (1 : Rational) - 1 / 2 = 1 / 2 by decide]
    calc
      _ = 1 - time * (1 / 2) := by ring1
      _ = 2 * (1 / 2) - time * (1 / 2) :=
        congrArg (fun value : Rational => value - time * (1 / 2)) (by decide : (1 : Rational) = 2 * (1 / 2))
      _ = _ := by ring1

/-- The nonconstant reference path retains its original reverse parameter and SAME independent reference scan. -/
private theorem terminal_corner_reference_value (time : Rational) :
    Path.value reference.reverse (1 : Rational) time =
      let point := Affine.line (Corners.sideStart terminalCornerBox 3)
        (Corners.sideFinish terminalCornerBox 3 - Corners.sideStart terminalCornerBox 3) (1 - time)
      let actual := Grid.image (terminalCornerCoordinates 0) (terminalCornerCoordinates 1) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1) := by
  apply Pair.ext <;> dsimp only
  · exact (reversed_real time).trans (by
      rewrite [terminal_corner_image]
      change (1 : Rational) = 1 + 3 * (0 + ((1 - time) * (0 - 0) - 0 * (0 - 1)))
      ring1)
  · change ((Segment.segment coordinatePolynomial referenceFinish referenceStart).affine 1 (-1) 0 1).imagPart.eval
      time = _
    rewrite [PolynomialEdge.affine_imaginary, Segment.coordinate_imaginary, terminal_corner_image]
    change (1 / 2 : Rational) + (1 + -1 * time) * (-1 / 2 - 1 / 2) =
      (1 + (0 + ((1 - time) * (0 - 0) - 0 * (0 - 1)))) *
        ((1 + ((1 - time) * (0 - 1) + 0 * (0 - 0))) - 1 / 2)
    rewrite [show (-1 : Rational) / 2 = -(1 / 2) by decide,
      show (-(1 / 2) : Rational) - 1 / 2 = -1 by decide]
    calc
      _ = time + ((1 / 2) - 1) := by ring1
      _ = time + (-(1 / 2)) :=
        congrArg (fun value : Rational => time + value) (by decide : (1 / 2 : Rational) - 1 = -(1 / 2))
      _ = _ := by ring1

/-- Genuine full-grid geometry retains the complete nonconstant reference turn in the physical connector balance.

The original far-from-identity frame, same matrix/tangent/coefficient banks
and original filled mesh supply the independent boundary scans. Only the
missing bottom and right chords are constructed once. The original top
and reference comparisons, including its actual positive-cut count, remain
separate retained inputs; no zero-reference or desired turn is supplied.
-/
theorem terminal_corner_whole_turn :
    Lifted.compose terminalCornerBottomComparison.traversal.turn
      (Lifted.compose terminalCornerRightComparison.traversal.turn
        (Path.Filling.comparison comparisons (.boundary ⟨1, by decide⟩)).traversal.turn) =
          referenceComparison.traversal.turn := by
  exact Grid.Filled.connector_turn terminalCornerFilling ⟨by decide, by decide⟩ terminalCornerGrid.property
    terminalCornerSides rfl terminalCornerCodes rfl terminalCornerSlots
    (Grid.boundarySlots_retained terminalCornerGrid.val terminalCornerFilling.realization.mesh
      terminalCornerFilling.realization.incidence ⟨by decide, by decide⟩ terminalCornerGrid.property
      terminalCornerCodes terminal_corner_codes)
    terminalCornerBottomComparison terminalCornerRightComparison
    (Path.Filling.comparison comparisons (.boundary ⟨1, by decide⟩)) referenceComparison terminalCornerBackward
    (Segment.coordinate_parameters referenceStart terminalCornerFirst)
    (Segment.coordinate_parameters terminalCornerFirst physicalFinish) (unit_parameters (.boundary ⟨1, by decide⟩))
    (by decide) terminal_corner_bottom_value terminal_corner_right_value terminal_corner_top_value
    terminal_corner_reference_value rfl

end WholeBoundary

end CanonicalCornerGrid

section SignedRestrictions

open Purelib.Integration.Partition renaming Interval → EndpointInterval
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

/-- The actual ordered physical walk includes a descending piece and a stationary occurrence on the included cut. -/
private def restrictionIntervals : VectorData EndpointInterval 4 :=
  .cons ⟨0, 3 / 4⟩ (.cons ⟨3 / 4, 1 / 2⟩ (.cons ⟨1 / 2, 1 / 2⟩ (.cons ⟨1 / 2, 1⟩ .nil)))

/-- Each physical affine restriction is materialized once from the same original nonlinear frame path. -/
private def restrictionEdges : VectorData PolynomialEdge 4 :=
  let original := physical
  vectorOfFn (fun index =>
    let interval := restrictionIntervals index
    original.affine interval.start (interval.finish - interval.start) 0 1)

/-- Every retained restriction keeps its exact original affine coordinate-table provenance. -/
private theorem restriction_original (index : Fin 4) :
    restrictionEdges index = physical.affine (restrictionIntervals index).start
      ((restrictionIntervals index).finish - (restrictionIntervals index).start) 0 1 := by
  dsimp only [restrictionEdges]
  exact vectorOfFn_apply _ index

/-- The independently scanned restriction occurrences all retain their actual unit parameter interval. -/
private theorem restriction_unit (index : Fin 4) :
    (restrictionEdges index).start = 0 ∧ (restrictionEdges index).stop = 1 :=
  ⟨congrArg PolynomialEdge.start (restriction_original index),
    congrArg PolynomialEdge.stop (restriction_original index)⟩

/-- True strict unit order belongs to each retained affine occurrence, including the stationary physical image. -/
private theorem restriction_proper (index : Fin 4) :
    (restrictionEdges index).start < (restrictionEdges index).stop := by
  rewrite [(restriction_unit index).1, (restriction_unit index).2]
  decide

/-- Each actual affine coordinate table reads the same physical frame curve at its genuine mapped parameter. -/
private theorem restriction_real (index : Fin 4) (time : Rational) :
    (restrictionEdges index).realPart.eval time = physical.realPart.eval
      ((restrictionIntervals index).start +
        ((restrictionIntervals index).finish - (restrictionIntervals index).start) * time) :=
  (congrArg (fun edge : PolynomialEdge => edge.realPart.eval time) (restriction_original index)).trans
    (physical.affine_real _ _ _ _ time)

/-- The same true real-coordinate floor excludes zero on every actual signed and stationary affine image. -/
private def restrictionClearance (index : Fin 4) :
    PairClearance (restrictionEdges index).realPart
      (restrictionEdges index).imagPart
      ⟨(restrictionEdges index).start, (restrictionEdges index).stop, (restriction_proper index).le⟩ where
  bound := 1
  positive := by decide
  lower := by
    intro time _
    have lower := physical_real_lower
      ((restrictionIntervals index).start +
        ((restrictionIntervals index).finish - (restrictionIntervals index).start) * time)
    rewrite [← restriction_real index time] at lower
    have paid := Arithmetic.mul_le_mul_direct lower lower (by decide)
      ((by decide : (0 : Rational) ≤ 1).trans lower)
    exact (paid.trans_eq (by ring1)).trans
      (le_add_of_nonneg_right (Arithmetic.sq_nonneg_direct _))

/-- Four genuine independent scan caches adopt those same stored physical polynomial occurrences once. -/
private def restrictionComparisons :
    DependentVector (fun index => Comparison (restrictionEdges index) (1 : Rational)) :=
  DependentVector.ofFn (fun index => Comparison.scan (restrictionEdges index) (by decide)
    (restriction_proper index) (restrictionClearance index))

/-- The actual mapped restrictions form an ordered chain through their retained original physical endpoints. -/
private theorem restriction_chain :
    EndpointInterval.Chain physical.start physical.stop
      (([0, 1, 2, 3] : List (Fin 4)).map (fun index => restrictionIntervals index)) := by
  change EndpointInterval.Chain 0 1 [⟨0, 3 / 4⟩, ⟨3 / 4, 1 / 2⟩, ⟨1 / 2, 1 / 2⟩, ⟨1 / 2, 1⟩]
  exact .cons (.cons (.cons (.cons (.nil 1))))

/-- The same retained affine coordinate tables read the original nonlinear physical path at the mapped parameter. -/
private theorem restriction_value (index : Fin 4) (time : Rational) :
    Path.value (restrictionEdges index) (1 : Rational) time = Path.value physical (1 : Rational)
      ((restrictionIntervals index).start +
        ((restrictionIntervals index).finish - (restrictionIntervals index).start) * time) :=
  (congrArg (fun edge : PolynomialEdge => Path.value edge (1 : Rational) time) (restriction_original index)).trans
    (Path.Winding.affine_value physical _ _ 0 1 1 time)

/-- The retained affine source parameter is the actual original interval start. -/
private theorem restriction_initial (index : Fin 4) :
    (restrictionIntervals index).start +
      ((restrictionIntervals index).finish - (restrictionIntervals index).start) * (restrictionEdges index).start =
      (restrictionIntervals index).start := by
  rewrite [(restriction_unit index).1]
  ring1

/-- The retained affine terminal parameter is the actual original interval finish. -/
private theorem restriction_terminal (index : Fin 4) :
    (restrictionIntervals index).start +
      ((restrictionIntervals index).finish - (restrictionIntervals index).start) * (restrictionEdges index).stop =
      (restrictionIntervals index).finish := by
  rewrite [(restriction_unit index).2]
  ring1

/-- Genuine ascending, descending and stationary original scans derive the nonlinear whole path's complete turn. -/
theorem signed_restriction_turn :
    Lifted.sum physicalComparison.traversal.positive
      (fun index => (restrictionComparisons.get index).traversal.turn) ([0, 1, 2, 3] : List (Fin 4)) =
      physicalComparison.traversal.turn :=
  physicalComparison.sum_turns_eq_of_affine_restrictions [0, 1, 2, 3] restrictionEdges restrictionComparisons.get
    (fun index => (restrictionIntervals index).start)
    (fun index => (restrictionIntervals index).finish - (restrictionIntervals index).start)
    (fun index => restrictionIntervals index) restriction_chain restriction_value
    restriction_initial restriction_terminal

/-- The same actual scan word derives its positive whole-path cut count without a proposed integer input. -/
theorem signed_restriction_crossings :
    (([0, 1, 2, 3] : List (Fin 4)).map
      (fun index => (restrictionComparisons.get index).traversal.crossings)).foldl Int.add 0 = 1 :=
  (physicalComparison.crossings_sum_of_affine_restrictions [0, 1, 2, 3] restrictionEdges restrictionComparisons.get
    (fun index => (restrictionIntervals index).start)
    (fun index => (restrictionIntervals index).finish - (restrictionIntervals index).start)
    (fun index => restrictionIntervals index) restriction_chain restriction_value
    restriction_initial restriction_terminal).trans physical_crossings

end SignedRestrictions

end TestPurelib.Geometry.FrameStrips
