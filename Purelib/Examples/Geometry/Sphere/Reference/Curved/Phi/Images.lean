module

meta import Purelib.Elab.ConstructiveInjectivity

import Purelib.Geometry.Plane.Metric.Field.Pullback

import Purelib.Geometry.Plane.Metric.Connection.Differential

import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Pullback

import Purelib.Geometry.Plane.Metric.Field.Conformal
import Purelib.RationalFunctions.Curve.Turning.Frame
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Metric
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
import Purelib.Algebra.Field.ExplicitField
import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Topology.Chain.PathBoundary
import Purelib.Geometry.Plane.Metric.Connection.Geodesic
import Purelib.RationalFunctions.Multivariate.Basic

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries
public import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Source.Bank
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Pullback
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.RationalFunctions.Multivariate.Identity
import Purelib.Data.Gaussian.Cast
import Purelib.Geometry.Plane.RationalForm.Curve
import Purelib.Polynomial.Dense.Gaussian.Derivative
import Purelib.Geometry.Plane.Point.Affine

import Purelib.Integration.Program.Comparison
import Purelib.Data.Rat.Sign.Jump
import Purelib.LinearAlgebra.Coordinates2.Invertible
import Purelib.Data.Int.Arithmetic
import Purelib.Algebra.Quadratic.Pair.Norm.Positive
import Purelib.Geometry.Rational.Affine
import Purelib.Polynomial.Clearance.Pair.Basic
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.Geometry.Plane.Metric.Field
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Data.List.Map
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Rational.Plane.Turn.Path.CoordinateBound
import Purelib.Geometry.Space.Sphere.Stereographic.Cells
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Gaussian.Field
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Geometry.Space.Sphere.Stereographic.Sector
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Data.Rat.Fraction.Arithmetic

import Purelib.Geometry.Plane.RationalForm
import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
import Purelib.Topology.Surface.Triangulation.Octahedron
public import Purelib.RationalFunctions.Curve.Turning.Clearance
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Geometry.Plane.Metric.Isometry
import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Geometry.Space.Sphere.Stereographic
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Integration.Program.Gaussian.Arithmetic

import Purelib.RationalFunctions.Multivariate.Bounds

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Turning

public import Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

/-!
# Reference Curved Phi Images on the original stereographic sphere

The original maps, curves, source programmes and retained caches remain
parents of these constructions and their exact geometric/source readbacks.
-/

open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor)
open Purelib.Geometry.Space.Sphere
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Examples.Geometry.Sphere.Ordinary

/-- One original exterior chord has the existing positive rational floor from its actual two endpoint rays. -/
private def exteriorFloor (quarter : Quadrant) (position : Fin 3) : Rational :=
  Point.Vector.affineNormSqFloor
    ⟨(Exterior.incoming quarter position).re, (Exterior.incoming quarter position).im⟩
    ⟨(Exterior.outgoing quarter position).re, (Exterior.outgoing quarter position).im⟩

/-- The actual positive endpoint determinant makes this same retained exterior floor positive. -/
private theorem exteriorFloor_positive (quarter : Quadrant) (position : Fin 3) :
    0 < exteriorFloor quarter position :=
  Point.Vector.affineNormSqFloor_pos _ _ (Exterior.determinant quarter position).ne'

/-- The existing affine norm law bounds the actual whole exterior curve without another raw scan. -/
private theorem exteriorFloor_lower (quarter : Quadrant) (position : Fin 3) (time : Rational) :
    exteriorFloor quarter position ≤
      ((Line.segment (Exterior.incoming quarter position) (Exterior.outgoing quarter position)).point time).normSq := by
  have actual := Point.Vector.affine_normSq_lower
    (⟨(Exterior.incoming quarter position).re, (Exterior.incoming quarter position).im⟩ : Point Rational)
    (⟨(Exterior.outgoing quarter position).re, (Exterior.outgoing quarter position).im⟩ : Point Rational) time
  exact actual.trans_eq (by rewrite [Line.segment_point]; dsimp only [Canonical.normSq]; ring1)

/-- Retain only rational floor values, adopting the old arc clearance and the same genuine exterior endpoints. -/
public def rawFloors (quarter : Quadrant) : VectorData Rational 6 :=
  .cons 1 (.cons (exteriorFloor quarter 1)
    (.cons ((Scans.clearances.get quarter).bound / 16 ^ 2)
      (.cons (exteriorFloor quarter 2) (.cons 1 (.cons (exteriorFloor quarter 0) .nil)))))

/-- Every actual raw entry floor is positive independently of any source-image comparison or count. -/
public theorem rawFloor_positive (quarter : Quadrant) (index : Fin 6) : 0 < (rawFloors quarter).get index := by
  have cases : ∀ index : Fin 6, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5 := by decide
  rcases cases index with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide : (0 : Rational) < 1)
  · exact exteriorFloor_positive quarter 1
  · exact Fraction.Order.Field.div_pos_direct (Scans.clearances.get quarter).positive (by decide)
  · exact exteriorFloor_positive quarter 2
  · exact (by decide : (0 : Rational) < 1)
  · exact exteriorFloor_positive quarter 0

/-- The old arc clearance pays its same tangent-curve point norm through the original denominator bound. -/
private theorem arc_point_floor (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (Scans.clearances.get quarter).bound / 16 ^ 2 ≤
      ((preparations.get quarter).differential.tangentCurve.point time).normSq := by
  have inside : (⟨(Scans.views quarter).edge.start, (Scans.views quarter).edge.stop,
      (Scans.proper quarter).le⟩ : Purelib.Data.Rat.Interval.Bounds).Contains time :=
    ⟨(Scans.views quarter).edge_start.le.trans lower, upper.trans (Scans.views quarter).edge_stop.symm.le⟩
  have denominator : ((preparations.get quarter).differential.tangentCurve.denominatorAt time).normSq ≤ 16 := by
    rewrite [RationalCurve.Differential.tangentCurve_denominatorAt,
      Canonical.normSq_mul]
    have paid := Arithmetic.mul_le_mul_direct (arc_denominator_upper quarter time lower upper)
      (arc_denominator_upper quarter time lower upper) (Canonical.normSq_nonneg _) (by decide)
    exact paid.trans_eq (by decide : (4 : Rational) * 4 = 16)
  exact (Scans.views quarter).point_normSq_lower (Scans.clearances.get quarter) 16 (by decide) time inside
    ((preparations.get quarter).differential.tangentCurve_defined time (boundaries.defined quarter 1 time)) denominator

/-- The old arc clearance and original ray denominators bound the same actual chronological ray points. -/
public theorem rawFloor_lower (quarter : Quadrant) (index : Fin 6) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (rawFloors quarter).get index ≤ (((rays quarter).get index).1.point time).normSq := by
  have axis (selected : Quadrant) :
      1 ≤ ((Line.segment (Sector.base selected) (Sector.base selected)).point time).normSq := by
    rewrite [Line.segment_point]
    exact ((Radial.norm selected).symm.trans (by dsimp only [Canonical.normSq]; ring1)).le
  have cases : ∀ index : Fin 6, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5 := by decide
  rcases cases index with rfl | rfl | rfl | rfl | rfl | rfl
  · exact axis quarter
  · exact exteriorFloor_lower quarter 1 time
  · exact arc_point_floor quarter time lower upper
  · exact exteriorFloor_lower quarter 2 time
  · exact axis (Radial.returningQuarter quarter)
  · exact exteriorFloor_lower quarter 0 time

/-- The original phi map cache is admitted on its same reference triangle. -/
public theorem row_admitted (quarter : Quadrant) (row : Row quarter) (point : Point Rational)
    (inside : Sector.Triangle.Contains quarter point) : row.expressions.Admitted point := by
  rcases row with ⟨map, original, expressions, pullback, density, _, frame, _⟩
  cases original
  exact Sector.Triangle.toSector_admitted quarter expressions point inside

/-- The existing regional metric bound applies to these same retained row and pointwise Differential operands. -/
private theorem row_first_lower (quarter : Quadrant) (row : Row quarter) (point : Point Rational)
    (inside : Sector.Triangle.Contains quarter point) {mapAdmitted : row.expressions.Admitted point}
    (mapData : RationalMap.Differential row.expressions point mapAdmitted)
    {targetAdmitted : Stereographic.metric.Admitted mapData.image}
    (targetData : Field.Differential Stereographic.metric mapData.image targetAdmitted)
    {sourceAdmitted : row.pullback.source.Admitted point}
    (sourceData : Field.Differential row.pullback.source point sourceAdmitted) :
    1 / 4 ≤ sourceData.form.matrix.a := by
  rcases row with ⟨map, original, expressions, pullback, density, densityOriginal, frame, _⟩
  cases original
  exact (Sector.Triangle.regional_bounds pullback density densityOriginal inside mapData targetData sourceData).1

/-- The same regional data bounds the original source frame's density factor. -/
private theorem row_density_lower (quarter : Quadrant) (row : Row quarter) (point : Point Rational)
    (inside : Sector.Triangle.Contains quarter point) {mapAdmitted : row.expressions.Admitted point}
    (mapData : RationalMap.Differential row.expressions point mapAdmitted)
    {targetAdmitted : Stereographic.metric.Admitted mapData.image}
    (targetData : Field.Differential Stereographic.metric mapData.image targetAdmitted)
    {sourceAdmitted : row.pullback.source.Admitted point}
    (sourceData : Field.Differential row.pullback.source point sourceAdmitted) :
    1 / 2 ≤ ((density_on quarter row).parameterMap sourceData inside).factor := by
  rewrite [(density_on quarter row).parameterMap_factor sourceData inside]
  rcases row with ⟨map, original, expressions, pullback, density, densityOriginal, frame, _⟩
  cases original
  exact (Sector.Triangle.regional_bounds pullback density densityOriginal inside mapData targetData sourceData).2.1

/-- The genuine original phi image lies in the same physical sector disk. -/
private theorem row_image_inside (quarter : Quadrant) (row : Row quarter) (point : Point Rational)
    (inside : Sector.Triangle.Contains quarter point) : Sector.Contains quarter (row.map.eval point) := by
  rewrite [row.map_eq]
  exact Sector.Triangle.toSector_contains quarter point inside

/-- The original composed sphere coefficient is at least one on the retained reference triangle. -/
private theorem row_coefficient_lower (quarter : Quadrant) (row : Row quarter) (point : Point Rational)
    (inside : Sector.Triangle.Contains quarter point) {mapAdmitted : row.expressions.Admitted point}
    (mapData : RationalMap.Differential row.expressions point mapAdmitted)
    {targetAdmitted : Stereographic.metric.Admitted mapData.image}
    (targetData : Field.Differential Stereographic.metric mapData.image targetAdmitted) :
    1 ≤ row.pullback.composed.xx.eval (Point.environment point) := by
  have physical : Sector.Contains quarter mapData.image :=
    mapData.image_eq.symm ▸ row_image_inside quarter row point inside
  have disk : mapData.image.x * mapData.image.x + mapData.image.y * mapData.image.y ≤ 1 :=
    (Stereographic.radiusSquared_eval mapData.image).symm.trans_le physical.1
  have coefficient := congrArg (fun form : Gram Rational => form.matrix.a)
    (row.pullback.composed_cache mapData targetData)
  change row.pullback.composed.xx.eval (Point.environment point) = targetData.form.matrix.a at coefficient
  have target : targetData.form.matrix.a = Stereographic.density.eval (Point.environment mapData.image) :=
    (congrArg (fun form : Gram Rational => form.matrix.a) targetData.form_eq).trans
      (show (Stereographic.metric.formAt mapData.image).matrix.a =
        Stereographic.density.eval (Point.environment mapData.image) from rfl)
  exact (Stereographic.density_bounds mapData.image disk).1.trans_eq (coefficient.trans target).symm

/-- The actual retained source image has the old ray floor divided by four on the same unit interval. -/
public theorem source_image_point_lower (quarter : Quadrant) (index : Fin 6)
    (image : Prepared.MatrixImage ((rays quarter).get index).2 ((matrices quarter).1.get index))
    (second : Prepared image.horizontal.curve 0 1) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (rawFloors quarter).get index / 4 ≤ (image.horizontal.curve.point time).normSq := by
  let row := caches.2.get quarter
  let position := (positionMaps quarter).1.get index
  let point := position.eval (⟨time, 0⟩ : Point Rational)
  have inside := native_inside quarter index time lower upper
  let mapData := RationalMap.Differential.ofPoint row.expressions point (row_admitted quarter row point inside)
  let targetAdmitted := Stereographic.metric_admitted mapData.image
  let targetData := Field.Differential.ofPoint metricPartials mapData.image targetAdmitted
  let sourceAdmitted := row.pullback.source_admitted mapData targetAdmitted
  let sourceData := Field.Differential.ofPoint (Field.Expressions.ofMetric row.pullback.source) point sourceAdmitted
  let frame := (density_on quarter row).frame sourceData inside
  have actual := source_image_norm quarter row ((rays quarter).get index).2 position (sourceAction quarter)
    _ (source_matrix quarter index) image second time (ray_defined quarter index time)
    (position_maps quarter index time).1 inside mapData targetData sourceData frame
  have firstLower := row_first_lower quarter row point inside mapData targetData sourceData
  have physical : Sector.Contains quarter mapData.image :=
    mapData.image_eq.symm ▸ row_image_inside quarter row point inside
  have disk : mapData.image.x * mapData.image.x + mapData.image.y * mapData.image.y ≤ 1 :=
    (Stereographic.radiusSquared_eval mapData.image).symm.trans_le physical.1
  have densityLower := (Stereographic.density_bounds mapData.image disk).1
  have firstNonnegative : 0 ≤ sourceData.form.matrix.a := (by decide : (0 : Rational) ≤ 1 / 4).trans firstLower
  have coefficient := Arithmetic.mul_le_mul_direct firstLower densityLower (by decide) firstNonnegative
  have rayLower := rawFloor_lower quarter index time lower upper
  have scaled := Arithmetic.mul_le_mul_direct coefficient rayLower (rawFloor_positive quarter index).le
    (Arithmetic.mul_nonneg_direct firstNonnegative ((by decide : (0 : Rational) ≤ 1).trans densityLower))
  exact (show (rawFloors quarter).get index / 4 = ((1 / 4) * 1) * (rawFloors quarter).get index by
    rewrite [Fraction.Field.div_eq_mul_inv_direct,
      show (4 : Rational)⁻¹ = 1 / 4 by decide]
    ring1).trans_le
      (scaled.trans_eq actual.symm)

open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- Literal target-coframe action reads the genuine density-square multiple of the same original ray norm. -/
private theorem target_image_norm (quarter : Quadrant) (index : Fin 6)
    (image : Prepared.MatrixImage ((rays quarter).get index).2 ((matrices quarter).2.get index))
    (time : Rational) :
    (image.horizontal.curve.point time).normSq =
      (Stereographic.density.eval (Point.environment
        (((positionMaps quarter).2.get index).eval (⟨time, 0⟩ : Point Rational)))) ^ 2 *
          (((rays quarter).get index).1.point time).normSq := by
  let position := (positionMaps quarter).2.get index
  let sample : Point Rational := ⟨time, 0⟩
  let point := position.eval sample
  let value := Stereographic.density.eval (Point.environment point)
  have positionDefined := (position_maps quarter index time).2.1
  have fieldDefined : Matrix.RationalFunctions.Defined caches.1.val (Point.environment point) := by
    rewrite [caches.1.property]
    exact Stereographic.densityFactor.frameExpressions_defined point (Stereographic.metric_admitted point)
  have fieldValue : Matrix.RationalFunctions.eval (Point.environment point) caches.1.val =
      Matrix.scalarScale value Matrix.identity := by
    rewrite [caches.1.property]
    apply Matrix.ext
    · change value = value * 1
      ring1
    · change (RationalFunction.constant 0).eval _ = value * 0
      rewrite [RationalFunction.eval_constant]
      ring1
    · change (RationalFunction.constant 0).eval _ = value * 0
      rewrite [RationalFunction.eval_constant]
      ring1
    · change value = value * 1
      ring1
  have matrixDefined : Matrix.RationalFunctions.Defined ((matrices quarter).2.get index)
      (Point.environment sample) := by
    rewrite [target_matrix]
    exact Matrix.RationalFunctions.defined_compose caches.1.val (Point.environment position) _ _
      (position.coordinate_defined sample positionDefined) (fun axis => (position.coordinate_eval sample axis).symm)
      fieldDefined
  have matrixValue : Matrix.RationalFunctions.eval (Point.environment sample) ((matrices quarter).2.get index) =
      Matrix.scalarScale value Matrix.identity := by
    rewrite [target_matrix]
    exact (Matrix.RationalFunctions.eval_compose caches.1.val (Point.environment position) _ _
      (position.coordinate_defined sample positionDefined) (fun axis => (position.coordinate_eval sample axis).symm)
      fieldDefined).trans fieldValue
  have actual := image.point time (ray_defined quarter index time) matrixDefined
  rewrite [matrixValue] at actual
  have first := congrArg Point.x actual
  have last := congrArg Point.y actual
  change (image.horizontal.curve.point time).re = _ at first
  change (image.horizontal.curve.point time).im = _ at last
  change (image.horizontal.curve.point time).re * (image.horizontal.curve.point time).re +
    (image.horizontal.curve.point time).im * (image.horizontal.curve.point time).im = _
  rewrite [first, last]
  change _ = value ^ 2 * ((((rays quarter).get index).1.point time).re *
    (((rays quarter).get index).1.point time).re + (((rays quarter).get index).1.point time).im *
      (((rays quarter).get index).1.point time).im)
  dsimp only [transform, Matrix.scalarScale, Matrix.identity, Prepared.chartPoint]
  ring1

/-- The actual retained target image keeps the same old ray floor on its genuine unit-time physical base. -/
private theorem target_image_point_lower (quarter : Quadrant) (index : Fin 6)
    (image : Prepared.MatrixImage ((rays quarter).get index).2 ((matrices quarter).2.get index))
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (rawFloors quarter).get index ≤ (image.horizontal.curve.point time).normSq := by
  let point := ((positionMaps quarter).2.get index).eval (⟨time, 0⟩ : Point Rational)
  have sector : Sector.Contains quarter point := by
    change Sector.Contains quarter (((positionMaps quarter).2.get index).eval (⟨time, 0⟩ : Point Rational))
    exact (mapped_positions quarter index time) ▸ row_image_inside quarter (caches.2.get quarter) _
      (native_inside quarter index time lower upper)
  have disk : point.x * point.x + point.y * point.y ≤ 1 :=
    (Stereographic.radiusSquared_eval point).symm.trans_le sector.1
  have densityLower := (Stereographic.density_bounds point disk).1
  have square := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) densityLower 2
  have rayLower := rawFloor_lower quarter index time lower upper
  have paid := Arithmetic.mul_le_mul_direct square rayLower (rawFloor_positive quarter index).le
    (Arithmetic.sq_nonneg_direct _)
  exact (show (rawFloors quarter).get index = 1 ^ 2 * (rawFloors quarter).get index by ring1).trans_le
    (paid.trans_eq (target_image_norm quarter index image time).symm)

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat (Interval)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path (CoordinateBound coordinate)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)

/-- Retain the actual finite raw-point floor values outside every image-entry producer. -/
@[expose] public def floors := DependentVector.ofFn rawFloors

/-- A retained floor lookup is exactly the original raw clearance or affine endpoint floor. -/
public theorem floor_original (quarter : Quadrant) (index : Fin 6) :
    (floors.get quarter).get index = (rawFloors quarter).get index :=
  congrArg (fun values => values.get index) (DependentVector.ofFn_get rawFloors quarter)

/-- Each saved actual point floor is strictly positive. -/
public theorem floor_positive (quarter : Quadrant) (index : Fin 6) : 0 < (floors.get quarter).get index :=
  (rawFloor_positive quarter index).trans_eq (floor_original quarter index).symm

/-- The original coupled image tuple retains its raw ray, matrix field, Horizontal and target preparation. -/
public abbrev Image (quarter : Quadrant) (index : Fin 6) (target : Bool) :=
  (image : Prepared.MatrixImage ((rays quarter).get index).2
    ((if target then (matrices quarter).2 else (matrices quarter).1).get index)) ×
    Prepared image.horizontal.curve 0 1

/-- Every actual image preparation has its original proper unit endpoints. -/
public theorem image_proper {curve : RationalCurve} (prepared : Prepared curve 0 1) :
    prepared.edge.start < prepared.edge.stop := by
  rewrite [prepared.edge_start, prepared.edge_stop]
  decide

/-- The clearance interval uses the same actual image edge endpoints. -/
@[expose] public def imageInterval {curve : RationalCurve} (prepared : Prepared curve 0 1) : Interval.Bounds :=
  ⟨prepared.edge.start, prepared.edge.stop, (image_proper prepared).le⟩

/-- Actual image-interval membership retains the genuine original unit-time bounds. -/
public theorem imageInterval_unit {curve : RationalCurve} (prepared : Prepared curve 0 1)
    (time : Rational) (inside : (imageInterval prepared).Contains time) : 0 ≤ time ∧ time ≤ 1 := by
  change prepared.edge.start ≤ time ∧ time ≤ prepared.edge.stop at inside
  exact ⟨prepared.edge_start.symm.le.trans inside.1, inside.2.trans prepared.edge_stop.le⟩

/-- The original source image's cleared coordinate is its actual position times its denominator quadrance. -/
private theorem source_coordinate_value (quarter : Quadrant) (index : Fin 6)
    (actual : Image quarter index false) (imaginary : Bool) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (coordinate actual.2.edge imaginary).eval time =
      (actual.1.horizontal.curve.denominatorAt time).normSq *
        (if imaginary then (actual.2.position 1 time).im else (actual.2.position 1 time).re) := by
  have denominator := source_image_denominator quarter index actual.1 time lower upper
  have positive : (0 : Rational) < (1 / 16 : Rational) ^ 2 * (1 / 16) ^ 2 := by decide
  have defined : actual.1.horizontal.curve.denominatorAt time ≠ 0 := by
    intro zero
    rewrite [zero, Canonical.normSq_zero] at denominator
    exact positive.2 denominator
  exact actual.2.coordinate_value_eq imaginary _ rfl time defined

/-- A positive position-coordinate floor gives a bound for the same original cleared image edge. -/
private def source_coordinate_lower (quarter : Quadrant) (index : Fin 6)
    (actual : Image quarter index false) (imaginary : Bool) (interval : Interval.Bounds)
    (refines : interval.Refines (imageInterval actual.2)) (magnitude : Rational) (positive : 0 < magnitude)
    (bounded : ∀ time, interval.Contains time → magnitude ≤
      (if imaginary then (actual.2.position 1 time).im else (actual.2.position 1 time).re)) :
    CoordinateBound actual.2.edge interval imaginary := by
  let denominator : Rational := (1 / 16 : Rational) ^ 2 * (1 / 16) ^ 2
  have denominatorPositive : 0 < denominator := by decide
  apply CoordinateBound.lower (denominator * magnitude) (Arithmetic.mul_pos_direct denominatorPositive positive)
  intro time inside
  have unit := imageInterval_unit actual.2 time ⟨refines.1.trans inside.1, inside.2.trans refines.2⟩
  have denominatorBound := source_image_denominator quarter index actual.1 time unit.1 unit.2
  have scaleNonnegative := denominatorPositive.le.trans denominatorBound
  have product := Arithmetic.mul_le_mul_direct denominatorBound (bounded time inside) positive.le scaleNonnegative
  exact product.trans_eq (source_coordinate_value quarter index actual imaginary time unit.1 unit.2).symm

/-- A negative position-coordinate floor gives a bound for the same original cleared image edge. -/
private def source_coordinate_upper (quarter : Quadrant) (index : Fin 6)
    (actual : Image quarter index false) (imaginary : Bool) (interval : Interval.Bounds)
    (refines : interval.Refines (imageInterval actual.2)) (magnitude : Rational) (positive : 0 < magnitude)
    (bounded : ∀ time, interval.Contains time →
      (if imaginary then (actual.2.position 1 time).im else (actual.2.position 1 time).re) ≤ -magnitude) :
    CoordinateBound actual.2.edge interval imaginary := by
  let denominator : Rational := (1 / 16 : Rational) ^ 2 * (1 / 16) ^ 2
  have denominatorPositive : 0 < denominator := by decide
  apply CoordinateBound.upper (denominator * magnitude) (Arithmetic.mul_pos_direct denominatorPositive positive)
  intro time inside
  have unit := imageInterval_unit actual.2 time ⟨refines.1.trans inside.1, inside.2.trans refines.2⟩
  have denominatorBound := source_image_denominator quarter index actual.1 time unit.1 unit.2
  have scaleNonnegative := denominatorPositive.le.trans denominatorBound
  have negative := Arithmetic.neg_le_neg_direct (bounded time inside)
  have positiveBound : magnitude ≤ -
      (if imaginary then (actual.2.position 1 time).im else (actual.2.position 1 time).re) :=
    (show magnitude = -(-magnitude) by ring1).trans_le negative
  have product := Arithmetic.mul_le_mul_direct denominatorBound positiveBound positive.le scaleNonnegative
  have value := source_coordinate_value quarter index actual imaginary time unit.1 unit.2
  have result : denominator * magnitude ≤ -(coordinate actual.2.edge imaginary).eval time :=
    product.trans_eq (by rewrite [value]; ring1)
  have reversed := Arithmetic.neg_le_neg_direct result
  exact (by simpa only [neg_neg] using reversed)

/-- A genuine chart-pushed ray reads the same native vector in the retained source frame. -/
private theorem source_native_position {curve : RationalCurve} (quarter : Quadrant) (row : Row quarter)
    (ray : Prepared curve 0 1) (position : RationalMap)
    (action : { value : Matrix (RationalFunction 2) //
      value = Sector.Triangle.compactFrameAction row.pullback })
    (along : Matrix (RationalFunction 2))
    (original : along = Matrix.map
      (fun coefficient => coefficient.compose (Point.environment position)) action.val)
    (image : Prepared.MatrixImage ray along) (second : Prepared image.horizontal.curve 0 1)
    (time : Rational) (rayDefined : curve.denominatorAt time ≠ 0)
    (positionDefined : position.Defined (⟨time, 0⟩ : Point Rational))
    (inside : Sector.Triangle.Contains quarter (position.eval (⟨time, 0⟩ : Point Rational)))
    {mapAdmitted : row.expressions.Admitted (position.eval (⟨time, 0⟩ : Point Rational))}
    (mapData : RationalMap.Differential row.expressions (position.eval (⟨time, 0⟩ : Point Rational)) mapAdmitted)
    {sourceAdmitted : row.pullback.source.Admitted (position.eval (⟨time, 0⟩ : Point Rational))}
    (sourceData : Field.Differential row.pullback.source (position.eval (⟨time, 0⟩ : Point Rational)) sourceAdmitted)
    (frame : Gram.Frame sourceData.form ((density_on quarter row).parameterMap sourceData inside)
      (⟨1, 0⟩ : Point Rational)) (vector : Point Rational)
    (pushed : ray.chartPoint time = transform mapData.jacobian vector) :
    second.position 1 time =
      (let result := transform frame.map.matrix vector
       (⟨result.x, result.y⟩ : Pair Rational 1)) := by
  have reading := (source_image_position quarter row ray position action along original image second time
    rayDefined positionDefined inside mapData sourceData frame).2
  have inverse : transform mapData.inverse (transform mapData.jacobian vector) = vector := by
    rewrite [mapData.inverse_original]
    exact Point.Vector.transform_inverse_after mapData.invertible vector
  rewrite [pushed, inverse] at reading
  exact reading

/-- The original source image reads the compact action of the retained chart column on the same ray. -/
private theorem source_column_position {curve : RationalCurve} (quarter : Quadrant) (row : Row quarter)
    (ray : Prepared curve 0 1) (position : RationalMap)
    (action : { value : Matrix (RationalFunction 2) //
      value = Sector.Triangle.compactFrameAction row.pullback })
    (along : Matrix (RationalFunction 2))
    (original : along = Matrix.map
      (fun coefficient => coefficient.compose (Point.environment position)) action.val)
    (image : Prepared.MatrixImage ray along) (second : Prepared image.horizontal.curve 0 1)
    (time : Rational) (rayDefined : curve.denominatorAt time ≠ 0)
    (positionDefined : position.Defined (⟨time, 0⟩ : Point Rational))
    (inside : Sector.Triangle.Contains quarter (position.eval (⟨time, 0⟩ : Point Rational)))
    {mapAdmitted : row.expressions.Admitted (position.eval (⟨time, 0⟩ : Point Rational))}
    (mapData : RationalMap.Differential row.expressions (position.eval (⟨time, 0⟩ : Point Rational)) mapAdmitted)
    {targetAdmitted : Stereographic.metric.Admitted mapData.image}
    (targetData : Field.Differential Stereographic.metric mapData.image targetAdmitted)
    {sourceAdmitted : row.pullback.source.Admitted (position.eval (⟨time, 0⟩ : Point Rational))}
    (sourceData : Field.Differential row.pullback.source (position.eval (⟨time, 0⟩ : Point Rational)) sourceAdmitted)
    (frame : Gram.Frame sourceData.form ((density_on quarter row).parameterMap sourceData inside)
      (⟨1, 0⟩ : Point Rational)) :
    let coefficient := row.pullback.composed.xx.eval (Point.environment (position.eval (⟨time, 0⟩ : Point Rational)))
    let matrix : Matrix Rational := Matrix.scalarScale coefficient
      ⟨mapData.jacobian.a, mapData.jacobian.c, -mapData.jacobian.c, mapData.jacobian.a⟩
    let result := transform matrix (ray.chartPoint time)
    second.position 1 time = (⟨result.x, result.y⟩ : Pair Rational 1) := by
  have reading := (source_image_position quarter row ray position action along original image second time
    rayDefined positionDefined inside mapData sourceData frame).2
  rcases row with ⟨map, mapOriginal, expressions, pullback, density, densityOriginal, coframe, _⟩
  cases mapOriginal
  have actionFrame := Sector.Triangle.compactFrameAction_frame pullback density densityOriginal
    inside mapData targetData sourceData frame
  have actionValue := Field.Pullback.conformalFrameAction_eval mapData pullback.composed.xx
  have same : transform frame.map.matrix (transform mapData.inverse (ray.chartPoint time)) =
      transform (Matrix.scalarScale (pullback.composed.xx.eval
        (Point.environment (position.eval (⟨time, 0⟩ : Point Rational))))
        ⟨mapData.jacobian.a, mapData.jacobian.c, -mapData.jacobian.c, mapData.jacobian.a⟩)
        (ray.chartPoint time) := by
    rewrite [← Point.Vector.transform_mul, ← actionFrame]
    exact congrArg (fun matrix => transform matrix (ray.chartPoint time)) actionValue
  change second.position 1 time =
    (⟨(transform frame.map.matrix (transform mapData.inverse (ray.chartPoint time))).x,
      (transform frame.map.matrix (transform mapData.inverse (ray.chartPoint time))).y⟩ : Pair Rational 1) at reading
  rewrite [same] at reading
  exact reading

/-- The original exterior ray at the origin interpolates the two actual rotated side germs. -/
private theorem origin_exterior_ray (quarter : Quadrant) (time : Rational) :
    ((rays quarter).get 5).2.chartPoint time =
      Quadrant.rotate quarter ⟨time, time - 1⟩ := by
  change (⟨((Line.segment (Exterior.incoming quarter 0) (Exterior.outgoing quarter 0)).point time).re,
    ((Line.segment (Exterior.incoming quarter 0) (Exterior.outgoing quarter 0)).point time).im⟩ : Point Rational) = _
  rewrite [Line.segment_point]
  dsimp only [Exterior.incoming, Exterior.outgoing]
  rewrite [(Corners.actual_pair quarter 0).1, (Corners.actual_pair quarter 0).2]
  rewrite [ite_eq_left (show (0 : Fin 3).val = 0 by rfl), ite_eq_left (show (0 : Fin 3).val = 0 by rfl)]
  have choices : quarter = 0 ∨ quarter = 1 ∨ quarter = 2 ∨ quarter = 3 :=
    (by decide : ∀ value : Quadrant, value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3) quarter
  rcases choices with rfl | rfl | rfl | rfl <;>
    apply Point.ext <;>
    simp only [Sector.base, Quadrant.axis, Quadrant.rotate_zero, Quadrant.rotate_one,
      Quadrant.rotate_two, Quadrant.rotate_three, Basic.mul_re, Basic.mul_im,
      Basic.neg_re, Basic.neg_im] <;> ring1

/-- The first-axis exterior ray interpolates its original two side germs. -/
private theorem first_exterior_ray (quarter : Quadrant) (time : Rational) :
    ((rays quarter).get 1).2.chartPoint time =
      Quadrant.rotate quarter ⟨1 - time, 2 * time⟩ := by
  change (⟨((Line.segment (Exterior.incoming quarter 1) (Exterior.outgoing quarter 1)).point time).re,
    ((Line.segment (Exterior.incoming quarter 1) (Exterior.outgoing quarter 1)).point time).im⟩ : Point Rational) = _
  rewrite [Line.segment_point]
  dsimp only [Exterior.incoming, Exterior.outgoing]
  rewrite [(Corners.actual_pair quarter 1).1, (Corners.actual_pair quarter 1).2]
  rewrite [ite_eq_right (by decide : ¬ (1 : Fin 3).val = 0), ite_eq_left (show (1 : Fin 3).val = 1 by rfl)]
  rewrite [ite_eq_right (by decide : ¬ (1 : Fin 3).val = 0), ite_eq_left (show (1 : Fin 3).val = 1 by rfl)]
  have choices : quarter = 0 ∨ quarter = 1 ∨ quarter = 2 ∨ quarter = 3 :=
    (by decide : ∀ value : Quadrant, value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3) quarter
  rcases choices with rfl | rfl | rfl | rfl <;>
    apply Point.ext <;>
    simp only [Sector.base, Quadrant.axis, Quadrant.rotate_zero, Quadrant.rotate_one,
      Quadrant.rotate_two, Quadrant.rotate_three, Basic.mul_re, Basic.mul_im,
      Basic.neg_re, Basic.neg_im] <;> ring1

/-- The second-axis exterior ray interpolates its original two side germs. -/
private theorem second_exterior_ray (quarter : Quadrant) (time : Rational) :
    ((rays quarter).get 3).2.chartPoint time =
      Quadrant.rotate quarter ⟨time - 1, -time⟩ := by
  change (⟨((Line.segment (Exterior.incoming quarter 2) (Exterior.outgoing quarter 2)).point time).re,
    ((Line.segment (Exterior.incoming quarter 2) (Exterior.outgoing quarter 2)).point time).im⟩ : Point Rational) = _
  rewrite [Line.segment_point]
  dsimp only [Exterior.incoming, Exterior.outgoing]
  rewrite [(Corners.actual_pair quarter 2).1, (Corners.actual_pair quarter 2).2]
  rewrite [ite_eq_right (by decide : ¬ (2 : Fin 3).val = 0), ite_eq_right (by decide : ¬ (2 : Fin 3).val = 1)]
  rewrite [ite_eq_right (by decide : ¬ (2 : Fin 3).val = 0), ite_eq_right (by decide : ¬ (2 : Fin 3).val = 1)]
  have choices : quarter = 0 ∨ quarter = 1 ∨ quarter = 2 ∨ quarter = 3 :=
    (by decide : ∀ value : Quadrant, value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3) quarter
  rcases choices with rfl | rfl | rfl | rfl <;>
    apply Point.ext <;>
    simp only [Sector.base, Quadrant.axis, Quadrant.rotate_zero, Quadrant.rotate_one,
      Quadrant.rotate_two, Quadrant.rotate_three, Basic.mul_re, Basic.mul_im,
      Basic.neg_re, Basic.neg_im] <;> ring1

/-- The first-axis exterior image retains the actual chart column and metric coefficient. -/
private theorem first_exterior_position (quarter : Quadrant) (actual : Image quarter 1 false)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let point := ((positionMaps quarter).1.get 1).eval (⟨time, 0⟩ : Point Rational)
    let coefficient := (caches.2.get quarter).pullback.composed.xx.eval (Point.environment point)
    let column : Matrix Rational := if quarter.val = 0 ∨ quarter.val = 2 then ⟨1, 0, 0, 1⟩ else ⟨2, -1, 1, 2⟩
    let vector := transform column (Quadrant.rotate quarter ⟨1 - time, 2 * time⟩)
    1 ≤ coefficient ∧ (actual.2.position 1 time).re = coefficient * vector.x ∧
      (actual.2.position 1 time).im = coefficient * vector.y := by
  let row := caches.2.get quarter
  let position := (positionMaps quarter).1.get 1
  let point := position.eval (⟨time, 0⟩ : Point Rational)
  have inside := native_inside quarter 1 time lower upper
  let mapData := RationalMap.Differential.ofPoint row.expressions point (row_admitted quarter row point inside)
  let targetAdmitted := Stereographic.metric_admitted mapData.image
  let targetData := Field.Differential.ofPoint metricPartials mapData.image targetAdmitted
  let sourceAdmitted := row.pullback.source_admitted mapData targetAdmitted
  let sourceData := Field.Differential.ofPoint (Field.Expressions.ofMetric row.pullback.source) point sourceAdmitted
  let frame := (density_on quarter row).frame sourceData inside
  have reading := source_column_position quarter row ((rays quarter).get 1).2 position
    (sourceAction quarter) _ (source_matrix quarter 1) actual.1 actual.2 time
    (ray_defined quarter 1 time) (position_maps quarter 1 time).1 inside mapData targetData sourceData frame
  have base := (position_maps quarter 1 time).2.2.1
  change point = Quadrant.axis quarter at base
  have jacobian : mapData.jacobian =
      (if quarter.val = 0 ∨ quarter.val = 2 then (⟨1, 1, 0, 2⟩ : Matrix Rational) else ⟨2, 0, -1, 1⟩) := by
    rcases row with ⟨map, original, expressions, pullback, density, _, frame, _⟩
    cases original
    rewrite [mapData.jacobian_eq, base]
    exact (Sector.Triangle.toSector_vertex_jacobians quarter expressions).2.1
  rewrite [jacobian, first_exterior_ray] at reading
  have real := congrArg Pair.re reading
  have imaginary := congrArg Pair.im reading
  refine ⟨row_coefficient_lower quarter row point inside mapData targetData, ?_, ?_⟩
  all_goals
    by_cases same : quarter.val = 0 ∨ quarter.val = 2
    · simp only [ite_eq_left same, Matrix.scalarScale, transform] at real imaginary ⊢
      first | exact real.trans (by ring1) | exact imaginary.trans (by ring1)
    · simp only [ite_eq_right same, Matrix.scalarScale, transform] at real imaginary ⊢
      first | exact real.trans (by ring1) | exact imaginary.trans (by ring1)

/-- The second-axis exterior image retains the actual chart column and metric coefficient. -/
private theorem second_exterior_position (quarter : Quadrant) (actual : Image quarter 3 false)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let point := ((positionMaps quarter).1.get 3).eval (⟨time, 0⟩ : Point Rational)
    let coefficient := (caches.2.get quarter).pullback.composed.xx.eval (Point.environment point)
    let column : Matrix Rational := if quarter.val = 0 ∨ quarter.val = 2 then ⟨1, 1, -1, 1⟩ else ⟨1, 0, 0, 1⟩
    let vector := transform column (Quadrant.rotate quarter ⟨time - 1, -time⟩)
    1 ≤ coefficient ∧ (actual.2.position 1 time).re = coefficient * vector.x ∧
      (actual.2.position 1 time).im = coefficient * vector.y := by
  let row := caches.2.get quarter
  let position := (positionMaps quarter).1.get 3
  let point := position.eval (⟨time, 0⟩ : Point Rational)
  have inside := native_inside quarter 3 time lower upper
  let mapData := RationalMap.Differential.ofPoint row.expressions point (row_admitted quarter row point inside)
  let targetAdmitted := Stereographic.metric_admitted mapData.image
  let targetData := Field.Differential.ofPoint metricPartials mapData.image targetAdmitted
  let sourceAdmitted := row.pullback.source_admitted mapData targetAdmitted
  let sourceData := Field.Differential.ofPoint (Field.Expressions.ofMetric row.pullback.source) point sourceAdmitted
  let frame := (density_on quarter row).frame sourceData inside
  have reading := source_column_position quarter row ((rays quarter).get 3).2 position
    (sourceAction quarter) _ (source_matrix quarter 3) actual.1 actual.2 time
    (ray_defined quarter 3 time) (position_maps quarter 3 time).1 inside mapData targetData sourceData frame
  have base := (position_maps quarter 3 time).2.2.1
  change point = Quadrant.axis (Quadrant.next quarter) at base
  have jacobian : mapData.jacobian =
      (if quarter.val = 0 ∨ quarter.val = 2 then (⟨1, 0, 1, 1⟩ : Matrix Rational) else ⟨1, -1, 0, 1⟩) := by
    rcases row with ⟨map, original, expressions, pullback, density, _, frame, _⟩
    cases original
    rewrite [mapData.jacobian_eq, base]
    exact (Sector.Triangle.toSector_vertex_jacobians quarter expressions).2.2
  rewrite [jacobian, second_exterior_ray] at reading
  have real := congrArg Pair.re reading
  have imaginary := congrArg Pair.im reading
  refine ⟨row_coefficient_lower quarter row point inside mapData targetData, ?_, ?_⟩
  all_goals
    by_cases same : quarter.val = 0 ∨ quarter.val = 2
    · simp only [ite_eq_left same, Matrix.scalarScale, transform] at real imaginary ⊢
      first | exact real.trans (by ring1) | exact imaginary.trans (by ring1)
    · simp only [ite_eq_right same, Matrix.scalarScale, transform] at real imaginary ⊢
      first | exact real.trans (by ring1) | exact imaginary.trans (by ring1)

/-- A positive retained coefficient preserves a half-unit coordinate floor. -/
private theorem scaled_half (coefficient value : Rational) (coefficientLower : 1 ≤ coefficient)
    (valueLower : 1 / 2 ≤ value) : 1 / 2 ≤ coefficient * value := by
  have nonnegative : (0 : Rational) ≤ coefficient := (by decide : (0 : Rational) ≤ 1).trans coefficientLower
  have product := Arithmetic.mul_le_mul_direct coefficientLower valueLower (by decide : (0 : Rational) ≤ 1 / 2)
    nonnegative
  exact (show (1 / 2 : Rational) = 1 * (1 / 2) by ring1).le.trans product

/-- A positive retained coefficient preserves the corresponding negative coordinate ceiling. -/
private theorem scaled_neg_half (coefficient value : Rational) (coefficientLower : 1 ≤ coefficient)
    (valueLower : 1 / 2 ≤ value) : coefficient * (-value) ≤ -(1 / 2) := by
  have negative := Arithmetic.neg_le_neg_direct (scaled_half coefficient value coefficientLower valueLower)
  exact (by ring1 : coefficient * (-value) = -(coefficient * value)).le.trans negative

/-- On the first half of unit time the complementary affine coordinate is at least one half. -/
private theorem half_complement (time : Rational) (half : time ≤ 1 / 2) : 1 / 2 ≤ 1 - time :=
  (show (1 / 2 : Rational) = 1 - 1 / 2 by decide).le.trans
    (Arithmetic.sub_le_sub_left_direct half 1)

/-- On the second half of unit time twice the parameter is at least one half. -/
private theorem half_double (time : Rational) (half : 1 / 2 ≤ time) : 1 / 2 ≤ 2 * time := by
  have nonnegative : (0 : Rational) ≤ time := (by decide : (0 : Rational) ≤ 1 / 2).trans half
  have added := Arithmetic.add_le_add_right_direct nonnegative time
  exact half.trans ((by ring1 : time = 0 + time).le.trans (added.trans_eq (by ring1)))

/-- The positive first-axis affine component stays above one half on the unit interval. -/
private theorem half_growth (time : Rational) (lower : 0 ≤ time) : 1 / 2 ≤ 1 + 3 * time := by
  have nonnegative := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 3) lower
  have added := Arithmetic.add_le_add_right_direct nonnegative 1
  exact (by decide : (1 / 2 : Rational) ≤ 1).trans ((by ring1 : (1 : Rational) = 0 + 1).le.trans
    (added.trans_eq (by ring1)))

/-- The original first-axis exterior image has signed coordinate floors on both half intervals. -/
private theorem first_exterior_bounds (quarter : Quadrant) (actual : Image quarter 1 false)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (time ≤ 1 / 2 →
      (quarter = 0 → 1 / 2 ≤ (actual.2.position 1 time).re) ∧
      (quarter = 1 → (actual.2.position 1 time).re ≤ -(1 / 2)) ∧
      (quarter = 2 → (actual.2.position 1 time).re ≤ -(1 / 2)) ∧
      (quarter = 3 → 1 / 2 ≤ (actual.2.position 1 time).re)) ∧
    (1 / 2 ≤ time →
      (quarter = 0 → 1 / 2 ≤ (actual.2.position 1 time).im) ∧
      (quarter = 1 → (actual.2.position 1 time).re ≤ -(1 / 2)) ∧
      (quarter = 2 → (actual.2.position 1 time).im ≤ -(1 / 2)) ∧
      (quarter = 3 → 1 / 2 ≤ (actual.2.position 1 time).re)) := by
  let point := ((positionMaps quarter).1.get 1).eval (⟨time, 0⟩ : Point Rational)
  let coefficient := (caches.2.get quarter).pullback.composed.xx.eval (Point.environment point)
  have reading := first_exterior_position quarter actual time lower upper
  change 1 ≤ coefficient ∧ _ at reading
  constructor
  · intro half
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro same <;> cases same
    · dsimp only [Quadrant.rotate_zero, transform] at reading
      simp only [ite_eq_left (by decide : (((0 : Quadrant).val = 0 ∨ (0 : Quadrant).val = 2)))] at reading
      have bound := scaled_half coefficient (1 - time) reading.1 (half_complement time half)
      exact bound.trans_eq (by rewrite [reading.2.1]; ring1)
    · dsimp only [Quadrant.rotate_one, transform] at reading
      simp only [ite_eq_right (by decide : ¬ (((1 : Quadrant).val = 0 ∨ (1 : Quadrant).val = 2)))] at reading
      have bound := scaled_neg_half coefficient (1 + 3 * time) reading.1 (half_growth time lower)
      exact (by rewrite [reading.2.1]; ring1 :
        (actual.2.position 1 time).re = coefficient * (-(1 + 3 * time))).le.trans bound
    · dsimp only [Quadrant.rotate_two, transform] at reading
      simp only [ite_eq_left (by decide : (((2 : Quadrant).val = 0 ∨ (2 : Quadrant).val = 2)))] at reading
      have bound := scaled_neg_half coefficient (1 - time) reading.1 (half_complement time half)
      exact (by rewrite [reading.2.1]; ring1 :
        (actual.2.position 1 time).re = coefficient * (-(1 - time))).le.trans bound
    · dsimp only [Quadrant.rotate_three, transform] at reading
      simp only [ite_eq_right (by decide : ¬ (((3 : Quadrant).val = 0 ∨ (3 : Quadrant).val = 2)))] at reading
      have bound := scaled_half coefficient (1 + 3 * time) reading.1 (half_growth time lower)
      exact bound.trans_eq (by rewrite [reading.2.1]; ring1)
  · intro half
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro same <;> cases same
    · dsimp only [Quadrant.rotate_zero, transform] at reading
      simp only [ite_eq_left (by decide : (((0 : Quadrant).val = 0 ∨ (0 : Quadrant).val = 2)))] at reading
      have bound := scaled_half coefficient (2 * time) reading.1 (half_double time half)
      exact bound.trans_eq (by rewrite [reading.2.2]; ring1)
    · dsimp only [Quadrant.rotate_one, transform] at reading
      simp only [ite_eq_right (by decide : ¬ (((1 : Quadrant).val = 0 ∨ (1 : Quadrant).val = 2)))] at reading
      have bound := scaled_neg_half coefficient (1 + 3 * time) reading.1 (half_growth time lower)
      exact (by rewrite [reading.2.1]; ring1 :
        (actual.2.position 1 time).re = coefficient * (-(1 + 3 * time))).le.trans bound
    · dsimp only [Quadrant.rotate_two, transform] at reading
      simp only [ite_eq_left (by decide : (((2 : Quadrant).val = 0 ∨ (2 : Quadrant).val = 2)))] at reading
      have bound := scaled_neg_half coefficient (2 * time) reading.1 (half_double time half)
      exact (by rewrite [reading.2.2]; ring1 :
        (actual.2.position 1 time).im = coefficient * (-(2 * time))).le.trans bound
    · dsimp only [Quadrant.rotate_three, transform] at reading
      simp only [ite_eq_right (by decide : ¬ (((3 : Quadrant).val = 0 ∨ (3 : Quadrant).val = 2)))] at reading
      have bound := scaled_half coefficient (1 + 3 * time) reading.1 (half_growth time lower)
      exact bound.trans_eq (by rewrite [reading.2.1]; ring1)

/-- The original second-axis exterior image has signed coordinate floors on both half intervals. -/
private theorem second_exterior_bounds (quarter : Quadrant) (actual : Image quarter 3 false)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (time ≤ 1 / 2 →
      (quarter = 0 → (actual.2.position 1 time).re ≤ -(1 / 2)) ∧
      (quarter = 1 → (actual.2.position 1 time).im ≤ -(1 / 2)) ∧
      (quarter = 2 → 1 / 2 ≤ (actual.2.position 1 time).re) ∧
      (quarter = 3 → 1 / 2 ≤ (actual.2.position 1 time).im)) ∧
    (1 / 2 ≤ time →
      (quarter = 0 → (actual.2.position 1 time).re ≤ -(1 / 2)) ∧
      (quarter = 1 → 1 / 2 ≤ (actual.2.position 1 time).re) ∧
      (quarter = 2 → 1 / 2 ≤ (actual.2.position 1 time).re) ∧
      (quarter = 3 → (actual.2.position 1 time).re ≤ -(1 / 2))) := by
  let point := ((positionMaps quarter).1.get 3).eval (⟨time, 0⟩ : Point Rational)
  let coefficient := (caches.2.get quarter).pullback.composed.xx.eval (Point.environment point)
  have reading := second_exterior_position quarter actual time lower upper
  change 1 ≤ coefficient ∧ _ at reading
  constructor
  · intro half
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro same <;> cases same
    · dsimp only [Quadrant.rotate_zero, transform] at reading
      simp only [ite_eq_left (by decide : (((0 : Quadrant).val = 0 ∨ (0 : Quadrant).val = 2)))] at reading
      have bound := scaled_neg_half coefficient (1) reading.1 (by decide)
      exact (by rewrite [reading.2.1]; ring1 :
        (actual.2.position 1 time).re = coefficient * (-(1))).le.trans bound
    · dsimp only [Quadrant.rotate_one, transform] at reading
      simp only [ite_eq_right (by decide : ¬ (((1 : Quadrant).val = 0 ∨ (1 : Quadrant).val = 2)))] at reading
      have bound := scaled_neg_half coefficient (1 - time) reading.1 (half_complement time half)
      exact (by rewrite [reading.2.2]; ring1 :
        (actual.2.position 1 time).im = coefficient * (-(1 - time))).le.trans bound
    · dsimp only [Quadrant.rotate_two, transform] at reading
      simp only [ite_eq_left (by decide : (((2 : Quadrant).val = 0 ∨ (2 : Quadrant).val = 2)))] at reading
      have bound := scaled_half coefficient (1) reading.1 (by decide)
      exact bound.trans_eq (by rewrite [reading.2.1]; ring1)
    · dsimp only [Quadrant.rotate_three, transform] at reading
      simp only [ite_eq_right (by decide : ¬ (((3 : Quadrant).val = 0 ∨ (3 : Quadrant).val = 2)))] at reading
      have bound := scaled_half coefficient (1 - time) reading.1 (half_complement time half)
      exact bound.trans_eq (by rewrite [reading.2.2]; ring1)
  · intro half
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro same <;> cases same
    · dsimp only [Quadrant.rotate_zero, transform] at reading
      simp only [ite_eq_left (by decide : (((0 : Quadrant).val = 0 ∨ (0 : Quadrant).val = 2)))] at reading
      have bound := scaled_neg_half coefficient (1) reading.1 (by decide)
      exact (by rewrite [reading.2.1]; ring1 :
        (actual.2.position 1 time).re = coefficient * (-(1))).le.trans bound
    · dsimp only [Quadrant.rotate_one, transform] at reading
      simp only [ite_eq_right (by decide : ¬ (((1 : Quadrant).val = 0 ∨ (1 : Quadrant).val = 2)))] at reading
      have bound := scaled_half coefficient (time) reading.1 (half)
      exact bound.trans_eq (by rewrite [reading.2.1]; ring1)
    · dsimp only [Quadrant.rotate_two, transform] at reading
      simp only [ite_eq_left (by decide : (((2 : Quadrant).val = 0 ∨ (2 : Quadrant).val = 2)))] at reading
      have bound := scaled_half coefficient (1) reading.1 (by decide)
      exact bound.trans_eq (by rewrite [reading.2.1]; ring1)
    · dsimp only [Quadrant.rotate_three, transform] at reading
      simp only [ite_eq_right (by decide : ¬ (((3 : Quadrant).val = 0 ∨ (3 : Quadrant).val = 2)))] at reading
      have bound := scaled_neg_half coefficient (time) reading.1 (half)
      exact (by rewrite [reading.2.1]; ring1 :
        (actual.2.position 1 time).re = coefficient * (-(time))).le.trans bound

/-- The original origin exterior image is the rotated affine germ scaled by the retained positive metric coefficient. -/
private theorem origin_exterior_position (quarter : Quadrant) (actual : Image quarter 5 false)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let point := ((positionMaps quarter).1.get 5).eval (⟨time, 0⟩ : Point Rational)
    let coefficient := (caches.2.get quarter).pullback.composed.xx.eval (Point.environment point)
    let vector := Quadrant.rotate quarter ⟨time, time - 1⟩
    1 ≤ coefficient ∧ (actual.2.position 1 time).re = coefficient * vector.x ∧
      (actual.2.position 1 time).im = coefficient * vector.y := by
  let row := caches.2.get quarter
  let position := (positionMaps quarter).1.get 5
  let point := position.eval (⟨time, 0⟩ : Point Rational)
  have inside := native_inside quarter 5 time lower upper
  let mapData := RationalMap.Differential.ofPoint row.expressions point (row_admitted quarter row point inside)
  let targetAdmitted := Stereographic.metric_admitted mapData.image
  let targetData := Field.Differential.ofPoint metricPartials mapData.image targetAdmitted
  let sourceAdmitted := row.pullback.source_admitted mapData targetAdmitted
  let sourceData := Field.Differential.ofPoint (Field.Expressions.ofMetric row.pullback.source) point sourceAdmitted
  let frame := (density_on quarter row).frame sourceData inside
  have reading := source_column_position quarter row ((rays quarter).get 5).2 position
    (sourceAction quarter) _ (source_matrix quarter 5) actual.1 actual.2 time
    (ray_defined quarter 5 time) (position_maps quarter 5 time).1 inside mapData targetData sourceData frame
  have base := (position_maps quarter 5 time).2.2.1
  change point = (⟨0, 0⟩ : Point Rational) at base
  have jacobian : mapData.jacobian = Matrix.identity := by
    rcases row with ⟨map, original, expressions, pullback, density, _, frame, _⟩
    cases original
    rewrite [mapData.jacobian_eq, base]
    exact (Sector.Triangle.toSector_vertex_jacobians quarter expressions).1
  rewrite [jacobian, origin_exterior_ray] at reading
  have real := congrArg Pair.re reading
  have imaginary := congrArg Pair.im reading
  refine ⟨row_coefficient_lower quarter row point inside mapData targetData, ?_, ?_⟩
  · change (actual.2.position 1 time).re = _ at real
    dsimp only [Matrix.identity, Matrix.scalarScale, transform] at real
    exact real.trans (by ring1)
  · change (actual.2.position 1 time).im = _ at imaginary
    dsimp only [Matrix.identity, Matrix.scalarScale, transform] at imaginary
    exact imaginary.trans (by ring1)

/-- The two halves of the original origin exterior ray have explicit signed coordinate floors. -/
private theorem origin_exterior_bounds (quarter : Quadrant) (actual : Image quarter 5 false)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let x := (actual.2.position 1 time).re
    let y := (actual.2.position 1 time).im
    (time ≤ 1 / 2 →
      (quarter = 0 → y ≤ -(1 / 2)) ∧ (quarter = 1 → 1 / 2 ≤ x) ∧
      (quarter = 2 → 1 / 2 ≤ y) ∧ (quarter = 3 → x ≤ -(1 / 2))) ∧
    (1 / 2 ≤ time →
      (quarter = 0 → 1 / 2 ≤ x) ∧ (quarter = 1 → 1 / 2 ≤ y) ∧
      (quarter = 2 → x ≤ -(1 / 2)) ∧ (quarter = 3 → y ≤ -(1 / 2))) := by
  let point := ((positionMaps quarter).1.get 5).eval (⟨time, 0⟩ : Point Rational)
  let coefficient := (caches.2.get quarter).pullback.composed.xx.eval (Point.environment point)
  have reading := origin_exterior_position quarter actual time lower upper
  change 1 ≤ coefficient ∧ _ at reading
  have nonnegative : (0 : Rational) ≤ coefficient := (by decide : (0 : Rational) ≤ 1).trans reading.1
  have first (half : time ≤ 1 / 2) : coefficient * (time - 1) ≤ -(1 / 2) := by
    have bound : (1 / 2 : Rational) ≤ 1 - time :=
      (show (1 / 2 : Rational) = 1 - 1 / 2 by decide).le.trans
        (Arithmetic.sub_le_sub_left_direct half 1)
    have product := Arithmetic.mul_le_mul_direct reading.1 bound (by decide : (0 : Rational) ≤ 1 / 2)
      nonnegative
    have negative := Arithmetic.neg_le_neg_direct product
    exact (by ring1 : coefficient * (time - 1) = -(coefficient * (1 - time))).le.trans
      (negative.trans_eq (by ring1))
  have second (half : 1 / 2 ≤ time) : 1 / 2 ≤ coefficient * time := by
    have product := Arithmetic.mul_le_mul_direct reading.1 half (by decide : (0 : Rational) ≤ 1 / 2)
      nonnegative
    exact (show (1 / 2 : Rational) = 1 * (1 / 2) by ring1).le.trans product
  constructor
  · intro half
    have bound := first half
    have negative := Arithmetic.neg_le_neg_direct bound
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro same <;> cases same
    · simpa only [Quadrant.rotate_zero] using reading.2.2.trans_le bound
    · dsimp only [Quadrant.rotate_one] at reading
      exact (show (1 / 2 : Rational) = -(-(1 / 2)) by ring1).le.trans
        ((negative.trans_eq (by ring1 : -(coefficient * (time - 1)) =
          coefficient * (-(time - 1)))).trans_eq reading.2.1.symm)
    · dsimp only [Quadrant.rotate_two] at reading
      exact (show (1 / 2 : Rational) = -(-(1 / 2)) by ring1).le.trans
        ((negative.trans_eq (by ring1 : -(coefficient * (time - 1)) =
          coefficient * (-(time - 1)))).trans_eq reading.2.2.symm)
    · simpa only [Quadrant.rotate_three] using reading.2.1.trans_le bound
  · intro half
    have bound := second half
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro same <;> cases same
    · simpa only [Quadrant.rotate_zero] using bound.trans_eq reading.2.1.symm
    · simpa only [Quadrant.rotate_one] using bound.trans_eq reading.2.2.symm
    · have negative := Arithmetic.neg_le_neg_direct bound
      dsimp only [Quadrant.rotate_two] at reading
      exact reading.2.1.trans_le ((by ring1 : coefficient * (-time) = -(coefficient * time)).le.trans negative)
    · have negative := Arithmetic.neg_le_neg_direct bound
      dsimp only [Quadrant.rotate_three] at reading
      exact reading.2.2.trans_le ((by ring1 : coefficient * (-time) = -(coefficient * time)).le.trans negative)

/-- The original origin exterior image has two genuine signed coordinate cells. -/
private def origin_exterior_cover (quarter : Quadrant) (actual : Image quarter 5 false) :
    Path.Cover actual.2.edge (imageInterval actual.2) := by
  have afterStart : (imageInterval actual.2).lower < 1 / 2 := by
    change actual.2.edge.start < 1 / 2
    rewrite [actual.2.edge_start]
    decide
  have beforeStop : (1 / 2 : Rational) < (imageInterval actual.2).upper := by
    change (1 / 2 : Rational) < actual.2.edge.stop
    rewrite [actual.2.edge_stop]
    decide
  apply Path.Cover.split (1 / 2) afterStart beforeStop
  · if same : quarter = 0 then
      apply Path.Cover.cell
      apply Path.HalfPlane.imaginaryBound
      apply source_coordinate_upper quarter 5 actual true ⟨(imageInterval actual.2).lower, 1 / 2, afterStart.le⟩
        ⟨le_rfl, beforeStop.le⟩ (1 / 2) (by decide)
      intro time inside
      have unit := imageInterval_unit actual.2 time ⟨inside.1, inside.2.trans beforeStop.le⟩
      exact (origin_exterior_bounds quarter actual time unit.1 unit.2).1 inside.2 |>.1 same
    else if same : quarter = 1 then
      apply Path.Cover.cell
      apply Path.HalfPlane.realBound
      apply source_coordinate_lower quarter 5 actual false ⟨(imageInterval actual.2).lower, 1 / 2, afterStart.le⟩
        ⟨le_rfl, beforeStop.le⟩ (1 / 2) (by decide)
      intro time inside
      have unit := imageInterval_unit actual.2 time ⟨inside.1, inside.2.trans beforeStop.le⟩
      exact (origin_exterior_bounds quarter actual time unit.1 unit.2).1 inside.2 |>.2.1 same
    else if same : quarter = 2 then
      apply Path.Cover.cell
      apply Path.HalfPlane.imaginaryBound
      apply source_coordinate_lower quarter 5 actual true ⟨(imageInterval actual.2).lower, 1 / 2, afterStart.le⟩
        ⟨le_rfl, beforeStop.le⟩ (1 / 2) (by decide)
      intro time inside
      have unit := imageInterval_unit actual.2 time ⟨inside.1, inside.2.trans beforeStop.le⟩
      exact (origin_exterior_bounds quarter actual time unit.1 unit.2).1 inside.2 |>.2.2.1 same
    else
      have same : quarter = 3 := by
        have cases : quarter = 0 ∨ quarter = 1 ∨ quarter = 2 ∨ quarter = 3 :=
          (by decide : ∀ value : Quadrant, value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3) quarter
        rcases cases with first | second | third | last <;> first | contradiction | exact last
      apply Path.Cover.cell
      apply Path.HalfPlane.realBound
      apply source_coordinate_upper quarter 5 actual false ⟨(imageInterval actual.2).lower, 1 / 2, afterStart.le⟩
        ⟨le_rfl, beforeStop.le⟩ (1 / 2) (by decide)
      intro time inside
      have unit := imageInterval_unit actual.2 time ⟨inside.1, inside.2.trans beforeStop.le⟩
      exact (origin_exterior_bounds quarter actual time unit.1 unit.2).1 inside.2 |>.2.2.2 same
  · if same : quarter = 0 then
      apply Path.Cover.cell
      apply Path.HalfPlane.realBound
      apply source_coordinate_lower quarter 5 actual false ⟨1 / 2, (imageInterval actual.2).upper, beforeStop.le⟩
        ⟨afterStart.le, le_rfl⟩ (1 / 2) (by decide)
      intro time inside
      have unit := imageInterval_unit actual.2 time ⟨afterStart.le.trans inside.1, inside.2⟩
      exact (origin_exterior_bounds quarter actual time unit.1 unit.2).2 inside.1 |>.1 same
    else if same : quarter = 1 then
      apply Path.Cover.cell
      apply Path.HalfPlane.imaginaryBound
      apply source_coordinate_lower quarter 5 actual true ⟨1 / 2, (imageInterval actual.2).upper, beforeStop.le⟩
        ⟨afterStart.le, le_rfl⟩ (1 / 2) (by decide)
      intro time inside
      have unit := imageInterval_unit actual.2 time ⟨afterStart.le.trans inside.1, inside.2⟩
      exact (origin_exterior_bounds quarter actual time unit.1 unit.2).2 inside.1 |>.2.1 same
    else if same : quarter = 2 then
      apply Path.Cover.cell
      apply Path.HalfPlane.realBound
      apply source_coordinate_upper quarter 5 actual false ⟨1 / 2, (imageInterval actual.2).upper, beforeStop.le⟩
        ⟨afterStart.le, le_rfl⟩ (1 / 2) (by decide)
      intro time inside
      have unit := imageInterval_unit actual.2 time ⟨afterStart.le.trans inside.1, inside.2⟩
      exact (origin_exterior_bounds quarter actual time unit.1 unit.2).2 inside.1 |>.2.2.1 same
    else
      have same : quarter = 3 := by
        have cases : quarter = 0 ∨ quarter = 1 ∨ quarter = 2 ∨ quarter = 3 :=
          (by decide : ∀ value : Quadrant, value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3) quarter
        rcases cases with first | second | third | last <;> first | contradiction | exact last
      apply Path.Cover.cell
      apply Path.HalfPlane.imaginaryBound
      apply source_coordinate_upper quarter 5 actual true ⟨1 / 2, (imageInterval actual.2).upper, beforeStop.le⟩
        ⟨afterStart.le, le_rfl⟩ (1 / 2) (by decide)
      intro time inside
      have unit := imageInterval_unit actual.2 time ⟨afterStart.le.trans inside.1, inside.2⟩
      exact (origin_exterior_bounds quarter actual time unit.1 unit.2).2 inside.1 |>.2.2.2 same

/-- The original first-axis exterior image has two genuine signed coordinate cells. -/
private def first_exterior_cover (quarter : Quadrant) (actual : Image quarter 1 false) :
    Path.Cover actual.2.edge (imageInterval actual.2) := by
  have afterStart : (imageInterval actual.2).lower < 1 / 2 := by
    change actual.2.edge.start < 1 / 2
    rewrite [actual.2.edge_start]
    decide
  have beforeStop : (1 / 2 : Rational) < (imageInterval actual.2).upper := by
    change (1 / 2 : Rational) < actual.2.edge.stop
    rewrite [actual.2.edge_stop]
    decide
  apply Path.Cover.split (1 / 2) afterStart beforeStop
  · if same : quarter = 0 then
      apply Path.Cover.cell
      apply Path.HalfPlane.realBound
      apply source_coordinate_lower quarter 1 actual false ⟨(imageInterval actual.2).lower, 1 / 2, afterStart.le⟩
        ⟨le_rfl, beforeStop.le⟩ (1 / 2) (by decide)
      intro time inside
      have unit := imageInterval_unit actual.2 time ⟨inside.1, inside.2.trans beforeStop.le⟩
      exact (first_exterior_bounds quarter actual time unit.1 unit.2).1 inside.2 |>.1 same
    else if same : quarter = 1 then
      apply Path.Cover.cell
      apply Path.HalfPlane.realBound
      apply source_coordinate_upper quarter 1 actual false ⟨(imageInterval actual.2).lower, 1 / 2, afterStart.le⟩
        ⟨le_rfl, beforeStop.le⟩ (1 / 2) (by decide)
      intro time inside
      have unit := imageInterval_unit actual.2 time ⟨inside.1, inside.2.trans beforeStop.le⟩
      exact (first_exterior_bounds quarter actual time unit.1 unit.2).1 inside.2 |>.2.1 same
    else if same : quarter = 2 then
      apply Path.Cover.cell
      apply Path.HalfPlane.realBound
      apply source_coordinate_upper quarter 1 actual false ⟨(imageInterval actual.2).lower, 1 / 2, afterStart.le⟩
        ⟨le_rfl, beforeStop.le⟩ (1 / 2) (by decide)
      intro time inside
      have unit := imageInterval_unit actual.2 time ⟨inside.1, inside.2.trans beforeStop.le⟩
      exact (first_exterior_bounds quarter actual time unit.1 unit.2).1 inside.2 |>.2.2.1 same
    else
      have same : quarter = 3 := by
        have cases : quarter = 0 ∨ quarter = 1 ∨ quarter = 2 ∨ quarter = 3 :=
          (by decide : ∀ value : Quadrant, value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3) quarter
        rcases cases with first | second | third | last <;> first | contradiction | exact last
      apply Path.Cover.cell
      apply Path.HalfPlane.realBound
      apply source_coordinate_lower quarter 1 actual false ⟨(imageInterval actual.2).lower, 1 / 2, afterStart.le⟩
        ⟨le_rfl, beforeStop.le⟩ (1 / 2) (by decide)
      intro time inside
      have unit := imageInterval_unit actual.2 time ⟨inside.1, inside.2.trans beforeStop.le⟩
      exact (first_exterior_bounds quarter actual time unit.1 unit.2).1 inside.2 |>.2.2.2 same
  · if same : quarter = 0 then
      apply Path.Cover.cell
      apply Path.HalfPlane.imaginaryBound
      apply source_coordinate_lower quarter 1 actual true ⟨1 / 2, (imageInterval actual.2).upper, beforeStop.le⟩
        ⟨afterStart.le, le_rfl⟩ (1 / 2) (by decide)
      intro time inside
      have unit := imageInterval_unit actual.2 time ⟨afterStart.le.trans inside.1, inside.2⟩
      exact (first_exterior_bounds quarter actual time unit.1 unit.2).2 inside.1 |>.1 same
    else if same : quarter = 1 then
      apply Path.Cover.cell
      apply Path.HalfPlane.realBound
      apply source_coordinate_upper quarter 1 actual false ⟨1 / 2, (imageInterval actual.2).upper, beforeStop.le⟩
        ⟨afterStart.le, le_rfl⟩ (1 / 2) (by decide)
      intro time inside
      have unit := imageInterval_unit actual.2 time ⟨afterStart.le.trans inside.1, inside.2⟩
      exact (first_exterior_bounds quarter actual time unit.1 unit.2).2 inside.1 |>.2.1 same
    else if same : quarter = 2 then
      apply Path.Cover.cell
      apply Path.HalfPlane.imaginaryBound
      apply source_coordinate_upper quarter 1 actual true ⟨1 / 2, (imageInterval actual.2).upper, beforeStop.le⟩
        ⟨afterStart.le, le_rfl⟩ (1 / 2) (by decide)
      intro time inside
      have unit := imageInterval_unit actual.2 time ⟨afterStart.le.trans inside.1, inside.2⟩
      exact (first_exterior_bounds quarter actual time unit.1 unit.2).2 inside.1 |>.2.2.1 same
    else
      have same : quarter = 3 := by
        have cases : quarter = 0 ∨ quarter = 1 ∨ quarter = 2 ∨ quarter = 3 :=
          (by decide : ∀ value : Quadrant, value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3) quarter
        rcases cases with first | second | third | last <;> first | contradiction | exact last
      apply Path.Cover.cell
      apply Path.HalfPlane.realBound
      apply source_coordinate_lower quarter 1 actual false ⟨1 / 2, (imageInterval actual.2).upper, beforeStop.le⟩
        ⟨afterStart.le, le_rfl⟩ (1 / 2) (by decide)
      intro time inside
      have unit := imageInterval_unit actual.2 time ⟨afterStart.le.trans inside.1, inside.2⟩
      exact (first_exterior_bounds quarter actual time unit.1 unit.2).2 inside.1 |>.2.2.2 same

/-- The original second-axis exterior image has two genuine signed coordinate cells. -/
private def second_exterior_cover (quarter : Quadrant) (actual : Image quarter 3 false) :
    Path.Cover actual.2.edge (imageInterval actual.2) := by
  have afterStart : (imageInterval actual.2).lower < 1 / 2 := by
    change actual.2.edge.start < 1 / 2
    rewrite [actual.2.edge_start]
    decide
  have beforeStop : (1 / 2 : Rational) < (imageInterval actual.2).upper := by
    change (1 / 2 : Rational) < actual.2.edge.stop
    rewrite [actual.2.edge_stop]
    decide
  apply Path.Cover.split (1 / 2) afterStart beforeStop
  · if same : quarter = 0 then
      apply Path.Cover.cell
      apply Path.HalfPlane.realBound
      apply source_coordinate_upper quarter 3 actual false ⟨(imageInterval actual.2).lower, 1 / 2, afterStart.le⟩
        ⟨le_rfl, beforeStop.le⟩ (1 / 2) (by decide)
      intro time inside
      have unit := imageInterval_unit actual.2 time ⟨inside.1, inside.2.trans beforeStop.le⟩
      exact (second_exterior_bounds quarter actual time unit.1 unit.2).1 inside.2 |>.1 same
    else if same : quarter = 1 then
      apply Path.Cover.cell
      apply Path.HalfPlane.imaginaryBound
      apply source_coordinate_upper quarter 3 actual true ⟨(imageInterval actual.2).lower, 1 / 2, afterStart.le⟩
        ⟨le_rfl, beforeStop.le⟩ (1 / 2) (by decide)
      intro time inside
      have unit := imageInterval_unit actual.2 time ⟨inside.1, inside.2.trans beforeStop.le⟩
      exact (second_exterior_bounds quarter actual time unit.1 unit.2).1 inside.2 |>.2.1 same
    else if same : quarter = 2 then
      apply Path.Cover.cell
      apply Path.HalfPlane.realBound
      apply source_coordinate_lower quarter 3 actual false ⟨(imageInterval actual.2).lower, 1 / 2, afterStart.le⟩
        ⟨le_rfl, beforeStop.le⟩ (1 / 2) (by decide)
      intro time inside
      have unit := imageInterval_unit actual.2 time ⟨inside.1, inside.2.trans beforeStop.le⟩
      exact (second_exterior_bounds quarter actual time unit.1 unit.2).1 inside.2 |>.2.2.1 same
    else
      have same : quarter = 3 := by
        have cases : quarter = 0 ∨ quarter = 1 ∨ quarter = 2 ∨ quarter = 3 :=
          (by decide : ∀ value : Quadrant, value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3) quarter
        rcases cases with first | second | third | last <;> first | contradiction | exact last
      apply Path.Cover.cell
      apply Path.HalfPlane.imaginaryBound
      apply source_coordinate_lower quarter 3 actual true ⟨(imageInterval actual.2).lower, 1 / 2, afterStart.le⟩
        ⟨le_rfl, beforeStop.le⟩ (1 / 2) (by decide)
      intro time inside
      have unit := imageInterval_unit actual.2 time ⟨inside.1, inside.2.trans beforeStop.le⟩
      exact (second_exterior_bounds quarter actual time unit.1 unit.2).1 inside.2 |>.2.2.2 same
  · if same : quarter = 0 then
      apply Path.Cover.cell
      apply Path.HalfPlane.realBound
      apply source_coordinate_upper quarter 3 actual false ⟨1 / 2, (imageInterval actual.2).upper, beforeStop.le⟩
        ⟨afterStart.le, le_rfl⟩ (1 / 2) (by decide)
      intro time inside
      have unit := imageInterval_unit actual.2 time ⟨afterStart.le.trans inside.1, inside.2⟩
      exact (second_exterior_bounds quarter actual time unit.1 unit.2).2 inside.1 |>.1 same
    else if same : quarter = 1 then
      apply Path.Cover.cell
      apply Path.HalfPlane.realBound
      apply source_coordinate_lower quarter 3 actual false ⟨1 / 2, (imageInterval actual.2).upper, beforeStop.le⟩
        ⟨afterStart.le, le_rfl⟩ (1 / 2) (by decide)
      intro time inside
      have unit := imageInterval_unit actual.2 time ⟨afterStart.le.trans inside.1, inside.2⟩
      exact (second_exterior_bounds quarter actual time unit.1 unit.2).2 inside.1 |>.2.1 same
    else if same : quarter = 2 then
      apply Path.Cover.cell
      apply Path.HalfPlane.realBound
      apply source_coordinate_lower quarter 3 actual false ⟨1 / 2, (imageInterval actual.2).upper, beforeStop.le⟩
        ⟨afterStart.le, le_rfl⟩ (1 / 2) (by decide)
      intro time inside
      have unit := imageInterval_unit actual.2 time ⟨afterStart.le.trans inside.1, inside.2⟩
      exact (second_exterior_bounds quarter actual time unit.1 unit.2).2 inside.1 |>.2.2.1 same
    else
      have same : quarter = 3 := by
        have cases : quarter = 0 ∨ quarter = 1 ∨ quarter = 2 ∨ quarter = 3 :=
          (by decide : ∀ value : Quadrant, value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3) quarter
        rcases cases with first | second | third | last <;> first | contradiction | exact last
      apply Path.Cover.cell
      apply Path.HalfPlane.realBound
      apply source_coordinate_upper quarter 3 actual false ⟨1 / 2, (imageInterval actual.2).upper, beforeStop.le⟩
        ⟨afterStart.le, le_rfl⟩ (1 / 2) (by decide)
      intro time inside
      have unit := imageInterval_unit actual.2 time ⟨afterStart.le.trans inside.1, inside.2⟩
      exact (second_exterior_bounds quarter actual time unit.1 unit.2).2 inside.1 |>.2.2.2 same

/-- The original outgoing ray is the chart pushforward of its retained native radial direction. -/
private theorem outgoing_ray_pushforward (quarter : Quadrant) (row : Row quarter) (time : Rational)
    {admitted : row.expressions.Admitted (((positionMaps quarter).1.get 0).eval (⟨time, 0⟩ : Point Rational))}
    (data : RationalMap.Differential row.expressions
      (((positionMaps quarter).1.get 0).eval (⟨time, 0⟩ : Point Rational)) admitted) :
    ((rays quarter).get 0).2.chartPoint time =
      transform data.jacobian (Quadrant.rotate quarter ⟨1, 0⟩) := by
  rcases row with ⟨map, original, expressions, pullback, density, _, frame, _⟩
  cases original
  have base := (position_maps quarter 0 time).2.2.1
  change ((positionMaps quarter).1.get 0).eval (⟨time, 0⟩ : Point Rational) =
    Sector.Triangle.parameterize quarter time 0 at base
  have velocity := (Sector.Triangle.toSector_boundary_velocities quarter expressions time).1
  rewrite [data.jacobian_eq, base, velocity]
  change (⟨((Line.segment (Sector.base quarter) (Sector.base quarter)).point time).re,
    ((Line.segment (Sector.base quarter) (Sector.base quarter)).point time).im⟩ : Point Rational) = _
  rewrite [Line.segment_point]
  apply Point.ext <;> dsimp only [Sector.base, Quadrant.axis] <;> ring1

/-- The original outgoing source image has a uniformly signed frame coordinate in every quadrant. -/
private theorem outgoing_position_bounds (quarter : Quadrant) (actual : Image quarter 0 false)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (quarter = 0 → 1 / 4 ≤ (actual.2.position 1 time).re) ∧
    (quarter = 1 → 1 / 4 ≤ (actual.2.position 1 time).im) ∧
    (quarter = 2 → (actual.2.position 1 time).re ≤ -(1 / 4)) ∧
    (quarter = 3 → (actual.2.position 1 time).im ≤ -(1 / 4)) := by
  let row := caches.2.get quarter
  let position := (positionMaps quarter).1.get 0
  let point := position.eval (⟨time, 0⟩ : Point Rational)
  have inside := native_inside quarter 0 time lower upper
  let mapData := RationalMap.Differential.ofPoint row.expressions point (row_admitted quarter row point inside)
  let targetAdmitted := Stereographic.metric_admitted mapData.image
  let targetData := Field.Differential.ofPoint metricPartials mapData.image targetAdmitted
  let sourceAdmitted := row.pullback.source_admitted mapData targetAdmitted
  let sourceData := Field.Differential.ofPoint (Field.Expressions.ofMetric row.pullback.source) point sourceAdmitted
  let frame := (density_on quarter row).frame sourceData inside
  have reading := source_native_position quarter row ((rays quarter).get 0).2 position
    (sourceAction quarter) _ (source_matrix quarter 0) actual.1 actual.2 time
    (ray_defined quarter 0 time) (position_maps quarter 0 time).1 inside mapData sourceData frame
    (Quadrant.rotate quarter ⟨1, 0⟩) (outgoing_ray_pushforward quarter row time mapData)
  rewrite [frame.first_axis_matrix] at reading
  have real := congrArg Pair.re reading
  have imaginary := congrArg Pair.im reading
  have firstLower := row_first_lower quarter row point inside mapData targetData sourceData
  have densityLower := row_density_lower quarter row point inside mapData targetData sourceData
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro same
    cases same
    dsimp only [Quadrant.rotate_zero, transform] at real
    change (actual.2.position 1 time).re = sourceData.form.matrix.a * 1 + sourceData.form.matrix.b * 0 at real
    rewrite [real]
    exact firstLower.trans_eq (by ring1)
  · intro same
    cases same
    dsimp only [Quadrant.rotate_one, transform] at imaginary
    change (actual.2.position 1 time).im = 0 * 0 +
      ((density_on 1 row).parameterMap sourceData inside).factor * 1 at imaginary
    rewrite [imaginary]
    exact ((show (1 / 4 : Rational) ≤ 1 / 2 by decide).trans densityLower).trans_eq (by ring1)
  · intro same
    cases same
    dsimp only [Quadrant.rotate_two, transform] at real
    change (actual.2.position 1 time).re = sourceData.form.matrix.a * (-1) + sourceData.form.matrix.b * 0 at real
    rewrite [real]
    have negative := Arithmetic.neg_le_neg_direct firstLower
    exact (by ring1 : sourceData.form.matrix.a * (-1) + sourceData.form.matrix.b * 0 =
      -sourceData.form.matrix.a).le.trans negative
  · intro same
    cases same
    dsimp only [Quadrant.rotate_three, transform] at imaginary
    change (actual.2.position 1 time).im = 0 * 0 +
      ((density_on 3 row).parameterMap sourceData inside).factor * (-1) at imaginary
    rewrite [imaginary]
    have negative := Arithmetic.neg_le_neg_direct
      ((show (1 / 4 : Rational) ≤ 1 / 2 by decide).trans densityLower)
    exact (by ring1 : 0 * 0 + ((density_on 3 row).parameterMap sourceData inside).factor * (-1) =
      -((density_on 3 row).parameterMap sourceData inside).factor).le.trans negative

/-- The original outgoing source image has a direct whole-edge coordinate cover. -/
private def outgoing_source_cover (quarter : Quadrant) (actual : Image quarter 0 false) :
    Path.Cover actual.2.edge (imageInterval actual.2) := by
  if same : quarter = 0 then
    cases same
    exact .cell (.realBound (source_coordinate_lower 0 0 actual false _ ⟨le_rfl, le_rfl⟩ (1 / 4) (by decide)
      (fun time inside => (outgoing_position_bounds 0 actual time
        (imageInterval_unit actual.2 time inside).1 (imageInterval_unit actual.2 time inside).2).1 rfl)))
  else if same : quarter = 1 then
    cases same
    exact .cell (.imaginaryBound (source_coordinate_lower 1 0 actual true _ ⟨le_rfl, le_rfl⟩ (1 / 4) (by decide)
      (fun time inside => (outgoing_position_bounds 1 actual time
        (imageInterval_unit actual.2 time inside).1 (imageInterval_unit actual.2 time inside).2).2.1 rfl)))
  else if same : quarter = 2 then
    cases same
    exact .cell (.realBound (source_coordinate_upper 2 0 actual false _ ⟨le_rfl, le_rfl⟩ (1 / 4) (by decide)
      (fun time inside => (outgoing_position_bounds 2 actual time
        (imageInterval_unit actual.2 time inside).1 (imageInterval_unit actual.2 time inside).2).2.2.1 rfl)))
  else
    have same : quarter = 3 := by
      have cases : quarter = 0 ∨ quarter = 1 ∨ quarter = 2 ∨ quarter = 3 :=
        (by decide : ∀ quarter : Quadrant, quarter = 0 ∨ quarter = 1 ∨ quarter = 2 ∨ quarter = 3) quarter
      rcases cases with first | second | third | last
      · contradiction
      · contradiction
      · contradiction
      · exact last
    cases same
    exact .cell (.imaginaryBound (source_coordinate_upper 3 0 actual true _ ⟨le_rfl, le_rfl⟩ (1 / 4) (by decide)
      (fun time inside => (outgoing_position_bounds 3 actual time
        (imageInterval_unit actual.2 time inside).1 (imageInterval_unit actual.2 time inside).2).2.2.2 rfl)))

/-- The original returning ray is the chart pushforward of its retained native radial direction. -/
private theorem returning_ray_pushforward (quarter : Quadrant) (row : Row quarter) (time : Rational)
    {admitted : row.expressions.Admitted (((positionMaps quarter).1.get 4).eval (⟨time, 0⟩ : Point Rational))}
    (data : RationalMap.Differential row.expressions
      (((positionMaps quarter).1.get 4).eval (⟨time, 0⟩ : Point Rational)) admitted) :
    ((rays quarter).get 4).2.chartPoint time =
      transform data.jacobian (Quadrant.rotate quarter ⟨0, -1⟩) := by
  rcases row with ⟨map, original, expressions, pullback, density, _, frame, _⟩
  cases original
  have base := (position_maps quarter 4 time).2.2.1
  change ((positionMaps quarter).1.get 4).eval (⟨time, 0⟩ : Point Rational) =
    Sector.Triangle.parameterize quarter 0 (1 - time) at base
  have velocity := (Sector.Triangle.toSector_boundary_velocities quarter expressions time).2.2
  rewrite [data.jacobian_eq, base, velocity]
  change (⟨((Line.segment (Sector.base (Radial.returningQuarter quarter))
    (Sector.base (Radial.returningQuarter quarter))).point time).re,
    ((Line.segment (Sector.base (Radial.returningQuarter quarter))
      (Sector.base (Radial.returningQuarter quarter))).point time).im⟩ : Point Rational) = _
  rewrite [Line.segment_point]
  have endpoint : (⟨(Sector.base (Radial.returningQuarter quarter)).re,
      (Sector.base (Radial.returningQuarter quarter)).im⟩ : Point Rational) =
      Quadrant.rotate quarter ⟨0, -1⟩ :=
    (by decide : ∀ quarter : Quadrant,
      (⟨(Sector.base (Radial.returningQuarter quarter)).re,
        (Sector.base (Radial.returningQuarter quarter)).im⟩ : Point Rational) =
        Quadrant.rotate quarter ⟨0, -1⟩) quarter
  apply (show (⟨_, _⟩ : Point Rational) =
      ⟨(Sector.base (Radial.returningQuarter quarter)).re,
        (Sector.base (Radial.returningQuarter quarter)).im⟩ by
    apply Point.ext <;> dsimp only <;> ring1).trans endpoint

/-- The original returning source image has a uniformly signed frame coordinate in every quadrant. -/
private theorem returning_position_bounds (quarter : Quadrant) (actual : Image quarter 4 false)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (quarter = 0 → (actual.2.position 1 time).im ≤ -(1 / 4)) ∧
    (quarter = 1 → 1 / 4 ≤ (actual.2.position 1 time).re) ∧
    (quarter = 2 → 1 / 4 ≤ (actual.2.position 1 time).im) ∧
    (quarter = 3 → (actual.2.position 1 time).re ≤ -(1 / 4)) := by
  let row := caches.2.get quarter
  let position := (positionMaps quarter).1.get 4
  let point := position.eval (⟨time, 0⟩ : Point Rational)
  have inside := native_inside quarter 4 time lower upper
  let mapData := RationalMap.Differential.ofPoint row.expressions point (row_admitted quarter row point inside)
  let targetAdmitted := Stereographic.metric_admitted mapData.image
  let targetData := Field.Differential.ofPoint metricPartials mapData.image targetAdmitted
  let sourceAdmitted := row.pullback.source_admitted mapData targetAdmitted
  let sourceData := Field.Differential.ofPoint (Field.Expressions.ofMetric row.pullback.source) point sourceAdmitted
  let frame := (density_on quarter row).frame sourceData inside
  have reading := source_native_position quarter row ((rays quarter).get 4).2 position
    (sourceAction quarter) _ (source_matrix quarter 4) actual.1 actual.2 time
    (ray_defined quarter 4 time) (position_maps quarter 4 time).1 inside mapData sourceData frame
    (Quadrant.rotate quarter ⟨0, -1⟩) (returning_ray_pushforward quarter row time mapData)
  rewrite [frame.first_axis_matrix] at reading
  have real := congrArg Pair.re reading
  have imaginary := congrArg Pair.im reading
  have firstLower := row_first_lower quarter row point inside mapData targetData sourceData
  have densityLower := row_density_lower quarter row point inside mapData targetData sourceData
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro same
    cases same
    dsimp only [Quadrant.rotate_zero, transform] at imaginary
    change (actual.2.position 1 time).im = 0 * 0 +
      ((density_on 0 row).parameterMap sourceData inside).factor * (-1) at imaginary
    rewrite [imaginary]
    have negative := Arithmetic.neg_le_neg_direct
      ((show (1 / 4 : Rational) ≤ 1 / 2 by decide).trans densityLower)
    exact (by ring1 : 0 * 0 + ((density_on 0 row).parameterMap sourceData inside).factor * (-1) =
      -((density_on 0 row).parameterMap sourceData inside).factor).le.trans negative
  · intro same
    cases same
    dsimp only [Quadrant.rotate_one, transform] at real
    change (actual.2.position 1 time).re = sourceData.form.matrix.a * 1 + sourceData.form.matrix.b * 0 at real
    rewrite [real]
    exact firstLower.trans_eq (by ring1)
  · intro same
    cases same
    dsimp only [Quadrant.rotate_two, transform] at imaginary
    change (actual.2.position 1 time).im = 0 * 0 +
      ((density_on 2 row).parameterMap sourceData inside).factor * 1 at imaginary
    rewrite [imaginary]
    exact ((show (1 / 4 : Rational) ≤ 1 / 2 by decide).trans densityLower).trans_eq (by ring1)
  · intro same
    cases same
    dsimp only [Quadrant.rotate_three, transform] at real
    change (actual.2.position 1 time).re = sourceData.form.matrix.a * (-1) + sourceData.form.matrix.b * 0 at real
    rewrite [real]
    have negative := Arithmetic.neg_le_neg_direct firstLower
    exact (by ring1 : sourceData.form.matrix.a * (-1) + sourceData.form.matrix.b * 0 =
      -sourceData.form.matrix.a).le.trans negative

/-- The original returning source image has a direct whole-edge coordinate cover. -/
private def returning_source_cover (quarter : Quadrant) (actual : Image quarter 4 false) :
    Path.Cover actual.2.edge (imageInterval actual.2) := by
  if same : quarter = 0 then
    cases same
    exact .cell (.imaginaryBound (source_coordinate_upper 0 4 actual true _ ⟨le_rfl, le_rfl⟩ (1 / 4) (by decide)
      (fun time inside => (returning_position_bounds 0 actual time
        (imageInterval_unit actual.2 time inside).1 (imageInterval_unit actual.2 time inside).2).1 rfl)))
  else if same : quarter = 1 then
    cases same
    exact .cell (.realBound (source_coordinate_lower 1 4 actual false _ ⟨le_rfl, le_rfl⟩ (1 / 4) (by decide)
      (fun time inside => (returning_position_bounds 1 actual time
        (imageInterval_unit actual.2 time inside).1 (imageInterval_unit actual.2 time inside).2).2.1 rfl)))
  else if same : quarter = 2 then
    cases same
    exact .cell (.imaginaryBound (source_coordinate_lower 2 4 actual true _ ⟨le_rfl, le_rfl⟩ (1 / 4) (by decide)
      (fun time inside => (returning_position_bounds 2 actual time
        (imageInterval_unit actual.2 time inside).1 (imageInterval_unit actual.2 time inside).2).2.2.1 rfl)))
  else
    have same : quarter = 3 := by
      have cases : quarter = 0 ∨ quarter = 1 ∨ quarter = 2 ∨ quarter = 3 :=
        (by decide : ∀ quarter : Quadrant, quarter = 0 ∨ quarter = 1 ∨ quarter = 2 ∨ quarter = 3) quarter
      rcases cases with first | second | third | last
      · contradiction
      · contradiction
      · contradiction
      · exact last
    cases same
    exact .cell (.realBound (source_coordinate_upper 3 4 actual false _ ⟨le_rfl, le_rfl⟩ (1 / 4) (by decide)
      (fun time inside => (returning_position_bounds 3 actual time
        (imageInterval_unit actual.2 time inside).1 (imageInterval_unit actual.2 time inside).2).2.2.2 rfl)))

/-- The original arc ray is the chart pushforward of the retained native chord direction. -/
private theorem arc_ray_pushforward (quarter : Quadrant) (row : Row quarter) (time : Rational)
    {admitted : row.expressions.Admitted (((positionMaps quarter).1.get 2).eval (⟨time, 0⟩ : Point Rational))}
    (data : RationalMap.Differential row.expressions
      (((positionMaps quarter).1.get 2).eval (⟨time, 0⟩ : Point Rational)) admitted) :
    ((rays quarter).get 2).2.chartPoint time =
      transform data.jacobian (Quadrant.rotate quarter ⟨-1, 1⟩) := by
  rcases row with ⟨map, original, expressions, pullback, density, _, frame, _⟩
  cases original
  have base := (position_maps quarter 2 time).2.2.1
  change ((positionMaps quarter).1.get 2).eval (⟨time, 0⟩ : Point Rational) =
    Sector.Triangle.parameterize quarter (1 - time) time at base
  have velocity := (Sector.Triangle.toSector_boundary_velocities quarter expressions time).2.1
  rewrite [data.jacobian_eq, base, velocity]
  change (⟨(((preparations.get quarter).differential.tangentCurve).point time).re,
    (((preparations.get quarter).differential.tangentCurve).point time).im⟩ : Point Rational) = _
  rewrite [(preparations.get quarter).differential.tangentCurve_point]
  exact Sector.Triangle.arc_velocity_readback boundaries quarter (preparations.get quarter) time

/-- The original arc source image has a uniformly signed imaginary frame coordinate. -/
private theorem arc_position_bounds (quarter : Quadrant) (actual : Image quarter 2 false)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (quarter = 0 → 1 / 4 ≤ (actual.2.position 1 time).im) ∧
    (quarter = 1 → (actual.2.position 1 time).im ≤ -(1 / 4)) ∧
    (quarter = 2 → (actual.2.position 1 time).im ≤ -(1 / 4)) ∧
    (quarter = 3 → 1 / 4 ≤ (actual.2.position 1 time).im) := by
  let row := caches.2.get quarter
  let position := (positionMaps quarter).1.get 2
  let point := position.eval (⟨time, 0⟩ : Point Rational)
  have inside := native_inside quarter 2 time lower upper
  let mapData := RationalMap.Differential.ofPoint row.expressions point (row_admitted quarter row point inside)
  let targetAdmitted := Stereographic.metric_admitted mapData.image
  let targetData := Field.Differential.ofPoint metricPartials mapData.image targetAdmitted
  let sourceAdmitted := row.pullback.source_admitted mapData targetAdmitted
  let sourceData := Field.Differential.ofPoint (Field.Expressions.ofMetric row.pullback.source) point sourceAdmitted
  let frame := (density_on quarter row).frame sourceData inside
  have reading := source_native_position quarter row ((rays quarter).get 2).2 position
    (sourceAction quarter) _ (source_matrix quarter 2) actual.1 actual.2 time
    (ray_defined quarter 2 time) (position_maps quarter 2 time).1 inside mapData sourceData frame
    (Quadrant.rotate quarter ⟨-1, 1⟩) (arc_ray_pushforward quarter row time mapData)
  rewrite [frame.first_axis_matrix] at reading
  have imaginary := congrArg Pair.im reading
  have densityLower := row_density_lower quarter row point inside mapData targetData sourceData
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro same
    cases same
    dsimp only [Quadrant.rotate_zero, transform] at imaginary
    change (actual.2.position 1 time).im = 0 * (-1) +
      ((density_on 0 row).parameterMap sourceData inside).factor * 1 at imaginary
    rewrite [imaginary]
    exact ((show (1 / 4 : Rational) ≤ 1 / 2 by decide).trans densityLower).trans_eq (by ring1)
  · intro same
    cases same
    dsimp only [Quadrant.rotate_one, transform] at imaginary
    change (actual.2.position 1 time).im = 0 * (-1) +
      ((density_on 1 row).parameterMap sourceData inside).factor * (-1) at imaginary
    rewrite [imaginary]
    have negative := Arithmetic.neg_le_neg_direct
      ((show (1 / 4 : Rational) ≤ 1 / 2 by decide).trans densityLower)
    exact (by ring1 : 0 * (-1) + ((density_on 1 row).parameterMap sourceData inside).factor * (-1) =
      -((density_on 1 row).parameterMap sourceData inside).factor).le.trans negative
  · intro same
    cases same
    dsimp only [Quadrant.rotate_two, transform] at imaginary
    change (actual.2.position 1 time).im = 0 * 1 +
      ((density_on 2 row).parameterMap sourceData inside).factor * (-1) at imaginary
    rewrite [imaginary]
    have negative := Arithmetic.neg_le_neg_direct
      ((show (1 / 4 : Rational) ≤ 1 / 2 by decide).trans densityLower)
    exact (by ring1 : 0 * 1 + ((density_on 2 row).parameterMap sourceData inside).factor * (-1) =
      -((density_on 2 row).parameterMap sourceData inside).factor).le.trans negative
  · intro same
    cases same
    dsimp only [Quadrant.rotate_three, transform] at imaginary
    change (actual.2.position 1 time).im = 0 * 1 +
      ((density_on 3 row).parameterMap sourceData inside).factor * 1 at imaginary
    rewrite [imaginary]
    exact ((show (1 / 4 : Rational) ≤ 1 / 2 by decide).trans densityLower).trans_eq (by ring1)

/-- The original arc source image has a direct whole-edge coordinate cover. -/
private def arc_source_cover (quarter : Quadrant) (actual : Image quarter 2 false) :
    Path.Cover actual.2.edge (imageInterval actual.2) := by
  if side : quarter = 0 ∨ quarter = 3 then
    apply Path.Cover.cell
    apply Path.HalfPlane.imaginaryBound
    apply source_coordinate_lower quarter 2 actual true _ ⟨le_rfl, le_rfl⟩ (1 / 4) (by decide)
    intro time inside
    have unit := imageInterval_unit actual.2 time inside
    have bounds := arc_position_bounds quarter actual time unit.1 unit.2
    rcases side with first | last
    · exact bounds.1 first
    · exact bounds.2.2.2 last
  else
    apply Path.Cover.cell
    apply Path.HalfPlane.imaginaryBound
    apply source_coordinate_upper quarter 2 actual true _ ⟨le_rfl, le_rfl⟩ (1 / 4) (by decide)
    intro time inside
    have unit := imageInterval_unit actual.2 time inside
    have bounds := arc_position_bounds quarter actual time unit.1 unit.2
    have cases : quarter = 0 ∨ quarter = 1 ∨ quarter = 2 ∨ quarter = 3 :=
      (by decide : ∀ quarter : Quadrant, quarter = 0 ∨ quarter = 1 ∨ quarter = 2 ∨ quarter = 3) quarter
    rcases cases with first | second | third | last
    · exact (side (Or.inl first)).elim
    · exact bounds.2.1 second
    · exact bounds.2.2.1 third
    · exact (side (Or.inr last)).elim

/-- The actual source denominator and inverse-isometry point floors construct the original clearance. -/
@[expose] public def sourceClearance (quarter : Quadrant) (index : Fin 6) (actual : Image quarter index false) :
    Certificate actual.2.edge.realPart actual.2.edge.imagPart (imageInterval actual.2) :=
  let denominator : Rational := (1 / 16 : Rational) ^ 2 * (1 / 16) ^ 2
  let point : Rational := (floors.get quarter).get index / 4
  let denominatorPositive : (0 : Rational) < denominator := Arithmetic.mul_pos_direct
    (Arithmetic.exact_rational_sq_pos (by decide : (1 / 16 : Rational) ≠ 0))
    (Arithmetic.exact_rational_sq_pos (by decide : (1 / 16 : Rational) ≠ 0))
  let pointPositive : (0 : Rational) < point := Fraction.Order.Field.div_pos_direct
    (floor_positive quarter index) (by decide)
  let defined : ∀ time, (imageInterval actual.2).Contains time → actual.1.horizontal.curve.denominatorAt time ≠ 0 := by
    intro time inside zero
    have unit := imageInterval_unit actual.2 time inside
    have bound := source_image_denominator quarter index actual.1 time unit.1 unit.2
    rewrite [zero, Canonical.normSq_zero] at bound
    exact denominatorPositive.2 bound
  let denominatorBound : ∀ time, (imageInterval actual.2).Contains time →
      denominator ≤ (actual.1.horizontal.curve.denominatorAt time).normSq := by
    intro time inside
    have unit := imageInterval_unit actual.2 time inside
    exact source_image_denominator quarter index actual.1 time unit.1 unit.2
  let pointBound : ∀ time, (imageInterval actual.2).Contains time →
      point ≤ (actual.1.horizontal.curve.point time).normSq := by
    intro time inside
    have unit := imageInterval_unit actual.2 time inside
    exact (congrArg (fun value : Rational => value / 4) (floor_original quarter index)).trans_le
      (source_image_point_lower quarter index actual.1 actual.2 time unit.1 unit.2)
  actual.2.clearance (imageInterval actual.2) denominator point denominatorPositive pointPositive
    defined denominatorBound pointBound

/-- The actual target denominator and density point floors construct the original clearance certificate. -/
private def targetClearance (quarter : Quadrant) (index : Fin 6) (actual : Image quarter index true) :
    Certificate actual.2.edge.realPart actual.2.edge.imagPart (imageInterval actual.2) :=
  let point : Rational := (floors.get quarter).get index
  let defined : ∀ time, (imageInterval actual.2).Contains time → actual.1.horizontal.curve.denominatorAt time ≠ 0 := by
    intro time _inside zero
    have bound := target_image_denominator quarter index actual.1 time
    rewrite [zero, Canonical.normSq_zero] at bound
    exact (by decide : ¬ (1 : Rational) ≤ 0) bound
  let denominatorBound : ∀ time, (imageInterval actual.2).Contains time →
      1 ≤ (actual.1.horizontal.curve.denominatorAt time).normSq := by
    intro time _inside
    exact target_image_denominator quarter index actual.1 time
  let pointBound : ∀ time, (imageInterval actual.2).Contains time →
      point ≤ (actual.1.horizontal.curve.point time).normSq := by
    intro time inside
    have unit := imageInterval_unit actual.2 time inside
    exact (floor_original quarter index).trans_le
      (target_image_point_lower quarter index actual.1 time unit.1 unit.2)
  actual.2.clearance (imageInterval actual.2) 1 point (by decide) (floor_positive quarter index)
    defined denominatorBound pointBound

/-- Adopt the whole source comparison before constructing a cover from its actual clearance. -/
public def prepareSourceComparison (quarter : Quadrant) (index : Fin 6) (actual : Image quarter index false)
    (cached : Option (Comparison actual.2.edge 1)) : Comparison actual.2.edge 1 :=
  match cached with
  | some retained => retained
  | none =>
    let clearance := sourceClearance quarter index actual
    let cover : Path.Cover actual.2.edge (imageInterval actual.2) := by
      if same : index = 0 then
        cases same
        exact outgoing_source_cover quarter actual
      else if same : index = 1 then
        cases same
        exact first_exterior_cover quarter actual
      else if same : index = 2 then
        cases same
        exact arc_source_cover quarter actual
      else if same : index = 3 then
        cases same
        exact second_exterior_cover quarter actual
      else if same : index = 4 then
        cases same
        exact returning_source_cover quarter actual
      else
        have same : index = 5 := by
          have cases : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5 :=
            (by decide : ∀ value : Fin 6, value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3 ∨ value = 4 ∨ value = 5) index
          rcases cases with first | second | third | fourth | fifth | last <;> first | contradiction | exact last
        cases same
        exact origin_exterior_cover quarter actual
    Comparison.ofCoordinateCover (by decide) (image_proper actual.2) cover clearance

/-- Source comparison adoption retains every actual count, cut, endpoint and carry unchanged. -/
private theorem prepareSourceComparison_saved (quarter : Quadrant) (index : Fin 6)
    (actual : Image quarter index false)
    (retained : Comparison actual.2.edge 1) :
    prepareSourceComparison quarter index actual (some retained) = retained := by
  rfl

/-- The outgoing source comparison consumes its directly proved original geometric cover. -/
private theorem prepareSourceComparison_outgoing (quarter : Quadrant) (actual : Image quarter 0 false) :
    prepareSourceComparison quarter 0 actual none =
      Comparison.ofCoordinateCover (by decide) (image_proper actual.2)
        (outgoing_source_cover quarter actual) (sourceClearance quarter 0 actual) := by rfl

/-- The first-axis exterior comparison consumes its two original geometric cells. -/
private theorem prepareSourceComparison_first (quarter : Quadrant) (actual : Image quarter 1 false) :
    prepareSourceComparison quarter 1 actual none =
      Comparison.ofCoordinateCover (by decide) (image_proper actual.2)
        (first_exterior_cover quarter actual) (sourceClearance quarter 1 actual) := by rfl

/-- The arc source comparison consumes its directly proved original geometric cover. -/
private theorem prepareSourceComparison_arc (quarter : Quadrant) (actual : Image quarter 2 false) :
    prepareSourceComparison quarter 2 actual none =
      Comparison.ofCoordinateCover (by decide) (image_proper actual.2)
        (arc_source_cover quarter actual) (sourceClearance quarter 2 actual) := by rfl

/-- The second-axis exterior comparison consumes its two original geometric cells. -/
private theorem prepareSourceComparison_second (quarter : Quadrant) (actual : Image quarter 3 false) :
    prepareSourceComparison quarter 3 actual none =
      Comparison.ofCoordinateCover (by decide) (image_proper actual.2)
        (second_exterior_cover quarter actual) (sourceClearance quarter 3 actual) := by rfl

/-- The returning source comparison consumes its directly proved original geometric cover. -/
private theorem prepareSourceComparison_returning (quarter : Quadrant) (actual : Image quarter 4 false) :
    prepareSourceComparison quarter 4 actual none =
      Comparison.ofCoordinateCover (by decide) (image_proper actual.2)
        (returning_source_cover quarter actual) (sourceClearance quarter 4 actual) := by rfl

/-- The origin exterior comparison consumes its two original geometric cells. -/
private theorem prepareSourceComparison_origin (quarter : Quadrant) (actual : Image quarter 5 false) :
    prepareSourceComparison quarter 5 actual none =
      Comparison.ofCoordinateCover (by decide) (image_proper actual.2)
        (origin_exterior_cover quarter actual) (sourceClearance quarter 5 actual) := by rfl

/-- Adopt the complete original target comparison before paying only its missing actual clearance and scan. -/
private def prepareTargetComparison (quarter : Quadrant) (index : Fin 6) (actual : Image quarter index true)
    (cached : Option (Comparison actual.2.edge 1)) : Comparison actual.2.edge 1 :=
  match cached with
  | some retained => retained
  | none => Comparison.scan actual.2.edge (by decide) (image_proper actual.2)
      (targetClearance quarter index actual)

/-- Target comparison adoption preserves its complete independent traversal and original endpoint choices. -/
private theorem prepareTargetComparison_saved (quarter : Quadrant) (index : Fin 6)
    (actual : Image quarter index true)
    (retained : Comparison actual.2.edge 1) :
    prepareTargetComparison quarter index actual (some retained) = retained := by
  rfl

/-- The absent target comparison is exactly the original scanner on the paid same-image clearance. -/
private theorem prepareTargetComparison_original (quarter : Quadrant) (index : Fin 6)
    (actual : Image quarter index true) :
    prepareTargetComparison quarter index actual none =
      Comparison.scan actual.2.edge (by decide) (image_proper actual.2) (targetClearance quarter index actual) := by rfl

open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition (Source)

/-- The actual first-column norm has a uniform floor from the same regional metric and target coefficient bounds. -/
public theorem column_norm_lower (quarter : Quadrant) (row : Row quarter) (point : Point Rational)
    (inside : Sector.Triangle.Contains quarter point) :
    1 / 16 ≤ (((row.expressions.first.get 0).get 0).eval (Point.environment point)) ^ 2 +
      (((row.expressions.first.get 0).get 1).eval (Point.environment point)) ^ 2 := by
  let mapData := RationalMap.Differential.ofPoint row.expressions point (row_admitted quarter row point inside)
  let targetAdmitted := Stereographic.metric_admitted mapData.image
  let targetData := Field.Differential.ofPoint metricPartials mapData.image targetAdmitted
  let sourceAdmitted := row.pullback.source_admitted mapData targetAdmitted
  let sourceData := Field.Differential.ofPoint (Field.Expressions.ofMetric row.pullback.source) point sourceAdmitted
  have firstLower := row_first_lower quarter row point inside mapData targetData sourceData
  have physical : Sector.Contains quarter mapData.image :=
    mapData.image_eq.symm ▸ row_image_inside quarter row point inside
  have disk : mapData.image.x * mapData.image.x + mapData.image.y * mapData.image.y ≤ 1 :=
    (Stereographic.radiusSquared_eval mapData.image).symm.trans_le physical.1
  have densityUpper := (Stereographic.density_bounds mapData.image disk).2
  have target := targetData.form_eq.trans (Field.Conformal.formAt Stereographic.density mapData.image)
  have metric : sourceData.form.matrix.a = Stereographic.density.eval (Point.environment mapData.image) *
      (mapData.jacobian.a ^ 2 + mapData.jacobian.c ^ 2) := by
    rewrite [row.pullback.source_cache mapData targetData sourceData, target]
    dsimp only [Gram.pullback, Gram.ofCoefficients, Gram.ofMatrix, Matrix.mul, Matrix.transpose]
    ring1
  have normNonnegative : 0 ≤ mapData.jacobian.a ^ 2 + mapData.jacobian.c ^ 2 :=
    (show (0 : Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _) (Arithmetic.sq_nonneg_direct _))
  have upper := Arithmetic.mul_le_mul_of_nonneg_right_direct densityUpper normNonnegative
  have paid := (firstLower.trans_eq metric).trans upper
  have lower : 1 / 16 ≤ mapData.jacobian.a ^ 2 + mapData.jacobian.c ^ 2 := by
    apply Arithmetic.le_of_mul_le_mul_right_direct (c := 4) _ (by decide)
    exact (by decide : (1 / 16 : Rational) * 4 = 1 / 4).trans_le (paid.trans_eq (by ring1))
  have first := congrArg Matrix.a mapData.jacobian_eq
  have last := congrArg Matrix.c mapData.jacobian_eq
  rewrite [row.expressions.jacobian_eq] at first last
  exact lower.trans_eq (by rewrite [first, last]; rfl)

/-- The same retained first-column quotient denominators have unit floors before any phase clearing is built. -/
private theorem column_denominator_lower (quarter : Quadrant) (row : Row quarter) (point : Point Rational)
    (axis : Fin 2) : 1 ≤ ((row.expressions.first.get 0).get axis).denominator.eval (Point.environment point) := by
  rcases row with ⟨map, original, expressions, pullback, density, _, frame, _⟩
  cases original
  rewrite [expressions.first_eq]
  exact Purelib.RationalFunctions.Multivariate.RationalFunction.derivative_denominator_one_le _ _ _
    (phi_coordinate_denominator quarter point axis)

/-- One supplied original first-column Source reads its own defined original map coefficients. -/
public theorem column_source_defined (quarter : Quadrant) (row : Row quarter)
    (source : Source (fun axis => (row.expressions.first.get 0).get axis)) (point : Point Rational) :
    source.Defined (Point.environment point) := by
  have defined : row.map.Defined point := by
    rewrite [row.map_eq]
    exact Sector.Triangle.toSector_defined quarter point
  exact ⟨row.expressions.first_defined point defined 0 0, row.expressions.first_defined point defined 0 1⟩

/-- The actual shared phase denominator is a product of the two retained unit-floor quotient denominators. -/
public theorem column_source_denominator (quarter : Quadrant) (row : Row quarter)
    (source : Source (fun axis => (row.expressions.first.get 0).get axis)) (point : Point Rational) :
    1 ≤ source.denominator.eval (Point.environment point) := by
  rewrite [source.denominator_eq, Sparse.eval_mul]
  have first := column_denominator_lower quarter row point 0
  have last := column_denominator_lower quarter row point 1
  exact (show (1 : Rational) = 1 * 1 by ring1).trans_le
    (Arithmetic.mul_le_mul_direct first last (by decide) ((by decide : (0 : Rational) ≤ 1).trans first))

/-- The same retained square clearing has a genuine uniform polynomial-pair floor on its reference triangle. -/
public theorem column_polynomial_lower (quarter : Quadrant) (row : Row quarter)
    (source : Source (fun axis => (row.expressions.first.get 0).get axis))
    (columns : VectorData (Sparse Rational 2) 2) (original : columns = source.squareCoordinates)
    (point : Point Rational) (inside : Sector.Triangle.Contains quarter point) :
    1 / 16 ≤ (columns.get 0).eval (Point.environment point) ^ 2 +
      (columns.get 1).eval (Point.environment point) ^ 2 := by
  have denominator := column_source_denominator quarter row source point
  have square := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) denominator 2
  have squareLower : 1 ≤ source.denominator.eval (Point.environment point) ^ 2 :=
    (by decide : (1 : Rational) = 1 ^ 2).trans_le square
  have actual := source.squareCoordinates_normSq_lower (Point.environment point)
    (column_source_defined quarter row source point) 1 (1 / 16) (by decide) (by decide) squareLower
    (column_norm_lower quarter row point inside)
  rewrite [original]
  exact (by decide : (1 / 16 : Rational) = 1 ^ 2 * (1 / 16)).trans_le actual

/-- The first coordinate of the retained square clearing has a unit floor on the original triangle. -/
private theorem column_real_lower (quarter : Quadrant) (row : Row quarter)
    (source : Source (fun axis => (row.expressions.first.get 0).get axis))
    (columns : VectorData (Sparse Rational 2) 2) (original : columns = source.squareCoordinates)
    (point : Point Rational) (inside : Sector.Triangle.Contains quarter point) :
    1 ≤ (columns.get 0).eval (Point.environment point) := by
  have denominator := column_source_denominator quarter row source point
  have square := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) denominator 2
  have squareLower : 1 ≤ source.denominator.eval (Point.environment point) ^ 2 :=
    (by decide : (1 : Rational) = 1 ^ 2).trans_le square
  have firstLower : 1 ≤ ((row.expressions.first.get 0).get 0).eval (Point.environment point) := by
    rcases row with ⟨map, map_eq, expressions, pullback, density, _, frame, _⟩
    cases map_eq
    have bound := Sector.Triangle.toSector_firstColumn_one_le quarter expressions point inside
    rewrite [expressions.jacobian_eq] at bound
    exact bound
  have product := Arithmetic.mul_le_mul_direct squareLower firstLower (by decide)
    ((by decide : (0 : Rational) ≤ 1).trans squareLower)
  rewrite [original]
  exact (show (1 : Rational) = 1 * 1 by ring1).trans_le
    (product.trans_eq (source.squareCoordinates_zero _ (column_source_defined quarter row source point)).symm)

open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path (CoordinateBound)
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Topology.Surface.Triangulation (Corner)

/-- Read only the original retained reference mesh vertices in the canonical polynomial-edge coordinates. -/
@[expose] public def phaseVertex (quarter : Quadrant) (position : Fin 3) : Canonical :=
  let point := (Reference.inputs (Cells.primaryFace quarter)).points position
  ⟨point.x, point.y⟩

/-- The actual reference vertex lookups are retained once before any phase edge or scanner is produced. -/
@[expose] public def phaseVertices := DependentVector.ofFn fun quarter : Quadrant => vectorOfFn (phaseVertex quarter)

/-- The three original reference vertices are the actual affine parameter vertices of the same quadrant. -/
public theorem phase_vertices (quarter : Quadrant) :
    (phaseVertices.get quarter).get 0 = Sector.Triangle.parameterPair quarter 0 0 ∧
      (phaseVertices.get quarter).get 1 = Sector.Triangle.parameterPair quarter 1 0 ∧
      (phaseVertices.get quarter).get 2 = Sector.Triangle.parameterPair quarter 0 1 := by
  have lookup (position : Fin 3) : (phaseVertices.get quarter).get position = phaseVertex quarter position :=
    (congrArg (fun values : VectorData Canonical 3 => values.get position)
      (DependentVector.ofFn_get (fun selected : Quadrant => vectorOfFn (phaseVertex selected)) quarter)).trans
      (vectorOfFn_apply _ position)
  have original (position : Fin 3) : phaseVertex quarter position =
      (⟨(Cells.cornerPoint ⟨Cells.primaryFace quarter, position⟩).x,
        (Cells.cornerPoint ⟨Cells.primaryFace quarter, position⟩).y⟩ : Canonical) :=
    congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Canonical))
      (boundary_native_point (Cells.primaryFace quarter) position)
  constructor
  · rewrite [lookup, original]
    exact (by decide : ∀ quarter : Quadrant,
      Sector.Triangle.parameterPair quarter 0 0 = (⟨0, 0⟩ : Canonical)) quarter |>.symm
  constructor
  · rewrite [lookup, original]
    change Sector.base (Cells.quadrant (Cells.primaryFace quarter)) = Sector.Triangle.parameterPair quarter 1 0
    rewrite [Cells.quadrant_primary]
    exact (by decide : ∀ quarter : Quadrant,
      Sector.Triangle.parameterPair quarter 1 0 = Sector.base quarter) quarter |>.symm
  · rewrite [lookup, original]
    change Sector.base (Quadrant.next (Cells.quadrant (Cells.primaryFace quarter))) =
      Sector.Triangle.parameterPair quarter 0 1
    rewrite [Cells.quadrant_primary]
    exact (by decide : ∀ quarter : Quadrant,
      Sector.Triangle.parameterPair quarter 0 1 = Sector.base (Quadrant.next quarter)) quarter |>.symm

/-- The actual three reference-edge interiors remain in their original native triangle. -/
public theorem phase_segment_inside (quarter : Quadrant) (side : Fin 3) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    Sector.Triangle.Contains quarter
      (⟨(Affine.line ((phaseVertices.get quarter).get side)
          (((phaseVertices.get quarter).get (Corner.nextPosition side)) -
            ((phaseVertices.get quarter).get side)) time).re,
        (Affine.line ((phaseVertices.get quarter).get side)
          (((phaseVertices.get quarter).get (Corner.nextPosition side)) -
            ((phaseVertices.get quarter).get side)) time).im⟩ : Point Rational) := by
  have vertices := phase_vertices quarter
  have cases : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
  rcases cases side with rfl | rfl | rfl
  · change Sector.Triangle.Contains quarter
      (⟨(Affine.line ((phaseVertices.get quarter).get 0)
          (((phaseVertices.get quarter).get 1) - ((phaseVertices.get quarter).get 0)) time).re,
        (Affine.line ((phaseVertices.get quarter).get 0)
          (((phaseVertices.get quarter).get 1) - ((phaseVertices.get quarter).get 0)) time).im⟩ : Point Rational)
    rewrite [vertices.1, vertices.2.1, Sector.Triangle.reference_line]
    have first : (0 : Rational) + time * (1 - 0) = time := by ring1
    have last : (0 : Rational) + time * (0 - 0) = 0 := by ring1
    rewrite [first, last]
    have admitted := native_inside quarter 0 time lower upper
    rewrite [(position_maps quarter 0 time).2.2.1] at admitted
    exact admitted
  · change Sector.Triangle.Contains quarter
      (⟨(Affine.line ((phaseVertices.get quarter).get 1)
          (((phaseVertices.get quarter).get 2) - ((phaseVertices.get quarter).get 1)) time).re,
        (Affine.line ((phaseVertices.get quarter).get 1)
          (((phaseVertices.get quarter).get 2) - ((phaseVertices.get quarter).get 1)) time).im⟩ : Point Rational)
    rewrite [vertices.2.1, vertices.2.2, Sector.Triangle.reference_line]
    have first : (1 : Rational) + time * (0 - 1) = 1 - time := by ring1
    have last : (0 : Rational) + time * (1 - 0) = time := by ring1
    rewrite [first, last]
    have admitted := native_inside quarter 2 time lower upper
    rewrite [(position_maps quarter 2 time).2.2.1] at admitted
    exact admitted
  · change Sector.Triangle.Contains quarter
      (⟨(Affine.line ((phaseVertices.get quarter).get 2)
          (((phaseVertices.get quarter).get 0) - ((phaseVertices.get quarter).get 2)) time).re,
        (Affine.line ((phaseVertices.get quarter).get 2)
          (((phaseVertices.get quarter).get 0) - ((phaseVertices.get quarter).get 2)) time).im⟩ : Point Rational)
    rewrite [vertices.2.2, vertices.1, Sector.Triangle.reference_line]
    have first : (0 : Rational) + time * (0 - 0) = 0 := by ring1
    have last : (1 : Rational) + time * (0 - 1) = 1 - time := by ring1
    rewrite [first, last]
    have admitted := native_inside quarter 4 time lower upper
    rewrite [(position_maps quarter 4 time).2.2.1] at admitted
    exact admitted

/-- Materialize the same three original Grid restrictions of the supplied retained polynomial clearing. -/
public def phaseEdges (quarter : Quadrant) (columns : VectorData (Sparse Rational 2) 2) :
    VectorData PolynomialEdge 3 :=
  let vertices := phaseVertices.get quarter
  vectorOfFn fun side => Grid.segment (columns.get 0) (columns.get 1)
    (vertices.get side) (vertices.get (Corner.nextPosition side))

/-- Each retained phase-edge lookup has its original Grid constructor and actual reference endpoint occurrences. -/
public theorem phase_edge (quarter : Quadrant) (columns : VectorData (Sparse Rational 2) 2)
    (edges : { value : VectorData PolynomialEdge 3 // value = phaseEdges quarter columns }) (side : Fin 3) :
    edges.val.get side = Grid.segment (columns.get 0) (columns.get 1)
      ((phaseVertices.get quarter).get side) ((phaseVertices.get quarter).get (Corner.nextPosition side)) := by
  rewrite [edges.property]
  dsimp only [phaseEdges]
  exact vectorOfFn_apply _ side

/-- Each actual phase restriction retains its original proper unit interval. -/
public theorem phase_proper (quarter : Quadrant) (columns : VectorData (Sparse Rational 2) 2)
    (edges : { value : VectorData PolynomialEdge 3 // value = phaseEdges quarter columns }) (side : Fin 3) :
    (edges.val.get side).start < (edges.val.get side).stop := by
  rewrite [phase_edge, (Grid.segment_unit _ _ _ _).1, (Grid.segment_unit _ _ _ _).2]
  decide

/-- The same retained first bank and square clearing give actual clearance on each original reference edge. -/
@[expose] public def phaseClearance (quarter : Quadrant)
    (source : Source (fun axis => ((caches.2.get quarter).expressions.first.get 0).get axis))
    (columns : { value : VectorData (Sparse Rational 2) 2 // value = source.squareCoordinates })
    (edges : { value : VectorData PolynomialEdge 3 // value = phaseEdges quarter columns.val }) (side : Fin 3) :
    Certificate (edges.val.get side).realPart (edges.val.get side).imagPart
      ⟨(edges.val.get side).start, (edges.val.get side).stop, (phase_proper quarter columns.val edges side).le⟩ where
  bound := 1 / 16
  positive := by decide
  lower := by
    intro time inside
    have first := congrArg PolynomialEdge.start (phase_edge quarter columns.val edges side)
    have last := congrArg PolynomialEdge.stop (phase_edge quarter columns.val edges side)
    have lower : 0 ≤ time :=
      ((first.trans (Grid.segment_unit _ _ _ _).1).symm.le).trans inside.1
    have upper : time ≤ 1 := inside.2.trans (last.trans (Grid.segment_unit _ _ _ _).2).le
    let start := (phaseVertices.get quarter).get side
    let finish := (phaseVertices.get quarter).get (Corner.nextPosition side)
    let point := Affine.line start (finish - start) time
    have floor := column_polynomial_lower quarter (caches.2.get quarter) source columns.val columns.property
      (⟨point.re, point.im⟩ : Point Rational) (phase_segment_inside quarter side time lower upper)
    have value := Grid.segment_value (columns.val.get 0) (columns.val.get 1) start finish time
    have real := congrArg (fun pair => pair.re) value
    have imaginary := congrArg (fun pair => pair.im) value
    change (Grid.segment (columns.val.get 0) (columns.val.get 1) start finish).realPart.eval time =
      (columns.val.get 0).eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) at real
    change (Grid.segment (columns.val.get 0) (columns.val.get 1) start finish).imagPart.eval time =
      (columns.val.get 1).eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) at imaginary
    rewrite [phase_edge]
    exact floor.trans_eq (by rewrite [← real, ← imaginary]; rfl)

/-- The original phase edge has a unit real-coordinate floor throughout its interval. -/
private def phaseRealBound (quarter : Quadrant)
    (source : Source (fun axis => ((caches.2.get quarter).expressions.first.get 0).get axis))
    (columns : { value : VectorData (Sparse Rational 2) 2 // value = source.squareCoordinates })
    (edges : { value : VectorData PolynomialEdge 3 // value = phaseEdges quarter columns.val }) (side : Fin 3) :
    CoordinateBound (edges.val.get side)
      ⟨(edges.val.get side).start, (edges.val.get side).stop, (phase_proper quarter columns.val edges side).le⟩ false :=
  .lower 1 (by decide) (by
    intro time inside
    have first := congrArg PolynomialEdge.start (phase_edge quarter columns.val edges side)
    have last := congrArg PolynomialEdge.stop (phase_edge quarter columns.val edges side)
    have lower : 0 ≤ time :=
      ((first.trans (Grid.segment_unit _ _ _ _).1).symm.le).trans inside.1
    have upper : time ≤ 1 := inside.2.trans (last.trans (Grid.segment_unit _ _ _ _).2).le
    let start := (phaseVertices.get quarter).get side
    let finish := (phaseVertices.get quarter).get (Corner.nextPosition side)
    let point := Affine.line start (finish - start) time
    have floor := column_real_lower quarter (caches.2.get quarter) source columns.val columns.property
      (⟨point.re, point.im⟩ : Point Rational) (phase_segment_inside quarter side time lower upper)
    have value := Grid.segment_value (columns.val.get 0) (columns.val.get 1) start finish time
    have real := congrArg (fun pair => pair.re) value
    change (Grid.segment (columns.val.get 0) (columns.val.get 1) start finish).realPart.eval time =
      (columns.val.get 0).eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) at real
    change 1 ≤ (edges.val.get side).realPart.eval time
    rewrite [phase_edge]
    exact floor.trans_eq real.symm)

set_option genInjectivity false in
/-- One actual phase row retains the original Source, clearing, reference edges and three independent comparisons. -/
public structure PhaseRow (quarter : Quadrant) where
  /-- The cleared coordinate source for the first Jacobian column of the quadrant chart. -/
  source : Source (fun axis => ((caches.2.get quarter).expressions.first.get 0).get axis)
  /-- The squared polynomial column coordinates of the retained source. -/
  columns : { value : VectorData (Sparse Rational 2) 2 // value = source.squareCoordinates }
  /-- The three boundary polynomial phase edges built from the retained column coordinates. -/
  edges : { value : VectorData PolynomialEdge 3 // value = phaseEdges quarter columns.val }
  /-- The three independent winding comparisons along the retained phase edges. -/
  scans : DependentVector (fun side : Fin 3 => Comparison (edges.val.get side) 1)

/-- Adopt a whole raw phase row before constructing only the absent Source, clearing, edges and scans once. -/
public def preparePhaseRow (quarter : Quadrant) (cached : Option (PhaseRow quarter)) : PhaseRow quarter :=
  match cached with
  | some retained => retained
  | none =>
    let source := Source.ofCoordinates (fun axis => ((caches.2.get quarter).expressions.first.get 0).get axis)
    let columns := source.squareCoordinates
    let edges := phaseEdges quarter columns
    let scans := DependentVector.ofFn fun side =>
      Comparison.ofCoordinateCover (by decide) (phase_proper quarter columns ⟨edges, rfl⟩ side)
        (.cell (.realBound (phaseRealBound quarter source ⟨columns, rfl⟩ ⟨edges, rfl⟩ side)))
        (phaseClearance quarter source ⟨columns, rfl⟩ ⟨edges, rfl⟩ side)
    ⟨source, ⟨columns, rfl⟩, ⟨edges, rfl⟩, scans⟩

/-- Whole-row adoption retains every original polynomial table, scan resolution and computed endpoint/cut reading. -/
private theorem preparePhaseRow_saved (quarter : Quadrant) (retained : PhaseRow quarter) :
    preparePhaseRow quarter (some retained) = retained := by rfl

/-- The missing row uses the original clearing and a geometric cover on the same retained first-bank coordinates. -/
private theorem preparePhaseRow_original (quarter : Quadrant) : preparePhaseRow quarter none =
    let source := Source.ofCoordinates (fun axis => ((caches.2.get quarter).expressions.first.get 0).get axis)
    let columns := source.squareCoordinates
    let edges := phaseEdges quarter columns
    let scans := DependentVector.ofFn fun side =>
      Comparison.ofCoordinateCover (by decide) (phase_proper quarter columns ⟨edges, rfl⟩ side)
        (.cell (.realBound (phaseRealBound quarter source ⟨columns, rfl⟩ ⟨edges, rfl⟩ side)))
        (phaseClearance quarter source ⟨columns, rfl⟩ ⟨edges, rfl⟩ side)
    (⟨source, ⟨columns, rfl⟩, ⟨edges, rfl⟩, scans⟩ : PhaseRow quarter) := by rfl

/-- Retain the four actual raw phase rows once for both geometric and source-programme consumers. -/
@[expose] public def phaseRows := DependentVector.ofFn fun quarter : Quadrant => preparePhaseRow quarter none

/-- Every later quadrant lookup reads the same one complete retained phase construction. -/
private theorem phaseRows_original (quarter : Quadrant) : phaseRows.get quarter = preparePhaseRow quarter none :=
  DependentVector.ofFn_get _ quarter

/-- Actual reference vertex/edge transports attach the three original scans to the independent phi phase theorem. -/
private theorem phase_readings (quarter : Quadrant) (row : Row quarter)
    (source : Source (fun axis => (row.expressions.first.get 0).get axis))
    (columns : { value : VectorData (Sparse Rational 2) 2 // value = source.squareCoordinates })
    (edges : { value : VectorData PolynomialEdge 3 // value = phaseEdges quarter columns.val })
    (scans : DependentVector (fun side : Fin 3 => Comparison (edges.val.get side) 1)) :
    let first := scans.get 0
    let middle := scans.get 1
    let last := scans.get 2
    first.traversal.crossings + middle.traversal.crossings + last.traversal.crossings = 0 ∧
      Lifted.compose first.traversal.turn (Lifted.compose middle.traversal.turn last.traversal.turn) =
        Lifted.zero (by decide) ∧
      (Lifted.compose first.traversal.turn (Lifted.compose middle.traversal.turn last.traversal.turn)).winding = 0 ∧
      (edges.val.get 0).doubledWinding + (edges.val.get 1).doubledWinding +
        (edges.val.get 2).doubledWinding = 0 := by
  intro first middle last
  have vertices := phase_vertices quarter
  have firstEdge : edges.val.get 0 = Grid.segment (columns.val.get 0) (columns.val.get 1)
      (Sector.Triangle.parameterPair quarter 0 0) (Sector.Triangle.parameterPair quarter 1 0) := by
    have original := phase_edge quarter columns.val edges 0
    change edges.val.get 0 = Grid.segment _ _ ((phaseVertices.get quarter).get 0)
      ((phaseVertices.get quarter).get 1) at original
    rewrite [vertices.1, vertices.2.1] at original
    exact original
  have middleEdge : edges.val.get 1 = Grid.segment (columns.val.get 0) (columns.val.get 1)
      (Sector.Triangle.parameterPair quarter 1 0) (Sector.Triangle.parameterPair quarter 0 1) := by
    have original := phase_edge quarter columns.val edges 1
    change edges.val.get 1 = Grid.segment _ _ ((phaseVertices.get quarter).get 1)
      ((phaseVertices.get quarter).get 2) at original
    rewrite [vertices.2.1, vertices.2.2] at original
    exact original
  have lastEdge : edges.val.get 2 = Grid.segment (columns.val.get 0) (columns.val.get 1)
      (Sector.Triangle.parameterPair quarter 0 1) (Sector.Triangle.parameterPair quarter 0 0) := by
    have original := phase_edge quarter columns.val edges 2
    change edges.val.get 2 = Grid.segment _ _ ((phaseVertices.get quarter).get 2)
      ((phaseVertices.get quarter).get 0) at original
    rewrite [vertices.2.2, vertices.1] at original
    exact original
  rcases row with ⟨map, original, expressions, pullback, density, _, frame, _⟩
  cases original
  have actual := Sector.Triangle.firstColumn_readings quarter expressions source columns.val columns.property
    (first.cast firstEdge) (middle.cast middleEdge) (last.cast lastEdge)
  have count := actual.1
  rewrite [Comparison.cast_crossings, Comparison.cast_crossings, Comparison.cast_crossings] at count
  have turn := actual.2.1
  rewrite [Comparison.cast_turn, Comparison.cast_turn, Comparison.cast_turn] at turn
  have winding := actual.2.2.1
  rewrite [Comparison.cast_turn, Comparison.cast_turn, Comparison.cast_turn] at winding
  have raw := congrArg₂ (fun first last : Int => first + last)
    (congrArg₂ (fun first last : Int => first + last)
      (congrArg PolynomialEdge.doubledWinding firstEdge) (congrArg PolynomialEdge.doubledWinding middleEdge))
    (congrArg PolynomialEdge.doubledWinding lastEdge)
  exact ⟨count, turn, winding, raw.trans actual.2.2.2⟩

/-- The shared raw phase family has zero complete phase while preserving every individual cut and endpoint. -/
private theorem phaseRows_readings (quarter : Quadrant) :
    let actual := phaseRows.get quarter
    let first := actual.scans.get 0
    let middle := actual.scans.get 1
    let last := actual.scans.get 2
    first.traversal.crossings + middle.traversal.crossings + last.traversal.crossings = 0 ∧
      Lifted.compose first.traversal.turn (Lifted.compose middle.traversal.turn last.traversal.turn) =
        Lifted.zero (by decide) ∧
      (Lifted.compose first.traversal.turn (Lifted.compose middle.traversal.turn last.traversal.turn)).winding = 0 ∧
      (actual.edges.val.get 0).doubledWinding + (actual.edges.val.get 1).doubledWinding +
        (actual.edges.val.get 2).doubledWinding = 0 := by
  intro actual first middle last
  exact phase_readings quarter (caches.2.get quarter) actual.source actual.columns actual.edges actual.scans

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Field Connection)
open Purelib.Geometry.Plane.Metric.Connection
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve (Differential)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Examples.Geometry.Sphere.Reference.Seams.RadialStrips.Chords.Pairs

/-- The native compact metric's partial and connection banks use the same retained field. -/
@[expose] public def SourceExpressions (quarter : Quadrant) (_row : Row quarter) : Type :=
  (partials : Field.Expressions (compactMetrics.get quarter)) ×
    Connection.Expressions (compactMetrics.get quarter) partials

/-- The original pullback banks remain available for proofs comparing the two source fields. -/
public abbrev OriginalSourceExpressions (quarter : Quadrant) (row : Row quarter) : Type :=
  (partials : Field.Expressions row.pullback.source) × Connection.Expressions row.pullback.source partials

/-- Adopt the complete source banks before computing only missing partials and their original connection.

The compact source metric is retained in `compactMetrics`. The original row,
target metric bank and source programme remain separate owners.
-/
public def prepareSourceExpressions (quarter : Quadrant) (row : Row quarter)
    (cached : Option (SourceExpressions quarter row)) : SourceExpressions quarter row :=
  match cached with
  | some retained => retained
  | none =>
    let partials := Field.Expressions.ofMetric (compactMetrics.get quarter)
    let connection := Connection.Expressions.ofPartials partials
    ⟨partials, connection⟩

/-- A supplied complete source expression tuple is returned unchanged. -/
private theorem prepareSourceExpressions_saved (quarter : Quadrant) (row : Row quarter)
    (retained : SourceExpressions quarter row) :
    prepareSourceExpressions quarter row (some retained) = retained := by rfl

/-- The missing source banks use the retained compact metric and connection factories exactly once. -/
private theorem prepareSourceExpressions_original (quarter : Quadrant) (row : Row quarter) :
    prepareSourceExpressions quarter row none =
      let partials := Field.Expressions.ofMetric (compactMetrics.get quarter)
      let connection := Connection.Expressions.ofPartials partials
      (⟨partials, connection⟩ : SourceExpressions quarter row) := by rfl

set_option genInjectivity false in
/-- Retained source-expression computations indexed by their original quadrants. -/
public structure SourceExpressionBank where
  /-- Each delayed row constructs and retains its original dependent expression tuple. -/
  rows : DependentVector (fun quarter => Thunk (SourceExpressions quarter (caches.2.get quarter)))

constructive_injectivity SourceExpressionBank

namespace SourceExpressionBank

/-- Force the selected original quadrant row, retaining the result for later readings. -/
@[expose] public def get (bank : SourceExpressionBank) (quarter : Quadrant) :
    SourceExpressions quarter (caches.2.get quarter) := (bank.rows.get quarter).get

end SourceExpressionBank

/-- Retain the four source-expression computations without evaluating unrequested quadrants. -/
@[expose] public def sourceExpressions : SourceExpressionBank :=
  ⟨.ofFn fun quarter => Thunk.mk fun _ => prepareSourceExpressions quarter (caches.2.get quarter) none⟩

/-- Each source row reads its same once-retained expression construction. -/
private theorem sourceExpressions_original (quarter : Quadrant) :
    sourceExpressions.get quarter = prepareSourceExpressions quarter (caches.2.get quarter) none := by
  change ((DependentVector.ofFn fun quarter => Thunk.mk fun _ =>
    prepareSourceExpressions quarter (caches.2.get quarter) none).get quarter).get = _
  rewrite [DependentVector.ofFn_get]
  rfl

/-- Three acceleration caches retain the original native positional differentials as their parents. -/
@[expose]
public def NativeAccelerations (quarter : Quadrant) (views : Positions quarter) : Type :=
  Differential views.1.differential.tangentCurve × Differential views.2.1.differential.tangentCurve ×
    Differential views.2.2.differential.tangentCurve

/-- Adopt the whole native acceleration tuple before differentiating any genuinely missing velocity curve. -/
public def prepareNativeAccelerations (quarter : Quadrant) (views : Positions quarter)
    (cached : Option (NativeAccelerations quarter views)) : NativeAccelerations quarter views :=
  match cached with
  | some retained => retained
  | none => ⟨Differential.ofCurve views.1.differential.tangentCurve,
      Differential.ofCurve views.2.1.differential.tangentCurve,
      Differential.ofCurve views.2.2.differential.tangentCurve⟩

/-- The supplied complete native acceleration bank is adopted without another formal derivative. -/
private theorem prepareNativeAccelerations_saved (quarter : Quadrant) (views : Positions quarter)
    (retained : NativeAccelerations quarter views) :
    prepareNativeAccelerations quarter views (some retained) = retained := by rfl

/-- The absent acceleration tuple is the three original differential factories on their genuine velocity parents. -/
private theorem prepareNativeAccelerations_original (quarter : Quadrant) (views : Positions quarter) :
    prepareNativeAccelerations quarter views none =
      (⟨Differential.ofCurve views.1.differential.tangentCurve,
        Differential.ofCurve views.2.1.differential.tangentCurve,
        Differential.ofCurve views.2.2.differential.tangentCurve⟩ : NativeAccelerations quarter views) := by rfl

/-- Retain each native side's missing acceleration once before any intrinsic coefficient or programme lookup. -/
@[expose] public def nativeAccelerations :
    DependentVector (fun quarter => NativeAccelerations quarter (positions.get quarter)) :=
  .ofFn fun quarter => prepareNativeAccelerations quarter (positions.get quarter) none

/-- Each original positional row owns its same once-retained native acceleration tuple. -/
private theorem nativeAccelerations_original (quarter : Quadrant) :
    nativeAccelerations.get quarter = prepareNativeAccelerations quarter (positions.get quarter) none :=
  DependentVector.ofFn_get _ _

/-- Adopt the old spherical arc acceleration through its exact original tangent-curve equation. -/
@[expose] public def targetAcceleration (quarter : Quadrant) :
    Differential (preparations.get quarter).differential.tangentCurve :=
  (Ordinary.differentials.get quarter).cast (Ordinary.curves_original quarter)

/-- The target acceleration adoption keeps the entire original differential tuple. -/
private theorem targetAcceleration_original (quarter : Quadrant) :
    HEq (targetAcceleration quarter) (Ordinary.differentials.get quarter) :=
  Differential.cast_original _ (Ordinary.curves_original quarter)

/-- The actual source row and local triangle domain admit the old zero programme on a native side.

Map admission follows from the same positive regional Jacobian. The old
spherical numeric chain is adopted whole, while the source numeric values
consume the retained source expression tuple. Both true acceleration caches
and the original target scaled forms supply the intrinsic chart law.
-/
private theorem native_program_admitted_original (quarter : Quadrant) (row : Row quarter)
    (banks : OriginalSourceExpressions quarter row) (side : Fin 3) {curve : RationalCurve}
    (original : curve = if side.val = 1
      then Line.segment (Sector.base quarter) (Sector.base (Quadrant.next quarter))
      else boundaries.curve quarter side)
    (source : Differential curve) (sourceAcceleration : Differential source.tangentCurve)
    (target : Prepared (boundaries.curve quarter side) 0 1)
    (targetSecond : Differential target.differential.tangentCurve)
    (inside : ∀ time : Rational, 0 ≤ time → time ≤ 1 → Sector.Triangle.Contains quarter
      (⟨(curve.point time).re, (curve.point time).im⟩ : Point Rational)) :
    Phases.Source.program.Admits (fun time => (⟨Geodesic.expressionValue
      (density_on quarter row).factorization banks.2
      ⟨(curve.point time).re, (curve.point time).im⟩
      ⟨(source.tangent time).re, (source.tangent time).im⟩
      ⟨(source.tangent time).re, (source.tangent time).im⟩
      ⟨(sourceAcceleration.tangent time).re, (sourceAcceleration.tangent time).im⟩, 0⟩ : Canonical)) := by
  rcases row with ⟨map, mapOriginal, expressions, pullback, density, densityOriginal, frame, _⟩
  cases mapOriginal
  let mapDomains (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
    Sector.Triangle.toSector_admitted quarter expressions _ (inside time lower upper)
  let maps (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
    RationalMap.Differential.ofPoint expressions _ (mapDomains time lower upper)
  let targetDomains (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
    metric_admitted (maps time lower upper).image
  let sourceDomains (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
    pullback.source_admitted (maps time lower upper) (targetDomains time lower upper)
  exact Sector.Triangle.native_intrinsic_admitted boundaries quarter side expressions pullback density densityOriginal
    connectionExpressions banks.2 scaled original source sourceAcceleration target targetSecond
    mapDomains maps targetDomains sourceDomains
    (fun time lower upper => Connection.Values.ofDifferential
      (Curvature.values (maps time lower upper).image).differential)
    (fun time lower upper => Connection.Values.ofExpressions banks.2 _ (sourceDomains time lower upper))
    Phases.Source.program Phases.Source.zero_admitted

/-- The original pullback and retained compact field have the same intrinsic reading. -/
public theorem compact_intrinsic_reading (quarter : Quadrant) (row : Row quarter)
    (original : OriginalSourceExpressions quarter row) (compact : SourceExpressions quarter row)
    (point velocity field derivative : Point Rational) (inside : Sector.Triangle.Contains quarter point) :
    Geodesic.expressionValue (density_on quarter row).factorization original.2 point velocity field derivative =
      Geodesic.expressionValue (compact_density_on quarter).factorization compact.2
        point velocity field derivative := by
  let mapDomain := row_admitted quarter row point inside
  let mapData := RationalMap.Differential.ofPoint row.expressions point mapDomain
  let originalAdmitted := row.pullback.source_admitted mapData (metric_admitted mapData.image)
  let compactAdmitted := compact_admitted quarter row point inside
  let originalValues := Connection.Values.ofExpressions original.2 point originalAdmitted
  let compactValues := Connection.Values.ofExpressions compact.2 point compactAdmitted
  have identities := compact_identities quarter row
  exact Geodesic.expressionValue_eq_of_identities original.2 compact.2
    originalValues.retained compactValues.retained originalValues.connection compactValues.connection
    (density_on quarter row).factorization (compact_density_on quarter).factorization
    identities.1 identities.2.1 identities.2.2
    ((density_on quarter row).density_defined point originalAdmitted inside)
    ((compact_density_on quarter).density_defined point compactAdmitted inside)
    ((density_on quarter row).density_positive point originalAdmitted inside)
    ((compact_density_on quarter).density_positive point compactAdmitted inside)
    velocity field derivative

/-- The original source programme admits the compact native intrinsic reading. -/
private theorem native_program_admitted (quarter : Quadrant) (row : Row quarter)
    (banks : SourceExpressions quarter row) (side : Fin 3) {curve : RationalCurve}
    (original : curve = if side.val = 1
      then Line.segment (Sector.base quarter) (Sector.base (Quadrant.next quarter))
      else boundaries.curve quarter side)
    (source : Differential curve) (sourceAcceleration : Differential source.tangentCurve)
    (target : Prepared (boundaries.curve quarter side) 0 1)
    (targetSecond : Differential target.differential.tangentCurve)
    (inside : ∀ time : Rational, 0 ≤ time → time ≤ 1 → Sector.Triangle.Contains quarter
      (⟨(curve.point time).re, (curve.point time).im⟩ : Point Rational)) :
    Phases.Source.program.Admits (fun time => (⟨Geodesic.expressionValue
      (compact_density_on quarter).factorization banks.2
      ⟨(curve.point time).re, (curve.point time).im⟩
      ⟨(source.tangent time).re, (source.tangent time).im⟩
      ⟨(source.tangent time).re, (source.tangent time).im⟩
      ⟨(sourceAcceleration.tangent time).re, (sourceAcceleration.tangent time).im⟩, 0⟩ : Canonical)) := by
  let originalPartials := Field.Expressions.ofMetric row.pullback.source
  let originalBanks : OriginalSourceExpressions quarter row :=
    ⟨originalPartials, Connection.Expressions.ofPartials originalPartials⟩
  have admitted := native_program_admitted_original quarter row originalBanks side original
    source sourceAcceleration target targetSecond inside
  apply admitted.congr
  intro time lower upper
  have same := compact_intrinsic_reading quarter row originalBanks banks
    ⟨(curve.point time).re, (curve.point time).im⟩
    ⟨(source.tangent time).re, (source.tangent time).im⟩
    ⟨(source.tangent time).re, (source.tangent time).im⟩
    ⟨(sourceAcceleration.tangent time).re, (sourceAcceleration.tangent time).im⟩
    (inside time lower upper)
  exact congrArg (fun reading : Rational => (⟨reading, 0⟩ : Canonical)) same

/-- The native outgoing positional curve lies in the same admitted triangle throughout its proper unit interval. -/
public theorem outgoing_inside (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Sector.Triangle.Contains quarter (boundaries.point quarter 0 time) := by
  rewrite [native_outgoing quarter time]
  exact Sector.Triangle.parameterize_contains quarter time 0 lower (by decide)
    ((show time + 0 = time by ring1).trans_le upper)

/-- The genuine descending native chord stays in the original admitted triangle. -/
public theorem chord_inside (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Sector.Triangle.Contains quarter
      (⟨((chords quarter).point time).re, ((chords quarter).point time).im⟩ : Point Rational) := by
  rewrite [chord_point quarter time]
  exact Sector.Triangle.parameterize_contains quarter (1 - time) time
    (Arithmetic.sub_nonneg_direct upper) lower
    ((show (1 : Rational) - time + time = 1 by ring1).le)

/-- The native returning position stays in the admitted triangle with its true descending radial velocity. -/
public theorem returning_inside (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Sector.Triangle.Contains quarter (boundaries.point quarter 2 time) := by
  rewrite [native_returning quarter time]
  exact Sector.Triangle.parameterize_contains quarter 0 (1 - time) (by decide)
    (Arithmetic.sub_nonneg_direct upper)
    ((show (0 : Rational) + (1 - time) = 1 - time by ring1).trans_le
      ((Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)))

/-- The original zero programme admits the outgoing native intrinsic coefficient with its actual cached jets. -/
public theorem outgoing_intrinsic_admitted (quarter : Quadrant) :
    Phases.Source.program.Admits (fun time => (⟨Geodesic.expressionValue
      (compact_density_on quarter).factorization (sourceExpressions.get quarter).2
      ((positions.get quarter).1.chartPoint time)
      ((positions.get quarter).1.chartTangent time) ((positions.get quarter).1.chartTangent time)
      ⟨((nativeAccelerations.get quarter).1.tangent time).re,
        ((nativeAccelerations.get quarter).1.tangent time).im⟩, 0⟩ : Canonical)) :=
  native_program_admitted quarter (caches.2.get quarter) (sourceExpressions.get quarter) 0 rfl
    (positions.get quarter).1.differential (nativeAccelerations.get quarter).1
    (positions.get quarter).1 (nativeAccelerations.get quarter).1 (outgoing_inside quarter)

/-- The same zero programme admits the descending native chord; the old spherical straight chord is a distinct path. -/
public theorem chord_intrinsic_admitted (quarter : Quadrant) :
    Phases.Source.program.Admits (fun time => (⟨Geodesic.expressionValue
      (compact_density_on quarter).factorization (sourceExpressions.get quarter).2
      ((positions.get quarter).2.1.chartPoint time)
      ((positions.get quarter).2.1.chartTangent time) ((positions.get quarter).2.1.chartTangent time)
      ⟨((nativeAccelerations.get quarter).2.1.tangent time).re,
        ((nativeAccelerations.get quarter).2.1.tangent time).im⟩, 0⟩ : Canonical)) :=
  native_program_admitted quarter (caches.2.get quarter) (sourceExpressions.get quarter) 1 (chord_original quarter)
    (positions.get quarter).2.1.differential (nativeAccelerations.get quarter).2.1
    (preparations.get quarter) (targetAcceleration quarter) (chord_inside quarter)

/-- The original zero programme admits the returning native intrinsic coefficient with the true negative direction. -/
public theorem returning_intrinsic_admitted (quarter : Quadrant) :
    Phases.Source.program.Admits (fun time => (⟨Geodesic.expressionValue
      (compact_density_on quarter).factorization (sourceExpressions.get quarter).2
      ((positions.get quarter).2.2.chartPoint time)
      ((positions.get quarter).2.2.chartTangent time) ((positions.get quarter).2.2.chartTangent time)
      ⟨((nativeAccelerations.get quarter).2.2.tangent time).re,
        ((nativeAccelerations.get quarter).2.2.tangent time).im⟩, 0⟩ : Canonical)) :=
  native_program_admitted quarter (caches.2.get quarter) (sourceExpressions.get quarter) 2 rfl
    (positions.get quarter).2.2.differential (nativeAccelerations.get quarter).2.2
    (positions.get quarter).2.2 (nativeAccelerations.get quarter).2.2 (returning_inside quarter)

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Field Connection)
open Purelib.Geometry.Plane.Metric
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve (Differential)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Examples.Geometry.Sphere.Reference.Seams.RadialStrips.Chords.Pairs
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed

/-- Source curvature and scaled forms retain the compact connection and its positive density factorization. -/
@[expose]
public def SourceForms (quarter : Quadrant) (row : Row quarter) (banks : SourceExpressions quarter row) : Type :=
  (curvature : Curvature.Expressions banks.2) ×
    Connection.Scaled curvature (compact_density_on quarter).factorization ×
      Connection.Scaled.FrameChange scaled row.pullback

/-- Adopt the complete source forms before constructing only missing curvature, scaled and frame-change caches.

Every source coefficient consumes the same retained source connection and
local determinant-density factorization. The target scaled bank is the
old spherical owner; the correction uses the row's original pullback.
-/
public def prepareSourceForms (quarter : Quadrant) (row : Row quarter) (banks : SourceExpressions quarter row)
    (cached : Option (SourceForms quarter row banks)) : SourceForms quarter row banks :=
  match cached with
  | some retained => retained
  | none =>
    let curvature := Curvature.Expressions.ofConnection banks.2
    let forms := Connection.Scaled.ofCurvature curvature (compact_density_on quarter).factorization
    let correction := Connection.Scaled.FrameChange.ofPullback scaled row.pullback
    ⟨curvature, forms, correction⟩

/-- Whole source-form adoption preserves each original curvature, scaled and correction tuple. -/
private theorem prepareSourceForms_saved (quarter : Quadrant) (row : Row quarter)
    (banks : SourceExpressions quarter row) (retained : SourceForms quarter row banks) :
    prepareSourceForms quarter row banks (some retained) = retained := by rfl

/-- The missing source forms consume the original connection bank once and retain the local factorization. -/
private theorem prepareSourceForms_original (quarter : Quadrant) (row : Row quarter)
    (banks : SourceExpressions quarter row) : prepareSourceForms quarter row banks none =
      let curvature := Curvature.Expressions.ofConnection banks.2
      let forms := Connection.Scaled.ofCurvature curvature (compact_density_on quarter).factorization
      let correction := Connection.Scaled.FrameChange.ofPullback scaled row.pullback
      (⟨curvature, forms, correction⟩ : SourceForms quarter row banks) := by rfl

set_option genInjectivity false in
/-- Retained source-form computations indexed by their original expression rows. -/
public structure SourceFormBank where
  /-- Each delayed row consumes the same retained source-expression tuple. -/
  rows : DependentVector (fun quarter =>
    Thunk (SourceForms quarter (caches.2.get quarter) (sourceExpressions.get quarter)))

constructive_injectivity SourceFormBank

namespace SourceFormBank

/-- Force the selected original quadrant's source-form row once. -/
@[expose] public def get (bank : SourceFormBank) (quarter : Quadrant) :
    SourceForms quarter (caches.2.get quarter) (sourceExpressions.get quarter) :=
  (bank.rows.get quarter).get

end SourceFormBank

/-- Retain the four source-form computations without forcing their expression rows. -/
@[expose] public def sourceForms : SourceFormBank :=
  ⟨.ofFn fun quarter => Thunk.mk fun _ =>
    prepareSourceForms quarter (caches.2.get quarter) (sourceExpressions.get quarter) none⟩

/-- The source-form row reads its original once-retained complete construction. -/
private theorem sourceForms_original (quarter : Quadrant) : sourceForms.get quarter =
    prepareSourceForms quarter (caches.2.get quarter) (sourceExpressions.get quarter) none := by
  change ((DependentVector.ofFn fun quarter => Thunk.mk fun _ =>
    prepareSourceForms quarter (caches.2.get quarter) (sourceExpressions.get quarter) none).get quarter).get = _
  rewrite [DependentVector.ofFn_get]
  rfl

/-- Original row-map equality transports the native side's actual point and velocity charts independently of forms. -/
private theorem native_chart_joins (quarter : Quadrant) (row : Row quarter) (side : Fin 3)
    {curve : RationalCurve}
    (original : curve = if side.val = 1
      then Line.segment (Sector.base quarter) (Sector.base (Quadrant.next quarter))
      else boundaries.curve quarter side)
    (source : Prepared curve 0 1) (sourceAcceleration : Differential source.differential.tangentCurve)
    (target : Prepared (boundaries.curve quarter side) 0 1)
    (targetSecond : Differential target.differential.tangentCurve) (time : Rational)
    {admitted : row.expressions.Admitted (source.chartPoint time)}
    (mapData : RationalMap.Differential row.expressions _ admitted) :
    target.chartPoint time = mapData.image ∧
      target.chartTangent time = Point.Vector.transform mapData.jacobian (source.chartTangent time) := by
  rcases row with ⟨map, mapOriginal, expressions, pullback, density, _, frame, _⟩
  cases mapOriginal
  have choices : side = 0 ∨ side = 1 ∨ side = 2 :=
    (by decide : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2) side
  rcases choices with rfl | rfl | rfl
  · cases original
    have actual := Sector.Triangle.radial_chart_jets boundaries quarter 0 (by decide) expressions
      source.differential sourceAcceleration target targetSecond time mapData
    exact ⟨actual.1, actual.2.1⟩
  · have actual := Sector.Triangle.diagonal_chart_jets boundaries quarter expressions original
      source.differential sourceAcceleration target targetSecond time mapData
    exact ⟨actual.1, actual.2.1⟩
  · cases original
    have actual := Sector.Triangle.radial_chart_jets boundaries quarter 2 (by decide) expressions
      source.differential sourceAcceleration target targetSecond time mapData
    exact ⟨actual.1, actual.2.1⟩

/-- The actual frame correction reads the same retained Jacobian first-column angular coefficient.

The original target metric is conformal, so its genuine density derivative
cancels by the existing frame law. All map first and second partial tables
remain the original row caches; no phase integral or winding is assumed.
-/
public theorem correction_column (quarter : Quadrant) (row : Row quarter)
    (banks : SourceExpressions quarter row) (forms : SourceForms quarter row banks)
    {curve : RationalCurve} (prepared : Prepared curve 0 1) (time : Rational)
    (inside : Sector.Triangle.Contains quarter (prepared.chartPoint time)) :
    forms.2.2.alongCurve prepared time =
      let point := prepared.chartPoint time
      let velocity := prepared.chartTangent time
      let jacobian := Matrix.RationalFunctions.eval (Point.environment point) row.expressions.jacobian
      let variation := Matrix.add
        (Matrix.scalarScale velocity.x (Matrix.RationalFunctions.eval (Point.environment point)
          (row.expressions.jacobianDerivatives.get 0)))
        (Matrix.scalarScale velocity.y (Matrix.RationalFunctions.eval (Point.environment point)
          (row.expressions.jacobianDerivatives.get 1)))
      Turn.Differential.eta (⟨jacobian.a, jacobian.c⟩ : Pair Rational 1) ⟨variation.a, variation.c⟩ := by
  let mapData := RationalMap.Differential.ofPoint row.expressions _ (row_admitted quarter row _ inside)
  let targetValues := Curvature.values mapData.image
  exact Connection.Scaled.FrameChange.along_conformal_column (factor := densityFactor)
    mapData (densityFactor.frame targetValues.data) forms.2.2 (prepared.chartTangent time)

/-- The original native and target side jets derive the signed physical connection addition on the genuine domain.

The local density certificate supplies domains and positivity only inside
the actual native triangle. The old target numeric chain is adopted whole;
the source values read the same retained source expressions. Orientation is
positive, so the original source connection is target plus correction.
-/
public theorem native_connection_coefficients (quarter : Quadrant) (row : Row quarter)
    (banks : SourceExpressions quarter row) (forms : SourceForms quarter row banks)
    (side : Fin 3) {curve : RationalCurve}
    (original : curve = if side.val = 1
      then Line.segment (Sector.base quarter) (Sector.base (Quadrant.next quarter))
      else boundaries.curve quarter side)
    (source : Prepared curve 0 1) (sourceAcceleration : Differential source.differential.tangentCurve)
    (target : Prepared (boundaries.curve quarter side) 0 1)
    (targetSecond : Differential target.differential.tangentCurve)
    (inside : ∀ time : Rational, 0 ≤ time → time ≤ 1 → Sector.Triangle.Contains quarter (source.chartPoint time))
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    RationalForm.coefficient forms.2.1.forms curve source.differential time =
      RationalForm.coefficient scaled.forms (boundaries.curve quarter side) target.differential time +
        (⟨forms.2.2.alongCurve source time, 0⟩ : Canonical) := by
  have mapDomain := row_admitted quarter row _ (inside time lower upper)
  let mapData := RationalMap.Differential.ofPoint row.expressions _ mapDomain
  let targetValues : Connection.Values connectionExpressions mapData.image (metric_admitted mapData.image) :=
    Connection.Values.ofDifferential (Curvature.values mapData.image).differential
  have sourceDomain := row.pullback.source_admitted mapData (metric_admitted mapData.image)
  let originalPartials := Field.Expressions.ofMetric row.pullback.source
  let originalConnection := Connection.Expressions.ofPartials originalPartials
  let originalCurvature := Curvature.Expressions.ofConnection originalConnection
  let sourceFactor := density_on quarter row
  let originalScaled := Connection.Scaled.ofCurvature originalCurvature sourceFactor.factorization
  let sourceValues := Connection.Values.ofExpressions originalConnection (source.chartPoint time) sourceDomain
  let compactDomain := compact_admitted quarter row (source.chartPoint time) (inside time lower upper)
  let compactValues := Connection.Values.ofExpressions banks.2 (source.chartPoint time) compactDomain
  let compactFactor := compact_density_on quarter
  have identities := compact_identities quarter row
  have joins := native_chart_joins quarter row side original source sourceAcceleration target targetSecond time mapData
  have positive : 0 < (1 : Rational) * mapData.factor :=
    (map_positive quarter row _ (inside time lower upper) mapData).trans_eq
      (Fraction.Field.one_mul _).symm
  have actual := Connection.Scaled.FrameChange.forms_pullback_value_of_source_identities
    (mapData := mapData) (pullback := row.pullback)
    (targetDifferential := targetValues.differential) (sourceDifferential := sourceValues.differential)
    (nominalDifferential := compactValues.differential)
    (targetCurvatureExpressions := curvatureExpressions) (sourceCurvatureExpressions := originalCurvature)
    (targetFactorization := densityFactor.factorization) (sourceFactorization := sourceFactor.factorization)
    (parameterMap := densityFactor.parameterMap targetValues.data) (mapFactor := rfl)
    (frame := densityFactor.frame targetValues.data)
    (targetScaled := scaled) (sourceScaled := originalScaled) (nominalScaled := forms.2.1) (change := forms.2.2)
    (xx := identities.1.symm) (xy := identities.2.1.symm) (yy := identities.2.2.symm)
    (targetDefined := density_defined _)
    (sourceDefined := sourceFactor.density_defined _ sourceDomain (inside time lower upper))
    (nominalDefined := compactFactor.density_defined _ compactDomain (inside time lower upper))
    (targetPositive := density_positive _)
    (sourcePositive := sourceFactor.density_positive _ sourceDomain (inside time lower upper))
    (nominalPositive := compactFactor.density_positive _ compactDomain (inside time lower upper))
    1 (by decide) positive (source.chartTangent time)
  rewrite [← joins.1, ← joins.2] at actual
  apply Basic.ext
  · change _ = _ + forms.2.2.alongCurve source time
    exact actual.trans (Fraction.Field.one_mul _)
  · change (0 : Rational) = 0 + 0
    decide

/-- Genuine native connection addition admits the exact saved sum programme and pays its three complete observations.

The target and phase admissions are independent operands. Actual local
metric and chart jets derive the coefficient addition; the original
Gaussian admission and observed-addition engines retain every programme,
model cell, complete observation and chronological comparison controller.
-/
private def native_connection_observed (quarter : Quadrant) (row : Row quarter)
    (banks : SourceExpressions quarter row) (forms : SourceForms quarter row banks)
    (side : Fin 3) {curve : RationalCurve}
    (original : curve = if side.val = 1
      then Line.segment (Sector.base quarter) (Sector.base (Quadrant.next quarter))
      else boundaries.curve quarter side)
    (prepared : Prepared curve 0 1) (sourceAcceleration : Differential prepared.differential.tangentCurve)
    (targetPrepared : Prepared (boundaries.curve quarter side) 0 1)
    (targetSecond : Differential targetPrepared.differential.tangentCurve)
    (inside : ∀ time : Rational, 0 ≤ time → time ≤ 1 → Sector.Triangle.Contains quarter (prepared.chartPoint time))
    (target correction source : RefinementProgram)
    (targetAdmission : target.Admits
      (RationalForm.coefficient scaled.forms (boundaries.curve quarter side) targetPrepared.differential))
    (correctionAdmission : correction.Admits
      (fun time => (⟨forms.2.2.alongCurve prepared time, 0⟩ : Canonical)))
    (targetCells correctionCells : Nat → CellModel)
    (targetModel : ∀ stage, (target.model stage).cells = [targetCells stage])
    (correctionModel : ∀ stage, (correction.model stage).cells = [correctionCells stage])
    (models : RefinementProgram.SumModels target correction)
    (modelsOriginal : models = RefinementProgram.SumModels.ofCells target correction
      targetCells correctionCells targetModel correctionModel)
    (sourceOriginal : source = RefinementProgram.add target correction models)
    (sourceObservation : source.Observation) (targetObservation : target.Observation)
    (correctionObservation : correction.Observation) :
    { _compared : NamedEquivalent sourceObservation.output.name
      (CoherentNamed.add targetObservation.output correctionObservation.output).name //
      source.Admits (RationalForm.coefficient forms.2.1.forms curve prepared.differential) } := by
  have coefficients := native_connection_coefficients quarter row banks forms side original
    prepared sourceAcceleration targetPrepared targetSecond inside
  have admission : source.Admits (RationalForm.coefficient forms.2.1.forms curve prepared.differential) := by
    rewrite [sourceOriginal, modelsOriginal]
    exact (targetAdmission.add correctionAdmission targetCells correctionCells targetModel correctionModel).congr
      (fun time lower upper => (coefficients time lower upper).symm)
  exact ⟨admission.add_output_equivalent_ofObservations targetAdmission correctionAdmission coefficients
    sourceObservation targetObservation correctionObservation, admission⟩

/-- The original physical boundary programme reads the same coefficient with any retained actual side preparation.

Only the exact quadrant index and formal differential-cache equations are
transported. Both original curve owners and the old target programme remain
unchanged; no metric or output comparison is supplied.
-/
public theorem target_coefficient_original (quarter : Quadrant) (side : Fin 3)
    (prepared : Prepared (boundaries.curve quarter side) 0 1) (time : Rational) :
    RationalForm.coefficient scaled.forms (Cells.boundaryCurve boundaries ⟨Cells.primaryFace quarter, side⟩)
      (Curvature.Faces.faceDifferential ⟨Cells.primaryFace quarter, side⟩) time =
      RationalForm.coefficient scaled.forms (boundaries.curve quarter side) prepared.differential time := by
  dsimp only [RationalForm.coefficient]
  rewrite [Differential.tangent_readback, Differential.tangent_readback]
  dsimp only [Cells.boundaryCurve]
  rewrite [Cells.quadrant_primary]
  rfl

/-- The old zero programme admits the target radial coefficient on its exact retained positional preparation. -/
private theorem target_radial_admitted (quarter : Quadrant) (side : Fin 3) (radial : side.val ≠ 1)
    (prepared : Prepared (boundaries.curve quarter side) 0 1) :
    Phases.Source.program.Admits
      (RationalForm.coefficient scaled.forms (boundaries.curve quarter side) prepared.differential) :=
  (SideSources.radial_admitted quarter side radial).congr
    (fun time _ _ => target_coefficient_original quarter side prepared time)

/-- The retained negative arc programme admits the old target arc with its same original positional differential. -/
public theorem target_arc_admitted (quarter : Quadrant)
    (prepared : Prepared (boundaries.curve quarter 1) 0 1) : SideSources.arcProgram.Admits
    (RationalForm.coefficient scaled.forms (boundaries.curve quarter 1)
      prepared.differential) :=
  (SideSources.arc_admitted quarter).congr
    (fun time _ _ => target_coefficient_original quarter 1 prepared time)

/-- Each native side selects its original spherical zero or negative-arc connection programme. -/
@[expose] public def targetProgram (side : Fin 3) : RefinementProgram :=
  if side.val = 1 then SideSources.arcProgram else Phases.Source.program

/-- Select the original complete target observation, preserving its head, geometric stream and controller. -/
@[expose] public def targetObservation (side : Fin 3) : (targetProgram side).Observation := by
  dsimp only [targetProgram]
  split
  · exact Reference.Seams.CutMaps.Source.Descending.arcObservation
  · exact PhysicalSources.Intrinsic.zeroObserved

/-- The actual middle side adopts the complete old negative-arc observation. -/
private theorem targetObservation_arc :
    targetObservation 1 = Reference.Seams.CutMaps.Source.Descending.arcObservation := by rfl

/-- Either radial side adopts the complete old zero observation without preparing another controller. -/
private theorem targetObservation_radial (side : Fin 3) (radial : side.val ≠ 1) :
    HEq (targetObservation side) PhysicalSources.Intrinsic.zeroObserved := by
  have choices : side = 0 ∨ side = 1 ∨ side = 2 :=
    (by decide : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2) side
  rcases choices with rfl | rfl | rfl
  · rfl
  · exact False.elim (radial rfl)
  · rfl

/-- The selected old target programme admits its original radial or arc coefficient on the supplied same side. -/
private theorem target_admitted (quarter : Quadrant) (side : Fin 3)
    (prepared : Prepared (boundaries.curve quarter side) 0 1) :
    (targetProgram side).Admits
      (RationalForm.coefficient scaled.forms (boundaries.curve quarter side) prepared.differential) := by
  by_cases middle : side.val = 1
  · have same : side = 1 := Fin.ext middle
    cases same
    exact target_arc_admitted quarter prepared
  · change (if side.val = 1 then SideSources.arcProgram else Phases.Source.program).Admits _
    rewrite [ite_eq_right middle]
    exact target_radial_admitted quarter side middle prepared

/-- Local physical source assignment retains the selected old target and supplied phase observations.

The source programme is the actual retained sum factory. Native side and
chart jets derive its admission; the phase programme must already admit the
actual correction form. Neither a source balance nor a zero phase integral
is supplied. All three observations retain their original complete values.
-/
public def connection_assignment (quarter : Quadrant) (row : Row quarter)
    (banks : SourceExpressions quarter row) (forms : SourceForms quarter row banks)
    (side : Fin 3) {curve : RationalCurve}
    (original : curve = if side.val = 1
      then Line.segment (Sector.base quarter) (Sector.base (Quadrant.next quarter))
      else boundaries.curve quarter side)
    (prepared : Prepared curve 0 1) (sourceAcceleration : Differential prepared.differential.tangentCurve)
    (targetPrepared : Prepared (boundaries.curve quarter side) 0 1)
    (targetSecond : Differential targetPrepared.differential.tangentCurve)
    (inside : ∀ time : Rational, 0 ≤ time → time ≤ 1 → Sector.Triangle.Contains quarter (prepared.chartPoint time))
    (correction source : RefinementProgram)
    (correctionAdmission : correction.Admits
      (fun time => (⟨forms.2.2.alongCurve prepared time, 0⟩ : Canonical)))
    (targetCells correctionCells : Nat → CellModel)
    (targetModel : ∀ stage, ((targetProgram side).model stage).cells = [targetCells stage])
    (correctionModel : ∀ stage, (correction.model stage).cells = [correctionCells stage])
    (models : RefinementProgram.SumModels (targetProgram side) correction)
    (modelsOriginal : models = RefinementProgram.SumModels.ofCells (targetProgram side) correction
      targetCells correctionCells targetModel correctionModel)
    (sourceOriginal : source = RefinementProgram.add (targetProgram side) correction models)
    (sourceObservation : source.Observation) (correctionObservation : correction.Observation) :
    { _compared : NamedEquivalent sourceObservation.output.name
      (CoherentNamed.add (targetObservation side).output correctionObservation.output).name //
      source.Admits (RationalForm.coefficient forms.2.1.forms curve prepared.differential) } :=
  native_connection_observed quarter row banks forms side original prepared sourceAcceleration
    targetPrepared targetSecond inside (targetProgram side) correction source
    (target_admitted quarter side targetPrepared) correctionAdmission
    targetCells correctionCells targetModel correctionModel models modelsOriginal sourceOriginal
    sourceObservation (targetObservation side) correctionObservation

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor)
open Purelib.Geometry.Space.Sphere
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)

/-- The actual raw Jacobian phase and source image multiply to the same original physical ray.

The positive original first metric coefficient remains the scaling factor.
-/
private theorem source_image_product {curve : RationalCurve} (quarter : Quadrant) (row : Row quarter)
    (ray : Prepared curve 0 1) (position : RationalMap)
    (action : { value : Matrix (RationalFunction 2) //
      value = Sector.Triangle.compactFrameAction row.pullback })
    (along : Matrix (RationalFunction 2))
    (original : along = Matrix.map
      (fun coefficient => coefficient.compose (Point.environment position)) action.val)
    (image : Prepared.MatrixImage ray along) (second : Prepared image.horizontal.curve 0 1)
    (time : Rational) (rayDefined : curve.denominatorAt time ≠ 0)
    (positionDefined : position.Defined (⟨time, 0⟩ : Point Rational))
    (inside : Sector.Triangle.Contains quarter (position.eval (⟨time, 0⟩ : Point Rational)))
    {mapAdmitted : row.expressions.Admitted (position.eval (⟨time, 0⟩ : Point Rational))}
    (mapData : RationalMap.Differential row.expressions (position.eval (⟨time, 0⟩ : Point Rational)) mapAdmitted)
    {targetAdmitted : Stereographic.metric.Admitted mapData.image}
    (targetData : Field.Differential Stereographic.metric mapData.image targetAdmitted)
    {sourceAdmitted : row.pullback.source.Admitted (position.eval (⟨time, 0⟩ : Point Rational))}
    (sourceData : Field.Differential row.pullback.source (position.eval (⟨time, 0⟩ : Point Rational)) sourceAdmitted)
    (frame : Gram.Frame sourceData.form ((density_on quarter row).parameterMap sourceData inside)
      (⟨1, 0⟩ : Point Rational)) :
    (⟨mapData.jacobian.a, mapData.jacobian.c⟩ : Pair Rational 1) * second.position 1 time =
      Pair.scale sourceData.form.matrix.a (ray.position 1 time) := by
  have reading := (source_image_position quarter row ray position action along original image second time
    rayDefined positionDefined inside mapData sourceData frame).2
  have isometry : Gram.Isometry sourceData.form targetData.form mapData.invertible :=
    Gram.Isometry.ofPullback mapData.factor mapData.factor_eq (map_positive quarter row _ inside mapData)
      sourceData.form (row.pullback.source_cache mapData targetData sourceData) rfl
  have signed := DeterminantFactor.On.density_pullback mapData row.pullback
    (DeterminantFactor.On.ofFactor Stereographic.densityFactor (fun _ => True))
    (density_on quarter row) targetAdmitted sourceAdmitted True.intro inside 1 (by decide)
    (by rewrite [Fraction.one_mul]; exact map_positive quarter row _ inside mapData)
  rewrite [Fraction.one_mul] at signed
  have factors : ((density_on quarter row).parameterMap sourceData inside).factor =
      (Stereographic.densityFactor.parameterMap targetData).factor * isometry.factor := by
    rewrite [DeterminantFactor.On.parameterMap_factor, isometry.factor_eq, signed]
    change mapData.factor * Stereographic.density.eval (Point.environment mapData.image) =
      Stereographic.density.eval (Point.environment mapData.image) * mapData.jacobian.determinant
    rewrite [mapData.factor_eq]
    exact Fraction.mul_comm _ _
  have actual := Gram.Frame.isometry_product frame (Stereographic.densityFactor.frame targetData)
    isometry factors (transform mapData.invertible.inverse.matrix (ray.chartPoint time))
  rewrite [Point.Vector.transform_after_inverse,
    Stereographic.densityFactor.frame_matrix_conformal targetData
      (Stereographic.densityFactor.frame targetData)] at actual
  rewrite [reading]
  rewrite [← mapData.inverse_original] at actual
  apply Pair.ext
  · apply Fraction.Field.mul_right_cancel_of_ne
      (Stereographic.densityFactor.density_ne_zero _ targetAdmitted)
    have real := congrArg Pair.re actual
    simp only [Pair.mul_re, -eq_self, -iff_self] at real ⊢
    dsimp only [Pair.scale, transform, Matrix.scalarScale, Matrix.identity,
      Prepared.position, Prepared.chartPoint, RationalMap.Differential.invertible] at real ⊢
    change _ = _ at real
    convert real using 1 <;> ring1
  · apply Fraction.Field.mul_right_cancel_of_ne
      (Stereographic.densityFactor.density_ne_zero _ targetAdmitted)
    have imaginary := congrArg Pair.im actual
    simp only [Pair.mul_im, -eq_self, -iff_self] at imaginary ⊢
    dsimp only [Pair.scale, transform, Matrix.scalarScale, Matrix.identity,
      Prepared.position, Prepared.chartPoint, RationalMap.Differential.invertible] at imaginary ⊢
    change _ = _ at imaginary
    convert imaginary using 1 <;> ring1

open Purelib.Data.Rat.Fraction.Order

/-- Every original chronological image has the actual raw-column product at its same independent native base. -/
public theorem image_product (quarter : Quadrant) (index : Fin 6) (actual : Image quarter index false)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let row := caches.2.get quarter
    let point := ((positionMaps quarter).1.get index).eval (⟨time, 0⟩ : Point Rational)
    let amount := row.pullback.source.xx.eval (Point.environment point)
    0 < amount ∧
      (⟨((row.expressions.first.get 0).get 0).eval (Point.environment point),
        ((row.expressions.first.get 0).get 1).eval (Point.environment point)⟩ : Pair Rational 1) *
          actual.2.position 1 time = Pair.scale amount (((rays quarter).get index).2.position 1 time) := by
  intro row point amount
  let position := (positionMaps quarter).1.get index
  have inside := native_inside quarter index time lower upper
  let mapData := RationalMap.Differential.ofPoint row.expressions point (row_admitted quarter row point inside)
  let targetAdmitted := Stereographic.metric_admitted mapData.image
  let targetData := Field.Differential.ofPoint metricPartials mapData.image targetAdmitted
  let sourceAdmitted := row.pullback.source_admitted mapData targetAdmitted
  let sourceData := Field.Differential.ofPoint (Field.Expressions.ofMetric row.pullback.source) point sourceAdmitted
  let frame := (density_on quarter row).frame sourceData inside
  have product := source_image_product quarter row ((rays quarter).get index).2 position
    (sourceAction quarter) _ (source_matrix quarter index) actual.1 actual.2 time
    (ray_defined quarter index time) (position_maps quarter index time).1 inside mapData targetData sourceData frame
  have real := congrArg Matrix.a mapData.jacobian_eq
  have imaginary := congrArg Matrix.c mapData.jacobian_eq
  rewrite [row.expressions.jacobian_eq] at real imaginary
  have first : mapData.jacobian.a = ((row.expressions.first.get 0).get 0).eval (Point.environment point) := real
  have second : mapData.jacobian.c = ((row.expressions.first.get 0).get 1).eval (Point.environment point) := imaginary
  have coefficient : sourceData.form.matrix.a = amount :=
    congrArg (fun form : Gram Rational => form.matrix.a) sourceData.form_eq
  exact ⟨sourceData.positive.1.trans_eq coefficient,
    (by rewrite [first, second, coefficient] at product; exact product)⟩

open Purelib.Data renaming Vector → VectorData
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition (Source)
open Purelib.Topology.Surface.Triangulation (Corner)

/-- The three physical sides occupy the original even chronological slots. -/
@[expose] public def sideSlot (side : Fin 3) : Fin 6 := ⟨2 * side.val, by have bounded := side.isLt; omega0⟩

/-- Each original Grid phase edge and even chronological position map follow the same affine reference side. -/
private theorem phase_segment_position (quarter : Quadrant) (side : Fin 3) (time : Rational) :
    (⟨(Affine.line ((phaseVertices.get quarter).get side)
        (((phaseVertices.get quarter).get (Corner.nextPosition side)) -
          ((phaseVertices.get quarter).get side)) time).re,
      (Affine.line ((phaseVertices.get quarter).get side)
        (((phaseVertices.get quarter).get (Corner.nextPosition side)) -
          ((phaseVertices.get quarter).get side)) time).im⟩ : Point Rational) =
      ((positionMaps quarter).1.get (sideSlot side)).eval (⟨time, 0⟩ : Point Rational) := by
  have vertices := phase_vertices quarter
  have cases : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
  rcases cases side with rfl | rfl | rfl
  · rewrite [(position_maps quarter (sideSlot 0) time).2.2.1]
    change (⟨(Affine.line ((phaseVertices.get quarter).get 0)
        (((phaseVertices.get quarter).get 1) - ((phaseVertices.get quarter).get 0)) time).re,
      (Affine.line ((phaseVertices.get quarter).get 0)
        (((phaseVertices.get quarter).get 1) - ((phaseVertices.get quarter).get 0)) time).im⟩ : Point Rational) =
      Sector.Triangle.parameterize quarter time 0
    rewrite [vertices.1, vertices.2.1, Sector.Triangle.reference_line]
    exact congrArg₂ (Sector.Triangle.parameterize quarter) (by ring1) (by ring1)
  · rewrite [(position_maps quarter (sideSlot 1) time).2.2.1]
    change (⟨(Affine.line ((phaseVertices.get quarter).get 1)
        (((phaseVertices.get quarter).get 2) - ((phaseVertices.get quarter).get 1)) time).re,
      (Affine.line ((phaseVertices.get quarter).get 1)
        (((phaseVertices.get quarter).get 2) - ((phaseVertices.get quarter).get 1)) time).im⟩ : Point Rational) =
      Sector.Triangle.parameterize quarter (1 - time) time
    rewrite [vertices.2.1, vertices.2.2, Sector.Triangle.reference_line]
    exact congrArg₂ (Sector.Triangle.parameterize quarter) (by ring1) (by ring1)
  · rewrite [(position_maps quarter (sideSlot 2) time).2.2.1]
    change (⟨(Affine.line ((phaseVertices.get quarter).get 2)
        (((phaseVertices.get quarter).get 0) - ((phaseVertices.get quarter).get 2)) time).re,
      (Affine.line ((phaseVertices.get quarter).get 2)
        (((phaseVertices.get quarter).get 0) - ((phaseVertices.get quarter).get 2)) time).im⟩ : Point Rational) =
      Sector.Triangle.parameterize quarter 0 (1 - time)
    rewrite [vertices.2.2, vertices.1, Sector.Triangle.reference_line]
    exact congrArg₂ (Sector.Triangle.parameterize quarter) (by ring1) (by ring1)

/-- Each retained phase polynomial edge has the genuine positive-square clearing of the same raw Jacobian column. -/
private theorem phase_side_value (quarter : Quadrant)
    (source : Source (fun axis => ((caches.2.get quarter).expressions.first.get 0).get axis))
    (columns : { value : VectorData (Sparse Rational 2) 2 // value = source.squareCoordinates })
    (edges : { value : VectorData PolynomialEdge 3 // value = phaseEdges quarter columns.val })
    (side : Fin 3) (time : Rational) :
    let point := ((positionMaps quarter).1.get (sideSlot side)).eval (⟨time, 0⟩ : Point Rational)
    Path.value (edges.val.get side) 1 time =
      Pair.scale (source.denominator.eval (Point.environment point) ^ 2)
        (⟨(((caches.2.get quarter).expressions.first.get 0).get 0).eval (Point.environment point),
          (((caches.2.get quarter).expressions.first.get 0).get 1).eval
            (Point.environment point)⟩ : Pair Rational 1) := by
  intro point
  have actual := Grid.segment_value (columns.val.get 0) (columns.val.get 1)
    ((phaseVertices.get quarter).get side) ((phaseVertices.get quarter).get (Corner.nextPosition side)) time
  have real := congrArg Pair.re actual
  have imaginary := congrArg Pair.im actual
  change (Grid.segment _ _ _ _).realPart.eval time =
    (columns.val.get 0).eval (Point.environment (⟨_, _⟩ : Point Rational)) at real
  change (Grid.segment _ _ _ _).imagPart.eval time =
    (columns.val.get 1).eval (Point.environment (⟨_, _⟩ : Point Rational)) at imaginary
  rewrite [phase_segment_position quarter side time] at real imaginary
  have defined := column_source_defined quarter (caches.2.get quarter) source point
  rewrite [phase_edge]
  apply Pair.ext
  · change (Grid.segment _ _ _ _).realPart.eval time = _
    exact real.trans ((congrArg (fun values : VectorData (Sparse Rational 2) 2 =>
      (values.get 0).eval (Point.environment point)) columns.property).trans
        (source.squareCoordinates_zero _ defined))
  · change (Grid.segment _ _ _ _).imagPart.eval time = _
    exact imaginary.trans ((congrArg (fun values : VectorData (Sparse Rational 2) 2 =>
      (values.get 1).eval (Point.environment point)) columns.property).trans
        (source.squareCoordinates_one _ defined))

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Examples.Geometry.Sphere.Ordinary

/-- The raw-ray view adopts the complete original word comparison through its exact edge-index equality. -/
@[expose] public def rayScan (quarter : Quadrant) (index : Fin 6) : Comparison ((rays quarter).get index).2.edge 1 :=
  (TangentWord.comparison quarter index).cast (ray_edge quarter index).symm

/-- Every actual unit-edge comparison has the same original endpoints as its unit parameter interval. -/
private theorem unit_scan_interval {edge : PolynomialEdge} (scan : Comparison edge 1)
    (first : edge.start = 0) (last : edge.stop = 1) :
    scan.interval = (⟨0, 1, by decide⟩ : Interval.Bounds) := by
  have lower := scan.start_eq.trans first
  have upper := scan.stop_eq.trans last
  have endpoints {left right : Interval.Bounds} (lower : left.lower = right.lower)
      (upper : left.upper = right.upper) : left = right := by
    cases left with
    | mk leftLower leftUpper leftValid =>
      cases right with
      | mk rightLower rightUpper rightValid =>
        cases lower
        cases upper
        rfl
  exact endpoints lower upper

/-- The paid raw denominator floor keeps the actual source image defined throughout its original unit interval. -/
public theorem source_image_defined (quarter : Quadrant) (index : Fin 6) (actual : Image quarter index false)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) : actual.1.horizontal.curve.denominatorAt time ≠ 0 := by
  intro zero
  have bound := source_image_denominator quarter index actual.1 time lower upper
  rewrite [zero, Canonical.normSq_zero] at bound
  have square := Arithmetic.exact_rational_sq_pos (by decide : (1 / 16 : Rational) ≠ 0)
  exact (Arithmetic.mul_pos_direct square square).2 bound

/-- The two retained side images and original phase scan obey the complete product reading with both open carries. -/
private theorem side_readings (quarter : Quadrant) (phase : PhaseRow quarter) (side : Fin 3)
    (actual : Image quarter (sideSlot side) false) (scan : Comparison actual.2.edge 1) :
    let first := phase.scans.get side
    let last := rayScan quarter (sideSlot side)
    Lifted.compose first.traversal.turn scan.traversal.turn = last.traversal.turn ∧
      last.traversal.crossings = first.traversal.crossings + scan.traversal.crossings +
        Direction.carry first.traversal.positive
          first.traversal.terminal.direction scan.traversal.terminal.direction -
        Direction.carry first.traversal.positive
          first.traversal.initial.direction scan.traversal.initial.direction := by
  intro first last
  let index := sideSlot side
  let ray := ((rays quarter).get index).2
  let position := (positionMaps quarter).1.get index
  let point := fun time : Rational => position.eval (⟨time, 0⟩ : Point Rational)
  let phaseScale := fun time : Rational => phase.source.denominator.eval (Point.environment (point time)) ^ 2
  let sourceScale := fun time : Rational => (actual.1.horizontal.curve.denominatorAt time).normSq
  let amount := fun time : Rational =>
    (caches.2.get quarter).pullback.source.xx.eval (Point.environment (point time))
  let denominator := fun time : Rational => phaseScale time * sourceScale time * amount time
  let factor := fun time : Rational => (((rays quarter).get index).1.denominatorAt time).normSq *
    (denominator time)⁻¹
  have firstUnit : first.interval = (⟨0, 1, by decide⟩ : Interval.Bounds) :=
    unit_scan_interval first
      ((congrArg PolynomialEdge.start (phase_edge quarter phase.columns.val phase.edges side)).trans
        (Path.Filling.Grid.segment_unit _ _ _ _).1)
      ((congrArg PolynomialEdge.stop (phase_edge quarter phase.columns.val phase.edges side)).trans
        (Path.Filling.Grid.segment_unit _ _ _ _).2)
  have scanUnit := unit_scan_interval scan actual.2.edge_start actual.2.edge_stop
  have lastUnit := unit_scan_interval last ray.edge_start ray.edge_stop
  have rightInterval : scan.interval = first.interval := scanUnit.trans firstUnit.symm
  have imageInterval : last.interval = first.interval := lastUnit.trans firstUnit.symm
  have unit (time : Rational) (inside : first.interval.Contains time) : 0 ≤ time ∧ time ≤ 1 :=
    ⟨(congrArg Interval.Bounds.lower firstUnit).symm.le.trans inside.1,
      inside.2.trans (congrArg Interval.Bounds.upper firstUnit).le⟩
  have proper : first.interval.lower < first.interval.upper := by
    rewrite [firstUnit]
    decide
  have denominatorPositive (time : Rational) (inside : first.interval.Contains time) : 0 < denominator time := by
    have bounds := unit time inside
    have phaseNonzero := (phase.source.defined_iff _).mp
      (column_source_defined quarter (caches.2.get quarter) phase.source (point time))
    exact Arithmetic.mul_pos_direct
      (Arithmetic.mul_pos_direct (Arithmetic.exact_rational_sq_pos phaseNonzero)
        (actual.2.scale_positive time (source_image_defined quarter index actual time bounds.1 bounds.2)))
      (image_product quarter index actual time bounds.1 bounds.2).1
  have positive (time : Rational) (inside : first.interval.Contains time) : 0 < factor time :=
    Arithmetic.mul_pos_direct (ray.scale_positive time (ray_defined quarter index time))
      (Fraction.Order.Field.inv_pos_direct (denominatorPositive time inside))
  have values (time : Rational) (inside : first.interval.Contains time) :
      Path.value ray.edge 1 time = Pair.scale (factor time)
        (Path.value (phase.edges.val.get side) 1 time * Path.value actual.2.edge 1 time) := by
    have bounds := unit time inside
    have phaseValue := phase_side_value quarter phase.source phase.columns phase.edges side time
    have sourceValue := actual.2.value_eq 1 time
      (source_image_defined quarter index actual time bounds.1 bounds.2)
    have rawValue := ray.value_eq 1 time (ray_defined quarter index time)
    have product := (image_product quarter index actual time bounds.1 bounds.2).2
    have cleared : Path.value (phase.edges.val.get side) 1 time * Path.value actual.2.edge 1 time =
        Pair.scale (denominator time) (ray.position 1 time) := by
      rewrite [phaseValue, sourceValue, Pair.scale_mul_scale, product, Pair.scale_scale]
      rfl
    rewrite [cleared, Pair.scale_scale, rawValue]
    apply congrArg (fun value : Rational => Pair.scale value (ray.position 1 time))
    have scalar : factor time * denominator time = (((rays quarter).get index).1.denominatorAt time).normSq := by
      change (((rays quarter).get index).1.denominatorAt time).normSq * (denominator time)⁻¹ * denominator time = _
      rewrite [Fraction.mul_assoc,
        Fraction.Field.inv_mul_cancel _ (denominatorPositive time inside).ne']
      exact Fraction.Field.mul_one_direct _
    exact scalar.symm
  exact ⟨first.quadratic_product_turn scan last rightInterval imageInterval proper factor positive values,
    first.quadratic_product_crossings scan last rightInterval imageInterval proper factor positive values⟩

/-- The three chronological exterior entries occupy the original odd slots. -/
@[expose] public def exteriorSlot (side : Fin 3) : Fin 6 := ⟨2 * side.val + 1, by have bounded := side.isLt; omega0⟩

/-- An exterior entry keeps its same stationary native base at every ray parameter. -/
public theorem exterior_position (quarter : Quadrant) (side : Fin 3) (time : Rational) :
    ((positionMaps quarter).1.get (exteriorSlot side)).eval (⟨time, 0⟩ : Point Rational) =
      ((positionMaps quarter).1.get (exteriorSlot side)).eval (⟨0, 0⟩ : Point Rational) := by
  rewrite [(position_maps quarter (exteriorSlot side) time).2.2.1,
    (position_maps quarter (exteriorSlot side) 0).2.2.1]
  have cases : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
  rcases cases side with rfl | rfl | rfl <;> rfl

/-- The same first Jacobian column at an exterior's stationary base is nonzero by the actual regional floor. -/
public theorem exterior_phase_nonzero (quarter : Quadrant) (side : Fin 3) :
    let row := caches.2.get quarter
    let point := ((positionMaps quarter).1.get (exteriorSlot side)).eval (⟨0, 0⟩ : Point Rational)
    (⟨((row.expressions.first.get 0).get 0).eval (Point.environment point),
      ((row.expressions.first.get 0).get 1).eval (Point.environment point)⟩ : Pair Rational 1) ≠ 0 := by
  intro row point zero
  have bound := column_norm_lower quarter row point
    (native_inside quarter (exteriorSlot side) 0 (by decide) (by decide))
  have real : ((row.expressions.first.get 0).get 0).eval (Point.environment point) = 0 := congrArg Pair.re zero
  have imaginary : ((row.expressions.first.get 0).get 1).eval (Point.environment point) = 0 := congrArg Pair.im zero
  rewrite [real, imaginary, show (0 : Rational) ^ 2 + 0 ^ 2 = 0 by ring1] at bound
  exact (by decide : ¬ (1 / 16 : Rational) ≤ 0) bound

/-- A retained exterior keeps its complete raw and source-coframe lifts with the original branch corrections. -/
public theorem exterior_readings (quarter : Quadrant) (side : Fin 3)
    (actual : Image quarter (exteriorSlot side) false) (scan : Comparison actual.2.edge 1) :
    let last := rayScan quarter (exteriorSlot side)
    last.traversal.turn = scan.traversal.turn ∧
      last.traversal.crossings - scan.traversal.crossings =
        Direction.branchCarry last.traversal.initial.direction last.traversal.terminal.direction -
          Direction.branchCarry scan.traversal.initial.direction scan.traversal.terminal.direction := by
  intro last
  let index := exteriorSlot side
  let row := caches.2.get quarter
  let ray := ((rays quarter).get index).2
  let point := ((positionMaps quarter).1.get index).eval (⟨0, 0⟩ : Point Rational)
  let phase : Pair Rational 1 := ⟨((row.expressions.first.get 0).get 0).eval (Point.environment point),
    ((row.expressions.first.get 0).get 1).eval (Point.environment point)⟩
  let amount := row.pullback.source.xx.eval (Point.environment point)
  let denominator := fun time : Rational => (actual.1.horizontal.curve.denominatorAt time).normSq * amount
  let factor := fun time : Rational => (((rays quarter).get index).1.denominatorAt time).normSq *
    (denominator time)⁻¹
  have scanUnit := unit_scan_interval scan actual.2.edge_start actual.2.edge_stop
  have lastUnit := unit_scan_interval last ray.edge_start ray.edge_stop
  have interval : last.interval = scan.interval := lastUnit.trans scanUnit.symm
  have unit (time : Rational) (inside : scan.interval.Contains time) : 0 ≤ time ∧ time ≤ 1 :=
    ⟨(congrArg Interval.Bounds.lower scanUnit).symm.le.trans inside.1,
      inside.2.trans (congrArg Interval.Bounds.upper scanUnit).le⟩
  have proper : scan.interval.lower < scan.interval.upper := by rewrite [scanUnit]; decide
  have products (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      0 < amount ∧ phase * actual.2.position 1 time = Pair.scale amount (ray.position 1 time) := by
    have actual := image_product quarter index actual time lower upper
    change 0 < row.pullback.source.xx.eval
        (Point.environment (((positionMaps quarter).1.get index).eval (⟨time, 0⟩ : Point Rational))) ∧ _ at actual
    rewrite [exterior_position quarter side time] at actual
    exact actual
  have denominatorPositive (time : Rational) (inside : scan.interval.Contains time) : 0 < denominator time := by
    have bounds := unit time inside
    exact Arithmetic.mul_pos_direct
      (actual.2.scale_positive time (source_image_defined quarter index actual time bounds.1 bounds.2))
      (products time bounds.1 bounds.2).1
  have positive (time : Rational) (inside : scan.interval.Contains time) : 0 < factor time :=
    Arithmetic.mul_pos_direct (ray.scale_positive time (ray_defined quarter index time))
      (Fraction.Order.Field.inv_pos_direct (denominatorPositive time inside))
  have values (time : Rational) (inside : scan.interval.Contains time) : Path.value ray.edge 1 time =
      Pair.scale (factor time) (phase * Path.value actual.2.edge 1 time) := by
    have bounds := unit time inside
    have sourceValue := actual.2.value_eq 1 time
      (source_image_defined quarter index actual time bounds.1 bounds.2)
    have rawValue := ray.value_eq 1 time (ray_defined quarter index time)
    have cleared : phase * Path.value actual.2.edge 1 time =
        Pair.scale (denominator time) (ray.position 1 time) := by
      rewrite [sourceValue, Pair.mul_scale, (products time bounds.1 bounds.2).2, Pair.scale_scale]
      rfl
    rewrite [cleared, Pair.scale_scale, rawValue]
    apply congrArg (fun value : Rational => Pair.scale value (ray.position 1 time))
    have scalar : factor time * denominator time = (((rays quarter).get index).1.denominatorAt time).normSq := by
      change (((rays quarter).get index).1.denominatorAt time).normSq * (denominator time)⁻¹ * denominator time = _
      rewrite [Fraction.mul_assoc,
        Fraction.Field.inv_mul_cancel _ (denominatorPositive time inside).ne']
      exact Fraction.Field.mul_one_direct _
    exact scalar.symm
  have readings := scan.similarity_readings last interval proper phase (exterior_phase_nonzero quarter side)
    factor positive values
  exact ⟨readings.1, readings.2.1⟩

open Purelib.Data.Vector (DependentVector)

/-- The exact ray-edge cast preserves the complete original chronological word lift. -/
private theorem rayScan_turn (quarter : Quadrant) (index : Fin 6) :
    (rayScan quarter index).traversal.turn = TangentWord.turn quarter index := by
  have retained : (TangentWord.comparison quarter index).traversal.turn = TangentWord.turn quarter index := rfl
  exact (Comparison.cast_turn (ray_edge quarter index).symm (TangentWord.comparison quarter index)).trans retained

/-- The actual three phase products and stationary-base similarities calibrate the same six source-coframe lifts.

Every supplied image and comparison remains its own owner. The three
independent phase scans sum to zero by the actual reference triangle,
while the original ray word has its geometrically derived complete turn.
The original chronological occurrence order is retained throughout.
-/
public theorem source_full_turn (quarter : Quadrant) (phase : PhaseRow quarter)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1)) :
    Lifted.sum (by decide) (fun index => (scans.get index).traversal.turn) TangentWord.order =
      Lifted.fullTurn (by decide) := by
  let positive := (by decide : (0 : Fraction.Rational) < 1)
  let phaseTurns : VectorData (Lifted 1) 6 := .cons (phase.scans.get 0).traversal.turn
    (.cons (Lifted.zero positive) (.cons (phase.scans.get 1).traversal.turn
      (.cons (Lifted.zero positive) (.cons (phase.scans.get 2).traversal.turn
        (.cons (Lifted.zero positive) .nil)))))
  have localTurns (index : Fin 6) :
      Lifted.compose (phaseTurns.get index) (scans.get index).traversal.turn =
        (rayScan quarter index).traversal.turn := by
    have cases : ∀ index : Fin 6, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5 := by decide
    rcases cases index with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (side_readings quarter phase 0 (images.get 0) (scans.get 0)).1
    · exact (Lifted.zero_compose positive _).trans
        (exterior_readings quarter 0 (images.get 1) (scans.get 1)).1.symm
    · exact (side_readings quarter phase 1 (images.get 2) (scans.get 2)).1
    · exact (Lifted.zero_compose positive _).trans
        (exterior_readings quarter 1 (images.get 3) (scans.get 3)).1.symm
    · exact (side_readings quarter phase 2 (images.get 4) (scans.get 4)).1
    · exact (Lifted.zero_compose positive _).trans
        (exterior_readings quarter 2 (images.get 5) (scans.get 5)).1.symm
  have interleaved (first middle last : Lifted 1) :
      Lifted.sum positive ((.cons first (.cons (Lifted.zero positive)
        (.cons middle (.cons (Lifted.zero positive) (.cons last (.cons (Lifted.zero positive) .nil)))))) :
          VectorData (Lifted 1) 6).get
          TangentWord.order = Lifted.compose first (Lifted.compose middle last) := by
    change Lifted.compose first (Lifted.compose (Lifted.zero positive) (Lifted.compose middle
      (Lifted.compose (Lifted.zero positive) (Lifted.compose last
        (Lifted.compose (Lifted.zero positive) (Lifted.zero positive)))))) = _
    rewrite [Lifted.zero_compose, Lifted.zero_compose, Lifted.zero_compose, Lifted.compose_zero]
    rfl
  have phaseZero : Lifted.sum positive phaseTurns.get TangentWord.order = Lifted.zero positive :=
    (interleaved (phase.scans.get 0).traversal.turn (phase.scans.get 1).traversal.turn
      (phase.scans.get 2).traversal.turn).trans
        (phase_readings quarter (caches.2.get quarter) phase.source phase.columns phase.edges phase.scans).2.1
  calc
    _ = Lifted.compose (Lifted.zero positive)
        (Lifted.sum positive (fun index => (scans.get index).traversal.turn) TangentWord.order) :=
      (Lifted.zero_compose positive _).symm
    _ = Lifted.compose (Lifted.sum positive phaseTurns.get TangentWord.order)
        (Lifted.sum positive (fun index => (scans.get index).traversal.turn) TangentWord.order) :=
      congrArg (fun left => Lifted.compose left
        (Lifted.sum positive (fun index => (scans.get index).traversal.turn) TangentWord.order)) phaseZero.symm
    _ = Lifted.sum positive
        (fun index => Lifted.compose (phaseTurns.get index) (scans.get index).traversal.turn) TangentWord.order :=
      (Lifted.sum_compose positive _ _ _).symm
    _ = Lifted.sum positive (fun index => (rayScan quarter index).traversal.turn) TangentWord.order :=
      Lifted.sum_congr positive _ _ _ (fun index _ => localTurns index)
    _ = Lifted.sum positive (TangentWord.turn quarter) TangentWord.order :=
      Lifted.sum_congr positive _ _ _ (fun index _ => rayScan_turn quarter index)
    _ = _ := TangentWord.full_turn quarter

open Purelib.Geometry.Rational.Plane.Turn.Path (Sample)

/-- Read the first column of the same retained quadrant expression bank at its actual native base point. -/
private def columnAt (quarter : Quadrant) (point : Point Rational) : Pair Rational 1 :=
  let row := caches.2.get quarter
  ⟨((row.expressions.first.get 0).get 0).eval (Point.environment point),
    ((row.expressions.first.get 0).get 1).eval (Point.environment point)⟩

/-- The retained Jacobian column is nonzero at every admitted point of its actual reference triangle. -/
private theorem columnAt_nonzero (quarter : Quadrant) (point : Point Rational)
    (inside : Sector.Triangle.Contains quarter point) : columnAt quarter point ≠ 0 := by
  intro zero
  have bound := column_norm_lower quarter (caches.2.get quarter) point inside
  have real : (((caches.2.get quarter).expressions.first.get 0).get 0).eval (Point.environment point) = 0 :=
    congrArg Pair.re zero
  have imaginary : (((caches.2.get quarter).expressions.first.get 0).get 1).eval (Point.environment point) = 0 :=
    congrArg Pair.im zero
  rewrite [real, imaginary, show (0 : Rational) ^ 2 + 0 ^ 2 = 0 by ring1] at bound
  exact (by decide : ¬ (1 / 16 : Rational) ≤ 0) bound

/-- Normalize only the same actual first-column value along an admitted original chronological base. -/
private def columnDirection (quarter : Quadrant) (index : Fin 6) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) : Direction 1 :=
  Direction.ofPair (columnAt quarter (((positionMaps quarter).1.get index).eval (⟨time, 0⟩ : Point Rational)))
    (columnAt_nonzero quarter _ (native_inside quarter index time lower upper))

/-- Actual pointwise products determine the two original samples' direction product without replacing either sample. -/
private theorem sample_product (quarter : Quadrant) (index : Fin 6) (actual : Image quarter index false)
    {sourceTime rawTime : Rational} (source : Sample actual.2.edge 1 sourceTime)
    (raw : Sample ((rays quarter).get index).2.edge 1 rawTime) (same : sourceTime = rawTime)
    (lower : 0 ≤ rawTime) (upper : rawTime ≤ 1) :
    raw.direction = Direction.multiply (by decide) (columnDirection quarter index rawTime lower upper)
      source.direction := by
  cases same
  let ray := ((rays quarter).get index).2
  let point := ((positionMaps quarter).1.get index).eval (⟨sourceTime, 0⟩ : Point Rational)
  let phase := columnAt quarter point
  let amount := (caches.2.get quarter).pullback.source.xx.eval (Point.environment point)
  let sourceScale := (actual.1.horizontal.curve.denominatorAt sourceTime).normSq
  let rawScale := (((rays quarter).get index).1.denominatorAt sourceTime).normSq
  have product := image_product quarter index actual sourceTime lower upper
  change 0 < amount ∧ phase * actual.2.position 1 sourceTime = Pair.scale amount (ray.position 1 sourceTime) at product
  have phaseNonzero : phase ≠ 0 := columnAt_nonzero quarter point (native_inside quarter index sourceTime lower upper)
  have sourceValue := actual.2.value_eq 1 sourceTime (source_image_defined quarter index actual sourceTime lower upper)
  have rawValue := ray.value_eq 1 sourceTime (ray_defined quarter index sourceTime)
  have pointNonzero : ray.position 1 sourceTime ≠ 0 := by
    intro zero
    apply raw.nonzero
    apply rawValue.trans
    rewrite [zero]
    apply Pair.ext
    · simp only [Pair.scale, Pair.zero_re, Fraction.Field.mul_zero_direct, -eq_self, -iff_self]
      rfl
    · simp only [Pair.scale, Pair.zero_im, Fraction.Field.mul_zero_direct, -eq_self, -iff_self]
      rfl
  have sourcePositive : 0 < sourceScale :=
    actual.2.scale_positive sourceTime (source_image_defined quarter index actual sourceTime lower upper)
  have rawPositive : 0 < rawScale := ray.scale_positive sourceTime (ray_defined quarter index sourceTime)
  have cleared : phase * Path.value actual.2.edge 1 sourceTime =
      Pair.scale (sourceScale * amount) (ray.position 1 sourceTime) := by
    rewrite [sourceValue, Pair.mul_scale, product.2, Pair.scale_scale]
    rfl
  have productNonzero := Pair.mul_ne_zero_of_pos_parameter (by decide : (0 : Rational) < 1)
    phase (Path.value actual.2.edge 1 sourceTime) phaseNonzero source.nonzero
  have normalized : Direction.ofPair (phase * Path.value actual.2.edge 1 sourceTime) productNonzero =
      Direction.ofPair (Path.value ray.edge 1 sourceTime) raw.nonzero := by
    apply Direction.ext
    change Direction.normalizedPair (phase * Path.value actual.2.edge 1 sourceTime) =
      Direction.normalizedPair (Path.value ray.edge 1 sourceTime)
    rewrite [cleared, rawValue]
    exact congrArg Direction.value
      ((Direction.ofPair_scale _ (Arithmetic.mul_pos_direct sourcePositive product.1) _ pointNonzero).trans
        (Direction.ofPair_scale _ rawPositive _ pointNonzero).symm)
  exact raw.direction_eq.symm.trans (normalized.symm.trans
    ((Direction.ofPair_mul (by decide) phase (Path.value actual.2.edge 1 sourceTime)
      phaseNonzero source.nonzero).symm.trans
        (congrArg (Direction.multiply (by decide) (Direction.ofPair phase phaseNonzero)) source.direction_eq)))

/-- Equal original native bases give equal normalizations of their same retained Jacobian columns. -/
private theorem columnDirection_of_base_eq (quarter : Quadrant) (first last : Fin 6) (firstTime lastTime : Rational)
    (firstLower : 0 ≤ firstTime) (firstUpper : firstTime ≤ 1) (lastLower : 0 ≤ lastTime) (lastUpper : lastTime ≤ 1)
    (same : ((positionMaps quarter).1.get first).eval (⟨firstTime, 0⟩ : Point Rational) =
      ((positionMaps quarter).1.get last).eval (⟨lastTime, 0⟩ : Point Rational)) :
    columnDirection quarter first firstTime firstLower firstUpper =
      columnDirection quarter last lastTime lastLower lastUpper := by
  apply Direction.ext
  change Direction.normalizedPair (columnAt quarter _) = Direction.normalizedPair (columnAt quarter _)
  exact congrArg (fun point => Direction.normalizedPair (columnAt quarter point)) same

/-- Both retained endpoint samples read the actual first-column product at their original unit boundary positions. -/
private theorem endpoint_products (quarter : Quadrant) (index : Fin 6) (actual : Image quarter index false)
    (scan : Comparison actual.2.edge 1) :
    (rayScan quarter index).traversal.initial.direction =
        Direction.multiply (by decide) (columnDirection quarter index 0 (by decide) (by decide))
          scan.traversal.initial.direction ∧
      (rayScan quarter index).traversal.terminal.direction =
        Direction.multiply (by decide) (columnDirection quarter index 1 (by decide) (by decide))
          scan.traversal.terminal.direction := by
  let raw := rayScan quarter index
  let ray := ((rays quarter).get index).2
  have sourceUnit := unit_scan_interval scan actual.2.edge_start actual.2.edge_stop
  have rawUnit := unit_scan_interval raw ray.edge_start ray.edge_stop
  have sourceLower : scan.interval.lower = 0 := congrArg Interval.Bounds.lower sourceUnit
  have sourceUpper : scan.interval.upper = 1 := congrArg Interval.Bounds.upper sourceUnit
  have rawLower : raw.interval.lower = 0 := congrArg Interval.Bounds.lower rawUnit
  have rawUpper : raw.interval.upper = 1 := congrArg Interval.Bounds.upper rawUnit
  have firstLower : 0 ≤ raw.interval.lower := rawLower.symm.le
  have firstUpper : raw.interval.lower ≤ 1 := rawLower.le.trans (by decide)
  have lastLower : 0 ≤ raw.interval.upper := (by decide : (0 : Rational) ≤ 1).trans rawUpper.symm.le
  have lastUpper : raw.interval.upper ≤ 1 := rawUpper.le
  have first := sample_product quarter index actual scan.traversal.initial raw.traversal.initial
    (sourceLower.trans rawLower.symm) firstLower firstUpper
  have last := sample_product quarter index actual scan.traversal.terminal raw.traversal.terminal
    (sourceUpper.trans rawUpper.symm) lastLower lastUpper
  have initialColumn := columnDirection_of_base_eq quarter index index raw.interval.lower 0
    firstLower firstUpper (by decide) (by decide)
    (congrArg (fun time => ((positionMaps quarter).1.get index).eval (⟨time, 0⟩ : Point Rational)) rawLower)
  have terminalColumn := columnDirection_of_base_eq quarter index index raw.interval.upper 1
    lastLower lastUpper (by decide) (by decide)
    (congrArg (fun time => ((positionMaps quarter).1.get index).eval (⟨time, 0⟩ : Point Rational)) rawUpper)
  exact ⟨first.trans (congrArg (fun column => Direction.multiply (by decide) column scan.traversal.initial.direction)
    initialColumn), last.trans
      (congrArg (fun column => Direction.multiply (by decide) column scan.traversal.terminal.direction) terminalColumn)⟩

open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

/-- The six original native base maps meet at their actual chronological reference vertices. -/
private theorem base_meetings (quarter : Quadrant) :
    ((positionMaps quarter).1.get 0).eval (⟨1, 0⟩ : Point Rational) =
        ((positionMaps quarter).1.get 1).eval (⟨0, 0⟩ : Point Rational) ∧
      ((positionMaps quarter).1.get 1).eval (⟨1, 0⟩ : Point Rational) =
        ((positionMaps quarter).1.get 2).eval (⟨0, 0⟩ : Point Rational) ∧
      ((positionMaps quarter).1.get 2).eval (⟨1, 0⟩ : Point Rational) =
        ((positionMaps quarter).1.get 3).eval (⟨0, 0⟩ : Point Rational) ∧
      ((positionMaps quarter).1.get 3).eval (⟨1, 0⟩ : Point Rational) =
        ((positionMaps quarter).1.get 4).eval (⟨0, 0⟩ : Point Rational) ∧
      ((positionMaps quarter).1.get 4).eval (⟨1, 0⟩ : Point Rational) =
        ((positionMaps quarter).1.get 5).eval (⟨0, 0⟩ : Point Rational) ∧
      ((positionMaps quarter).1.get 5).eval (⟨1, 0⟩ : Point Rational) =
        ((positionMaps quarter).1.get 0).eval (⟨0, 0⟩ : Point Rational) := by
  have first : Sector.Triangle.parameterize quarter 1 0 = Quadrant.axis quarter := by
    apply Point.ext <;> dsimp only [Sector.Triangle.parameterize, Point.Affine.affineCombinationThree] <;> ring1
  have middle : Sector.Triangle.parameterize quarter 0 1 = Quadrant.axis (Quadrant.next quarter) := by
    apply Point.ext <;> dsimp only [Sector.Triangle.parameterize, Point.Affine.affineCombinationThree] <;> ring1
  have last : Sector.Triangle.parameterize quarter 0 0 = (⟨0, 0⟩ : Point Rational) := by
    apply Point.ext <;> dsimp only [Sector.Triangle.parameterize, Point.Affine.affineCombinationThree] <;> ring1
  have meeting (left right : Fin 6) (same : (nativePoints quarter 1).get left = (nativePoints quarter 0).get right) :
      ((positionMaps quarter).1.get left).eval (⟨1, 0⟩ : Point Rational) =
        ((positionMaps quarter).1.get right).eval (⟨0, 0⟩ : Point Rational) :=
    (position_maps quarter left 1).2.2.1.trans (same.trans (position_maps quarter right 0).2.2.1.symm)
  exact ⟨meeting 0 1 first, meeting 1 2 first.symm, meeting 2 3 middle,
    meeting 3 4 middle.symm, meeting 4 5 last, meeting 5 0 last.symm⟩

/-- The original ray meetings and same-base first-column products force the actual source image endpoint meetings. -/
public theorem source_direction_meetings (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1)) :
    (scans.get 0).traversal.terminal.direction = (scans.get 1).traversal.initial.direction ∧
      (scans.get 1).traversal.terminal.direction = (scans.get 2).traversal.initial.direction ∧
      (scans.get 2).traversal.terminal.direction = (scans.get 3).traversal.initial.direction ∧
      (scans.get 3).traversal.terminal.direction = (scans.get 4).traversal.initial.direction ∧
      (scans.get 4).traversal.terminal.direction = (scans.get 5).traversal.initial.direction ∧
      (scans.get 5).traversal.terminal.direction = (scans.get 0).traversal.initial.direction := by
  have initial (index : Fin 6) : (rayScan quarter index).traversal.initial.direction =
      TangentWord.initial quarter index :=
    Comparison.cast_initial_direction (TangentWord.comparison quarter index) (ray_edge quarter index).symm
  have terminal (index : Fin 6) : (rayScan quarter index).traversal.terminal.direction =
      TangentWord.terminal quarter index :=
    Comparison.cast_terminal_direction (TangentWord.comparison quarter index) (ray_edge quarter index).symm
  have retained (left right : Fin 6)
      (same : TangentWord.terminal quarter left = TangentWord.initial quarter right) :
      (rayScan quarter left).traversal.terminal.direction = (rayScan quarter right).traversal.initial.direction :=
    (terminal left).trans (same.trans (initial right).symm)
  have meeting (left right : Fin 6)
      (raw : (rayScan quarter left).traversal.terminal.direction =
        (rayScan quarter right).traversal.initial.direction)
      (base : ((positionMaps quarter).1.get left).eval (⟨1, 0⟩ : Point Rational) =
        ((positionMaps quarter).1.get right).eval (⟨0, 0⟩ : Point Rational)) :
      (scans.get left).traversal.terminal.direction = (scans.get right).traversal.initial.direction := by
    have first := endpoint_products quarter left (images.get left) (scans.get left)
    have last := endpoint_products quarter right (images.get right) (scans.get right)
    have column := columnDirection_of_base_eq quarter left right 1 0
      (by decide) (by decide) (by decide) (by decide) base
    apply Direction.multiply_left_cancel (by decide) (columnDirection quarter left 1 (by decide) (by decide))
    exact first.2.symm.trans (raw.trans (last.1.trans
      (congrArg (fun phase => Direction.multiply (by decide) phase (scans.get right).traversal.initial.direction)
        column.symm)))
  have raw := TangentWord.direction_meetings quarter
  have base := base_meetings quarter
  exact ⟨meeting 0 1 (retained 0 1 raw.1) base.1,
    meeting 1 2 (retained 1 2 raw.2.1) base.2.1,
    meeting 2 3 (retained 2 3 raw.2.2.1) base.2.2.1,
    meeting 3 4 (retained 3 4 raw.2.2.2.1) base.2.2.2.1,
    meeting 4 5 (retained 4 5 raw.2.2.2.2.1) base.2.2.2.2.1,
    meeting 5 0 (retained 5 0 raw.2.2.2.2.2) base.2.2.2.2.2⟩

/-- The independently retained source image samples form the same closed chronological six-occurrence path. -/
public theorem source_closed_path (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1)) :
    PathEndpoints (fun index => (scans.get index).traversal.initial.direction)
      (fun index => (scans.get index).traversal.terminal.direction) TangentWord.order
      (scans.get 0).traversal.initial.direction (scans.get 0).traversal.initial.direction := by
  have joined := source_direction_meetings quarter images scans
  apply PathEndpoints.cons
  apply PathEndpoints.castStart joined.1.symm
  apply PathEndpoints.cons
  apply PathEndpoints.castStart joined.2.1.symm
  apply PathEndpoints.cons
  apply PathEndpoints.castStart joined.2.2.1.symm
  apply PathEndpoints.cons
  apply PathEndpoints.castStart joined.2.2.2.1.symm
  apply PathEndpoints.cons
  apply PathEndpoints.castStart joined.2.2.2.2.1.symm
  apply PathEndpoints.cons
  exact PathEndpoints.castFinish joined.2.2.2.2.2 (PathEndpoints.nil _)

/-- The independent full lift and actual endpoint incidence give the same source-coframe crossing fold one. -/
public theorem source_count_one (quarter : Quadrant) (phase : PhaseRow quarter)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1)) :
    (TangentWord.order.map (fun index => (scans.get index).traversal.crossings)).foldl Int.add 0 = 1 := by
  have counted := Comparison.sum_winding_of_path (fun index => scans.get index)
    (by decide) TangentWord.order (source_closed_path quarter images scans)
  have lifted := congrArg Lifted.winding (source_full_turn quarter phase images scans)
  have same : Direction.branchCarry (scans.get 0).traversal.initial.direction
      (scans.get 0).traversal.initial.direction = 0 := by
    have actual := Direction.carry_one_right (by decide : (0 : Rational) < 1)
      (scans.get 0).traversal.initial.direction
    change Direction.branchCarry (scans.get 0).traversal.initial.direction
      (Direction.multiply (by decide) (scans.get 0).traversal.initial.direction Direction.one) = 0 at actual
    rewrite [Direction.multiply_one] at actual
    exact actual
  rewrite [same] at counted
  change (Lifted.sum (by decide) (fun index => (scans.get index).traversal.turn) TangentWord.order).winding =
    1 at lifted
  omega0

/-- The same original cleared source image word has raw winding four with its exact factor-four normalization. -/
public theorem source_raw_four (quarter : Quadrant) (phase : PhaseRow quarter)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1)) :
    (TangentWord.order.map (fun index => (images.get index).2.edge.doubledWinding)).foldl Int.add 0 = 4 := by
  have raw := Comparison.closed_sum_raw (fun index => scans.get index) TangentWord.order
    (source_closed_path quarter images scans)
  exact raw.trans ((congrArg (fun count : Int => 4 * count)
    (source_count_one quarter phase images scans)).trans (by decide))

open Purelib.Data.List

/-- The same actual target coframe image is the positive spherical density times its retained original ray. -/
private theorem target_image_position (quarter : Quadrant) (index : Fin 6) (actual : Image quarter index true)
    (time : Rational) :
    let point := ((positionMaps quarter).2.get index).eval (⟨time, 0⟩ : Point Rational)
    actual.1.horizontal.curve.denominatorAt time ≠ 0 ∧
      actual.2.position 1 time = Pair.scale (Stereographic.density.eval (Point.environment point))
        (((rays quarter).get index).2.position 1 time) := by
  intro point
  let position := (positionMaps quarter).2.get index
  let admitted := Stereographic.metric_admitted point
  let data := Field.Differential.ofPoint metricPartials point admitted
  let frame := Stereographic.densityFactor.frame data
  have original : (matrices quarter).2.get index = Matrix.map
      (fun coefficient => coefficient.compose (Point.environment position))
      (DeterminantFactor.frameExpressions Stereographic.metric Stereographic.density) :=
    (target_matrix quarter index).trans (congrArg
      (fun matrix => Matrix.map (fun coefficient => coefficient.compose (Point.environment position)) matrix)
      caches.1.property)
  have read := Prepared.MatrixImage.canonical_frame_position
    (DeterminantFactor.On.ofFactor Stereographic.densityFactor (fun _ => True))
    ((rays quarter).get index).2 position original actual.1 actual.2 time (ray_defined quarter index time)
    (position_maps quarter index time).2.1 admitted True.intro data
    (Stereographic.density.eval (Point.environment point)) rfl
    (Stereographic.densityFactor.parameterMap data) rfl frame
  rewrite [Stereographic.densityFactor.frame_matrix_conformal data frame] at read
  refine ⟨read.1, read.2.trans ?_⟩
  apply Pair.ext <;> dsimp only [transform, Matrix.scalarScale, Matrix.identity,
    Pair.scale, Prepared.chartPoint, Prepared.position] <;> ring1

/-- Actual conformal target action preserves every retained raw, cut, endpoint and complete lift reading. -/
private theorem target_readings (quarter : Quadrant) (index : Fin 6) (actual : Image quarter index true)
    (scan : Comparison actual.2.edge 1) :
    let raw := rayScan quarter index
    scan.traversal.initial.direction = raw.traversal.initial.direction ∧
      scan.traversal.terminal.direction = raw.traversal.terminal.direction ∧
      scan.traversal.turn = raw.traversal.turn ∧
      scan.traversal.crossings = raw.traversal.crossings ∧
      actual.2.edge.doubledWinding = ((rays quarter).get index).2.edge.doubledWinding := by
  intro raw
  let ray := ((rays quarter).get index).2
  let point := fun time : Rational => ((positionMaps quarter).2.get index).eval (⟨time, 0⟩ : Point Rational)
  let density := fun time => Stereographic.density.eval (Point.environment (point time))
  let factor := fun time => (actual.1.horizontal.curve.denominatorAt time).normSq * density time *
    ((((rays quarter).get index).1.denominatorAt time).normSq)⁻¹
  have rawUnit := unit_scan_interval raw ray.edge_start ray.edge_stop
  have scanUnit := unit_scan_interval scan actual.2.edge_start actual.2.edge_stop
  have interval : raw.interval = scan.interval := rawUnit.trans scanUnit.symm
  have positive (time : Rational) (_inside : raw.interval.Contains time) : 0 < factor time :=
    Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct
      (actual.2.scale_positive time (target_image_position quarter index actual time).1)
      (Stereographic.densityFactor.density_positive (point time) (Stereographic.metric_admitted _)))
      (Fraction.Order.Field.inv_pos_direct (ray.scale_positive time (ray_defined quarter index time)))
  have values (time : Rational) (_inside : raw.interval.Contains time) : Path.value actual.2.edge 1 time =
      Pair.scale (factor time) (Path.value ray.edge 1 time) := by
    have imageValue := actual.2.value_eq 1 time (target_image_position quarter index actual time).1
    have rayValue := ray.value_eq 1 time (ray_defined quarter index time)
    rewrite [imageValue, (target_image_position quarter index actual time).2, rayValue,
      Pair.scale_scale, Pair.scale_scale]
    apply congrArg (fun amount : Rational => Pair.scale amount (ray.position 1 time))
    change _ = (actual.1.horizontal.curve.denominatorAt time).normSq * density time *
      ((((rays quarter).get index).1.denominatorAt time).normSq)⁻¹ *
        (((rays quarter).get index).1.denominatorAt time).normSq
    rewrite [Fraction.mul_assoc,
      Fraction.Field.inv_mul_cancel _ (ray.scale_positive time (ray_defined quarter index time)).ne']
    exact (Fraction.Field.mul_one_direct _).symm
  have endpoints := raw.directions_eq_of_positive_scale scan interval factor positive values
  exact ⟨endpoints.1, endpoints.2, raw.turn_eq_of_positive_scale scan interval factor positive values,
    raw.crossings_eq_of_positive_scale scan interval factor positive values,
    raw.raw_eq_of_positive_scale scan interval factor positive values⟩

/-- The actual target-coframe word retains the complete lift and both independently computed winding normalizations. -/
private theorem target_word_readings (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index true))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1)) :
    Lifted.sum (by decide) (fun index => (scans.get index).traversal.turn) TangentWord.order =
        Lifted.fullTurn (by decide) ∧
      (TangentWord.order.map (fun index => (scans.get index).traversal.crossings)).foldl Int.add 0 = 1 ∧
      (TangentWord.order.map (fun index => (images.get index).2.edge.doubledWinding)).foldl Int.add 0 = 4 := by
  have turns := Lifted.sum_congr (by decide) TangentWord.order
    (fun index => (scans.get index).traversal.turn) (TangentWord.turn quarter)
    (fun index _ => (target_readings quarter index (images.get index) (scans.get index)).2.2.1.trans
      (rayScan_turn quarter index))
  have counts := Map.map_congr_left (values := TangentWord.order) (fun index _ =>
    (target_readings quarter index (images.get index) (scans.get index)).2.2.2.1.trans
      (Comparison.cast_crossings (TangentWord.comparison quarter index) (ray_edge quarter index).symm))
  have raw := Map.map_congr_left (values := TangentWord.order) (fun index _ =>
    (target_readings quarter index (images.get index) (scans.get index)).2.2.2.2.trans
      (congrArg (fun edge => edge.doubledWinding) (ray_edge quarter index)))
  exact ⟨turns.trans (TangentWord.full_turn quarter),
    (congrArg (fun values => values.foldl Int.add 0) counts).trans (TangentWord.count_one quarter),
    (congrArg (fun values => values.foldl Int.add 0) raw).trans (TangentWord.raw_four quarter)⟩

/-- The paid image factories produce both chronological coframe readings with supplied whole-image adoption.

Both image and comparison families are retained once before their entry
readers are used. The shared raw phase family is the original retained
three-scan construction; no additional phase preparation or scan is made.
-/
private theorem prepared_word_readings (quarter : Quadrant)
    (savedSource : Option (DependentVector (fun index : Fin 6 => Image quarter index false)))
    (savedTarget : Option (DependentVector (fun index : Fin 6 => Image quarter index true))) :
    let rows := prepareMatrixRows quarter none
    let sourceImages := prepareImages quarter false rows savedSource
    let targetImages := prepareImages quarter true rows savedTarget
    let sourceScans := DependentVector.ofFn fun index : Fin 6 =>
      prepareSourceComparison quarter index (sourceImages.get index) none
    let targetScans := DependentVector.ofFn fun index : Fin 6 =>
      prepareTargetComparison quarter index (targetImages.get index) none
    Lifted.sum (by decide) (fun index => (sourceScans.get index).traversal.turn) TangentWord.order =
        Lifted.fullTurn (by decide) ∧
      (TangentWord.order.map (fun index => (sourceScans.get index).traversal.crossings)).foldl Int.add 0 = 1 ∧
      (TangentWord.order.map (fun index => (sourceImages.get index).2.edge.doubledWinding)).foldl Int.add 0 = 4 ∧
      Lifted.sum (by decide) (fun index => (targetScans.get index).traversal.turn) TangentWord.order =
        Lifted.fullTurn (by decide) ∧
      (TangentWord.order.map (fun index => (targetScans.get index).traversal.crossings)).foldl Int.add 0 = 1 ∧
      (TangentWord.order.map (fun index => (targetImages.get index).2.edge.doubledWinding)).foldl Int.add 0 = 4 := by
  intro rows sourceImages targetImages sourceScans targetScans
  exact ⟨source_full_turn quarter (phaseRows.get quarter) sourceImages sourceScans,
    source_count_one quarter (phaseRows.get quarter) sourceImages sourceScans,
    source_raw_four quarter (phaseRows.get quarter) sourceImages sourceScans,
    target_word_readings quarter targetImages targetScans⟩

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi
