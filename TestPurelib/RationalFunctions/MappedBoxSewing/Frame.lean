module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing
import Purelib.Geometry.Plane.Metric.Frame
public import Purelib.Geometry.Plane.Metric.Field
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Geometry.Rational.Plane.Turn.Path
import Purelib.Geometry.Rational.Plane.Turn.Direction
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-!
# Actual moving metric frames and the retained independent reference paths

The original example owner is imported with all bodies to use its same private
physical curves, tangent/frame laws and independent reference sample banks.
All original maps, metric differentials, frames and samples remain supplied
owners. No frame, normalization, scanner or source controller is built here.
The conclusions identify actual coordinates and original sample directions;
no source-period, winding, global coverage or Euler balance is inferred.
-/

namespace TestPurelib.RationalFunctions.MappedBoxSewing.Frame

open Purelib.Examples.RationalFunctions.MappedBoxSewing

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric (Gram Field)
open Purelib.Geometry.Rational.Plane
open Point.Vector (transform)

variable (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    {point : Point Rational}
    (point_original : point =
      ⟨(((curves.get 0).get side).point time).re, (((curves.get 0).get side).point time).im⟩)
    {admitted : metric.Admitted point} (data : Field.Differential metric point admitted)

include lower upper point_original

/-- Actual moving-frame coordinates have the same positive density/speed factor as the original reference path. -/
private theorem physical_reference :
    (⟨(transform (movingFrame data).map.matrix
      ⟨(((differentials.get 0).get side).tangent time).re,
        (((differentials.get 0).get side).tangent time).im⟩).x,
      (transform (movingFrame data).map.matrix
      ⟨(((differentials.get 0).get side).tangent time).re,
        (((differentials.get 0).get side).tangent time).im⟩).y⟩ : Pair Rational 1) =
      Pair.scale (metricDensity.eval (Point.environment point) * movingRayFactor side time)
        (Turn.Path.value (movingReferenceEdges.get side) 1 time) := by
  cases point_original
  have actual := congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Pair Rational 1))
    (moving_frame_tangent side time lower upper data)
  change _ = Pair.scale (metricDensity.eval (Point.environment _))
    ((movingScanPreparations.get side).position 1 time) at actual
  rewrite [moving_position_scale side time lower upper] at actual
  exact actual.trans (Pair.scale_scale _ _ _)

omit point_original in
/-- The physical density and actual quotient speed give a strictly positive original reference-ray factor. -/
private theorem physical_scale_positive (domain : metric.Admitted point) :
    0 < metricDensity.eval (Point.environment point) * movingRayFactor side time :=
  Arithmetic.mul_pos_direct
    (metricFactor.density_positive point domain) (moving_ray_positive side time lower upper)

/-- The actual physical frame direction is the direction of the supplied original reference sample.

The sample keeps its own actual normalization cache and zero exclusion.
The equality follows from the genuine physical scale law, rather than a
proposed direction or scanner comparison.
-/
private theorem physical_sample_direction
    (sample : Turn.Path.Sample (movingReferenceEdges.get side) 1 time) :
    Turn.Direction.normalizedPair
      (⟨(transform (movingFrame data).map.matrix
        ⟨(((differentials.get 0).get side).tangent time).re,
          (((differentials.get 0).get side).tangent time).im⟩).x,
        (transform (movingFrame data).map.matrix
        ⟨(((differentials.get 0).get side).tangent time).re,
          (((differentials.get 0).get side).tangent time).im⟩).y⟩ : Pair Rational 1) = sample.direction.value := by
  rewrite [physical_reference side time lower upper point_original data]
  have same := congrArg Turn.Direction.value (Turn.Direction.ofPair_scale
    (metricDensity.eval (Point.environment point) * movingRayFactor side time)
    (physical_scale_positive side time lower upper (point := point) admitted)
    (Turn.Path.value (movingReferenceEdges.get side) 1 time) sample.nonzero)
  exact same.trans (congrArg Turn.Direction.value sample.direction_eq)

/-- The two actual canonical frame readings compose to the same independently retained polynomial reference.

The supplied coordinate frame reads the actual moving axis and physical
tangent. Original metric-turn composition derives its additional first
metric coefficient, and the physical frame/reference law supplies the same
original density and speed factors. No frame or chart is reconstructed.
-/
private theorem canonical_product_reference
    (coordinate : Gram.Frame data.form (metricFactor.parameterMap data) (⟨1, 0⟩ : Point Rational)) :
    (⟨(transform coordinate.map.matrix (movingAxis point)).x,
      (transform coordinate.map.matrix (movingAxis point)).y⟩ : Pair Rational 1).conjugate *
      ⟨(transform coordinate.map.matrix
        ⟨(((differentials.get 0).get side).tangent time).re,
          (((differentials.get 0).get side).tangent time).im⟩).x,
        (transform coordinate.map.matrix
        ⟨(((differentials.get 0).get side).tangent time).re,
          (((differentials.get 0).get side).tangent time).im⟩).y⟩ =
      Pair.scale (data.form.matrix.a *
        (metricDensity.eval (Point.environment point) * movingRayFactor side time))
        (Turn.Path.value (movingReferenceEdges.get side) 1 time) := by
  have original := coordinate.conjugate_coordinates (movingFrame data)
    ⟨(((differentials.get 0).get side).tangent time).re,
      (((differentials.get 0).get side).tangent time).im⟩
  rewrite [physical_reference side time lower upper point_original data] at original
  exact original.trans (Pair.scale_scale _ _ _)

omit point_original in
/-- Every factor in the actual canonical-product reference reading is positive on the original admitted side. -/
private theorem canonical_product_scale_positive :
    0 < data.form.matrix.a * (metricDensity.eval (Point.environment point) * movingRayFactor side time) :=
  Arithmetic.mul_pos_direct data.positive.1
    (physical_scale_positive side time lower upper (point := point) admitted)

/-- The genuine canonical-frame product has the direction of the same supplied original reference sample. -/
private theorem canonical_product_sample_direction
    (coordinate : Gram.Frame data.form (metricFactor.parameterMap data) (⟨1, 0⟩ : Point Rational))
    (sample : Turn.Path.Sample (movingReferenceEdges.get side) 1 time) :
    Turn.Direction.normalizedPair
      ((⟨(transform coordinate.map.matrix (movingAxis point)).x,
        (transform coordinate.map.matrix (movingAxis point)).y⟩ : Pair Rational 1).conjugate *
        ⟨(transform coordinate.map.matrix
          ⟨(((differentials.get 0).get side).tangent time).re,
            (((differentials.get 0).get side).tangent time).im⟩).x,
          (transform coordinate.map.matrix
          ⟨(((differentials.get 0).get side).tangent time).re,
            (((differentials.get 0).get side).tangent time).im⟩).y⟩) = sample.direction.value := by
  rewrite [canonical_product_reference side time lower upper point_original data coordinate]
  have same := congrArg Turn.Direction.value (Turn.Direction.ofPair_scale
    (data.form.matrix.a * (metricDensity.eval (Point.environment point) * movingRayFactor side time))
    (canonical_product_scale_positive side time lower upper data)
    (Turn.Path.value (movingReferenceEdges.get side) 1 time) sample.nonzero)
  exact same.trans (congrArg Turn.Direction.value sample.direction_eq)

/-- The original independent initial scan sample reads the actual physical moving-frame direction.

The supplied time is the retained comparison's original initial occurrence.
Its exact time equation only transports that same physical point/cache index;
no endpoint direction or scan equality is supplied.
-/
private theorem initial_direction (original : time = (movingReferenceComparisons.get side).interval.lower) :
    Turn.Direction.normalizedPair
      (⟨(transform (movingFrame data).map.matrix
        ⟨(((differentials.get 0).get side).tangent time).re,
          (((differentials.get 0).get side).tangent time).im⟩).x,
        (transform (movingFrame data).map.matrix
        ⟨(((differentials.get 0).get side).tangent time).re,
          (((differentials.get 0).get side).tangent time).im⟩).y⟩ : Pair Rational 1) =
      (movingReferenceComparisons.get side).traversal.initial.direction.value := by
  cases original
  exact physical_sample_direction side _ lower upper point_original data
    (movingReferenceComparisons.get side).traversal.initial

/-- The actual retained terminal scan sample reads the same canonical-frame product's terminal direction. -/
private theorem terminal_product_direction
    (coordinate : Gram.Frame data.form (metricFactor.parameterMap data) (⟨1, 0⟩ : Point Rational))
    (original : time = (movingReferenceComparisons.get side).interval.upper) :
    Turn.Direction.normalizedPair
      ((⟨(transform coordinate.map.matrix (movingAxis point)).x,
        (transform coordinate.map.matrix (movingAxis point)).y⟩ : Pair Rational 1).conjugate *
        ⟨(transform coordinate.map.matrix
          ⟨(((differentials.get 0).get side).tangent time).re,
            (((differentials.get 0).get side).tangent time).im⟩).x,
          (transform coordinate.map.matrix
          ⟨(((differentials.get 0).get side).tangent time).re,
            (((differentials.get 0).get side).tangent time).im⟩).y⟩) =
      (movingReferenceComparisons.get side).traversal.terminal.direction.value := by
  cases original
  exact canonical_product_sample_direction side _ lower upper point_original data coordinate
    (movingReferenceComparisons.get side).traversal.terminal

end TestPurelib.RationalFunctions.MappedBoxSewing.Frame
