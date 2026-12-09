module

import Purelib.RationalFunctions.Curve.Turning
import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Tactic.Ring
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Data.Rat.Fraction.Order.Field
public import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
public import Purelib.Geometry.Plane.Metric.Connection.Frame
import Purelib.RationalFunctions.Curve.Turning.Map.Differential
import Purelib.RationalFunctions.Multivariate.Identity
import Purelib.RationalFunctions.Multivariate.Composition

/-!
# Whole-path readings across retained metric frames

Two original quotient preparations retain their own differentials, cleared
edges, whole-path comparisons, endpoint samples and cut conventions. The
actual source-to-target frame product identifies their normalized coordinate
paths pointwise. Their two denominator quadrances then derive positive
scaling before either full-turn or raw reading is compared.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn.Path (value)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)

variable {parameter sourceStart sourceStop targetStart targetStop : Rational}
  {sourceCurve targetCurve : RationalCurve} {sourceForm targetForm : Gram Rational}
  {sourceChange : Pair.ParameterMap Rational sourceForm.determinant parameter}
  {targetChange : Pair.ParameterMap Rational targetForm.determinant parameter}
  {sourceAxis targetAxis : Point Rational}
  {sourceFrame : Gram.Frame sourceForm sourceChange sourceAxis}
  {targetFrame : Gram.Frame targetForm targetChange targetAxis}

/-- Actual frame transport gives the two cleared paths a positive ratio in their same original coordinate convention.

The original transition retains its target inverse and source product.
Both curve readbacks concern those exact frame matrices on the actual
transported vectors. The conclusion uses their genuine denominator
quadrances; it does not rotate the cut or identify paths from endpoints.
-/
theorem frame_transition_value (first : Prepared sourceCurve sourceStart sourceStop)
    (second : Prepared targetCurve targetStart targetStop) (transition : Gram.Frame.Transition sourceFrame targetFrame)
    (time : Rational) (sourceVector targetVector : Point Rational)
    (transported : targetVector = Point.Vector.transform transition.map.matrix sourceVector)
    (sourceReading : first.position parameter time =
      (let point := Point.Vector.transform sourceFrame.map.matrix sourceVector;
        (⟨point.x, point.y⟩ : Pair Rational parameter)))
    (targetReading : second.position parameter time =
      (let point := Point.Vector.transform targetFrame.map.matrix targetVector;
        (⟨point.x, point.y⟩ : Pair Rational parameter)))
    (sourceDefined : sourceCurve.denominatorAt time ≠ 0) (targetDefined : targetCurve.denominatorAt time ≠ 0) :
    let ratio := (targetCurve.denominatorAt time).normSq / (sourceCurve.denominatorAt time).normSq
    0 < ratio ∧ value second.edge parameter time = Pair.scale ratio (value first.edge parameter time) := by
  intro ratio
  have sourcePositive := first.scale_positive time sourceDefined
  have targetPositive := second.scale_positive time targetDefined
  have coordinates := Gram.Frame.transition_coordinates sourceFrame targetFrame
    transition.inverseTarget transition.inverse_eq transition.map transition.map_eq sourceVector
  have same := (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational parameter))
    ((congrArg (Point.Vector.transform targetFrame.map.matrix) transported).trans coordinates))
  have positions : second.position parameter time = first.position parameter time :=
    targetReading.trans (same.trans sourceReading.symm)
  refine ⟨Field.div_pos_direct targetPositive sourcePositive, ?_⟩
  rewrite [first.value_eq parameter time sourceDefined, second.value_eq parameter time targetDefined,
    positions, Pair.scale_scale, Fraction.Field.div_mul_cancel_of_ne _ _ sourcePositive.ne']
  rfl

/-- Two retained independent scans agree in full turn and raw index under actual whole-path frame-coordinate transport.

Each comparison keeps its own cover, zero-exclusion and endpoint caches.
The physical vector relation and original frame-coordinate readings hold
over the same actual interval, deriving positive scaling in one common
parameter and axis convention. No turn, crossing or correction equality
is supplied; arbitrary moving-axis paths require their actual transport
geometry or retain their computed branch corrections separately.
-/
theorem frame_transition_readings (first : Prepared sourceCurve sourceStart sourceStop)
    (second : Prepared targetCurve targetStart targetStop) (transition : Gram.Frame.Transition sourceFrame targetFrame)
    (sourceComparison : Comparison first.edge parameter) (targetComparison : Comparison second.edge parameter)
    (interval : sourceComparison.interval = targetComparison.interval)
    (sourceVector targetVector : Rational → Point Rational)
    (transported : ∀ time, targetComparison.interval.Contains time →
      targetVector time = Point.Vector.transform transition.map.matrix (sourceVector time))
    (sourceReading : ∀ time, targetComparison.interval.Contains time → first.position parameter time =
      (let point := Point.Vector.transform sourceFrame.map.matrix (sourceVector time);
        (⟨point.x, point.y⟩ : Pair Rational parameter)))
    (targetReading : ∀ time, targetComparison.interval.Contains time → second.position parameter time =
      (let point := Point.Vector.transform targetFrame.map.matrix (targetVector time);
        (⟨point.x, point.y⟩ : Pair Rational parameter)))
    (sourceDefined : ∀ time, targetComparison.interval.Contains time → sourceCurve.denominatorAt time ≠ 0)
    (targetDefined : ∀ time, targetComparison.interval.Contains time → targetCurve.denominatorAt time ≠ 0) :
    targetComparison.traversal.turn = sourceComparison.traversal.turn ∧
      second.edge.doubledWinding = first.edge.doubledWinding := by
  let ratio := fun time => (targetCurve.denominatorAt time).normSq / (sourceCurve.denominatorAt time).normSq
  have geometric (time : Rational) (inside : targetComparison.interval.Contains time) :
      0 < ratio time ∧ value second.edge parameter time = Pair.scale (ratio time) (value first.edge parameter time) :=
    first.frame_transition_value second transition time (sourceVector time) (targetVector time)
      (transported time inside) (sourceReading time inside) (targetReading time inside)
      (sourceDefined time inside) (targetDefined time inside)
  exact ⟨sourceComparison.turn_eq_of_positive_scale targetComparison interval ratio
    (fun time inside => (geometric time (interval ▸ inside)).1)
      (fun time inside => (geometric time (interval ▸ inside)).2),
    sourceComparison.raw_eq_of_positive_scale targetComparison interval ratio
      (fun time inside => (geometric time (interval ▸ inside)).1)
      (fun time inside => (geometric time (interval ▸ inside)).2)⟩

/-- A supplied first-axis metric frame gives the true clearing ratio from original coordinates to a quotient path.

The original polynomial path retains its supplied positive coordinate
clearing. The target's own denominator domain derives the other clearing
factor from its actual preparation. The frame and parameter map remain
original operands; no inverse or replacement preparation is constructed.
-/
theorem positive_frame_value {edge : PolynomialEdge}
    (second : Prepared targetCurve targetStart targetStop) (form : Gram Rational)
    (change : Pair.ParameterMap Rational form.determinant parameter)
    (frame : Gram.Frame form change (⟨1, 0⟩ : Point Rational))
    (time : Rational) (vector : Point Rational) (clearing factor : Rational)
    (clearingPositive : 0 < clearing) (factorPositive : 0 < factor)
    (sourceReading : value edge parameter time = Pair.scale clearing
      (⟨vector.x, vector.y⟩ : Pair Rational parameter))
    (targetReading : second.position parameter time = Pair.scale factor
      ⟨(Point.Vector.transform frame.map.matrix vector).x, (Point.Vector.transform frame.map.matrix vector).y⟩)
    (targetDefined : targetCurve.denominatorAt time ≠ 0) :
    let ratio := (targetCurve.denominatorAt time).normSq * factor / clearing
    0 < ratio ∧ value second.edge parameter time = Pair.scale ratio
      ⟨form.matrix.a * (value edge parameter time).re + form.matrix.b * (value edge parameter time).im,
        change.factor * (value edge parameter time).im⟩ := by
  intro ratio
  have targetPositive := second.scale_positive time targetDefined
  have linear : (⟨form.matrix.a * (value edge parameter time).re + form.matrix.b * (value edge parameter time).im,
      change.factor * (value edge parameter time).im⟩ : Pair Rational parameter) =
      Pair.scale clearing ⟨(Point.Vector.transform frame.map.matrix vector).x,
        (Point.Vector.transform frame.map.matrix vector).y⟩ := by
    rewrite [sourceReading, frame.first_axis_matrix]
    apply Pair.ext <;> dsimp only [Pair.scale, Point.Vector.transform] <;> ring1
  refine ⟨Field.div_pos_direct (Arithmetic.mul_pos_direct targetPositive factorPositive) clearingPositive, ?_⟩
  rewrite [linear, Pair.scale_scale, Fraction.Field.div_mul_cancel_of_ne _ _ clearingPositive.ne',
    second.value_eq parameter time targetDefined, targetReading, Pair.scale_scale]
  rfl

/-- Original coordinate and quotient scans retain raw and cut readings under a varying positive first-axis frame.

Both original scans keep their clearances, paths and endpoint phases.
The retained Gram frames and parameter maps supply the triangular action;
actual diagonal floors, a mixed-entry bound and positive coordinate
clearings derive the raw comparison. The target denominator is its own
original quotient domain. Open turns keep both branch carries, while
closed-turn agreement requires both genuine endpoint identifications.
-/
theorem positive_frame_readings {edge : PolynomialEdge}
    (second : Prepared targetCurve targetStart targetStop)
    (sourceComparison : Comparison edge parameter) (targetComparison : Comparison second.edge parameter)
    (interval : targetComparison.interval = sourceComparison.interval)
    (proper : sourceComparison.interval.lower < sourceComparison.interval.upper)
    (forms : (time : Rational) → sourceComparison.interval.Contains time → Gram Rational)
    (changes : (time : Rational) → (inside : sourceComparison.interval.Contains time) →
      Pair.ParameterMap Rational (forms time inside).determinant parameter)
    (frames : (time : Rational) → (inside : sourceComparison.interval.Contains time) →
      Gram.Frame (forms time inside) (changes time inside) (⟨1, 0⟩ : Point Rational))
    (first mixed last : Rational → Rational)
    (coefficients : ∀ time inside, (forms time inside).matrix.a = first time ∧
      (forms time inside).matrix.b = mixed time ∧ (changes time inside).factor = last time)
    (vectors : Rational → Point Rational) (clearings factors : Rational → Rational)
    (lowerA lowerD ceiling : Rational) (positiveA : 0 < lowerA) (positiveD : 0 < lowerD)
    (ceilingNonnegative : 0 ≤ ceiling)
    (bounds : ∀ time, sourceComparison.interval.Contains time →
      lowerA ≤ first time ∧ lowerD ≤ last time ∧ mixed time ^ 2 ≤ ceiling)
    (clearingPositive : ∀ time, sourceComparison.interval.Contains time → 0 < clearings time)
    (factorPositive : ∀ time, sourceComparison.interval.Contains time → 0 < factors time)
    (sourceReading : ∀ time, sourceComparison.interval.Contains time → value edge parameter time =
      Pair.scale (clearings time) (⟨(vectors time).x, (vectors time).y⟩ : Pair Rational parameter))
    (targetReading : ∀ time, (inside : sourceComparison.interval.Contains time) → second.position parameter time =
      Pair.scale (factors time) ⟨(Point.Vector.transform (frames time inside).map.matrix (vectors time)).x,
        (Point.Vector.transform (frames time inside).map.matrix (vectors time)).y⟩)
    (targetDefined : ∀ time, sourceComparison.interval.Contains time → targetCurve.denominatorAt time ≠ 0) :
    targetComparison.traversal.crossings = sourceComparison.traversal.crossings ∧
      second.edge.doubledWinding = edge.doubledWinding ∧
      targetComparison.traversal.turn.winding - sourceComparison.traversal.turn.winding =
        Turn.Direction.branchCarry sourceComparison.traversal.initial.direction
          sourceComparison.traversal.terminal.direction -
        Turn.Direction.branchCarry targetComparison.traversal.initial.direction
          targetComparison.traversal.terminal.direction ∧
      (sourceComparison.traversal.terminal.direction = sourceComparison.traversal.initial.direction →
        targetComparison.traversal.terminal.direction = targetComparison.traversal.initial.direction →
        targetComparison.traversal.turn = sourceComparison.traversal.turn) := by
  let ratio := fun time => (targetCurve.denominatorAt time).normSq * factors time / clearings time
  have geometric (time : Rational) (inside : sourceComparison.interval.Contains time) :=
    second.positive_frame_value (forms time inside) (changes time inside) (frames time inside) time (vectors time)
      (clearings time) (factors time) (clearingPositive time inside) (factorPositive time inside)
      (sourceReading time inside) (targetReading time inside) (targetDefined time inside)
  exact sourceComparison.positive_triangular_readings targetComparison interval proper
    first mixed last ratio lowerA lowerD ceiling positiveA positiveD ceilingNonnegative bounds
    (fun time inside => (geometric time inside).1) (fun time inside => by
      have result := (geometric time inside).2
      rewrite [(coefficients time inside).1, (coefficients time inside).2.1,
        (coefficients time inside).2.2] at result
      exact result)

section CanonicalMetric

open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- True position and metric domains admit the actual retained composed canonical coframe. -/
private theorem frame_along_defined {metric : Field} {parameter : Rational}
    {density : RationalFunction 2} {domain : Point Rational → Prop}
    (factor : DeterminantFactor.On metric parameter density domain) (position : RationalMap)
    (along : Matrix (RationalFunction 2))
    (alongOriginal : along = Matrix.map
      (fun coefficient => coefficient.compose (Point.environment position))
      (DeterminantFactor.frameExpressions metric density))
    (time ordinate : Rational) (positionDefined : position.Defined (⟨time, ordinate⟩ : Point Rational))
    (admitted : metric.Admitted (position.eval (⟨time, ordinate⟩ : Point Rational)))
    (inside : domain (position.eval (⟨time, ordinate⟩ : Point Rational))) :
    Matrix.RationalFunctions.Defined along (Point.environment (⟨time, ordinate⟩ : Point Rational)) := by
  let point : Point Rational := ⟨time, ordinate⟩
  have defined := factor.frameExpressions_defined (position.eval point) admitted inside
  have component (coefficient : RationalFunction 2)
      (original : coefficient.Defined (Point.environment (position.eval point))) :
      (coefficient.compose (Point.environment position)).Defined (Point.environment point) :=
    RationalFunction.defined_compose coefficient _ _ (position.coordinate_defined point positionDefined)
      (RationalFunction.defined_congr coefficient _ _ (position.coordinate_eval point) original)
  rewrite [alongOriginal]
  exact ⟨component _ defined.1, component _ defined.2.1, component _ defined.2.2.1, component _ defined.2.2.2⟩

/-- The retained quotient action reads its original vector in the actual local canonical metric frame.

The supplied position map, vector-coordinate view, composed coframe and
target quotient remain distinct original caches. Their factory and cross
identities derive the whole position reading from genuine source, target
and metric domains. The actual density value and frame are retained;
neither a metric isometry nor a desired turning relation is a premise.
-/
theorem canonical_frame_position {metric : Field} {parameter : Rational}
    {density : RationalFunction 2} {domain : Point Rational → Prop}
    {curve : RationalCurve} {start stop targetStart targetStop : Rational}
    (factor : DeterminantFactor.On metric parameter density domain)
    (first : Prepared curve start stop) (position coordinates : RationalMap)
    (coordinatesOriginal : coordinates = first.rationalMap 0)
    (along : Matrix (RationalFunction 2))
    (alongOriginal : along = Matrix.map
      (fun coefficient => coefficient.compose (Point.environment position))
      (DeterminantFactor.frameExpressions metric density))
    (image : RationalMap) (ordinate : Rational) (horizontal : RationalMap.Horizontal image ordinate)
    (second : Prepared horizontal.curve targetStart targetStop)
    (realIdentity : image.x.Identity (RationalMap.matrixAction along coordinates).x)
    (imaginaryIdentity : image.y.Identity (RationalMap.matrixAction along coordinates).y)
    (time : Rational) (sourceDefined : curve.denominatorAt time ≠ 0)
    (positionDefined : position.Defined (⟨time, ordinate⟩ : Point Rational))
    (imageDefined : image.Defined (⟨time, ordinate⟩ : Point Rational))
    (admitted : metric.Admitted (position.eval (⟨time, ordinate⟩ : Point Rational)))
    (inside : domain (position.eval (⟨time, ordinate⟩ : Point Rational)))
    (data : Field.Differential metric (position.eval (⟨time, ordinate⟩ : Point Rational)) admitted)
    (densityValue : Rational)
    (densityOriginal : densityValue = density.eval
      (Point.environment (position.eval (⟨time, ordinate⟩ : Point Rational))))
    (change : Pair.ParameterMap Rational data.form.determinant parameter)
    (factorOriginal : change.factor = densityValue)
    (frame : Gram.Frame data.form change (⟨1, 0⟩ : Point Rational)) :
    horizontal.curve.denominatorAt time ≠ 0 ∧
      second.position parameter time =
        (let vector := Point.Vector.transform frame.map.matrix (first.chartPoint time)
         (⟨vector.x, vector.y⟩ : Pair Rational parameter)) := by
  let point : Point Rational := ⟨time, ordinate⟩
  have defined := factor.frameExpressions_defined (position.eval point) admitted inside
  have componentValue (coefficient : RationalFunction 2)
      (original : coefficient.Defined (Point.environment (position.eval point))) :
      (coefficient.compose (Point.environment position)).eval (Point.environment point) =
        coefficient.eval (Point.environment (position.eval point)) :=
    (RationalFunction.eval_compose coefficient _ _ (position.coordinate_defined point positionDefined)
      (RationalFunction.defined_congr coefficient _ _ (position.coordinate_eval point) original)).trans
        (RationalFunction.eval_congr coefficient _ _ (fun axis => (position.coordinate_eval point axis).symm))
  have alongDefined := frame_along_defined factor position along alongOriginal time ordinate
    positionDefined admitted inside
  have alongValue : Matrix.RationalFunctions.eval (Point.environment point) along = frame.map.matrix := by
    have original : Matrix.RationalFunctions.eval (Point.environment point) along =
        Matrix.RationalFunctions.eval (Point.environment (position.eval point))
          (DeterminantFactor.frameExpressions metric density) := by
      rewrite [alongOriginal]
      exact Matrix.ext (componentValue _ defined.1) (componentValue _ defined.2.1)
        (componentValue _ defined.2.2.1) (componentValue _ defined.2.2.2)
    have actual : Matrix.RationalFunctions.eval (Point.environment (position.eval point))
        (DeterminantFactor.frameExpressions metric density) = frame.map.matrix := by
      rewrite [frame.first_axis_matrix]
      apply Matrix.ext
      · exact (congrArg (fun form : Gram Rational => form.matrix.a) data.form_eq).symm
      · exact (congrArg (fun form : Gram Rational => form.matrix.b) data.form_eq).symm
      · exact RationalFunction.eval_constant _ _
      · exact densityOriginal.symm.trans factorOriginal.symm
    exact original.trans actual
  have coordinatesDefined : coordinates.Defined point :=
    coordinatesOriginal.symm ▸ first.rationalMap_defined 0 point sourceDefined
  have coordinatesValue : coordinates.eval point = first.chartPoint time :=
    (congrArg (fun original : RationalMap => original.eval point) coordinatesOriginal).trans
      (first.rationalMap_eval 0 point sourceDefined)
  have actionDefined := RationalMap.matrixAction_defined along coordinates point alongDefined coordinatesDefined
  have same : image.eval point = (RationalMap.matrixAction along coordinates).eval point :=
    Point.ext (realIdentity.eval (Point.environment point) imageDefined.1 actionDefined.1)
      (imaginaryIdentity.eval (Point.environment point) imageDefined.2 actionDefined.2)
  have action := RationalMap.matrixAction_eval along coordinates point alongDefined coordinatesDefined
  rewrite [alongValue, coordinatesValue] at action
  have imageValue := same.trans action
  have reading := horizontal.point time imageDefined
  have real := congrArg Canonical.re reading
  have imaginary := congrArg Canonical.im reading
  exact ⟨horizontal.defined time imageDefined,
    Pair.ext (real.trans (congrArg Point.x imageValue)) (imaginary.trans (congrArg Point.y imageValue))⟩

end CanonicalMetric

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)

namespace MatrixImage

/-- The SAME cached matrix-action quotient reads the actual canonical metric frame over its original position map.

The original factor, coframe composition, source and image preparations
remain operands. Their true source, position and metric domains derive
the image domain through the guarded matrix-action factory; no image
position equality or cancelled-denominator inference is supplied.
-/
theorem canonical_frame_position {metric : Field} {parameter : Rational}
    {density : RationalFunction 2} {domain : Point Rational → Prop}
    {curve : RationalCurve} {start stop targetStart targetStop : Rational}
    {along : Matrix (RationalFunction 2)}
    (factor : DeterminantFactor.On metric parameter density domain)
    (first : Prepared curve start stop) (position : RationalMap)
    (alongOriginal : along = Matrix.map
      (fun coefficient => coefficient.compose (Point.environment position))
      (DeterminantFactor.frameExpressions metric density))
    (image : MatrixImage first along) (second : Prepared image.horizontal.curve targetStart targetStop)
    (time : Rational) (sourceDefined : curve.denominatorAt time ≠ 0)
    (positionDefined : position.Defined (⟨time, 0⟩ : Point Rational))
    (admitted : metric.Admitted (position.eval (⟨time, 0⟩ : Point Rational)))
    (inside : domain (position.eval (⟨time, 0⟩ : Point Rational)))
    (data : Field.Differential metric (position.eval (⟨time, 0⟩ : Point Rational)) admitted)
    (densityValue : Rational)
    (densityOriginal : densityValue = density.eval
      (Point.environment (position.eval (⟨time, 0⟩ : Point Rational))))
    (change : Pair.ParameterMap Rational data.form.determinant parameter)
    (factorOriginal : change.factor = densityValue)
    (frame : Gram.Frame data.form change (⟨1, 0⟩ : Point Rational)) :
    image.horizontal.curve.denominatorAt time ≠ 0 ∧ second.position parameter time =
      (let vector := Point.Vector.transform frame.map.matrix (first.chartPoint time)
       (⟨vector.x, vector.y⟩ : Pair Rational parameter)) := by
  have matrixDefined := frame_along_defined factor position along alongOriginal time 0 positionDefined admitted inside
  have imageDefined := (image.horizontal.defined_iff time).mp (image.defined time sourceDefined matrixDefined)
  exact Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.canonical_frame_position
    factor first position image.coordinates.val image.coordinates.property along alongOriginal
    (RationalMap.matrixAction along image.coordinates.val) 0 image.horizontal second (by rfl) (by rfl)
    time sourceDefined positionDefined imageDefined admitted inside data densityValue densityOriginal change
    factorOriginal frame

/-- Independent source and canonical-image scans retain raw index and both endpoint carries from the cached action.

The retained coframe factory and original metric/density data derive the
whole target position. Genuine coefficient floors and mixed-entry bounds
then feed the existing positive-frame operation. The two scans and both
original preparations remain unchanged; zero paths require their genuine
separate exclusion evidence before any comparison can be supplied.
-/
theorem canonical_frame_readings {metric : Field} {parameter : Rational}
    {density : RationalFunction 2} {domain : Point Rational → Prop}
    {curve : RationalCurve} {start stop targetStart targetStop : Rational}
    {along : Matrix (RationalFunction 2)}
    (factor : DeterminantFactor.On metric parameter density domain)
    (first : Prepared curve start stop) (position : RationalMap)
    (alongOriginal : along = Matrix.map
      (fun coefficient => coefficient.compose (Point.environment position))
      (DeterminantFactor.frameExpressions metric density))
    (image : MatrixImage first along) (second : Prepared image.horizontal.curve targetStart targetStop)
    (sourceComparison : Comparison first.edge parameter) (targetComparison : Comparison second.edge parameter)
    (interval : targetComparison.interval = sourceComparison.interval)
    (proper : sourceComparison.interval.lower < sourceComparison.interval.upper)
    (sourceDefined : ∀ time, sourceComparison.interval.Contains time → curve.denominatorAt time ≠ 0)
    (positionDefined : ∀ time, sourceComparison.interval.Contains time → position.Defined (⟨time, 0⟩ : Point Rational))
    (admitted : ∀ time, sourceComparison.interval.Contains time →
      metric.Admitted (position.eval (⟨time, 0⟩ : Point Rational)))
    (inside : ∀ time, sourceComparison.interval.Contains time → domain (position.eval (⟨time, 0⟩ : Point Rational)))
    (data : ∀ time inside,
      Field.Differential metric (position.eval (⟨time, 0⟩ : Point Rational)) (admitted time inside))
    (densityValue : Rational → Rational)
    (densityOriginal : ∀ time, sourceComparison.interval.Contains time → densityValue time =
      density.eval (Point.environment (position.eval (⟨time, 0⟩ : Point Rational))))
    (changes : ∀ time inside, Pair.ParameterMap Rational (data time inside).form.determinant parameter)
    (factorOriginal : ∀ time inside, (changes time inside).factor = densityValue time)
    (frames : ∀ time inside, Gram.Frame (data time inside).form (changes time inside) (⟨1, 0⟩ : Point Rational))
    (firstCoefficient mixed : Rational → Rational)
    (coefficients : ∀ time inside, (data time inside).form.matrix.a = firstCoefficient time ∧
      (data time inside).form.matrix.b = mixed time)
    (lowerA lowerD ceiling : Rational) (positiveA : 0 < lowerA) (positiveD : 0 < lowerD)
    (ceilingNonnegative : 0 ≤ ceiling)
    (bounds : ∀ time, sourceComparison.interval.Contains time →
      lowerA ≤ firstCoefficient time ∧ lowerD ≤ densityValue time ∧ mixed time ^ 2 ≤ ceiling) :
    targetComparison.traversal.crossings = sourceComparison.traversal.crossings ∧
      second.edge.doubledWinding = first.edge.doubledWinding ∧
      targetComparison.traversal.turn.winding - sourceComparison.traversal.turn.winding =
        Turn.Direction.branchCarry sourceComparison.traversal.initial.direction
          sourceComparison.traversal.terminal.direction -
        Turn.Direction.branchCarry targetComparison.traversal.initial.direction
          targetComparison.traversal.terminal.direction ∧
      (sourceComparison.traversal.terminal.direction = sourceComparison.traversal.initial.direction →
        targetComparison.traversal.terminal.direction = targetComparison.traversal.initial.direction →
        targetComparison.traversal.turn = sourceComparison.traversal.turn) := by
  have reading (time : Rational) (held : sourceComparison.interval.Contains time) :=
    image.canonical_frame_position factor first position alongOriginal second time (sourceDefined time held)
      (positionDefined time held) (admitted time held) (inside time held) (data time held) (densityValue time)
      (densityOriginal time held) (changes time held) (factorOriginal time held) (frames time held)
  exact second.positive_frame_readings sourceComparison targetComparison interval proper
    (fun time held => (data time held).form) changes frames firstCoefficient mixed densityValue
    (fun time held => ⟨(coefficients time held).1, (coefficients time held).2, factorOriginal time held⟩)
    first.chartPoint (fun time => (curve.denominatorAt time).normSq) (fun _ => 1)
    lowerA lowerD ceiling positiveA positiveD ceilingNonnegative bounds
    (fun time held => first.scale_positive time (sourceDefined time held)) (fun _ _ => by decide)
    (fun time held => first.value_eq parameter time (sourceDefined time held))
    (fun time held => (reading time held).2.trans (Pair.scale_one _).symm)
    (fun time held => (reading time held).1)

end MatrixImage

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

end

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.MatrixImage

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Plane.Metric (Field Gram Connection)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Rational.Plane
open Purelib.Data.Gaussian.Basic (Canonical)

/-- The retained canonical image differential is the genuine varying-frame product-rule jet.

The base Horizontal, both original differentials, supplied first-partial
banks and actual coframe composition derive the frame's variation through
the same metric and density first jets. Independent image preparation and
differential caches remain operands. Signed or zero velocities are allowed;
no integrability, metric isometry, tangent or winding equality is assumed.
-/
theorem canonical_frame_tangent {metric : Field} {parameter : Rational}
    {density : RationalFunction 2} {domain : Point Rational → Prop}
    {curve : RationalCurve} {start stop targetStart targetStop : Rational}
    {along : Matrix (RationalFunction 2)}
    (factor : DeterminantFactor.On metric parameter density domain)
    (prepared : Prepared curve start stop) (sourceDifferential : curve.Differential)
    (base : RationalMap) (horizontal : RationalMap.Horizontal base 0)
    (baseDifferential : horizontal.curve.Differential)
    (basePartials : RationalMap.FirstDerivatives)
    (baseEquations : RationalMap.FirstDerivatives.Equations base basePartials)
    (alongOriginal : along = Matrix.map
      (fun coefficient => coefficient.compose (Point.environment base))
      (DeterminantFactor.frameExpressions metric density))
    (image : MatrixImage prepared along)
    (imagePartials : RationalMap.FirstDerivatives)
    (imageEquations : RationalMap.FirstDerivatives.Equations
      (RationalMap.matrixAction along image.coordinates.val) imagePartials)
    (imagePrepared : Prepared image.horizontal.curve targetStart targetStop)
    (time : Rational) (defined : curve.denominatorAt time ≠ 0)
    (baseDefined : base.Defined (⟨time, 0⟩ : Point Rational))
    (admitted : metric.Admitted (base.eval (⟨time, 0⟩ : Point Rational)))
    (inside : domain (base.eval (⟨time, 0⟩ : Point Rational)))
    (data : Field.Differential metric (base.eval (⟨time, 0⟩ : Point Rational)) admitted)
    (connection : Connection data)
    (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (densityOriginal : parameterMap.factor = density.eval
      (Point.environment (base.eval (⟨time, 0⟩ : Point Rational)))) :
    imagePrepared.tangent parameter time =
      let velocity : Point Rational := ⟨(baseDifferential.tangent time).re, (baseDifferential.tangent time).im⟩
      let first := transform (Connection.Frame.variation connection frame velocity) (prepared.chartPoint time)
      let last := transform frame.map.matrix
        (⟨(sourceDifferential.tangent time).re, (sourceDifferential.tangent time).im⟩ : Point Rational)
      (⟨first.x + last.x, first.y + last.y⟩ : Pair Rational parameter) := by
  let point : Point Rational := ⟨time, 0⟩
  have coframeDefined := factor.frameExpressions_defined (base.eval point) admitted inside
  have matrixDefined := frame_along_defined factor base along alongOriginal time 0 baseDefined admitted inside
  have actual := image.tangent sourceDifferential imagePartials imageEquations time defined matrixDefined
  have baseTangent := horizontal.tangent_of_partials baseDifferential basePartials baseEquations time baseDefined
  have first := (congrArg Canonical.re baseTangent).symm
  have last := (congrArg Canonical.im baseTangent).symm
  rewrite [baseEquations 0 0, Point.environment_zero] at first
  rewrite [baseEquations 0 1, Point.environment_one] at last
  change (base.x.derivative 0).eval (Point.environment point) = (baseDifferential.tangent time).re at first
  change (base.y.derivative 0).eval (Point.environment point) = (baseDifferential.tangent time).im at last
  have matrixPartial : Matrix.RationalFunctions.eval (Point.environment point)
      (Matrix.map (RationalFunction.derivative 0) along) =
      Connection.Frame.variation connection frame
        (⟨(baseDifferential.tangent time).re, (baseDifferential.tangent time).im⟩ : Point Rational) := by
    rewrite [alongOriginal]
    have derivative := Matrix.RationalFunctions.derivative_eval_compose
      (DeterminantFactor.frameExpressions metric density) (Point.environment base)
      (Point.environment point) (Point.environment (base.eval point)) (base.coordinate_defined point baseDefined)
      (fun index => (base.coordinate_eval point index).symm) coframeDefined 0
    rewrite [Point.environment_zero, Point.environment_one, first, last] at derivative
    exact derivative.trans (Connection.Frame.variation_of_expressions factor.factorization connection
      parameterMap frame densityOriginal (factor.density_defined _ admitted inside)
      (⟨(baseDifferential.tangent time).re, (baseDifferential.tangent time).im⟩ : Point Rational))
  have component (coefficient : RationalFunction 2)
      (original : coefficient.Defined (Point.environment (base.eval point))) :
      (coefficient.compose (Point.environment base)).eval (Point.environment point) =
        coefficient.eval (Point.environment (base.eval point)) :=
    (RationalFunction.eval_compose coefficient _ _ (base.coordinate_defined point baseDefined)
      (RationalFunction.defined_congr coefficient _ _ (base.coordinate_eval point) original)).trans
        (RationalFunction.eval_congr coefficient _ _ (fun index => (base.coordinate_eval point index).symm))
  have matrixValue : Matrix.RationalFunctions.eval (Point.environment point) along = frame.map.matrix := by
    have reading : Matrix.RationalFunctions.eval (Point.environment point) along =
        Matrix.RationalFunctions.eval (Point.environment (base.eval point))
          (DeterminantFactor.frameExpressions metric density) := by
      rewrite [alongOriginal]
      exact Matrix.ext (component _ coframeDefined.1) (component _ coframeDefined.2.1)
        (component _ coframeDefined.2.2.1) (component _ coframeDefined.2.2.2)
    apply reading.trans
    rewrite [frame.first_axis_matrix, densityOriginal]
    apply Matrix.ext
    · exact (congrArg (fun form : Gram Rational => form.matrix.a) data.form_eq).symm
    · exact (congrArg (fun form : Gram Rational => form.matrix.b) data.form_eq).symm
    · exact RationalFunction.eval_constant _ _
    · rfl
  rewrite [matrixPartial, matrixValue] at actual
  have derivative := (imagePrepared.differential.tangent_readback time).trans
    (image.differential.tangent_readback time).symm
  exact (congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Pair Rational parameter)) derivative).trans
    (congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Pair Rational parameter)) actual)

variable {start stop parameter : Rational} {curve : RationalCurve}

variable {sourceCurve targetCurve : RationalCurve}
  {sourceForm targetForm : Gram Rational}
  {sourceChange : Pair.ParameterMap Rational sourceForm.determinant parameter}
  {targetChange : Pair.ParameterMap Rational targetForm.determinant parameter}
  {sourceAxis targetAxis : Point Rational}

/-- The actual retained image and its true Differential read a stationary coefficient matrix. -/
private theorem stationary_coordinates (prepared : Prepared curve start stop)
    {matrix : Matrix (RationalFunction 2)} (image : MatrixImage prepared matrix)
    (result : Prepared image.horizontal.curve start stop) (partials : RationalMap.FirstDerivatives)
    (equations : RationalMap.FirstDerivatives.Equations
      (RationalMap.matrixAction matrix image.coordinates.val) partials)
    (numeric : Matrix Rational) (time : Rational) (defined : curve.denominatorAt time ≠ 0)
    (matrixDefined : Matrix.RationalFunctions.Defined matrix (Point.environment (⟨time, 0⟩ : Point Rational)))
    (value : Matrix.RationalFunctions.eval (Point.environment (⟨time, 0⟩ : Point Rational)) matrix = numeric)
    (stationary : Matrix.RationalFunctions.eval (Point.environment (⟨time, 0⟩ : Point Rational))
      (Matrix.map (RationalFunction.derivative 0) matrix) = ⟨0, 0, 0, 0⟩) :
    result.position parameter time =
        (⟨(transform numeric (prepared.chartPoint time)).x,
          (transform numeric (prepared.chartPoint time)).y⟩ : Pair Rational parameter) ∧
      result.tangent parameter time =
        (⟨(transform numeric (prepared.chartTangent time)).x,
          (transform numeric (prepared.chartTangent time)).y⟩ : Pair Rational parameter) := by
  have point := image.point time defined matrixDefined
  have tangent := image.tangent prepared.differential partials equations time defined matrixDefined
  rewrite [value] at point
  rewrite [value, stationary] at tangent
  have same := (result.differential.tangent_readback time).trans (image.differential.tangent_readback time).symm
  constructor
  · exact Pair.ext (congrArg Point.x point) (congrArg Point.y point)
  · apply Pair.ext
    · exact (congrArg Canonical.re same).trans ((congrArg Point.x tangent).trans (by
        dsimp only [transform, Prepared.chartTangent]
        ring1))
    · exact (congrArg Canonical.im same).trans ((congrArg Point.y tangent).trans (by
        dsimp only [transform, Prepared.chartTangent]
        ring1))

/-- A genuine retained vertex isometry identifies the two stationary image coefficients on their signed interval.

The original matrix-action caches and first-partial tables give both true
image jets. Independent positive parameter maps derive their compatibility;
actual ray position and first-jet transport supply the Gram-isometry input.
The width and affine time are retained, including descending or zero width.
-/
theorem isometry_turningCoefficient (first : Prepared sourceCurve start stop) (last : Prepared targetCurve start stop)
    (source : Gram.Frame sourceForm sourceChange sourceAxis)
    (target : Gram.Frame targetForm targetChange targetAxis) (map : Matrix.Invertible Rational)
    (isometry : Gram.Isometry sourceForm targetForm map) (positive : 0 < parameter)
    (sourcePositive : 0 < sourceChange.factor) (targetPositive : 0 < targetChange.factor)
    {sourceMatrix targetMatrix : Matrix (RationalFunction 2)}
    (sourceImage : MatrixImage first sourceMatrix) (targetImage : MatrixImage last targetMatrix)
    (sourceResult : Prepared sourceImage.horizontal.curve start stop)
    (targetResult : Prepared targetImage.horizontal.curve start stop)
    (sourcePartials targetPartials : RationalMap.FirstDerivatives)
    (sourceEquations : RationalMap.FirstDerivatives.Equations
      (RationalMap.matrixAction sourceMatrix sourceImage.coordinates.val) sourcePartials)
    (targetEquations : RationalMap.FirstDerivatives.Equations
      (RationalMap.matrixAction targetMatrix targetImage.coordinates.val) targetPartials)
    (geometry : ∀ time, 0 ≤ time → time ≤ 1 →
      let original := start + (stop - start) * time
      sourceCurve.denominatorAt original ≠ 0 ∧ targetCurve.denominatorAt original ≠ 0 ∧
      Matrix.RationalFunctions.Defined sourceMatrix (Point.environment (⟨original, 0⟩ : Point Rational)) ∧
      Matrix.RationalFunctions.Defined targetMatrix (Point.environment (⟨original, 0⟩ : Point Rational)) ∧
      Matrix.RationalFunctions.eval (Point.environment (⟨original, 0⟩ : Point Rational)) sourceMatrix =
        source.map.matrix ∧
      Matrix.RationalFunctions.eval (Point.environment (⟨original, 0⟩ : Point Rational)) targetMatrix =
        target.map.matrix ∧
      Matrix.RationalFunctions.eval (Point.environment (⟨original, 0⟩ : Point Rational))
        (Matrix.map (RationalFunction.derivative 0) sourceMatrix) = ⟨0, 0, 0, 0⟩ ∧
      Matrix.RationalFunctions.eval (Point.environment (⟨original, 0⟩ : Point Rational))
        (Matrix.map (RationalFunction.derivative 0) targetMatrix) = ⟨0, 0, 0, 0⟩ ∧
      last.chartPoint original = transform map.matrix (first.chartPoint original) ∧
      last.chartTangent original = transform map.matrix (first.chartTangent original) ∧
      first.chartPoint original ≠ ⟨0, 0⟩)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      targetResult.turningCoefficient parameter time = sourceResult.turningCoefficient parameter time := by
  obtain ⟨sourceDefined, targetDefined, sourceDomain, targetDomain, sourceValue, targetValue,
    sourceStationary, targetStationary, positions, tangents, nonzero⟩ := geometry time lower upper
  have sourceReading := stationary_coordinates (parameter := parameter) first sourceImage sourceResult
    sourcePartials sourceEquations source.map.matrix _ sourceDefined sourceDomain sourceValue sourceStationary
  have targetReading := stationary_coordinates (parameter := parameter) last targetImage targetResult
    targetPartials targetEquations target.map.matrix _ targetDefined targetDomain targetValue targetStationary
  change (⟨(stop - start) * Turn.Differential.eta
    (targetResult.position parameter (start + (stop - start) * time))
    (targetResult.tangent parameter (start + (stop - start) * time)), 0⟩ : Canonical) =
      ⟨(stop - start) * Turn.Differential.eta
        (sourceResult.position parameter (start + (stop - start) * time))
        (sourceResult.tangent parameter (start + (stop - start) * time)), 0⟩
  rewrite [targetReading.1, targetReading.2, sourceReading.1, sourceReading.2, positions, tangents,
    Gram.Frame.isometry_turning source target map isometry positive sourcePositive targetPositive _ _ nonzero]
  rfl

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.MatrixImage

end
