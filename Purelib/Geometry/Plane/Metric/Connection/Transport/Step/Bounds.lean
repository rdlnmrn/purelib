module
public import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Polynomial.Dense.Rational.Bounds.Quotient

public import Purelib.Geometry.Plane.Metric.Connection.Transport.Step
public import Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Coframe
public import Purelib.RationalFunctions.Ascending.Rational.Bounds
import Purelib.RationalFunctions.Curve.Canonical.Circle.Quadratic
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius

/-!
# Paid original connection-step defects from quotient and secant certificates

The actual normalized connection expression comes from the retained metric
and physical path. Positive polynomial denominator floors and finite secant
numerator bounds derive its variation. The original connection's measured
physical defect then pays that variation and the rational freezing error.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Step

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Geometry.Plane.Point (RationalMap)
open Conformal

/-- The same original path-map and positive metric-scale domains at an actual source time. -/
@[expose] def Domain (scale : RationalFunction 2) (map : RationalMap) (time : Rational) : Prop :=
  map.Defined ⟨time, 0⟩ ∧ scale.Defined (Point.environment (map.eval ⟨time, 0⟩)) ∧
    0 < scale.eval (Point.environment (map.eval ⟨time, 0⟩))

/-- The actual original domain view constructs admission of the original square-conformal metric. -/
theorem Domain.metric {scale : RationalFunction 2} {map : RationalMap} {time : Rational}
    (domain : Domain scale map time) :
    (Field.conformal (RationalFunction.mul scale scale)).Admitted (map.eval ⟨time, 0⟩) := by
  apply Field.Conformal.admitted
  · exact RationalFunction.defined_mul _ _ _ domain.2.1 domain.2.1
  · rewrite [RationalFunction.eval_mul]
    exact Fraction.Order.Arithmetic.mul_pos_direct domain.2.2 domain.2.2

/-- Actual retained quotient certificates bound the real normalized coefficient of the original connection. -/
theorem angular_value_bound (scale : RationalFunction 2) {map : RationalMap}
    (path : RationalMap.Horizontal map 0) (source : path.curve.Differential) (time : Rational)
    (domain : Domain scale map time) (expression : RationalPolynomial)
    (original : expression = angularExpression scale map) (floor bound : Rational)
    (bounds : expression.ValueBounds (Gaussian.Cast.Path.ofCoordinate time) floor bound) :
    (Square.curveAngular scale source time) ^ 2 ≤ bound / floor := by
  have defined : expression.Defined (Gaussian.Cast.Path.ofCoordinate time) := by
    rewrite [original]
    exact angularExpression_defined _ _ _ domain.1 domain.2.1 domain.2.2.ne'
  have reading := (congrArg (fun coefficient : RationalPolynomial => coefficient.eval
    (Gaussian.Cast.Path.ofCoordinate time)) original).trans
      (angularExpression_eval scale path source time domain.1 domain.2.1 domain.2.2.ne')
  have bounded := expression.eval_normSq_le _ defined floor bound bounds.1 bounds.2.1 bounds.2.2
  rewrite [reading] at bounded
  change _ * _ + 0 * 0 ≤ _ at bounded
  exact (show (Square.curveAngular scale source time) ^ 2 =
    Square.curveAngular scale source time * Square.curveAngular scale source time + 0 * 0 by ring1).trans_le bounded

/-- The actual original rational secant derives the physical connection coefficient's squared variation bound. -/
theorem angular_variation_bound (scale : RationalFunction 2) {map : RationalMap}
    (path : RationalMap.Horizontal map 0) (source : path.curve.Differential) (first second : Rational)
    (firstDomain : Domain scale map first) (secondDomain : Domain scale map second)
    (expression : RationalPolynomial) (original : expression = angularExpression scale map) (floor bound : Rational)
    (bounds : expression.SecantBounds (Gaussian.Cast.Path.ofCoordinate first)
      (Gaussian.Cast.Path.ofCoordinate second) floor bound) :
    (Square.curveAngular scale source first - Square.curveAngular scale source second) ^ 2 ≤
      (first - second) ^ 2 * (bound / (floor * floor)) := by
  have firstDefined : expression.Defined (Gaussian.Cast.Path.ofCoordinate first) := by
    rewrite [original]
    exact angularExpression_defined _ _ _ firstDomain.1 firstDomain.2.1 firstDomain.2.2.ne'
  have secondDefined : expression.Defined (Gaussian.Cast.Path.ofCoordinate second) := by
    rewrite [original]
    exact angularExpression_defined _ _ _ secondDomain.1 secondDomain.2.1 secondDomain.2.2.ne'
  have kernelBound := expression.kernel_normSq_le _ _ firstDefined secondDefined floor bound
    bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2
  have bounded := expression.difference_normSq_le _ _ firstDefined secondDefined _ kernelBound
  have firstReading := (congrArg (fun coefficient : RationalPolynomial => coefficient.eval
    (Gaussian.Cast.Path.ofCoordinate first)) original).trans
      (angularExpression_eval scale path source first firstDomain.1 firstDomain.2.1 firstDomain.2.2.ne')
  have secondReading := (congrArg (fun coefficient : RationalPolynomial => coefficient.eval
    (Gaussian.Cast.Path.ofCoordinate second)) original).trans
      (angularExpression_eval scale path source second secondDomain.1 secondDomain.2.1 secondDomain.2.2.ne')
  rewrite [firstReading, secondReading] at bounded
  change (_ - _) * (_ - _) + (0 - 0) * (0 - 0) ≤
    ((first - second) * (first - second) + (0 - 0) * (0 - 0)) * _ at bounded
  calc
    _ = _ := by ring1
    _ ≤ _ := bounded
    _ = _ := by ring1

/-- The same retained physical step pays its genuine metric defect using only actual quotient/secant bounds.

The frozen equality is the readback of the original coefficient at the
original start. Both metric domains, the supplied connection cache and the
adopted expression remain explicit. No transport solution, output balance,
curvature integral or refinement comparison is supplied as an assumption.
-/
theorem Values.defect_le {scale : RationalFunction 2} {map : RationalMap} {initial frozen start : Rational}
    (values : Values scale map initial frozen start)
    (circleDifferential : (Purelib.RationalFunctions.Curve.Canonical.Circle.circle 1).Differential)
    (path : RationalMap.Horizontal map 0) (source : path.curve.Differential) (time : Rational)
    (domain : Domain scale map time) (startDomain : Domain scale map start)
    {admitted : (Field.conformal (RationalFunction.mul scale scale)).Admitted (map.eval ⟨time, 0⟩)}
    {data : Field.Differential (Field.conformal (RationalFunction.mul scale scale)) (map.eval ⟨time, 0⟩) admitted}
    (connection : Connection data) (frozen_eq : frozen = Square.curveAngular scale source start)
    (expression : RationalPolynomial) (original : expression = angularExpression scale map) (floor bound : Rational)
    (bounds : expression.SecantBounds (Gaussian.Cast.Path.ofCoordinate time)
      (Gaussian.Cast.Path.ofCoordinate start) floor bound) :
    ((Field.conformal (RationalFunction.mul scale scale)).formAt (map.eval ⟨time, 0⟩)).quadrance
      (values.defect source time connection) ≤
        2 * initial ^ 2 * ((time - start) ^ 2 * (bound / (floor * floor)) +
          frozen ^ 2 * (-frozen * (time - start) / 2) ^ 4) := by
  have variation : (Square.curveAngular scale source time - frozen) ^ 2 ≤
      (time - start) ^ 2 * (bound / (floor * floor)) := by
    rewrite [frozen_eq]
    exact angular_variation_bound scale path source time start domain startDomain expression original floor bound bounds
  rewrite [values.defect_quadrance circleDifferential path source time connection domain.1 domain.2.1 domain.2.2.ne']
  have paid := Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (generator_error_le frozen (Square.curveAngular scale source time)
      (-frozen * (time - start) / 2) _ variation)
    (Fraction.Order.Arithmetic.sq_nonneg_direct initial)
  exact paid.trans_eq (by ring1)

namespace Gram

open Purelib.Geometry.Plane.Metric renaming Gram → GramForm
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical

/-- Actual retained quotient certificates bound the real normalized coefficient of the original connection. -/
theorem angular_value_bound {form : GramForm Rational} (positive : form.Positive)
    (scale : RationalFunction 2) {map : RationalMap}
    (path : RationalMap.Horizontal map 0) (source : path.curve.Differential) (time : Rational)
    (domain : Domain scale map time) (expression : RationalPolynomial)
    (original : expression = angularExpression form scale map)
    (floor bound : Rational)
    (bounds : expression.ValueBounds (Gaussian.Cast.Path.ofCoordinate time) floor bound) :
    (Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
      ⟨(source.tangent time).re, (source.tangent time).im⟩) ^ 2 ≤ bound / floor := by
  have defined : expression.Defined (Gaussian.Cast.Path.ofCoordinate time) := by
    rewrite [original]
    exact angularExpression_defined positive _ _ _ domain.1 domain.2.1 domain.2.2.ne'
  have reading := (congrArg (fun coefficient : RationalPolynomial => coefficient.eval
    (Gaussian.Cast.Path.ofCoordinate time)) original).trans
      (angularExpression_eval positive scale path source time domain.1 domain.2.1 domain.2.2.ne')
  have bounded := expression.eval_normSq_le _ defined floor bound bounds.1 bounds.2.1 bounds.2.2
  rewrite [reading] at bounded
  change _ * _ + 0 * 0 ≤ _ at bounded
  exact (show (Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
      ⟨(source.tangent time).re, (source.tangent time).im⟩) ^ 2 =
    Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
      ⟨(source.tangent time).re, (source.tangent time).im⟩ * Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
      ⟨(source.tangent time).re, (source.tangent time).im⟩ + 0 * 0 by ring1).trans_le bounded

/-- The actual original rational secant derives the physical connection coefficient's squared variation bound. -/
theorem angular_variation_bound {form : GramForm Rational} (positive : form.Positive)
    (scale : RationalFunction 2) {map : RationalMap}
    (path : RationalMap.Horizontal map 0) (source : path.curve.Differential) (first second : Rational)
    (firstDomain : Domain scale map first) (secondDomain : Domain scale map second)
    (expression : RationalPolynomial) (original : expression = angularExpression form scale map)
    (floor bound : Rational)
    (bounds : expression.SecantBounds (Gaussian.Cast.Path.ofCoordinate first)
      (Gaussian.Cast.Path.ofCoordinate second) floor bound) :
    (Square.Gram.angular form scale (map.eval ⟨first, 0⟩)
      ⟨(source.tangent first).re, (source.tangent first).im⟩ - Square.Gram.angular form scale (map.eval ⟨second, 0⟩)
      ⟨(source.tangent second).re, (source.tangent second).im⟩) ^ 2 ≤
      (first - second) ^ 2 * (bound / (floor * floor)) := by
  have firstDefined : expression.Defined (Gaussian.Cast.Path.ofCoordinate first) := by
    rewrite [original]
    exact angularExpression_defined positive _ _ _ firstDomain.1 firstDomain.2.1 firstDomain.2.2.ne'
  have secondDefined : expression.Defined (Gaussian.Cast.Path.ofCoordinate second) := by
    rewrite [original]
    exact angularExpression_defined positive _ _ _ secondDomain.1 secondDomain.2.1 secondDomain.2.2.ne'
  have kernelBound := expression.kernel_normSq_le _ _ firstDefined secondDefined floor bound
    bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2
  have bounded := expression.difference_normSq_le _ _ firstDefined secondDefined _ kernelBound
  have firstReading := (congrArg (fun coefficient : RationalPolynomial => coefficient.eval
    (Gaussian.Cast.Path.ofCoordinate first)) original).trans
      (angularExpression_eval positive scale path source first firstDomain.1 firstDomain.2.1 firstDomain.2.2.ne')
  have secondReading := (congrArg (fun coefficient : RationalPolynomial => coefficient.eval
    (Gaussian.Cast.Path.ofCoordinate second)) original).trans
      (angularExpression_eval positive scale path source second secondDomain.1 secondDomain.2.1 secondDomain.2.2.ne')
  rewrite [firstReading, secondReading] at bounded
  change (_ - _) * (_ - _) + (0 - 0) * (0 - 0) ≤
    ((first - second) * (first - second) + (0 - 0) * (0 - 0)) * _ at bounded
  calc
    _ = _ := by ring1
    _ ≤ _ := bounded
    _ = _ := by ring1

/-- The same supplied physical quotient step pays its actual metric defect from retained rational secant data.

The source coefficient is derived from the original scale partials and map
Differential. The frozen coefficient retains its actual starting readback;
the supplied polynomial numerator/denominator bounds derive variation. All
physical curve, connection and metric owners stay unchanged.
-/
theorem physical_defect_of_secant {form : GramForm Rational} (positive : form.Positive)
    (circle : (Circle.quadratic form.determinant).Differential)
    {scale : RationalFunction 2} {map : RationalMap}
    (path : RationalMap.Horizontal map 0) (source : path.curve.Differential) (initial : Rational)
    (normalizer : RationalMap.Horizontal (normalizerMap scale map initial) 0)
    {normalizerStart normalizerStop : Rational}
    (normalizerPrepared : RationalCurve.Turning.Prepared normalizer.curve normalizerStart normalizerStop)
    (frozen start : Rational) {stop : Rational}
    (rotation : RationalCurve.Turning.Prepared (Step.Gram.rotation form.determinant frozen start) start stop)
    (vector : Point Rational)
    (target : RationalMap.Horizontal
      (physicalMap form (normalizerPrepared.rationalMap 0) (rotation.rationalMap 0) vector) 0)
    (differential : target.curve.Differential) (time : Rational)
    {point : Point Rational}
    {admitted : (Field.conformalGram form (RationalFunction.mul scale scale)).Admitted point}
    {data : Field.Differential (Field.conformalGram form (RationalFunction.mul scale scale)) point admitted}
    (connection : Connection data) (pointOriginal : point = map.eval ⟨time, 0⟩)
    (domain : Domain scale map time) (startDomain : Domain scale map start)
    (frozen_eq : frozen = Square.Gram.angular form scale (map.eval ⟨start, 0⟩)
      ⟨(source.tangent start).re, (source.tangent start).im⟩)
    (expression : RationalPolynomial) (original : expression = angularExpression form scale map)
    (floor bound : Rational)
    (bounds : expression.SecantBounds (Gaussian.Cast.Path.ofCoordinate time)
      (Gaussian.Cast.Path.ofCoordinate start) floor bound) :
    let velocity := source.tangent time
    let position := target.curve.point time
    let derivative := differential.tangent time
    data.form.quadrance (connection.covariantDerivative ⟨velocity.re, velocity.im⟩
      ⟨position.re, position.im⟩ ⟨derivative.re, derivative.im⟩) ≤
        2 * initial ^ 2 * form.determinant *
          ((time - start) ^ 2 * (bound / (floor * floor)) +
            form.determinant ^ 2 * frozen ^ 2 * (-frozen * (time - start) / 2) ^ 4) *
              form.quadrance vector := by
  have variation : (Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
      ⟨(source.tangent time).re, (source.tangent time).im⟩ - frozen) ^ 2 ≤
        (time - start) ^ 2 * (bound / (floor * floor)) := by
    rewrite [frozen_eq]
    exact angular_variation_bound positive scale path source time start domain startDomain
      expression original floor bound bounds
  exact physical_covariant_le positive circle path source initial normalizer normalizerPrepared frozen start
    rotation vector target differential time connection pointOriginal domain.1 domain.2.1 domain.2.2.ne'
      ((time - start) ^ 2 * (bound / (floor * floor))) variation

end Gram

end Purelib.Geometry.Plane.Metric.Connection.Transport.Step

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Gram

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Polynomial

/-- Retained frame contractions and genuine coefficient-table bounds control a saved Cayley step's angular residual.

The frozen scalar is the actual initial frame coefficient on the supplied
source preparation. Its independently supplied current metric and frame
read the same retained numerator and denominator. Original finite Horner
certificates derive coefficient variation, and the saved rotation's actual
quotient Differential supplies its first jet. Neither a fixed metric shape
nor a prescribed angular residual is assumed.
-/
theorem rotation_frame_defect_le {metric : Field} {sourceCurve rotation : RationalCurve}
    {start finish time parameter frozen : Rational} (positive : 0 < parameter)
    (source : Prepared sourceCurve start finish)
    (_initialSourceDefined : sourceCurve.denominatorAt start ≠ 0)
    (_sourceDefined : sourceCurve.denominatorAt time ≠ 0)
    {initialAdmitted : metric.Admitted (source.chartPoint start)}
    {admitted : metric.Admitted (source.chartPoint time)}
    (initialData : Field.Differential metric (source.chartPoint start) initialAdmitted)
    (data : Field.Differential metric (source.chartPoint time) admitted)
    (initialConnection : Connection initialData) (connection : Connection data)
    {initialChange : Pair.ParameterMap Rational initialData.form.determinant parameter}
    {change : Pair.ParameterMap Rational data.form.determinant parameter}
    (initialFrame : Metric.Gram.Frame initialData.form initialChange (⟨1, 0⟩ : Point Rational))
    (frame : Metric.Gram.Frame data.form change (⟨1, 0⟩ : Point Rational))
    (frozenOriginal : frozen = initialFrame.map.matrix.d / initialData.form.matrix.a *
      (initialConnection.along (source.chartTangent start)).c)
    (rotationOriginal : rotation = Gram.rotation parameter frozen start)
    (differential : rotation.Differential) (circle : (Circle.quadratic parameter).Differential) :
    ∀ (numerator denominator : CoordinatePolynomial) (interval : Purelib.Data.Rat.Interval.Bounds)
      (numeratorBounds denominatorBounds : Bounds.Horner),
    numeratorBounds = Lipschitz.denseHornerSqBounds numerator interval →
    denominatorBounds = Lipschitz.denseHornerSqBounds denominator interval →
    ∀ (floor : Rational), 0 < floor →
    (∀ point, interval.Contains point → floor ≤ denominator.eval point ^ 2) →
    interval.Contains start → interval.Contains time →
    numerator.eval start / denominator.eval start =
      initialFrame.map.matrix.d / initialData.form.matrix.a *
        (initialConnection.along (source.chartTangent start)).c →
    numerator.eval time / denominator.eval time =
      frame.map.matrix.d / data.form.matrix.a * (connection.along (source.chartTangent time)).c →
    ((⟨(differential.tangent time).re, (differential.tangent time).im⟩ : Pair Rational parameter) +
      (⟨0, frame.map.matrix.d / data.form.matrix.a *
        (connection.along (source.chartTangent time)).c⟩ : Pair Rational parameter) *
        ⟨(rotation.point time).re, (rotation.point time).im⟩).norm ≤
      2 * parameter * (Quotient.differenceBound numeratorBounds denominatorBounds floor * (time - start) ^ 2 +
        parameter ^ 2 * frozen ^ 2 * (-frozen * (time - start) / 2) ^ 4) := by
  intro numerator denominator interval numeratorBounds denominatorBounds numeratorOriginal denominatorOriginal
    floor floorPositive denominatorFloor startInside timeInside initialCoefficient coefficient
  have variation := Quotient.difference_sq_le numerator denominator interval numeratorBounds denominatorBounds
    numeratorOriginal denominatorOriginal floor floorPositive denominatorFloor timeInside startInside
  rewrite [coefficient, initialCoefficient, ← frozenOriginal] at variation
  have actual := @rotation_defect_le parameter positive circle frozen start
    (differential.cast rotationOriginal) time
    (frame.map.matrix.d / data.form.matrix.a * (connection.along (source.chartTangent time)).c)
    _ variation
  rewrite [RationalCurve.Differential.cast_tangent] at actual
  rewrite [← congrArg (fun curve : RationalCurve => curve.point time) rotationOriginal] at actual
  exact actual

end Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Gram

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Coframe

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Metric.Field.DeterminantFactor (Factorization)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian

/-- A genuine metric floor converts the same weighted normalized residual into its physical upper bound. -/
private theorem weighted_residual_bound (a floor weight parameter radial normalizer angular : Rational)
    (value radialBudget normalizerBudget angularBudget : Rational)
    (floorPositive : 0 < floor) (floorBound : floor ≤ a) (weightNonnegative : 0 ≤ weight)
    (parameterNonnegative : 0 ≤ parameter)
    (original : a * value = weight * (radial ^ 2 + parameter * normalizer ^ 2 * angular ^ 2))
    (radialPaid : radial ^ 2 ≤ radialBudget) (normalizerPaid : normalizer ^ 2 ≤ normalizerBudget)
    (angularPaid : angular ^ 2 ≤ angularBudget) :
    value ≤ (weight / floor) * (radialBudget + parameter * normalizerBudget * angularBudget) := by
  have positive := floorPositive.trans_le floorBound
  have normalizerNonnegative := (Arithmetic.sq_nonneg_direct normalizer).trans normalizerPaid
  have radialNonnegative := (Arithmetic.sq_nonneg_direct radial).trans radialPaid
  have angularNonnegative := (Arithmetic.sq_nonneg_direct angular).trans angularPaid
  have product := Arithmetic.mul_le_mul_direct normalizerPaid angularPaid
    (Arithmetic.sq_nonneg_direct angular) normalizerNonnegative
  have angularBound := Arithmetic.mul_le_mul_of_nonneg_left_direct product parameterNonnegative
  have total : radial ^ 2 + parameter * normalizer ^ 2 * angular ^ 2 ≤
      radialBudget + parameter * normalizerBudget * angularBudget :=
    calc
      _ = radial ^ 2 + parameter * (normalizer ^ 2 * angular ^ 2) := by ring1
      _ ≤ _ := Arithmetic.add_le_add_direct radialPaid angularBound
      _ = _ := by ring1
  have upperNonnegative : 0 ≤ radialBudget + parameter * normalizerBudget * angularBudget := by
    calc
      0 = 0 + 0 := by ring1
      _ ≤ _ := Arithmetic.add_le_add_direct radialNonnegative
        (Arithmetic.mul_nonneg_direct
          (Arithmetic.mul_nonneg_direct parameterNonnegative normalizerNonnegative) angularNonnegative)
  have equality : value = (weight * (radial ^ 2 + parameter * normalizer ^ 2 * angular ^ 2)) / a := by
    apply Fraction.Field.mul_right_cancel_of_ne positive.ne'
    rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne']
    exact (by ring1 : value * a = a * value).trans original
  calc
    value = _ := equality
    _ ≤ (weight * (radialBudget + parameter * normalizerBudget * angularBudget)) / a :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct total weightNonnegative)
        (Fraction.Order.Field.inv_pos_direct positive).le
    _ ≤ (weight * (radialBudget + parameter * normalizerBudget * angularBudget)) / floor :=
      Fraction.Order.Field.div_le_div_of_nonneg_left_direct
        (Arithmetic.mul_nonneg_direct weightNonnegative upperNonnegative) floorPositive floorBound
    _ = _ := by simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1

/-- The same original metric and initial coframe quadrances give the exact normalization error. -/
private theorem metric_error_identity (a initial weight value initialValue normalizer target : Rational)
    (initialNonzero : initial ≠ 0) (targetOriginal : target = a / initial)
    (current : a * value = normalizer ^ 2 * weight) (first : initial * initialValue = weight) :
    a * (value - initialValue) = weight * (normalizer ^ 2 - target) := by
  have targetValue : weight * target = a * initialValue := by
    rewrite [← first, targetOriginal]
    calc
      _ = ((a / initial) * initial) * initialValue := by ring1
      _ = _ := by rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ initialNonzero]; rfl
  calc
    _ = a * value - a * initialValue := by ring1
    _ = normalizer ^ 2 * weight - weight * target := by rewrite [current, targetValue]; rfl
    _ = _ := by ring1

/-- A genuine scalar normalization payment bounds the same actual physical metric error. -/
private theorem metric_error_bound (a floor weight value initialValue residual budget : Rational)
    (floorPositive : 0 < floor) (floorBound : floor ≤ a) (weightNonnegative : 0 ≤ weight)
    (original : a * (value - initialValue) = weight * residual)
    (residualNonnegative : 0 ≤ residual) (residualPaid : residual ≤ budget) :
    0 ≤ value - initialValue ∧ value - initialValue ≤ (weight / floor) * budget := by
  have positive := floorPositive.trans_le floorBound
  have equality : value - initialValue = (weight * residual) / a := by
    apply Fraction.Field.mul_right_cancel_of_ne positive.ne'
    rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne']
    exact (by ring1 : (value - initialValue) * a = a * (value - initialValue)).trans original
  have numeratorNonnegative := Arithmetic.mul_nonneg_direct weightNonnegative residualNonnegative
  have budgetNonnegative := residualNonnegative.trans residualPaid
  refine ⟨(Fraction.Order.Field.div_nonneg_direct numeratorNonnegative positive.le).trans_eq equality.symm, ?_⟩
  calc
    value - initialValue = _ := equality
    _ ≤ (weight * budget) / a := Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct residualPaid weightNonnegative)
      (Fraction.Order.Field.inv_pos_direct positive).le
    _ ≤ (weight * budget) / floor := Fraction.Order.Field.div_le_div_of_nonneg_left_direct
      (Arithmetic.mul_nonneg_direct weightNonnegative budgetNonnegative) floorPositive floorBound
    _ = _ := by simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1

/-- A retained real secant pays the difference between its two readings. -/
theorem variation_of_secant (expression : RationalPolynomial)
    (time start coefficient frozen floor bound : Rational)
    (timeDefined : expression.Defined (⟨time, 0⟩ : Canonical))
    (startDefined : expression.Defined (⟨start, 0⟩ : Canonical))
    (timeReading : expression.eval ⟨time, 0⟩ = (⟨coefficient, 0⟩ : Canonical))
    (startReading : expression.eval ⟨start, 0⟩ = (⟨frozen, 0⟩ : Canonical))
    (bounds : expression.SecantBounds (⟨time, 0⟩ : Canonical) ⟨start, 0⟩ floor bound) :
    (coefficient - frozen) ^ 2 ≤ (time - start) ^ 2 * (bound / (floor * floor)) := by
  have kernelBound := expression.kernel_normSq_le _ _ timeDefined startDefined floor bound
    bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2
  have difference := expression.difference_normSq_le _ _ timeDefined startDefined _ kernelBound
  rewrite [timeReading, startReading] at difference
  change (coefficient - frozen) * (coefficient - frozen) + (0 - 0) * (0 - 0) ≤
    ((time - start) * (time - start) + (0 - 0) * (0 - 0)) * _ at difference
  have variation : (coefficient - frozen) ^ 2 ≤ (time - start) ^ 2 * (bound / (floor * floor)) :=
    (by ring1 : (coefficient - frozen) ^ 2 =
      (coefficient - frozen) * (coefficient - frozen) + (0 - 0) * (0 - 0)).trans_le
        (difference.trans_eq (by ring1))
  exact variation

/-- A paid pointwise coefficient variation bounds the original Cayley angular freezing error.

The coefficient and frozen value retain their readings at the same time and
start, and the remaining term pays the quadratic generator's half-angle error.
-/
theorem angular_error_of_variation {parameter : Rational} (positive : 0 < parameter)
    (time start coefficient frozen floor bound : Rational)
    (variation : (coefficient - frozen) ^ 2 ≤ (time - start) ^ 2 * (bound / (floor * floor))) :
    (coefficient - frozen / (1 + parameter * (-frozen * (time - start) / 2) ^ 2)) ^ 2 ≤
      2 * ((time - start) ^ 2 * (bound / (floor * floor)) +
        parameter ^ 2 * frozen ^ 2 * (-frozen * (time - start) / 2) ^ 4) := by
  have angular := Step.Gram.generator_error_le positive frozen coefficient (-frozen * (time - start) / 2)
    ((time - start) ^ 2 * (bound / (floor * floor))) variation
  rewrite [show parameter * (-frozen * (time - start) / 2) ^ 2 + 1 =
    1 + parameter * (-frozen * (time - start) / 2) ^ 2 by ring1] at angular
  exact angular

/-- The same saved real coefficient secant pays the original Cayley angular freezing error.

The two readings belong to the same retained rational expression and its
actual denominator domains. Its original polynomial secant bounds control
the coefficient variation; the proper quadratic generator law pays the
remaining half-angle error.
-/
theorem angular_error_of_secant {parameter : Rational} (positive : 0 < parameter)
    (expression : RationalPolynomial) (time start coefficient frozen floor bound : Rational)
    (timeDefined : expression.Defined (⟨time, 0⟩ : Canonical))
    (startDefined : expression.Defined (⟨start, 0⟩ : Canonical))
    (timeReading : expression.eval ⟨time, 0⟩ = (⟨coefficient, 0⟩ : Canonical))
    (startReading : expression.eval ⟨start, 0⟩ = (⟨frozen, 0⟩ : Canonical))
    (bounds : expression.SecantBounds (⟨time, 0⟩ : Canonical) ⟨start, 0⟩ floor bound) :
    (coefficient - frozen / (1 + parameter * (-frozen * (time - start) / 2) ^ 2)) ^ 2 ≤
      2 * ((time - start) ^ 2 * (bound / (floor * floor)) +
        parameter ^ 2 * frozen ^ 2 * (-frozen * (time - start) / 2) ^ 4) := by
  exact angular_error_of_variation positive time start coefficient frozen floor bound
    (variation_of_secant expression time start coefficient frozen floor bound
      timeDefined startDefined timeReading startReading bounds)

/-- Finite Newton payment bounds the actual coframe field's pointwise metric error.

The target is the same original metric coefficient divided by its genuine
initial coefficient. The retained physical curve and finite normalizer are
unchanged; no metric preservation or field residual is supplied as a premise.
-/
theorem Physical.metric_error_le {metric : Field} {density : RationalFunction 2} {base : RationalMap}
    {parameter : Rational} (factor : Factorization metric parameter density)
    (normalizer : RationalFunction 2) (frozen start : Rational) {rotationStart rotationStop : Rational}
    (rotation : Prepared
      (Step.Gram.rotation parameter frozen start) rotationStart rotationStop)
    (rotationMap : RationalMap) (rotationOriginal : rotationMap = rotation.rationalMap 0)
    (initial : Point Rational) (value : Physical metric density base parameter normalizer rotationMap initial)
    (time : Rational) (baseDefined : base.Defined ⟨time, 0⟩)
    (initialCoefficient : Rational) (initialPositive : 0 < initialCoefficient)
    (target : RationalFunction 2) (targetOriginal : target = normalizerTarget metric base initialCoefficient)
    (count : Nat) (residualBudget defectBudget : Rational)
    (paid : RationalFunction.SquareRoot.RefinementBounds count 0
      (environment (⟨time, 0⟩ : Point Rational)) target normalizer residualBudget defectBudget) :
    ∀ {admitted : metric.Admitted (base.eval ⟨time, 0⟩)}
      (data : Field.Differential metric (base.eval ⟨time, 0⟩) admitted)
      (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter),
    Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational) →
    parameterMap.factor = density.eval (environment (base.eval ⟨time, 0⟩)) →
    density.Defined (environment (base.eval ⟨time, 0⟩)) →
    ∀ (floor : Rational), 0 < floor → floor ≤ data.form.matrix.a →
    let weight := (⟨initial.x, initial.y⟩ : Pair Rational parameter).norm
    let actual := data.form.quadrance
      ⟨(value.horizontal.curve.point time).re, (value.horizontal.curve.point time).im⟩
    0 ≤ actual - weight / initialCoefficient ∧
      actual - weight / initialCoefficient ≤ (weight / floor) * quarterRadius residualBudget count := by
  intro admitted data parameterMap frame densityOriginal densityDefined floor floorPositive floorBound
  let input : Point Rational := ⟨time, 0⟩
  let weight := (⟨initial.x, initial.y⟩ : Pair Rational parameter).norm
  have targetValue := normalizerTarget_value metric base initialCoefficient target targetOriginal input
    baseDefined admitted.1 initialPositive.ne'
  have coefficient : metric.xx.eval (environment (base.eval input)) = data.form.matrix.a :=
    (congrArg (fun form : Gram Rational => form.matrix.a) data.form_eq).symm
  have targetReading := targetValue.trans (congrArg (fun value : Rational => value / initialCoefficient) coefficient)
  have current := value.metric factor normalizer frozen start rotation rotationMap rotationOriginal initial
    time baseDefined paid.1 data parameterMap frame densityOriginal densityDefined
  have first : initialCoefficient * (weight / initialCoefficient) = weight := by
    calc
      _ = (weight / initialCoefficient) * initialCoefficient := by ring1
      _ = _ := Fraction.Field.div_mul_cancel_of_ne _ _ initialPositive.ne'
  have original := metric_error_identity data.form.matrix.a initialCoefficient weight
    (data.form.quadrance ⟨(value.horizontal.curve.point time).re, (value.horizontal.curve.point time).im⟩)
    (weight / initialCoefficient) (normalizer.eval (environment input)) (target.eval (environment input))
    initialPositive.ne' targetReading current first
  have nonnegative : 0 ≤ weight :=
    Pair.norm_nonneg factor.parameter_positive.le _
  exact metric_error_bound _ floor weight _ _ _ _ floorPositive floorBound nonnegative
    original paid.2.2.1.1 paid.2.2.1.2

/-- The finite inverse-coframe field has a paid physical covariant residual in the original varying metric.

The same Newton payment controls its radial defect, while the actual saved
coefficient variation controls freezing at the original time and start.
Only primitive metric floors and target bounds are supplied; the physical
field residual is derived from the retained curve and Differential.
-/
theorem Physical.covariant_of_variation_le {metric : Field} {density : RationalFunction 2} {base : RationalMap}
    {parameter : Rational} (factor : Factorization metric parameter density)
    (source : RationalMap.Horizontal base 0) (sourceDifferential : source.curve.Differential)
    (normalizer : RationalFunction 2)
    (circle : (Circle.quadratic parameter).Differential)
    (frozen start : Rational) {rotationStart rotationStop : Rational}
    (rotation : Prepared
      (Step.Gram.rotation parameter frozen start) rotationStart rotationStop)
    (rotationMap : RationalMap) (rotationOriginal : rotationMap = rotation.rationalMap 0)
    (initial : Point Rational) (value : Physical metric density base parameter normalizer rotationMap initial)
    (time : Rational) (baseDefined : base.Defined ⟨time, 0⟩)
    (initialCoefficient : Rational) (initialPositive : 0 < initialCoefficient)
    (target : RationalFunction 2) (targetOriginal : target = normalizerTarget metric base initialCoefficient) :
    ∀ (count : Nat) (residualBudget defectBudget : Rational),
    RationalFunction.SquareRoot.RefinementBounds count 0
      (environment (⟨time, 0⟩ : Point Rational)) target normalizer residualBudget defectBudget →
    ∀ (upper : Rational), target.eval (environment (⟨time, 0⟩ : Point Rational)) ≤ upper →
    ∀ {admitted : metric.Admitted (base.eval ⟨time, 0⟩)}
      (data : Field.Differential metric (base.eval ⟨time, 0⟩) admitted) (connection : Connection data)
      (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
      (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational)),
    parameterMap.factor = density.eval (environment (base.eval ⟨time, 0⟩)) →
    density.Defined (environment (base.eval ⟨time, 0⟩)) →
    ∀ (metricFloor : Rational), 0 < metricFloor → metricFloor ≤ data.form.matrix.a →
    ∀ (secantFloor secantBound : Rational),
    (frame.map.matrix.d / data.form.matrix.a *
      (connection.along ⟨(sourceDifferential.tangent time).re, (sourceDifferential.tangent time).im⟩).c - frozen) ^ 2 ≤
        (time - start) ^ 2 * (secantBound / (secantFloor * secantFloor)) →
    let velocity : Point Rational := ⟨(sourceDifferential.tangent time).re, (sourceDifferential.tangent time).im⟩
    let position : Point Rational := ⟨(value.horizontal.curve.point time).re, (value.horizontal.curve.point time).im⟩
    let derivative : Point Rational := ⟨(value.differential.tangent time).re, (value.differential.tangent time).im⟩
    let angularBudget := 2 * ((time - start) ^ 2 * (secantBound / (secantFloor * secantFloor)) +
      parameter ^ 2 * frozen ^ 2 * (-frozen * (time - start) / 2) ^ 4)
    data.form.quadrance (connection.covariantDerivative velocity position derivative) ≤
      ((⟨initial.x, initial.y⟩ : Pair Rational parameter).norm / metricFloor) *
        (quarterRadius defectBudget count +
          parameter * (upper + quarterRadius residualBudget count) * angularBudget) := by
  intro count residualBudget defectBudget paid upper targetBound _admitted data connection parameterMap frame
    densityOriginal densityDefined metricFloor floorPositive floorBound secantFloor secantBound variation
  let input : Point Rational := ⟨time, 0⟩
  let velocity : Point Rational := ⟨(sourceDifferential.tangent time).re, (sourceDifferential.tangent time).im⟩
  have actual := value.covariant_quadrance factor source sourceDifferential normalizer circle frozen start
    rotation rotationMap rotationOriginal initial time baseDefined paid.1 data connection parameterMap frame
    densityOriginal densityDefined
  have sourceJet := source.tangent_of_partials sourceDifferential (RationalMap.FirstDerivatives.ofMap base)
    (RationalMap.FirstDerivatives.ofMap_equations base) time baseDefined
  rewrite [RationalMap.FirstDerivatives.ofMap_get, RationalMap.FirstDerivatives.ofMap_get] at sourceJet
  have first := congrArg Basic.re sourceJet
  have last := congrArg Basic.im sourceJet
  change (sourceDifferential.tangent time).re = (base.x.derivative 0).eval (environment input) at first
  change (sourceDifferential.tangent time).im = (base.y.derivative 0).eval (environment input) at last
  have velocityOriginal : velocity =
      ⟨(base.x.derivative 0).eval (environment input), (base.y.derivative 0).eval (environment input)⟩ :=
    Point.ext first last
  have radial := normalizerTarget_radial base initialCoefficient target targetOriginal input baseDefined data
    initialPositive 0 (normalizer.eval (environment input))
  dsimp only at radial
  rewrite [← velocityOriginal] at radial
  have radialPaid : ((normalizer.derivative 0).eval (environment input) -
      (data.firstVariation velocity).a / (2 * data.form.matrix.a) * normalizer.eval (environment input)) ^ 2 ≤
      quarterRadius defectBudget count := by
    rewrite [← radial]
    exact paid.2.2.2
  have normalizerPaid : normalizer.eval (environment input) ^ 2 ≤ upper + quarterRadius residualBudget count := by
    calc
      _ = (normalizer.eval (environment input) ^ 2 - target.eval (environment input)) +
        target.eval (environment input) := by ring1
      _ ≤ _ := Arithmetic.add_le_add_direct paid.2.2.1.2 targetBound
      _ = _ := by ring1
  have angularPaid := angular_error_of_variation factor.parameter_positive time start
    (frame.map.matrix.d / data.form.matrix.a * (connection.along velocity).c) frozen secantFloor secantBound
    variation
  exact weighted_residual_bound data.form.matrix.a metricFloor
    (⟨initial.x, initial.y⟩ : Pair Rational parameter).norm parameter
    ((normalizer.derivative 0).eval (environment input) -
      (data.firstVariation velocity).a / (2 * data.form.matrix.a) * normalizer.eval (environment input))
    (normalizer.eval (environment input))
    (frame.map.matrix.d / data.form.matrix.a * (connection.along velocity).c -
      frozen / (1 + parameter * (-frozen * (time - start) / 2) ^ 2))
    _ _ _ _ floorPositive floorBound (Pair.norm_nonneg factor.parameter_positive.le _) factor.parameter_positive.le
    actual radialPaid normalizerPaid angularPaid

/-- The finite inverse-coframe field has a paid physical covariant residual in the original varying metric.

The same Newton payment controls its radial defect, while the actual saved
angular expression and its genuine quotient secant bounds control freezing.
Only primitive metric floors and target bounds are supplied; the physical
field residual is derived from the retained curve and Differential.
-/
theorem Physical.covariant_le {metric : Field} {density : RationalFunction 2} {base : RationalMap}
    {parameter : Rational} (factor : Factorization metric parameter density)
    (source : RationalMap.Horizontal base 0) (sourceDifferential : source.curve.Differential)
    (normalizer : RationalFunction 2)
    (circle : (Circle.quadratic parameter).Differential)
    (frozen start : Rational) {rotationStart rotationStop : Rational}
    (rotation : Prepared
      (Step.Gram.rotation parameter frozen start) rotationStart rotationStop)
    (rotationMap : RationalMap) (rotationOriginal : rotationMap = rotation.rationalMap 0)
    (initial : Point Rational) (value : Physical metric density base parameter normalizer rotationMap initial)
    (time : Rational) (baseDefined : base.Defined ⟨time, 0⟩)
    (initialCoefficient : Rational) (initialPositive : 0 < initialCoefficient)
    (target : RationalFunction 2) (targetOriginal : target = normalizerTarget metric base initialCoefficient) :
    ∀ (count : Nat) (residualBudget defectBudget : Rational),
    RationalFunction.SquareRoot.RefinementBounds count 0
      (environment (⟨time, 0⟩ : Point Rational)) target normalizer residualBudget defectBudget →
    ∀ (upper : Rational), target.eval (environment (⟨time, 0⟩ : Point Rational)) ≤ upper →
    ∀ {admitted : metric.Admitted (base.eval ⟨time, 0⟩)}
      (data : Field.Differential metric (base.eval ⟨time, 0⟩) admitted) (connection : Connection data)
      (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
      (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational)),
    parameterMap.factor = density.eval (environment (base.eval ⟨time, 0⟩)) →
    density.Defined (environment (base.eval ⟨time, 0⟩)) →
    ∀ (metricFloor : Rational), 0 < metricFloor → metricFloor ≤ data.form.matrix.a →
    ∀ (expression : RationalPolynomial),
    expression.Defined (⟨time, 0⟩ : Canonical) →
    expression.Defined (⟨start, 0⟩ : Canonical) →
    expression.eval ⟨time, 0⟩ =
      (⟨frame.map.matrix.d / data.form.matrix.a *
        (connection.along ⟨(sourceDifferential.tangent time).re, (sourceDifferential.tangent time).im⟩).c,
        0⟩ : Canonical) →
    expression.eval ⟨start, 0⟩ = (⟨frozen, 0⟩ : Canonical) →
    ∀ (secantFloor secantBound : Rational),
    expression.SecantBounds (⟨time, 0⟩ : Canonical) ⟨start, 0⟩ secantFloor secantBound →
    let velocity : Point Rational := ⟨(sourceDifferential.tangent time).re, (sourceDifferential.tangent time).im⟩
    let position : Point Rational := ⟨(value.horizontal.curve.point time).re, (value.horizontal.curve.point time).im⟩
    let derivative : Point Rational := ⟨(value.differential.tangent time).re, (value.differential.tangent time).im⟩
    let angularBudget := 2 * ((time - start) ^ 2 * (secantBound / (secantFloor * secantFloor)) +
      parameter ^ 2 * frozen ^ 2 * (-frozen * (time - start) / 2) ^ 4)
    data.form.quadrance (connection.covariantDerivative velocity position derivative) ≤
      ((⟨initial.x, initial.y⟩ : Pair Rational parameter).norm / metricFloor) *
        (quarterRadius defectBudget count +
          parameter * (upper + quarterRadius residualBudget count) * angularBudget) := by
  intro count residualBudget defectBudget paid upper targetBound _admitted data connection parameterMap frame
    densityOriginal densityDefined metricFloor floorPositive floorBound expression timeDefined startDefined
    timeReading startReading secantFloor secantBound bounds
  have variation := variation_of_secant expression time start
    (frame.map.matrix.d / data.form.matrix.a *
      (connection.along ⟨(sourceDifferential.tangent time).re, (sourceDifferential.tangent time).im⟩).c)
    frozen secantFloor secantBound timeDefined startDefined timeReading startReading bounds
  exact value.covariant_of_variation_le factor source sourceDifferential normalizer circle frozen start
    rotation rotationMap rotationOriginal initial time baseDefined initialCoefficient initialPositive target
    targetOriginal
    count residualBudget defectBudget paid upper targetBound data connection parameterMap frame densityOriginal
    densityDefined metricFloor floorPositive floorBound secantFloor secantBound variation

end Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Coframe

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Coframe

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)

/-- The same positive initial coefficient converts its genuine scalar secant payment into a Newton seed payment. -/
private theorem seed_square_le (initial target allowance : Rational) (initialPositive : 0 < initial)
    (variation : (initial * target - initial) ^ 2 ≤ allowance) :
    ((1 - target) / 2) ^ 2 ≤ allowance / (4 * initial ^ 2) := by
  have initialSquarePositive : 0 < initial ^ 2 :=
    (Arithmetic.mul_pos_direct initialPositive initialPositive).trans_eq (by ring1)
  have denominatorPositive : 0 < 4 * initial ^ 2 :=
    Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 4) initialSquarePositive
  have squareDivision : ((1 - target) / 2) ^ 2 = (1 - target) ^ 2 / 4 := by
    calc
      _ = ((1 - target) / 2) * ((1 - target) / 2) := by ring1
      _ = ((1 - target) * (1 - target)) / (2 * 2) := Fraction.Field.div_mul_div_direct _ _ _ _
      _ = _ := by
        rewrite [show (2 : Rational) * 2 = 4 by decide]
        exact congrArg (fun value : Rational => value / 4) (by ring1)
  apply (Field.le_div_iff_pos denominatorPositive).mpr
  calc
    _ = (((1 - target) ^ 2 / 4) * 4) * initial ^ 2 := by rewrite [squareDivision]; ring1
    _ = (1 - target) ^ 2 * initial ^ 2 := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ (by decide : (4 : Rational) ≠ 0)]
      rfl
    _ = (initial * target - initial) ^ 2 := by ring1
    _ ≤ allowance := variation

/-- Genuine original coefficient secants pay the retained finite normalizer's radial and derivative errors.

The two coefficient readings retain the same actual rational expression,
initial value and target. The signed parameter difference is squared; no
ordering of the two times is assumed. The target derivative payment concerns
its own formal derivative, independently of these zeroth-order readbacks.
-/
theorem normalizer_paid_of_expression (target normalizer : RationalFunction 2) (count : Nat)
    (normalizerOriginal : normalizer = RationalFunction.SquareRoot.refine target count
      (RationalFunction.SquareRoot.step target (RationalFunction.constant 1)))
    (direction : Fin 2) (start time initial : Rational) (initialPositive : 0 < initial)
    (targetDefined : target.Defined (Point.environment (⟨time, 0⟩ : Point Rational)))
    (expression : RationalPolynomial)
    (firstDefined : expression.Defined (Gaussian.Cast.Path.ofCoordinate time))
    (lastDefined : expression.Defined (Gaussian.Cast.Path.ofCoordinate start))
    (firstOriginal : expression.eval (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨initial * target.eval (Point.environment (⟨time, 0⟩ : Point Rational)), 0⟩ : Canonical))
    (lastOriginal : expression.eval (Gaussian.Cast.Path.ofCoordinate start) = (⟨initial, 0⟩ : Canonical))
    (floor secantBound : Rational)
    (secant : expression.SecantBounds (Gaussian.Cast.Path.ofCoordinate time)
      (Gaussian.Cast.Path.ofCoordinate start) floor secantBound)
    (lower partialBound : Rational) (lowerPositive : 0 < lower)
    (lowerBound : lower ≤ target.eval (Point.environment (⟨time, 0⟩ : Point Rational)))
    (partialPaid : (target.derivative direction).eval (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2 ≤
      partialBound) :
    let residualBudget := (time - start) ^ 2 * (secantBound / (floor * floor)) / (4 * initial ^ 2)
    RationalFunction.SquareRoot.RefinementBounds count direction
      (Point.environment (⟨time, 0⟩ : Point Rational)) target normalizer residualBudget
      (residualBudget * (partialBound / (4 * lower ^ 2))) := by
  cases normalizerOriginal
  let environment := Point.environment (⟨time, 0⟩ : Point Rational)
  let residualBudget := (time - start) ^ 2 * (secantBound / (floor * floor)) / (4 * initial ^ 2)
  have kernel := expression.kernel_normSq_le _ _ firstDefined lastDefined floor secantBound
    secant.1 secant.2.1 secant.2.2.1 secant.2.2.2
  have originalVariation := expression.difference_normSq_le _ _ firstDefined lastDefined _ kernel
  rewrite [firstOriginal, lastOriginal] at originalVariation
  have variation : (initial * target.eval environment - initial) ^ 2 ≤
      (time - start) ^ 2 * (secantBound / (floor * floor)) := by
    change (_ - _) * (_ - _) + (0 - 0) * (0 - 0) ≤
      ((time - start) * (time - start) + (0 - 0) * (0 - 0)) * _ at originalVariation
    exact (show (initial * target.eval environment - initial) ^ 2 =
      (initial * target.eval environment - initial) * (initial * target.eval environment - initial) +
        (0 - 0) * (0 - 0) by ring1).trans_le (originalVariation.trans_eq (by ring1))
  have seedFactorPaid := seed_square_le initial (target.eval environment) _ initialPositive variation
  have oneDefined : (RationalFunction.constant (1 : Rational) : RationalFunction 2).Defined environment :=
    RationalFunction.defined_constant _ _
  have oneValue : (RationalFunction.constant (1 : Rational) : RationalFunction 2).eval environment = 1 :=
    RationalFunction.eval_constant _ _
  have oneNonzero : (RationalFunction.constant (1 : Rational) : RationalFunction 2).eval environment ≠ 0 := by
    rewrite [oneValue]
    decide
  have onePositive : 0 < (RationalFunction.constant (1 : Rational) : RationalFunction 2).eval environment := by
    rewrite [oneValue]
    decide
  have targetPositive := lowerPositive.trans_le lowerBound
  have seedDefined := RationalFunction.SquareRoot.step_defined environment target (RationalFunction.constant 1)
    targetDefined oneDefined oneNonzero
  have seedPositive := RationalFunction.SquareRoot.step_positive environment target (RationalFunction.constant 1)
    targetDefined oneDefined targetPositive onePositive
  have seedUpper := RationalFunction.SquareRoot.step_square_upper environment target (RationalFunction.constant 1)
    targetDefined oneDefined oneNonzero
  have seedResidual : (RationalFunction.SquareRoot.step target (RationalFunction.constant 1)).eval environment ^ 2 -
      target.eval environment ≤ residualBudget := by
    rewrite [RationalFunction.SquareRoot.step_residual environment target (RationalFunction.constant 1)
      targetDefined oneDefined oneNonzero, oneValue, show (1 : Rational) ^ 2 = 1 by decide,
      show (4 : Rational) * 1 = 4 by decide]
    apply (show (1 - target.eval environment) ^ 2 / 4 = ((1 - target.eval environment) / 2) ^ 2 by
      calc
        _ = ((1 - target.eval environment) * (1 - target.eval environment)) / (2 * 2) := by
          rewrite [show (2 : Rational) * 2 = 4 by decide]
          exact congrArg (fun value : Rational => value / 4) (by ring1)
        _ = ((1 - target.eval environment) / 2) * ((1 - target.eval environment) / 2) :=
          (Fraction.Field.div_mul_div_direct _ _ _ _).symm
        _ = _ := by ring1).trans_le seedFactorPaid
  have constantPaid := RationalFunction.SquareRoot.constant_defect_sq_le direction environment target
    1 lower partialBound lowerPositive lowerBound partialPaid
  have constantBound :
      (((RationalFunction.constant (1 : Rational) : RationalFunction 2).derivative direction).eval environment -
        (RationalFunction.constant (1 : Rational) : RationalFunction 2).eval environment *
          (target.derivative direction).eval environment / (2 * target.eval environment)) ^ 2 ≤
        partialBound / (4 * lower ^ 2) := by
    exact constantPaid.trans_eq (by rewrite [show (1 : Rational) ^ 2 = 1 by decide, Fraction.Field.one_mul]; rfl)
  have relation := RationalFunction.SquareRoot.step_derivative_defect direction environment target
    (RationalFunction.constant 1) targetDefined oneDefined targetPositive.ne' oneNonzero
  have seedDefect :
      (((RationalFunction.SquareRoot.step target (RationalFunction.constant 1)).derivative direction).eval environment -
        (RationalFunction.SquareRoot.step target (RationalFunction.constant 1)).eval environment *
          (target.derivative direction).eval environment / (2 * target.eval environment)) ^ 2 ≤
        residualBudget * (partialBound / (4 * lower ^ 2)) := by
    rewrite [relation, oneValue, show (1 : Rational) ^ 2 = 1 by decide,
      show (2 : Rational) * 1 = 2 by decide, Fraction.Field.one_mul]
    calc
      _ = ((1 - target.eval environment) / 2) ^ 2 *
          ((((RationalFunction.constant (1 : Rational) : RationalFunction 2).derivative direction).eval environment -
            (target.derivative direction).eval environment / (2 * target.eval environment)) ^ 2) := by ring1
      _ ≤ _ := Arithmetic.mul_le_mul_direct seedFactorPaid
        (by simpa only [oneValue, Fraction.Field.one_mul] using constantBound)
        (Arithmetic.sq_nonneg_direct _)
        ((Arithmetic.sq_nonneg_direct _).trans seedFactorPaid)
  exact RationalFunction.SquareRoot.refine_paid count direction environment target
    (RationalFunction.SquareRoot.step target (RationalFunction.constant 1)) targetDefined seedDefined targetPositive
    seedPositive seedUpper residualBudget (residualBudget * (partialBound / (4 * lower ^ 2))) seedResidual seedDefect

/-- The actual first metric coefficient's retained composition pays its finite Newton normalizer.

The original initial datum and current metric coefficient identify the target ratio.
Its same saved rational composition and horizontal expression supply the
secant payment, while the target's true partial retains its independent
bound. No endpoint metric equality or transport residual is assumed.
-/
theorem normalizer_paid_of_metric {metric : Field} (base : RationalMap) (start time : Rational)
    (startDefined : base.Defined ⟨start, 0⟩) (timeDefined : base.Defined ⟨time, 0⟩)
    {startAdmitted : metric.Admitted (base.eval ⟨start, 0⟩)}
    {timeAdmitted : metric.Admitted (base.eval ⟨time, 0⟩)}
    (startData : Field.Differential metric (base.eval ⟨start, 0⟩) startAdmitted)
    (composed : RationalFunction 2)
    (composedOriginal : composed = metric.xx.compose (Point.environment base))
    (expression : RationalPolynomial) (expressionOriginal : expression = composed.horizontal 0)
    (target normalizer : RationalFunction 2)
    (targetOriginal : target = normalizerTarget metric base startData.form.matrix.a) (count : Nat)
    (normalizerOriginal : normalizer = RationalFunction.SquareRoot.refine target count
      (RationalFunction.SquareRoot.step target (RationalFunction.constant 1)))
    (direction : Fin 2) (floor secantBound : Rational)
    (secant : expression.SecantBounds (Gaussian.Cast.Path.ofCoordinate time)
      (Gaussian.Cast.Path.ofCoordinate start) floor secantBound)
    (lower partialBound : Rational) (lowerPositive : 0 < lower)
    (lowerBound : lower ≤ target.eval (Point.environment (⟨time, 0⟩ : Point Rational)))
    (partialPaid : (target.derivative direction).eval (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2 ≤
      partialBound) :
    let residualBudget := (time - start) ^ 2 * (secantBound / (floor * floor)) /
      (4 * startData.form.matrix.a ^ 2)
    RationalFunction.SquareRoot.RefinementBounds count direction
      (Point.environment (⟨time, 0⟩ : Point Rational)) target normalizer residualBudget
      (residualBudget * (partialBound / (4 * lower ^ 2))) := by
  have coefficient (point : Point Rational) (baseDefined : base.Defined point)
      (defined : metric.Defined (base.eval point)) :
      composed.Defined (Point.environment point) ∧
        composed.eval (Point.environment point) = metric.xx.eval (Point.environment (base.eval point)) := by
    rewrite [composedOriginal]
    have metricDefined := RationalFunction.defined_congr metric.xx _ _ (base.coordinate_eval point) defined.1
    refine ⟨RationalFunction.defined_compose metric.xx _ _
      (base.coordinate_defined point baseDefined) metricDefined, ?_⟩
    exact (RationalFunction.eval_compose metric.xx _ _
      (base.coordinate_defined point baseDefined) metricDefined).trans
        (RationalFunction.eval_congr metric.xx _ _ (fun index => (base.coordinate_eval point index).symm))
  have before := coefficient ⟨start, 0⟩ startDefined startAdmitted.1
  have after := coefficient ⟨time, 0⟩ timeDefined timeAdmitted.1
  have startCoefficient : metric.xx.eval (Point.environment (base.eval ⟨start, 0⟩)) =
      startData.form.matrix.a := (congrArg (fun form : Gram Rational => form.matrix.a) startData.form_eq).symm
  have ratio := normalizerTarget_value metric base startData.form.matrix.a target targetOriginal
    ⟨time, 0⟩ timeDefined timeAdmitted.1 startData.positive.1.ne'
  have cancellation : startData.form.matrix.a * target.eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
      metric.xx.eval (Point.environment (base.eval ⟨time, 0⟩)) := by
    rewrite [ratio]
    exact (show ∀ first last : Rational, first * (last / first) = (last / first) * first from
      fun first last => Fraction.Field.mul_comm _ _) _ _ |>.trans
        (Fraction.Field.div_mul_cancel_of_ne _ _ startData.positive.1.ne')
  apply normalizer_paid_of_expression target normalizer count normalizerOriginal direction start time
    startData.form.matrix.a startData.positive.1
    (normalizerTarget_defined metric base _ target targetOriginal ⟨time, 0⟩ timeDefined
      timeAdmitted.1 startData.positive.1.ne') expression
  · rewrite [expressionOriginal]
    exact (composed.horizontal_defined 0 time).mpr after.1
  · rewrite [expressionOriginal]
    exact (composed.horizontal_defined 0 start).mpr before.1
  · rewrite [expressionOriginal]
    change (composed.horizontal 0).eval (⟨time, 0⟩ : Canonical) = _
    rewrite [composed.horizontal_eval 0 time after.1]
    change (⟨composed.eval (Point.environment (⟨time, 0⟩ : Point Rational)), 0⟩ : Canonical) = _
    rewrite [after.2, cancellation]
    rfl
  · rewrite [expressionOriginal]
    change (composed.horizontal 0).eval (⟨start, 0⟩ : Canonical) = _
    rewrite [composed.horizontal_eval 0 start before.1]
    change (⟨composed.eval (Point.environment (⟨start, 0⟩ : Point Rational)), 0⟩ : Canonical) = _
    rewrite [before.2, startCoefficient]
    rfl
  · exact secant
  · exact lowerPositive
  · exact lowerBound
  · exact partialPaid

/-- The same squared-width seed budget has a uniform relative bound from the two genuine coefficient floors.

Both endpoint coefficients retain their own positive values. Cancellation
of their true ratio leaves one factor of each coefficient, so the estimate
uses neither a cell-count exponential nor an ordering of the signed width.
-/
theorem relative_seed_budget_le (initial current floor coefficientScale width : Rational) (count : Nat)
    (initialPositive : 0 < initial) (currentPositive : 0 < current) (floorPositive : 0 < floor)
    (initialFloor : floor ≤ initial) (currentFloor : floor ≤ current)
    (scaleNonnegative : 0 ≤ coefficientScale) :
    quarterRadius
        (width ^ 2 * coefficientScale / (4 * initial ^ 2)) count / (current / initial) ≤
      width ^ 2 * (coefficientScale / (4 * floor ^ 2)) := by
  have numeratorNonnegative := Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct width) scaleNonnegative
  have initialSquarePositive : 0 < initial ^ 2 :=
    (Arithmetic.mul_pos_direct initialPositive initialPositive).trans_eq (by ring1)
  have firstDenominator := Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 4) initialSquarePositive
  have residualNonnegative := Field.div_nonneg_direct numeratorNonnegative firstDenominator.le
  have rate := quarterRadius_antitone residualNonnegative
    (Nat.zero_le count)
  rewrite [quarterRadius_eq_mul_pow _ 0,
    show (1 / 4 : Rational) ^ 0 = 1 from rfl, Fraction.Field.mul_one_direct] at rate
  have ratioPositive := Field.div_pos_direct currentPositive initialPositive
  have first := Field.divide_mono rate ratioPositive
  have denominator : (4 * initial ^ 2) * (current / initial) = 4 * initial * current := by
    calc
      _ = (4 * initial) * ((current / initial) * initial) := by ring1
      _ = (4 * initial) * current := congrArg (4 * initial * ·)
        (Fraction.Field.div_mul_cancel_of_ne current initial initialPositive.ne')
      _ = _ := by ring1
  have coefficientProduct := Arithmetic.mul_le_mul_direct initialFloor currentFloor floorPositive.le
    initialPositive.le
  have denominatorFloor : 4 * floor ^ 2 ≤ 4 * initial * current :=
    (show 4 * floor ^ 2 = 4 * (floor * floor) by ring1).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct coefficientProduct
        (by decide : (0 : Rational) ≤ 4)).trans_eq (by ring1))
  have floorSquarePositive : 0 < floor ^ 2 :=
    (Arithmetic.mul_pos_direct floorPositive floorPositive).trans_eq (by ring1)
  have last := Field.div_le_div_of_nonneg_left_direct numeratorNonnegative
    (Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 4) floorSquarePositive) denominatorFloor
  calc
    _ ≤ (width ^ 2 * coefficientScale / (4 * initial ^ 2)) / (current / initial) := first
    _ = (width ^ 2 * coefficientScale) / ((4 * initial ^ 2) * (current / initial)) :=
      by
        simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
        ring1
    _ = (width ^ 2 * coefficientScale) / (4 * initial * current) :=
      congrArg (fun value : Rational => (width ^ 2 * coefficientScale) / value) denominator
    _ ≤ (width ^ 2 * coefficientScale) / (4 * floor ^ 2) := last
    _ = _ := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1

end Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Coframe

end
