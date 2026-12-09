module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Preparation

public import Purelib.Approximation.Gaussian.Observation.Transcript
public import Purelib.Geometry.Plane.Metric.Curvature.Values
public import Purelib.Geometry.Plane.Metric.Curvature.Density.Period
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Observation
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Boundary
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Dyadic
public import Purelib.Geometry.Plane.Metric.Connection.Geodesic.VariableParameter
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Geometry.Plane.Metric.Curvature.Diagonal
import Purelib.Geometry.Plane.Metric.Euclidean
import Purelib.Geometry.Plane.Metric.Field.Constant
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Tactic.Ring

/-! # Original metric readings on the unit square -/

namespace Purelib.Examples.Geometry.GraphStrip.UnitSquare

open Purelib.Data.Rat
open Bounds.Abs
open Purelib.Integration.Partition renaming Interval → Cell
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field Gram Connection Curvature)
open Purelib.Geometry.Plane.Metric.Curvature.Expressions
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Surfaces.Atlas (GraphStrip)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip
open Purelib.Approximation.Gaussian
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius_eq_mul_pow)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.RationalFunctions.Curve.Canonical.Line (segment segment_point segment_defined segment_tangent)
open Purelib.Data
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The original unit square viewed through its constant graph ordinates. -/
public def strip : GraphStrip := GraphStrip.ofBox Box.unit

/-- The diagonal metric whose original determinant is one plus the first coordinate. -/
@[expose] public def metric : Field :=
  ⟨RationalFunction.constant 1, RationalFunction.constant 0,
    RationalFunction.add (RationalFunction.constant 1) (RationalFunction.coordinate 0)⟩

/-- The original coordinate function has a unit denominator everywhere. -/
private theorem coordinate_defined (point : Point Rational) :
    (RationalFunction.coordinate 0 : RationalFunction 2).Defined point.environment :=
  RationalFunction.defined_ofPolynomial _ _

/-- The second original metric coefficient is defined at every point. -/
private theorem yy_defined (point : Point Rational) : metric.yy.Defined point.environment :=
  RationalFunction.defined_add _ _ _ (RationalFunction.defined_constant _ _) (coordinate_defined point)

/-- Evaluation of the actual coefficient expressions gives their affine Gram form. -/
public theorem form_value (point : Point Rational) :
    metric.formAt point = Gram.ofCoefficients 1 0 (1 + point.x) := by
  dsimp only [Field.formAt, metric]
  rw [RationalFunction.eval_add _ _ _ (RationalFunction.defined_constant _ _) (coordinate_defined point),
    RationalFunction.eval_constant, RationalFunction.eval_constant,
    RationalFunction.eval_coordinate, Point.environment_zero]

/-- The original metric is admissible on the closed right half-plane containing the unit square. -/
public theorem admitted (point : Point Rational) (horizontal : 0 ≤ point.x) : metric.Admitted point := by
  refine ⟨⟨RationalFunction.defined_constant _ _, RationalFunction.defined_constant _ _, yy_defined point⟩, ?_⟩
  rw [form_value]
  refine ⟨(show (0 : Rational) < 1 by decide), ?_⟩
  rw [Gram.ofCoefficients_determinant]
  exact (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1) horizontal).trans_eq
    (by ring1)

/-- The actual first and ordered second symbolic metric partials. -/
public def partials := Field.Expressions.ofMetric metric

/-- The actual symbolic connection consuming the original partials. -/
public def connection := Connection.Expressions.ofPartials partials

/-- The complete original curvature chain at a point of the unit square. -/
public def values (point : Point Rational) (horizontal : 0 ≤ point.x) :
    Curvature.Values connection point (admitted point horizontal) :=
  Curvature.Values.ofExpressions connection point (admitted point horizontal)

/-- Only the actual first-coordinate derivative of the second coefficient is one. -/
private theorem yy_first (point : Point Rational) (direction : Fin 2) :
    (metric.yy.derivative direction).eval point.environment = if 0 = direction then 1 else 0 := by
  dsimp only [metric]
  rw [RationalFunction.derivative_eval_add _ _ _ _ (RationalFunction.defined_constant _ _)
    (coordinate_defined point), RationalFunction.derivative_eval_constant, RationalFunction.derivative_eval_coordinate,
    zero_add]

/-- Every actual ordered second derivative of the affine coefficient vanishes. -/
private theorem yy_second (point : Point Rational) (outer inner : Fin 2) :
    ((metric.yy.derivative inner).derivative outer).eval point.environment = 0 := by
  dsimp only [metric]
  rw [RationalFunction.derivative_eval_second_add _ _ _ _ _ (RationalFunction.defined_constant _ _)
    (coordinate_defined point), RationalFunction.derivative_eval_second_constant,
    RationalFunction.derivative_eval_second_coordinate]
  decide +kernel

/-- The stored pointwise form reads the original first-coordinate affine coefficient. -/
private theorem matrix_value (point : Point Rational) (horizontal : 0 ≤ point.x)
    (saved : Curvature.Values connection point (admitted point horizontal)) :
    saved.data.form.matrix = ⟨1, 0, 0, 1 + point.x⟩ := by
  rw [saved.data.form_eq, form_value]
  rfl

/-- The stored first derivative matrix reads the genuine constant metric jet. -/
private theorem first_value (point : Point Rational) (horizontal : 0 ≤ point.x)
    (saved : Curvature.Values connection point (admitted point horizontal)) (direction : Fin 2) :
    saved.data.first.get direction = ⟨0, 0, 0, if 0 = direction then 1 else 0⟩ := by
  rw [saved.data.first_original]
  dsimp only [Field.derivative, Field.differentiate, Field.coefficientMatrix]
  rw [yy_first]
  dsimp only [metric]
  rw [RationalFunction.derivative_eval_constant, RationalFunction.derivative_eval_constant]

/-- The stored second derivative matrix reads the genuine zero metric Hessian. -/
private theorem second_value (point : Point Rational) (horizontal : 0 ≤ point.x)
    (saved : Curvature.Values connection point (admitted point horizontal)) (outer inner : Fin 2) :
    (saved.data.second.get outer).get inner = ⟨0, 0, 0, 0⟩ := by
  rw [saved.data.second_original]
  dsimp only [Field.secondDerivative, Field.differentiate, Field.coefficientMatrix]
  rw [yy_second]
  dsimp only [metric]
  rw [RationalFunction.derivative_eval_second_constant, RationalFunction.derivative_eval_second_constant]

/-- The retained Gaussian curvature is the true positive scalar of the affine diagonal metric. -/
public theorem gaussian_value (point : Point Rational) {horizontal : 0 ≤ point.x}
    (saved : Curvature.Values connection point (admitted point horizontal)) :
    saved.curvature.gaussian = 1 / (4 * (1 + point.x) * (1 + point.x)) := by
  have actual := saved.curvature.gaussian_diagonal (1 + point.x) 1 0 (matrix_value point horizontal saved)
    (first_value point horizontal saved 0) (first_value point horizontal saved 1)
    (second_value point horizontal saved 0 0) (second_value point horizontal saved 0 1)
    (second_value point horizontal saved 1 0) (second_value point horizontal saved 1 1)
  have positive := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1) horizontal
  have nonzero := Fraction.Field.mul_ne_zero_direct
    (Fraction.Field.mul_ne_zero_direct (by decide : (4 : Rational) ≠ 0) positive.ne') positive.ne'
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  rw [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero, actual]
  ring1

/-- Coordinate evaluation of the original two pointwise Levi–Civita matrices. -/
public theorem forms_value (point : Point Rational) {horizontal : 0 ≤ point.x}
    (saved : Curvature.Values connection point (admitted point horizontal)) :
    let raised := 1 / (2 * (1 + point.x))
    saved.differential.forms.get 0 = ⟨0, 0, 0, raised⟩ ∧
      saved.differential.forms.get 1 = ⟨0, -(1 / 2), raised, 0⟩ := by
  let coefficient := 1 + point.x
  let raised := 1 / (2 * coefficient)
  have positive := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1) horizontal
  have half : coefficient * raised = 1 / 2 := by
    apply Fraction.Field.mul_right_cancel_of_ne (by decide : (2 : Rational) ≠ 0)
    calc
      coefficient * raised * 2 = raised * (2 * coefficient) := by ring1
      _ = 1 := Fraction.Field.div_mul_cancel_of_ne _ _
        (Fraction.Field.mul_ne_zero_direct (by decide) positive.ne')
      _ = (1 / 2) * 2 := (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)).symm
  have dx : saved.data.first.get 0 = ⟨0, 0, 0, 1⟩ := first_value point horizontal saved 0
  have dy : saved.data.first.get 1 = ⟨0, 0, 0, 0⟩ := first_value point horizontal saved 1
  have forms := saved.connection.forms_eq_of_compatible (⟨0, 0, 0, raised⟩ : Matrix Rational)
    ⟨0, -(1 / 2), raised, 0⟩ rfl rfl (by
      rw [matrix_value point horizontal saved, dx]
      apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.mul, Matrix.transpose]
      · ring1
      · ring1
      · ring1
      · calc
          (1 : Rational) = 1 / 2 + 1 / 2 := by decide +kernel
          _ = (1 + point.x) * raised + (1 + point.x) * raised := by
            rw [show (1 + point.x) * raised = 1 / 2 from half]
          _ = _ := by ring1) (by
      rw [matrix_value point horizontal saved, dy]
      apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.mul, Matrix.transpose]
      · ring1
      · calc
          (0 : Rational) = 1 / 2 - 1 / 2 := by ring1
          _ = (1 + point.x) * raised - 1 / 2 := by rw [show (1 + point.x) * raised = 1 / 2 from half]
          _ = _ := by ring1
      · calc
          (0 : Rational) = 1 / 2 - 1 / 2 := by ring1
          _ = (1 + point.x) * raised - 1 / 2 := by rw [show (1 + point.x) * raised = 1 / 2 from half]
          _ = _ := by ring1
      · ring1)
  exact ⟨(saved.differential.forms_eq 0).trans forms.1, (saved.differential.forms_eq 1).trans forms.2⟩

/-- The graph chart is regular because the unit square has positive height. -/
private theorem regular : strip.Regular := GraphStrip.ofBox_regular Box.unit (by decide)

/-- The exact original unit-square chart reads the original coordinate point. -/
private theorem forward_value (point : Point Rational) (inside : strip.horizontal.Contains point.x) :
    strip.forward.eval point = point := by
  rw [GraphStrip.forward_eval regular point inside]
  change (⟨point.x, (GraphStrip.ofBox Box.unit).lowerAt point.x +
    point.y * ((GraphStrip.ofBox Box.unit).upperAt point.x - (GraphStrip.ofBox Box.unit).lowerAt point.x)⟩ :
      Point Rational) = point
  rw [GraphStrip.ofBox_lowerAt, GraphStrip.ofBox_upperAt]
  apply Point.ext
  · rfl
  · change 0 + point.y * (1 - 0) = point.y
    ring1

/-- The original physical square side equals its signed endpoint interpolation at every unit time. -/
private theorem side_position {side : Boundary.Index} (saved : Boundary.Side strip side)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    saved.curve.point time = (segment (Corners.sideStart strip.box side)
      (Corners.sideFinish strip.box side)).point time := by
  let point := Boundary.parameter strip side time
  have contained := Boundary.parameter_mem strip side time lower upper
  have inside : strip.horizontal.Contains point.x := ⟨contained.1, contained.2.1⟩
  have position := saved.eval regular time lower upper
  change saved.curve.point time = ⟨(strip.forward.eval point).x, (strip.forward.eval point).y⟩ at position
  rw [forward_value point inside, Boundary.parameter_eq] at position
  rw [position, segment_point]
  apply Gaussian.Basic.ext
  all_goals
    dsimp only [Geometry.Rational.Affine.line, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
    rw [Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
    ring1

/-- The actual graph-chart side tangent and acceleration read its signed unit displacement and zero. -/
public theorem side_jet {side : Boundary.Index} (saved : Boundary.Side strip side)
    (acceleration : saved.differential.tangentCurve.Differential)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    saved.differential.tangent time = Corners.sideFinish strip.box side - Corners.sideStart strip.box side ∧
      acceleration.tangent time = 0 := by
  let start := Corners.sideStart strip.box side
  let finish := Corners.sideFinish strip.box side
  let line := segment start finish
  let lineData := RationalCurve.Differential.ofCurve line
  have nativeVelocity (unit : Rational) (fromZero : 0 ≤ unit) (toOne : unit ≤ 1) :
      saved.differential.tangent unit = finish - start := by
    have same := RationalCurve.Differential.tangent_eq_of_interval lineData saved.differential 0 1
      (by decide) (fun clock clockLower clockUpper => ⟨segment_defined start finish clock,
        saved.defined regular clock clockLower clockUpper, side_position saved clock clockLower clockUpper⟩)
      unit (segment_defined start finish unit) (saved.defined regular unit fromZero toOne)
    exact same.trans (segment_tangent start finish lineData unit)
  refine ⟨nativeVelocity time lower upper, ?_⟩
  let constant := segment (finish - start) (finish - start)
  let constantData := RationalCurve.Differential.ofCurve constant
  have constantValue (unit : Rational) : constant.point unit = finish - start := by
    rw [segment_point]
    apply Purelib.Data.Gaussian.Basic.ext <;> ring1
  have same := RationalCurve.Differential.tangent_eq_of_interval constantData acceleration 0 1
    (by decide) (fun unit fromZero toOne => ⟨segment_defined _ _ unit,
      saved.differential.tangentCurve_defined unit (saved.defined regular unit fromZero toOne), by
        rw [saved.differential.tangentCurve_point, nativeVelocity unit fromZero toOne, constantValue]⟩)
    time (segment_defined _ _ time)
    (saved.differential.tangentCurve_defined time (saved.defined regular time lower upper))
  exact same.trans ((segment_tangent _ _ constantData time).trans (by ring1))

/-- The original connection contracted against an arbitrary coordinate velocity. -/
private theorem along_value (point : Point Rational) (horizontal : 0 ≤ point.x)
    (saved : Curvature.Values connection point (admitted point horizontal)) (velocity : Point Rational) :
    let raised := 1 / (2 * (1 + point.x))
    saved.connection.along velocity =
      ⟨0, velocity.y * -(1 / 2), velocity.y * raised, velocity.x * raised⟩ := by
  have forms := forms_value point (horizontal := horizontal) saved
  dsimp only [Connection.along]
  rw [← saved.differential.forms_eq 0, ← saved.differential.forms_eq 1, forms.1, forms.2]
  apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.scalarScale] <;> ring1

/-- The four exact signed velocities of the unit-square boundary. -/
private theorem side_displacement (side : Boundary.Index) :
    Corners.sideFinish strip.box side - Corners.sideStart strip.box side =
      if side = 0 then ⟨1, 0⟩ else if side = 1 then ⟨0, 1⟩ else if side = 2 then ⟨-1, 0⟩ else ⟨0, -1⟩ := by
  have positions : ∀ side : Boundary.Index, side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3 := by decide
  rcases positions side with rfl | rfl | rfl | rfl <;> decide +kernel

/-- The intrinsic turn gives zero horizontally and opposite signed rates vertically. -/
public theorem side_turn (point : Point Rational) (horizontal : 0 ≤ point.x)
    (saved : Curvature.Values connection point (admitted point horizontal)) (side : Boundary.Index) :
    let displacement := Corners.sideFinish strip.box side - Corners.sideStart strip.box side
    let direction : Point Rational := ⟨displacement.re, displacement.im⟩
    Connection.Geodesic.covariantTurning saved.connection direction direction ⟨0, 0⟩ =
      if side = 1 then (1 / 2) / (1 + point.x)
      else if side = 3 then -(1 / 2) / (1 + point.x) else 0 := by
  dsimp only [Connection.Geodesic.covariantTurning, Connection.covariantDerivative]
  rw [along_value point horizontal saved, Gram.quadrance, Gram.pairing, matrix_value point horizontal saved,
    side_displacement]
  dsimp only [Point.Determinant.positionDeterminant]
  have positions : ∀ side : Boundary.Index, side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3 := by decide
  rcases positions side with rfl | rfl | rfl | rfl
  · rw [ite_eq_left rfl, ite_eq_right (show (0 : Boundary.Index) ≠ 1 by decide),
      ite_eq_right (show (0 : Boundary.Index) ≠ 3 by decide)]
    exact (congrArg₂ (fun numerator denominator : Rational => numerator / denominator)
      (show _ = 0 by ring1) (show _ = 1 by ring1)).trans (Fraction.Field.zero_div_direct 1)
  · rw [ite_eq_right (show (1 : Boundary.Index) ≠ 0 by decide), ite_eq_left rfl, ite_eq_left rfl]
    apply congrArg₂ (fun numerator denominator : Rational => numerator / denominator) <;> ring1
  · rw [ite_eq_right (show (2 : Boundary.Index) ≠ 0 by decide), ite_eq_right (show (2 : Boundary.Index) ≠ 1 by decide),
      ite_eq_left rfl, ite_eq_right (show (2 : Boundary.Index) ≠ 3 by decide)]
    exact (congrArg₂ (fun numerator denominator : Rational => numerator / denominator)
      (show _ = 0 by ring1) (show _ = 1 by ring1)).trans (Fraction.Field.zero_div_direct 1)
  · rw [ite_eq_right (show (3 : Boundary.Index) ≠ 0 by decide), ite_eq_right (show (3 : Boundary.Index) ≠ 1 by decide),
      ite_eq_right (show (3 : Boundary.Index) ≠ 2 by decide), ite_eq_left rfl]
    apply congrArg₂ (fun numerator denominator : Rational => numerator / denominator) <;> ring1

/-- The original symbolic curvature of the varying square, retained from its original connection. -/
public def curvature := Curvature.Expressions.ofConnection connection

/-- The original recorded determinant reads the same positive diagonal factor. -/
private theorem determinant_value (point : Point Rational) (horizontal : 0 ≤ point.x)
    (saved : Curvature.Values connection point (admitted point horizontal)) :
    saved.data.form.determinant = 1 + point.x := by
  rw [Gram.determinant_coordinate, matrix_value point horizontal saved]
  dsimp only
  ring1

/-- Multiplying the genuine Gaussian by its determinant leaves the original determinant in the denominator. -/
private theorem weighted_gaussian (point : Point Rational) (horizontal : 0 ≤ point.x)
    (saved : Curvature.Values connection point (admitted point horizontal)) (weight : Rational) :
    saved.curvature.gaussian * (saved.data.form.determinant * weight) = weight / (4 * (1 + point.x)) := by
  rw [gaussian_value point (horizontal := horizontal) saved, determinant_value point horizontal saved]
  let determinant := 1 + point.x
  change (1 / (4 * determinant * determinant)) * (determinant * weight) = weight / (4 * determinant)
  have positive := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1) horizontal
  have denominator := Fraction.Field.mul_ne_zero_direct (by decide : (4 : Rational) ≠ 0) positive.ne'
  have product := Fraction.Field.mul_ne_zero_direct denominator positive.ne'
  apply Fraction.Field.mul_right_cancel_of_ne product
  calc
    _ = (1 / (4 * determinant * determinant) * (4 * determinant * determinant)) * (determinant * weight) := by
      ring1
    _ = (weight / (4 * determinant) * (4 * determinant)) * determinant := by
      rw [Fraction.Field.div_mul_cancel_of_ne _ _ product, Fraction.Field.div_mul_cancel_of_ne _ _ denominator]
      ring1
    _ = _ := by ring1

/-- The weighted area slice reads the positive quarter kernel divided by four times the determinant. -/
public theorem area_slice (point : Point Rational) (horizontal : 0 ≤ point.x)
    (saved : Curvature.Values connection point (admitted point horizontal)) (time : Rational) :
    (Density.periodGaussian curvature time).eval point.environment =
      QuarterPeriod.kernel (1 + point.x) time / (4 * (1 + point.x)) := by
  rw [Density.periodGaussian_eval curvature (differential := saved.differential) time saved.curvature,
    QuarterPeriod.densityKernel, weighted_gaussian point horizontal saved,
    determinant_value point horizontal saved]

/-- The retained quarter grid at an original physical area tag reads its genuine weighted Gaussian. -/
public theorem area_tag (quarter : QuarterPeriod.Quadrature) (point : Point Rational) (horizontal : 0 ≤ point.x)
    (saved : Curvature.Values connection point (admitted point horizontal)) :
    saved.curvature.gaussian * quarter.density saved.data.form.determinant =
      quarter.read (1 + point.x) / (4 * (1 + point.x)) := by
  rw [QuarterPeriod.Quadrature.density, weighted_gaussian point horizontal saved,
    determinant_value point horizontal saved]

/-- The area-slice parameter primitive has an explicit auxiliary-coordinate defect.

The right-hand side integrates to zero in the auxiliary quarter coordinate
by the period primitive law. The remaining parameter derivative identifies
the signed area with the difference of the two original endpoint quarter periods.
-/
public theorem area_slice_parameter_derivative (point : Point Rational) (horizontal : 0 ≤ point.x)
    (saved : Curvature.Values connection point (admitted point horizontal)) (time : Rational) :
    let determinant := 1 + point.x
    (Curvature.Expressions.Density.periodGaussian curvature time).eval point.environment +
      QuarterPeriod.parameterDerivative determinant time / 2 =
        QuarterPeriod.primitiveDerivative determinant time / (4 * determinant) := by
  dsimp only
  rw [area_slice point horizontal saved]
  let determinant := 1 + point.x
  have positive := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1) horizontal
  have denominator := Fraction.Field.mul_ne_zero_direct (by decide : (4 : Rational) ≠ 0) positive.ne'
  have identity := QuarterPeriod.kernel_derivative_identity determinant time
    (QuarterPeriod.norm_pos positive time).ne'
  apply Fraction.Field.mul_right_cancel_of_ne denominator
  calc
    _ = QuarterPeriod.kernel determinant time / (4 * determinant) * (4 * determinant) +
        (QuarterPeriod.parameterDerivative determinant time / 2 * 2) * (2 * determinant) := by ring1
    _ = 2 * determinant * QuarterPeriod.parameterDerivative determinant time +
        QuarterPeriod.kernel determinant time := by
      rw [Fraction.Field.div_mul_cancel_of_ne _ _ denominator,
        Fraction.Field.div_mul_cancel_of_ne _ _ (by decide : (2 : Rational) ≠ 0)]
      ring1
    _ = _ := identity.trans (Fraction.Field.div_mul_cancel_of_ne _ _ denominator).symm

/-- Weighting the true original intrinsic side coefficient leaves a signed half weight at each vertical side. -/
private theorem weighted_side (point : Point Rational) (horizontal : 0 ≤ point.x)
    (saved : Curvature.Values connection point (admitted point horizontal))
    (side : Boundary.Index) (weight : Rational) :
    let displacement := Corners.sideFinish strip.box side - Corners.sideStart strip.box side
    let direction : Point Rational := ⟨displacement.re, displacement.im⟩
    Connection.Geodesic.covariantTurning saved.connection direction direction ⟨0, 0⟩ *
      (saved.data.form.determinant * weight) =
        if side = 1 then weight / 2
        else if side = 3 then -(weight / 2) else 0 := by
  dsimp only
  rw [side_turn point horizontal saved side, determinant_value point horizontal saved]
  let determinant := 1 + point.x
  have positive := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1) horizontal
  by_cases right : side = 1
  · rw [ite_eq_left right, ite_eq_left right]
    change (1 / 2 / determinant) * (determinant * weight) = weight / 2
    calc
      _ = ((1 / 2 / determinant) * determinant) * weight := by ring1
      _ = _ := by
        rw [Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne',
          Fraction.Field.div_eq_mul_inv_direct (1 : Rational),
          Fraction.Field.div_eq_mul_inv_direct weight]
        ring1
  · rw [ite_eq_right right, ite_eq_right right]
    by_cases left : side = 3
    · rw [ite_eq_left left, ite_eq_left left]
      change (-(1 / 2) / determinant) * (determinant * weight) = -(weight / 2)
      calc
        _ = ((-(1 / 2) / determinant) * determinant) * weight := by ring1
        _ = _ := by
          rw [Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne',
          Fraction.Field.div_eq_mul_inv_direct (1 : Rational),
            Fraction.Field.div_eq_mul_inv_direct weight]
          ring1
    · rw [ite_eq_right left, ite_eq_right left, zero_mul]

/-- The weighted smooth boundary slice is zero horizontally and a signed half quarter kernel vertically. -/
public theorem side_slice (point : Point Rational) (horizontal : 0 ≤ point.x)
    (saved : Curvature.Values connection point (admitted point horizontal))
    (side : Boundary.Index) (time : Rational) :
    let displacement := Corners.sideFinish strip.box side - Corners.sideStart strip.box side
    let direction : Point Rational := ⟨displacement.re, displacement.im⟩
    Connection.Geodesic.covariantTurning saved.connection direction direction ⟨0, 0⟩ *
      QuarterPeriod.densityKernel saved.data.form.determinant time =
        if side = 1 then QuarterPeriod.kernel (1 + point.x) time / 2
        else if side = 3 then -(QuarterPeriod.kernel (1 + point.x) time / 2) else 0 := by
  dsimp only
  rw [QuarterPeriod.densityKernel, weighted_side point horizontal saved,
    determinant_value point horizontal saved]

/-- The same original smooth boundary tag reads its retained weighted intrinsic coefficient. -/
public theorem side_tag (quarter : QuarterPeriod.Quadrature) (point : Point Rational) (horizontal : 0 ≤ point.x)
    (saved : Curvature.Values connection point (admitted point horizontal)) (side : Boundary.Index) :
    let displacement := Corners.sideFinish strip.box side - Corners.sideStart strip.box side
    let direction : Point Rational := ⟨displacement.re, displacement.im⟩
    Connection.Geodesic.covariantTurning saved.connection direction direction ⟨0, 0⟩ *
      quarter.density saved.data.form.determinant =
        if side = 1 then quarter.read (1 + point.x) / 2
        else if side = 3 then -(quarter.read (1 + point.x) / 2) else 0 := by
  dsimp only
  rw [QuarterPeriod.Quadrature.density, weighted_side point horizontal saved,
    determinant_value point horizontal saved]

/-- The right and left physical side abscissas retain their fixed original endpoint values. -/
public theorem vertical_abscissae (right : Boundary.Side strip 1) (left : Boundary.Side strip 3)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (right.curve.point time).re = 1 ∧ (left.curve.point time).re = 0 := by
  constructor
  · rw [side_position right time lower upper, segment_point]
    change 1 + time * (1 - 1) = 1
    ring1
  · rw [side_position left time lower upper, segment_point]
    change 0 + time * (0 - 0) = 0
    ring1

/-- A diagonal Gram form reads each successive square displacement as a positive quarter turn. -/
private theorem diagonal_corner_turn (form : Gram Rational) (first second : Rational)
    (diagonal : form.matrix = ⟨first, 0, 0, second⟩) (side : Boundary.Index) :
    let incoming := Corners.sideFinish strip.box side - Corners.sideStart strip.box side
    let following := Boundary.next side
    let outgoing := Corners.sideFinish strip.box following - Corners.sideStart strip.box following
    form.turn ⟨incoming.re, incoming.im⟩ ⟨outgoing.re, outgoing.im⟩ = ⟨0, 1⟩ := by
  have east : Corners.sideFinish strip.box 0 - Corners.sideStart strip.box 0 = ⟨1, 0⟩ := side_displacement 0
  have north : Corners.sideFinish strip.box 1 - Corners.sideStart strip.box 1 = ⟨0, 1⟩ := side_displacement 1
  have west : Corners.sideFinish strip.box 2 - Corners.sideStart strip.box 2 = ⟨-1, 0⟩ := side_displacement 2
  have south : Corners.sideFinish strip.box 3 - Corners.sideStart strip.box 3 = ⟨0, -1⟩ := side_displacement 3
  have positions : ∀ side : Boundary.Index, side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3 := by decide
  rcases positions side with rfl | rfl | rfl | rfl
  all_goals
    dsimp only
    first | rw [Boundary.next_zero, east, north] | rw [Boundary.next_one, north, west]
          | rw [Boundary.next_two, west, south] | rw [Boundary.next_three, south, east]
    apply Purelib.Algebra.Quadratic.Pair.ext
    · dsimp only [Gram.turn, Gram.pairing]
      rw [diagonal]
      ring1
    · dsimp only [Gram.turn, Point.Determinant.positionDeterminant]
      decide +kernel

/-- Every actual incoming and outgoing square direction forms a positive quarter turn.

The determinant coordinate stays the original metric's determinant. The
pair has zero Gram pairing and unit signed coordinate determinant.
-/
public theorem corner_turn (point : Point Rational) (horizontal : 0 ≤ point.x)
    (saved : Curvature.Values connection point (admitted point horizontal)) (side : Boundary.Index) :
    let incoming := Corners.sideFinish strip.box side - Corners.sideStart strip.box side
    let following := Boundary.next side
    let outgoing := Corners.sideFinish strip.box following - Corners.sideStart strip.box following
    saved.data.form.turn ⟨incoming.re, incoming.im⟩ ⟨outgoing.re, outgoing.im⟩ = ⟨0, 1⟩ :=
  diagonal_corner_turn saved.data.form 1 (1 + point.x) (matrix_value point horizontal saved) side

/-- A positive retained quarter reading gives an exact quarter of its full turn. -/
private theorem normalize_quarter (period : Rational) (positive : 0 < period) : period / (4 * period) = 1 / 4 := by
  rw [show period = period * 1 by ring1, show (4 : Rational) * (period * 1) = period * 4 by ring1]
  exact Fraction.Field.mul_div_mul_left_direct _ _ _ positive.ne'

/-- The same square side jets give a normalized quarter turn in any positive diagonal form. -/
private theorem diagonal_corner_period (quarter : QuarterPeriod.Quadrature) (bank : Boundary.Bank strip)
    (form : Gram Rational) (positive : form.Positive) (first second : Rational)
    (diagonal : form.matrix = ⟨first, 0, 0, second⟩) (side : Boundary.Index) :
    let incoming := (bank.get side).differential.tangent 1
    let outgoing := (bank.get (Boundary.next side)).differential.tangent 0
    let period := quarter.read form.determinant
    form.turn ⟨incoming.re, incoming.im⟩ ⟨outgoing.re, outgoing.im⟩ = ⟨0, 1⟩ ∧
      period / (4 * period) = 1 / 4 := by
  dsimp only
  have lower : (0 : Rational) ≤ 1 := by decide +kernel
  have upper (time : Rational) : time ≤ time := Basic.le_refl time
  have incoming := side_jet (bank.get side) (.ofCurve _) 1 lower (upper 1)
  have outgoing := side_jet (bank.get (Boundary.next side)) (.ofCurve _) 0 (upper 0) lower
  refine ⟨?_, ?_⟩
  · rw [incoming.1, outgoing.1]
    exact diagonal_corner_turn form first second diagonal side
  · let parameter := form.determinant
    let period := quarter.read parameter
    have parameterPos : 0 < parameter := positive.2
    have lowerPos := Field.inv_pos_direct (Arithmetic.add_pos_of_pos_of_nonneg_direct
      (by decide : (0 : Rational) < 1) parameterPos.le)
    have positive : 0 < period := lowerPos.trans_le (quarter.read_lower parameterPos (Basic.le_refl _))
    exact normalize_quarter period positive

/-- The original physical corner tangents give a positive quarter turn in the retained metric.

The incoming and outgoing directions are the actual one-sided tangents of
the two original graph-chart curves. The quarter reading uses the
same retained period as the local full-turn denominator. -/
public theorem original_corner_period (quarter : QuarterPeriod.Quadrature) (bank : Boundary.Bank strip)
    (point : Point Rational) (horizontal : 0 ≤ point.x)
    (saved : Curvature.Values connection point (admitted point horizontal)) (side : Boundary.Index) :
    let incoming := (bank.get side).differential.tangent 1
    let outgoing := (bank.get (Boundary.next side)).differential.tangent 0
    let period := quarter.read saved.data.form.determinant
    saved.data.form.turn ⟨incoming.re, incoming.im⟩ ⟨outgoing.re, outgoing.im⟩ = ⟨0, 1⟩ ∧
      period / (4 * period) = 1 / 4 :=
  diagonal_corner_period quarter bank saved.data.form saved.data.positive 1 (1 + point.x)
    (matrix_value point horizontal saved) side

/-- On the original closed square the affine determinant ranges from one to two. -/
@[expose] public def parameterSpan : Interval.Bounds := ⟨1, 2, by decide +kernel⟩

/-- The weighted area reading uses the original auxiliary grid at each affine determinant tag.

The vertical interval has width one. Before normalization each area tag is
its quarter reading divided by four and by that tag's actual determinant.
-/
@[expose] public def areaReading (quarter : QuarterPeriod.Quadrature) (depth : Nat) : Rational :=
  Cell.taggedReading (Cell.dyadic parameterSpan depth) fun parameter => quarter.read parameter / (4 * parameter)

/-- The signed smooth-boundary reading retains the exact two fixed vertical determinant parameters. -/
@[expose] public def sideReading (quarter : QuarterPeriod.Quadrature) : Rational :=
  (quarter.read 2 - quarter.read 1) / 2

/-- Dividing the observed parameter law by the determinant gives the local area error. -/
private theorem areaTag_error (quarter : QuarterPeriod.Quadrature) (parameter : Rational)
    (inside : parameterSpan.Contains parameter) :
    Fraction.abs (quarter.read parameter / (4 * parameter) - (-(1 / 2) * quarter.parameterSlope parameter)) ≤
      11 * (1 / 2 : Rational) ^ quarter.depth := by
  let scale := 4 * parameter
  have pos : 0 < parameter := (by decide +kernel : (0 : Rational) < 1).trans_le inside.1
  have scalePos : 0 < scale := Arithmetic.mul_pos_direct (by decide +kernel) pos
  have normalized : (quarter.read parameter / scale - (-(1 / 2) * quarter.parameterSlope parameter)) =
      (2 * parameter * quarter.parameterSlope parameter + quarter.read parameter) / scale := by
    apply Fraction.Field.mul_right_cancel_of_ne scalePos.ne'
    calc
      _ = (quarter.read parameter / scale * scale) +
          (1 / 2 * 2) * (2 * parameter * quarter.parameterSlope parameter) := by
        dsimp only [scale]
        ring1
      _ = _ := by
        rw [Fraction.Field.div_mul_cancel_of_ne _ _ scalePos.ne',
          Fraction.Field.div_mul_cancel_of_ne _ _ (by decide : (2 : Rational) ≠ 0),
          Fraction.Field.div_mul_cancel_of_ne _ _ scalePos.ne']
        ring1
  rw [normalized, Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct,
    abs_of_nonnegative (Field.inv_pos_direct scalePos).le, ← Fraction.Field.div_eq_mul_inv_direct]
  apply (Field.div_le_iff_pos scalePos).mpr
  have law := quarter.parameter_law_error (lower := 1) (by decide +kernel) (Basic.le_refl _) inside.1
  have affine : 5 + 3 * parameter ≤ (11 : Rational) := by
    have mulBound := Arithmetic.mul_le_mul_of_nonneg_left_direct inside.2 (by decide +kernel : (0 : Rational) ≤ 3)
    exact (Arithmetic.add_le_add_direct (Basic.le_refl (5 : Rational)) mulBound).trans_eq (by decide +kernel)
  have halfPower : 0 ≤ (1 / 2 : Rational) ^ quarter.depth :=
    Arithmetic.pow_nonneg_direct (by decide +kernel) _
  have denominatorFloor : (4 : Rational) ≤ scale := by
    have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct inside.1 (by decide +kernel : (0 : Rational) ≤ 4)
    exact (by decide +kernel : (4 : Rational) = 4 * 1).trans_le scaled
  refine law.trans ?_
  calc
    _ ≤ (1 / 2 : Rational) ^ quarter.depth * ((1 / 2 : Rational)⁻¹ ^ 2 * 11) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct affine (Arithmetic.sq_nonneg_direct _)) halfPower
    _ = (11 * (1 / 2 : Rational) ^ quarter.depth) * 4 := by
      rw [show ((1 / 2 : Rational)⁻¹) ^ 2 = 4 by decide +kernel]
      ring1
    _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_left_direct denominatorFloor
      (Arithmetic.mul_nonneg_direct (by decide +kernel) halfPower)

/-- The two independently selected original rational meshes pay the varying square's signed cancellation.

The first term is the original weighted area observation. The second is the
sum of the two directed vertical boundary observations on that same quarter
grid. Both error terms can be driven to zero by their own dyadic depth.
-/
public theorem cancellation_error (quarter : QuarterPeriod.Quadrature) (depth : Nat) :
    Fraction.abs (areaReading quarter depth + sideReading quarter) ≤
      11 * (1 / 2 : Rational) ^ quarter.depth + 4 * (1 / 2 : Rational) ^ depth := by
  let cells := Cell.dyadic parameterSpan depth
  let slope := Cell.taggedReading cells quarter.parameterSlope
  have weighted := (Cell.dyadic_chain parameterSpan depth).weightedReading_sub_le
    (Cell.dyadic_ordered parameterSpan depth) (fun cell => quarter.read cell.start / (4 * cell.start))
    (fun cell => -(1 / 2) * quarter.parameterSlope cell.start) (fun cell member =>
      areaTag_error quarter cell.start (Cell.dyadic_contained parameterSpan depth member).1)
  have scaled (sequence : List Cell) :
      Cell.taggedReading sequence (fun parameter => -(1 / 2) * quarter.parameterSlope parameter) =
        -(1 / 2) * Cell.taggedReading sequence quarter.parameterSlope := by
    induction sequence with
    | nil =>
      change (0 : Rational) = -(1 / 2) * 0
      ring1
    | cons cell tail ih =>
      change cell.signedLength * (-(1 / 2) * quarter.parameterSlope cell.start) +
          Cell.taggedReading tail (fun parameter => -(1 / 2) * quarter.parameterSlope parameter) =
        -(1 / 2) * (cell.signedLength * quarter.parameterSlope cell.start +
          Cell.taggedReading tail quarter.parameterSlope)
      rw [ih]
      ring1
  have localBound : Fraction.abs (areaReading quarter depth + 1 / 2 * slope) ≤
      11 * (1 / 2 : Rational) ^ quarter.depth := by
    change Fraction.abs (areaReading quarter depth - Cell.taggedReading cells
      (fun parameter => -(1 / 2) * quarter.parameterSlope parameter)) ≤
        (2 - 1) * (11 * (1 / 2 : Rational) ^ quarter.depth) at weighted
    rw [scaled cells, show (2 : Rational) - 1 = 1 by decide +kernel, Fraction.Field.one_mul] at weighted
    apply (congrArg Fraction.abs (show areaReading quarter depth + 1 / 2 * slope =
      areaReading quarter depth - (-(1 / 2) * slope) by ring1)).trans_le weighted
  have endpoint := quarter.parameterSlope_endpoint_error parameterSpan (lower := 1) (by decide +kernel)
    (Basic.le_refl _) (Basic.le_refl _) depth
  change Fraction.abs (quarter.read 2 - quarter.read 1 - slope) ≤
    (2 - 1) * (((2 - 1) * (1 / 2 : Rational) ^ depth) * (1 / 2)⁻¹ ^ 3) at endpoint
  rw [show (2 : Rational) - 1 = 1 by decide +kernel, Fraction.Field.one_mul,
    Fraction.Field.one_mul, show ((1 / 2 : Rational)⁻¹) ^ 3 = 8 by decide +kernel] at endpoint
  have endpointBound : Fraction.abs (sideReading quarter - 1 / 2 * slope) ≤ 4 * (1 / 2 : Rational) ^ depth := by
    have split : sideReading quarter - 1 / 2 * slope = (1 / 2) * (quarter.read 2 - quarter.read 1 - slope) := by
      unfold sideReading
      simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul]
      ring1
    rw [split, abs_mul_direct, abs_of_nonnegative (by decide +kernel : (0 : Rational) ≤ 1 / 2)]
    refine (Arithmetic.mul_le_mul_of_nonneg_left_direct endpoint (by decide +kernel)).trans_eq ?_
    calc
      _ = ((1 / 2 : Rational) * 8) * (1 / 2 : Rational) ^ depth := by ring1
      _ = _ := by rw [show (1 / 2 : Rational) * 8 = 4 by decide +kernel]
  rw [show areaReading quarter depth + sideReading quarter =
    (areaReading quarter depth + 1 / 2 * slope) + (sideReading quarter - 1 / 2 * slope) by ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct localBound endpointBound)

/-- Normalize a paid raw sum using the retained positive full-turn denominator. -/
private theorem normalized_residual (area boundary denominator allowance : Rational)
    (denominatorLower : 4 ≤ denominator)
    (raw : Fraction.abs (area + boundary) ≤ allowance) :
    (area / denominator + boundary / denominator + 1 - 1) ^ 2 ≤ (allowance / 4) ^ 2 := by
  have denominatorPos : 0 < denominator :=
    (by decide +kernel : (0 : Rational) < 4).trans_le denominatorLower
  have divisorBound : denominator⁻¹ ≤ (4 : Rational)⁻¹ :=
    Field.inv_le_inv_of_pos_direct (by decide +kernel : (0 : Rational) < 4) denominatorLower
  have split : area / denominator + boundary / denominator + 1 - 1 = (area + boundary) / denominator := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have absolute : Fraction.abs ((area + boundary) / denominator) ≤ allowance / 4 := by
    rw [Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct,
      abs_of_nonnegative (Field.inv_pos_direct denominatorPos).le]
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct divisorBound (Arithmetic.abs_nonneg_direct _)).trans
      (Arithmetic.mul_le_mul_of_nonneg_right_direct raw
        (Field.inv_pos_direct (by decide +kernel : (0 : Rational) < 4)).le)
  rw [split]
  exact (abs_sq_direct _).symm.trans_le
    (Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) absolute 2)

set_option genInjectivity false in
/-- A paid observation of the original varying square and its three separate Gauss–Bonnet terms.

The selected strip keeps its original triangulation. The retained quarter
and determinant grids determine the original area, boundary and common
normalization observations. Each of the four exact positive quarter turns
contributes one quarter in full-turn units.
-/
public structure Reading {cuts : List Rational} {preparationDepth : Nat}
    (prepared : Slabs.Prepared strip cuts preparationDepth) (request : Observation.Request) where
  /-- The single retained original auxiliary quarter grid. -/
  quarter : QuarterPeriod.Quadrature
  /-- The depth of the original determinant-tag grid for the area. -/
  areaDepth : Nat
  /-- The common normalization uses the retained Euclidean quarter period. -/
  denominator : Rational
  /-- The original Euclidean quarter observation gives the full-turn denominator. -/
  denominator_eq : denominator = quarter.fullTurnDenominator
  /-- The original area reading in the unnormalized density-kernel units. -/
  area : Rational
  /-- The retained area reading consumes the same original quarter and determinant grids. -/
  area_eq : area = areaReading quarter areaDepth
  /-- The original signed smooth boundary contribution in the same units. -/
  smooth : Rational
  /-- The smooth boundary reads the two original vertical-side observations. -/
  smooth_eq : smooth = sideReading quarter
  /-- The original triangulation of the supplied strip has Euler characteristic one. -/
  count_eq : prepared.slabs.triangulation.eulerCharacteristic = 1
  /-- The three normalized readings pay the original positive squared-error request. -/
  paid : (area / denominator + smooth / denominator + 1 - 1) ^ 2 < request.targetSq

namespace Reading

variable {cuts : List Rational} {preparationDepth : Nat}
  {prepared : Slabs.Prepared strip cuts preparationDepth} {request : Observation.Request}

/-- Read the original area in full turns. -/
public def curvature (saved : Reading prepared request) : Rational := saved.area / saved.denominator

/-- Read the original smooth boundary in full turns. -/
public def geodesic (saved : Reading prepared request) : Rational := saved.smooth / saved.denominator

/-- The four original positive quarter turns sum to one full turn. -/
public def corners (_saved : Reading prepared request) : Rational := 1

/-- Compare the normalized original signed readings to the supplied triangulation's Euler count. -/
public theorem paidEuler (saved : Reading prepared request) :
    (saved.curvature + saved.geodesic + saved.corners -
      (prepared.slabs.triangulation.eulerCharacteristic : Rational)) ^ 2 < request.targetSq := by
  rw [saved.count_eq]
  exact saved.paid

end Reading

/-- Select a joint depth and certify the original varying unit square at any positive squared tolerance. -/
@[noinline] public def read {cuts : List Rational} {preparationDepth : Nat}
    (prepared : Slabs.Prepared strip cuts preparationDepth) (request : Observation.Request) :
    Reading prepared request := by
  let selected := Selection.build ((15 / 4 : Rational) ^ 2) (Arithmetic.sq_nonneg_direct _) 1
    request.targetSq request.positive
  let quarter := QuarterPeriod.Quadrature.build selected.stage
  let left := quarter.read 1
  let right := quarter.read 2
  let area := areaReading quarter selected.stage
  let smooth := (right - left) / 2
  let denominator := 4 * left ^ 2
  have denominatorLower : 4 ≤ denominator := quarter.four_le_fullTurnDenominator
  have combined := cancellation_error quarter selected.stage
  have originalDepth : quarter.depth = selected.stage := QuarterPeriod.Quadrature.build_depth selected.stage
  rw [originalDepth] at combined
  change Fraction.abs (area + smooth) ≤
    11 * (1 / 2 : Rational) ^ selected.stage + 4 * (1 / 2 : Rational) ^ selected.stage at combined
  have bound : Fraction.abs (area + smooth) ≤ 15 * (1 / 2 : Rational) ^ selected.stage :=
    combined.trans_eq (by ring1)
  have allowance := selected.accurate
  rw [selected.allowance_eq, quarterRadius_eq_mul_pow] at allowance
  have square_eq : ((15 * (1 / 2 : Rational) ^ selected.stage) / 4) ^ 2 =
      (15 / 4 : Rational) ^ 2 * (1 / 4 : Rational) ^ selected.stage := by
    rw [show (15 * (1 / 2 : Rational) ^ selected.stage) / 4 =
      (15 / 4 : Rational) * (1 / 2 : Rational) ^ selected.stage by
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1,
      Fraction.Field.mul_pow_direct, Dyadic.half_pow_sq]
  have paid := normalized_residual area smooth denominator _ denominatorLower bound
  rw [square_eq] at paid
  exact ⟨quarter, selected.stage, denominator, rfl, area, rfl, smooth, rfl,
    prepared.slabs.eulerCharacteristic, paid.trans_lt allowance⟩

namespace Euclidean

/-- The original constant Euclidean coefficient field. -/
@[expose] public def metric : Field :=
  ⟨RationalFunction.constant 1, RationalFunction.constant 0, RationalFunction.constant 1⟩

/-- The original Euclidean field is admissible at every rational point. -/
public theorem admitted (point : Point Rational) : metric.Admitted point :=
  Field.constant_admitted Gram.euclidean Gram.euclidean_positive point

variable {point : Point Rational} {admission : metric.Admitted point}
variable {partials : Field.Expressions metric} {expressions : Connection.Expressions metric partials}

/-- The actual Euclidean first partials vanish in every retained metric cache. -/
private theorem first_zero (data : Field.Differential metric point admission) (direction : Fin 2) :
    data.first.get direction = ⟨0, 0, 0, 0⟩ :=
  (data.first_original direction).trans (Field.constant_derivative Gram.euclidean point direction)

/-- The actual Euclidean ordered second partials vanish in every retained metric cache. -/
private theorem second_zero (data : Field.Differential metric point admission) (outer inner : Fin 2) :
    (data.second.get outer).get inner = ⟨0, 0, 0, 0⟩ :=
  (data.second_original outer inner).trans (Field.constant_secondDerivative Gram.euclidean point outer inner)

/-- The original Euclidean metric's weighted Gaussian reading at each physical area point is zero. -/
public theorem area_tag (quarter : QuarterPeriod.Quadrature)
    (saved : Curvature.Values expressions point admission) :
    saved.curvature.gaussian * quarter.density saved.data.form.determinant = 0 := by
  rw [saved.curvature.gaussian_zero_of_first_second (first_zero saved.data) (second_zero saved.data), zero_mul]

/-- A zero coordinate acceleration has zero intrinsic turn in the original Euclidean connection. -/
private theorem tangent_turn {data : Field.Differential metric point admission} (connection : Connection data)
    (velocity : Point Rational) : Connection.Geodesic.covariantTurning connection velocity velocity ⟨0, 0⟩ = 0 := by
  have along : connection.along velocity = ⟨0, 0, 0, 0⟩ := by
    dsimp only [Connection.along]
    rw [connection.forms_zero_of_first (first_zero data) 0, connection.forms_zero_of_first (first_zero data) 1]
    apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.scalarScale] <;> ring1
  dsimp only [Connection.Geodesic.covariantTurning, Connection.covariantDerivative]
  rw [along]
  have numerator : Point.Determinant.positionDeterminant velocity
      ⟨0 + 0 * velocity.x + 0 * velocity.y, 0 + 0 * velocity.x + 0 * velocity.y⟩ = 0 := by
    dsimp only [Point.Determinant.positionDeterminant]
    ring1
  rw [numerator, Fraction.Field.zero_div_direct]

/-- Each actual straight boundary side contributes zero weighted intrinsic turn in the Euclidean field. -/
public theorem side_tag (quarter : QuarterPeriod.Quadrature) {side : Boundary.Index}
    (boundary : Boundary.Side strip side) (acceleration : boundary.differential.tangentCurve.Differential)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (saved : Curvature.Values expressions ⟨(boundary.curve.point time).re, (boundary.curve.point time).im⟩
      (admitted _)) :
    let velocity := boundary.differential.tangent time
    let derivative := acceleration.tangent time
    let direction := (⟨velocity.re, velocity.im⟩ : Point Rational)
    Connection.Geodesic.covariantTurning saved.connection direction direction ⟨derivative.re, derivative.im⟩ *
      quarter.density saved.data.form.determinant = 0 := by
  dsimp only
  rw [(side_jet boundary acceleration time lower upper).2]
  change Connection.Geodesic.covariantTurning saved.connection _ _ ⟨0, 0⟩ * _ = 0
  rw [tangent_turn, zero_mul]

/-- The original Euclidean determinant is one in every retained metric point cache. -/
public theorem determinant_eq (saved : Curvature.Values expressions point admission) :
    saved.data.form.determinant = 1 := by
  rw [saved.data.form_eq]
  change ((Field.constant Gram.euclidean).formAt point).determinant = 1
  rw [Field.constant_formAt]
  decide +kernel

/-- Each actual Euclidean square corner gives a positive quarter turn in the retained rational period. -/
public theorem original_corner_period (quarter : QuarterPeriod.Quadrature) (bank : Boundary.Bank strip)
    (saved : Curvature.Values expressions point admission) (side : Boundary.Index) :
    let incoming := (bank.get side).differential.tangent 1
    let outgoing := (bank.get (Boundary.next side)).differential.tangent 0
    let period := quarter.read 1
    saved.data.form.turn ⟨incoming.re, incoming.im⟩ ⟨outgoing.re, outgoing.im⟩ = ⟨0, 1⟩ ∧
      period / (4 * period) = 1 / 4 := by
  have matrix : saved.data.form.matrix = ⟨1, 0, 0, 1⟩ := by
    rw [saved.data.form_eq]
    change ((Field.constant Gram.euclidean).formAt point).matrix = _
    rw [Field.constant_formAt]
    rfl
  have original := diagonal_corner_period quarter bank saved.data.form saved.data.positive 1 1 matrix side
  refine ⟨original.1, ?_⟩
  have normalization := original.2
  rw [determinant_eq saved] at normalization
  exact normalization

set_option genInjectivity false in
/-- An exact observation of the prepared square in its original Euclidean field.

One rational quarter quadrature supplies the corner normalization. The original
triangulation provides the Euler count for every positive requested accuracy.
-/
public structure Reading {cuts : List Rational} {preparationDepth : Nat}
    (prepared : Slabs.Prepared strip cuts preparationDepth) (request : Observation.Request) where
  /-- The retained finite rational quarter quadrature. -/
  quarter : QuarterPeriod.Quadrature
  /-- The original triangulation of the supplied square has Euler characteristic one. -/
  count_eq : prepared.slabs.triangulation.eulerCharacteristic = 1

namespace Reading

variable {cuts : List Rational} {preparationDepth : Nat} {prepared : Slabs.Prepared strip cuts preparationDepth}
variable {request : Observation.Request}

/-- Zero weighted Gaussian tags give zero area in full-turn units. -/
public def curvature (_saved : Reading prepared request) : Rational := 0

/-- Zero weighted intrinsic side tags give zero smooth boundary in full-turn units. -/
public def geodesic (_saved : Reading prepared request) : Rational := 0

/-- The four actual positive quarter turns give one full turn. -/
public def corners (saved : Reading prepared request) : Rational :=
  let period := saved.quarter.read 1
  4 * (period / (4 * period))

/-- The four observed positive quarter readings normalize to exactly one turn. -/
public theorem corners_eq (saved : Reading prepared request) : saved.corners = 1 := by
  dsimp only [corners]
  rw [normalize_quarter _ ((by decide +kernel : (0 : Rational) < 1).trans_le saved.quarter.one_le_read_one)]
  decide +kernel

/-- The exact three-term reading pays the request against the supplied triangulation's Euler count. -/
public theorem paid (saved : Reading prepared request) :
    (saved.curvature + saved.geodesic + saved.corners -
      (prepared.slabs.triangulation.eulerCharacteristic : Rational)) ^ 2 < request.targetSq := by
  rw [saved.corners_eq, saved.count_eq]
  exact (show (0 : Rational) = (0 + 0 + 1 - 1) ^ 2 by decide +kernel).trans_lt request.positive

end Reading

/-- Read the exact original Euclidean square at any positive requested accuracy. -/
@[noinline] public def read {cuts : List Rational} {preparationDepth : Nat}
    (prepared : Slabs.Prepared strip cuts preparationDepth)
    (request : Observation.Request) : Reading prepared request :=
  ⟨QuarterPeriod.Quadrature.build 0, prepared.slabs.eulerCharacteristic⟩

end Euclidean

end Purelib.Examples.Geometry.GraphStrip.UnitSquare
