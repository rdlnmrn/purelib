module

public import Purelib.Examples.Geometry.GraphStrip.LineParabola.Reading
public import Purelib.Examples.Geometry.GraphStrip.LineParabola.Euler.FirstAxis
import Purelib.Geometry.Plane.Metric.Connection.Conformal.Square
import Purelib.Tactic.Ring

/-! # Intrinsic turning of the actual conformal metric in the original first-axis coordinates -/

namespace Purelib.Examples.Geometry.GraphStrip.LineParabola.Euler

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Geometry.Plane.Metric
open Purelib.Geometry.Rational.Plane
open Field.Conformal.AffineSquare

/-- Read the genuine original metric turning of a given coordinate jet and its position velocity. -/
@[expose] public def metricJet (point velocity direction derivative : Point Rational) : Rational :=
  Connection.Geodesic.expressionValue volumeFactor.factorization connection point velocity direction derivative

/-- The intrinsic original metric adds the first-axis connection to its ordinary coordinate angular jet.

The supplied direction is the actual original jet's nonzero field value.
The original conformal point and Levi–Civita objects give the rotational
part `dy/(1+x)` without changing either sampled coefficient.
-/
public theorem metricJet_read (point velocity direction derivative : Point Rational)
    (inside : 0 ≤ point.x) (nonzero : (⟨direction.x, direction.y⟩ : Pair Rational 1) ≠ 0) :
    metricJet point velocity direction derivative =
      Turn.Differential.eta (⟨direction.x, direction.y⟩ : Pair Rational 1) ⟨derivative.x, derivative.y⟩ +
        velocity.y * FirstAxis.reciprocal point.x := by
  have positive : 0 < 1 + point.x :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) inside
  let values := curvatureValues point positive
  have coefficient := Connection.Geodesic.expressionValue_eq volumeFactor.factorization connection values.retained
    values.connection velocity direction derivative
  have physical := Connection.Geodesic.value_eq_eta volumeFactor values.connection velocity direction derivative nonzero
  have angular := Connection.Conformal.angular_covariantDerivative values.connection
    velocity direction derivative nonzero
  let scale := factor 1 1
  have scalePositive : 0 < scale.eval (environment point) := by
    dsimp only [scale]
    rw [factor_eval, Fraction.Field.one_mul]
    exact positive
  have horizontal := Connection.Conformal.Square.slope scale point 0 (factor_defined 1 1 point) scalePositive.ne'
  have vertical := Connection.Conformal.Square.slope scale point 1 (factor_defined 1 1 point) scalePositive.ne'
  have first : Connection.Conformal.slope volume point 0 = FirstAxis.reciprocal point.x := by
    refine horizontal.trans ?_
    dsimp only [scale, FirstAxis.reciprocal]
    rw [factor_derivative, factor_eval, ite_eq_left rfl, Fraction.Field.one_mul, Fraction.Field.one_mul,
      Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul]
  have second : Connection.Conformal.slope volume point 1 = 0 := by
    refine vertical.trans ?_
    dsimp only [scale]
    rw [factor_derivative, ite_eq_right (by decide +kernel : (0 : Fin 2) ≠ 1),
      Fraction.Field.mul_zero_direct, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.zero_mul_direct]
  refine coefficient.trans (physical.trans (angular.trans ?_))
  change _ - velocity.x * Connection.Conformal.slope volume point 1 +
    velocity.y * Connection.Conformal.slope volume point 0 = _
  rw [first, second]
  ring1

/-- At the original stationary vertex, the same intrinsic metric reads the original directed ray turn. -/
public theorem stationary_read (point : Point Rational) (ray tangent : Pair Rational 1)
    (inside : 0 ≤ point.x) (nonzero : ray ≠ 0) :
    metricJet point ⟨0, 0⟩ ⟨ray.re, ray.im⟩ ⟨tangent.re, tangent.im⟩ = Turn.Differential.eta ray tangent := by
  have read := metricJet_read point ⟨0, 0⟩ ⟨ray.re, ray.im⟩ ⟨tangent.re, tangent.im⟩ inside nonzero
  exact read.trans (by change Turn.Differential.eta ray tangent + 0 * FirstAxis.reciprocal point.x = _; ring1)

/-- Read an actual unit-speed vertical wall jet in either original exterior direction. -/
public def vertical (x : Rational) (upward : Bool) (y : Rational) : Rational :=
  let direction : Point Rational := ⟨0, if upward then 1 else -1⟩
  metricJet ⟨x, y⟩ direction direction ⟨0, 0⟩

/-- The actual vertical wall reads the signed connection for its corresponding exterior orientation. -/
public theorem vertical_read (x y : Rational) (inside : 0 ≤ x) (upward : Bool) :
    vertical x upward y = (if upward then 1 else -1) * FirstAxis.reciprocal x := by
  let direction : Point Rational := ⟨0, if upward then 1 else -1⟩
  have nonzero : (⟨direction.x, direction.y⟩ : Pair Rational 1) ≠ 0 := by
    intro zero
    have imaginary := congrArg Pair.im zero
    cases upward
    · exact (by decide +kernel : (-1 : Rational) ≠ 0) imaginary
    · exact (by decide +kernel : (1 : Rational) ≠ 0) imaginary
  have actual := metricJet_read ⟨x, y⟩ direction direction ⟨0, 0⟩ inside nonzero
  have noTurn : Turn.Differential.eta (⟨direction.x, direction.y⟩ : Pair Rational 1) ⟨0, 0⟩ = 0 := by
    dsimp only [Turn.Differential.eta]
    rw [Fraction.Field.mul_zero_direct, Fraction.Field.mul_zero_direct]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  exact actual.trans (by rw [noTurn]; ring1)

/-- Read the actual directed bottom horizontal jet along the original zero-height boundary. -/
public def bottom (x : Rational) : Rational :=
  metricJet ⟨x, 0⟩ ⟨1, 0⟩ ⟨1, 0⟩ ⟨0, 0⟩

/-- The actual original bottom wall has no directional turning and no vertical connection term. -/
public theorem bottom_read (x : Rational) (inside : 0 ≤ x) : bottom x = 0 := by
  have nonzero : (⟨1, 0⟩ : Pair Rational 1) ≠ 0 := fun equal =>
    (by decide +kernel : (1 : Rational) ≠ 0) (congrArg Pair.re equal)
  have actual := metricJet_read ⟨x, 0⟩ ⟨1, 0⟩ ⟨1, 0⟩ ⟨0, 0⟩ inside nonzero
  unfold bottom
  exact actual.trans (by dsimp only [Turn.Differential.eta, Pair.norm, Fraction.Field.div_eq_mul_inv_direct]; ring1)

end Purelib.Examples.Geometry.GraphStrip.LineParabola.Euler
