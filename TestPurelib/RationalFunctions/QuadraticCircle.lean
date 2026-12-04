module

import Purelib.RationalFunctions.Curve.Canonical.Circle.Quadratic.Path
import Purelib.RationalFunctions.Curve.Turning.Map.Differential
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Tactic.Ring

/-!
# Original quadratic circle domain and differential regressions

Parameter three exercises the original norm parameter on actual rational
primary and complementary charts. Existing derivative caches are adopted
by the original preparations. Their distinct original rational kernels
have checked domains and actual quotient-tangent pullbacks on the same
retained parameter interval. The same original geometric comparisons
independently determine the signed full period and raw normalization.
Analytic integration remains a separate obligation.
-/

namespace TestPurelib.RationalFunctions.QuadraticCircle

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.RationalEmbedding
open Purelib.Polynomial
open Purelib.RationalFunctions.Curve
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

/-- Retain the actual original primary derivative cache in parameter three. -/
private def primaryDifferential := Differential.ofCurve (Circle.quadratic 3)

/-- Retain the actual original complementary derivative cache in that same original parameter. -/
private def complementaryDifferential := Differential.ofCurve (Circle.complementaryQuadratic 3)

/-- Adopt the actual primary derivative cache before computing its original denominator-cleared path once. -/
private def primary := Turning.Prepared.ofDifferential primaryDifferential (-1) 1

/-- Adopt the original complementary derivative cache before computing its own original path once. -/
private def complementary := Turning.Prepared.ofDifferential complementaryDifferential (-1) 1

/-- The two original forward arcs retain their same original parameter interval. -/
private def interval : Rat.Interval.Bounds := ⟨-1, 1, by decide⟩

/-- Derive the original primary rational expression's actual differential pullback using the same cached preparation. -/
private theorem primaryPullback : Turning.Pullback primary (Circle.quadraticKernel 3) (3 : Rational) interval :=
  Circle.quadratic_pullback (by decide) primary interval

/-- Derive the complementary original expression's actual differential identity with its distinct denominator. -/
private theorem complementaryPullback : Turning.Pullback complementary
    (Circle.complementaryQuadraticKernel 3) (3 : Rational) interval :=
  Circle.complementaryQuadratic_pullback (by decide) complementary interval

/-- Both original preparations consume their exact existing derivative caches. -/
theorem original_cache_adoption : primary.differential = primaryDifferential ∧
    complementary.differential = complementaryDifferential := ⟨rfl, rfl⟩

/-- Both actual original curve and expression denominators are nonzero at every requested original time. -/
theorem original_domains (time : Rational) (inside : interval.Contains time) :
    (Circle.quadratic 3).denominatorAt time ≠ 0 ∧
      (Circle.complementaryQuadratic 3).denominatorAt time ≠ 0 ∧
      (Circle.quadraticKernel 3).Defined (Gaussian.Cast.Path.ofCoordinate time) ∧
      (Circle.complementaryQuadraticKernel 3).Defined (Gaussian.Cast.Path.ofCoordinate time) :=
  ⟨primaryPullback.curveDefined time inside, complementaryPullback.curveDefined time inside,
    primaryPullback.expressionDefined time inside, complementaryPullback.expressionDefined time inside⟩

/-- Both actual original quotient positions exclude the zero pair in parameter three throughout the requested
interval. -/
theorem original_zero_exclusions (time : Rational) (inside : interval.Contains time) :
    primary.position 3 time ≠ 0 ∧ complementary.position 3 time ≠ 0 :=
  ⟨primaryPullback.pointNonzero time inside, complementaryPullback.pointNonzero time inside⟩

/-- The actual original endpoint pairs meet and close at the same rational points for the parameter-three metric. -/
theorem original_endpoint_points : (Circle.quadratic 3).point 1 = (⟨-(1 / 2), 1 / 2⟩ : Gaussian.Basic.Canonical) ∧
    (Circle.complementaryQuadratic 3).point (-1) = (⟨-(1 / 2), 1 / 2⟩ : Gaussian.Basic.Canonical) ∧
    (Circle.complementaryQuadratic 3).point 1 = (⟨-(1 / 2), -(1 / 2)⟩ : Gaussian.Basic.Canonical) ∧
    (Circle.quadratic 3).point (-1) = (⟨-(1 / 2), -(1 / 2)⟩ : Gaussian.Basic.Canonical) := by
  have first : (Circle.quadratic 3).point 1 = (⟨-(1 / 2), 1 / 2⟩ : Gaussian.Basic.Canonical) := by
    dsimp only [RationalCurve.point]
    rewrite [Circle.quadratic_numeratorAt, Circle.quadratic_denominatorAt]
    decide
  have last : (Circle.quadratic 3).point (-1) = (⟨-(1 / 2), -(1 / 2)⟩ : Gaussian.Basic.Canonical) := by
    dsimp only [RationalCurve.point]
    rewrite [Circle.quadratic_numeratorAt, Circle.quadratic_denominatorAt]
    decide
  exact ⟨first, (Circle.quadratic_meetings 3).1.symm.trans first,
    (Circle.quadratic_meetings 3).2.trans last, last⟩

/-- The original primary and complementary zero parameters retain their actual opposite real-axis positions. -/
theorem original_axis_points : (Circle.quadratic 3).point 0 = 1 ∧
    (Circle.complementaryQuadratic 3).point 0 = -1 := by
  constructor
  · dsimp only [RationalCurve.point]
    rewrite [Circle.quadratic_numeratorAt, Circle.quadratic_denominatorAt]
    decide
  · dsimp only [RationalCurve.point]
    rewrite [Circle.complementaryQuadratic_numeratorAt, Circle.complementaryQuadratic_denominatorAt]
    decide

/-- Each actual original rational kernel reads its own original quotient-tangent turning form at the retained
parameter. -/
theorem original_differential_identities (time : Rational) (inside : interval.Contains time) :
    (Circle.quadraticKernel 3).eval (Gaussian.Cast.Path.ofCoordinate time) =
      Gaussian.RationalEmbedding.PolynomialEmbedding.coordinate
        (Turn.Differential.eta (primary.position 3 time) (primary.tangent 3 time)) ∧
      (Circle.complementaryQuadraticKernel 3).eval (Gaussian.Cast.Path.ofCoordinate time) =
      Gaussian.RationalEmbedding.PolynomialEmbedding.coordinate
        (Turn.Differential.eta (complementary.position 3 time) (complementary.tangent 3 time)) :=
  ⟨primaryPullback.identity time inside, complementaryPullback.identity time inside⟩

/-- The same original zero parameter gives the distinct actual primary and complementary kernels two and two-thirds. -/
theorem original_kernel_axis_values : (Circle.quadraticKernel 3).eval (Gaussian.Cast.Path.ofCoordinate 0) =
    Gaussian.RationalEmbedding.PolynomialEmbedding.coordinate 2 ∧
    (Circle.complementaryQuadraticKernel 3).eval (Gaussian.Cast.Path.ofCoordinate 0) =
      Gaussian.RationalEmbedding.PolynomialEmbedding.coordinate (2 / 3) := by
  constructor
  · rewrite [Circle.quadraticKernel_eval (by decide)]
    decide
  · rewrite [Circle.complementaryQuadraticKernel_eval (by decide)]
    decide

/-- Retain the actual primary whole-interval clearance computed from its same original preparation. -/
private def primaryClearance := Circle.quadratic_clearance (by decide) primary interval

/-- Retain the complementary whole-path clearance in the same original parameter-three metric. -/
private def complementaryClearance := Circle.complementaryQuadratic_clearance (by decide) complementary interval

/-- The original prepared polynomial paths retain their distinct positive uniform coordinate-square bounds. -/
theorem original_clearance_bounds : primaryClearance.bound = 1 / 4 ∧
    complementaryClearance.bound = 81 / 4 := by
  constructor
  · dsimp only [primaryClearance]
    rewrite [Circle.quadratic_clearance_bound]
    decide
  · dsimp only [complementaryClearance]
    rewrite [Circle.complementaryQuadratic_clearance_bound]
    have power : (3 : Rational) ^ 4 = 81 := by ring1
    rewrite [power]
    change ((81 : Nat) : Rational) / (3 + 1) = ((81 : Nat) : Rational) / 4
    rewrite [Rat.Fraction.Cast.natCast_eq_fromInt 81]
    decide

/-- The two actual denominator-cleared polynomial paths exclude zero at every original requested time. -/
theorem original_polynomial_zero_exclusions (time : Rational) (inside : interval.Contains time) :
    (primary.edge.realPart.eval time ≠ 0 ∨ primary.edge.imagPart.eval time ≠ 0) ∧
      (complementary.edge.realPart.eval time ≠ 0 ∨ complementary.edge.imagPart.eval time ≠ 0) :=
  ⟨primaryClearance.eval_ne_zero inside, complementaryClearance.eval_ne_zero inside⟩

/-- The actual original polynomial cuts preserve their positive and negative real-axis values one and minus nine. -/
theorem original_polynomial_axis_values : primary.edge.realPart.eval 0 = 1 ∧
    complementary.edge.realPart.eval 0 = -9 := by
  constructor
  · exact Circle.quadratic_edge_cut primary
  · rewrite [Circle.complementaryQuadratic_edge_cut complementary]
    decide

/-- Construct the independent original primary path comparison from its actual positive whole-cell clearance. -/
private def primaryComparison := Circle.quadratic_comparison (by decide) primary

/-- Construct the complementary comparison from its own original path and retained whole-interval certificates. -/
private def complementaryComparison := Circle.complementaryQuadratic_comparison (by decide) complementary

/-- The same actual retained geometric covers determine their counts one and zero independently of the raw index. -/
theorem original_geometric_crossings : primaryComparison.traversal.crossings = 1 ∧
    complementaryComparison.traversal.crossings = 0 :=
  ⟨Circle.quadratic_crossings (by decide) primary primaryComparison,
    Circle.complementaryQuadratic_crossings (by decide) complementary complementaryComparison⟩

/-- Adopt the original primary comparison with the checked actual rational-expression differential identity. -/
private def primaryReduction := Circle.quadratic_reduction (by decide) primary primaryComparison

/-- Adopt the complementary original comparison with its distinct actual expression and derivative caches. -/
private def complementaryReduction := Circle.complementaryQuadratic_reduction (by decide)
  complementary complementaryComparison

/-- Join those same original differential reductions at their proved actual quotient-curve meeting. -/
private def joined := Circle.quadratic_join primaryReduction complementaryReduction

/-- Both original reductions consume their exact existing independent comparisons without re-scanning either path. -/
theorem original_comparison_adoption : primaryReduction.1 = primaryComparison ∧
    complementaryReduction.1 = complementaryComparison := ⟨rfl, rfl⟩

/-- The original parameter-three quotient curves determine one nonzero signed full turn through their actual covers. -/
theorem original_period_turn : joined.turn = Turn.Lifted.fullTurn (by decide) :=
  Circle.quadratic_join_turn (by decide) primaryReduction complementaryReduction

/-- The actual original joined raw reading is four with the original normalization and cancelled endpoint phases. -/
theorem original_period_raw : joined.raw = 4 :=
  Circle.quadratic_join_raw (by decide) primaryReduction complementaryReduction

/-- The signed integer period remains nonzero even though the original starting and closing directions agree. -/
theorem original_period_nonzero : joined.turn ≠ Turn.Lifted.zero (by decide) := by
  rewrite [original_period_turn]
  exact Turn.Lifted.fullTurn_ne_zero (by decide)

/-- A second traversal of the same retained original period gives two full turns without rebuilding the path. -/
theorem original_two_periods :
    Turn.Lifted.compose joined.turn joined.turn = Turn.Lifted.integerTurns (by decide) 2 := by
  rewrite [original_period_turn]
  exact Turn.Lifted.integerTurns_compose (by decide) 1 1

/-- The reversed original arc views adopt their same normalization caches and give the inverse full period. -/
theorem original_reversed_period : Turn.Lifted.compose
    (Turn.Path.Winding.Reversal.ofComparison complementaryComparison).turn
    (Turn.Path.Winding.Reversal.ofComparison primaryComparison).turn = (Turn.Lifted.fullTurn (by decide)).inverse :=
  joined.reversed_turn.trans (congrArg Turn.Lifted.inverse original_period_turn)

/-- The two actual reversed original polynomial readings sum to minus four in the original reversed endpoint order. -/
theorem original_reversed_raw : complementary.edge.reverse.doubledWinding + primary.edge.reverse.doubledWinding =
    -4 := by
  rewrite [joined.reversed_raw, original_period_raw]
  rfl

/-- Retain the actual original prepared primary edge's coordinate derivative bank once. -/
private def primaryPartials := primary.edge.derivatives

/-- Retain the complementary edge's own actual supplied coordinate derivative bank. -/
private def complementaryPartials := complementary.edge.derivatives

/-- The same parameter-three preparation assembles its actual cleared tangent and radial derivative from retained
original caches. -/
theorem original_parameter_tangent (time : Rational) :
    PolynomialEdge.tangent primaryPartials 3 time =
      Pair.scale ((Circle.quadratic 3).denominatorAt time).normSq (primary.tangent 3 time) +
        Pair.scale ((Dense.Derivative.derivative
          (Coordinates.denominatorNormSq (Circle.quadratic 3))).eval time) (primary.position 3 time) :=
  primary.edge_tangent_parameter 3 primaryPartials rfl time (Circle.quadratic_defined (by decide) time)

/-- The actual retained whole-interval polynomial clearance excludes a zero original quotient position. -/
private theorem primary_position_nonzero (time : Rational) (inside : interval.Contains time) :
    primary.position 3 time ≠ 0 := by
  intro zero
  have coordinates := primaryClearance.eval_ne_zero inside
  have reading := primary.value_eq 3 time (Circle.quadratic_defined (by decide) time)
  have real := congrArg Pair.re reading
  have imaginary := congrArg Pair.im reading
  rewrite [zero] at real imaginary
  change primary.edge.realPart.eval time = ((Circle.quadratic 3).denominatorAt time).normSq * 0 at real
  change primary.edge.imagPart.eval time = ((Circle.quadratic 3).denominatorAt time).normSq * 0 at imaginary
  rewrite [Rat.Fraction.Field.mul_zero_direct] at real imaginary
  cases coordinates with
  | inl nonzero => exact nonzero real
  | inr nonzero => exact nonzero imaginary

/-- The genuine cleared-edge turning rate uses parameter three and consumes its actual original whole-path clearance. -/
theorem original_parameter_turning (time : Rational) (inside : interval.Contains time) :
    Turn.Path.turning primary.edge primaryPartials 3 time =
      Turn.Differential.eta (primary.position 3 time) (primary.tangent 3 time) :=
  primary.edge_turning_parameter (by decide) primaryPartials rfl time
    (Circle.quadratic_defined (by decide) time) (primary_position_nonzero time inside)

/-- The complementary original derivative bank preserves its own actual parameter-three turning differential. -/
theorem original_complementary_turning (time : Rational) (inside : interval.Contains time) :
    Turn.Path.turning complementary.edge complementaryPartials 3 time =
      Turn.Differential.eta (complementary.position 3 time) (complementary.tangent 3 time) :=
  complementary.edge_turning_parameter (by decide) complementaryPartials rfl time
    (complementaryPullback.curveDefined time inside) (complementaryPullback.pointNonzero time inside)

/-- The same retained original rational kernel reads the genuine parameter-three cleared-edge differential. -/
theorem original_cleared_kernel (time : Rational) (inside : interval.Contains time) :
    (Circle.quadraticKernel 3).eval (Gaussian.Cast.Path.ofCoordinate time) =
      PolynomialEmbedding.coordinate
        (Turn.Path.turning primary.edge primaryPartials 3 time) :=
  (primaryPullback.identity time inside).trans
    (congrArg PolynomialEmbedding.coordinate
      (original_parameter_turning time inside).symm)

/-- Every supplied original first-bank cache of the actual rank-one map reads the same retained quotient tangent. -/
theorem original_map_first (coordinate direction : Fin 2) (point : Point Rational)
    (expressions : RationalMap.Expressions (primary.rationalMap coordinate)) :
    (⟨((expressions.first.get direction).get 0).eval (Point.environment point),
      ((expressions.first.get direction).get 1).eval (Point.environment point)⟩ : Point Rational) =
      if coordinate = direction then
        ⟨(primaryDifferential.tangent (Point.environment point coordinate)).re,
          (primaryDifferential.tangent (Point.environment point coordinate)).im⟩ else ⟨0, 0⟩ :=
  primary.rationalMap_first coordinate expressions direction point (Circle.quadratic_defined (by decide) _)

end TestPurelib.RationalFunctions.QuadraticCircle
