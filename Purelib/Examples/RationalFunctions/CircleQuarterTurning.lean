module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning.Loop
import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning
import Purelib.RationalFunctions.Curve.Canonical.Circle.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Rat.Fraction.Field

/-!
# Original unit-circle quarter certificates

The four actual retained circle curves have independent successful
whole-cell scanner certificates. Their genuine geometric lift and raw
Cauchy reading are derived from those same original comparison caches.
-/

namespace Purelib.Examples.RationalFunctions.CircleQuarterTurning

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat (Interval)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Events
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Path.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Path

/-- Retain the original axis-quarter 0 derivative and polynomial path caches once. -/
public def prepared0 : Turning.Prepared (Circle.circle 1) 0 1 := Turning.Prepared.ofCurve (Circle.circle 1) 0 1

/-- Adopt the actual original axis-quarter 0 resolutions and normalization caches. -/
private def comparison0 : Path.Winding.Comparison prepared0.edge (1 : Rational) :=
  Circle.comparison 1 (by decide) prepared0 (by decide)

/-- Adopt the same original axis-quarter 0 differential identity and its supplied original comparison. -/
public def reduction0 : Turning.Reduction prepared0 Circle.kernel (1 : Rational) :=
  Turning.Reduction.ofComparison comparison0
    (Circle.pullback 1 (by decide) prepared0 comparison0.interval)

/-- Retain the original axis-quarter 1 derivative and polynomial path caches once. -/
public def prepared1 : Turning.Prepared (Circle.circle Gaussian.Constants.imaginaryUnit) 0 1 :=
  Turning.Prepared.ofCurve (Circle.circle Gaussian.Constants.imaginaryUnit) 0 1

/-- Adopt the actual original axis-quarter 1 resolutions and normalization caches. -/
private def comparison1 : Path.Winding.Comparison prepared1.edge (1 : Rational) :=
  Circle.comparison Gaussian.Constants.imaginaryUnit (by decide) prepared1 (by decide)

/-- Adopt the same original axis-quarter 1 differential identity and its supplied original comparison. -/
public def reduction1 : Turning.Reduction prepared1 Circle.kernel (1 : Rational) :=
  Turning.Reduction.ofComparison comparison1
    (Circle.pullback Gaussian.Constants.imaginaryUnit (by decide) prepared1 comparison1.interval)

/-- Retain the original axis-quarter 2 derivative and polynomial path caches once. -/
public def prepared2 : Turning.Prepared (Circle.circle (-1)) 0 1 := Turning.Prepared.ofCurve (Circle.circle (-1)) 0 1

/-- Adopt the actual original axis-quarter 2 resolutions and normalization caches. -/
private def comparison2 : Path.Winding.Comparison prepared2.edge (1 : Rational) :=
  Circle.comparison (-1) (by decide) prepared2 (by decide)

/-- Adopt the same original axis-quarter 2 differential identity and its supplied original comparison. -/
public def reduction2 : Turning.Reduction prepared2 Circle.kernel (1 : Rational) :=
  Turning.Reduction.ofComparison comparison2
    (Circle.pullback (-1) (by decide) prepared2 comparison2.interval)

/-- Retain the original axis-quarter 3 derivative and polynomial path caches once. -/
public def prepared3 : Turning.Prepared (Circle.circle (-Gaussian.Constants.imaginaryUnit)) 0 1 :=
  Turning.Prepared.ofCurve (Circle.circle (-Gaussian.Constants.imaginaryUnit)) 0 1

/-- Adopt the actual original axis-quarter 3 resolutions and normalization caches. -/
private def comparison3 : Path.Winding.Comparison prepared3.edge (1 : Rational) :=
  Circle.comparison (-Gaussian.Constants.imaginaryUnit) (by decide) prepared3 (by decide)

/-- Adopt the same original axis-quarter 3 differential identity and its supplied original comparison. -/
public def reduction3 : Turning.Reduction prepared3 Circle.kernel (1 : Rational) :=
  Turning.Reduction.ofComparison comparison3
    (Circle.pullback (-Gaussian.Constants.imaginaryUnit) (by decide) prepared3 comparison3.interval)

/-- The original based quarter reads its signed crossing from its two certified axis rays. -/
private theorem quarterCrossings (base : Canonical) (nonzero : base ≠ 0)
    (prepared : Turning.Prepared (Circle.circle base) 0 1)
    (comparison : Path.Winding.Comparison prepared.edge (1 : Rational))
    (initial terminal : Direction (1 : Rational))
    (initialValue : (⟨base.re, base.im⟩ : Pair Rational 1) = initial.value)
    (terminalValue : (⟨(base * Gaussian.Constants.imaginaryUnit).re,
      (base * Gaussian.Constants.imaginaryUnit).im⟩ : Pair Rational 1) = terminal.value) :
    comparison.traversal.crossings = Direction.branchCarry initial terminal := by
  have points (time : Rational) (_lower : 0 ≤ time) (_upper : time ≤ 1) :
      (Circle.circle base).point time = base * (Circle.circle 1).point (1 * (time - 0)) := by
    have elapsed : (1 : Rational) * (time - 0) = time := by
      change (1 : Rational) * (time + -(0 : Rational)) = time
      rewrite [show -(0 : Rational) = 0 by decide]
      exact (Rat.Fraction.Field.one_mul (time + 0)).trans
        ((Rat.Fraction.Field.add_comm time 0).trans (Rat.Fraction.Field.zero_add time))
    rewrite [elapsed]
    exact Circle.circle_point_scale base time
  have count := Circle.parameter_crossings_mul prepared (by decide) base nonzero 1
    (fun time _ _ => Circle.circle_denominator_ne base time) points comparison
  have firstTime : comparison.interval.lower = 0 := comparison.start_eq.trans prepared.edge_start
  have lastTime : comparison.interval.upper = 1 := comparison.stop_eq.trans prepared.edge_stop
  have first : Path.value prepared.edge 1 comparison.interval.lower =
      Pair.scale ((Circle.circle base).denominatorAt 0).normSq initial.value := by
    rewrite [firstTime]
    have original := prepared.value_eq 1 0 (Circle.circle_denominator_ne base 0)
    change Path.value prepared.edge 1 0 =
      Pair.scale ((Circle.circle base).denominatorAt 0).normSq
        (⟨((Circle.circle base).point 0).re, ((Circle.circle base).point 0).im⟩ :
          Pair Rational 1) at original
    rewrite [Circle.circle_point_zero] at original
    exact original.trans (congrArg (Pair.scale _) initialValue)
  have last : Path.value prepared.edge 1 comparison.interval.upper =
      Pair.scale ((Circle.circle base).denominatorAt 1).normSq terminal.value := by
    rewrite [lastTime]
    have original := prepared.value_eq 1 1 (Circle.circle_denominator_ne base 1)
    change Path.value prepared.edge 1 1 =
      Pair.scale ((Circle.circle base).denominatorAt 1).normSq
        (⟨((Circle.circle base).point 1).re, ((Circle.circle base).point 1).im⟩ :
          Pair Rational 1) at original
    rewrite [Circle.circle_point_one] at original
    exact original.trans (congrArg (Pair.scale _) terminalValue)
  have initialDirection := comparison.traversal.initial.direction_eq_of_scale _
    (prepared.scale_positive 0 (Circle.circle_denominator_ne base 0)) initial first
  have terminalDirection := comparison.traversal.terminal.direction_eq_of_scale _
    (prepared.scale_positive 1 (Circle.circle_denominator_ne base 1)) terminal last
  rewrite [initialDirection, terminalDirection, ite_eq_right (by decide : ¬ (1 : Rational) < 0)] at count
  exact count.trans ((Int.Arithmetic.add_comm _ 0).trans (Int.Arithmetic.zero_add _))

/-- The actual four retained whole-path covers compute three zero crossings and one included terminal-cut crossing. -/
public theorem original_crossings : reduction0.1.traversal.crossings = 0 ∧
    reduction1.1.traversal.crossings = 0 ∧ reduction2.1.traversal.crossings = 0 ∧
    reduction3.1.traversal.crossings = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change comparison0.traversal.crossings = 0
    exact (quarterCrossings 1 (by decide) prepared0 comparison0
      Direction.one Direction.imaginary (by decide) (by decide)).trans (by decide)
  · change comparison1.traversal.crossings = 0
    exact (quarterCrossings Gaussian.Constants.imaginaryUnit (by decide) prepared1 comparison1
      Direction.imaginary Direction.one.opposite (by decide) (by decide)).trans (by decide)
  · change comparison2.traversal.crossings = 0
    exact (quarterCrossings (-1) (by decide) prepared2 comparison2
      Direction.one.opposite Direction.imaginary.opposite (by decide) (by decide)).trans (by decide)
  · change comparison3.traversal.crossings = 1
    exact (quarterCrossings (-Gaussian.Constants.imaginaryUnit) (by decide) prepared3 comparison3
      Direction.imaginary.opposite Direction.one (by decide) (by decide)).trans (by decide)

/-- Retain the actual composition computed from the four supplied original geometric readings. -/
@[expose] public def turning : Lifted (1 : Rational) := Circle.unitTurn reduction0 reduction1 reduction2 reduction3

/-- The same original circle quarter comparisons yield one complete signed turn independently of raw indices. -/
public theorem original_full_turn : turning = Lifted.fullTurn (by decide) := by
  change Circle.unitTurn reduction0 reduction1 reduction2 reduction3 = _
  rw [Circle.unitTurn_readback, original_crossings.1, original_crossings.2.1,
    original_crossings.2.2.1, original_crossings.2.2.2]
  rfl

/-- Adopt the same cached original final lift in its target-minus-source return correction. -/
public def correction : Lifted.Correction turning (Lifted.zero (by decide)) :=
  Circle.unitReturnCorrection reduction0 reduction1 reduction2 reduction3 turning rfl

/-- The signed return correction is minus one, computed from the actual independent path covers. -/
public theorem original_return_integer : correction.value = -1 := by
  have retained := Circle.unitReturnCorrection_value reduction0 reduction1 reduction2 reduction3 turning rfl
  rw [original_crossings.1, original_crossings.2.1, original_crossings.2.2.1, original_crossings.2.2.2] at retained
  exact retained

end Purelib.Examples.RationalFunctions.CircleQuarterTurning
