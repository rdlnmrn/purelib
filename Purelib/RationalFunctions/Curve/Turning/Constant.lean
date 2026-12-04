module

public import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Rat.Sign.Typed.Compatibility
import Purelib.Tactic.QuotientFreeOmega

/-!
# Constant quotient directions on the original turning scan

The supplied preparation and comparison retain their actual polynomials,
normalization samples and whole-path scanner. Constancy of the genuine
quotient position, together with its original denominator domains, derives
zero crossings and lift without assigning an integer to the scan.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data (Sign)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane

variable {curve : RationalCurve} {start stop parameter : Rational}
variable (prepared : Prepared curve start stop)
variable (comparison : Turn.Path.Winding.Comparison prepared.edge parameter)
variable (defined : ∀ time, comparison.interval.Contains time → curve.denominatorAt time ≠ 0)
variable (point : Pair Rational parameter)
variable (constant : ∀ time, comparison.interval.Contains time → prepared.position parameter time = point)

include defined constant

/-- Each actual retained normalization sample reads the same constant physical direction through its positive scale. -/
theorem constant_sample_direction (nonzero : point ≠ 0) (time : Rational)
    (inside : comparison.interval.Contains time) (sample : Turn.Path.Sample prepared.edge parameter time) :
    sample.direction = Turn.Direction.ofPair point nonzero := by
  have value := prepared.value_eq parameter time (defined time inside)
  rewrite [constant time inside] at value
  apply Turn.Direction.ext
  exact (congrArg Turn.Direction.value sample.direction_eq).symm.trans
    ((congrArg Turn.Direction.normalizedPair value).trans
      (congrArg Turn.Direction.value (Turn.Direction.ofPair_scale _
        (prepared.scale_positive time (defined time inside)) point nonzero)))

/-- A constant actual quotient position keeps the imaginary sign of the same original cleared edge fixed. -/
theorem constant_imaginary_sign (time : Rational) (inside : comparison.interval.Contains time) :
    Sign.ofCoordinate (prepared.edge.imagPart.eval time) = Sign.ofCoordinate point.im := by
  have reading := congrArg Pair.im (prepared.value_eq parameter time (defined time inside))
  change prepared.edge.imagPart.eval time =
    (curve.denominatorAt time).normSq * (prepared.position parameter time).im at reading
  rewrite [constant time inside] at reading
  rewrite [reading]
  exact Purelib.Data.Rat.Sign.Typed.Compatibility.ofCoordinate_mul_pos_left _ _
    (prepared.scale_positive time (defined time inside))

/-- Constant genuine quotient coordinates force zero actual cut crossings in the retained whole-path scan. -/
theorem constant_crossings : comparison.traversal.crossings = 0 :=
  comparison.traversal.crossings_eq.trans
    (comparison.traversal.cover.crossings_zero_of_imaginary_sign (Sign.ofCoordinate point.im)
      (constant_imaginary_sign prepared comparison defined point constant))

/-- The actual original endpoint normalization caches agree for a constant genuine quotient position. -/
theorem constant_endpoints : comparison.traversal.terminal.direction = comparison.traversal.initial.direction := by
  have lower : comparison.interval.Contains comparison.interval.lower :=
    ⟨Purelib.Data.Rat.Fraction.Order.Basic.le_refl _, comparison.interval.valid⟩
  have upper : comparison.interval.Contains comparison.interval.upper :=
    ⟨comparison.interval.valid, Purelib.Data.Rat.Fraction.Order.Basic.le_refl _⟩
  have reading := (constant _ upper).trans (constant _ lower).symm
  have original : curve.point comparison.interval.upper = curve.point comparison.interval.lower :=
    Basic.ext (congrArg Pair.re reading) (congrArg Pair.im reading)
  exact prepared.sample_direction_eq_of_point_eq prepared parameter _ _
    comparison.traversal.terminal comparison.traversal.initial (defined _ upper) (defined _ lower) original

/-- The actual retained constant-direction scan has the zero lift, including its original endpoint convention. -/
theorem constant_turn : comparison.traversal.turn = Turn.Lifted.zero comparison.traversal.positive :=
  (comparison.traversal.turn_of_closed
    (constant_endpoints prepared comparison defined point constant)).trans
      (congrArg (Turn.Lifted.integerTurns comparison.traversal.positive)
        (constant_crossings prepared comparison defined point constant))

/-- The same actual original cleared edge has raw Cauchy winding zero by its retained scan and endpoint phases. -/
theorem constant_raw : prepared.edge.doubledWinding = 0 := by
  have phase := comparison.traversal.terminal.quarterPhase_eq_of_direction_eq comparison.traversal.initial
    (constant_endpoints prepared comparison defined point constant)
  rewrite [comparison.start_eq, comparison.stop_eq] at phase
  have raw := comparison.raw_eq
  rewrite [phase, constant_crossings prepared comparison defined point constant] at raw
  omega0

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared
