module

import Purelib.Examples.RationalFunctions.CircleQuarterTurning
import Purelib.RationalFunctions.Curve.Turning.Scale
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Events.Prepare
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Tactic.Ring

/-!
# Original quotient-circle and quadratic path comparison

The supplied original circle preparation and comparison are retained from
their actual quarter owner. A distinct original quadratic path has its own
independently retained five-cell scan. Their actual pointwise quotient
relation gives equal lifted turns and open raw readings without adopting
one path's scan or normalization data as the other path's data.
-/

namespace TestPurelib.RationalFunctions.CircleQuarterScaling

open Purelib
open Purelib.Examples.RationalFunctions
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Geometry.Rational.Plane.Turn
open Path.Winding (Comparison)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Events

/-- Retain the original quadratic numerator path and its own original parameter endpoints. -/
private def quadratic : PolynomialEdge :=
  ⟨⟨[-1, 0, 1]⟩, ⟨[2, 0]⟩, 0, 1⟩

/-- The actual quadratic path has the original displayed coordinate reading at every original parameter. -/
private theorem quadratic_value (time : Rational) : Path.value quadratic (1 : Rational) time =
    (⟨1 - time ^ 2, 2 * time⟩ : Pair Rational 1) := by
  apply Pair.ext
  · change ((0 * time + -1) * time + 0) * time + 1 = 1 - time ^ 2
    ring1
  · change (0 * time + 2) * time + 0 = 2 * time
    ring1

/-- Retain the four original quadratic scanner outcomes before adopting any successful certificate. -/
private def attempts :=
  (Prepare.cauchyEventResolution? quadratic.realPart quadratic.imagPart ⟨0, 1 / 4, by decide⟩,
    Prepare.cauchyEventResolution? quadratic.realPart quadratic.imagPart ⟨1 / 4, 1 / 2, by decide⟩,
    Prepare.cauchyEventResolution? quadratic.realPart quadratic.imagPart ⟨1 / 2, 3 / 4, by decide⟩,
    Prepare.cauchyEventResolution? quadratic.realPart quadratic.imagPart ⟨3 / 4, 1, by decide⟩)

/-- Retain two additional actual scans only for the unresolved original third cell. -/
private def refinedAttempts :=
  (Prepare.cauchyEventResolution? quadratic.realPart quadratic.imagPart ⟨1 / 2, 5 / 8, by decide⟩,
    Prepare.cauchyEventResolution? quadratic.realPart quadratic.imagPart ⟨5 / 8, 3 / 4, by decide⟩)

/-- The retained coarse third-cell attempt is unresolved and proves no zero or global obstruction. -/
theorem original_coarse_attempt_unresolved : attempts.2.2.1.isSome = false := by decide

/-- Adopt those same original quadratic scanner caches and compute its original endpoint normalizations once. -/
private def comparison : Comparison quadratic (1 : Rational) :=
  Comparison.ofResolution (interval := ⟨0, 1, by decide⟩) (by decide) rfl rfl
    (.split (1 / 2) (by decide) (by decide)
      (.split (1 / 4) (by decide) (by decide)
        (.cell (attempts.1.get (by decide))) (.cell (attempts.2.1.get (by decide))))
      (.split (3 / 4) (by decide) (by decide)
        (.split (5 / 8) (by decide) (by decide)
          (.cell (refinedAttempts.1.get (by decide))) (.cell (refinedAttempts.2.get (by decide))))
        (.cell (attempts.2.2.2.get (by decide)))))

/-- Adopt the exact supplied original circle comparison from its retained differential reduction. -/
private def originalComparison := CircleQuarterTurning.reduction0.1

/-- The independently retained original intervals have the same actual endpoints. -/
private theorem same_interval : comparison.interval = originalComparison.interval := by
  have lower : comparison.interval.lower = originalComparison.interval.lower := by
    have original := originalComparison.start_eq
    have endpoint := congrArg PolynomialEdge.start CircleQuarterTurning.prepared0.edge_eq
    change CircleQuarterTurning.prepared0.edge.start = 0 at endpoint
    exact comparison.start_eq.trans (endpoint.symm.trans original.symm)
  have upper : comparison.interval.upper = originalComparison.interval.upper := by
    have original := originalComparison.stop_eq
    have endpoint := congrArg PolynomialEdge.stop CircleQuarterTurning.prepared0.edge_eq
    change CircleQuarterTurning.prepared0.edge.stop = 1 at endpoint
    exact comparison.stop_eq.trans (endpoint.symm.trans original.symm)
  generalize source : comparison.interval = first
  generalize target : originalComparison.interval = last
  cases first with
  | mk firstLower firstUpper firstValid =>
    cases last with
    | mk lastLower lastUpper lastValid =>
      rewrite [source, target] at lower upper
      cases lower
      cases upper
      rfl

/-- Read the original circle denominator's real scalar. -/
private def denominator (time : Rational) : Rational := time ^ 2 + 1

/-- That same original denominator scalar is strictly positive for every rational parameter. -/
private theorem denominator_positive (time : Rational) : 0 < denominator time := by
  have bound := Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct time) (Basic.le_refl (1 : Rational))
  exact (by decide : (0 : Rational) < 0 + 1).trans_le bound

/-- The original physical quotient position is its retained quadratic numerator divided by its original denominator. -/
private theorem position_relation (time : Rational) :
    CircleQuarterTurning.prepared0.position (1 : Rational) time =
      Pair.scale (denominator time)⁻¹ (Path.value quadratic 1 time) := by
  have original := (Circle.circle 1).numeratorAt_eq_point_mul_denominatorAt time (Circle.circle_denominator_ne 1 time)
  rewrite [Circle.circle_numeratorAt, Gaussian.Basic.one_mul, Circle.circle_denominatorAt] at original
  have real := congrArg Gaussian.Basic.re original
  have imaginary := congrArg Gaussian.Basic.im original
  have numerator : Path.value quadratic (1 : Rational) time =
      Pair.scale (denominator time) (CircleQuarterTurning.prepared0.position (1 : Rational) time) := by
    rewrite [quadratic_value]
    apply Pair.ext
    · change 1 - time ^ 2 = (time ^ 2 + 1) * ((Circle.circle 1).point time).re
      change 1 - time ^ 2 = ((Circle.circle 1).point time).re * (time ^ 2 + 1) -
        ((Circle.circle 1).point time).im * 0 at real
      exact real.trans (by ring1)
    · change 2 * time = (time ^ 2 + 1) * ((Circle.circle 1).point time).im
      change 2 * time = ((Circle.circle 1).point time).re * 0 +
        ((Circle.circle 1).point time).im * (time ^ 2 + 1) at imaginary
      exact imaginary.trans (by ring1)
  have scaled := congrArg (Pair.scale (denominator time)⁻¹) numerator
  rewrite [Pair.scale_scale, Fraction.Field.inv_mul_cancel _ (denominator_positive time).ne', Pair.scale_one] at scaled
  exact scaled.symm

/-- The independently retained actual quotient and quadratic paths have equal geometric crossing sums. -/
theorem actual_crossings : originalComparison.traversal.crossings = comparison.traversal.crossings :=
  CircleQuarterTurning.prepared0.crossings_eq_of_position_scale comparison originalComparison same_interval
    (fun time => (denominator time)⁻¹) (fun time _ => Circle.circle_denominator_ne 1 time)
    (fun time _ => Field.inv_pos_direct (denominator_positive time)) (fun time _ => position_relation time)

/-- The independently retained actual quotient and quadratic paths have equal signed lifted turns. -/
theorem actual_turn : originalComparison.traversal.turn = comparison.traversal.turn :=
  CircleQuarterTurning.prepared0.turn_eq_of_position_scale comparison originalComparison same_interval
    (fun time => (denominator time)⁻¹) (fun time _ => Circle.circle_denominator_ne 1 time)
    (fun time _ => Field.inv_pos_direct (denominator_positive time)) (fun time _ => position_relation time)

/-- Both actual original raw readings agree, retaining their own endpoint phases and factor-four normalization. -/
theorem actual_raw : CircleQuarterTurning.prepared0.edge.doubledWinding = quadratic.doubledWinding :=
  CircleQuarterTurning.prepared0.raw_eq_of_position_scale comparison originalComparison same_interval
    (fun time => (denominator time)⁻¹) (fun time _ => Circle.circle_denominator_ne 1 time)
    (fun time _ => Field.inv_pos_direct (denominator_positive time)) (fun time _ => position_relation time)

/-- The two distinct actual path owners retain their different original terminal L1 normalization factors. -/
theorem normalization_caches : comparison.traversal.terminal.length = 2 ∧
    originalComparison.traversal.terminal.length = 4 := by
  constructor
  · decide
  · have reading := originalComparison.traversal.terminal.length_eq
    have normalized :
        (Path.value CircleQuarterTurning.prepared0.edge 1 originalComparison.interval.upper).l1Norm = 4 := by
      rewrite [originalComparison.stop_eq, CircleQuarterTurning.prepared0.edge_eq]
      decide
    exact reading.trans normalized

end TestPurelib.RationalFunctions.CircleQuarterScaling
