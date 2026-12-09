module

public import Purelib.Approximation.Gaussian.Process.OneSided
public import Purelib.Approximation.OneSided.BoundProcess
public import Purelib.Data.Rat.Interval.Bisection

public import Purelib.Approximation.Bound.Operational
public import Purelib.Approximation.Gaussian.Process.Coherence.Basic
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Interval.Comparison
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-!
# Gaussian observations of rational bound processes

The paired lower and upper views use the same original bound state. The
existing located-pair conversion supplies Gaussian balls and translates a
squared accuracy request into a finite rational width request.
-/

namespace Purelib.Approximation.Gaussian.Process.RationalBound

open Purelib.Approximation
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order

/-- Pair the endpoints of each original rational bound without changing its state or request.

The fixed request in the one-sided endpoint views is only their individual
refinement operation. The paired request is the original arbitrary positive
width request, and both endpoints always retain the same original state. -/
@[expose] public def locatedPair (process : BoundProcess) :
    LocatedPair (process.lowerRequestProcess 1 (by decide))
      (process.upperRequestProcess 1 (by decide)) where
  State := process.State
  observation state := ⟨state, state, (process.bound state).valid⟩
  initial := process.initial
  request := process.request
  request_refines state epsilon positive :=
    ⟨(process.request_refines state epsilon positive).lower,
      (process.request_refines state epsilon positive).upper⟩
  accurate state epsilon positive := process.accurate state epsilon positive
  refinesInitial state :=
    ⟨(process.refinesInitial state).lower, (process.refinesInitial state).upper⟩

/-- Observe the original rational bound states as real-axis Gaussian balls.

Refinement calls the original bound process with the existing rational gap
selector. The witness is the midpoint of that same retained interval. This
conversion alone does not establish coherence between branches. -/
@[expose] public def toProcess (process : BoundProcess) : Gaussian.Process :=
  { OneSided.LocatedPair.toProcess (locatedPair process) with
    witness := fun state =>
      ⟨RationalEmbedding.realPoint (process.bound state).midpoint,
        ⟨(process.bound state).midpoint, (process.bound state).midpoint_contains, rfl⟩⟩ }

/-- A Gaussian bound observation uses the original rational interval at the same state. -/
public theorem ball_eq (process : BoundProcess) (state : process.State) :
    (toProcess process).ball state = Enclosure.Ball.RationalInterval.ballOfBound (process.bound state) := rfl

/-- The Gaussian witness is the midpoint of the same original retained interval. -/
public theorem witness_eq (process : BoundProcess) (state : process.State) :
    ((toProcess process).witness state).val = RationalEmbedding.realPoint (process.bound state).midpoint := rfl

/-- Gaussian refinement calls the original rational request with the selected finite gap. -/
public theorem refine_eq (process : BoundProcess) (state : process.State)
    (target : Fraction.Rational) (positive : 0 < target) :
    (toProcess process).refine state target positive =
      process.request state (Rational.Request.Square.gapTarget target)
        (Rational.Request.Square.gapTarget_pos positive) := rfl

/-- Overlapping rational bounds give a coherent Gaussian process on the original refinement states.

Its allowance is the square of the retained interval width. Two independent requests may use different
histories: overlap of those two intervals bounds the distance between all their real candidates. -/
@[expose] public def coherent (bounds : BoundProcess) (overlap : bounds.Coherent) :
    Coherence.Basic.Coherent (toProcess bounds) where
  allowance state := (bounds.bound state).width ^ 2
  allowance_nonneg _ := Arithmetic.sq_nonneg_direct _
  ball_radius_le _ := le_rfl
  possible_close := by
    intro leftState rightState leftValue rightValue leftPossible rightPossible
    change ∃ candidate : Fraction.Rational,
      (bounds.bound leftState).Contains candidate ∧
        leftValue = RationalEmbedding.realPoint candidate at leftPossible
    change ∃ candidate : Fraction.Rational,
      (bounds.bound rightState).Contains candidate ∧
        rightValue = RationalEmbedding.realPoint candidate at rightPossible
    rcases leftPossible with ⟨left, leftInside, rfl⟩
    rcases rightPossible with ⟨right, rightInside, rfl⟩
    have absolute := Interval.abs_sub_le_of_overlaps leftInside rightInside (overlap leftState rightState)
    have squared := Arithmetic.pow_le_pow_direct
      (Arithmetic.abs_nonneg_direct (left - right)) absolute 2
    rw [Bounds.Abs.abs_sq_direct] at squared
    rw [RationalEmbedding.realPoint_sub, RationalEmbedding.normSq_realPoint]
    have widthSquares : 0 ≤ (bounds.bound leftState).width ^ 2 +
        (bounds.bound rightState).width ^ 2 := by
      have both := Arithmetic.add_le_add_direct
        (Arithmetic.sq_nonneg_direct (bounds.bound leftState).width)
        (Arithmetic.sq_nonneg_direct (bounds.bound rightState).width)
      simpa only [Fraction.Field.zero_add] using both
    calc
      (left - right) ^ 2 ≤
          ((bounds.bound leftState).width + (bounds.bound rightState).width) ^ 2 := squared
      _ ≤ 2 * ((bounds.bound leftState).width ^ 2 +
          (bounds.bound rightState).width ^ 2) := Bounds.Square.add_sq_le_two _ _
      _ ≤ 4 * ((bounds.bound leftState).width ^ 2 +
          (bounds.bound rightState).width ^ 2) :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide) widthSquares
  accuracyRequest target := target
  accuracyRequest_pos positive := positive
  refine_accurate := by
    intro state target _ request positive small
    exact ((toProcess bounds).accurate state request positive).trans small

end Purelib.Approximation.Gaussian.Process.RationalBound
