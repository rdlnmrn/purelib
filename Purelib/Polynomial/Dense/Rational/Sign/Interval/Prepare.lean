module

import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Interval.Radius
import Purelib.Polynomial.Dense.Rational.Basic
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
public import Purelib.Polynomial.Dense.Rational.Sign.Interval.Basic
import Purelib.Tactic.Ring
import Mathlib.Algebra.Ring.Defs
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Dense.Evaluation

/-!
# Retained endpoint sign preparation

A finite squared Lipschitz margin is checked at the interval's retained
lower endpoint. Successful preparation returns that exact endpoint and
its original mathematical certificate.
-/

namespace Purelib.Polynomial.Dense.Rational.Sign.Interval.Prepare

open Purelib
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Dense.Rational.Bounds

/-- Compute a positive squared-radius request paid by a nonzero sample and its nonnegative squared coefficient bound.

The requested accuracy is capped by the actual sample square divided by
twice one plus its retained bound. This uses squared quantities throughout;
no square root or unsquared Lipschitz estimate is inferred.
-/
@[expose] public def toleranceSq (slope value requestSq : Fraction.Rational) : Fraction.Rational :=
  min requestSq (value ^ 2 / (2 * (slope + 1)))

/-- A nonzero retained sample and positive request make the computed squared tolerance positive. -/
public theorem toleranceSq_pos {slope value requestSq : Fraction.Rational}
    (nonnegative : 0 ≤ slope) (nonzero : value ≠ 0) (positive : 0 < requestSq) :
    0 < toleranceSq slope value requestSq := by
  have denominatorPositive : 0 < 2 * (slope + 1) := by
    apply Arithmetic.mul_pos_direct (by decide)
    have shifted := Arithmetic.add_lt_add_left_direct (show (0 : Fraction.Rational) < 1 by decide) slope
    rewrite [add_zero] at shifted
    exact nonnegative.trans_lt shifted
  exact Basic.lt_min positive (Field.div_pos_direct (Arithmetic.exact_rational_sq_pos nonzero) denominatorPositive)

/-- The computed squared tolerance gives a strict margin for the same nonzero sample and retained coefficient bound. -/
public theorem toleranceSq_margin {slope value requestSq : Fraction.Rational}
    (nonnegative : 0 ≤ slope) (nonzero : value ≠ 0) :
    slope * toleranceSq slope value requestSq < value ^ 2 := by
  have shifted := Arithmetic.add_lt_add_left_direct (show (0 : Fraction.Rational) < 1 by decide) slope
  rewrite [add_zero] at shifted
  have plusPositive := nonnegative.trans_lt shifted
  have denominatorPositive := Arithmetic.mul_pos_direct (show (0 : Fraction.Rational) < 2 by decide) plusPositive
  have enlarged := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (show (1 : Fraction.Rational) ≤ 2 by decide) plusPositive.le
  rewrite [one_mul] at enlarged
  have slopeLess := shifted.trans_le enlarged
  have scaled := Arithmetic.mul_lt_mul_of_pos_right_direct slopeLess (Arithmetic.exact_rational_sq_pos nonzero)
  have quotientMargin : slope * (value ^ 2 / (2 * (slope + 1))) < value ^ 2 := by
    calc
      _ = (slope * value ^ 2) / (2 * (slope + 1)) := by
        rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
        ring1
      _ < _ := (Field.div_lt_iff_pos denominatorPositive).mpr
        (by rewrite [Fraction.Field.mul_comm (2 * (slope + 1))] at scaled; exact scaled)
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Basic.min_le_right requestSq (value ^ 2 / (2 * (slope + 1)))) nonnegative).trans_lt quotientMargin

/-- Construct the original endpoint certificate from its genuine checked margin. -/
@[expose] public def certificateOfMargin (p : Dense.Rational.Basic.CoordinatePolynomial)
    (interval : Data.Rat.Interval.Bounds)
    (margin : Lipschitz.denseEvalSqLipschitzBound p interval *
      Interval.Radius.sampleRadiusSq interval interval.lower < p.eval interval.lower ^ 2) :
    Dense.Rational.Sign.Interval.Basic.Certificate p interval :=
  { sample := interval.lower, sampleInside := ⟨le_rfl, interval.valid⟩, margin := margin }

/-- Executable left-endpoint sign classifier.  The successful branch returns
the proof-bearing certificate whose tested inequality is definitionally the
Boolean comparison just performed.

The original finite Lipschitz bound and endpoint radius are compared
with the squared value at the same retained lower endpoint. A successful
branch retains that endpoint, its containment proof and the tested margin. -/
@[expose] public def certificate? (p : Dense.Rational.Basic.CoordinatePolynomial) (interval :
  Data.Rat.Interval.Bounds) :
    Option (Dense.Rational.Sign.Interval.Basic.Certificate p interval) :=
  if margin : Dense.Rational.Bounds.Lipschitz.denseEvalSqLipschitzBound p interval *
      Interval.Radius.sampleRadiusSq interval interval.lower < p.eval interval.lower ^ 2 then
    some (certificateOfMargin p interval margin)
  else none

/-- Classify the original endpoint using the supplied Horner, sample and allowance caches.

The exact cache equations identify the same strict test and original success constructor. The finite
comparison occurs once, and `none` retains its original inconclusive meaning.
-/
public def certificateFromCaches? (p : Dense.Rational.Basic.CoordinatePolynomial)
    (interval : Data.Rat.Interval.Bounds) (bounds : Polynomial.Bounds.Horner)
    (boundsOriginal : bounds = Lipschitz.denseHornerSqBounds p interval)
    (sampleValue : Fraction.Rational) (sampleOriginal : sampleValue = p.eval interval.lower)
    (allowance : Fraction.Rational)
    (allowanceOriginal : allowance = bounds.slope * Interval.Radius.sampleRadiusSq interval interval.lower) :
    Option (Dense.Rational.Sign.Interval.Basic.Certificate p interval) :=
  if margin : allowance < sampleValue ^ 2 then
    some (certificateOfMargin p interval (by
      have actual := margin
      rewrite [allowanceOriginal, sampleOriginal, boundsOriginal] at actual
      exact actual))
  else none

/-- The cache-adopting classifier retains the exact original classifier output for every supplied cache. -/
public theorem certificateFromCaches?_original (p : Dense.Rational.Basic.CoordinatePolynomial)
    (interval : Data.Rat.Interval.Bounds) (bounds : Polynomial.Bounds.Horner)
    (boundsOriginal : bounds = Lipschitz.denseHornerSqBounds p interval)
    (sampleValue : Fraction.Rational) (sampleOriginal : sampleValue = p.eval interval.lower)
    (allowance : Fraction.Rational)
    (allowanceOriginal : allowance = bounds.slope * Interval.Radius.sampleRadiusSq interval interval.lower) :
    certificateFromCaches? p interval bounds boundsOriginal sampleValue sampleOriginal allowance allowanceOriginal =
      certificate? p interval := by
  cases boundsOriginal
  cases sampleOriginal
  cases allowanceOriginal
  rfl

/-- An unresolved cache-based classification retains the actual failed strict margin. -/
public theorem certificateFromCaches?_none_margin (p : Dense.Rational.Basic.CoordinatePolynomial)
    (interval : Data.Rat.Interval.Bounds) (bounds : Polynomial.Bounds.Horner)
    (boundsOriginal : bounds = Lipschitz.denseHornerSqBounds p interval)
    (sampleValue : Fraction.Rational) (sampleOriginal : sampleValue = p.eval interval.lower)
    (allowance : Fraction.Rational)
    (allowanceOriginal : allowance = bounds.slope * Interval.Radius.sampleRadiusSq interval interval.lower)
    (none : certificateFromCaches? p interval bounds boundsOriginal sampleValue sampleOriginal allowance
      allowanceOriginal = none) : ¬ allowance < sampleValue ^ 2 := by
  intro margin
  unfold certificateFromCaches? at none
  rewrite [dite_eq_left margin] at none
  cases none

/-- The original classifier retains its original complete single-comparison output. -/
public theorem certificate?_original (p : Dense.Rational.Basic.CoordinatePolynomial)
    (interval : Data.Rat.Interval.Bounds) : certificate? p interval =
      if margin : Lipschitz.denseEvalSqLipschitzBound p interval *
          Interval.Radius.sampleRadiusSq interval interval.lower < p.eval interval.lower ^ 2 then
        some { sample := interval.lower, sampleInside := ⟨le_rfl, interval.valid⟩, margin := margin }
      else none := by
  unfold certificate? certificateOfMargin
  rfl

/-- The endpoint classifier succeeds exactly when its computed strict squared margin holds.

The original decidable margin chooses either the retained endpoint
certificate or none. The forward and reverse implications follow the same
chosen branch without changing the certificate or comparison. -/
public theorem certificate?_isSome_iff (p : Dense.Rational.Basic.CoordinatePolynomial) (interval :
  Data.Rat.Interval.Bounds) :
    (certificate? p interval).isSome = true ↔
      Dense.Rational.Bounds.Lipschitz.denseEvalSqLipschitzBound p interval *
          Interval.Radius.sampleRadiusSq interval interval.lower <
        p.eval interval.lower ^ 2 := by
  unfold certificate?
  by_cases margin : Dense.Rational.Bounds.Lipschitz.denseEvalSqLipschitzBound p interval *
      Interval.Radius.sampleRadiusSq interval interval.lower < p.eval interval.lower ^ 2
  · rw [dite_eq_left margin]
    exact ⟨fun _ => margin, fun _ => rfl⟩
  · rw [dite_eq_right margin]
    constructor
    · intro impossible
      cases impossible
    · intro strictMargin
      exact (margin strictMargin).elim

/-- A returned sign certificate entails the strict margin tested at the lower endpoint.

The returned original certificate can occur only in the successful
branch of the endpoint margin comparison. Its retained strict inequality
is exactly the displayed margin of the original classifier. -/
public theorem certificate?_some_margin {p : Dense.Rational.Basic.CoordinatePolynomial} {interval :
  Data.Rat.Interval.Bounds}
    {certificate : Dense.Rational.Sign.Interval.Basic.Certificate p interval}
    (found : certificate? p interval = some certificate) :
    Dense.Rational.Bounds.Lipschitz.denseEvalSqLipschitzBound p interval *
        Interval.Radius.sampleRadiusSq interval interval.lower <
      p.eval interval.lower ^ 2 := by
  unfold certificate? at found
  split at found
  · assumption
  · contradiction

end Purelib.Polynomial.Dense.Rational.Sign.Interval.Prepare
