module

import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Basic
public import Purelib.Data.Rat.Interval.Radius
import Purelib.Data.Rat.Sign.Products
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Rational.Basic
public import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
import Purelib.Tactic.Ring
import Mathlib.Algebra.Ring.Defs
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Evaluation
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Rat.Fraction.Order

/-!
# Strict polynomial signs on rational intervals

The retained polynomial inputs and interval bounds determine the certificate
indices. Each certificate retains its actual samples, signed chains and branch evidence.
-/

namespace Purelib.Polynomial.Dense.Rational.Sign.Interval.Basic

open Purelib
open Purelib.Polynomial
open Purelib.Data.Rat

@[expose] public section

set_option genInjectivity false in
/-- Proof-bearing finite strict-sign certificate.

The retained sample lies in the interval, and its squared value exceeds the
Lipschitz error bound throughout that interval. -/
structure Certificate (p : Basic.CoordinatePolynomial) (interval : Interval.Bounds)
  where
  /-- The rational sample at which the polynomial sign is certified. -/ sample : Fraction.Rational
  /-- The retained sample belongs to the closed interval. -/ sampleInside : interval.Contains sample
  /-- The squared sample value strictly exceeds the interval Lipschitz error bound. -/ margin :
    Bounds.Lipschitz.denseEvalSqLipschitzBound p interval *
      Interval.Radius.sampleRadiusSq interval sample < p.eval sample ^ 2

constructive_injectivity Certificate

end

end Purelib.Polynomial.Dense.Rational.Sign.Interval.Basic

namespace Purelib.Polynomial.Dense.Rational.Sign.Interval.Basic.Certificate

open Purelib
open Purelib.Polynomial
open Purelib.Data.Rat

/-- The retained squared sample value exceeds the actual whole-interval variation allowance by this gap.

The original polynomial, sample, interval radius and finite Lipschitz fold
remain the certificate's indices and data. No independent clearance is supplied.
-/
public def squaredGap {p : Basic.CoordinatePolynomial} {interval : Interval.Bounds}
    (certificate : Certificate p interval) : Fraction.Rational :=
  p.eval certificate.sample ^ 2 - Bounds.Lipschitz.denseEvalSqLipschitzBound p interval *
    Interval.Radius.sampleRadiusSq interval certificate.sample

/-- Read the same squared gap in its original sample, coefficient-bound and interval-radius data. -/
public theorem squaredGap_eq {p : Basic.CoordinatePolynomial} {interval : Interval.Bounds}
    (certificate : Certificate p interval) :
    certificate.squaredGap = p.eval certificate.sample ^ 2 -
      Bounds.Lipschitz.denseEvalSqLipschitzBound p interval *
        Interval.Radius.sampleRadiusSq interval certificate.sample := by
  exact Eq.trans (show certificate.squaredGap = p.eval certificate.sample ^ 2 -
    Bounds.Lipschitz.denseEvalSqLipschitzBound p interval *
      Interval.Radius.sampleRadiusSq interval certificate.sample from rfl) (Eq.refl _)

/-- The strict margin makes the same retained squared gap positive. -/
public theorem squaredGap_pos {p : Basic.CoordinatePolynomial} {interval : Interval.Bounds}
    (certificate : Certificate p interval) : 0 < certificate.squaredGap :=
  Arithmetic.sub_pos_direct certificate.margin

/-- The actual sample polynomial value has a positive square. -/
public theorem sample_sq_pos {p : Basic.CoordinatePolynomial} {interval : Interval.Bounds}
    (certificate : Certificate p interval) : 0 < p.eval certificate.sample ^ 2 := by
  have radiusNonnegative : 0 ≤ Interval.Radius.sampleRadiusSq interval certificate.sample :=
    (Arithmetic.sq_nonneg_direct _).trans
      (Fraction.Order.Basic.le_max_left _ _)
  exact (Arithmetic.mul_nonneg_direct
    (Bounds.Lipschitz.denseHornerSqBounds_nonneg p interval).2
    radiusNonnegative).trans_lt certificate.margin

/-- The same strict-sign certificate supplies a uniform quantitative product bound.

The original squared difference estimate gives twice the sample product at
least the positive squared gap. This strengthens sign agreement without
selecting a new sample or rebuilding an interval certificate.
-/
public theorem squaredGap_le_twice_mul {p : Basic.CoordinatePolynomial}
    {interval : Interval.Bounds}
    (certificate : Certificate p interval) {x : Fraction.Rational}
    (inside : interval.Contains x) : certificate.squaredGap ≤ 2 * p.eval x * p.eval certificate.sample := by
  have difference := Bounds.Lipschitz.eval_sub_sq_le p interval inside certificate.sampleInside
  have radius := Interval.Radius.sub_sq_le_sampleRadiusSq interval
    (sample := certificate.sample) (x := x) inside
  have bound := difference.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct radius
    (Bounds.Lipschitz.denseHornerSqBounds_nonneg p interval).2)
  have rearranged := Arithmetic.sub_le_sub_left_direct bound (p.eval certificate.sample ^ 2)
  have identity : p.eval certificate.sample ^ 2 - (p.eval x - p.eval certificate.sample) ^ 2 =
      2 * p.eval x * p.eval certificate.sample - p.eval x ^ 2 := by ring1
  rewrite [identity] at rearranged
  exact rearranged.trans ((Arithmetic.sub_le_sub_left_direct
    (Arithmetic.sq_nonneg_direct (p.eval x))
    (2 * p.eval x * p.eval certificate.sample)).trans_eq (by ring1))

/-- A strict-sign certificate determines a genuine positive squared-value floor over its whole interval. -/
public def squaredFloor {p : Basic.CoordinatePolynomial} {interval : Interval.Bounds}
    (certificate : Certificate p interval) : Fraction.Rational :=
  let sampleSquare := p.eval certificate.sample ^ 2
  let variation := Bounds.Lipschitz.denseEvalSqLipschitzBound p interval *
    Interval.Radius.sampleRadiusSq interval certificate.sample
  let gap := sampleSquare - variation
  gap ^ 2 / (4 * sampleSquare)

/-- Read the original squared floor without reconstructing its sample or coefficient-bound data. -/
public theorem squaredFloor_eq {p : Basic.CoordinatePolynomial} {interval : Interval.Bounds}
    (certificate : Certificate p interval) :
    certificate.squaredFloor = certificate.squaredGap ^ 2 / (4 * p.eval certificate.sample ^ 2) := by
  exact Eq.trans (show certificate.squaredFloor =
    certificate.squaredGap ^ 2 / (4 * p.eval certificate.sample ^ 2) from rfl) (Eq.refl _)

/-- The retained sample and strict gap make the actual squared floor positive. -/
public theorem squaredFloor_pos {p : Basic.CoordinatePolynomial} {interval : Interval.Bounds}
    (certificate : Certificate p interval) : 0 < certificate.squaredFloor := by
  exact Fraction.Order.Field.div_pos_direct
    (Arithmetic.exact_rational_sq_pos certificate.squaredGap_pos.ne')
    (Arithmetic.mul_pos_direct (by decide) certificate.sample_sq_pos)

/-- Every actual polynomial value in the certified interval satisfies its derived squared floor.

Squaring the positive product bound and dividing by the positive retained
sample square gives the whole-cell clearance. No root separation, compactness
or desired quotient estimate is assumed.
-/
public theorem squaredFloor_le_eval_sq {p : Basic.CoordinatePolynomial}
    {interval : Interval.Bounds}
    (certificate : Certificate p interval) {x : Fraction.Rational}
    (inside : interval.Contains x) : certificate.squaredFloor ≤ p.eval x ^ 2 := by
  have productBound := certificate.squaredGap_le_twice_mul inside
  have squared := Arithmetic.pow_le_pow_direct certificate.squaredGap_pos.le productBound 2
  apply (Fraction.Order.Field.div_le_iff_pos
    (Arithmetic.mul_pos_direct (by decide : (0 : Fraction.Rational) < 4)
      certificate.sample_sq_pos)).mpr
  exact squared.trans_eq (by ring1)

/-- The actual certified denominator and a supplied squared numerator budget bound the same rational ratio.

The denominator floor is derived from the original strict sample margin.
The numerator hypothesis concerns its actual value, without an assumed
bound on the quotient or its source interpretation.
-/
public theorem ratio_sq_le {p : Basic.CoordinatePolynomial} {interval : Interval.Bounds}
    (certificate : Certificate p interval) {x numerator bound : Fraction.Rational}
    (inside : interval.Contains x) (upper : numerator ^ 2 ≤ bound) :
    (numerator / p.eval x) ^ 2 ≤ bound / certificate.squaredFloor := by
  have floor := certificate.squaredFloor_le_eval_sq inside
  have denominatorPositive := certificate.squaredFloor_pos.trans_le floor
  have ratio : (numerator / p.eval x) ^ 2 = numerator ^ 2 / p.eval x ^ 2 := by
    rewrite [pow_two, pow_two, pow_two, Fraction.Field.div_mul_div_direct]
    rfl
  rewrite [ratio]
  exact (Fraction.Order.Field.divide_mono upper denominatorPositive).trans
    (Fraction.Order.Field.div_le_div_of_nonneg_left_direct
      ((Arithmetic.sq_nonneg_direct numerator).trans upper) certificate.squaredFloor_pos floor)

/-- A second original polynomial has a coefficient-computed ratio bound throughout the same certified interval. -/
public theorem eval_ratio_sq_le {p : Basic.CoordinatePolynomial}
    {interval : Interval.Bounds}
    (certificate : Certificate p interval)
    (numerator : Basic.CoordinatePolynomial) {x : Fraction.Rational}
    (inside : interval.Contains x) :
    (numerator.eval x / p.eval x) ^ 2 ≤
      Bounds.Lipschitz.denseEvalSqBound numerator interval / certificate.squaredFloor :=
  certificate.ratio_sq_le inside (Bounds.Lipschitz.eval_sq_le numerator interval inside)

/-- Every value in the interval has the same strict sign as the sample value.

The retained squared margin excludes both a zero value and a sign change from the sample. -/
public theorem eval_mul_sample_pos {p : Basic.CoordinatePolynomial} {interval :
  Interval.Bounds}
    (certificate : Certificate p interval) {x : Fraction.Rational}
    (inside : interval.Contains x) :
    0 < p.eval x * p.eval certificate.sample := by
  have difference := Bounds.Lipschitz.eval_sub_sq_le p interval inside certificate.sampleInside
  have radius := Interval.Radius.sub_sq_le_sampleRadiusSq interval
    (sample := certificate.sample) (x := x) inside
  have slopeNonnegative := (Bounds.Lipschitz.denseHornerSqBounds_nonneg p interval).2
  have scaledRadius :
      Bounds.Lipschitz.denseEvalSqLipschitzBound p interval *
          (x - certificate.sample) ^ 2 ≤
        Bounds.Lipschitz.denseEvalSqLipschitzBound p interval *
          Interval.Radius.sampleRadiusSq interval certificate.sample :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct
      radius slopeNonnegative
  exact Sign.Products.mul_pos_of_sub_sq_lt_sq
    (difference.trans_lt (scaledRadius.trans_lt certificate.margin))

/-- Polynomial values at any two points of the certified interval have positive product.

Both points belong to the retained interval. Their signs agree with the same
nonzero sample value, so their product is strictly positive. -/
public theorem eval_mul_pos {p : Basic.CoordinatePolynomial} {interval :
  Interval.Bounds}
    (certificate : Certificate p interval) {x y : Fraction.Rational}
    (xInside : interval.Contains x) (yInside : interval.Contains y) :
    0 < p.eval x * p.eval y := by
  have xSample := certificate.eval_mul_sample_pos xInside
  have ySample := certificate.eval_mul_sample_pos yInside
  rcases lt_trichotomy (p.eval certificate.sample) 0 with
      sampleNegative | sampleZero | samplePositive
  · have xNegative : p.eval x < 0 := by
      rcases lt_trichotomy (p.eval x) 0 with xNegative | xZero | xPositive
      · exact xNegative
      · rw [xZero, zero_mul] at xSample
        exact (lt_irrefl 0 xSample).elim
      · have productNegative :=
          Arithmetic.mul_neg_of_pos_of_neg_direct
            xPositive sampleNegative
        exact (lt_asymm xSample productNegative).elim
    have yNegative : p.eval y < 0 := by
      rcases lt_trichotomy (p.eval y) 0 with yNegative | yZero | yPositive
      · exact yNegative
      · rw [yZero, zero_mul] at ySample
        exact (lt_irrefl 0 ySample).elim
      · have productNegative :=
          Arithmetic.mul_neg_of_pos_of_neg_direct
            yPositive sampleNegative
        exact (lt_asymm ySample productNegative).elim
    exact Arithmetic.mul_pos_of_neg_of_neg_direct
      xNegative yNegative
  · rw [sampleZero, mul_zero] at xSample
    exact (lt_irrefl 0 xSample).elim
  · have xPositive : 0 < p.eval x := by
      rcases lt_trichotomy (p.eval x) 0 with xNegative | xZero | xPositive
      · have productNegative :=
          Arithmetic.mul_neg_of_neg_of_pos_direct
            xNegative samplePositive
        exact (lt_asymm xSample productNegative).elim
      · rw [xZero, zero_mul] at xSample
        exact (lt_irrefl 0 xSample).elim
      · exact xPositive
    have yPositive : 0 < p.eval y := by
      rcases lt_trichotomy (p.eval y) 0 with yNegative | yZero | yPositive
      · have productNegative :=
          Arithmetic.mul_neg_of_neg_of_pos_direct
            yNegative samplePositive
        exact (lt_asymm ySample productNegative).elim
      · rw [yZero, zero_mul] at ySample
        exact (lt_irrefl 0 ySample).elim
      · exact yPositive
    exact Arithmetic.mul_pos_direct xPositive yPositive

/-- The polynomial does not vanish at any point of the certified interval.

Interval membership and the retained strict squared margin exclude a zero
value at the supplied point. -/
public theorem eval_ne_zero {p : Basic.CoordinatePolynomial} {interval :
  Interval.Bounds}
    (certificate : Certificate p interval) {x : Fraction.Rational}
    (inside : interval.Contains x) : p.eval x ≠ 0 := by
  intro zero
  have positive := certificate.eval_mul_sample_pos inside
  rw [zero, zero_mul] at positive
  exact (lt_irrefl 0 positive).elim

/-- The lower and upper endpoint values have positive product.

Both endpoints belong to the retained closed interval, so the strict sample
margin gives a positive product of their polynomial values. -/
public theorem endpoint_stable {p : Basic.CoordinatePolynomial} {interval :
  Interval.Bounds}
    (certificate : Certificate p interval) :
    0 < p.eval interval.lower * p.eval interval.upper :=
  certificate.eval_mul_pos ⟨le_rfl, interval.valid⟩ ⟨interval.valid, le_rfl⟩

/-- A strict-sign interval certificate implies the polynomial zero test is false.

The retained sample supplies an explicit nonzero evaluation, which rules
out the polynomial zero test. -/
public theorem polynomial_nonzero {p : Basic.CoordinatePolynomial} {interval :
  Interval.Bounds}
    (certificate : Certificate p interval) : p.isZero = false :=
  Basic.DensePolynomial.isZero_false_of_eval_ne
    (certificate.eval_ne_zero certificate.sampleInside)

/-- Construct an original strict-sign certificate from retained sample and root-modulus observations on a refinement.

The actual smaller interval refines the same original root interval.
Its computed coefficient bound cannot increase; the supplied squared
radius and strict margin therefore certify this actual interval at the
same original sample. The constructor evaluates neither the polynomial
nor another coefficient bound.
-/
@[expose] public def ofRefinedSample {p : Basic.CoordinatePolynomial} {interval root : Interval.Bounds}
    (sample value slope radiusSq : Fraction.Rational)
    (value_eq : value = p.eval sample)
    (slope_eq : slope = Bounds.Lipschitz.denseEvalSqLipschitzBound p root)
    (inside : interval.Contains sample) (refines : interval.Refines root)
    (radiusBound : Interval.Radius.sampleRadiusSq interval sample ≤ radiusSq)
    (strictMargin : slope * radiusSq < value ^ 2) : Certificate p interval :=
  { sample, sampleInside := inside
    margin := by
      have radiusNonnegative : 0 ≤ Interval.Radius.sampleRadiusSq interval sample :=
        (Arithmetic.sq_nonneg_direct (interval.lower - sample)).trans (Fraction.Order.Basic.le_max_left _ _)
      have slopeComparison := Bounds.Lipschitz.denseEvalSqLipschitzBound_le_of_refines p refines
      rewrite [← slope_eq] at slopeComparison
      have slopeNonnegative := (Bounds.Lipschitz.denseHornerSqBounds_nonneg p root).2
      rewrite [← slope_eq] at slopeNonnegative
      have firstBound := Arithmetic.mul_le_mul_of_nonneg_right_direct slopeComparison radiusNonnegative
      have lastBound := Arithmetic.mul_le_mul_of_nonneg_left_direct radiusBound slopeNonnegative
      rewrite [value_eq] at strictMargin
      exact (firstBound.trans lastBound).trans_lt strictMargin }

/-- Refinement adopts the same supplied original sample without computing a replacement observation. -/
public theorem ofRefinedSample_sample {p : Basic.CoordinatePolynomial} {interval root : Interval.Bounds}
    {sample value slope radiusSq : Fraction.Rational} {value_eq : value = p.eval sample}
    {slope_eq : slope = Bounds.Lipschitz.denseEvalSqLipschitzBound p root}
    {inside : interval.Contains sample} {refines : interval.Refines root}
    {radiusBound : Interval.Radius.sampleRadiusSq interval sample ≤ radiusSq}
    {strictMargin : slope * radiusSq < value ^ 2} :
    (ofRefinedSample sample value slope radiusSq value_eq slope_eq inside refines radiusBound strictMargin).sample =
      sample := rfl

end Purelib.Polynomial.Dense.Rational.Sign.Interval.Basic.Certificate
