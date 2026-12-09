module

import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction
import Purelib.Polynomial.Dense.Gaussian.Degree
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Power
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Gaussian.Basic
public import Purelib.Polynomial.Dense.Gaussian.Bounds.LeadingDominance
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius
import Purelib.Polynomial.Dense.Gaussian.Reciprocal.Bounds
public import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Polynomial.Dense.Gaussian.Coefficients.LeadingSplit
import Purelib.Polynomial.Dense.Gaussian.Coefficients.Tail
import Mathlib.Algebra.Ring.Defs
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Tactic.Ring
import Purelib.Data.Nat.Subtraction

open Purelib.Data.Rat.Fraction.Order

open Purelib.Polynomial.Dense.Gaussian

/-!
# Coefficient bounds for global residual exclusion

The reversed polynomial's clearance on the reciprocal disk pays the original
positive threshold everywhere outside the coefficient-computed isolation square.
Beyond twice the squared radius the leading-term estimate supplies a larger floor.
-/

namespace Purelib.RootIsolation.Residual.Global.Bounds

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation

/-- A point outside the coefficient-computed closed square has larger squared norm.

A point within the closed radial disk satisfies both signed coordinate bounds of the square. -/
public theorem radiusSq_lt_normSq_of_not_largeSquare_contains
    (p : Basic.CanonicalCoefficients.CoefficientPolynomial) (sample :
      Gaussian.Basic.Canonical)
    (outside : ¬(Bounds.RootRadius.Box.largeSquareBox p).Contains sample) :
    Bounds.RootRadius.denseLargeSquareRadius p ^ 2 < Gaussian.Norm.Basic.normSq sample := by
  apply lt_of_not_ge
  intro bounded
  have real := Bounds.Square.signed_bounds_of_sq_le_sq (Bounds.RootRadius.denseLargeSquareRadius_pos p).le
    ((le_add_of_nonneg_right (Arithmetic.sq_nonneg_direct sample.im)).trans bounded)
  have imaginary := Bounds.Square.signed_bounds_of_sq_le_sq (Bounds.RootRadius.denseLargeSquareRadius_pos p).le
    ((le_add_of_nonneg_left (Arithmetic.sq_nonneg_direct sample.re)).trans bounded)
  exact outside ⟨real.1, real.2, imaginary⟩

/-- Bound the leading monomial on the annulus ending at twice the squared square radius.

The leading coefficient's squared norm multiplies the radius bound raised
to the polynomial's natural degree. -/
@[expose] public def annularLeadingUpper (p :
  Basic.CanonicalCoefficients.CoefficientPolynomial) : Fraction.Rational :=
  Gaussian.Norm.Basic.normSq p.leadingCoeff *
    (2 * Bounds.RootRadius.denseLargeSquareRadius p ^ 2) ^ p.natDegree

/-- The annular leading-monomial bound is positive for positive natural degree.

Positive degree supplies a nonzero leading coefficient, and the positive
computed radius makes the remaining natural power positive. -/
public theorem annularLeadingUpper_pos
    {p : Basic.CanonicalCoefficients.CoefficientPolynomial} (degreePositive : 0 <
      p.natDegree) :
    0 < annularLeadingUpper p := by
  have polynomialNonzero := Degree.Global.isZero_false_of_natDegree_pos degreePositive
  have leadingPositive := Gaussian.Norm.Basic.normSq_pos (Dense.Basic.DensePolynomial.leadingCoeff_ne_zero
    polynomialNonzero)
  have radialPositive : 0 < 2 * Bounds.RootRadius.denseLargeSquareRadius p ^ 2 :=
    Arithmetic.mul_pos_direct (by decide)
      (Arithmetic.pow_pos_direct
        (Bounds.RootRadius.denseLargeSquareRadius_pos p) 2)
  exact Arithmetic.mul_pos_direct leadingPositive
    (Arithmetic.pow_pos_direct radialPositive p.natDegree)

/-- Compute the residual threshold excluding samples outside the isolation square.

The minimum retains the far-field dominance margin and the annular gap
quotient with its coefficient-computed leading-monomial denominator. -/
@[expose] public def outsideResidualThreshold (p :
  Basic.CanonicalCoefficients.CoefficientPolynomial) : Fraction.Rational :=
  min (Bounds.LeadingDominance.largeSquareDominanceMargin p)
    (Bounds.LeadingDominance.largeSquareDominanceMargin p ^ 2 / (4 *
      annularLeadingUpper p))

/-- The outside-residual threshold is positive for a positive-degree polynomial.

Both entries of the retained minimum are positive: the dominance margin
and its squared quotient by four times the annular leading bound. -/
public theorem outsideResidualThreshold_pos
    {p : Basic.CanonicalCoefficients.CoefficientPolynomial} (degreePositive : 0 <
      p.natDegree) :
    0 < outsideResidualThreshold p := by
  have marginPositive := Bounds.LeadingDominance.largeSquareDominanceMargin_pos degreePositive
  exact Basic.lt_min marginPositive
    (Field.div_pos_direct
      (Arithmetic.pow_pos_direct marginPositive 2)
      (Arithmetic.mul_pos_direct (by decide)
        (annularLeadingUpper_pos degreePositive)))

/-- The original annular quotient certifies every point in the closed exterior of the coefficient radius.

The radial power in reciprocal-disk clearance dominates its value on the boundary. The coefficient gap
and the annular denominator compare against the leading monomial at that same radius. -/
public theorem exterior_residual_lower {p : Basic.CanonicalCoefficients.CoefficientPolynomial}
    (degreePositive : 0 < p.natDegree) {sample : Gaussian.Basic.Canonical}
    (outside : Bounds.RootRadius.denseLargeSquareRadius p ^ 2 ≤ Gaussian.Norm.Basic.normSq sample) :
    Bounds.LeadingDominance.largeSquareDominanceMargin p ^ 2 / (4 * annularLeadingUpper p) ≤
      Gaussian.Norm.Basic.normSq (p.eval sample) := by
  let r := Bounds.RootRadius.denseLargeSquareRadius p ^ 2
  let leading := Gaussian.Norm.Basic.normSq p.leadingCoeff
  let margin := Bounds.LeadingDominance.largeSquareDominanceMargin p
  have radialNonnegative : 0 ≤ r := Arithmetic.sq_nonneg_direct _
  have leadingNonnegative : 0 ≤ leading := Gaussian.Norm.Basic.normSq_nonneg _
  have marginBound : margin ≤ leading * r ^ p.natDegree := by
    have weight := Bounds.RootRadius.denseLowerCoefficientWeight_nonneg p
    have smaller := Arithmetic.sub_le_sub_left_direct weight (leading * r)
    have gap : leading * r - Bounds.RootRadius.denseLowerCoefficientWeight p ≤ leading * r :=
      smaller.trans_eq (by ring1)
    have degree : p.natDegree - 1 + 1 = p.natDegree :=
      (Nat.add_comm _ _).trans (Data.Nat.Subtraction.add_sub_of_le degreePositive)
    have powers := (congrArg (r ^ ·) degree).symm.trans (pow_succ r (p.natDegree - 1))
    exact (Arithmetic.mul_le_mul_of_nonneg_right_direct gap
      (Arithmetic.pow_nonneg_direct radialNonnegative (p.natDegree - 1))).trans_eq (by
        rw [powers]; ring1)
  have annular : leading * r ^ p.natDegree ≤ annularLeadingUpper p := by
    have twice : r ≤ 2 * r := (le_add_of_nonneg_right radialNonnegative).trans_eq (by ring1)
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.pow_le_pow_direct radialNonnegative twice _)
      leadingNonnegative
  have floor : margin ^ 2 / (4 * annularLeadingUpper p) ≤ leading / 4 * r ^ p.natDegree := by
    apply (Field.div_le_iff_pos (Arithmetic.mul_pos_direct (by decide) (annularLeadingUpper_pos degreePositive))).mpr
    have paid := Arithmetic.mul_le_mul_direct marginBound (marginBound.trans annular)
      (Bounds.LeadingDominance.largeSquareDominanceMargin_pos degreePositive).le
      (Arithmetic.mul_nonneg_direct leadingNonnegative (Arithmetic.pow_nonneg_direct radialNonnegative _))
    calc
      _ = margin * margin := by ring1
      _ ≤ (leading * r ^ p.natDegree) * annularLeadingUpper p := paid
      _ = (leading / 4 * 4) * r ^ p.natDegree * annularLeadingUpper p := by
        rw [Fraction.Field.div_mul_cancel_of_ne leading 4 (by decide)]
      _ = _ := by ring1
  exact floor.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.pow_le_pow_direct radialNonnegative
    outside _) (Field.div_nonneg_direct leadingNonnegative (by decide))).trans
      (Reciprocal.Bounds.exterior_lower p degreePositive sample outside))

/-- The annular quotient bounds residuals between one and two squared coefficient radii. -/
public theorem outside_residual_lower_annulus {p : Basic.CanonicalCoefficients.CoefficientPolynomial}
    (degreePositive : 0 < p.natDegree) {sample : Gaussian.Basic.Canonical}
    (normLower : Bounds.RootRadius.denseLargeSquareRadius p ^ 2 ≤ Gaussian.Norm.Basic.normSq sample) :
    (normUpper : Gaussian.Norm.Basic.normSq sample ≤ 2 * Bounds.RootRadius.denseLargeSquareRadius p ^ 2) →
    Bounds.LeadingDominance.largeSquareDominanceMargin p ^ 2 / (4 * annularLeadingUpper p) ≤
      Gaussian.Norm.Basic.normSq (p.eval sample) := fun _ => exterior_residual_lower degreePositive normLower

/-- Beyond twice the squared large-square radius, the polynomial's squared residual norm exceeds its computed dominance
margin.

The finite leading-term estimate uses positive natural degree. -/
public theorem outside_residual_lower_far
    {p : Basic.CanonicalCoefficients.CoefficientPolynomial} (degreePositive : 0 < p.natDegree)
    {sample : Gaussian.Basic.Canonical}
    (normLower : 2 * Bounds.RootRadius.denseLargeSquareRadius p ^ 2 ≤ Gaussian.Norm.Basic.normSq
      sample) :
    Bounds.LeadingDominance.largeSquareDominanceMargin p ≤ Gaussian.Norm.Basic.normSq (p.eval
      sample) := by
  let radiusSq := Bounds.RootRadius.denseLargeSquareRadius p ^ 2
  let sampleSq := Gaussian.Norm.Basic.normSq sample
  let leadingNorm := Gaussian.Norm.Basic.normSq p.leadingCoeff
  let weight := Bounds.RootRadius.denseLowerCoefficientWeight p
  let exponent := p.natDegree - 1
  let half : Fraction.Rational := (2 : Fraction.Rational)⁻¹
  let leading := (Coefficients.LeadingSplit.leadingMonomial p).eval sample
  let lower := (Coefficients.Tail.lowerTermsPolynomial p).eval sample
  have radiusSqPositive : 0 < radiusSq := by
    dsimp only [radiusSq]
    exact Arithmetic.pow_pos_direct
      (Bounds.RootRadius.denseLargeSquareRadius_pos p) 2
  have oneLeRadiusSq : (1 : Fraction.Rational) ≤ radiusSq := by
    dsimp only [radiusSq]
    rw [pow_two]
    exact Arithmetic.mul_le_mul_direct
      (Bounds.RootRadius.one_le_denseLargeSquareRadius p)
        (Bounds.RootRadius.one_le_denseLargeSquareRadius p)
      (by decide) (Bounds.RootRadius.denseLargeSquareRadius_pos p).le
  have radiusLeTwice : radiusSq ≤ 2 * radiusSq := by
    calc
      radiusSq = 1 * radiusSq := by ring1
      _ ≤ 2 * radiusSq :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct
          (show (1 : Fraction.Rational) ≤ 2 by decide) radiusSqPositive.le
  have radiusSqLeSample : radiusSq ≤ sampleSq := by
    exact radiusLeTwice.trans (by
      simpa only [radiusSq, sampleSq] using normLower)
  have oneLeSample : (1 : Fraction.Rational) ≤ sampleSq :=
    oneLeRadiusSq.trans radiusSqLeSample
  have sampleNonnegative : 0 ≤ sampleSq := oneLeSample.trans' (by decide)
  have sampleUpper : sampleSq ≤ 2 * sampleSq := by
    simpa only [Fraction.Field.one_mul] using
      (Arithmetic.mul_le_mul_of_nonneg_right_direct
        (show (1 : Fraction.Rational) ≤ 2 by decide) sampleNonnegative)
  have lowerBound : Gaussian.Norm.Basic.normSq lower ≤ weight * sampleSq ^ exponent := by
    simpa only [lower, weight, sampleSq, exponent] using
      Bounds.LeadingDominance.normSq_lowerTermsPolynomial_eval_le degreePositive sampleUpper oneLeSample
  have halfSample : radiusSq ≤ sampleSq / 2 := by
    apply (Field.le_div_iff_pos
      (show (0 : Fraction.Rational) < 2 by decide)).2
    simpa only [radiusSq, sampleSq,
      Fraction.Field.mul_comm] using normLower
  have coefficientOrder : leadingNorm * radiusSq - weight ≤
      leadingNorm * (sampleSq / 2) - weight := by
    exact Arithmetic.sub_le_sub_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        halfSample (Gaussian.Norm.Basic.normSq_nonneg p.leadingCoeff)) weight
  have coefficientPositive : 0 < leadingNorm * radiusSq - weight := by
    dsimp only [leadingNorm, radiusSq, weight]
    exact Arithmetic.sub_pos_direct
      (Bounds.LeadingDominance.denseLowerCoefficientWeight_lt_leading_radiusSq degreePositive)
  have powerOrder : radiusSq ^ exponent ≤ sampleSq ^ exponent :=
    Arithmetic.pow_le_pow_direct radiusSqPositive.le
      radiusSqLeSample exponent
  have scaledCoefficient :
      (leadingNorm * radiusSq - weight) * radiusSq ^ exponent ≤
        (leadingNorm * (sampleSq / 2) - weight) * sampleSq ^ exponent :=
    Arithmetic.mul_le_mul_direct coefficientOrder powerOrder
      (Arithmetic.pow_nonneg_direct radiusSqPositive.le
        exponent)
      (coefficientPositive.trans_le coefficientOrder).le
  have degreeIdentity : exponent + 1 = p.natDegree := by
    dsimp only [exponent]
    exact (Nat.add_comm _ _).trans
      (Data.Nat.Subtraction.add_sub_of_le degreePositive)
  have leadingIdentity : Gaussian.Norm.Basic.normSq leading =
      leadingNorm * sampleSq ^ p.natDegree := by
    dsimp only [leading, leadingNorm, sampleSq]
    rw [Coefficients.LeadingSplit.leadingMonomial_eval degreePositive, Gaussian.Norm.Basic.normSq_mul,
      Gaussian.Power.normSq_pow]
  have marginToHalfDifference : Bounds.LeadingDominance.largeSquareDominanceMargin p ≤
      Gaussian.Norm.Basic.normSq leading / 2 - Gaussian.Norm.Basic.normSq lower := by
    calc
      Bounds.LeadingDominance.largeSquareDominanceMargin p =
          (leadingNorm * radiusSq - weight) * radiusSq ^ exponent := by
        rfl
      _ ≤ (leadingNorm * (sampleSq / 2) - weight) *
          sampleSq ^ exponent := scaledCoefficient
      _ = (leadingNorm * sampleSq ^ p.natDegree) / 2 -
          weight * sampleSq ^ exponent := by
        rw [← degreeIdentity, pow_succ]
        change (leadingNorm * (sampleSq * half) - weight) *
            sampleSq ^ exponent =
          (leadingNorm * (sampleSq ^ exponent * sampleSq)) * half -
            weight * sampleSq ^ exponent
        exact Fraction.Field.weighted_scale_identity leadingNorm sampleSq weight half exponent
      _ = Gaussian.Norm.Basic.normSq leading / 2 - weight * sampleSq ^ exponent := by
        rw [leadingIdentity]
      _ ≤ Gaussian.Norm.Basic.normSq leading / 2 - Gaussian.Norm.Basic.normSq lower :=
        Arithmetic.sub_le_sub_left_direct lowerBound _
  have sumLower := Gaussian.Norm.Bounds.half_normSq_sub_le_normSq_sub leading (-lower)
  have normalizedSum : leading - -lower = p.eval sample := by
    calc
      leading - -lower = leading + lower := by
        apply Gaussian.Basic.ext <;>
          simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.neg_re, Gaussian.Basic.neg_im,
            Gaussian.Basic.add_re, Gaussian.Basic.add_im] <;>
          ring1
      _ = p.eval sample := Coefficients.LeadingSplit.leadingMonomial_add_lowerTerms_eval
        degreePositive sample
  calc
    Bounds.LeadingDominance.largeSquareDominanceMargin p ≤
        Gaussian.Norm.Basic.normSq leading / 2 - Gaussian.Norm.Basic.normSq lower :=
          marginToHalfDifference
    _ = Gaussian.Norm.Basic.normSq leading / 2 - Gaussian.Norm.Basic.normSq (-lower) := by
      rw [Gaussian.Norm.Basic.normSq_neg]
    _ ≤ Gaussian.Norm.Basic.normSq (leading - -lower) := sumLower
    _ = Gaussian.Norm.Basic.normSq (p.eval sample) := by rw [normalizedSum]

/-- A sample outside the large square has residual above the exclusion threshold.

The radial certificate applies to every point excluded by a coordinate of the square. -/
public theorem outsideResidualThreshold_le_of_degree_pos
    {p : Basic.CanonicalCoefficients.CoefficientPolynomial} (degreePositive : 0 < p.natDegree)
    (sample : Gaussian.Basic.Canonical) (outside : ¬(Bounds.RootRadius.Box.largeSquareBox p).Contains
      sample) :
    outsideResidualThreshold p ≤ Gaussian.Norm.Basic.normSq (p.eval sample) := by
  have normLower :=
    (radiusSq_lt_normSq_of_not_largeSquare_contains p sample outside).le
  exact (Basic.min_le_right _ _).trans (exterior_residual_lower degreePositive normLower)

/-- A sample outside a degree-at-least-two polynomial's large square pays the original outside threshold. -/
public theorem outsideResidualThreshold_le
    {p : Basic.CanonicalCoefficients.CoefficientPolynomial} (degreeAtLeastTwo : 2 ≤ p.natDegree)
    (sample : Gaussian.Basic.Canonical) (outside : ¬(Bounds.RootRadius.Box.largeSquareBox p).Contains sample) :
    outsideResidualThreshold p ≤ Gaussian.Norm.Basic.normSq (p.eval sample) :=
  outsideResidualThreshold_le_of_degree_pos ((show 0 < (2 : Nat) by decide +kernel).trans_le degreeAtLeastTwo)
    sample outside

/-- Compute a shared outside residual floor from common leading quadrance bounds, radius and degree.

The lower leading quadrance pays the original dominance margin. The upper
leading quadrance and common radius bound its original annular denominator.
-/
@[expose] public def uniformOutsideResidualFloor (leadingFloor leadingCeiling radius : Fraction.Rational)
    (degree : Nat) : Fraction.Rational :=
  min leadingFloor (leadingFloor ^ 2 / (4 * (leadingCeiling * (2 * radius ^ 2) ^ degree)))

/-- Positive leading quadrance bounds and radius make their common outside residual floor positive. -/
public theorem uniformOutsideResidualFloor_pos {leadingFloor leadingCeiling radius : Fraction.Rational}
    (floorPositive : 0 < leadingFloor) (ceilingPositive : 0 < leadingCeiling) (radiusPositive : 0 < radius)
    (degree : Nat) : 0 < uniformOutsideResidualFloor leadingFloor leadingCeiling radius degree := by
  have twoSqPositive := Arithmetic.mul_pos_direct (show (0 : Fraction.Rational) < 2 by decide +kernel)
    (Arithmetic.pow_pos_direct radiusPositive 2)
  exact Basic.lt_min floorPositive (Field.div_pos_direct (Arithmetic.pow_pos_direct floorPositive 2)
    (Arithmetic.mul_pos_direct (by decide +kernel)
      (Arithmetic.mul_pos_direct ceilingPositive (Arithmetic.pow_pos_direct twoSqPositive degree))))

/-- The shared outside residual floor lies below the original coefficient-computed threshold.

The positive leading floor bounds the exact dominance gap. The same
original leading coefficient and root radius are below the shared bounds,
so the exact annular denominator is bounded above.
-/
public theorem uniformOutsideResidualFloor_le
    {p : Basic.CanonicalCoefficients.CoefficientPolynomial} (degreePositive : 0 < p.natDegree)
    {leadingFloor leadingCeiling radius : Fraction.Rational} (floorPositive : 0 < leadingFloor)
    (leadingLower : leadingFloor ≤ Gaussian.Norm.Basic.normSq p.leadingCoeff)
    (leadingUpper : Gaussian.Norm.Basic.normSq p.leadingCoeff ≤ leadingCeiling)
    (radiusLe : Bounds.RootRadius.denseLargeSquareRadius p ≤ radius) :
    uniformOutsideResidualFloor leadingFloor leadingCeiling radius p.natDegree ≤ outsideResidualThreshold p := by
  have leadingPositive := floorPositive.trans_le leadingLower
  have gapLower := leadingLower.trans (Bounds.LeadingDominance.leadingNorm_le_largeSquareDominanceMargin
    leadingPositive)
  have sampleRadiusPositive := Bounds.RootRadius.denseLargeSquareRadius_pos p
  have twiceBound := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.pow_le_pow_direct sampleRadiusPositive.le radiusLe 2)
    (show (0 : Fraction.Rational) ≤ 2 by decide +kernel)
  have twicePositive := Arithmetic.mul_pos_direct (show (0 : Fraction.Rational) < 2 by decide +kernel)
    (Arithmetic.pow_pos_direct sampleRadiusPositive 2)
  have annularPower := Arithmetic.pow_le_pow_direct twicePositive.le twiceBound p.natDegree
  have annularBound : annularLeadingUpper p ≤ leadingCeiling * (2 * radius ^ 2) ^ p.natDegree :=
    Arithmetic.mul_le_mul_direct leadingUpper annularPower
      (Arithmetic.pow_nonneg_direct twicePositive.le _) (leadingPositive.le.trans leadingUpper)
  have denominatorBound := Arithmetic.mul_le_mul_of_nonneg_left_direct annularBound
    (show (0 : Fraction.Rational) ≤ 4 by decide +kernel)
  have denominatorPositive := Arithmetic.mul_pos_direct (show (0 : Fraction.Rational) < 4 by decide +kernel)
    (annularLeadingUpper_pos degreePositive)
  have quotient := Field.div_le_div_of_cross (denominatorPositive.trans_le denominatorBound) denominatorPositive
    (Arithmetic.mul_le_mul_direct (Arithmetic.pow_le_pow_direct floorPositive.le gapLower 2) denominatorBound
      denominatorPositive.le (Arithmetic.pow_nonneg_direct (floorPositive.le.trans gapLower) 2))
  apply Basic.le_min
  · exact (Basic.min_le_left _ _).trans gapLower
  · exact (Basic.min_le_right _ _).trans quotient

end Purelib.RootIsolation.Residual.Global.Bounds
