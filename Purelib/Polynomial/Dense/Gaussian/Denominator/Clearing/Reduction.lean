module

public import Purelib.Data.Gaussian.Fraction.NaturalDenominator
import Purelib.Data.Gaussian.Basic
import Purelib.Data.GaussianInt.Basic
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Nat.Coprime.Arithmetic
import Purelib.Data.Nat.GCD.Coprime
import Purelib.Data.Nat.GCD.Scalar
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
public import Purelib.Polynomial.Dense.GaussianInt.Evaluation.Homogeneous.NaturalDenominator.Balanced
import Purelib.Tactic.Ring

/-! # Split normalization of homogeneous Gaussian fractions -/

namespace Purelib.Polynomial.Dense.Gaussian.Denominator.Clearing

open Purelib.Data
open Purelib.Data.Nat
open Purelib.Data.Nat.Coprime
open Purelib.Data.Rat
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Basic.Canonical.Fraction (NaturalDenominator)
open _root_.Purelib.Polynomial.Dense.GaussianInt.Evaluation.Homogeneous.NaturalDenominator
  (homogeneousEval homogeneousEvalBalanced homogeneousEvalBalanced_eq)

/-- A scalar gcd equal to one certifies reducedness with erased Bézout data. -/
private theorem reduced_of_gcd {numerator denominator : Nat}
    (unit : GCD.Scalar.gcd numerator denominator = 1) : Fraction.Reduced numerator denominator := by
  rw [GCD.Scalar.gcd_eq_compute] at unit
  exact ⟨GCD.Coprime.coprimeCertificateOfGcdOne numerator denominator unit⟩

/-- Coprimality with a denominator passes to each of its natural powers. -/
private theorem reduced_pow {numerator denominator : Nat}
    (reduced : Fraction.Reduced numerator denominator) (power : Nat) :
    Fraction.Reduced numerator (denominator ^ power) := by
  obtain ⟨certificate⟩ := reduced
  induction power with
  | zero =>
      rw [Nat.pow_zero]
      exact ⟨⟨0, 1, by
        change 0 * (numerator : Int) + 1 * 1 = 1
        rw [Int.Arithmetic.zero_mul, Int.one_mul, Int.Arithmetic.zero_add]⟩⟩
  | succ power ih =>
      obtain ⟨previous⟩ := ih
      rw [Nat.pow_succ]
      exact ⟨Coprime.Arithmetic.mul_right previous certificate⟩

/-- The product contribution inherits coprimality through the signed affine shift. -/
private theorem reduced_shift {coefficient argument tail : Int} {denominator degree : Nat}
    (leading : Fraction.Reduced coefficient.natAbs denominator)
    (point : Fraction.Reduced argument.natAbs denominator) :
    Fraction.Reduced (coefficient * argument ^ degree + tail * (denominator : Int)).natAbs
      (denominator ^ degree) := by
  apply reduced_pow _ degree
  obtain ⟨coefficientCertificate⟩ := leading
  obtain ⟨pointCertificate⟩ := point
  obtain ⟨powerCertificate⟩ := reduced_pow ⟨pointCertificate.symm⟩ degree
  have product := Coprime.Arithmetic.mul_left coefficientCertificate powerCertificate.symm
  have magnitude : (coefficient * argument ^ degree).natAbs =
      coefficient.natAbs * argument.natAbs ^ degree := by
    rw [Int.Arithmetic.natAbs_mul, Int.Arithmetic.natAbs_pow]
  rw [← magnitude] at product
  exact ⟨Coprime.Arithmetic.add_int_mul product tail⟩

/-- A displayed coordinate of a raw fraction retains a coprime multiplier on its denominator.

Only the original raw denominator is used in the numerical gcd; the fact that the second factor is
coprime is erased. The output fields use the existing canonical reduction. -/
private def normalizeCoprime (raw : Fraction.RawFraction) (factor : Nat) (positive : 0 < factor)
    (coprime : Fraction.Reduced raw.num.natAbs factor) : Fraction.Rational :=
  let small := Fraction.normalize raw
  ⟨small.num, small.den * factor, Nat.mul_pos small.den_pos positive, by
    have divides : small.num.natAbs ∣ raw.num.natAbs := by
      let gcd := GCD.Scalar.gcd raw.num.natAbs raw.den
      change (raw.num / (gcd : Int)).natAbs ∣ raw.num.natAbs
      have exactDivisor := (GCD.Scalar.gcd_dvd raw.num.natAbs raw.den).1
      rw [Fraction.natAbs_ediv_of_dvd (GCD.Scalar.gcd_positive_right _ raw.den_pos) exactDivisor]
      exact ⟨gcd, (Division.div_mul_cancel exactDivisor).symm⟩
    obtain ⟨factorCertificate⟩ := coprime
    obtain ⟨scaleCertificate⟩ := small.reduced
    exact ⟨Coprime.Arithmetic.mul_right scaleCertificate
      (Coprime.Arithmetic.of_dvd_left factorCertificate divides)⟩⟩

/-- The split normalization has the same cross-product as the full denominator display. -/
private theorem normalizeCoprime_equivalent (raw : Fraction.RawFraction) (factor : Nat)
    (positive : 0 < factor) (coprime : Fraction.Reduced raw.num.natAbs factor) :
    Fraction.Equivalent (normalizeCoprime raw factor positive coprime).toRaw
      ⟨raw.num, raw.den * factor, Nat.mul_pos raw.den_pos positive⟩ := by
  have cross := Fraction.normalize_equivalent raw
  change (Fraction.normalize raw).num * (raw.den : Int) =
    raw.num * ((Fraction.normalize raw).den : Int) at cross
  change (Fraction.normalize raw).num * ((raw.den * factor : Nat) : Int) =
    raw.num * (((Fraction.normalize raw).den * factor : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, ← Int.Arithmetic.mul_assoc, cross, Int.Arithmetic.mul_assoc]

/-- A Gaussian-integer power at a real argument has the original integer power as its real coordinate. -/
private theorem real_pow (value : Int) (degree : Nat) :
    (⟨value, 0⟩ : GaussianInt) ^ degree = ⟨value ^ degree, 0⟩ := by
  induction degree with
  | zero => rw [pow_zero, Int.Arithmetic.pow_zero]; rfl
  | succ degree ih =>
      rw [pow_succ, Int.Arithmetic.pow_succ, ih]
      apply GaussianInt.ext
      · rw [GaussianInt.mul_re, Int.mul_zero, Int.Arithmetic.sub_zero]
      · rw [GaussianInt.mul_im, Int.mul_zero, Int.Arithmetic.zero_mul, Int.add_zero]

/-- The real coordinate contributes its leading term and its original tail multiple. -/
private theorem homogeneous_re (argument : NaturalDenominator) (coefficient : GaussianInt)
    (remaining : List GaussianInt) (real : argument.numerator.im = 0) :
    (homogeneousEval argument.numerator argument.denominator (coefficient :: remaining)).re =
      coefficient.re * argument.numerator.re ^ remaining.length +
        (homogeneousEval argument.numerator argument.denominator remaining).re *
          (argument.denominator : Int) := by
  have argumentPower : argument.numerator ^ remaining.length =
      ⟨argument.numerator.re ^ remaining.length, 0⟩ := by
    rw [← real_pow]
    exact congrArg (fun z : GaussianInt => z ^ remaining.length) (GaussianInt.ext rfl real)
  rw [homogeneousEval, GaussianInt.add_re, GaussianInt.mul_re, argumentPower, GaussianInt.mul_re]
  change _ * _ - _ * 0 + ((argument.denominator : Int) * _ - 0 * _) = _
  rw [Int.mul_zero, Int.Arithmetic.zero_mul, Int.Arithmetic.sub_zero, Int.Arithmetic.sub_zero,
    Int.Arithmetic.mul_comm (argument.denominator : Int)]

/-- The imaginary coordinate contributes its leading term and its original tail multiple. -/
private theorem homogeneous_im (argument : NaturalDenominator) (coefficient : GaussianInt)
    (remaining : List GaussianInt) (real : argument.numerator.im = 0) :
    (homogeneousEval argument.numerator argument.denominator (coefficient :: remaining)).im =
      coefficient.im * argument.numerator.re ^ remaining.length +
        (homogeneousEval argument.numerator argument.denominator remaining).im *
          (argument.denominator : Int) := by
  have argumentPower : argument.numerator ^ remaining.length =
      ⟨argument.numerator.re ^ remaining.length, 0⟩ := by
    rw [← real_pow]
    exact congrArg (fun z : GaussianInt => z ^ remaining.length) (GaussianInt.ext rfl real)
  rw [homogeneousEval, GaussianInt.add_im, GaussianInt.mul_im, argumentPower, GaussianInt.mul_im]
  change _ * 0 + _ * _ + ((argument.denominator : Int) * _ + 0 * _) = _
  rw [Int.mul_zero, Int.Arithmetic.zero_mul, Int.Arithmetic.zero_add, Int.add_zero,
    Int.Arithmetic.mul_comm (argument.denominator : Int)]

/-- A canonical fraction reads any positive-denominator display with the same cross-product. -/
private theorem eq_div_of_equivalent (value : Fraction.Rational) (raw : Fraction.RawFraction)
    (equivalent : Fraction.Equivalent value.toRaw raw) :
    value = (raw.num : Fraction.Rational) / (raw.den : Fraction.Rational) := by
  have valueNonzero : (value.den : Fraction.Rational) ≠ 0 :=
    (Fraction.Cast.Order.natCast_pos_direct value.den_pos).ne'
  have rawNonzero : (raw.den : Fraction.Rational) ≠ 0 :=
    (Fraction.Cast.Order.natCast_pos_direct raw.den_pos).ne'
  have read : value = (value.num : Fraction.Rational) / (value.den : Fraction.Rational) := by
    apply Fraction.Field.mul_right_cancel_of_ne valueNonzero
    rw [Fraction.Field.div_mul_cancel_of_ne _ _ valueNonzero]
    exact Fraction.Cast.representative_mul_den value
  refine read.trans (Fraction.Field.div_eq_div_of_cross_mul valueNonzero rawNonzero ?_)
  change value.num * (raw.den : Int) = raw.num * (value.den : Int) at equivalent
  rw [Fraction.Cast.natCast_eq_fromInt, Fraction.Cast.natCast_eq_fromInt,
    ← Fraction.Cast.intCast_eq_fromInt (raw.den : Int), ← Fraction.Cast.intCast_eq_fromInt (value.den : Int),
    ← Fraction.Cast.intCast_mul_direct, ← Fraction.Cast.intCast_mul_direct, equivalent]

/-- An extra common factor in the old Gaussian display leaves each split-normalized coordinate unchanged. -/
private theorem normalizeCoprime_eq_scaled_div (raw : Fraction.RawFraction) (factor : Nat)
    (positive : 0 < factor) (coprime : Fraction.Reduced raw.num.natAbs factor)
    (multiplier : Nat) (multiplierPositive : 0 < multiplier) :
    normalizeCoprime raw factor positive coprime =
      ((raw.num * (multiplier : Int) : Int) : Fraction.Rational) /
        ((raw.den * (factor * multiplier) : Nat) : Fraction.Rational) := by
  have main := normalizeCoprime_equivalent raw factor positive coprime
  let multiplied : Fraction.RawFraction := ⟨raw.num * (multiplier : Int), raw.den * (factor * multiplier),
    Nat.mul_pos raw.den_pos (Nat.mul_pos positive multiplierPositive)⟩
  exact eq_div_of_equivalent _ multiplied (Fraction.equivalent_trans main (by
    change raw.num * ((raw.den * (factor * multiplier) : Nat) : Int) =
      raw.num * (multiplier : Int) * ((raw.den * factor : Nat) : Int)
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
    ring1))

/-- The saved whole-table power loses exactly one positive factor in the nonempty case. -/
private theorem degreePower_eq (argument : NaturalDenominator) (leading : GaussianInt)
    (tail : List GaussianInt) :
    (homogeneousEvalBalanced argument (leading :: tail)).2 / argument.denominator =
      argument.denominator ^ tail.length := by
  rw [homogeneousEvalBalanced_eq, List.length_cons, Nat.pow_succ, Nat.mul_comm]
  exact Division.mul_div_cancel_left _ argument.denominatorPositive

/-- The cached whole-table denominator power is positive. -/
private theorem retainedPositive (argument : NaturalDenominator) (coefficients : List GaussianInt) :
    0 < (homogeneousEvalBalanced argument coefficients).2 := by
  rw [homogeneousEvalBalanced_eq]
  exact Nat.pow_pos argument.denominatorPositive

/-- Dividing the saved whole-table power by the displayed denominator leaves a positive power. -/
private theorem degreePositive (argument : NaturalDenominator) (leading : GaussianInt)
    (tail : List GaussianInt) :
    0 < (homogeneousEvalBalanced argument (leading :: tail)).2 / argument.denominator := by
  rw [degreePower_eq]
  exact Nat.pow_pos argument.denominatorPositive

/-- The real homogeneous coordinate is coprime to the saved power at the degree. -/
private theorem reduced_re (argument : NaturalDenominator) (leading : GaussianInt)
    (tail : List GaussianInt) (real : argument.numerator.im = 0)
    (base : Fraction.Reduced argument.numerator.re.natAbs argument.denominator)
    (lead : Fraction.Reduced leading.re.natAbs argument.denominator) :
    Fraction.Reduced (homogeneousEvalBalanced argument (leading :: tail)).1.re.natAbs
      ((homogeneousEvalBalanced argument (leading :: tail)).2 / argument.denominator) := by
  rw [degreePower_eq, homogeneousEvalBalanced_eq, homogeneous_re argument leading tail real]
  exact reduced_shift lead base

/-- The imaginary homogeneous coordinate is coprime to the saved power at the degree. -/
private theorem reduced_im (argument : NaturalDenominator) (leading : GaussianInt)
    (tail : List GaussianInt) (real : argument.numerator.im = 0)
    (base : Fraction.Reduced argument.numerator.re.natAbs argument.denominator)
    (lead : Fraction.Reduced leading.im.natAbs argument.denominator) :
    Fraction.Reduced (homogeneousEvalBalanced argument (leading :: tail)).1.im.natAbs
      ((homogeneousEvalBalanced argument (leading :: tail)).2 / argument.denominator) := by
  rw [degreePower_eq, homogeneousEvalBalanced_eq, homogeneous_im argument leading tail real]
  exact reduced_shift lead base

/-- Restore the scales of a nonempty table using its single computed homogeneous evaluation. -/
private def restoreNonempty (argument : NaturalDenominator) (leading : GaussianInt) (tail : List GaussianInt)
    (scale : Nat) (positive : 0 < scale) : Canonical := by
  let retained := homogeneousEvalBalanced argument (leading :: tail)
  by_cases paid : argument.numerator.im = 0 ∧
      GCD.Scalar.gcd argument.numerator.re.natAbs argument.denominator = 1 ∧
      GCD.Scalar.gcd leading.re.natAbs argument.denominator = 1 ∧
      GCD.Scalar.gcd leading.im.natAbs argument.denominator = 1
  · let degreePower := retained.2 / argument.denominator
    have positiveDegree := degreePositive argument leading tail
    have base := reduced_of_gcd paid.2.1
    have real := reduced_re argument leading tail paid.1 base (reduced_of_gcd paid.2.2.1)
    have imag := reduced_im argument leading tail paid.1 base (reduced_of_gcd paid.2.2.2)
    exact ⟨normalizeCoprime ⟨retained.1.re, scale, positive⟩ degreePower positiveDegree real,
      normalizeCoprime ⟨retained.1.im, scale, positive⟩ degreePower positiveDegree imag⟩
  · exact (⟨retained.1 * GaussianInt.ofNat argument.denominator, scale * retained.2,
      Nat.mul_pos positive (retainedPositive argument (leading :: tail))⟩ : NaturalDenominator).value

/-- Restore both original scales of one cleared homogeneous polynomial evaluation.

At a real argument coprime to its displayed denominator, each leading
coordinate is tested for coprimality against that same denominator. When these
tests succeed, only the coefficient scale is used for normalization. Both
branches use the same balanced evaluation. -/
public def restoreHomogeneous (argument : NaturalDenominator) : (coefficients : List GaussianInt) →
    (scale : Nat) → 0 < scale → Canonical
  | [], scale, positive =>
      let retained := homogeneousEvalBalanced argument []
      (⟨retained.1 * GaussianInt.ofNat argument.denominator, scale * retained.2,
        Nat.mul_pos positive (retainedPositive argument [])⟩ : NaturalDenominator).value
  | leading :: tail, scale, positive => restoreNonempty argument leading tail scale positive

/-- The split restore returns the exact same original Gaussian fraction. -/
public theorem restoreHomogeneous_eq (argument : NaturalDenominator) (coefficients : List GaussianInt)
    (scale : Nat) (positive : 0 < scale)
    (powerPositive : 0 < (homogeneousEvalBalanced argument coefficients).2) :
    let retained := homogeneousEvalBalanced argument coefficients
    restoreHomogeneous argument coefficients scale positive =
      (⟨retained.1 * GaussianInt.ofNat argument.denominator, scale * retained.2,
        Nat.mul_pos positive powerPositive⟩ : NaturalDenominator).value := by
  cases coefficients with
  | nil => rfl
  | cons leading tail =>
      change restoreNonempty argument leading tail scale positive = _
      unfold restoreNonempty
      dsimp only
      split
      next paid =>
        let retained := homogeneousEvalBalanced argument (leading :: tail)
        let degreePower := retained.2 / argument.denominator
        have power : degreePower * argument.denominator = retained.2 := by
          change ((homogeneousEvalBalanced argument (leading :: tail)).2 / argument.denominator) *
            argument.denominator = (homogeneousEvalBalanced argument (leading :: tail)).2
          rw [degreePower_eq, homogeneousEvalBalanced_eq, List.length_cons, Nat.pow_succ]
        have positiveDegree := degreePositive argument leading tail
        have base := reduced_of_gcd paid.2.1
        have real := reduced_re argument leading tail paid.1 base (reduced_of_gcd paid.2.2.1)
        have imag := reduced_im argument leading tail paid.1 base (reduced_of_gcd paid.2.2.2)
        rw [NaturalDenominator.value_eq]
        apply Basic.ext
        · rw [GaussianInt.mul_re]
          change _ =
            ((retained.1.re * (argument.denominator : Int) - retained.1.im * 0 : Int) : Fraction.Rational) /
              ((scale * retained.2 : Nat) : Fraction.Rational)
          rw [Int.mul_zero, Int.Arithmetic.sub_zero]
          refine (normalizeCoprime_eq_scaled_div ⟨retained.1.re, scale, positive⟩ degreePower positiveDegree
            real argument.denominator argument.denominatorPositive).trans ?_
          exact congrArg (fun denominatorPower : Nat =>
            ((retained.1.re * (argument.denominator : Int) : Int) : Fraction.Rational) /
              ((scale * denominatorPower : Nat) : Fraction.Rational)) power
        · rw [GaussianInt.mul_im]
          change _ =
            ((retained.1.re * 0 + retained.1.im * (argument.denominator : Int) : Int) : Fraction.Rational) /
              ((scale * retained.2 : Nat) : Fraction.Rational)
          rw [Int.mul_zero, Int.Arithmetic.zero_add]
          refine (normalizeCoprime_eq_scaled_div ⟨retained.1.im, scale, positive⟩ degreePower positiveDegree
            imag argument.denominator argument.denominatorPositive).trans ?_
          exact congrArg (fun denominatorPower : Nat =>
            ((retained.1.im * (argument.denominator : Int) : Int) : Fraction.Rational) /
              ((scale * denominatorPower : Nat) : Fraction.Rational)) power
      next missed => rfl

end Purelib.Polynomial.Dense.Gaussian.Denominator.Clearing
