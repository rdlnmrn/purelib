module

import Purelib.Polynomial.Dense.Gaussian.Basic

public import Purelib.Curves.Superelliptic.Basic
public import Purelib.Data.Nat.GCD.Extended
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.GCD.Coprime
import Purelib.Data.Nat.Multiplication
import Purelib.Data.Nat.Divisibility
import Purelib.Tactic.QuotientFreeOmega

/-!
# Computed ramification powers of superelliptic equations

Extended Euclid retains the sheet count, original polynomial degree and
integer Bézout coefficients. Its common divisor gives the divided base and
root powers used by infinity coordinates, including non-coprime inputs.
-/

public section

namespace Purelib.Curves.Superelliptic

open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Data.Nat

/-- Compute the common divisor and Bézout data for the original sheet count and polynomial degree. -/
@[expose] def Curve.ramification {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) : GCD.Extended.Result :=
  GCD.Extended.compute sheets curve.polynomial.natDegree

/-- The computed common divisor of the sheet count and original polynomial degree. -/
@[expose] def Curve.ramificationDivisor {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) : Nat := curve.ramification.gcd

/-- The computed ramification divisor divides the retained sheet count. -/
theorem Curve.ramificationDivisor_dvd_sheets {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) : curve.ramificationDivisor ∣ sheets :=
  (GCD.Extended.compute_spec sheets curve.polynomial.natDegree).2.1

/-- The computed ramification divisor divides the original polynomial degree. -/
theorem Curve.ramificationDivisor_dvd_degree {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) : curve.ramificationDivisor ∣ curve.polynomial.natDegree :=
  (GCD.Extended.compute_spec sheets curve.polynomial.natDegree).2.2

/-- The original positive-degree curve bounds make its ramification divisor positive. -/
theorem Curve.ramificationDivisor_pos {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] :
    0 < curve.ramificationDivisor :=
  GCD.Extended.compute_gcd_positive_right sheets curve.degreePositive

/-- The positive-degree curve's original ramification divisor is bounded by its sheet count. -/
theorem Curve.ramificationDivisor_le_sheets {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] :
    curve.ramificationDivisor ≤ sheets :=
  Divisibility.le_of_dvd (by have bounded := curve.sheetsAtLeastTwo; omega0)
    curve.ramificationDivisor_dvd_sheets

/-- The retained coprimality certificate identifies the computed ramification divisor as one. -/
theorem CoprimeCurve.ramificationDivisor_eq_one {sheets : Nat} (curve : CoprimeCurve sheets) :
    curve.toCurve.ramificationDivisor = 1 :=
  curve.coprime.eq_one_of_dvd curve.toCurve.ramificationDivisor_dvd_sheets
    curve.toCurve.ramificationDivisor_dvd_degree

/-- The infinity base-coordinate power after dividing the sheet count by its ramification divisor. -/
@[expose] def Curve.infinityBasePower {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) : Nat := sheets / curve.ramificationDivisor

/-- The infinity root-coordinate power after dividing the original degree by its ramification divisor. -/
@[expose] def Curve.infinityRootPower {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) : Nat := curve.polynomial.natDegree / curve.ramificationDivisor

/-- The divided powers exactly balance the original sheet equation at infinity. -/
theorem Curve.infinity_power_balance {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) :
    curve.infinityBasePower * curve.polynomial.natDegree = sheets * curve.infinityRootPower := by
  have sheetsFactor := Division.div_mul_cancel curve.ramificationDivisor_dvd_sheets
  have degreeFactor := Division.div_mul_cancel curve.ramificationDivisor_dvd_degree
  change (sheets / curve.ramificationDivisor) * curve.polynomial.natDegree =
    sheets * (curve.polynomial.natDegree / curve.ramificationDivisor)
  calc
    _ = (sheets / curve.ramificationDivisor) *
        ((curve.polynomial.natDegree / curve.ramificationDivisor) * curve.ramificationDivisor) :=
      congrArg ((sheets / curve.ramificationDivisor) * ·) degreeFactor.symm
    _ = ((sheets / curve.ramificationDivisor) * curve.ramificationDivisor) *
        (curve.polynomial.natDegree / curve.ramificationDivisor) := by
      rw [Nat.mul_comm (curve.polynomial.natDegree / curve.ramificationDivisor) curve.ramificationDivisor,
        ← Multiplication.mul_assoc]
    _ = _ := congrArg (· * (curve.polynomial.natDegree / curve.ramificationDivisor)) sheetsFactor

/-- The original curve bounds make its computed infinity base power positive. -/
theorem Curve.infinityBasePower_pos {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] : 0 < curve.infinityBasePower :=
  Division.div_pos (Divisibility.le_of_dvd (by have bound := curve.sheetsAtLeastTwo; omega0)
    curve.ramificationDivisor_dvd_sheets) curve.ramificationDivisor_pos

/-- The original curve bounds make its computed infinity root power positive. -/
theorem Curve.infinityRootPower_pos {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] : 0 < curve.infinityRootPower :=
  Division.div_pos (Divisibility.le_of_dvd curve.degreePositive curve.ramificationDivisor_dvd_degree)
    curve.ramificationDivisor_pos

/-- The computed divided infinity powers retain their original executable quotient Bézout certificate. -/
def Curve.infinityPowersCoprime {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] :
    Coprime.Basic.CoprimeCertificate curve.infinityBasePower curve.infinityRootPower :=
  GCD.Coprime.quotientCoprimeCertificate sheets curve.degreePositive

/-- Zero degree-product remainder is divisibility by the original divided sheet power.

The same computed extended-Euclid result supplies the common divisor and
quotient Bézout coefficients. The statement keeps the actual curve's
original degree, sheet count and infinity base power.
-/
theorem Curve.power_degree_mod_eq_zero_iff {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] (power : Nat) :
    power * curve.polynomial.natDegree % sheets = 0 ↔ power % curve.infinityBasePower = 0 :=
  GCD.Coprime.mul_mod_eq_zero_iff sheets curve.degreePositive power

/-- Coprime infinity coordinates use the original sheet count as their base power. -/
theorem CoprimeCurve.infinityBasePower_eq {sheets : Nat} (curve : CoprimeCurve sheets) :
    curve.toCurve.infinityBasePower = sheets := by
  unfold Curve.infinityBasePower
  rw [curve.ramificationDivisor_eq_one]
  exact Division.div_one sheets

/-- Coprime infinity coordinates use the original polynomial degree as their root power. -/
theorem CoprimeCurve.infinityRootPower_eq {sheets : Nat} (curve : CoprimeCurve sheets) :
    curve.toCurve.infinityRootPower = curve.polynomial.natDegree := by
  unfold Curve.infinityRootPower
  rw [curve.ramificationDivisor_eq_one]
  exact Division.div_one curve.polynomial.natDegree

end Purelib.Curves.Superelliptic
