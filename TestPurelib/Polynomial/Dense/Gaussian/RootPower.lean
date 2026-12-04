module

import Purelib.Polynomial.Dense.Gaussian.LinearFactor.Power

/-!
# Maximal root powers from original Gaussian coefficient tables

A leading-zero table for the squared circle denominator retains its two
actual linear factors and final nonvanishing quotient. A nonroot scan keeps
the original unnormalized quotient table literally.
-/

namespace TestPurelib.Polynomial.Dense.Gaussian.RootPower

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.LinearFactor

/-- The original circle denominator squared, with a representation-only leading zero. -/
private def original : CoefficientPolynomial := ⟨[0, 1, 0, 2, 0, 1]⟩

/-- Retain the actual maximal-root scan at the original positive imaginary unit. -/
private def repeated := RootPower.ofNonzero original (⟨0, 1⟩ : Canonical) (by decide)

/-- The actual retained scan removes the displayed imaginary root exactly twice. -/
theorem repeated_order : repeated.order = 2 := by decide

/-- The accumulated retained factor is the original positive-root linear factor squared. -/
theorem repeated_factor : repeated.factor.coeffs = [1, ⟨0, -2⟩, -1] := by decide

/-- The same synthetic scan retains the negative-root factor squared as its actual final quotient. -/
theorem repeated_quotient : repeated.quotient.coeffs = [1, ⟨0, 2⟩, -1] := by decide

/-- The original automatic derivative reads through the same retained order and quotient at every Gaussian point. -/
theorem original_derivative (point : Canonical) :
    (point - (⟨0, 1⟩ : Canonical)) *
        (Purelib.Polynomial.Dense.Derivative.derivative original).eval point =
      (point - (⟨0, 1⟩ : Canonical)) ^ repeated.order *
        ((repeated.order : Canonical) * repeated.quotient.eval point +
          (point - (⟨0, 1⟩ : Canonical)) *
            (Purelib.Polynomial.Dense.Derivative.derivative repeated.quotient).eval point) :=
  repeated.eval_derivative_mul point

/-- An original nonroot scan retains the complete original coefficient table without normalization. -/
theorem nonroot_quotient :
    (RootPower.ofNonzero original 1 (by decide)).quotient = original := by decide

end TestPurelib.Polynomial.Dense.Gaussian.RootPower
