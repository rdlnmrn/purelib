module

public import Purelib.Polynomial.Power.Gaussian
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor
public import Purelib.Calculus.Jet.Quadratic.Basic
public import Purelib.Calculus.Jet.Quadratic.Arithmetic
public import Purelib.Calculus.Jet.Progressive.Quadratic.Trace.Exact
public import Purelib.Data.Gaussian.Power
import Purelib.Data.Gaussian.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

open Purelib.Polynomial.Dense.Gaussian.Bounds

/-!
# Quadratic jets of positive Gaussian powers

The displayed power values and formal derivative give an exact finite jet.
Its quadratic factor consumes a retained coefficient-fold Taylor bound on
the original rational box, with the same original positive exponent.
-/

public section

namespace Purelib.Polynomial.Power.Gaussian

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Geometry.Rational

/-- Construct an exact positive-power jet with the retained original box Taylor coefficient.

The output and base are the displayed positive powers, and the slope is the
actual derivative of their original monomial polynomial. The cached coefficient
is used directly as the quadratic factor, rather than recomputed per reading.
-/
@[expose] def quadraticJet (degree : Nat.Positive.RootDegree) (box : Box) (coefficient : Fraction.Rational)
    (coefficient_eq : coefficient = Box.Taylor.denseTaylorRemainderBound
      (rootPolynomial 0 degree) box)
    (first second : Gaussian.Basic.Canonical) (firstInside : box.Contains first) (secondInside : box.Contains second) :
    Calculus.Jet.Quadratic.Basic.Certificate (first - second) where
  base := second ^ degree.value
  output := first ^ degree.value
  slope := (Dense.Gaussian.GCD.derivative (rootPolynomial 0 degree)).eval second
  remainder := first ^ degree.value - second ^ degree.value -
    (first - second) * (Dense.Gaussian.GCD.derivative (rootPolynomial 0 degree)).eval second
  expansion := rfl
  factor := coefficient
  factor_nonneg := by
    rw [coefficient_eq]
    exact (Box.Taylor.denseTaylorRemainderBound_pos _ _).le
  remainder_le := by
    rw [← Gaussian.Norm.Basic.normSq_eq_canonical
      (first ^ degree.value - second ^ degree.value -
        (first - second) * (Dense.Gaussian.GCD.derivative (rootPolynomial 0 degree)).eval second),
      ← Gaussian.Norm.Basic.normSq_eq_canonical (first - second), coefficient_eq,
      Gaussian.Basic.mul_comm (first - second)]
    have bound := Box.Taylor.normSq_dense_taylor_remainder_le_denseTaylorRemainderBound
      (rootPolynomial 0 degree) firstInside secondInside
    rw [rootPolynomial_eval, rootPolynomial_eval, Gaussian.Basic.sub_zero, Gaussian.Basic.sub_zero] at bound
    exact bound

/-- The positive-power jet's slope is the original exponent times the preceding positive-power monomial. -/
theorem quadraticJet_slope (degree : Nat.Positive.RootDegree) (box : Box) (coefficient : Fraction.Rational)
    (coefficient_eq : coefficient = Box.Taylor.denseTaylorRemainderBound
      (rootPolynomial 0 degree) box)
    (first second : Gaussian.Basic.Canonical) (firstInside : box.Contains first) (secondInside : box.Contains second) :
    (quadraticJet degree box coefficient coefficient_eq first second firstInside secondInside).slope =
      (degree.value : Gaussian.Basic.Canonical) * second ^ (degree.value - 1) := derivative_eval 0 second degree

/-- Construct the reciprocal of the exact original power jet using its two displayed nonzero parameters. -/
@[expose] def reciprocalJet (degree : Nat.Positive.RootDegree) (box : Box) (coefficient : Fraction.Rational)
    (coefficient_eq : coefficient = Box.Taylor.denseTaylorRemainderBound
      (rootPolynomial 0 degree) box)
    (first second : Gaussian.Basic.Canonical) (firstInside : box.Contains first) (secondInside : box.Contains second)
    (firstNonzero : first ≠ 0) (secondNonzero : second ≠ 0) :
    Calculus.Jet.Quadratic.Basic.Certificate (first - second) :=
  (quadraticJet degree box coefficient coefficient_eq first second firstInside secondInside).reciprocal
    (Gaussian.Power.pow_ne_zero_direct second secondNonzero degree.value)
    (Gaussian.Power.pow_ne_zero_direct first firstNonzero degree.value)

/-- The reciprocal power jet retains its exact displayed inverse-power base. -/
theorem reciprocalJet_base (degree : Nat.Positive.RootDegree) (box : Box) (coefficient : Fraction.Rational)
    (coefficient_eq : coefficient = Box.Taylor.denseTaylorRemainderBound
      (rootPolynomial 0 degree) box)
    (first second : Gaussian.Basic.Canonical) (firstInside : box.Contains first) (secondInside : box.Contains second)
    (firstNonzero : first ≠ 0) (secondNonzero : second ≠ 0) :
    (reciprocalJet degree box coefficient coefficient_eq first second firstInside secondInside
      firstNonzero secondNonzero).base = (second ^ degree.value)⁻¹ := rfl

/-- The reciprocal power jet retains its exact displayed inverse-power output. -/
theorem reciprocalJet_output (degree : Nat.Positive.RootDegree) (box : Box) (coefficient : Fraction.Rational)
    (coefficient_eq : coefficient = Box.Taylor.denseTaylorRemainderBound
      (rootPolynomial 0 degree) box)
    (first second : Gaussian.Basic.Canonical) (firstInside : box.Contains first) (secondInside : box.Contains second)
    (firstNonzero : first ≠ 0) (secondNonzero : second ≠ 0) :
    (reciprocalJet degree box coefficient coefficient_eq first second firstInside secondInside
      firstNonzero secondNonzero).output = (first ^ degree.value)⁻¹ := rfl

/-- The inverse-power chain-rule factor cancels to the inverse next power of the same nonzero parameter. -/
private theorem inverse_power_factor (degree : Nat.Positive.RootDegree) (point : Gaussian.Basic.Canonical)
    (nonzero : point ≠ 0) :
    point ^ (degree.value - 1) * ((point ^ degree.value)⁻¹ * (point ^ degree.value)⁻¹) =
      (point ^ (degree.value + 1))⁻¹ := by
  have powers : point ^ (degree.value - 1) * point ^ (degree.value + 1) =
      point ^ degree.value * point ^ degree.value := by
    rw [← pow_add, ← pow_add]
    exact congrArg (fun exponent => point ^ exponent) (by have positive := degree.positive; omega0)
  have nonzeroPower := Gaussian.Power.pow_ne_zero_direct point nonzero degree.value
  apply Gaussian.Field.mul_right_cancel_of_ne
    (Gaussian.Power.pow_ne_zero_direct point nonzero (degree.value + 1))
  calc
    _ = (point ^ (degree.value - 1) * point ^ (degree.value + 1)) *
        ((point ^ degree.value)⁻¹ * (point ^ degree.value)⁻¹) := by ring1
    _ = (point ^ degree.value * (point ^ degree.value)⁻¹) *
        (point ^ degree.value * (point ^ degree.value)⁻¹) := by rw [powers]; ring1
    _ = 1 := by
      rw [Gaussian.Basic.Canonical.mul_inv_cancel _ nonzeroPower, Gaussian.Basic.one_mul]
    _ = _ := (Gaussian.Basic.Canonical.inv_mul_cancel _
      (Gaussian.Power.pow_ne_zero_direct point nonzero (degree.value + 1))).symm

/-- The reciprocal power jet's actual slope is the negative exponent times the inverse next parameter power. -/
theorem reciprocalJet_slope (degree : Nat.Positive.RootDegree) (box : Box) (coefficient : Fraction.Rational)
    (coefficient_eq : coefficient = Box.Taylor.denseTaylorRemainderBound
      (rootPolynomial 0 degree) box)
    (first second : Gaussian.Basic.Canonical) (firstInside : box.Contains first) (secondInside : box.Contains second)
    (firstNonzero : first ≠ 0) (secondNonzero : second ≠ 0) :
    (reciprocalJet degree box coefficient coefficient_eq first second firstInside secondInside
      firstNonzero secondNonzero).slope =
        -(degree.value : Gaussian.Basic.Canonical) * (second ^ (degree.value + 1))⁻¹ := by
  change -((quadraticJet degree box coefficient coefficient_eq first second firstInside secondInside).slope *
    ((second ^ degree.value)⁻¹ * (second ^ degree.value)⁻¹)) = _
  rw [quadraticJet_slope, Gaussian.Basic.mul_assoc, inverse_power_factor degree second secondNonzero]
  ring1

/-- Retain one exact reciprocal power certificate as a complete synchronized five-channel progressive trace. -/
@[expose] def reciprocalTrace (degree : Nat.Positive.RootDegree) (box : Box) (coefficient : Fraction.Rational)
    (coefficient_eq : coefficient = Box.Taylor.denseTaylorRemainderBound
      (rootPolynomial 0 degree) box)
    (first second : Gaussian.Basic.Canonical) (firstInside : box.Contains first) (secondInside : box.Contains second)
    (firstNonzero : first ≠ 0) (secondNonzero : second ≠ 0) :
    Calculus.Jet.Progressive.Quadratic.Trace (fun _ => first - second) :=
  Calculus.Jet.Progressive.Quadratic.Trace.exact
    (reciprocalJet degree box coefficient coefficient_eq first second firstInside secondInside
      firstNonzero secondNonzero)

end Purelib.Polynomial.Power.Gaussian
