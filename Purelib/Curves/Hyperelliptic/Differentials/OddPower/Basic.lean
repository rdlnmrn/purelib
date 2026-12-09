module

import Purelib.Data.Gaussian.Basic
public import Purelib.Algebra.Quadratic.Pair.Polynomial.Derivative
public import Purelib.Polynomial.Dense.Gaussian.Basic
import Init.Prelude
import Purelib.Polynomial.Dense.Basic
public import Purelib.Polynomial.Dense.Evaluation
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib

open Purelib.Polynomial.Dense.Gaussian.Basic

section
@[expose] public section

/-! Odd-power differentials with retained exact coefficient expressions. -/

namespace Purelib.Curves.Hyperelliptic.Differentials.OddPower.Basic

open Purelib.Algebra.Quadratic.Pair.Polynomial (Coefficients Expression)

/-- The canonical finite coefficient reduction of one displayed odd-power differential. -/
def coefficientSpec (radicand numerator : Coefficients) (pairs : Nat)
    (scale : Data.Gaussian.Basic.Canonical) : Expression radicand :=
  Expression.oddReciprocal radicand pairs (numerator.scale scale)

/-! ## Odd-power algebraic integrands -/

set_option genInjectivity false in
/-- A displayed differential `scale * numerator(x) * dx / y^(2*denominatorPairs+1)`. -/
structure OddPowerDifferential (radicand : Coefficients) where
  /-- The explicit Gaussian polynomial numerator of the differential. -/
  numerator : Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial
  /-- The number of additional pairs of sheet-value factors in the odd denominator power. -/ denominatorPairs : Nat
  /-- The exact Gaussian scalar multiplying the polynomial numerator. -/ scale : Data.Gaussian.Basic.Canonical
  /-- The cached reduced coefficients at this same original radicand. -/
  coefficient : Expression radicand
  /-- The cached expression belongs to these original numerator, exponent and scale. -/
  coefficient_eq : coefficient = coefficientSpec radicand numerator denominatorPairs scale

constructive_injectivity Purelib.Curves.Hyperelliptic.Differentials.OddPower.Basic.OddPowerDifferential

namespace OddPowerDifferential

variable {radicand : Coefficients}

/-- Compute the exact reduced coefficients once and retain their original specification. -/
def ofCoefficients (radicand numerator : Coefficients) (pairs : Nat)
    (scale : Data.Gaussian.Basic.Canonical) : OddPowerDifferential radicand :=
  ⟨numerator, pairs, scale, coefficientSpec radicand numerator pairs scale, rfl⟩

/-- Retain the original scalar data while constructing its coefficient expression on a new radicand.

The target coefficient cache is computed once from the target polynomial.
This operation asserts no equality between the two coefficient expressions,
root channels or fibres.
-/
def atRadicand (original : OddPowerDifferential radicand) (target : Coefficients) :
    OddPowerDifferential target :=
  ofCoefficients target original.numerator original.denominatorPairs original.scale

/-- A changed radicand retains the original numerator table literally. -/
theorem atRadicand_numerator (original : OddPowerDifferential radicand) (target : Coefficients) :
    (original.atRadicand target).numerator = original.numerator := rfl

/-- A changed radicand retains the original odd denominator pair count. -/
theorem atRadicand_denominatorPairs (original : OddPowerDifferential radicand) (target : Coefficients) :
    (original.atRadicand target).denominatorPairs = original.denominatorPairs := rfl

/-- A changed radicand retains the original scalar coefficient. -/
theorem atRadicand_scale (original : OddPowerDifferential radicand) (target : Coefficients) :
    (original.atRadicand target).scale = original.scale := rfl

/-- A changed radicand computes its coefficient cache from the target polynomial
and the retained original scalar data. -/
theorem atRadicand_coefficient (original : OddPowerDifferential radicand) (target : Coefficients) :
    (original.atRadicand target).coefficient =
      coefficientSpec target original.numerator original.denominatorPairs original.scale := rfl

/-- The odd sheet-value exponent, twice the retained pair count plus one. -/
def denominatorExponent
  (differential : OddPowerDifferential radicand) : Nat :=
  2 * differential.denominatorPairs + 1

end OddPowerDifferential

end Purelib.Curves.Hyperelliptic.Differentials.OddPower.Basic

end

end
