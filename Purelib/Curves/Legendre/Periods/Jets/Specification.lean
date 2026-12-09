module

public import Purelib.Curves.Hyperelliptic.Differentials.OddPower.Basic
public import Purelib.Data.Gaussian.Cast
public import Purelib.Curves.Legendre.PicardFuchs.Polynomials
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Field

/-!
# Synchronized finite Legendre period jets

The ordinary period layer certifies differentials of the form `x^k dx/y`.
Parameter differentiation of the Legendre family also needs the odd powers
`y^3` and `y^5`.  This module adds only that narrow algebraic-integrand
interface.  A finite observation evaluates an explicit polynomial numerator,
uses the already certified sheet value, and builds the odd reciprocal power
from repeated constructive multiplication of `1/y`.

Value, first-derivative, and second-derivative programs are then locked to the
same displayed lifted cycle and exposed through one finite request table.
-/

public section

namespace Purelib.Curves.Legendre.Periods.Jets.Specification

open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Basic
open Purelib.Curves.Legendre
open Purelib.Curves.Legendre.PicardFuchs
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

/-- The original coordinate-selected numerator of the two value rows. -/
@[expose] def valueNumerator (coordinate : Fin 2) : CoefficientPolynomial :=
  if coordinate = 0 then Dense.Gaussian.Basic.constantOnePolynomial
  else Dense.Gaussian.Basic.coordinatePolynomial

/-- The original coordinate-selected numerator of the first parameter derivative rows. -/
@[expose] def firstDerivativeNumerator (coordinate : Fin 2) : CoefficientPolynomial :=
  if coordinate = 0 then Polynomials.basePolynomial
  else Polynomials.weightedBasePolynomial

/-- The original coordinate-selected numerator of the second parameter derivative rows. -/
@[expose] def secondDerivativeNumerator (coordinate : Fin 2) : CoefficientPolynomial :=
  if coordinate = 0 then Polynomials.squaredBasePolynomial
  else Polynomials.weightedSquaredBasePolynomial

/-- The value-channel integrand `x^k/y`, for `k=0,1`. -/
@[expose] def valueSpecification (parameter : Canonical) (coordinate : Fin 2) :
    OddPowerDifferential (Paths.polynomial parameter) :=
  OddPowerDifferential.ofCoefficients (Paths.polynomial parameter) (valueNumerator coordinate) 0 1

/-- Both original value-channel differentials have exactly one sheet factor in their denominator. -/
theorem valueSpecification_denominatorPairs (parameter : Canonical) (coordinate : Fin 2) :
    (valueSpecification parameter coordinate).denominatorPairs = 0 := rfl

/-- The first parameter derivative `x^k g(x)/(2 y^3)`. -/
@[expose] def firstDerivativeSpecification (parameter : Canonical) (coordinate : Fin 2) :
    OddPowerDifferential (Paths.polynomial parameter) :=
  OddPowerDifferential.ofCoefficients (Paths.polynomial parameter)
    (firstDerivativeNumerator coordinate) 1 (Cast.LegendrePeriodJets.realGaussian (1 / 2))

/-- The second parameter derivative `3 x^k g(x)^2/(4 y^5)`. -/
@[expose] def secondDerivativeSpecification (parameter : Canonical) (coordinate : Fin 2) :
    OddPowerDifferential (Paths.polynomial parameter) :=
  OddPowerDifferential.ofCoefficients (Paths.polynomial parameter)
    (secondDerivativeNumerator coordinate) 2 (Cast.LegendrePeriodJets.realGaussian (3 / 4))

/-- The first value channel is the unit numerator over the original sheet value. -/
@[simp] theorem valueSpecification_zero (parameter : Canonical) :
    valueSpecification parameter 0 =
      OddPowerDifferential.ofCoefficients (Paths.polynomial parameter)
      Dense.Gaussian.Basic.constantOnePolynomial 0 1 := rfl

/-- The second value channel is the coordinate numerator over the original sheet value. -/
@[simp] theorem valueSpecification_one (parameter : Canonical) :
    valueSpecification parameter 1 =
      OddPowerDifferential.ofCoefficients (Paths.polynomial parameter)
      Dense.Gaussian.Basic.coordinatePolynomial 0 1 := by
  unfold valueSpecification valueNumerator
  rw [ite_eq_right (Fin.ne_of_val_ne (Nat.succ_ne_zero 0))]

/-- The first derivative channel uses the base quadratic over twice the sheet cube. -/
@[simp] theorem firstDerivativeSpecification_zero (parameter : Canonical) :
    firstDerivativeSpecification parameter 0 =
      OddPowerDifferential.ofCoefficients (Paths.polynomial parameter)
      Polynomials.basePolynomial 1 (Cast.LegendrePeriodJets.realGaussian (1 / 2)) := rfl

/-- The weighted first derivative channel uses x times the base quadratic over twice the sheet cube. -/
@[simp] theorem firstDerivativeSpecification_one (parameter : Canonical) :
    firstDerivativeSpecification parameter 1 =
      OddPowerDifferential.ofCoefficients (Paths.polynomial parameter)
      Polynomials.weightedBasePolynomial 1 (Cast.LegendrePeriodJets.realGaussian (1 / 2)) := by
  unfold firstDerivativeSpecification firstDerivativeNumerator
  rw [ite_eq_right (Fin.ne_of_val_ne (Nat.succ_ne_zero 0))]

/-- The second derivative channel uses three quarters of the squared base quadratic over the sheet fifth power. -/
@[simp] theorem secondDerivativeSpecification_zero (parameter : Canonical) :
    secondDerivativeSpecification parameter 0 =
      OddPowerDifferential.ofCoefficients (Paths.polynomial parameter)
      Polynomials.squaredBasePolynomial 2 (Cast.LegendrePeriodJets.realGaussian (3 / 4)) := rfl

/-- The weighted second derivative channel includes the original coordinate factor over the sheet fifth power. -/
@[simp] theorem secondDerivativeSpecification_one (parameter : Canonical) :
    secondDerivativeSpecification parameter 1 =
      OddPowerDifferential.ofCoefficients (Paths.polynomial parameter)
      Polynomials.weightedSquaredBasePolynomial 2 (Cast.LegendrePeriodJets.realGaussian (3 / 4)) := by
  unfold secondDerivativeSpecification secondDerivativeNumerator
  rw [ite_eq_right (Fin.ne_of_val_ne (Nat.succ_ne_zero 0))]

end Purelib.Curves.Legendre.Periods.Jets.Specification

end
