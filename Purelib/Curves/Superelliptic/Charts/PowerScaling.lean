module

public import Purelib.Polynomial.Dense.Gaussian.Reciprocal
import Purelib.Polynomial.Dense.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Algebra.Semiring.Normalization
import Purelib.Tactic.Ring

/-!
# Reciprocal coordinate scaling for arbitrary power equations

Scaling `y` by `w^scalePower` transports the equation `y^sheets = f(1/w)`
to a finite reciprocal polynomial whenever the degree balance is retained.
The residual identity also applies to inexact candidates, with the same
original polynomial and coordinate. Chart regularity is a separate condition.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.PowerScaling

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Polynomial.Dense
open Purelib.Algebra

/-- The reciprocal polynomial with its displayed origin factor.

The normalized original coefficients are reversed without discarding any
zero constant terms, then shifted by the retained origin order. -/
@[expose] def radicand (polynomial : Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial)
    (originOrder : Nat) : Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial :=
  Basic.DensePolynomial.shift originOrder (Gaussian.Reciprocal.reversed polynomial)

/-- Scale the original sheet coordinate by the reciprocal parameter power. -/
@[expose] def rootCoordinate (scalePower : Nat) (point root : Canonical) : Canonical :=
  point ^ scalePower * root

/-- The degree-balanced reciprocal radicand retains the original affine evaluation.

The supplied balance relates the original degree, origin order and sheet
scaling power. Nonzero reciprocal coordinates clear the same affine denominator. -/
theorem radicand_identity (polynomial : Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial)
    (sheets scalePower originOrder : Nat)
    (balance : polynomial.natDegree + originOrder = sheets * scalePower)
    (point : Canonical) (pointNonzero : point ≠ 0) :
    (radicand polynomial originOrder).eval point =
      point ^ (sheets * scalePower) * polynomial.eval point⁻¹ := by
  rw [radicand, Basic.DensePolynomial.eval_shift,
    Gaussian.Reciprocal.reversed_identity polynomial point pointNonzero]
  calc
    point ^ polynomial.natDegree * polynomial.eval point⁻¹ * point ^ originOrder =
        point ^ (polynomial.natDegree + originOrder) * polynomial.eval point⁻¹ := by
      rw [pow_add]
      ring1
    _ = _ := by rw [balance]

/-- Coordinate scaling transports the complete residual of any power-equation candidate.

The equality retains the original candidate, including when it is inexact.
The sheet count is arbitrary and the multiplier is the same clearing power
used by the reciprocal radicand. -/
theorem residual_identity (polynomial : Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial)
    (sheets scalePower originOrder : Nat)
    (balance : polynomial.natDegree + originOrder = sheets * scalePower)
    (point root : Canonical) (pointNonzero : point ≠ 0) :
    rootCoordinate scalePower point root ^ sheets - (radicand polynomial originOrder).eval point =
      point ^ (sheets * scalePower) * (root ^ sheets - polynomial.eval point⁻¹) := by
  rw [rootCoordinate, Semiring.Normalization.product_pow, ← pow_mul,
    Nat.mul_comm scalePower sheets,
    radicand_identity polynomial sheets scalePower originOrder balance point pointNonzero]
  ring1

/-- An exact affine power equation transports to the retained reciprocal equation. -/
theorem root_equation (polynomial : Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial)
    (sheets scalePower originOrder : Nat)
    (balance : polynomial.natDegree + originOrder = sheets * scalePower)
    (point root : Canonical) (pointNonzero : point ≠ 0)
    (equation : root ^ sheets = polynomial.eval point⁻¹) :
    rootCoordinate scalePower point root ^ sheets = (radicand polynomial originOrder).eval point := by
  have residual := residual_identity polynomial sheets scalePower originOrder balance point root pointNonzero
  rw [equation, Purelib.Data.Gaussian.Basic.sub_self, Purelib.Data.Gaussian.Basic.mul_zero] at residual
  exact Purelib.Data.Gaussian.Basic.gaussian_eq_of_sub_eq_zero residual

end Purelib.Curves.Superelliptic.Charts.PowerScaling
