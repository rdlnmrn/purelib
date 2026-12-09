module

import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Curves.Superelliptic.Basic

public import Purelib.Curves.Superelliptic.Ramification
public import Purelib.Curves.Superelliptic.Charts.PowerScaling
public import Purelib.RootIsolation.Progressive.Power.Frame.Basic
public import Purelib.Polynomial.Dense.Gaussian.Substitution.Power
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Power
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Gaussian.Reciprocal
import Purelib.Algebra.Semiring.Normalization
import Purelib.Tactic.Ring

open Purelib.Polynomial.Dense.Gaussian

/-!
# Power-coordinate equations at infinity

The coordinate `x = (t^basePower)⁻¹` and scaling `v = t^rootPower * y`
give a finite equation when `basePower * degree f = sheets * rootPower`.
Both powers remain parameters: coprime inputs use the full sheet count and
degree, while divided powers can describe non-coprime inputs. The equation
transport does not assert that a surface attachment has already been sewn.
-/

public section

namespace Purelib.Curves.Superelliptic

open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Algebra
open Charts
open Purelib.RootIsolation

/-- Substitute the base-coordinate power into the original reversed polynomial.

The same normalized coefficient table supplies the infinity equation. Its
origin value is the original leading coefficient for every positive base power. -/
@[expose] def Curve.infinityPolynomial {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (basePower : Nat) :
    Basic.CanonicalCoefficients.CoefficientPolynomial :=
  Gaussian.Substitution.Power.substitute (Gaussian.Reciprocal.reversed curve.polynomial) basePower

/-- The finite infinity equation evaluates at the displayed base-coordinate power. -/
theorem Curve.infinityPolynomial_eval {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (basePower : Nat) (point : Canonical) :
    (curve.infinityPolynomial basePower).eval point =
      (Gaussian.Reciprocal.reversed curve.polynomial).eval (point ^ basePower) :=
  Gaussian.Substitution.Power.eval_substitute _ _ _

/-- The infinity polynomial retains the nonzero original leading coefficient at its origin. -/
theorem Curve.infinityPolynomial_origin {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (basePower : Nat) (basePositive : 0 < basePower) :
    (curve.infinityPolynomial basePower).eval 0 = curve.polynomial.leadingCoeff := by
  rw [curve.infinityPolynomial_eval, zero_pow (Nat.ne_of_gt basePositive), Gaussian.Reciprocal.reversed_origin]

/-- The infinity equation has a nonzero radicand at the origin for every positive base power. -/
theorem Curve.infinityPolynomial_origin_ne_zero {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (basePower : Nat) (basePositive : 0 < basePower) :
    (curve.infinityPolynomial basePower).eval 0 ≠ 0 := by
  rw [curve.infinityPolynomial_origin basePower basePositive]
  exact Basic.DensePolynomial.leadingCoeff_ne_zero curve.nonzero

/-- The infinity polynomial clears the original affine equation's coordinate denominator. -/
theorem Curve.infinityPolynomial_identity {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (basePower : Nat) (point : Canonical) (pointNonzero : point ≠ 0) :
    (curve.infinityPolynomial basePower).eval point =
      point ^ (basePower * curve.polynomial.natDegree) * curve.polynomial.eval (point ^ basePower)⁻¹ := by
  rw [curve.infinityPolynomial_eval,
    Gaussian.Reciprocal.reversed_identity curve.polynomial (point ^ basePower)
      (Purelib.Data.Gaussian.Power.pow_ne_zero_direct point pointNonzero basePower), ← pow_mul]

/-- Balanced infinity powers transport the complete residual of the original sheet candidate.

The retained balance applies equally to coprime full powers and to smaller
ramification powers. Inexact candidates retain their actual equation residual. -/
theorem Curve.infinity_residual {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (basePower rootPower : Nat)
    (balance : basePower * curve.polynomial.natDegree = sheets * rootPower)
    (point root : Canonical) (pointNonzero : point ≠ 0) :
    PowerScaling.rootCoordinate rootPower point root ^ sheets - (curve.infinityPolynomial basePower).eval point =
      point ^ (sheets * rootPower) * (root ^ sheets - curve.polynomial.eval (point ^ basePower)⁻¹) := by
  rw [PowerScaling.rootCoordinate, Semiring.Normalization.product_pow, ← pow_mul,
    Nat.mul_comm rootPower sheets, curve.infinityPolynomial_identity basePower point pointNonzero, balance]
  ring1

/-- An exact original sheet candidate satisfies the balanced infinity equation. -/
theorem Curve.infinity_equation {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (basePower rootPower : Nat)
    (balance : basePower * curve.polynomial.natDegree = sheets * rootPower)
    (point root : Canonical) (pointNonzero : point ≠ 0)
    (equation : root ^ sheets = curve.polynomial.eval (point ^ basePower)⁻¹) :
    PowerScaling.rootCoordinate rootPower point root ^ sheets = (curve.infinityPolynomial basePower).eval point := by
  have residual := curve.infinity_residual basePower rootPower balance point root pointNonzero
  rw [equation, Purelib.Data.Gaussian.Basic.sub_self, Purelib.Data.Gaussian.Basic.mul_zero] at residual
  exact Purelib.Data.Gaussian.Basic.gaussian_eq_of_sub_eq_zero residual

/-- The computed ramification powers transport the original sheet equation without supplied balancing data. -/
theorem Curve.infinity_equation_auto {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (point root : Canonical) (pointNonzero : point ≠ 0)
    (equation : root ^ sheets = curve.polynomial.eval (point ^ curve.infinityBasePower)⁻¹) :
    PowerScaling.rootCoordinate curve.infinityRootPower point root ^ sheets =
      (curve.infinityPolynomial curve.infinityBasePower).eval point :=
  curve.infinity_equation curve.infinityBasePower curve.infinityRootPower curve.infinity_power_balance
    point root pointNonzero equation

/-- The computed inverse root scaling clears the actual balanced infinity polynomial at every nonzero parameter. -/
theorem Curve.infinity_affine_scalar {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (point : Canonical) (pointNonzero : point ≠ 0) :
    ((point ^ curve.infinityRootPower)⁻¹) ^ sheets *
        (curve.infinityPolynomial curve.infinityBasePower).eval point =
      curve.polynomial.eval (point ^ curve.infinityBasePower)⁻¹ := by
  have balance : point ^ (curve.infinityBasePower * curve.polynomial.natDegree) =
      (point ^ curve.infinityRootPower) ^ sheets := by
    rw [curve.infinity_power_balance, ← pow_mul, Nat.mul_comm sheets curve.infinityRootPower]
  rw [curve.infinityPolynomial_identity curve.infinityBasePower point pointNonzero, balance, ← mul_assoc,
    ← Semiring.Normalization.product_pow, Field.inv_eq,
    Field.inv_mul _ (Purelib.Data.Gaussian.Power.pow_ne_zero_direct point pointNonzero curve.infinityRootPower),
    one_pow, Basic.one_mul]

/-- Construct the complete unit-root owner frame at the infinity origin.

The original leading coefficient is used directly, avoiding reevaluation of
the substituted polynomial. The infinity origin law identifies that cached
radicand with the actual coordinate equation. -/
@[expose] def Curve.infinityFrame {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] :
    Progressive.Chamber.Frame.ChamberFrame :=
  Progressive.Power.Frame.Basic.chamberFrame
    (Basic.DensePolynomial.leadingCoeff_ne_zero curve.nonzero) curve.rootDegree curve.sheetsAtLeastTwo

/-- The infinity unit frame retains the original number of sheets. -/
theorem Curve.infinityFrame_degree {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] : curve.infinityFrame.degree = sheets :=
  Progressive.Power.Frame.Basic.chamberFrame_degree
    (Basic.DensePolynomial.leadingCoeff_ne_zero curve.nonzero) curve.rootDegree curve.sheetsAtLeastTwo

/-- The retained infinity unit owners belong to the actual coordinate equation at the origin. -/
theorem Curve.infinityFrame_polynomial {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] :
    curve.infinityFrame.polynomial =
      Purelib.Polynomial.Power.Gaussian.rootPolynomial
        ((curve.infinityPolynomial curve.infinityBasePower).eval 0) curve.rootDegree := by
  rw [curve.infinityPolynomial_origin curve.infinityBasePower curve.infinityBasePower_pos]
  exact Progressive.Power.Frame.Basic.chamberFrame_polynomial
    (Basic.DensePolynomial.leadingCoeff_ne_zero curve.nonzero) curve.rootDegree curve.sheetsAtLeastTwo

end Purelib.Curves.Superelliptic
