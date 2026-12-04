module

public import Purelib.Curves.Hyperelliptic.Basic
public import Purelib.Curves.Hyperelliptic.Differentials.OddPower.Derivative
public import Purelib.Polynomial.Dense.Bivariate.Derivative
public import Purelib.Approximation.Gaussian.Name.Apart
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Data.Gaussian.Field

/-! # Parameter derivatives of original odd-power differential families

Specialize the two original parameter derivative tables on the same
original fibre. For each fixed spatial coordinate, the result recovers
the existing exact odd-power derivative of the original parameter section.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Differentials.OddPower.Derivative.Parameter

open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Basic (OddPowerDifferential)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic.DensePolynomial
open Purelib.Polynomial.Dense.Bivariate
open Purelib.Polynomial.Dense.Bivariate.Basic (GaussianBivariate)

variable {genus : Nat} (family : GaussianBivariate) (parameter : Canonical)

/-- The actual original fibre with its original coefficient specialization. -/
abbrev Fibre := {curve : HyperellipticCurve genus // curve.polynomial = Specialization.atInner parameter family}

variable (fibre : Fibre (genus := genus) family parameter)

/-- Compute the original parameter derivative on the retained fibre.

The numerator and radicand parameter derivatives are formed before
specialization. The resulting odd-power expression increases the
denominator pair count by one and clears the constant factor two.
-/
@[expose] def differential (numerator : GaussianBivariate) (pairs : Nat) (scale : Canonical) :
    OddPowerDifferential fibre.val.polynomial :=
  let numeratorAt := Specialization.atInner parameter numerator
  let numeratorDerivative := Specialization.atInner parameter (Bivariate.Derivative.inner numerator)
  let radicandDerivative := Specialization.atInner parameter (Bivariate.Derivative.inner family)
  let cleared := (numeratorDerivative * fibre.val.polynomial).scale 2 -
    (numeratorAt * radicandDerivative).scale (oddCoefficient pairs)
  OddPowerDifferential.ofCoefficients fibre.val.polynomial cleared (pairs + 1) (scale / 2)

/-- The constructed parameter derivative increases the original pair count by one. -/
theorem differential_pairs (numerator : GaussianBivariate) (pairs : Nat) (scale : Canonical) :
    (differential family parameter fibre numerator pairs scale).denominatorPairs = pairs + 1 := rfl

/-- The original parameter section of an odd-power family at one fixed spatial point.

The radicand and numerator are the retained finite polynomials in the
original family parameter. The standard derivative constructor acts on
these exact two sectional tables.
-/
@[expose] def sectionDerivative (numerator : GaussianBivariate) (pairs : Nat) (scale point : Canonical) :
    Specification (Specialization.atOuter point family)
      (OddPowerDifferential.ofCoefficients (Specialization.atOuter point family)
        (Specialization.atOuter point numerator) pairs scale) :=
  Specification.build _ _

/-- The constructed differential and the derivative of the original parameter section have equal cleared numerators.

The sectional specification acts on the same original numerator and
radicand with the displayed pair count and scale. The readback uses only
polynomial identities, including at points where a denominator may vanish.
-/
theorem differential_section (numerator : GaussianBivariate) (pairs : Nat) (scale point : Canonical) :
    (differential family parameter fibre numerator pairs scale).numerator.eval point =
      (sectionDerivative family numerator pairs scale point).differential.numerator.eval parameter := by
  let fixed := sectionDerivative family numerator pairs scale point
  change _ = fixed.differential.numerator.eval parameter
  rewrite [fixed.differential_eq]
  change ((Specialization.atInner parameter (Bivariate.Derivative.inner numerator) *
    fibre.val.polynomial).scale 2 -
    (Specialization.atInner parameter numerator *
      Specialization.atInner parameter (Bivariate.Derivative.inner family)).scale (oddCoefficient pairs)).eval point =
    fixed.numerator.eval parameter
  rewrite [fixed.numerator_eq, fixed.numeratorDerivative_eq, fixed.polynomialDerivative_eq]
  change _ = (((Dense.Derivative.derivative (Specialization.atOuter point numerator)) *
    Specialization.atOuter point family).scale 2 -
      (Specialization.atOuter point numerator *
        Dense.Derivative.derivative (Specialization.atOuter point family)).scale (oddCoefficient pairs)).eval parameter
  simp only [eval_sub, eval_scale, eval_mul, fibre.property,
    Specialization.eval_atInner, Specialization.eval_atOuter, Bivariate.Derivative.eval_inner,
    -eq_self, -iff_self]
  rfl

/-- The exact parameter derivative computes the sectional derivative's value on the same apart sheet.

The original scalar, evaluated numerator and reciprocal exponent agree
exactly. Both sides evaluate on the supplied sheet with its original
apartness evidence.
-/
theorem value_section (numerator : GaussianBivariate) (pairs : Nat) (scale point : Canonical)
    (sheet : CoherentNamed) (apart : Named.Apart sheet.name) :
    (differential family parameter fibre numerator pairs scale).value point sheet apart =
      (sectionDerivative family numerator pairs scale point).differential.value parameter sheet apart := by
  let moved := differential family parameter fibre numerator pairs scale
  let fixed := sectionDerivative family numerator pairs scale point
  have sameScale : moved.scale = fixed.differential.scale := by
    rewrite [fixed.differential_eq]
    rfl
  have sameExponent : moved.denominatorExponent = fixed.differential.denominatorExponent := by
    rewrite [fixed.differential_eq]
    rfl
  have sameNumerator : moved.numerator.eval point = fixed.differential.numerator.eval parameter :=
    differential_section family parameter fibre numerator pairs scale point
  change moved.value point sheet apart = fixed.differential.value parameter sheet apart
  unfold OddPowerDifferential.value
  rewrite [sameScale, sameNumerator, sameExponent]
  rfl

end Purelib.Curves.Hyperelliptic.Differentials.OddPower.Derivative.Parameter

end
