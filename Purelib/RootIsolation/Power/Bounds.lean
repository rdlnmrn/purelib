module

import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.List.Fold
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Polynomial.Dense.Basic
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor
import Purelib.Polynomial.Dense.Gaussian.Bounds.Horner
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius
public import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Polynomial.Dense.Gaussian.Bounds.Taylor
import Purelib.Polynomial.Dense.Gaussian.Coefficients.Tail
import Purelib.Polynomial.Dense.Gaussian.Evaluation.Norm.Weighted
import Purelib.Polynomial.Dense.Gaussian.Majorant

public import Purelib.Polynomial.Power.Gaussian
import Mathlib.Algebra.Ring.Defs
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Bounds.Horner
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Tactic.Ring

import Purelib.Data.List.Reverse
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Polynomial.Dense.Gaussian.Bounds

/-! Coefficient-computed bounds for the original positive-degree power family. -/

namespace Purelib.RootIsolation.Power.Bounds

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Data.Gaussian

/-- For the sparse power polynomial the global-square coefficient weight is
exactly `d N(w)`.

In particular, parameters with equal squared norm use the
same computed ambient box; no completed circle or compactness argument is
needed to identify their finite isolations' supports. -/
public theorem denseLowerCoefficientWeight_polynomial
    (parameter : Basic.Canonical) (degree : Data.Nat.Positive.RootDegree) :
    RootRadius.denseLowerCoefficientWeight
        (Power.Gaussian.rootPolynomial parameter degree) =
      (degree.value : Fraction.Rational) * Norm.Basic.normSq parameter := by
  rw [RootRadius.denseLowerCoefficientWeight,
    Power.Gaussian.rootPolynomial_degree, Dense.Gaussian.Coefficients.Tail.lowerCoefficients,
    Power.Gaussian.rootPolynomial_normalized]
  have reverseLast : ([-parameter] : List Basic.Canonical).reverse = [-parameter] := rfl
  simp only [Power.Gaussian.rootPolynomial, Power.Gaussian.rootPolynomial, List.tail_cons,
    Data.List.Reverse.reverse_append, Data.List.Reverse.reverse_replicate, reverseLast]
  rw [Dense.Gaussian.Evaluation.Norm.Weighted.weightedNormSum_append]
  simp only [Dense.Gaussian.Evaluation.Norm.Weighted.weightedNormSum, Norm.Basic.normSq_neg, pow_zero,
    List.length_singleton, Nat.zero_add, Dense.Gaussian.Majorant.weightedNormSum_replicate_zero]
  ring1

/-- The displayed positive-degree power polynomial is monic.

Its original normalized coefficient list begins with one. The retained
positive degree ensures this same leading coefficient is present. -/
public theorem leadingCoeff_polynomial
    (parameter : Basic.Canonical) (degree : Data.Nat.Positive.RootDegree) :
    (Power.Gaussian.rootPolynomial parameter degree).leadingCoeff = 1 := by
  rw [Dense.Basic.DensePolynomial.leadingCoeff,
    Power.Gaussian.rootPolynomial_normalized]
  rfl

/-- The computed large-square radius of a power polynomial is its degree times radicand quadrance plus one.

The original coefficient scan and monic leading coefficient give this
identity for every displayed radicand. Their nonnegative quotient already
pays the radius construction's lower floor one.
-/
public theorem denseLargeSquareRadius_polynomial
    (parameter : Gaussian.Basic.Canonical) (degree : Data.Nat.Positive.RootDegree) :
    Dense.Gaussian.Bounds.RootRadius.denseLargeSquareRadius (Power.Gaussian.rootPolynomial parameter degree) =
      (degree.value : Fraction.Rational) * Data.Gaussian.Norm.Basic.normSq parameter + 1 := by
  unfold Dense.Gaussian.Bounds.RootRadius.denseLargeSquareRadius
  rw [denseLowerCoefficientWeight_polynomial, leadingCoeff_polynomial, Gaussian.Norm.Basic.normSq_one,
    Fraction.Field.div_eq_mul_inv_direct, show (1 : Fraction.Rational)⁻¹ = 1 by decide,
    Fraction.Field.mul_one_direct]
  have nonnegative := Fraction.Order.Arithmetic.mul_nonneg_direct
    (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le degree.value))
    (Gaussian.Norm.Basic.normSq_nonneg parameter)
  exact Fraction.Order.Basic.max_eq_right (by
    calc
      (1 : Fraction.Rational) = 0 + 1 := (Fraction.Field.zero_add _).symm
      _ ≤ (degree.value : Fraction.Rational) * Data.Gaussian.Norm.Basic.normSq parameter + 1 :=
        Fraction.Order.Arithmetic.add_le_add_right_direct nonnegative _)

/-- A retained radicand-quadrance ceiling bounds the actual coefficient-computed root ambient radius.

The same degree cast multiplies the supplied scalar ceiling. This gives a
common finite radius for all radicands satisfying the original bound.
-/
public theorem denseLargeSquareRadius_le_of_parameter_bound
    {parameter : Gaussian.Basic.Canonical} {upper : Fraction.Rational}
    (bound : Data.Gaussian.Norm.Basic.normSq parameter ≤ upper) (degree : Data.Nat.Positive.RootDegree) :
    Dense.Gaussian.Bounds.RootRadius.denseLargeSquareRadius (Power.Gaussian.rootPolynomial parameter degree) ≤
      (degree.value : Fraction.Rational) * upper + 1 := by
  rewrite [denseLargeSquareRadius_polynomial]
  exact Fraction.Order.Arithmetic.add_le_add_right_direct
    (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct bound
      (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le degree.value))) _

/-- Power polynomials with the same degree have identical computed Lipschitz bounds on the same box.

The final coefficient is the radicand. It affects the final value bound,
while the slope projection depends only on the preceding retained Horner
state. No equality of radicand quadrances is required on a fixed ambient.
-/
public theorem denseLipschitzBound_polynomial_eq
    (source target : Gaussian.Basic.Canonical) (degree : Data.Nat.Positive.RootDegree)
    (ambient : Geometry.Rational.Box) :
    Bounds.Box.denseLipschitzBound (Power.Gaussian.rootPolynomial source degree) ambient =
      Bounds.Box.denseLipschitzBound (Power.Gaussian.rootPolynomial target degree) ambient := by
  unfold Bounds.Box.denseLipschitzBound
    Bounds.Box.denseEvalNormLipschitzBound Bounds.Box.denseHornerNormBounds
  simp only [-eq_self, -iff_self, Power.Gaussian.rootPolynomial, List.foldl_cons,
    Data.List.Fold.foldl_append, List.foldl_nil, Dense.Gaussian.Bounds.Horner.step]
  rfl

/-- Power polynomials with the same degree have identical computed Taylor-remainder bounds on the same box.

The final radicand coefficient changes only the final value component of
its original Horner jet. The retained remainder projection therefore
provides one common second-order budget throughout that fixed ambient.
-/
public theorem denseTaylorRemainderBound_polynomial_eq
    (source target : Gaussian.Basic.Canonical) (degree : Data.Nat.Positive.RootDegree)
    (ambient : Geometry.Rational.Box) :
    Bounds.Box.Taylor.denseTaylorRemainderBound (Power.Gaussian.rootPolynomial source degree) ambient =
      Bounds.Box.Taylor.denseTaylorRemainderBound
        (Power.Gaussian.rootPolynomial target degree) ambient := by
  unfold Bounds.Box.Taylor.denseTaylorRemainderBound
    Bounds.Box.Taylor.denseEvalTaylorRemainderBound
    Bounds.Box.Taylor.denseHornerTaylorNormBounds
  simp only [-eq_self, -iff_self, Power.Gaussian.rootPolynomial, List.foldl_cons,
    Data.List.Fold.foldl_append, List.foldl_nil, Dense.Gaussian.Bounds.Taylor.HornerTaylorNormBounds.step]
  rfl

/-- On the unit parameter circuit the computed global square has exact
radius `d+1`.

The coefficient weight and monic leading coefficient determine the same
retained radius from the supplied unit quadrance and positive degree. -/
public theorem denseLargeSquareRadius_polynomial_of_unit
    {parameter : Basic.Canonical} (parameterUnit : Norm.Basic.normSq parameter = 1)
    (degree : Data.Nat.Positive.RootDegree) :
    RootRadius.denseLargeSquareRadius (Power.Gaussian.rootPolynomial parameter
      degree)
      =
      (degree.value : Fraction.Rational) + 1 := by
  rw [denseLargeSquareRadius_polynomial, parameterUnit, Fraction.Field.mul_one_direct]

/-- Equal-norm parameters in the power family have the same coefficient-computed global square.

Their original coefficient weights and leading coefficients agree at the
same positive degree, so the retained boxes have equal defining radii. -/
public theorem largeSquareBox_polynomial_eq_of_normSq_eq
    {source target : Basic.Canonical} (equalNorm : Norm.Basic.normSq source =
      Norm.Basic.normSq target)
    (degree : Data.Nat.Positive.RootDegree) :
    RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial source degree)
      =
      RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target
        degree) :=
        by
  unfold RootRadius.Box.largeSquareBox
  congr 1
  unfold RootRadius.denseLargeSquareRadius
  rw [denseLowerCoefficientWeight_polynomial,
    denseLowerCoefficientWeight_polynomial, leadingCoeff_polynomial,
    leadingCoeff_polynomial, Norm.Basic.normSq_one, equalNorm]

/-- The first-order Horner majorant has the same equal-quadrance invariance.

Equal radicand quadrances identify the original computed ambient boxes.
The common fixed-box slope identity then supplies the same retained budget. -/
public theorem denseLipschitzBound_polynomial_eq_of_normSq_eq
    {source target : Basic.Canonical} (equalNorm : Norm.Basic.normSq source =
      Norm.Basic.normSq target)
    (degree : Data.Nat.Positive.RootDegree) :
    Box.denseLipschitzBound
        (Power.Gaussian.rootPolynomial source degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial source
          degree))
          =
      Box.denseLipschitzBound
        (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target
          degree))
          := by
  rw [← largeSquareBox_polynomial_eq_of_normSq_eq equalNorm degree]
  exact denseLipschitzBound_polynomial_eq source target degree _

/-- The coefficient-scanned Taylor budget is likewise identical for
equal-quadrance parameters.

Equal radicand quadrances identify the original computed ambient boxes.
The common fixed-box remainder identity then supplies the same retained budget. -/
public theorem denseTaylorRemainderBound_polynomial_eq_of_normSq_eq
    {source target : Basic.Canonical} (equalNorm : Norm.Basic.normSq source =
      Norm.Basic.normSq target)
    (degree : Data.Nat.Positive.RootDegree) :
    Box.Taylor.denseTaylorRemainderBound
        (Power.Gaussian.rootPolynomial source degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial source
          degree))
          =
      Box.Taylor.denseTaylorRemainderBound
        (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target
          degree))
          := by
  rw [← largeSquareBox_polynomial_eq_of_normSq_eq equalNorm degree]
  exact denseTaylorRemainderBound_polynomial_eq source target degree _

end Purelib.RootIsolation.Power.Bounds
