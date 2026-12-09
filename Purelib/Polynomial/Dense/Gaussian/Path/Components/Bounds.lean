module

public import Purelib.Polynomial.Dense.Gaussian.Path.Components
public import Purelib.Polynomial.Dense.Gaussian.Power.Coordinate
public import Purelib.Polynomial.Dense.Gaussian.Constants
import Purelib.Polynomial.Dense.Gaussian.Components.Bounds
import Purelib.Polynomial.Dense.Gaussian.Substitution.Affine.Bounds
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Multiplication
import Purelib.Tactic.QuotientFreeOmega

/-!
# Degree counts of original affine-path coordinate tables

The original shared affine Horner table bounds both actual coordinate
projections. Positive coordinate powers and their retained constant
multiples inherit those same finite coefficient-count bounds.
-/

public section

namespace Purelib.Polynomial.Dense.Gaussian.Path.Components

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Power.Coordinate
  (coordinatePositivePower coordinatePositivePower_isZero_false coordinatePositivePower_natDegree)
open Purelib.Polynomial.Dense.Gaussian.Constants (gaussianConstant)

/-- The actual real path-coordinate count does not exceed the original Gaussian polynomial count. -/
theorem pathReal_degreeCount_le (polynomial : CoefficientPolynomial) (origin direction : Canonical) :
    (pathReal polynomial origin direction).degreeCount ≤ polynomial.degreeCount :=
  (Gaussian.Components.realPart_degreeCount_le (Substitution.Affine.composeLine polynomial origin direction)).trans
    (Substitution.Affine.composeLine_coeffs_length_le polynomial origin direction)

/-- The actual imaginary path-coordinate count has the same original source count bound. -/
theorem pathImag_degreeCount_le (polynomial : CoefficientPolynomial) (origin direction : Canonical) :
    (pathImag polynomial origin direction).degreeCount ≤ polynomial.degreeCount :=
  (Gaussian.Components.imagPart_degreeCount_le (Substitution.Affine.composeLine polynomial origin direction)).trans
    (Substitution.Affine.composeLine_coeffs_length_le polynomial origin direction)

/-- Both retained fields of the same shared path-coordinate producer obey the original count bound. -/
theorem coordinates_degreeCount_le (polynomial : CoefficientPolynomial) (origin direction : Canonical) :
    (pathParts polynomial origin direction).1.degreeCount ≤ polynomial.degreeCount ∧
      (pathParts polynomial origin direction).2.degreeCount ≤ polynomial.degreeCount :=
  ⟨(congrArg DensePolynomial.degreeCount
      (congrArg Prod.fst (pathParts_eq polynomial origin direction))).trans_le
      (pathReal_degreeCount_le polynomial origin direction),
    (congrArg DensePolynomial.degreeCount
      (congrArg Prod.snd (pathParts_eq polynomial origin direction))).trans_le
      (pathImag_degreeCount_le polynomial origin direction)⟩

/-- The original positive-power affine program has at most exponent plus two coefficients in either coordinate.

Index zero is the original coordinate polynomial. Its nonzero degree law
and the original positive-power recurrence give the same bound without
resampling the chord or replacing the displayed polynomial.
-/
theorem coordinatePositivePower_counts (exponent : Nat) (origin direction : Canonical) :
    (pathReal (coordinatePositivePower exponent) origin direction).degreeCount ≤ exponent + 2 ∧
      (pathImag (coordinatePositivePower exponent) origin direction).degreeCount ≤ exponent + 2 := by
  have count := DensePolynomial.natDegree_add_one_eq_degreeCount
    (coordinatePositivePower_isZero_false exponent)
  rewrite [coordinatePositivePower_natDegree] at count
  exact ⟨(pathReal_degreeCount_le _ origin direction).trans_eq count.symm,
    (pathImag_degreeCount_le _ origin direction).trans_eq count.symm⟩

/-- The actual constant-times-positive-power polynomial retains that same coordinate-count envelope.

The original product count and constant count include zero coefficients.
The input remains exactly the displayed Gaussian product; no equivalent
replacement polynomial is introduced, including for the factor one plus i.
-/
theorem constant_mul_coordinatePositivePower_counts (factor : Canonical) (exponent : Nat)
    (origin direction : Canonical) :
    (pathReal (gaussianConstant factor * coordinatePositivePower exponent) origin direction).degreeCount ≤
        exponent + 2 ∧
      (pathImag (gaussianConstant factor * coordinatePositivePower exponent) origin direction).degreeCount ≤
        exponent + 2 := by
  have powerCount := DensePolynomial.natDegree_add_one_eq_degreeCount
    (coordinatePositivePower_isZero_false exponent)
  rewrite [coordinatePositivePower_natDegree] at powerCount
  have constantCount : (gaussianConstant factor).degreeCount ≤ 1 :=
    DensePolynomial.degreeCount_constant_le_one factor
  have productCount := DensePolynomial.degreeCount_mul_le (gaussianConstant factor) (coordinatePositivePower exponent)
  have total : (gaussianConstant factor * coordinatePositivePower exponent).degreeCount ≤ exponent + 2 := by omega0
  exact ⟨(pathReal_degreeCount_le _ origin direction).trans total,
    (pathImag_degreeCount_le _ origin direction).trans total⟩

end Purelib.Polynomial.Dense.Gaussian.Path.Components

end
