module

public import Purelib.Polynomial.Dense.Gaussian.Components
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Data.List.Map

/-!
# Coefficient-count bounds of original Gaussian coordinate projections

Both coordinate tables are the original coefficientwise maps. Their
normalization can only remove entries from those same retained lists.
-/

public section

namespace Purelib.Polynomial.Dense.Gaussian.Components

open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

/-- The real-coordinate count is bounded by the original Gaussian coefficient-list length. -/
theorem realPart_degreeCount_le (polynomial : CoefficientPolynomial) :
    (realPart polynomial).degreeCount ≤ polynomial.coeffs.length :=
  (DensePolynomial.degreeCount_le_coeffs_length (realPart polynomial)).trans_eq
    (Map.length_map (fun value : Canonical => value.re) polynomial.coeffs)

/-- The imaginary-coordinate count is bounded by that same original Gaussian coefficient-list length. -/
theorem imagPart_degreeCount_le (polynomial : CoefficientPolynomial) :
    (imagPart polynomial).degreeCount ≤ polynomial.coeffs.length :=
  (DensePolynomial.degreeCount_le_coeffs_length (imagPart polynomial)).trans_eq
    (Map.length_map (fun value : Canonical => value.im) polynomial.coeffs)

end Purelib.Polynomial.Dense.Gaussian.Components

end
