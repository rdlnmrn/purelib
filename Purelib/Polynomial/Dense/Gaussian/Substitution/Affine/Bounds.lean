module

public import Purelib.Polynomial.Dense.Gaussian.Substitution.Affine
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Data.Nat.Order
import Purelib.Tactic.QuotientFreeOmega

/-!
# Coefficient counts of the original affine Horner substitution

Each retained Horner step increases coefficient length by at most one.
The original normalization readback bounds the same executable substitution
by the source polynomial's normalized coefficient count.
-/

public section

namespace Purelib.Polynomial.Dense.Gaussian.Substitution.Affine

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Nat
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

/-- Multiplication by the original affine line adds at most one retained coefficient slot. -/
theorem mulLine_coeffs_length_le (origin direction : Canonical) (polynomial : CoefficientPolynomial) :
    (mulLine origin direction polynomial).coeffs.length ≤ polynomial.degreeCount + 1 := by
  have originBound := DensePolynomial.coeffs_length_scale_le origin polynomial
  have directionBound := DensePolynomial.coeffs_length_scale_le direction polynomial
  have shifted := DensePolynomial.coeffs_length_shift_le (DensePolynomial.scale direction polynomial)
  have scaledCount := DensePolynomial.degreeCount_le_coeffs_length (DensePolynomial.scale direction polynomial)
  have shiftedBound : (DensePolynomial.shift 1 (DensePolynomial.scale direction polynomial)).coeffs.length ≤
      polynomial.degreeCount + 1 :=
    shifted.trans (Nat.add_le_add_right (scaledCount.trans directionBound) 1)
  exact (DensePolynomial.coeffs_length_add_le _ _).trans
    (Order.max_le (originBound.trans (Nat.le_succ _)) shiftedBound)

/-- The actual affine Horner tail adds at most one slot for each retained source coefficient. -/
private theorem fold_length_le (origin direction : Canonical) (coefficients : List Canonical)
    (accumulator : CoefficientPolynomial) :
    (coefficients.foldl (fun value coefficient =>
      mulLine origin direction value + DensePolynomial.constant coefficient) accumulator).coeffs.length ≤
        accumulator.coeffs.length + coefficients.length := by
  induction coefficients generalizing accumulator with
  | nil =>
      change accumulator.coeffs.length ≤ accumulator.coeffs.length + 0
      rewrite [Nat.add_zero]
      exact Nat.le_refl _
  | cons coefficient remaining inductionHypothesis =>
      have lineBound := (mulLine_coeffs_length_le origin direction accumulator).trans
        (Nat.add_le_add_right (DensePolynomial.degreeCount_le_coeffs_length accumulator) 1)
      have constantBound : (DensePolynomial.constant coefficient).coeffs.length ≤ accumulator.coeffs.length + 1 :=
        Nat.succ_le_succ (Nat.zero_le _)
      have stepBound := (DensePolynomial.coeffs_length_add_le
        (mulLine origin direction accumulator) (DensePolynomial.constant coefficient)).trans
          (Order.max_le lineBound constantBound)
      have tail := inductionHypothesis
        (mulLine origin direction accumulator + DensePolynomial.constant coefficient)
      change (remaining.foldl (fun value coefficient =>
        mulLine origin direction value + DensePolynomial.constant coefficient)
          (mulLine origin direction accumulator + DensePolynomial.constant coefficient)).coeffs.length ≤
            accumulator.coeffs.length + (remaining.length + 1)
      exact (tail.trans (Nat.add_le_add_right stepBound remaining.length)).trans_eq (by omega0)

/-- The original affine substitution has at most the source's normalized coefficient count.

The original zero-start Horner fold is bounded on the normalized source.
Its existing normalization equality identifies that same output with the
actual original substitution, preserving both endpoint and direction values.
-/
theorem composeLine_coeffs_length_le (polynomial : CoefficientPolynomial) (origin direction : Canonical) :
    (composeLine polynomial origin direction).coeffs.length ≤ polynomial.degreeCount := by
  have normalized := fold_length_le origin direction polynomial.normalize.coeffs 0
  change (composeLine polynomial.normalize origin direction).coeffs.length ≤
    0 + polynomial.degreeCount at normalized
  rewrite [Nat.zero_add] at normalized
  exact Eq.mp (congrArg (fun value : CoefficientPolynomial => value.coeffs.length ≤ polynomial.degreeCount)
    (composeLine_normalize polynomial origin direction)) normalized

end Purelib.Polynomial.Dense.Gaussian.Substitution.Affine

end
