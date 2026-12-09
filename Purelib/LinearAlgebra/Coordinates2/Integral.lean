module

public import Purelib.LinearAlgebra.Coordinates2.Matrix
public import Purelib.LinearAlgebra.Matrix.Multiplication
public import Purelib.Data.Gaussian.Cast
import Purelib.LinearAlgebra.Matrix.Integral.Gaussian
import Purelib.Algebra.FiniteSum.Gaussian
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Tactic.Ring

/-! Conversion of integral period actions to Gaussian numerator–denominator coordinates. -/

namespace Purelib.LinearAlgebra.Coordinates2.Matrix

open Purelib.Data.Gaussian.Cast (integralGaussian)
open Purelib.Data.Rat.Fraction
open Purelib.LinearAlgebra.Matrix.Basic (IntegralMatrix)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.Algebra.FiniteSum

/-- Embed an integral period matrix in homogeneous numerator–denominator order.

The integral vector lists denominator first. Exchanging both the row order and the column order sends its second
output to the projective numerator and its first output to the projective denominator. -/
@[expose] public def ofIntegralMatrix (m : IntegralMatrix) : GaussianMatrix :=
  ⟨integralGaussian (m 1 1), integralGaussian (m 1 0), integralGaussian (m 0 1), integralGaussian (m 0 0)⟩

private theorem product_entry (l r : IntegralMatrix) (i j : Fin 2) :
    integralGaussian (SquareMatrix.Multiplication.mul l r i j) =
      integralGaussian (l i 1) * integralGaussian (r 1 j) + integralGaussian (l i 0) * integralGaussian (r 0 j) := by
  rw [SquareMatrix.Multiplication.mul_apply,
    ← SquareMatrix.Integral.Gaussian.integralGaussian_sumFin_two,
    Gaussian.sumFin_two_gaussian]
  exact add_comm _ _

/-- Changing coordinate order preserves the full integral matrix product. -/
public theorem ofIntegralMatrix_mul (l r : IntegralMatrix) :
    ofIntegralMatrix (SquareMatrix.Multiplication.mul l r) = mul (ofIntegralMatrix l) (ofIntegralMatrix r) := by
  apply Coordinates2.Matrix.ext
  · exact product_entry l r 1 1
  · exact product_entry l r 1 0
  · exact product_entry l r 0 1
  · exact product_entry l r 0 0

/-- The empty period action embeds as the Gaussian identity. -/
public theorem ofIntegralMatrix_identity :
    ofIntegralMatrix SquareMatrix.Multiplication.identity = (identity : GaussianMatrix) := by
  decide +kernel

/-- The embedded determinant equals the exact Gaussian cast of the integer determinant. -/
public theorem ofIntegralMatrix_determinant (m : IntegralMatrix) :
    BoundaryAdjugate.determinant (ofIntegralMatrix m) =
      integralGaussian (m 0 0 * m 1 1 - m 0 1 * m 1 0) := by
  apply Purelib.Data.Gaussian.Basic.ext
  · change ((m 1 1 : Rational) * (m 0 0 : Rational) - 0 * 0) -
        ((m 1 0 : Rational) * (m 0 1 : Rational) - 0 * 0) =
      ((m 0 0 * m 1 1 - m 0 1 * m 1 0 : Int) : Rational)
    have hSub : ((m 0 0 * m 1 1 - m 0 1 * m 1 0 : Int) : Rational) + ((m 0 1 * m 1 0 : Int) : Rational) =
        ((m 0 0 * m 1 1 : Int) : Rational) := by
      rw [← Cast.intCast_add_direct, Int.sub_add_cancel]
    rw [Cast.intCast_mul_direct, Cast.intCast_mul_direct] at hSub
    calc
      ((m 1 1 : Rational) * (m 0 0 : Rational) - 0 * 0) - ((m 1 0 : Rational) * (m 0 1 : Rational) - 0 * 0) =
          (m 0 0 : Rational) * (m 1 1 : Rational) - (m 0 1 : Rational) * (m 1 0 : Rational) := by ring1
      _ = (((m 0 0 * m 1 1 - m 0 1 * m 1 0 : Int) : Rational) + (m 0 1 : Rational) * (m 1 0 : Rational)) -
            (m 0 1 : Rational) * (m 1 0 : Rational) := by rw [← hSub]
      _ = ((m 0 0 * m 1 1 - m 0 1 * m 1 0 : Int) : Rational) := by ring1
  · change ((m 1 1 : Rational) * 0 + 0 * (m 0 0 : Rational)) -
        ((m 1 0 : Rational) * 0 + 0 * (m 0 1 : Rational)) = 0
    ring1

/-- Any integral matrix with nonzero integer determinant embeds as a nonsingular Gaussian matrix. -/
public theorem ofIntegralMatrix_nonsingular_of_det {m : IntegralMatrix}
    (detNe : m 0 0 * m 1 1 - m 0 1 * m 1 0 ≠ 0) :
    BoundaryAdjugate.determinant (ofIntegralMatrix m) ≠ 0 := by
  rw [ofIntegralMatrix_determinant]
  intro singular
  have reZero : ((m 0 0 * m 1 1 - m 0 1 * m 1 0 : Int) : Rational) = 0 :=
    congrArg Purelib.Data.Gaussian.Basic.re singular
  exact detNe (Cast.Order.intCast_injective_direct
    (reZero.trans (by decide : (0 : Rational) = ((0 : Int) : Rational))))

/-- A certified integral left inverse supplies the nonzero determinant needed for a projective observation. -/
public theorem ofIntegralMatrix_nonsingular {l r : IntegralMatrix}
    (inverse : SquareMatrix.Multiplication.mul l r = SquareMatrix.Multiplication.identity) :
    BoundaryAdjugate.determinant (ofIntegralMatrix r) ≠ 0 := by
  have product := congrArg ofIntegralMatrix inverse
  rw [ofIntegralMatrix_mul, ofIntegralMatrix_identity] at product
  have determinants := (determinant_mul (ofIntegralMatrix l) (ofIntegralMatrix r)).symm.trans
    (congrArg (fun m : GaussianMatrix => determinant m) product)
  intro singular
  change determinant (ofIntegralMatrix r) = 0 at singular
  rw [singular, mul_zero] at determinants
  exact (by decide : (0 : Purelib.Data.Gaussian.Basic.Canonical) ≠ determinant (identity : GaussianMatrix)) determinants

end Purelib.LinearAlgebra.Coordinates2.Matrix
