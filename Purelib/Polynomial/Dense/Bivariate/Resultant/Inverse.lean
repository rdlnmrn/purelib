module

public import Purelib.Polynomial.Dense.Bivariate.Resultant.Bezout
public import Purelib.LinearAlgebra.Matrix.Inverse.ExactPivotInverse
import Purelib.LinearAlgebra.Matrix.Determinant.Laplace.Row
import Purelib.LinearAlgebra.Matrix.Determinant.Laplace

/-! # Exact evaluated inverse from a nonzero bivariate resultant

The original resultant evaluates to the first-column Laplace determinant
of the same evaluated Sylvester matrix. Its nonvanishing supplies the
trivial left-kernel proof for the existing exact pivot inverse.
-/

public section

namespace Purelib.Polynomial.Dense.Bivariate.Resultant

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
open Purelib.LinearAlgebra.Matrix.Inverse.ExactPivotInverse
open Purelib.LinearAlgebra.PolynomialMatrix.Evaluation (evalMatrix)

/-- Compute a nonzero scaled inverse of the actual evaluated Sylvester matrix.

The input is the original resultant evaluated at the same parameter.
The pivot computation retains its own scalar, which supplies the
original two-sided product identities and the Bézout cofactors.
-/
def inverseOfNonzero (f g : Basic.DenseBivariate Canonical) (m n : Nat) (parameter : Canonical)
    (nonzero : (resultant f g m n).eval parameter ≠ 0) :
    NonzeroInverse (evalMatrix parameter (sylvester f g m n)) :=
  let matrix := evalMatrix parameter (sylvester f g m n)
  have determinantNonzero : scalarDeterminant (m + n) matrix ≠ 0 :=
    fun zero => nonzero ((eval_resultant f g m n parameter).trans zero)
  invert matrix (leftKernel_zero_of_determinant_ne_zero matrix (by decide +kernel) determinantNonzero)

end Purelib.Polynomial.Dense.Bivariate.Resultant

end
