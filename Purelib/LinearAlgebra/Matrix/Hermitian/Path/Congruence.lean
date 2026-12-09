module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Coefficients
import Purelib.LinearAlgebra.PolynomialMatrix.Congruence
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Congruence
import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Normalize

/-! Fixed Gaussian changes of basis for Hermitian polynomial matrix paths. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian.Path.RawPiece

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix.Multiplication (mul)
open Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic (ScaledInverse)

variable {n : Nat} (p : RawPiece n) (u : SquareMatrix Canonical n)

/-- Represent each original Hermitian form in the same fixed Gaussian basis. -/
def inBasis : RawPiece n := ⟨p.start, p.stop, PolynomialMatrix.inBasis p.entries u⟩

/-- Evaluation in the new basis is ordinary Hermitian matrix congruence. -/
theorem eval_inBasis (t : Rational) :
    (p.inBasis u).eval t = mul (mul (adjoint u) (p.eval t)) u :=
  PolynomialMatrix.eval_inBasis p.entries u ⟨t, 0⟩

/-- A fixed basis change preserves coefficientwise Hermitian symmetry. -/
theorem inBasis_hermitian (h : CoefficientHermitian p) : CoefficientHermitian (p.inBasis u) := by
  apply (p.inBasis u).coefficientHermitian_of_eval
  intro t
  rw [eval_inBasis]
  exact congruence u (p.eval_hermitian h t)

/-- A fixed invertible basis preserves the actual three inertia counts at every rational parameter. -/
theorem inBasis_signCounts (h : CoefficientHermitian p) (inv : ScaledInverse u) (nz : inv.scalar ≠ 0)
    (t : Rational) : ((p.inBasis u).prepareAt (p.inBasis_hermitian u h) t).diagonalization.signCounts =
      (p.prepareAt h t).diagonalization.signCounts := by
  have counts {b} (eq : b = mul (mul (adjoint u) (p.eval t)) u) (d : Diagonalization b) :
      d.signCounts = (p.prepareAt h t).diagonalization.signCounts := by
    subst b
    exact (Diagonalization.signCounts_congruence (p.eval_hermitian h t) (inv.normalize nz)
      (inv.normalize_scalar nz) _ d).symm
  exact counts (p.eval_inBasis u t) _

end Purelib.LinearAlgebra.Matrix.Hermitian.Path.RawPiece

end
