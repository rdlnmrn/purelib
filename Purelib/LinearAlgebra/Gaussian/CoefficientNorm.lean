module

public import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Algebra.FiniteSum.Rational.Order

/-! Exact squared Gaussian coefficient norms and their positive witnesses. -/

@[expose] public section

namespace Purelib.Curves.Hyperelliptic.Readings.PreparedObservationCoercivity

open Purelib.Algebra.FiniteSum.Rational.Order (entry_le_sumFin)
open Purelib.Data.Gaussian.Basic.Canonical
open Purelib.Data.Rat.Fraction (Rational)

open Purelib.Algebra in
open Purelib.LinearAlgebra.Gaussian in
/-- The sum of squared Gaussian norms of the original coefficient vector. -/
def coefficientNormSq {count : Nat}
    (coefficients : Energy.GaussianVector count) : Rational :=
  FiniteSum.Fin.sumFin (fun row => normSq (coefficients row))

open Purelib.Data.Gaussian in
open Purelib.LinearAlgebra.Gaussian in
/-- A retained nonzero coefficient witness makes the coefficient squared-norm sum strictly positive. -/
theorem coefficientNormSq_positive {count : Nat}
    {coefficients : Energy.GaussianVector count}
    (nonzero : Energy.NonzeroGaussianVector coefficients) :
    0 < coefficientNormSq coefficients := by
  have positive := Norm.Basic.normSq_pos nonzero.coefficient_nonzero
  rw [Norm.Basic.normSq_eq_canonical] at positive
  have nonnegative (row : Fin count) : 0 ≤ normSq (coefficients row) := by
    have scalar := Norm.Basic.normSq_nonneg (coefficients row)
    rw [Norm.Basic.normSq_eq_canonical] at scalar
    exact scalar
  exact positive.trans_le (entry_le_sumFin _ nonnegative nonzero.index)

end Purelib.Curves.Hyperelliptic.Readings.PreparedObservationCoercivity
