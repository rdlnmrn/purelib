module
import Purelib.Polynomial.Dense.Rational.Basic
public import Purelib.Polynomial.Dense.Rational.Nonzero.Search.Central
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation

open Purelib.Data.Rat

open Purelib.Polynomial

/-! Finite rational witnesses for nonzero dense polynomials. -/

public section

namespace Purelib.Polynomial.Dense.Rational.Nonzero.Witness

/-- A finite coefficient-count search supplies one displayed nonzero value
of every represented nonzero coordinate polynomial. -/
@[expose] def nonzeroParameter (p :
  Dense.Rational.Basic.CoordinatePolynomial) (nonzero : p.isZero = false) :
    Fraction.Rational :=
  Dense.Rational.Nonzero.Search.Central.centralSearchValue p p.natDegree
    (a := 0) (b := 1) (by decide) nonzero (Nat.le_refl _)

/-- The displayed parameter returned by the finite central-third search has nonzero polynomial evaluation. -/
theorem eval_nonzeroParameter
    (p : Dense.Rational.Basic.CoordinatePolynomial) (nonzero : p.isZero = false) :
    p.eval (nonzeroParameter p nonzero) ≠ 0 :=
  (Dense.Rational.Nonzero.Search.Central.centralSearchValue_spec p p.natDegree
    (a := 0) (b := 1) (by decide) nonzero (Nat.le_refl _)).1

/-- Vanishing at every rational input forces the dense polynomial to pass its zero test.

For a nonzero coefficient table the finite search produces a contradicting input. -/
theorem isZero_of_all_zero (p : Dense.Rational.Basic.CoordinatePolynomial) (zeros : ∀ x, p.eval x = 0) :
    p.isZero = true := by
  cases zero : p.isZero with
  | true => rfl
  | false => exact (eval_nonzeroParameter p zero (zeros (nonzeroParameter p zero))).elim

end Purelib.Polynomial.Dense.Rational.Nonzero.Witness

end
