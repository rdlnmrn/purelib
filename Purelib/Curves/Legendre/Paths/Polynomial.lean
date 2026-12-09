module

public import Purelib.Data.Rat.Fraction
public import Purelib.Polynomial.Dense.Gaussian.Basic
public import Purelib.Polynomial.Dense.Gaussian.Coefficient.Monic
public import Purelib.Polynomial.Dense.Evaluation
import Purelib.Tactic.Ring

/-! The displayed Legendre cubic and its labelled Gaussian-rational branch points. -/

public section

namespace Purelib.Curves.Legendre.Paths

open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-- Exact rational coordinates in the Legendre parameter plane. -/
abbrev Coordinate := Fraction.Rational
/-- Exact Gaussian rational parameter values. -/
abbrev Gaussian := Data.Gaussian.Basic.Canonical
/-- Executable dense Gaussian polynomials for the Legendre family. -/
abbrev GaussianPolynomial := Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial

/-- Construct an exact parameter value from its real and imaginary coordinates. -/
@[expose] def gaussian (real imaginary : Coordinate) : Gaussian :=
  ⟨real, imaginary⟩

/-- Exact high-to-low coefficient representation of `x * (x - 1) * (x - lambda)`. -/
@[expose] def polynomial (lambda : Gaussian) : GaussianPolynomial :=
  ⟨[1, -(1 + lambda), lambda, 0]⟩

/-- The monic Legendre reference retains exactly the original cubic's descending coefficients. -/
@[expose] def reference (lambda : Gaussian) : Dense.Gaussian.Coefficient.Monic :=
  ⟨(polynomial lambda).coeffs.tail⟩

/-- The displayed Legendre polynomial is nonzero for every parameter. -/
@[simp] theorem polynomial_isZero (lambda : Gaussian) :
    (polynomial lambda).isZero = false := rfl

/-- The displayed Legendre polynomial has degree three. -/
@[simp] theorem polynomial_natDegree (lambda : Gaussian) :
    (polynomial lambda).natDegree = 3 := rfl

/-- The coefficient representation evaluates to x times x minus one times x minus lambda. -/
theorem polynomial_eval (lambda point : Gaussian) :
    (polynomial lambda).eval point =
      point * (point - 1) * (point - lambda) := by
  unfold polynomial DensePolynomial.eval
    DensePolynomial.evalCoeffs
  simp only [List.foldl_cons, List.foldl_nil]
  ring1

/-- Zero is a root of the displayed Legendre polynomial. -/
@[simp] theorem polynomial_zero (lambda : Gaussian) :
    (polynomial lambda).eval 0 = 0 := by
  rw [polynomial_eval]
  ring1

/-- One is a root of the displayed Legendre polynomial. -/
@[simp] theorem polynomial_one (lambda : Gaussian) :
    (polynomial lambda).eval 1 = 0 := by
  rw [polynomial_eval]
  ring1

/-- The parameter itself is a root of the displayed Legendre polynomial. -/
@[simp] theorem polynomial_lambda (lambda : Gaussian) :
    (polynomial lambda).eval lambda = 0 := by
  rw [polynomial_eval]
  ring1

/-- Logical order of the finite branch points. At a real base parameter between zero and one this is their geometric
order `0, lambda, 1`. -/
@[expose] def branchPoint (lambda : Gaussian) (label : Fin 3) : Gaussian :=
  if label = 0 then 0 else if label = 1 then lambda else 1

/-- Logical branch label zero denotes the root zero. -/
@[simp] theorem branchPoint_zero (lambda : Gaussian) :
    branchPoint lambda 0 = 0 := rfl

/-- Logical branch label one denotes the parameter root. -/
@[simp] theorem branchPoint_one (lambda : Gaussian) :
    branchPoint lambda 1 = lambda := rfl

/-- Logical branch label two denotes the root one. -/
@[simp] theorem branchPoint_two (lambda : Gaussian) :
    branchPoint lambda 2 = 1 := rfl

end Purelib.Curves.Legendre.Paths

end
