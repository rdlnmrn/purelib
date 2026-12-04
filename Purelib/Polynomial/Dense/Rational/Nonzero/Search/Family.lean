module

public import Purelib.Data.Rat.Interval.Basic
public import Purelib.Polynomial.Dense.Rational.Basic
public import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Rational.Nonzero.Search.Central
import Purelib.Polynomial.Dense.Rational.Product.List

/-! # One rational parameter avoiding a finite family of polynomials -/

namespace Purelib.Polynomial.Dense.Rational.Nonzero.Search.Family

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Product.List
  (eval_ne_zero_of_mem_of_polynomialProduct polynomialProduct polynomialProduct_isZero_false)

/-- Choose one original rational parameter where every supplied nonzero polynomial is nonzero.

The polynomial obtained by multiplying the original restrictions gives
the coefficient-count fuel of the existing finite central search. The
selected parameter is strictly inside the supplied rational interval.
-/
public def select (polynomials : List CoordinatePolynomial)
    (nonzero : ∀ polynomial ∈ polynomials, polynomial.isZero = false)
    (interval : Bounds) (proper : interval.lower < interval.upper) :
    {parameter : Rational // interval.lower < parameter ∧ parameter < interval.upper ∧
      ∀ polynomial ∈ polynomials, polynomial.eval parameter ≠ 0} :=
  let product := polynomialProduct polynomials
  let productNonzero := polynomialProduct_isZero_false nonzero
  let parameter := Central.centralSearchValue product product.natDegree proper productNonzero (Nat.le_refl _)
  let ready := Central.centralSearchValue_spec product product.natDegree proper productNonzero (Nat.le_refl _)
  ⟨parameter, ready.2.1, ready.2.2, fun _ member =>
    eval_ne_zero_of_mem_of_polynomialProduct member ready.1⟩

end Purelib.Polynomial.Dense.Rational.Nonzero.Search.Family
