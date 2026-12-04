module

public import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Polynomial.Dense.Arithmetic
public import Purelib.Polynomial.Dense.Multiplication
import Purelib.Polynomial.Clearance.Pair.Basic
public import Purelib.Polynomial.Clearance.Pair.Operations
public import Purelib.Polynomial.Clearance.Pair.Product
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Negative conjugate squares of original polynomial edges

Three dense products are computed once from the original two coordinate
tables. The existing edge owner retains their resulting coordinates and
the same oriented endpoints. Original positive clearance gives the squared
clearance of this actual quadratic image.
-/

public section

namespace Purelib.Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat (Interval)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)

/-- Compute the negative square of the conjugate pair along the same original oriented edge.

The two squares and mixed product are retained outside coordinate evaluation.
The resulting real and imaginary tables are `B*B-A*A` and `A*B+A*B`, with
the original source and target parameters unchanged.
-/
@[expose] def negativeConjugateSquare (edge : PolynomialEdge) : PolynomialEdge :=
  let realSquare := edge.realPart * edge.realPart
  let imaginarySquare := edge.imagPart * edge.imagPart
  let mixed := edge.realPart * edge.imagPart
  ⟨imaginarySquare - realSquare, mixed + mixed, edge.start, edge.stop⟩

/-- The actual quadratic real coordinate evaluates to the difference of the same original coordinate squares. -/
theorem negativeConjugateSquare_real (edge : PolynomialEdge) (time : Rational) :
    edge.negativeConjugateSquare.realPart.eval time =
      edge.imagPart.eval time * edge.imagPart.eval time - edge.realPart.eval time * edge.realPart.eval time := by
  change (edge.imagPart * edge.imagPart - edge.realPart * edge.realPart).eval time = _
  rewrite [DensePolynomial.eval_sub, DensePolynomial.eval_mul, DensePolynomial.eval_mul]
  rfl

/-- The actual quadratic imaginary coordinate evaluates to the doubled same original mixed product. -/
theorem negativeConjugateSquare_imaginary (edge : PolynomialEdge) (time : Rational) :
    edge.negativeConjugateSquare.imagPart.eval time =
      edge.realPart.eval time * edge.imagPart.eval time + edge.realPart.eval time * edge.imagPart.eval time := by
  change (edge.realPart * edge.imagPart + edge.realPart * edge.imagPart).eval time = _
  rewrite [DensePolynomial.eval_add, DensePolynomial.eval_mul]
  rfl

/-- The actual image's sum of coordinate squares is the square of the original sum of squares. -/
theorem negativeConjugateSquare_norm (edge : PolynomialEdge) (time : Rational) :
    edge.negativeConjugateSquare.realPart.eval time ^ 2 +
        edge.negativeConjugateSquare.imagPart.eval time ^ 2 =
      (edge.realPart.eval time ^ 2 + edge.imagPart.eval time ^ 2) ^ 2 := by
  rewrite [negativeConjugateSquare_real, negativeConjugateSquare_imaginary]
  ring1

/-- Construct whole-interval clearance of the actual quadratic image from the same original positive clearance.

Swapping the original coordinates makes their ordinary complex square the
displayed negative conjugate square. The existing product certificate consumes
that original clearance twice and computes its bound product once.
-/
@[expose] def negativeConjugateSquare_clearance (edge : PolynomialEdge) {interval : Interval.Bounds}
    (clearance : Certificate edge.realPart edge.imagPart interval) :
    Certificate edge.negativeConjugateSquare.realPart edge.negativeConjugateSquare.imagPart interval :=
  let swapped := clearance.swap
  swapped.complexProduct swapped (negativeConjugateSquare_real edge) (by
    intro time
    rewrite [negativeConjugateSquare_imaginary]
    ring1)

/-- The transformed clearance retains the product of the same original cached bound with itself. -/
theorem negativeConjugateSquare_clearance_bound (edge : PolynomialEdge) {interval : Interval.Bounds}
    (clearance : Certificate edge.realPart edge.imagPart interval) :
    (edge.negativeConjugateSquare_clearance clearance).bound = clearance.bound * clearance.bound := rfl

/-- Reversing the quadratic image retains its computed tables and exchanges the same original endpoints. -/
theorem negativeConjugateSquare_reverse (edge : PolynomialEdge) :
    edge.negativeConjugateSquare.reverse = edge.reverse.negativeConjugateSquare := rfl

/-- Restricting the quadratic image changes only its same original endpoint parameters. -/
theorem negativeConjugateSquare_restrict (edge : PolynomialEdge) (start stop : Rational) :
    edge.negativeConjugateSquare.restrict start stop = (edge.restrict start stop).negativeConjugateSquare := rfl

end Purelib.Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge
