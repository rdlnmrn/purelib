module

public import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
public import Purelib.LinearAlgebra.Coordinates2.Matrix
public import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Data.Rat.Fraction

/-!
# Constant matrix images of original polynomial edges

The two retained coordinate tables are transformed by the supplied matrix.
The original oriented endpoints and all-time row-action laws stay explicit.
-/

public section

namespace Purelib.Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- Apply one supplied constant matrix to both original coefficient tables and retain the original interval.

Dense scaling and addition form the two new coordinate polynomials. The
original edge and matrix remain the exact operands; no evaluation-based
identification of independently constructed coefficient tables is used.
-/
def linearImage (edge : PolynomialEdge) (matrix : Matrix2 Rational) : PolynomialEdge :=
  ⟨DensePolynomial.scale matrix.a edge.realPart + DensePolynomial.scale matrix.b edge.imagPart,
    DensePolynomial.scale matrix.c edge.realPart + DensePolynomial.scale matrix.d edge.imagPart,
    edge.start, edge.stop⟩

/-- Complete internal equation of the opaque coefficient-table transformation. -/
private theorem linearImage_eq (edge : PolynomialEdge) (matrix : Matrix2 Rational) :
    edge.linearImage matrix =
      ⟨DensePolynomial.scale matrix.a edge.realPart + DensePolynomial.scale matrix.b edge.imagPart,
        DensePolynomial.scale matrix.c edge.realPart + DensePolynomial.scale matrix.d edge.imagPart,
        edge.start, edge.stop⟩ := rfl

/-- The transformed edge retains the exact supplied matrix entries, original coefficient tables and endpoints. -/
theorem linearImage_original (edge : PolynomialEdge) (matrix : Matrix2 Rational) :
    edge.linearImage matrix =
      ⟨DensePolynomial.scale matrix.a edge.realPart + DensePolynomial.scale matrix.b edge.imagPart,
        DensePolynomial.scale matrix.c edge.realPart + DensePolynomial.scale matrix.d edge.imagPart,
        edge.start, edge.stop⟩ := linearImage_eq edge matrix

/-- The first transformed coefficient table evaluates to the original first row action. -/
theorem linearImage_real (edge : PolynomialEdge) (matrix : Matrix2 Rational) (time : Rational) :
    (edge.linearImage matrix).realPart.eval time =
      matrix.a * edge.realPart.eval time + matrix.b * edge.imagPart.eval time := by
  rewrite [linearImage_original]
  exact (DensePolynomial.eval_add _ _ _).trans
    (congrArg₂ (fun first last : Rational => first + last)
      (DensePolynomial.eval_scale _ _ _) (DensePolynomial.eval_scale _ _ _))

/-- The second transformed coefficient table evaluates to the original second row action. -/
theorem linearImage_imaginary (edge : PolynomialEdge) (matrix : Matrix2 Rational) (time : Rational) :
    (edge.linearImage matrix).imagPart.eval time =
      matrix.c * edge.realPart.eval time + matrix.d * edge.imagPart.eval time := by
  rewrite [linearImage_original]
  exact (DensePolynomial.eval_add _ _ _).trans
    (congrArg₂ (fun first last : Rational => first + last)
      (DensePolynomial.eval_scale _ _ _) (DensePolynomial.eval_scale _ _ _))

/-- The same original oriented endpoints are retained by the coefficient transformation. -/
theorem linearImage_endpoints (edge : PolynomialEdge) (matrix : Matrix2 Rational) :
    (edge.linearImage matrix).start = edge.start ∧ (edge.linearImage matrix).stop = edge.stop := by
  rewrite [linearImage_original]
  exact ⟨rfl, rfl⟩

end Purelib.Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge

end
