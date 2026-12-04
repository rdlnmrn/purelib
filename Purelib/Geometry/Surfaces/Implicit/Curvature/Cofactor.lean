module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.Jet
import Purelib.Polynomial.Multivariate.Evaluation

/-! # The Gaussian cofactor polynomial of the original implicit equation -/

namespace Purelib.Geometry.Surfaces.Implicit.PolynomialJet

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

/-- Construct the signed Gaussian cofactor from the exact original first and second partials.

The coefficients are independent of any chosen box, crossing clock or
normal chart. The ambient coordinate order is the original order of the
equation and its directed second derivatives.
-/
public def cofactorPolynomial (equation : Sparse Rational 3) : Sparse Rational 3 :=
  let derivative := fun axis => equation.coordinateDerivative axis
  let second := fun row column => (derivative row).coordinateDerivative column
  cofactorExpression ⟨derivative 0, derivative 1, derivative 2⟩
    ⟨second 0 0, second 0 1, second 0 2, second 1 0, second 1 1, second 1 2, second 2 0, second 2 1, second 2 2⟩

/-- Evaluation reads the cofactor of the exact original retained jet at the supplied ambient point. -/
public theorem cofactorPolynomial_eval {equation : Sparse Rational 3} {box : Space.Box}
    {first : DerivativeRanges equation box} (jet : PolynomialJet first) (point : Fin 3 → Rational) :
    (cofactorPolynomial equation).eval point =
      Graph.pairing (jet.hessian 2 point).adjugate (gradient first 2 point) (gradient first 2 point) := by
  let derivative := fun axis => equation.coordinateDerivative axis
  let second := fun row column => (derivative row).coordinateDerivative column
  let firstTable : Vector3 (Sparse Rational 3) := ⟨derivative 0, derivative 1, derivative 2⟩
  let secondTable : Matrix3 (Sparse Rational 3) :=
    ⟨second 0 0, second 0 1, second 0 2, second 1 0, second 1 1, second 1 2, second 2 0, second 2 1, second 2 2⟩
  rw [gradient_original, jet.hessian_original]
  exact cofactorExpression_eval firstTable secondTable point

end Purelib.Geometry.Surfaces.Implicit.PolynomialJet
