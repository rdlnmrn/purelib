module

import Purelib.Data.List.Map

import Purelib.Polynomial.Ascending.Rational.Basic
public import Purelib.Polynomial.Ascending.Rational.Evaluation
public import Purelib.Polynomial.Ascending.Rational.Derivative
import Purelib.Data.List.Fold
import Purelib.Data.List.Reverse
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
public import Purelib.Polynomial.Dense.Derivative
import Purelib.Polynomial.Ascending.Gaussian.RationalEmbedding.Evaluation
import Purelib.Polynomial.Ascending.Gaussian.RationalEmbedding.Derivative
import Purelib.Polynomial.Dense.Gaussian.Components
import Purelib.Polynomial.Dense.Gaussian.Components.Differential
import Purelib.Polynomial.Dense.Gaussian.GCD
import Purelib.Polynomial.Dense.Gaussian.Derivative

/-!
# Original ascending rational tables in dense coordinate order

The scalar conversion follows the original coefficient embedding, dense
conversion and real projection. Its value and actual formal derivative
read the same original ascending rational table, including trailing zeros.
-/

public section

namespace Purelib.Polynomial.Ascending.Rational.Dense

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-- Convert the original rational table through its original Gaussian embedding, reversal and real projection. -/
def toDense (polynomial : Basic.CoefficientPolynomial) : DensePolynomial Rational :=
  Dense.Gaussian.Components.realPart
    (Ascending.Gaussian.Dense.Evaluation.toDense (Ascending.Gaussian.RationalEmbedding.Basic.ofRational polynomial))

/-- The original conversion reverses the coefficient list without normalization. -/
theorem toDense_coeffs (source : Basic.CoefficientPolynomial) :
    (toDense source).coeffs = source.coefficients.reverse := by
  unfold toDense Dense.Gaussian.Components.realPart Ascending.Gaussian.Dense.Evaluation.toDense
    Ascending.Gaussian.RationalEmbedding.Basic.ofRational
  change ((source.coefficients.map _).reverse).map _ = _
  rewrite [Purelib.Data.List.Reverse.map_reverse, Purelib.Data.List.Map.map_map]
  have projection : ((fun z : Purelib.Data.Gaussian.Basic.Canonical => z.re) ∘
      Purelib.Data.Gaussian.RationalEmbedding.PolynomialEmbedding.coordinate) = id := rfl
  rewrite [projection, Purelib.Data.List.Map.map_id]
  rfl

/-- The converted original scalar coefficient table keeps its actual ascending Horner reading. -/
theorem eval (polynomial : Basic.CoefficientPolynomial) (time : Rational) :
    (toDense polynomial).eval time = Evaluation.scalarEval time polynomial := by
  dsimp only [toDense]
  rewrite [Dense.Gaussian.Components.eval_realPart]
  have original := Ascending.Gaussian.RationalEmbedding.Evaluation.toDense_eval_scalar polynomial time
  exact congrArg Purelib.Data.Gaussian.Basic.Canonical.re original

/-- Convert the same descending rational table to ascending order without normalization.

Every original coefficient, including zero coefficients, is retained in
reverse order. No coefficient selection or semantic equality is used.
-/
def fromDense (polynomial : DensePolynomial Rational) : Basic.CoefficientPolynomial :=
  ⟨polynomial.coeffs.reverse⟩

/-- The original conversion stores its actual reversed coefficient spine. -/
private theorem fromDense_coefficients_proof (polynomial : DensePolynomial Rational) :
    (fromDense polynomial).coefficients = polynomial.coeffs.reverse := rfl

/-- The ascending conversion retains exactly the original coefficient spine in reverse order. -/
theorem fromDense_coefficients (polynomial : DensePolynomial Rational) :
    (fromDense polynomial).coefficients = polynomial.coeffs.reverse := fromDense_coefficients_proof polynomial

/-- Descending and ascending Horner scans agree on the same reversed finite coefficient list. -/
private theorem reverse_horner (time : Rational) (coefficients : List Rational) :
    coefficients.reverse.foldl (fun value coefficient => value * time + coefficient) 0 =
      Evaluation.scalarEvalCoefficients time coefficients := by
  rewrite [Purelib.Data.List.Fold.foldl_reverse]
  induction coefficients with
  | nil => rfl
  | cons coefficient remaining same =>
      rewrite [List.foldr_cons, Evaluation.scalarEvalCoefficients, same]
      ring1

/-- The actual converted table reads the same original dense polynomial at every rational parameter. -/
theorem fromDense_eval (polynomial : DensePolynomial Rational) (time : Rational) :
    Evaluation.scalarEval time (fromDense polynomial) = polynomial.eval time := by
  have same := reverse_horner time polynomial.coeffs.reverse
  rewrite [Purelib.Data.List.Reverse.reverse_reverse] at same
  exact same.symm

/-- The actual original dense derivative reads the original ascending table's formal derivative. -/
theorem derivative_eval (polynomial : Basic.CoefficientPolynomial) (time : Rational) :
    (Dense.Derivative.derivative (toDense polynomial)).eval time =
      Evaluation.scalarEval time (Derivative.derivative polynomial) := by
  dsimp only [toDense]
  rewrite [Dense.Gaussian.Components.realPart_derivative_eval]
  have original := Ascending.Gaussian.RationalEmbedding.Derivative.toDense_derivative_scalar polynomial time
  exact congrArg Purelib.Data.Gaussian.Basic.Canonical.re original

end Purelib.Polynomial.Ascending.Rational.Dense
