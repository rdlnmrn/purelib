module

public import Purelib.Polynomial.Multivariate.Rational.Dense
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Rational.Extensionality
import Purelib.Data.Rat.Fraction.Field

/-! # Second derivatives on the original affine restriction of a sparse polynomial -/

namespace Purelib.Polynomial.Multivariate.Sparse

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ sumFin_congr)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense
open Basic (DensePolynomial)
open Derivative (eval_derivative_add eval_derivative_scale derivative_normalize)

/-- Fold the original finite indexed family with dense addition in its displayed order. -/
private def sumDense : (size : Nat) → (Fin size → DensePolynomial Rational) → DensePolynomial Rational
  | 0, _ => DensePolynomial.constant 0
  | size + 1, terms => terms 0 + sumDense size (fun index => terms index.succ)

/-- A finite dense sum evaluates to the finite sum of its original terms. -/
private theorem eval_sumDense {size : Nat} (terms : Fin size → DensePolynomial Rational) (time : Rational) :
    (sumDense size terms).eval time = sumFin (fun index => (terms index).eval time) := by
  induction size with
  | zero => exact DensePolynomial.eval_constant 0 time
  | succ size previous =>
    change (terms 0 + sumDense size (fun index => terms index.succ)).eval time = _
    rw [DensePolynomial.eval_add, previous, sumFin_succ]

/-- Formal differentiation distributes over the displayed finite dense terms. -/
private theorem derivative_eval_sumDense {size : Nat} (terms : Fin size → DensePolynomial Rational)
    (time : Rational) :
    (Derivative.derivative (sumDense size terms)).eval time =
      sumFin (fun index => (Derivative.derivative (terms index)).eval time) := by
  induction size with
  | zero =>
    change (Derivative.derivative (DensePolynomial.constant (0 : Rational))).eval time = 0
    rw [Derivative.derivative_constant]
    rfl
  | succ size previous =>
    change (Derivative.derivative (terms 0 + sumDense size (fun index => terms index.succ))).eval time = _
    rw [eval_derivative_add, previous, sumFin_succ]

/-- Twice differentiating the original affine restriction reads the full original coordinate Hessian.

The dense first derivative and the weighted sum of restrictions agree
on the finite evaluation grid selected by their coefficient counts.
That exact identity lets the second derivative read both directional
factors from the same original affine line.
-/
public theorem restrictLine_secondDerivative {arity : Nat} (polynomial : Sparse Rational arity)
    (base direction : Fin arity → Rational) (time : Rational) :
    (Derivative.derivative (Derivative.derivative (polynomial.restrictLine base direction))).eval time =
      sumFin (fun axis => direction axis * sumFin (fun other =>
        ((polynomial.coordinateDerivative axis).coordinateDerivative other).eval
          (fun slot => base slot + time * direction slot) * direction other)) := by
  let first := Derivative.derivative (polynomial.restrictLine base direction)
  let terms := fun axis =>
    DensePolynomial.scale (direction axis) ((polynomial.coordinateDerivative axis).restrictLine base direction)
  let source := sumDense arity terms
  have values (read : Rational) : first.eval read = source.eval read := by
    change first.eval read = (sumDense arity terms).eval read
    rw [eval_sumDense]
    refine (polynomial.restrictLine_derivative base direction read).trans ?_
    apply sumFin_congr
    intro axis
    rw [show (terms axis).eval read =
      direction axis * ((polynomial.coordinateDerivative axis).restrictLine base direction).eval read
      from DensePolynomial.eval_scale _ _ _, restrictLine_eval, mul_comm]
  have same : first.normalize = source.normalize :=
    Rational.Extensionality.rational_normalized_eq_of_eval_eq (DensePolynomial.normalize_normalize first)
      (DensePolynomial.normalize_normalize source) (fun read => by rw [DensePolynomial.eval_normalize,
        DensePolynomial.eval_normalize, values read])
  have differentials : Derivative.derivative first = Derivative.derivative source :=
    (derivative_normalize first).symm.trans ((congrArg Derivative.derivative same).trans (derivative_normalize source))
  change (Derivative.derivative first).eval time = _
  rw [differentials, derivative_eval_sumDense]
  apply sumFin_congr
  intro axis
  change (Derivative.derivative (DensePolynomial.scale (direction axis)
    ((polynomial.coordinateDerivative axis).restrictLine base direction))).eval time = _
  rw [eval_derivative_scale, restrictLine_derivative]

end Purelib.Polynomial.Multivariate.Sparse
