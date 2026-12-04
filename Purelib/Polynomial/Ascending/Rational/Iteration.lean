module

public import Purelib.Data.Function.Iterate
public import Purelib.Polynomial.Ascending.Rational.Evaluation.Composition
public import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation.Composition
import Purelib.Tactic.Ring

/-!
# Finite polynomial iteration

The coefficient table for each iterate is built by finite substitution. Its
scalar evaluation agrees with repeated application of the original polynomial.
-/

public section
namespace Purelib.Polynomial.Ascending.Rational.Iteration

open Purelib.Data
open Purelib.Polynomial.Ascending.Rational

/-- Construct the coefficient table of a finite polynomial iterate.

The zeroth table is the indeterminate; each successor composes the original
polynomial with the previously retained table. -/
@[expose] def iterate (polynomial : Basic.CoefficientPolynomial) :
    Nat → Basic.CoefficientPolynomial
  | 0 => Basic.indeterminate
  | count + 1 => Composition.compose polynomial (iterate polynomial count)

private theorem iterateMap_apply {α : Type} (f : α → α) (count : Nat) (x : α) :
    Data.Function.iterateMap f count (f x) = f (Data.Function.iterateMap f count x) := by
  induction count generalizing x with
  | zero => rfl
  | succ count ih =>
    change Data.Function.iterateMap f count (f (f x)) =
      f (Data.Function.iterateMap f count (f x))
    exact ih (f x)

/-- Evaluating a retained iterate is repeated scalar evaluation of its source.

The equality holds at every rational argument and for every finite iteration
count, including zero. -/
theorem scalarEval_iterate (polynomial : Basic.CoefficientPolynomial)
    (count : Nat) (x : Rat.Fraction.Rational) :
    Evaluation.scalarEval x (iterate polynomial count) =
      Data.Function.iterateMap (fun y => Evaluation.scalarEval y polynomial) count x := by
  induction count with
  | zero =>
    change 0 + x * (1 + x * 0) = x
    ring1
  | succ count ih =>
    change Evaluation.scalarEval x (Composition.compose polynomial (iterate polynomial count)) =
      Data.Function.iterateMap (fun y => Evaluation.scalarEval y polynomial) count
        (Evaluation.scalarEval x polynomial)
    rw [Evaluation.Composition.scalarEval_compose, ih, iterateMap_apply]

/-- Gaussian evaluation of a retained iterate follows the same finite orbit.

The original coefficient table is evaluated at each step, so this identity
also records the evaluation order used by a finite orbit construction. -/
theorem gaussianEval_iterate (polynomial : Basic.CoefficientPolynomial)
    (count : Nat) (z : Gaussian.Basic.Canonical) :
    GaussianEvaluation.eval (iterate polynomial count) z =
      Data.Function.iterateMap (GaussianEvaluation.eval polynomial) count z := by
  induction count with
  | zero =>
    change GaussianEvaluation.eval Basic.indeterminate z = z
    change Gaussian.Scale.scale 0 1 + z * (Gaussian.Scale.scale 1 1 + z * 0) = z
    apply Gaussian.Basic.ext <;>
      simp only [Gaussian.Scale.scale_re, Gaussian.Scale.scale_im,
        Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.mul_re,
        Gaussian.Basic.mul_im, Gaussian.Basic.zero_re, Gaussian.Basic.zero_im,
        Gaussian.Basic.one_re, Gaussian.Basic.one_im] <;> ring1
  | succ count ih =>
    change GaussianEvaluation.eval (Composition.compose polynomial (iterate polynomial count)) z =
      Data.Function.iterateMap (GaussianEvaluation.eval polynomial) count (GaussianEvaluation.eval polynomial z)
    rw [GaussianEvaluation.Composition.eval_compose, ih, iterateMap_apply]

end Purelib.Polynomial.Ascending.Rational.Iteration
end
