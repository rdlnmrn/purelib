module

public import Purelib.Dynamics.Interval.EndpointCover
public import Purelib.Polynomial.Dense.Gaussian.Substitution.Composition.Leading
import Purelib.Polynomial.Approximation.CoherentEvaluation
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport

/-!
# Degree from endpoint covering

An endpoint cover of strictly ordered target channels separates the original
polynomial's endpoint outputs. Their operational distinction excludes a
constant rational polynomial, including when either covering bound is an
endpoint equality, and yields positive degree for composed annihilators.
-/

public section
namespace Purelib.Dynamics.Interval.EndpointCover

open Purelib.Data
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (Strict)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Substitution
open Purelib.Polynomial.Approximation
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

/-- Equal constant scalar evaluations compare the original coherent outputs. -/
private def constantOutputs (polynomial : CoefficientPolynomial) (value : Gaussian.Basic.Canonical)
    (same : ∀ point, polynomial.eval point = (DensePolynomial.constant value).eval point)
    (first second : CoherentNamed) :
    NamedEquivalent (Horner.polynomialEval polynomial first).name (Horner.polynomialEval polynomial second).name := by
  let firstSource := GeometricApproximation.ofNamed first.name
  let secondSource := GeometricApproximation.ofNamed second.name
  let firstComparison := CoherentEvaluation.evaluate_of_eval_eq polynomial (DensePolynomial.constant value)
    first firstSource (CoherentEvaluation.named_agrees first) same
  let secondComparison := CoherentEvaluation.evaluate_of_eval_eq polynomial (DensePolynomial.constant value)
    second secondSource (CoherentEvaluation.named_agrees second) same
  let firstConstant := CoherentEvaluation.evaluate_constant_agrees value first firstSource
    (CoherentEvaluation.named_agrees first)
  let secondConstant := CoherentEvaluation.evaluate_constant_agrees value second secondSource
    (CoherentEvaluation.named_agrees second)
  exact (firstComparison.trans firstConstant).trans (secondComparison.trans secondConstant).symm

/-- A zero-degree polynomial has equivalent evaluations on any two original channels. -/
private def degreeZeroOutputs (polynomial : CoefficientPolynomial) (degreeZero : polynomial.natDegree = 0)
    (first second : CoherentNamed) :
    NamedEquivalent (Horner.polynomialEval polynomial first).name (Horner.polynomialEval polynomial second).name := by
  cases zeroTest : polynomial.isZero with
  | true =>
    have normalized := DensePolynomial.normalize_eq_zero_of_isZero zeroTest
    apply constantOutputs polynomial 0 ?_ first second
    intro point
    calc
      polynomial.eval point = polynomial.normalize.eval point := (DensePolynomial.eval_normalize polynomial point).symm
      _ = (0 : DensePolynomial Gaussian.Basic.Canonical).eval point :=
        congrArg (fun table : CoefficientPolynomial => table.eval point) normalized
      _ = 0 := DensePolynomial.eval_zero point
      _ = (DensePolynomial.constant 0).eval point := (DensePolynomial.eval_constant 0 point).symm
  | false =>
    have normalized := DensePolynomial.normalize_eq_constant_leadingCoeff_of_degree_zero zeroTest degreeZero
    apply constantOutputs polynomial polynomial.leadingCoeff ?_ first second
    intro point
    calc
      polynomial.eval point = polynomial.normalize.eval point := (DensePolynomial.eval_normalize polynomial point).symm
      _ = (DensePolynomial.constant polynomial.leadingCoeff).eval point :=
        congrArg (fun table : CoefficientPolynomial => table.eval point) normalized

/-- Weak outer bounds and a strict inner bound give a strict outer order. -/
private def span {first low high second : CoherentNamed} (left : Weak first low)
    (middle : Strict low high) (right : Weak high second) : Strict first second := by
  have firstHigh : Strict first high :=
    match left with
    | .inl ordered => ordered.trans middle
    | .inr equivalent => (middle.replaceFirst equivalent.symm).2.val
  exact match right with
    | .inl ordered => firstHigh.trans ordered
    | .inr equivalent => (firstHigh.replaceSecond equivalent).2.val

/-- A cover of strictly ordered targets has operationally distinct original outputs. -/
theorem outputs_distinct (polynomial : CoefficientPolynomial) (left right low high : CoherentNamed)
    (cover : Covers polynomial left right low high) (order : Strict low high) :
    ¬ Nonempty (NamedEquivalent (Horner.polynomialEval polynomial left).name
      (Horner.polynomialEval polynomial right).name) := by
  intro equivalent
  cases equivalent with
  | intro same =>
    cases cover with
    | inl forward =>
      have strict := span forward.1 order forward.2
      exact (strict.replaceSecond same.symm).2.val.false_of_self
    | inr reverse =>
      have strict := span reverse.1 order reverse.2
      exact (strict.replaceSecond same).2.val.false_of_self

/-- A rational polynomial covering strictly ordered targets has positive source degree. -/
theorem positive_degree (polynomial : Ascending.Rational.Basic.CoefficientPolynomial)
    (left right low high : CoherentNamed)
    (cover : Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial)) left right low high)
    (order : Strict low high) : 0 < (Ascending.ofAscending polynomial).natDegree := by
  apply Nat.pos_of_ne_zero
  intro degreeZero
  let table := Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial)
  have mappedDegree : table.natDegree = 0 := by
    change (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial)).natDegree = 0
    rw [Map.Gaussian.gaussianPolynomial_natDegree, degreeZero]
  exact outputs_distinct table left right low high cover order
    ⟨degreeZeroOutputs table mappedDegree left right⟩

/-- Composing a positive-degree Gaussian polynomial with a positive-degree ascending rational polynomial
yields positive degree. -/
theorem composed_degree_positive (outer : CoefficientPolynomial)
    (inner : Ascending.Rational.Basic.CoefficientPolynomial)
    (outerPos : 0 < outer.natDegree) (innerPos : 0 < (Ascending.ofAscending inner).natDegree) :
    0 < (Composition.compose outer
      (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending inner))).natDegree :=
  Composition.ascending_degree_positive outer inner outerPos innerPos

end Purelib.Dynamics.Interval.EndpointCover
end
