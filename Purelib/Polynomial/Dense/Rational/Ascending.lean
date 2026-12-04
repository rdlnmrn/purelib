module

public import Purelib.Polynomial.Ascending.Rational.Composition
public import Purelib.Polynomial.Ascending.Rational.Evaluation
public import Purelib.Polynomial.Dense.Composition.Leading
import Purelib.Polynomial.Ascending.Rational.Evaluation.Composition
import Purelib.Polynomial.Dense.Rational.Evaluation.Ascending
import Purelib.Polynomial.Dense.Rational.Extensionality
import Purelib.Data.Rat.Fraction.Field

/-!
# Ascending rational tables as dense polynomials

Reversal and normalization convert the original finite ascending coefficient
table into its descending dense representation. The composition certificate
identifies that actual conversion with the original dense Horner fold.
-/

public section

namespace Purelib.Polynomial.Dense.Rational.Ascending

open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-- Reverse and normalize the supplied ascending rational coefficient table.

The original table is retained by the caller; normalization removes only
representation-level trailing zero coefficients after the reversal. -/
@[expose] def ofAscending (polynomial : Ascending.Rational.Basic.CoefficientPolynomial) :
    DensePolynomial Fraction.Rational :=
  (⟨polynomial.coefficients.reverse⟩ : DensePolynomial Fraction.Rational).normalize

/-- The dense conversion is already normalized. -/
theorem ofAscending_normalized (polynomial : Ascending.Rational.Basic.CoefficientPolynomial) :
    (ofAscending polynomial).normalize = ofAscending polynomial :=
  DensePolynomial.normalize_normalize _

/-- Dense conversion preserves the rational value at every supplied point. -/
theorem eval_ofAscending (polynomial : Ascending.Rational.Basic.CoefficientPolynomial)
    (point : Fraction.Rational) :
    (ofAscending polynomial).eval point = Ascending.Rational.Evaluation.scalarEval point polynomial := by
  rw [ofAscending, DensePolynomial.eval_normalize]
  exact Dense.Rational.Evaluation.Ascending.eval_reverse point polynomial.coefficients

/-- A dense Horner substitution fold evaluates as the corresponding scalar fold. -/
private theorem eval_fold (inner : DensePolynomial Fraction.Rational) (point : Fraction.Rational) :
    ∀ (coefficients : List Fraction.Rational) (accumulator : DensePolynomial Fraction.Rational),
      (coefficients.foldl
        (fun current value => current * inner + DensePolynomial.constant value) accumulator).eval point =
      coefficients.foldl (fun current value => current * inner.eval point + value) (accumulator.eval point)
  | [], _ => rfl
  | coefficient :: remaining, accumulator => by
      change (remaining.foldl
        (fun current value => current * inner + DensePolynomial.constant value)
        (accumulator * inner + DensePolynomial.constant coefficient)).eval point =
        remaining.foldl (fun current value => current * inner.eval point + value)
          (accumulator.eval point * inner.eval point + coefficient)
      have single : (accumulator * inner + DensePolynomial.constant coefficient).eval point =
          accumulator.eval point * inner.eval point + coefficient := by
        rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_constant]
      exact (eval_fold inner point remaining
        (accumulator * inner + DensePolynomial.constant coefficient)).trans
          (congrArg (remaining.foldl (fun current value => current * inner.eval point + value)) single)

/-- Dense conversion of composition agrees with its original Horner substitution fold.

The nonzero outer table and positive-degree inner certificate ensure that the
fold is already normalized. Equality of the normalized coefficient records
then follows from finite rational evaluation extensionality. -/
theorem composition_eq_fold
    (outer inner : Ascending.Rational.Basic.CoefficientPolynomial)
    (outerNonzero : (ofAscending outer).isZero = false)
    {innerDegree : Nat} {innerCoefficient : Fraction.Rational}
    (innerLeading : Leading.LeadingTerm (ofAscending inner) innerDegree innerCoefficient)
    (innerPositive : 0 < innerDegree) :
    ofAscending (Ascending.Rational.Composition.compose outer inner) =
      outer.coefficients.reverse.foldl
        (fun current value => current * ofAscending inner + DensePolynomial.constant value) 0 := by
  let outerRaw : DensePolynomial Fraction.Rational := ⟨outer.coefficients.reverse⟩
  have rawNonzero : outerRaw.isZero = false :=
    (DensePolynomial.isZero_normalize outerRaw).symm.trans outerNonzero
  have foldLeading := Dense.Composition.Leading.composition_shape outerRaw (ofAscending inner)
    rawNonzero innerLeading innerPositive
  apply Dense.Rational.Extensionality.rational_normalized_eq_of_eval_eq
    (ofAscending_normalized _) foldLeading.normalized
  intro point
  calc
    (ofAscending (Ascending.Rational.Composition.compose outer inner)).eval point =
        Ascending.Rational.Evaluation.scalarEval point
          (Ascending.Rational.Composition.compose outer inner) := eval_ofAscending _ _
    _ = Ascending.Rational.Evaluation.scalarEval
          (Ascending.Rational.Evaluation.scalarEval point inner) outer :=
        Ascending.Rational.Evaluation.Composition.scalarEval_compose point outer inner
    _ = outerRaw.eval ((ofAscending inner).eval point) := by
        rw [eval_ofAscending]
        exact (Dense.Rational.Evaluation.Ascending.eval_reverse _ outer.coefficients).symm
    _ = (outer.coefficients.reverse.foldl
          (fun current value => current * ofAscending inner + DensePolynomial.constant value) 0).eval point := by
        have readback := eval_fold (ofAscending inner) point outer.coefficients.reverse 0
        change (outer.coefficients.reverse.foldl
          (fun current value => current * ofAscending inner + DensePolynomial.constant value) 0).eval point =
          outerRaw.eval ((ofAscending inner).eval point) at readback
        exact readback.symm
  rfl

/-- Composition of ascending tables has the expected dense leading term.

The result certifies the normalized conversion of the actual ascending
composition, with its original outer degree and inner leading coefficient. -/
theorem composition_shape
    (outer inner : Ascending.Rational.Basic.CoefficientPolynomial)
    (outerNonzero : (ofAscending outer).isZero = false)
    {innerDegree : Nat} {innerCoefficient : Fraction.Rational}
    (innerLeading : Leading.LeadingTerm (ofAscending inner) innerDegree innerCoefficient)
    (innerPositive : 0 < innerDegree) :
    Leading.LeadingTerm (ofAscending (Ascending.Rational.Composition.compose outer inner))
      ((ofAscending outer).natDegree * innerDegree)
      ((ofAscending outer).leadingCoeff * innerCoefficient ^ (ofAscending outer).natDegree) := by
  let outerRaw : DensePolynomial Fraction.Rational := ⟨outer.coefficients.reverse⟩
  have rawNonzero : outerRaw.isZero = false :=
    (DensePolynomial.isZero_normalize outerRaw).symm.trans outerNonzero
  have foldLeading := Dense.Composition.Leading.composition_shape outerRaw (ofAscending inner)
    rawNonzero innerLeading innerPositive
  have degree : (ofAscending outer).natDegree = outerRaw.natDegree :=
    DensePolynomial.natDegree_normalize outerRaw
  have coefficient : (ofAscending outer).leadingCoeff = outerRaw.leadingCoeff := by
    change outerRaw.normalize.normalize.coeffs.headD 0 = outerRaw.normalize.coeffs.headD 0
    exact congrArg (fun polynomial : DensePolynomial Fraction.Rational => polynomial.coeffs.headD 0)
      (DensePolynomial.normalize_normalize outerRaw)
  exact Leading.LeadingTerm.of_equal
    (composition_eq_fold outer inner outerNonzero innerLeading innerPositive)
    (congrArg (· * innerDegree) degree)
    ((congrArg (fun value => value * innerCoefficient ^ (ofAscending outer).natDegree) coefficient).trans
      (congrArg (fun exponent => outerRaw.leadingCoeff * innerCoefficient ^ exponent) degree)) foldLeading

end Purelib.Polynomial.Dense.Rational.Ascending
