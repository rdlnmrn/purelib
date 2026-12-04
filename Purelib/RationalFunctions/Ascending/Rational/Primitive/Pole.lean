module

public import Purelib.RationalFunctions.Ascending.Rational.Primitive
public import Purelib.Polynomial.Ascending.Gaussian.RationalEmbedding.Derivative
public import Purelib.Polynomial.Dense.Gaussian.Derivative.Quotient
public import Purelib.Polynomial.Dense.Gaussian.NonzeroEvaluation.Interval
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Multiplication
import Purelib.Data.Gaussian.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Simple poles of original rational integrands

A retained simple pole excludes every candidate derivative. The original
primitive computation supplies the same derivative and cross-product caches;
finite probes turn their nonzero difference into an actual failed reading.
-/

public section

namespace Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial.Primitive

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Factorization
open Purelib.Polynomial.Dense.Gaussian.LinearFactor
open Purelib.Algebra.Field (ExplicitField)

set_option genInjectivity false in
/-- A displayed simple pole retains the original integrand and its exact coefficient realizations.

Both dense tables are the original rational coefficient embedding and
reversal. The denominator has one retained linear factor and a quotient
nonzero at that same root; the numerator is nonzero there as well.
-/
structure Pole (integrand : RationalPolynomial) where
  /-- The original numerator's retained dense Gaussian coefficient table. -/
  numerator : DensePolynomial Canonical
  /-- The numerator is the exact conversion of the original table. -/
  numerator_eq : numerator = Dense.Evaluation.toDense (RationalEmbedding.Basic.ofRational integrand.numerator)
  /-- The original denominator's retained dense Gaussian coefficient table. -/
  denominator : DensePolynomial Canonical
  /-- The denominator is the exact conversion of the original table. -/
  denominator_eq : denominator = Dense.Evaluation.toDense (RationalEmbedding.Basic.ofRational integrand.denominator)
  /-- The supplied Gaussian root of the original denominator. -/
  root : Canonical
  /-- The retained denominator quotient after its displayed linear factor. -/
  quotient : DensePolynomial Canonical
  /-- The original denominator retains this exact product certificate. -/
  factorization : Identity.ProductIdentity denominator (linearFactor root) quotient
  /-- The original numerator does not vanish at the supplied root. -/
  numerator_nonzero : numerator.eval root ≠ 0
  /-- The retained quotient does not vanish at that same root. -/
  quotient_nonzero : quotient.eval root ≠ 0

constructive_injectivity Pole

namespace Pole

/-- Adopt supplied original coefficient caches and their displayed simple-pole evidence without recomputing them. -/
@[expose] def ofTables (integrand : RationalPolynomial) (numerator denominator : DensePolynomial Canonical)
    (numerator_eq : numerator = Dense.Evaluation.toDense (RationalEmbedding.Basic.ofRational integrand.numerator))
    (denominator_eq : denominator = Dense.Evaluation.toDense (RationalEmbedding.Basic.ofRational integrand.denominator))
    (root : Canonical) (quotient : DensePolynomial Canonical)
    (factorization : Identity.ProductIdentity denominator (linearFactor root) quotient)
    (numerator_nonzero : numerator.eval root ≠ 0) (quotient_nonzero : quotient.eval root ≠ 0) : Pole integrand :=
  ⟨numerator, numerator_eq, denominator, denominator_eq, root, quotient,
    factorization, numerator_nonzero, quotient_nonzero⟩

/-- The retained original numerator conversion reads the same original Gaussian evaluation. -/
theorem numerator_eval {integrand : RationalPolynomial} (pole : Pole integrand) (point : Canonical) :
    pole.numerator.eval point = GaussianEvaluation.eval integrand.numerator point := by
  rw [pole.numerator_eq]
  exact RationalEmbedding.Evaluation.toDense_eval _ point

/-- The retained original denominator conversion reads the same original Gaussian evaluation. -/
theorem denominator_eval {integrand : RationalPolynomial} (pole : Pole integrand) (point : Canonical) :
    pole.denominator.eval point = GaussianEvaluation.eval integrand.denominator point := by
  rw [pole.denominator_eq]
  exact RationalEmbedding.Evaluation.toDense_eval _ point

/-- A displayed simple-pole factorization forces the same original denominator table to be nonzero. -/
theorem denominator_nonzero {integrand : RationalPolynomial} (pole : Pole integrand) :
    pole.denominator.isZero = false := by
  have quotientNonzero := DensePolynomial.isZero_false_of_eval_ne pole.quotient_nonzero
  have productNonzero := DensePolynomial.isZero_mul_eq_false (linearFactor_isZero_false pole.root) quotientNonzero
  let witness := NonzeroEvaluation.findNonzeroEvaluation
    (linearFactor pole.root * pole.quotient) productNonzero
  apply DensePolynomial.isZero_false_of_eval_ne (x := witness.point)
  rw [Identity.eval_factorization pole.factorization witness.point, ← DensePolynomial.eval_mul]
  exact witness.valueNonzero

end Pole

namespace Computation

/-- Convert the original retained cross-product tables once and subtract their same dense realizations.

The supplied differentiated expression and both original ascending product
caches remain unchanged. No derivative or cross product is reconstructed.
-/
@[expose] def difference {integrand candidate : RationalPolynomial} (computation : Computation integrand candidate) :
    DensePolynomial Canonical :=
  let left := Dense.Evaluation.toDense (RationalEmbedding.Basic.ofRational computation.left)
  let right := Dense.Evaluation.toDense (RationalEmbedding.Basic.ofRational computation.right)
  left - right

/-- The retained difference reads the original differentiated and integrand cross products at the supplied point. -/
theorem difference_eval {integrand candidate : RationalPolynomial} (computation : Computation integrand candidate)
    (point : Canonical) :
    computation.difference.eval point =
      GaussianEvaluation.eval computation.differentiated.numerator point *
          GaussianEvaluation.eval integrand.denominator point -
        GaussianEvaluation.eval integrand.numerator point *
          GaussianEvaluation.eval computation.differentiated.denominator point := by
  change (Dense.Evaluation.toDense (RationalEmbedding.Basic.ofRational computation.left) -
    Dense.Evaluation.toDense (RationalEmbedding.Basic.ofRational computation.right)).eval point = _
  rw [DensePolynomial.eval_sub, RationalEmbedding.Evaluation.toDense_eval,
    RationalEmbedding.Evaluation.toDense_eval, computation.left_eq, computation.right_eq,
    GaussianEvaluation.eval_mul, GaussianEvaluation.eval_mul]

/-- A displayed original simple pole makes every supplied candidate computation's retained difference nonzero.

The proof consumes the actual original derivative-cache equality. The
candidate's two polynomial derivatives occur only in the finite algebraic
comparison proof; execution retains the supplied differentiated expression.
-/
theorem difference_nonzero {integrand candidate : RationalPolynomial} (computation : Computation integrand candidate)
    (pole : Pole integrand)
    (denominatorNonzero :
      (Dense.Evaluation.toDense (RationalEmbedding.Basic.ofRational candidate.denominator)).isZero = false) :
    computation.difference.isZero = false := by
  let numerator := Dense.Evaluation.toDense (RationalEmbedding.Basic.ofRational candidate.numerator)
  let denominator := Dense.Evaluation.toDense (RationalEmbedding.Basic.ofRational candidate.denominator)
  let numeratorDerivative := GCD.derivative numerator
  let denominatorDerivative := GCD.derivative denominator
  let residual := Derivative.Quotient.residual
    pole.numerator pole.denominator numerator denominator numeratorDerivative denominatorDerivative
  have residualNonzero := Derivative.Quotient.residual_nonzero
    pole.numerator pole.denominator numerator denominator numeratorDerivative denominatorDerivative
    pole.root pole.quotient pole.factorization pole.numerator_nonzero pole.quotient_nonzero denominatorNonzero rfl rfl
  let witness := NonzeroEvaluation.findNonzeroEvaluation residual residualNonzero
  have same (point : Canonical) : computation.difference.eval point = residual.eval point := by
    rw [computation.difference_eval, computation.differentiated_eq, candidate.derivative_numerator,
      candidate.derivative_denominator]
    change _ = (pole.denominator * (numeratorDerivative * denominator - numerator * denominatorDerivative) -
      pole.numerator * (denominator * denominator)).eval point
    simp only [-eq_self, -iff_self, DensePolynomial.eval_sub, DensePolynomial.eval_mul,
      pole.numerator_eval point, pole.denominator_eval point]
    have numeratorReading := RationalEmbedding.Evaluation.toDense_eval candidate.numerator point
    have denominatorReading := RationalEmbedding.Evaluation.toDense_eval candidate.denominator point
    have numeratorDerivativeReading := RationalEmbedding.Derivative.toDense_derivative candidate.numerator point
    have denominatorDerivativeReading := RationalEmbedding.Derivative.toDense_derivative candidate.denominator point
    change numerator.eval point = _ at numeratorReading
    change denominator.eval point = _ at denominatorReading
    change numeratorDerivative.eval point = _ at numeratorDerivativeReading
    change denominatorDerivative.eval point = _ at denominatorDerivativeReading
    rw [numeratorReading, denominatorReading, numeratorDerivativeReading, denominatorDerivativeReading]
    ring1
  apply DensePolynomial.isZero_false_of_eval_ne (x := witness.point)
  rw [same witness.point]
  exact witness.valueNonzero

/-- The same retained difference is the actual cached derivative error times the two original denominator readings. -/
theorem difference_eval_error {integrand candidate : RationalPolynomial} (computation : Computation integrand candidate)
    (point : Canonical) (integrandDefined : integrand.Defined point) (candidateDefined : candidate.Defined point) :
    computation.difference.eval point =
      (computation.differentiated.eval point - integrand.eval point) *
        (GaussianEvaluation.eval computation.differentiated.denominator point *
          GaussianEvaluation.eval integrand.denominator point) := by
  have differentiatedDefined : computation.differentiated.Defined point := by
    rw [computation.differentiated_eq]
    exact candidate.derivative_defined point candidateDefined
  have derivativeReading : computation.differentiated.eval point *
      GaussianEvaluation.eval computation.differentiated.denominator point =
        GaussianEvaluation.eval computation.differentiated.numerator point :=
    ExplicitField.div_mul_cancel _ differentiatedDefined
  have integrandReading : integrand.eval point * GaussianEvaluation.eval integrand.denominator point =
      GaussianEvaluation.eval integrand.numerator point := ExplicitField.div_mul_cancel _ integrandDefined
  rw [computation.difference_eval, ← derivativeReading, ← integrandReading]
  ring1

end Computation

set_option genInjectivity false in
/-- A retained primitive computation fails at a computed point inside its original supplied rational interval.

The original integrand, candidate and computation remain indices. Both
original denominators are nonzero at the selected parameter, and the actual
cached derivative and integrand readings are each retained once.
-/
structure Counterexample {integrand candidate : RationalPolynomial} (computation : Computation integrand candidate)
    (a b : Rational) where
  /-- The parameter selected by the original finite interior probe procedure. -/
  parameter : Rational
  /-- The selected parameter is strictly inside the supplied interval. -/
  inside : a < parameter ∧ parameter < b
  /-- The original integrand denominator is nonzero there. -/
  integrandDefined : integrand.Defined (Gaussian.Cast.Path.ofCoordinate parameter)
  /-- The original candidate denominator is nonzero at that same parameter. -/
  candidateDefined : candidate.Defined (Gaussian.Cast.Path.ofCoordinate parameter)
  /-- The retained original integrand value at the computed parameter. -/
  value : Canonical
  /-- The value cache belongs to the original integrand. -/
  value_eq : value = integrand.eval (Gaussian.Cast.Path.ofCoordinate parameter)
  /-- The retained value of the same supplied differentiated expression. -/
  derivative : Canonical
  /-- The derivative cache consumes the original computation's same differentiated expression. -/
  derivative_eq : derivative = computation.differentiated.eval (Gaussian.Cast.Path.ofCoordinate parameter)
  /-- Those actual retained readings fail the proposed primitive equation. -/
  failure : derivative ≠ value

constructive_injectivity Counterexample

namespace Counterexample

/-- Compute an actual primitive failure while adopting an already retained original candidate denominator conversion.

The original cross-product difference and the denominator-safe test product
are each computed once. The finite interval scan chooses the parameter, then
the same supplied differentiated expression and integrand supply the readings.
-/
@[expose] def ofDenominator {integrand candidate : RationalPolynomial} (pole : Pole integrand)
    (computation : Computation integrand candidate) (denominator : DensePolynomial Canonical)
    (denominator_eq : denominator = Dense.Evaluation.toDense (RationalEmbedding.Basic.ofRational candidate.denominator))
    (nonzero : denominator.isZero = false) {a b : Rational} (less : a < b) : Counterexample computation a b :=
  let difference := computation.difference
  let testPolynomial := (denominator * pole.denominator) * difference
  have originalNonzero :
      (Dense.Evaluation.toDense (RationalEmbedding.Basic.ofRational candidate.denominator)).isZero = false := by
    rw [← denominator_eq]
    exact nonzero
  have differenceNonzero := computation.difference_nonzero pole originalNonzero
  have testNonzero := DensePolynomial.isZero_mul_eq_false
    (DensePolynomial.isZero_mul_eq_false nonzero pole.denominator_nonzero) differenceNonzero
  let parameter := NonzeroEvaluation.Interval.parameter
    testPolynomial testNonzero less
  have selected := NonzeroEvaluation.Interval.parameter_spec
    testPolynomial testNonzero less
  let point := Gaussian.Cast.Path.ofCoordinate parameter
  have productNonzero : denominator.eval point * pole.denominator.eval point * difference.eval point ≠ 0 := by
    have retained := selected.1
    change ((denominator * pole.denominator) * difference).eval point ≠ 0 at retained
    rw [DensePolynomial.eval_mul, DensePolynomial.eval_mul] at retained
    exact retained
  have candidateDenominatorNonzero : denominator.eval point ≠ 0 := by
    intro zero
    apply productNonzero
    rewrite [zero, Gaussian.Basic.zero_mul, Gaussian.Basic.zero_mul]
    rfl
  have integrandDenominatorNonzero : pole.denominator.eval point ≠ 0 := by
    intro zero
    apply productNonzero
    rewrite [zero, Gaussian.Basic.mul_zero, Gaussian.Basic.zero_mul]
    rfl
  have differenceValueNonzero : difference.eval point ≠ 0 := by
    intro zero
    apply productNonzero
    rewrite [zero, Gaussian.Basic.mul_zero]
    rfl
  have candidateDefined : candidate.Defined point := by
    change GaussianEvaluation.eval candidate.denominator point ≠ 0
    rw [← RationalEmbedding.Evaluation.toDense_eval candidate.denominator point, ← denominator_eq]
    exact candidateDenominatorNonzero
  have integrandDefined : integrand.Defined point := by
    change GaussianEvaluation.eval integrand.denominator point ≠ 0
    rw [← pole.denominator_eval point]
    exact integrandDenominatorNonzero
  let value := integrand.eval point
  let derivative := computation.differentiated.eval point
  have failure : derivative ≠ value := by
    intro equal
    apply differenceValueNonzero
    rw [computation.difference_eval_error point integrandDefined candidateDefined]
    change (derivative - value) * _ = 0
    rewrite [equal, Gaussian.Basic.sub_self, Gaussian.Basic.zero_mul]
    rfl
  ⟨parameter, selected.2, integrandDefined, candidateDefined, value, rfl, derivative, rfl, failure⟩

/-- A supplied original candidate domain witness constructs a primitive failure in every proper rational interval.

The candidate denominator's exact embedding and reversal is computed once.
Its original supplied nonzero reading certifies that same retained table,
which is passed directly to the denominator-adopting constructor.
-/
@[expose] def ofDefinedAt {integrand candidate : RationalPolynomial} (pole : Pole integrand)
    (computation : Computation integrand candidate) {a b : Rational} (less : a < b)
    (initial : Canonical) (defined : candidate.Defined initial) : Counterexample computation a b :=
  let denominator := Dense.Evaluation.toDense (RationalEmbedding.Basic.ofRational candidate.denominator)
  have nonzero : denominator.isZero = false := by
    apply DensePolynomial.isZero_false_of_eval_ne (x := initial)
    rw [RationalEmbedding.Evaluation.toDense_eval]
    exact defined
  ofDenominator pole computation denominator rfl nonzero less

/-- The retained derivative cache reads the original candidate's actual quotient-rule derivative at the same point. -/
theorem derivative_original {integrand candidate : RationalPolynomial} {computation : Computation integrand candidate}
    {a b : Rational} (result : Counterexample computation a b) :
    result.derivative = candidate.derivativeEval (Gaussian.Cast.Path.ofCoordinate result.parameter) := by
  rw [result.derivative_eq, computation.differentiated_eq, candidate.derivative_eval]

end Counterexample

namespace Certificate

/-- A retained simple pole excludes original rational-primitive certificates on a nonempty domain.

The computed failed reading consumes the certificate's same original
computation. Its original soundness law contradicts that retained failure.
-/
theorem false_of_pole {integrand candidate : RationalPolynomial} (pole : Pole integrand)
    (certificate : Certificate integrand candidate) (initial : Canonical)
    (defined : candidate.Defined initial) : False := by
  let result := Counterexample.ofDefinedAt pole certificate.computation
    (show (0 : Rational) < 1 by decide) initial defined
  apply result.failure
  calc
    result.derivative = candidate.derivativeEval (Gaussian.Cast.Path.ofCoordinate result.parameter) :=
      result.derivative_original
    _ = integrand.eval (Gaussian.Cast.Path.ofCoordinate result.parameter) :=
      certificate.sound _ result.integrandDefined result.candidateDefined
    _ = result.value := result.value_eq.symm

end Certificate

namespace Preparation

/-- Every retained candidate preparation is unaccepted for a simple-pole integrand on an original nonempty domain. -/
theorem not_accepted_of_pole {integrand candidate : RationalPolynomial} (pole : Pole integrand)
    (result : Preparation integrand candidate) (initial : Canonical) (defined : candidate.Defined initial) :
    ¬result.Accepted := by
  intro accepted
  exact Certificate.false_of_pole pole (result.certificate accepted) initial defined

end Preparation

end Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial.Primitive
