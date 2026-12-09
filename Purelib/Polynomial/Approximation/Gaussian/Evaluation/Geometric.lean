module

public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Approximation.Gaussian.Arithmetic.Sampling
public import Purelib.Approximation.Gaussian.Sequence.Arithmetic.Multiplication.Bridge
public import Purelib.Approximation.Gaussian.Sequence.Name.Exact
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Geometric.Equivalence
public import Purelib.Approximation.Gaussian.Geometric.Power
import Purelib.Approximation.Gaussian.Name.Coherent.Power

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Polynomial.Dense.Gaussian

/-!
# Polynomial evaluation on retained geometric samples

The synchronized Horner fold uses each original input sample at its original
index. Existing geometric arithmetic carries finite error and disk bounds.
Operational comparison identifies this same sample fold with stateful Horner
evaluation, retaining the original input and accumulator comparisons.
-/

public section

namespace Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric

open Purelib
open Purelib.Data.Rat
open Purelib.Approximation
open Purelib.Data.Gaussian
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Sequence
open Purelib.Approximation.Gaussian.Sequence.Name
open Purelib.Approximation.Rational

/-- Fold the ordered coefficients with synchronized geometric addition and multiplication. -/
@[expose] def horner (input : GeometricApproximation) :
    GeometricApproximation → List Basic.Canonical → GeometricApproximation
  | accumulator, [] => accumulator
  | accumulator, coefficient :: coefficients =>
      horner input ((accumulator.mul input).add (GeometricApproximation.exact coefficient)) coefficients

/-- Each synchronized Horner sample is the exact coefficient fold of the original input and accumulator samples. -/
theorem horner_sample (input accumulator : GeometricApproximation) (coefficients : List Basic.Canonical)
    (index : Nat) :
    (horner input accumulator coefficients).sample index =
      coefficients.foldl (fun value coefficient => value * input.sample index + coefficient)
        (accumulator.sample index) := by
  induction coefficients generalizing accumulator with
  | nil => rfl
  | cons coefficient coefficients previous =>
      rw [horner, previous, GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
        GeometricApproximation.exact_sample]
      rfl

/-- Evaluate the polynomial on the same original geometric input samples, preserving their indices. -/
@[expose] def polynomialEval
    (polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial)
    (input : GeometricApproximation) : GeometricApproximation :=
  horner input (GeometricApproximation.exact 0) polynomial.coeffs

/-- Each synchronized polynomial sample is the exact polynomial evaluation of that original input sample. -/
theorem polynomialEval_sample
    (polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial)
    (input : GeometricApproximation) (index : Nat) :
    (polynomialEval polynomial input).sample index = polynomial.eval (input.sample index) :=
  horner_sample input (GeometricApproximation.exact 0) polynomial.coeffs index

/-- The terminating exact name agrees with the geometric constant carrying the same value. -/
@[expose] def exact_equivalent (value : Basic.Canonical) :
    NamedEquivalent (Name.Basic.Named.exact value)
      (GeometricApproximation.exact value).toApproximation.toNamed :=
  (Sequence.Name.Exact.exact_toConstantNamed value).trans
    (Equivalence.approximationEquivalent_toNamed
      (Equivalence.approximationEquivalentOfSamplesEq (Sequence.Constant.constantApproximation value)
        (GeometricApproximation.exact value).toApproximation (by intro index; rfl)))

/-- Prepare the synchronized Horner output and its stateful comparison together.

Each coefficient step retains the same geometric accumulator used by the
comparison. The returned output is the original synchronized fold, with its
construction equation, so a client can use that exact value without running
the fold again.
-/
@[expose] def prepareHorner
    (inputName : CoherentNamed) (input : GeometricApproximation)
    (inputEquivalent : NamedEquivalent inputName.name input.toApproximation.toNamed) :
    (accumulatorName : CoherentNamed) → (accumulator : GeometricApproximation) →
    NamedEquivalent accumulatorName.name accumulator.toApproximation.toNamed →
    (coefficients : List Basic.Canonical) →
    (_output : {value : GeometricApproximation // value = horner input accumulator coefficients}) ×
      NamedEquivalent (Horner.horner inputName accumulatorName coefficients).name
        (horner input accumulator coefficients).toApproximation.toNamed
  | _accumulatorName, accumulator, equivalent, [] => ⟨⟨accumulator, rfl⟩, equivalent⟩
  | accumulatorName, accumulator, equivalent, coefficient :: coefficients => by
      let productName := CoherentNamed.mul accumulatorName inputName
      let product := accumulator.mul input
      let constantName := CoherentNamed.Coherence.exact coefficient
      let constant := GeometricApproximation.exact coefficient
      let nextName := CoherentNamed.add productName constantName
      let next := product.add constant
      have productEquivalent : NamedEquivalent productName.name product.toApproximation.toNamed :=
        (Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects accumulatorName
          (CoherentNamed.ofApproximation accumulator.toApproximation) inputName
          (CoherentNamed.ofApproximation input.toApproximation) equivalent inputEquivalent).trans
            (Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise
              accumulator.toApproximation input.toApproximation product.toApproximation (by intro index; rfl))
      have nextEquivalent : NamedEquivalent nextName.name next.toApproximation.toNamed :=
        (Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects productName
          (CoherentNamed.ofApproximation product.toApproximation) constantName
          (CoherentNamed.ofApproximation constant.toApproximation) productEquivalent
          (exact_equivalent coefficient)).trans
            (Arithmetic.Sampling.addToNamed_equivalent_pointwise product.toApproximation
              constant.toApproximation next.toApproximation (by intro index; rfl))
      exact prepareHorner inputName input inputEquivalent nextName next nextEquivalent coefficients

/-- Stateful Horner evaluation agrees with the synchronized fold of the retained input and accumulator samples.

Each step compares the actual multiplication and addition processes with
their synchronized sample operations. Both original operand comparisons
are carried through every ordered coefficient; no sample is replaced by an
exact value without its operational certificate.
-/
@[expose] def horner_equivalent
    (inputName : CoherentNamed) (input : GeometricApproximation)
    (inputEquivalent : NamedEquivalent inputName.name input.toApproximation.toNamed)
    (accumulatorName : CoherentNamed) (accumulator : GeometricApproximation)
    (equivalent : NamedEquivalent accumulatorName.name accumulator.toApproximation.toNamed)
    (coefficients : List Basic.Canonical) :
    NamedEquivalent (Horner.horner inputName accumulatorName coefficients).name
      (horner input accumulator coefficients).toApproximation.toNamed :=
  (prepareHorner inputName input inputEquivalent accumulatorName accumulator equivalent coefficients).2

/-- Prepare the original geometric polynomial output and its stateful comparison once.

The returned comparison is indexed by the exact retained output. Its
construction equation identifies that value with the existing polynomial
fold, while subsequent consumers can pass the retained value directly.
-/
def preparePolynomialEval
    (polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial)
    (inputName : CoherentNamed) (input : GeometricApproximation)
    (inputEquivalent : NamedEquivalent inputName.name input.toApproximation.toNamed) :
    (output : {value : GeometricApproximation // value = polynomialEval polynomial input}) ×
      NamedEquivalent (Horner.polynomialEval polynomial inputName).name output.val.toApproximation.toNamed := by
  let actual := prepareHorner inputName input inputEquivalent (CoherentNamed.Coherence.exact 0)
    (GeometricApproximation.exact 0) (exact_equivalent 0) polynomial.coeffs
  exact ⟨actual.1, Eq.mp (congrArg (fun value : GeometricApproximation =>
    NamedEquivalent (Horner.polynomialEval polynomial inputName).name value.toApproximation.toNamed)
      actual.1.property.symm) actual.2⟩

/-- Prepare the original sampled power and polynomial together with their point-equation comparison.

The supplied geometric inputs read the original named point's canonical
samples. The same power and polynomial outputs are returned with their
construction equations, and the operational comparison follows from the
original named equation without preparing either numerical output again.
-/
def preparePowerEquation
    (polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial) (exponent : Nat)
    (x y : CoherentNamed) (xInput yInput : GeometricApproximation)
    (xRead : ∀ index, xInput.sample index = (Name.Sampling.approximation x.name).sample index)
    (yRead : ∀ index, yInput.sample index = (Name.Sampling.approximation y.name).sample index)
    (equation : NamedEquivalent (Name.Coherent.Power.namedPower y exponent).name
      (Horner.polynomialEval polynomial x).name) :
    (power : {value : GeometricApproximation // value = yInput.power exponent}) ×
      (evaluated : {value : GeometricApproximation // value = polynomialEval polynomial xInput}) ×
        Equivalent power.val.toApproximation evaluated.val.toApproximation := by
  have xEquivalent : NamedEquivalent x.name xInput.toApproximation.toNamed :=
    (Sequence.Name.Equivalence.named_toSamplingNamed x.name).trans
      (Sequence.Name.Equivalence.approximationEquivalent_toNamed
        (Sequence.Equivalence.approximationEquivalentOfSamplesEq
          (Name.Sampling.approximation x.name) xInput.toApproximation (fun index => (xRead index).symm)))
  have yEquivalent : NamedEquivalent yInput.toApproximation.toNamed y.name :=
    ((Sequence.Name.Equivalence.named_toSamplingNamed y.name).trans
      (Sequence.Name.Equivalence.approximationEquivalent_toNamed
        (Sequence.Equivalence.approximationEquivalentOfSamplesEq
          (Name.Sampling.approximation y.name) yInput.toApproximation (fun index => (yRead index).symm)))).symm
  let power := yInput.power exponent
  let evaluated := preparePolynomialEval polynomial x xInput xEquivalent
  have powerEquivalent : NamedEquivalent power.toApproximation.toNamed
      (Name.Coherent.Power.namedPower y exponent).name :=
    (yInput.power_equivalent_namedPower_of_samples exponent power (yInput.power_sample exponent)).trans
      (Name.Coherent.Power.namedPower_respects (CoherentNamed.ofApproximation yInput.toApproximation)
        y yEquivalent exponent)
  exact ⟨⟨power, rfl⟩, evaluated.1,
    GeometricApproximation.equivalent_of_named power evaluated.1.val
      (powerEquivalent.trans (equation.trans evaluated.2))⟩

/-- Stateful polynomial evaluation realizes the synchronized polynomial samples of the original geometric input. -/
@[expose] def polynomialEval_equivalent
    (polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial)
    (inputName : CoherentNamed) (input : GeometricApproximation)
    (inputEquivalent : NamedEquivalent inputName.name input.toApproximation.toNamed) :
    NamedEquivalent (Horner.polynomialEval polynomial inputName).name
      (polynomialEval polynomial input).toApproximation.toNamed :=
  horner_equivalent inputName input inputEquivalent (CoherentNamed.Coherence.exact 0)
    (GeometricApproximation.exact 0) (exact_equivalent 0) polynomial.coeffs

/-- A geometric polynomial residual proves that the actual stateful Horner value is the displayed constant.

The synchronized fold uses the same retained input samples. Its geometric
residual selects a finite comparison index for every positive request, and
the original operational Horner comparison transports those certificates.
-/
@[expose] def polynomialEval_equivalent_exact
    (polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial)
    (inputName : CoherentNamed) (input : GeometricApproximation)
    (inputEquivalent : NamedEquivalent inputName.name input.toApproximation.toNamed)
    (value : Basic.Canonical) (scale : Fraction.Rational) (nonnegative : 0 ≤ scale)
    (residual : ∀ index, Norm.Basic.normSq (polynomial.eval (input.sample index) - value) ≤
      quarterRadius scale index) :
    NamedEquivalent (Horner.polynomialEval polynomial inputName).name (Name.Basic.Named.exact value) := by
  have comparison := Equivalent.of_geometric_residual
    (polynomialEval polynomial input).toApproximation value scale nonnegative (by
      intro index
      rw [GeometricApproximation.toApproximation_sample, polynomialEval_sample]
      exact residual index)
  exact (polynomialEval_equivalent polynomial inputName input inputEquivalent).trans
    ((Equivalence.approximationEquivalent_toNamed comparison).trans
      (NamedEquivalent.symm (Sequence.Name.Exact.exact_toConstantNamed value)))

/-- Pointwise equal polynomial evaluations give operationally equal Horner names on the same retained input.

Both original coefficient folds consume the same geometric samples. Their
displayed scalar evaluations agree at each original index, and the Horner
comparisons retain the supplied original input name and its sampling witness.
-/
@[expose] def polynomialEval_equivalent_of_eval_eq
    (left right : Basic.CanonicalCoefficients.CoefficientPolynomial)
    (inputName : CoherentNamed) (input : GeometricApproximation)
    (inputEquivalent : NamedEquivalent inputName.name input.toApproximation.toNamed)
    (equal : ∀ point, left.eval point = right.eval point) :
    NamedEquivalent (Horner.polynomialEval left inputName).name (Horner.polynomialEval right inputName).name :=
  (polynomialEval_equivalent left inputName input inputEquivalent).trans
    ((Equivalence.approximationEquivalent_toNamed
      (Equivalence.approximationEquivalentOfSamplesEq (polynomialEval left input).toApproximation
        (polynomialEval right input).toApproximation (by
          intro index
          rw [GeometricApproximation.toApproximation_sample, GeometricApproximation.toApproximation_sample,
            polynomialEval_sample, polynomialEval_sample]
          exact equal (input.sample index)))).trans
            (NamedEquivalent.symm (polynomialEval_equivalent right inputName input inputEquivalent)))

end Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric
