module

public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric
public import Purelib.Polynomial.Dense.Gaussian.Substitution.Power
public import Purelib.Approximation.Gaussian.Geometric.Power
public import Purelib.Approximation.Gaussian.Name.Coherent.Power.Product
public import Purelib.Approximation.Gaussian.Sequence.Arithmetic.Multiplication.Bridge

open Purelib.Polynomial.Dense.Gaussian

/-!
# Coherent polynomial evaluation through finite power substitution

The normalized substituted coefficient table and original polynomial agree
on the same retained power samples. Operational Horner and power comparisons
transport that scalar identity to the original coherent arithmetic programs.
-/

public section

namespace Purelib.Polynomial.Approximation.Gaussian.Evaluation.Substitution

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence

/-- Substituted polynomial evaluation agrees operationally with original Horner evaluation at the same named power. -/
@[expose] def power (polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial)
    (degree : Nat) (input : GeometricApproximation) :
    NamedEquivalent
      (Horner.polynomialEval (Substitution.Power.substitute polynomial degree)
        (CoherentNamed.ofApproximation input.toApproximation)).name
      (Horner.polynomialEval polynomial
        (Name.Coherent.Power.namedPower (CoherentNamed.ofApproximation input.toApproximation) degree)).name := by
  let inputName := CoherentNamed.ofApproximation input.toApproximation
  let substituted := Geometric.polynomialEval (Substitution.Power.substitute polynomial degree) input
  let composed := Geometric.polynomialEval polynomial (input.power degree)
  let powerName := CoherentNamed.ofApproximation (input.power degree).toApproximation
  have actual := Geometric.polynomialEval_equivalent (Substitution.Power.substitute polynomial degree)
    inputName input (NamedEquivalent.refl _)
  have pointwise := Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq substituted.toApproximation composed.toApproximation (by
      intro index
      change (Geometric.polynomialEval
        (Substitution.Power.substitute polynomial degree) input).sample index =
        (Geometric.polynomialEval polynomial (input.power degree)).sample index
      rw [Geometric.polynomialEval_sample, Geometric.polynomialEval_sample,
        Substitution.Power.eval_substitute, input.power_sample]))
  have original := Geometric.polynomialEval_equivalent polynomial powerName (input.power degree)
    (NamedEquivalent.refl _)
  have named := Horner.horner_respects powerName (Name.Coherent.Power.namedPower inputName degree)
    (CoherentNamed.Coherence.exact 0) (CoherentNamed.Coherence.exact 0)
    (input.power_equivalent_namedPower degree) (NamedEquivalent.refl _) polynomial.coeffs
  exact actual.trans (pointwise.trans (original.symm.trans named))

/-- A retained unit phase preserves the substituted polynomial's actual coherent parameter evaluation.

The phase's original power equation is used operationally. Both product
parameters retain their own geometric programs and the original polynomial
coefficient table; the proof makes no equality assertion about individual
phase samples.
-/
@[expose] def unit_phase (polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial)
    (degree : Nat) (phase input : GeometricApproximation)
    (unit : NamedEquivalent
      (Name.Coherent.Power.namedPower (CoherentNamed.ofApproximation phase.toApproximation) degree).name
      (CoherentNamed.Coherence.exact 1).name) :
    NamedEquivalent
      (Horner.polynomialEval (Substitution.Power.substitute polynomial degree)
        (CoherentNamed.ofApproximation (phase.mul input).toApproximation)).name
      (Horner.polynomialEval (Substitution.Power.substitute polynomial degree)
        (CoherentNamed.ofApproximation input.toApproximation)).name := by
  let phaseName := CoherentNamed.ofApproximation phase.toApproximation
  let inputName := CoherentNamed.ofApproximation input.toApproximation
  let rotated := CoherentNamed.ofApproximation (phase.mul input).toApproximation
  let phasePower := Name.Coherent.Power.namedPower phaseName degree
  let inputPower := Name.Coherent.Power.namedPower inputName degree
  have product := Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise
    phase.toApproximation input.toApproximation (phase.mul input).toApproximation
    (fun index => phase.mul_sample input index)
  have powers : NamedEquivalent (Name.Coherent.Power.namedPower rotated degree).name inputPower.name :=
    (Name.Coherent.Power.namedPower_respects rotated (CoherentNamed.mul phaseName inputName)
      product.symm degree).trans
      ((Name.Coherent.Power.namedPower_mul phaseName inputName degree).trans
        ((Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects phasePower
          (CoherentNamed.Coherence.exact 1) inputPower inputPower unit (NamedEquivalent.refl _)).trans
            (Arithmetic.Mul.coherentMul_one_left inputPower)))
  have evaluated := Horner.horner_respects (Name.Coherent.Power.namedPower rotated degree) inputPower
    (CoherentNamed.Coherence.exact 0) (CoherentNamed.Coherence.exact 0) powers (NamedEquivalent.refl _)
    polynomial.coeffs
  exact (power polynomial degree (phase.mul input)).trans
    (evaluated.trans (power polynomial degree input).symm)

end Purelib.Polynomial.Approximation.Gaussian.Evaluation.Substitution
