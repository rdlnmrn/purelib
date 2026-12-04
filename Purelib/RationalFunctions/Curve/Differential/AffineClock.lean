module

public import Purelib.RationalFunctions.Curve.Affine
import Purelib.Polynomial.Dense.Gaussian.Derivative
import Purelib.Polynomial.Dense.Gaussian.Evaluation
import Purelib.Polynomial.Dense.Derivative
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

/-! # Exact affine reparameterization of retained rational curve jets -/

namespace Purelib.RationalFunctions.Curve.RationalCurve.Differential

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Derivative (derivative)

/-- The literal real affine polynomial acts on the original real clock of a Gaussian quotient curve. -/
private def affineClock (origin speed : Rational) : DensePolynomial Canonical :=
  ⟨[⟨speed, 0⟩, ⟨origin, 0⟩]⟩

/-- Evaluation of the original Gaussian polynomial keeps the intended real scaled time. -/
private theorem affineClock_eval (origin speed time : Rational) :
    (affineClock origin speed).eval (Gaussian.Cast.Path.ofCoordinate time) =
      Gaussian.Cast.Path.ofCoordinate (origin + speed * time) := by
  apply Gaussian.Basic.ext <;>
    dsimp only [affineClock, DensePolynomial.eval, DensePolynomial.evalCoeffs, List.foldl_cons, List.foldl_nil,
      Gaussian.Cast.Path.ofCoordinate, Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.mul_re,
      Gaussian.Basic.mul_im, Gaussian.Basic.zero_re, Gaussian.Basic.zero_im] <;> ring1

/-- The formal derivative of the actual affine clock reads the same constant real speed. -/
private theorem affineClock_derivative (origin speed time : Rational) :
    (derivative (affineClock origin speed)).eval (Gaussian.Cast.Path.ofCoordinate time) = ⟨speed, 0⟩ := by
  change Dense.Gaussian.Evaluation.eval (derivative (affineClock origin speed))
    (Gaussian.Cast.Path.ofCoordinate time) = _
  rw [Dense.Gaussian.Derivative.eval_derivative]
  apply Gaussian.Basic.ext <;>
    dsimp only [affineClock, Dense.Derivative.evalDerivativeCoeffs, Dense.Derivative.evalDerivativeStep,
      List.foldl_cons, List.foldl_nil, Gaussian.Cast.Path.ofCoordinate, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.zero_re, Gaussian.Basic.zero_im] <;> ring1

/-- Agreement along an actual affine clock identifies both retained quotient jets.

The original source and target curves keep their formal differentials.
The common values and genuine domains on the unit interval identify the
formal derivatives by finite coefficient comparison. The original first
jet scales by the affine speed and the original second jet by its square.
-/
public theorem affineClock_jets {source target : RationalCurve}
    (sourceFirst : source.Differential) (sourceSecond : sourceFirst.tangentCurve.Differential)
    (targetFirst : target.Differential) (targetSecond : targetFirst.tangentCurve.Differential)
    (origin speed : Rational)
    (agreement : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      source.denominatorAt (origin + speed * time) ≠ 0 ∧ target.denominatorAt time ≠ 0 ∧
        target.point time = source.point (origin + speed * time))
    (time : Rational) (before : 0 ≤ time) (after : time ≤ 1) :
    targetFirst.tangent time = sourceFirst.tangent (origin + speed * time) * ⟨speed, 0⟩ ∧
      targetSecond.tangent time = (⟨speed, 0⟩ : Canonical) *
        (sourceSecond.tangent (origin + speed * time) * ⟨speed, 0⟩) := by
  let clock := affineClock origin speed
  let factor : Canonical := ⟨speed, 0⟩
  let reference := source.precompose clock
  let referenceFirst := Differential.ofCurve reference
  have firstSamples (input : Rational) (initial : 0 ≤ input) (terminal : input ≤ 1) :
      reference.denominatorAt input ≠ 0 ∧ target.denominatorAt input ≠ 0 ∧
        target.point input = reference.point input := by
    have original := agreement input initial terminal
    have mapped := affineClock_eval origin speed input
    exact ⟨source.denominatorAt_precompose_ne clock input _ mapped original.1, original.2.1,
      original.2.2.trans (source.point_precompose clock input _ mapped).symm⟩
  have firstJets (input : Rational) (initial : 0 ≤ input) (terminal : input ≤ 1) :
      targetFirst.tangent input = sourceFirst.tangent (origin + speed * input) * factor := by
    have paid := firstSamples input initial terminal
    have original := agreement input initial terminal
    have equal := tangent_eq_of_interval referenceFirst targetFirst 0 1 (by decide +kernel)
      firstSamples input paid.1 paid.2.1
    have reparametrized := sourceFirst.tangent_precompose clock referenceFirst input _
      (affineClock_eval origin speed input) original.1
    rw [affineClock_derivative origin speed input] at reparametrized
    exact equal.trans reparametrized
  refine ⟨firstJets time before after, ?_⟩
  let velocity := sourceFirst.tangentCurve
  let mappedVelocity := velocity.precompose clock
  let mappedSecond := Differential.ofCurve mappedVelocity
  let referenceVelocity := mappedVelocity.affine factor 0
  let referenceSecond := Differential.ofCurve referenceVelocity
  have secondSamples (input : Rational) (initial : 0 ≤ input) (terminal : input ≤ 1) :
      referenceVelocity.denominatorAt input ≠ 0 ∧ targetFirst.tangentCurve.denominatorAt input ≠ 0 ∧
        targetFirst.tangentCurve.point input = referenceVelocity.point input := by
    have original := agreement input initial terminal
    have mapped := affineClock_eval origin speed input
    have originalVelocity := sourceFirst.tangentCurve_defined (origin + speed * input) original.1
    have mappedDomain := velocity.denominatorAt_precompose_ne clock input _ mapped originalVelocity
    refine ⟨mappedVelocity.affine_defined factor 0 input mappedDomain,
      targetFirst.tangentCurve_defined input original.2.1, ?_⟩
    rw [targetFirst.tangentCurve_point input, firstJets input initial terminal,
      mappedVelocity.affine_point factor 0 input mappedDomain, velocity.point_precompose clock input _ mapped,
      sourceFirst.tangentCurve_point _]
    ring1
  have paid := secondSamples time before after
  have original := agreement time before after
  have equal := tangent_eq_of_interval referenceSecond targetSecond 0 1 (by decide +kernel)
    secondSamples time paid.1 paid.2.1
  have velocityDomain := sourceFirst.tangentCurve_defined (origin + speed * time) original.1
  have reparametrized := sourceSecond.tangent_precompose clock mappedSecond time _
    (affineClock_eval origin speed time) velocityDomain
  rw [affineClock_derivative origin speed time] at reparametrized
  exact equal.trans ((mappedSecond.tangent_affine factor 0 referenceSecond time).trans
    (congrArg (factor * ·) reparametrized))

end Purelib.RationalFunctions.Curve.RationalCurve.Differential
