module

public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives.Laurent
public import Purelib.Curves.Hyperelliptic.Differentials.Basis
import Purelib.Curves.Hyperelliptic.Differentials.OddPower.Basic
import Purelib.Polynomial.Dense.Power
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # Finite Laurent coefficients of odd-power forms at the original cap -/

public section

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives.OddPower

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Charts
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal
open Purelib.Curves.Hyperelliptic.Differentials
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Basic (OddPowerDifferential)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Polynomial.Ascending.Gaussian.Coefficient (CoefficientwiseEqual)
open Purelib.Polynomial.Ascending.Gaussian.Dense.Evaluation
open Purelib.Polynomial.Dense.Basic.DensePolynomial
open Purelib.Polynomial.Dense.Gaussian

variable {genus : Nat} {curve : HyperellipticCurve genus}

/-- The common reciprocal degree used to reverse the actual scaled affine numerator. -/
@[expose] def clearingDegree (input : OddPowerDifferential curve.polynomial) (order : Nat) : Nat :=
  (genus + 1) * input.denominatorExponent - 1 + order

/-- The inverse-root table order required at the original cap, allowing for the odd ramification factor. -/
@[expose] def jetOrder (input : OddPowerDifferential curve.polynomial) (order : Nat) : Nat :=
  order + HyperellipticReciprocal.originOrder curve * input.denominatorPairs

/-- The full positive exponent clearing the cap coefficient after the original power-coordinate Jacobian. -/
@[expose] def parameterPole (input : OddPowerDifferential curve.polynomial) (order : Nat) : Nat :=
  degree curve * (jetOrder input order + 1)

/-- The finite power of the same original normalized inverse-root table. -/
@[expose] def jetPower (jet : CoefficientPolynomial) (exponent : Nat) : CoefficientPolynomial :=
  fromDense (Dense.Power.power (toDense jet) exponent)

/-- The original inverse-root table power evaluates to the matching scalar power. -/
theorem jetPower_eval (jet : CoefficientPolynomial) (exponent : Nat) (point : Canonical) :
    Evaluation.eval (jetPower jet exponent) point = Evaluation.eval jet point ^ exponent := by
  rewrite [jetPower, fromDense_eval, Dense.Power.eval_power, toDense_eval]
  rfl

/-- The padded original numerator with its affine scale, multiplied by the powered inverse-root table.

The minus sign comes from inversion of the original affine coordinate.
The actual cap substitution supplies the remaining Jacobian factor.
-/
@[expose] def reciprocalTable (input : OddPowerDifferential curve.polynomial) (order : Nat)
    (jet : CoefficientPolynomial) : CoefficientPolynomial :=
  Arithmetic.mul (Arithmetic.scale (-1) (fromDense
    (Reciprocal.padded (input.numerator.scale input.scale) (clearingDegree input order))))
    (jetPower jet input.denominatorExponent)

/-- The actual cap parameter substitutes the original reciprocal coordinate power and its Jacobian factor. -/
@[expose] def parameterTable (input : OddPowerDifferential curve.polynomial) (order : Nat)
    (jet : CoefficientPolynomial) : CoefficientPolynomial :=
  match curve.degreeShape with
  | .odd _ => Arithmetic.scale 2 ⟨Infinity.evenCoefficients (reciprocalTable input order jet).coefficients⟩
  | .even _ => reciprocalTable input order jet

/-- The normalized cap coefficient at the logarithmic pivot of the retained finite table. -/
@[expose] def logarithmicCoefficient (input : OddPowerDifferential curve.polynomial) (order : Nat)
    (jet : CoefficientPolynomial) : Canonical :=
  Coefficient.coefficient (parameterTable input order jet) (parameterPole input order - 1)

/-- The original finite cap substitution reads its exact scaled reciprocal product. -/
theorem parameterTable_eval (input : OddPowerDifferential curve.polynomial) (order : Nat)
    (jet : CoefficientPolynomial) (parameter : Canonical) :
    Evaluation.eval (parameterTable input order jet) parameter =
      (degree curve : Canonical) *
        (-(Reciprocal.padded (input.numerator.scale input.scale) (clearingDegree input order)).eval
          (point curve parameter)) * Evaluation.eval jet (point curve parameter) ^ input.denominatorExponent := by
  have evaluated : Evaluation.eval (parameterTable input order jet) parameter =
      (degree curve : Canonical) * Evaluation.eval (reciprocalTable input order jet) (point curve parameter) := by
    cases shape : curve.degreeShape with
    | odd _ =>
        rewrite [parameterTable, shape, Evaluation.eval_scale]
        change 2 * Evaluation.evalCoeffs
          (Infinity.evenCoefficients (reciprocalTable input order jet).coefficients) parameter = _
        rewrite [Infinity.evalCoeffs_evenCoefficients, Infinity.evenHorner_eq_evalCoeffs]
        simp only [point, degree, HyperellipticReciprocal.originOrder, shape, -eq_self, -iff_self]
        rfl
    | even _ =>
        rewrite [parameterTable, shape]
        simp only [point, degree, HyperellipticReciprocal.originOrder, shape, -eq_self, -iff_self]
        change _ = (1 : Canonical) * Evaluation.eval (reciprocalTable input order jet) (parameter ^ 1)
        rewrite [pow_one, one_mul]
        rfl
  rewrite [evaluated, reciprocalTable, Evaluation.eval_mul, Evaluation.eval_scale, fromDense_eval, jetPower_eval]
  ring1

/-- The original ramified cap has zero logarithmic coefficient at every retained odd power and padding order. -/
theorem logarithmicCoefficient_odd (input : OddPowerDifferential curve.polynomial) (order : Nat)
    (jet : CoefficientPolynomial) (odd : curve.polynomial.natDegree = 2 * genus + 1) :
    logarithmicCoefficient input order jet = 0 := by
  cases shape : curve.degreeShape with
  | odd degreeProof =>
      have pivot : parameterPole input order - 1 = 2 * (order + input.denominatorPairs) + 1 := by
        rewrite [parameterPole, jetOrder, degree, HyperellipticReciprocal.originOrder, shape]
        change 2 * (order + 1 * input.denominatorPairs + 1) - 1 = _
        omega0
      rewrite [logarithmicCoefficient, parameterTable, shape, pivot, Arithmetic.coefficient_scale]
      change 2 * Coefficient.coefficientList
        (Infinity.evenCoefficients (reciprocalTable input order jet).coefficients)
          (2 * (order + input.denominatorPairs) + 1) = 0
      rewrite [Infinity.evenCoefficients_odd, mul_zero]
      rfl
  | even even =>
      exact False.elim ((Nat.ne_of_lt (Nat.lt_succ_self (2 * genus + 1))) (odd.symm.trans even))

/-- The even original simple-denominator pivot reads the same computed infinity functional on the scaled numerator.

The supplied degree count is the actual bound from a finite numerator
reduction. The genus jet is the same retained table used by the basis
kernel and its exact obstruction test.
-/
theorem logarithmicCoefficient_even_reduced (input : OddPowerDifferential curve.polynomial)
    (even : curve.polynomial.natDegree = 2 * genus + 2) (pairs : input.denominatorPairs = 0)
    (jet : InfinityCoefficients.Jet curve)
    (small : (input.numerator.scale input.scale).degreeCount ≤ 2 * genus + 1) :
    logarithmicCoefficient input genus jet.val =
      -Basis.infinityCoefficient curve jet (input.numerator.scale input.scale) := by
  cases shape : curve.degreeShape with
  | odd odd =>
      exact False.elim ((Nat.ne_of_lt (Nat.lt_succ_self (2 * genus + 1))) (odd.symm.trans even))
  | even degreeProof =>
      let numerator := input.numerator.scale input.scale
      let polynomial := Reciprocal.padded numerator (2 * genus)
      let principal := jet.principal polynomial 1
      have pivot : parameterPole input genus - 1 = genus := by
        rewrite [parameterPole, jetOrder, degree, HyperellipticReciprocal.originOrder, shape]
        change 1 * (genus + 0 * input.denominatorPairs + 1) - 1 = _
        omega0
      have clearing : clearingDegree input genus = 2 * genus := by
        rewrite [clearingDegree, OddPowerDifferential.denominatorExponent, pairs]
        omega0
      have exponent : input.denominatorExponent = 1 := by
        rewrite [OddPowerDifferential.denominatorExponent, pairs]
        rfl
      have originalJet : CoefficientwiseEqual (jetPower jet.val 1) jet.val := by
        apply coefficientwise_of_eval_eq
        intro point
        rewrite [jetPower_eval, pow_one]
        rfl
      have reading := InfinityCoefficients.Jet.Principal.even_coefficient curve jet numerator 1 small
        ⟨polynomial, rfl⟩ principal
      rewrite [logarithmicCoefficient, parameterTable, shape, pivot, reciprocalTable, clearing, exponent,
        Arithmetic.coefficientwise_mul (Coefficient.coefficientwise_refl _) originalJet,
        Basis.infinityCoefficient, shape]
      rewrite [principal.property, neg_mul, one_mul] at reading
      exact reading

end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives.OddPower

end
