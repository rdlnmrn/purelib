module

public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients
public import Purelib.Curves.Hyperelliptic.Differentials.OddPower.Derivative
import Purelib.Algebra.NatCast
import Purelib.Data.Gaussian.Field
import Purelib.Polynomial.Dense.Gaussian.Reciprocal.Padded
import Purelib.Polynomial.Dense.Power
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # Finite reciprocal coefficients of exact affine differentials -/

public section

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients

open Purelib.Algebra
open Purelib.Algebra.FiniteSum
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Basic (OddPowerDifferential)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Polynomial.Ascending.Gaussian.Arithmetic
open Purelib.Polynomial.Ascending.Gaussian.Coefficient (coefficient CoefficientwiseEqual EqualBelow)
open Purelib.Polynomial.Ascending.Gaussian.Dense.Evaluation
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Basic.DensePolynomial (eval_mul eval_normalize eval_scale eval_sub)
open Purelib.Polynomial.Dense.Gaussian

variable {genus : Nat}

/-- The normalized logarithmic coefficient of a numerator cleared over the cube of the original ordinate.

For an even curve of degree `2g+2`, padding to degree `3g+2+order`
places the logarithmic coefficient at the displayed order. The
inverse-root cache must be valid through that order for geometric readback.
-/
@[expose] def tripleCoefficient (genus order : Nat) (jet : CoefficientPolynomial)
    (numerator : DensePolynomial Canonical) : Canonical :=
  coefficient (mul (fromDense (Reciprocal.padded numerator (3 * genus + 2 + order)))
    (mul (mul jet jet) jet)) order

/-- Evaluate the derivative of a product of the original ascending tables. -/
private theorem eval_derivative_product (left right : CoefficientPolynomial) (point : Canonical) :
    Evaluation.eval (Derivative.derivative (mul left right)) point =
      Evaluation.eval (Derivative.derivative left) point * Evaluation.eval right point +
        Evaluation.eval left point * Evaluation.eval (Derivative.derivative right) point := by
  have rule := Evaluation.eval_eq_of_coefficientwise
    (Derivative.derivative_mul left right) point
  rewrite [Evaluation.eval_add, Evaluation.eval_mul, Evaluation.eval_mul] at rule
  exact rule

/-- The reciprocal polynomial obtained by clearing the derivative of an odd ordinate power. -/
private def reciprocalDerivative (reversed radicand : CoefficientPolynomial)
    (order : Nat) (exponent : Canonical) :
    CoefficientPolynomial :=
  add (scale (2 * (order : Canonical)) (mul reversed radicand)) (shift (add
    (scale (-2) (mul (Derivative.derivative reversed) radicand))
    (scale exponent (mul reversed (Derivative.derivative radicand)))))

/-- Read the original dense power of one retained ascending table in the ascending representation. -/
private theorem eval_powerTable (jet : CoefficientPolynomial) (exponent : Nat) (point : Canonical) :
    Evaluation.eval (fromDense (Dense.Power.power (toDense jet) exponent)) point =
      Evaluation.eval jet point ^ exponent := by
  rewrite [fromDense_eval, Dense.Power.eval_power, toDense_eval]
  rfl

/-- The derivative reading of a positive power of the original ascending table. -/
private theorem eval_derivative_powerTable (jet : CoefficientPolynomial) (power : Nat) (point : Canonical) :
    Evaluation.eval (Derivative.derivative (fromDense (Dense.Power.power (toDense jet) (power + 1)))) point =
      ((power : Canonical) + 1) * Evaluation.eval jet point ^ power *
        Evaluation.eval (Derivative.derivative jet) point := by
  have converted := (toDense_derivative (fromDense (Dense.Power.power (toDense jet) (power + 1))) point).symm
  rewrite [toDense_fromDense] at converted
  unfold GCD.derivative at converted
  exact converted.trans (by rewrite [Dense.Power.eval_derivative_power_succ, toDense_eval, ← toDense_derivative]; rfl)

/-- At the logarithmic pivot the cleared derivative loses its full weight. -/
private theorem reciprocalDerivative_zero {radicand jet : CoefficientPolynomial} {order : Nat}
    (specification : InverseSquareRoot.Specification radicand order jet)
    (reversed : CoefficientPolynomial) (power : Nat) :
    coefficient (mul (reciprocalDerivative reversed radicand order ((power : Canonical) + 1))
      (fromDense (Dense.Power.power (toDense jet) (power + 3)))) order = 0 := by
  let primitive := mul reversed (fromDense (Dense.Power.power (toDense jet) (power + 1)))
  let framed := add (scale (2 * (order : Canonical)) primitive)
    (scale (-2) (shift (Derivative.derivative primitive)))
  let normalization := InverseSquareRoot.product radicand jet
  let equation := InverseSquareRoot.equation radicand jet
  let factor := scale ((power : Canonical) + 1)
    (mul reversed (fromDense (Dense.Power.power (toDense jet) (power + 2))))
  have identity : CoefficientwiseEqual
      (mul (reciprocalDerivative reversed radicand order ((power : Canonical) + 1))
        (fromDense (Dense.Power.power (toDense jet) (power + 3))))
      (add (mul normalization framed) (shift (mul equation factor))) := by
    apply coefficientwise_of_eval_eq
    intro point
    dsimp only [reciprocalDerivative, normalization, framed, equation, factor, primitive,
      InverseSquareRoot.product, InverseSquareRoot.equation]
    simp only [Evaluation.eval_add, Evaluation.eval_mul, Evaluation.eval_scale, Evaluation.eval_shift,
      eval_derivative_product, eval_derivative_powerTable, eval_powerTable, pow_succ, -eq_self, -iff_self]
    ring1
  have framedZero : coefficient framed order = 0 := by
    dsimp only [framed]
    rewrite [coefficient_add, coefficient_scale, coefficient_scale]
    cases order with
    | zero => rewrite [Nat.cast_zero, coefficient_shift_zero]; ring1
    | succ previous =>
      rewrite [coefficient_shift_succ, Derivative.coefficient_derivative]
      ring1
  have normalizedZero : coefficient (mul normalization framed) order = 0 := by
    have replaced : coefficient (mul normalization framed) order =
        coefficient (mul (Ascending.Gaussian.Basic.constant (coefficient radicand 0)) framed) order := by
      rewrite [coefficient_mul, coefficient_mul]
      apply Prefix.prefixSum_congr
      intro index indexBound
      exact congrArg (fun value : Canonical => value * coefficient framed (order - index))
        (specification.product_truncation index indexBound)
    rewrite [replaced, coefficient_mul, Prefix.prefixSum_succ]
    change coefficient radicand 0 * coefficient framed (order - 0) + _ = 0
    rewrite [Nat.sub_zero, framedZero, mul_zero, zero_add]
    exact (Prefix.prefixSum_congr order _ _ (fun index _ => by
      change (0 : Canonical) * coefficient framed (order - (index + 1)) = 0
      exact zero_mul _)).trans (Prefix.prefixSum_zero_values order)
  have equationZero : coefficient (shift (mul equation factor)) order = 0 := by
    cases order with
    | zero => rfl
    | succ previous =>
      rewrite [coefficient_shift_succ, coefficient_mul]
      exact (Prefix.prefixSum_congr (previous + 1) _ _ (fun index bound => by
        dsimp only [equation]
        rewrite [InverseSquareRoot.equation_coefficient,
          specification.2.2 (index + 1) (Nat.zero_lt_succ index) (by omega0), zero_mul]
        rfl)).trans (Prefix.prefixSum_zero_values (previous + 1))
  rewrite [identity order, coefficient_add, normalizedZero, equationZero]
  ring1

/-- Divide the cleared padded derivative identity by its original nonzero coordinate. -/
private theorem padded_derivative_value (polynomial : DensePolynomial Canonical) (degree : Nat)
    (bound : polynomial.natDegree ≤ degree) (positive : 0 < degree) (point : Canonical)
    (nonzero : point ≠ 0) :
    point ^ (degree - 1) * (Dense.Derivative.derivative polynomial).eval point⁻¹ =
      (degree : Canonical) * (Reciprocal.padded polynomial degree).eval point -
        point * (Dense.Derivative.derivative (Reciprocal.padded polynomial degree)).eval point := by
  have power : point ^ (degree - 1) * point = point ^ degree := by
    rewrite [← pow_succ, show degree - 1 + 1 = degree by omega0]
    rfl
  apply Purelib.Data.Gaussian.Field.mul_right_cancel_of_ne nonzero
  have identity := Reciprocal.padded_derivative_identity polynomial degree bound point nonzero
  have rearranged := congrArg (fun value : Canonical => value -
    point ^ 2 * (Dense.Derivative.derivative (Reciprocal.padded polynomial degree)).eval point) identity
  calc
    _ = point ^ degree * (Dense.Derivative.derivative polynomial).eval point⁻¹ := by
      rewrite [← power]
      ring1
    _ = _ := by
      calc
        _ = (point ^ degree * (Dense.Derivative.derivative polynomial).eval point⁻¹ +
            point ^ 2 * (Dense.Derivative.derivative (Reciprocal.padded polynomial degree)).eval point) -
            point ^ 2 * (Dense.Derivative.derivative (Reciprocal.padded polynomial degree)).eval point := by ring1
        _ = _ := rearranged.trans (by ring1)

/-- The original reciprocal table evaluates with the common even degree clearing power. -/
theorem radicand_eval (curve : HyperellipticCurve genus)
    (even : curve.polynomial.natDegree = 2 * genus + 2) (point : Canonical) (nonzero : point ≠ 0) :
    Evaluation.eval (radicand curve) point = point ^ (2 * genus + 2) * curve.polynomial.eval point⁻¹ := by
  rewrite [← toDense_eval, radicand_toDense, ← even]
  exact Reciprocal.reversed_identity curve.polynomial point nonzero

/-- The same reciprocal radicand also retains the original derivative readback. -/
private theorem radicand_derivative_value (curve : HyperellipticCurve genus)
    (even : curve.polynomial.natDegree = 2 * genus + 2) (point : Canonical) (nonzero : point ≠ 0) :
    point ^ (2 * genus + 1) * (Dense.Derivative.derivative curve.polynomial).eval point⁻¹ =
      ((2 * genus + 2 : Nat) : Canonical) * Evaluation.eval (radicand curve) point -
        point * Evaluation.eval (Derivative.derivative (radicand curve)) point := by
  let degree := 2 * genus + 2
  have identity := padded_derivative_value curve.polynomial degree even.le (by omega0) point nonzero
  have derivativePower : degree - 1 = 2 * genus + 1 := by omega0
  have padded : Reciprocal.padded curve.polynomial degree =
      (toDense (radicand curve)).normalize := by
    change DensePolynomial.shift (degree - curve.polynomial.natDegree) (Reciprocal.reversed curve.polynomial) =
      (toDense (radicand curve)).normalize
    rewrite [even]
    change DensePolynomial.shift (degree - degree) _ = _
    rewrite [Nat.sub_self, DensePolynomial.shift_zero_exponent, radicand_toDense]
    rfl
  rewrite [derivativePower, padded, eval_normalize, Dense.Derivative.derivative_normalize,
    toDense_eval] at identity
  have bridge := toDense_derivative (radicand curve) point
  exact identity.trans (congrArg (fun value : Canonical =>
    (degree : Canonical) * Evaluation.eval (radicand curve) point - point * value) bridge)

/-- The cleared original derivative of an odd-power primitive has zero finite reciprocal residue.

The retained spatial derivative supplies its own numerator and odd
denominator power. The common padding can exceed the actual numerator
degree, with the inverse-root specification covering the selected order.
-/
theorem powerCoefficient_exact_zero (curve : HyperellipticCurve genus)
    (even : curve.polynomial.natDegree = 2 * genus + 2)
    {order : Nat} {jet : CoefficientPolynomial}
    (jetSpecification : InverseSquareRoot.Specification (radicand curve) order jet)
    (primitive : OddPowerDifferential curve.polynomial)
    (specification : OddPower.Derivative.Specification curve.polynomial primitive)
    (primitiveBound : primitive.numerator.natDegree ≤ (genus + 1) * primitive.denominatorExponent + order)
    (derivativeBound : specification.differential.numerator.natDegree ≤
      (genus + 1) * (primitive.denominatorExponent + 2) - 1 + order) :
    coefficient (mul
      (fromDense (Reciprocal.padded specification.differential.numerator
        ((genus + 1) * (primitive.denominatorExponent + 2) - 1 + order)))
      (fromDense (Dense.Power.power (toDense jet) (primitive.denominatorExponent + 2)))) order = 0 := by
  let power := 2 * primitive.denominatorPairs
  let degree := (genus + 1) * (power + 1) + order
  let clearance := (genus + 1) * (power + 1 + 2) - 1 + order
  have positiveProduct : 0 < (genus + 1) * (power + 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have degreePositive : 0 < degree := Nat.lt_of_lt_of_le positiveProduct (Nat.le_add_right _ _)
  have exponent : OddPower.Derivative.exponentCoefficient primitive = (power : Canonical) + 1 := by
    rewrite [OddPower.Derivative.exponentCoefficient_eq]
    unfold power
    have two : ((2 : Nat) : Canonical) = 2 := by decide +kernel
    rewrite [NatCast.mul 2 primitive.denominatorPairs, two]
    rfl
  let reversed := fromDense (Reciprocal.padded primitive.numerator degree)
  have cleared : CoefficientwiseEqual
      (fromDense (Reciprocal.padded specification.differential.numerator clearance))
      (reciprocalDerivative reversed (radicand curve) order ((power : Canonical) + 1)) := by
    apply coefficientwise_of_eval_eq_at_nonzero
    intro point nonzero
    have originalPadded := padded_derivative_value primitive.numerator degree primitiveBound
      degreePositive point nonzero
    have curvePadded := radicand_derivative_value curve even point nonzero
    have reversedValue := Reciprocal.padded_identity primitive.numerator degree primitiveBound point nonzero
    have reversedReadback : Evaluation.eval reversed point =
        (Reciprocal.padded primitive.numerator degree).eval point := fromDense_eval _ _
    have curveValue := radicand_eval curve even point nonzero
    have curveDerivative := toDense_derivative reversed point
    rewrite [toDense_fromDense] at curveDerivative
    unfold GCD.derivative at curveDerivative
    have firstPower : clearance = (degree - 1) + (2 * genus + 2) := by
      unfold clearance degree
      rewrite [Nat.mul_add (genus + 1) (power + 1) 2, Nat.mul_comm (genus + 1) 2, Nat.mul_add, Nat.mul_one]
      omega0
    have lastPower : clearance = degree + (2 * genus + 1) := by omega0
    have weight : 2 * (degree : Canonical) -
        ((power : Canonical) + 1) * ((2 * genus + 2 : Nat) : Canonical) = 2 * (order : Canonical) := by
      have two : ((2 : Nat) : Canonical) = 2 := by decide +kernel
      unfold degree
      rewrite [NatCast.add ((genus + 1) * (power + 1)) order, NatCast.mul (genus + 1) (power + 1),
        NatCast.add genus 1, NatCast.add power 1, NatCast.add (2 * genus) 2, NatCast.mul 2 genus, Nat.cast_one, two]
      ring1
    have clearanceBound : specification.differential.numerator.natDegree ≤ clearance := derivativeBound
    rewrite [fromDense_eval, Reciprocal.padded_identity _ _ clearanceBound _ nonzero,
      specification.differential_eq]
    change point ^ clearance * specification.numerator.eval point⁻¹ = _
    rewrite [specification.numerator_eq, specification.numeratorDerivative_eq,
      specification.polynomialDerivative_eq, exponent, eval_sub, eval_scale, eval_scale, eval_mul, eval_mul]
    unfold GCD.derivative
    calc
      _ = 2 * ((point ^ (degree - 1) * (Dense.Derivative.derivative primitive.numerator).eval point⁻¹) *
              (point ^ (2 * genus + 2) * curve.polynomial.eval point⁻¹)) -
          ((power : Canonical) + 1) * (point ^ degree * primitive.numerator.eval point⁻¹) *
            (point ^ (2 * genus + 1) * (Dense.Derivative.derivative curve.polynomial).eval point⁻¹) := by
              have first : point ^ clearance = point ^ (degree - 1) * point ^ (2 * genus + 2) := by
                rewrite [← pow_add]
                exact congrArg (fun power : Nat => point ^ power) firstPower
              have last : point ^ clearance = point ^ degree * point ^ (2 * genus + 1) := by
                rewrite [← pow_add]
                exact congrArg (fun power : Nat => point ^ power) lastPower
              have split (a b : Canonical) : point ^ clearance * (2 * a - ((power : Canonical) + 1) * b) =
                  2 * ((point ^ (degree - 1) * point ^ (2 * genus + 2)) * a) -
                  ((power : Canonical) + 1) * (point ^ degree * point ^ (2 * genus + 1)) * b := by
                rewrite [← first, ← last]
                ring1
              exact (split _ _).trans (by ring1)
      _ = _ := by
        rewrite [originalPadded, curvePadded, ← reversedValue, ← curveValue]
        unfold reciprocalDerivative
        simp only [Evaluation.eval_add, Evaluation.eval_scale, Evaluation.eval_shift, Evaluation.eval_mul,
          ← curveDerivative, -eq_self, -iff_self]
        rewrite [reversedReadback]
        generalize (Reciprocal.padded primitive.numerator degree).eval point = r
        generalize Evaluation.eval (radicand curve) point = q
        calc
          _ = (2 * (degree : Canonical) -
              ((power : Canonical) + 1) * ((2 * genus + 2 : Nat) : Canonical)) * (r * q) +
              point * (-2 * ((Dense.Derivative.derivative
                (Reciprocal.padded primitive.numerator degree)).eval point * q) +
                ((power : Canonical) + 1) *
                  (r * Evaluation.eval (Derivative.derivative (radicand curve)) point)) := by ring1
          _ = _ := by rewrite [weight]; rfl
  exact (coefficientwise_mul cleared (Coefficient.coefficientwise_refl _) order).trans
    (reciprocalDerivative_zero jetSpecification reversed power)

/-- The original cubic coefficient vanishes for an exact derivative over one ordinate. -/
theorem tripleCoefficient_exact_zero (curve : HyperellipticCurve genus)
    (even : curve.polynomial.natDegree = 2 * genus + 2)
    {order : Nat} {jet : CoefficientPolynomial}
    (jetSpecification : InverseSquareRoot.Specification (radicand curve) order jet)
    (primitive : OddPowerDifferential curve.polynomial) (pairZero : primitive.denominatorPairs = 0)
    (specification : OddPower.Derivative.Specification curve.polynomial primitive)
    (primitiveBound : primitive.numerator.natDegree ≤ genus + 1 + order)
    (derivativeBound : specification.differential.numerator.natDegree ≤ 3 * genus + 2 + order) :
    tripleCoefficient genus order jet specification.differential.numerator = 0 := by
  have exponent : primitive.denominatorExponent = 1 := by
    rewrite [OddPowerDifferential.denominatorExponent, pairZero]
    rfl
  have primitiveBound' : primitive.numerator.natDegree ≤ (genus + 1) * primitive.denominatorExponent + order := by
    rewrite [exponent, Nat.mul_one]
    exact primitiveBound
  have clearance : (genus + 1) * (primitive.denominatorExponent + 2) - 1 + order = 3 * genus + 2 + order := by
    rewrite [exponent]
    omega0
  have exactness := powerCoefficient_exact_zero curve even jetSpecification primitive specification primitiveBound'
    (derivativeBound.trans_eq clearance.symm)
  rewrite [clearance, exponent] at exactness
  have cube : CoefficientwiseEqual (mul (mul jet jet) jet) (fromDense (Dense.Power.power (toDense jet) 3)) := by
    apply coefficientwise_of_eval_eq
    intro point
    rewrite [eval_powerTable, Evaluation.eval_mul, Evaluation.eval_mul]
    ring1
  unfold tripleCoefficient
  exact (coefficientwise_mul (Coefficient.coefficientwise_refl _) cube order).trans exactness

end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients

end
