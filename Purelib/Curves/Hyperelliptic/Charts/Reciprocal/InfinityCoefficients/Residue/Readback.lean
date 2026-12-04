module

public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients.Residue
import Purelib.Data.Gaussian.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # Common-denominator readback of even infinity coefficients -/

public section

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients

open Purelib.Algebra.FiniteSum
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Polynomial.Ascending.Gaussian.Arithmetic
open Purelib.Polynomial.Ascending.Gaussian.Coefficient (coefficient CoefficientwiseEqual EqualBelow)
open Purelib.Polynomial.Ascending.Gaussian.Dense.Evaluation
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Basic.DensePolynomial (eval_mul)
open Purelib.Polynomial.Dense.Gaussian

variable {genus : Nat}

/-- Increasing the clearing degree by one shifts all original reciprocal coefficients once. -/
private theorem padded_succ (polynomial : DensePolynomial Canonical) (degree : Nat)
    (bound : polynomial.natDegree ≤ degree) :
    CoefficientwiseEqual (fromDense (Reciprocal.padded polynomial (degree + 1)))
      (shift (fromDense (Reciprocal.padded polynomial degree))) := by
  apply coefficientwise_of_eval_eq_at_nonzero
  intro point nonzero
  rewrite [Evaluation.eval_shift, fromDense_eval, fromDense_eval,
    Reciprocal.padded_identity polynomial (degree + 1) (by omega0) point nonzero,
    Reciprocal.padded_identity polynomial degree bound point nonzero, pow_succ]
  ring1

/-- Increasing the common padding and coefficient index by the same amount preserves product readback. -/
theorem padding_readback (polynomial : DensePolynomial Canonical) {degree : Nat}
    (bound : polynomial.natDegree ≤ degree) (factor : CoefficientPolynomial) (index : Nat) :
    ∀ offset, coefficient (mul (fromDense (Reciprocal.padded polynomial (degree + offset))) factor)
      (index + offset) = coefficient (mul (fromDense (Reciprocal.padded polynomial degree)) factor) index
  | 0 => rfl
  | offset + 1 => by
      have raised := padded_succ polynomial (degree + offset) (by omega0)
      change coefficient (mul (fromDense (Reciprocal.padded polynomial (degree + offset + 1))) factor)
        (index + offset + 1) = _
      rewrite [coefficientwise_mul raised (Coefficient.coefficientwise_refl factor) _,
        coefficient_mul_shift_succ]
      exact padding_readback polynomial bound factor index offset

/-- Multiplying two pairs of tables with matching low coefficients preserves that prefix. -/
theorem multiply_prefix {count : Nat} {left left' right right' : CoefficientPolynomial}
    (sameLeft : EqualBelow count left left') (sameRight : EqualBelow count right right') :
    EqualBelow count (mul left right) (mul left' right') := by
  intro degree small
  rewrite [coefficient_mul, coefficient_mul]
  apply Prefix.prefixSum_congr
  intro index inside
  rewrite [sameLeft index (by omega0), sameRight (degree - index) (by omega0)]
  rfl

/-- Prefix agreement of the right factors preserves the indicated convolution entry. -/
private theorem multiply_prefix_right {left right : CoefficientPolynomial}
    (factor : CoefficientPolynomial) (index : Nat) (same : EqualBelow (index + 1) left right) :
    coefficient (mul factor left) index = coefficient (mul factor right) index := by
  exact multiply_prefix (fun _ _ => rfl) same index (Nat.lt_succ_self index)

/-- A factor agreeing with a constant through the pivot contributes only that constant. -/
theorem coefficient_mul_constant_prefix {left : CoefficientPolynomial} {index : Nat} {value : Canonical}
    (agreement : EqualBelow (index + 1) left (Ascending.Gaussian.Basic.constant value))
    (right : CoefficientPolynomial) :
    coefficient (mul left right) index = value * coefficient right index := by
  rewrite [coefficient_mul_comm, multiply_prefix_right right index agreement,
    coefficient_mul_comm, coefficient_mul, Prefix.prefixSum_succ]
  change value * coefficient right (index - 0) + _ = _
  have tail : Prefix.prefixSum index (fun degree =>
      coefficient (Ascending.Gaussian.Basic.constant value) (degree + 1) *
        coefficient right (index - (degree + 1))) = 0 :=
    (Prefix.prefixSum_congr index _ _ (fun _ _ => zero_mul _)).trans (Prefix.prefixSum_zero_values index)
  rewrite [Nat.sub_zero, tail, add_zero]
  rfl

/-- Multiplying the original normalized inverse-root square uses its constant through the certified order. -/
theorem normalization_readback {radicand table : CoefficientPolynomial} {order : Nat}
    (specification : InverseSquareRoot.Specification radicand order table)
    (factor : CoefficientPolynomial) :
    coefficient (mul (InverseSquareRoot.product radicand table) factor) order =
      coefficient radicand 0 * coefficient factor order :=
  coefficient_mul_constant_prefix specification.product_truncation factor

/-- The simple-denominator principal product reads the actual normalized infinity functional. -/
private theorem original_simple_readback (curve : HyperellipticCurve genus) (jet : Jet curve)
    (numerator : DensePolynomial Canonical) (bound : numerator.degreeCount ≤ 2 * genus + 1) :
    coefficient (mul (fromDense (Reciprocal.padded numerator (2 * genus))) jet.val) genus =
      evenFunctional curve jet (toVector (2 * genus + 1) (fromDense numerator.normalize)) := by
  let reversed := Reciprocal.padded numerator (2 * genus)
  let principal := jet.principal reversed (-1)
  have reading := Jet.Principal.even_coefficient curve jet numerator (-1) bound ⟨reversed, rfl⟩ principal
  have doubleNeg : -(-1 : Canonical) = 1 := by decide +kernel
  rewrite [principal.property, coefficient_mul_scale_left, doubleNeg, one_mul, one_mul] at reading
  exact reading

/-- An extended even simple-denominator product reads the original retained genus functional.

Extra padding shifts the selected pivot by the same amount. Only the
original prefix of the inverse-root table contributes to that pivot.
-/
theorem simpleCoefficient_readback (curve : HyperellipticCurve genus) (jet : Jet curve)
    {order : Nat} {table : CoefficientPolynomial} (largeEnough : genus ≤ order)
    (agreement : EqualBelow (genus + 1) table jet.val)
    (numerator : DensePolynomial Canonical) (small : numerator.degreeCount ≤ 2 * genus + 1) :
    coefficient (mul (fromDense (Reciprocal.padded numerator (genus + order))) table) order =
      evenFunctional curve jet (toVector (2 * genus + 1) (fromDense numerator.normalize)) := by
  have degreeBound : numerator.natDegree ≤ 2 * genus := by
    change numerator.degreeCount - 1 ≤ _
    omega0
  have raised := padding_readback numerator degreeBound table genus (order - genus)
  rewrite [show genus + (order - genus) = order by omega0,
    show 2 * genus + (order - genus) = genus + order by omega0] at raised
  exact raised.trans ((multiply_prefix_right _ genus agreement).trans
    (original_simple_readback curve jet numerator small))

/-- Clearing one original radicand factor preserves the simple infinity coefficient up to its nonzero constant.

The original low inverse-root table is retained for the final functional.
The extended table supplies only the coefficient bound for the shared
clearing order and agrees with that same original table through genus.
-/
theorem tripleCoefficient_mul_radicand (curve : HyperellipticCurve genus)
    (even : curve.polynomial.natDegree = 2 * genus + 2) (jet : Jet curve)
    {order : Nat} {table : CoefficientPolynomial} (largeEnough : genus ≤ order)
    (specification : InverseSquareRoot.Specification (radicand curve) order table)
    (agreement : EqualBelow (genus + 1) table jet.val)
    (numerator : DensePolynomial Canonical) (small : numerator.degreeCount ≤ 2 * genus + 1)
    (bound : (numerator * curve.polynomial).natDegree ≤ 3 * genus + 2 + order) :
    tripleCoefficient genus order table (numerator * curve.polynomial) =
      coefficient (radicand curve) 0 *
        evenFunctional curve jet (toVector (2 * genus + 1) (fromDense numerator.normalize)) := by
  let reversed := fromDense (Reciprocal.padded numerator (genus + order))
  let reciprocal := radicand curve
  have degreeBound : numerator.natDegree ≤ 2 * genus := by
    change numerator.degreeCount - 1 ≤ _
    omega0
  have clearing : CoefficientwiseEqual
      (fromDense (Reciprocal.padded (numerator * curve.polynomial) (3 * genus + 2 + order)))
      (mul reversed reciprocal) := by
    apply coefficientwise_of_eval_eq_at_nonzero
    intro point nonzero
    have curveValue : Evaluation.eval reciprocal point =
        point ^ (2 * genus + 2) * curve.polynomial.eval point⁻¹ := by
      change Evaluation.eval (radicand curve) point = _
      rewrite [← toDense_eval, radicand_toDense, ← even]
      exact Reciprocal.reversed_identity curve.polynomial point nonzero
    unfold reversed
    rewrite [fromDense_eval, Reciprocal.padded_identity _ _ bound _ nonzero,
      eval_mul, Evaluation.eval_mul, fromDense_eval, curveValue,
      Reciprocal.padded_identity numerator (genus + order) (by omega0) point nonzero]
    rewrite [show 3 * genus + 2 + order = (genus + order) + (2 * genus + 2) by omega0, pow_add]
    ring1
  have rearranged : CoefficientwiseEqual
      (mul (mul reversed reciprocal) (mul (mul table table) table))
      (mul (InverseSquareRoot.product reciprocal table) (mul reversed table)) := by
    apply coefficientwise_of_eval_eq
    intro point
    unfold InverseSquareRoot.product
    simp only [Evaluation.eval_mul, -eq_self, -iff_self]
    ring1
  unfold tripleCoefficient
  rewrite [coefficientwise_mul clearing (Coefficient.coefficientwise_refl _) order, rearranged order,
    normalization_readback specification, simpleCoefficient_readback curve jet largeEnough agreement numerator small]
  rfl

/-- The finite cubic-denominator residue is unchanged by extra padding and jet entries.

The genus-order table suffices for a numerator of degree at most `4g+2`.
Additional orders and matching coefficients give the same scalar.
-/
theorem tripleCoefficient_eq_genus (genus order : Nat) (largeEnough : genus ≤ order)
    (table original : CoefficientPolynomial) (agreement : EqualBelow (genus + 1) table original)
    (numerator : DensePolynomial Canonical) (bound : numerator.natDegree ≤ 4 * genus + 2) :
    tripleCoefficient genus order table numerator = tripleCoefficient genus genus original numerator := by
  let clearance := 3 * genus + 2 + genus
  have initialBound : numerator.natDegree ≤ clearance := by unfold clearance; omega0
  have cubeAgreement : EqualBelow (genus + 1) (mul (mul table table) table) (mul (mul original original) original) := by
    exact multiply_prefix (multiply_prefix agreement agreement) agreement
  have raised := padding_readback numerator initialBound (mul (mul table table) table) genus (order - genus)
  have raisedIndex : genus + (order - genus) = order := by omega0
  have raisedDegree : clearance + (order - genus) = 3 * genus + 2 + order := by unfold clearance; omega0
  rewrite [raisedIndex, raisedDegree] at raised
  unfold tripleCoefficient
  exact raised.trans (multiply_prefix_right _ genus cubeAgreement)

end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients

end
