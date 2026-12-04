module

public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives.Laurent.OddPower.Expansion
import Purelib.Algebra.Field.ExplicitField
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients.Residue
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients.Residue.Readback
public import Purelib.Curves.Hyperelliptic.Differentials.OddPower.Reduction
import Purelib.Polynomial.Ascending.Gaussian.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Reciprocal
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # The signed logarithmic pivot in the original cap Laurent expansion -/

public section

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives.OddPower

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal
open Purelib.Curves.Hyperelliptic.Differentials
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Basic (OddPowerDifferential)
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Reduction (Preparation Step)
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Reduction.Numerator (Reduced)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Polynomial.Ascending.Gaussian.Coefficient (CoefficientwiseEqual EqualBelow)
open Purelib.Polynomial.Ascending.Gaussian.Dense.Evaluation
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Basic.DensePolynomial

variable {genus : Nat} {curve : HyperellipticCurve genus}

/-- The finite Laurent table records the entire logarithmic term between its primitive and literal regular tail.

This is the original finite reciprocal primitive operation at the computed
pole order. The scalar sheet factor in `pullback_expansion` applies to all
three terms; its regular correction requires no inverse cap parameter.
-/
theorem parameterTable_split (input : OddPowerDifferential curve.polynomial) (order : Nat)
    (jet : CoefficientPolynomial)
    (primitive : Antiderivative.ReciprocalPrimitive (parameterTable input order jet) (parameterPole input order - 1))
    (parameter : Canonical) (nonzero : parameter ≠ 0) :
    Evaluation.eval (parameterTable input order jet) parameter * (parameter ^ parameterPole input order)⁻¹ =
      primitive.derivativeValue parameter + logarithmicCoefficient input order jet * parameter⁻¹ +
        Evaluation.eval (Arithmetic.divideByPower (parameterPole input order) (parameterTable input order jet))
          parameter := by
  have positive : 0 < parameterPole input order := by
    change 0 < (HyperellipticReciprocal.originOrder curve + 1) * (jetOrder input order + 1)
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have restored : parameterPole input order - 1 + 1 = parameterPole input order := by omega0
  have split := primitive.split parameter nonzero
  rewrite [restored] at split
  exact split

/-- Padded reversal of the original scaled numerator reads its scalar outside the same finite table. -/
private theorem padded_scale_coefficient (numerator : DensePolynomial Canonical) (scale : Canonical)
    (degree : Nat) (bound : numerator.natDegree ≤ degree) :
    CoefficientwiseEqual (fromDense (Reciprocal.padded (numerator.scale scale) degree))
      (Arithmetic.scale scale (fromDense (Reciprocal.padded numerator degree))) := by
  have scaledDegree : (numerator.scale scale).natDegree ≤ degree := by
    have count := (degreeCount_le_coeffs_length (numerator.scale scale)).trans
      (coeffs_length_scale_le scale numerator)
    exact (Nat.sub_le_sub_right count 1).trans bound
  apply coefficientwise_of_eval_eq_at_nonzero
  intro point nonzero
  rewrite [fromDense_eval, Evaluation.eval_scale, fromDense_eval,
    Reciprocal.padded_identity _ _ scaledDegree point nonzero,
    Reciprocal.padded_identity _ _ bound point nonzero, eval_scale]
  ring1

/-- The original even cubic-denominator Laurent pivot reads the signed finite residue of the same numerator.

The finite residue uses the retained padding order and inverse-root table.
The minus sign is the original reciprocal-coordinate Jacobian, and the
differential's actual scale is included before taking the coefficient.
-/
theorem logarithmicCoefficient_even_triple (input : OddPowerDifferential curve.polynomial)
    (even : curve.polynomial.natDegree = 2 * genus + 2) (pairs : input.denominatorPairs = 1)
    (order : Nat) (jet : CoefficientPolynomial) (bound : input.numerator.natDegree ≤ 3 * genus + 2 + order) :
    logarithmicCoefficient input order jet =
      -(input.scale * InfinityCoefficients.tripleCoefficient genus order jet input.numerator) := by
  cases shape : curve.degreeShape with
  | odd odd =>
      exact False.elim ((Nat.ne_of_lt (Nat.lt_succ_self (2 * genus + 1))) (odd.symm.trans even))
  | even _ =>
      let clearance := 3 * genus + 2 + order
      have coefficient := padded_scale_coefficient input.numerator input.scale clearance bound
      have cube : CoefficientwiseEqual (jetPower jet 3) (Arithmetic.mul (Arithmetic.mul jet jet) jet) := by
        apply coefficientwise_of_eval_eq
        intro point
        rewrite [jetPower_eval, Evaluation.eval_mul, Evaluation.eval_mul]
        ring1
      have exponent : input.denominatorExponent = 3 := by
        rewrite [OddPowerDifferential.denominatorExponent, pairs]
        rfl
      have clearing : clearingDegree input order = clearance := by
        rewrite [clearingDegree, exponent]
        unfold clearance
        omega0
      have pivot : parameterPole input order - 1 = order := by
        rewrite [parameterPole, jetOrder, degree, HyperellipticReciprocal.originOrder, shape]
        change 1 * (order + 0 * input.denominatorPairs + 1) - 1 = _
        omega0
      have comparison := Arithmetic.coefficientwise_mul (Arithmetic.coefficientwise_scale (-1) coefficient)
        cube order
      rewrite [Arithmetic.coefficient_mul_scale_left, Arithmetic.coefficient_mul_scale_left,
        Arithmetic.coefficient_mul_scale_left] at comparison
      rewrite [logarithmicCoefficient, parameterTable, shape, pivot, reciprocalTable, clearing, exponent,
        Arithmetic.coefficient_mul_scale_left]
      unfold InfinityCoefficients.tripleCoefficient
      exact comparison.trans (by ring1)

/-- Read the original reversed numerator, furnished with its actual scale and inverse-root power. -/
private theorem reciprocalTable_eval_nonzero (input : OddPowerDifferential curve.polynomial)
    (order : Nat) (jet : CoefficientPolynomial) (bound : input.numerator.natDegree ≤ clearingDegree input order)
    (point : Canonical) (nonzero : point ≠ 0) :
    Evaluation.eval (reciprocalTable input order jet) point =
      -(input.scale * input.numerator.eval point⁻¹) *
        (point ^ clearingDegree input order * Evaluation.eval jet point ^ input.denominatorExponent) := by
  have scaled := padded_scale_coefficient input.numerator input.scale (clearingDegree input order) bound
  rewrite [reciprocalTable, Evaluation.eval_mul, Evaluation.eval_scale,
    Evaluation.eval_eq_of_coefficientwise scaled, Evaluation.eval_scale, fromDense_eval,
    Reciprocal.padded_identity _ _ bound point nonzero, jetPower_eval]
  ring1

/-- Read the even logarithmic pivot directly in the same reciprocal table. -/
private theorem logarithmicCoefficient_even (even : curve.polynomial.natDegree = 2 * genus + 2)
    (input : OddPowerDifferential curve.polynomial) (order : Nat) (jet : CoefficientPolynomial) :
    logarithmicCoefficient input order jet = Coefficient.coefficient (reciprocalTable input order jet) order := by
  cases shape : curve.degreeShape with
  | odd degree =>
      exact False.elim ((Nat.ne_of_lt (Nat.lt_succ_self (2 * genus + 1))) (degree.symm.trans even))
  | even _ =>
      have pivot : parameterPole input order - 1 = order := by
        rewrite [parameterPole, jetOrder, degree, HyperellipticReciprocal.originOrder, shape]
        change 1 * (order + 0 * input.denominatorPairs + 1) - 1 = _
        omega0
      rewrite [logarithmicCoefficient, parameterTable, shape, pivot]
      rfl

/-- Increasing the common ordinate exponent by two adds exactly the original even degree to the reciprocal padding. -/
private theorem clearingDegree_add_pair (input : OddPowerDifferential curve.polynomial) (order : Nat) :
    clearingDegree input order + (2 * genus + 2) =
      (genus + 1) * (input.denominatorExponent + 2) - 1 + order := by
  have exponentPositive : 0 < input.denominatorExponent := by
    change 0 < 2 * input.denominatorPairs + 1
    exact Nat.succ_pos _
  have productPositive := Nat.mul_pos (Nat.succ_pos genus) exponentPositive
  have doubled : (genus + 1) * 2 = 2 * genus + 2 := by
    rewrite [Nat.mul_comm (genus + 1) 2, Nat.mul_add, Nat.mul_one]
    rfl
  unfold clearingDegree
  rewrite [Nat.mul_add (genus + 1) input.denominatorExponent 2, doubled]
  have shift (amount extra index : Nat) (positive : 0 < amount) :
      amount - 1 + index + extra = amount + extra - 1 + index := by omega0
  exact shift _ _ _ productPositive

/-- Lift the original lower-denominator table using the normalized inverse-root square. -/
private theorem lifted_reciprocalTable_eval (even : curve.polynomial.natDegree = 2 * genus + 2)
    (input : OddPowerDifferential curve.polynomial)
    (order : Nat) (jet : CoefficientPolynomial) (bound : input.numerator.natDegree ≤ clearingDegree input order)
    (point : Canonical) (nonzero : point ≠ 0) :
    Evaluation.eval (Arithmetic.mul
      (InverseSquareRoot.product (InfinityCoefficients.radicand curve) jet)
      (reciprocalTable input order jet)) point =
      -(input.scale * input.numerator.eval point⁻¹ * curve.polynomial.eval point⁻¹) *
        (point ^ ((genus + 1) * (input.denominatorExponent + 2) - 1 + order) *
          Evaluation.eval jet point ^ (input.denominatorExponent + 2)) := by
  rewrite [Evaluation.eval_mul, InverseSquareRoot.product, Evaluation.eval_mul, Evaluation.eval_mul,
    InfinityCoefficients.radicand_eval curve even point nonzero,
    reciprocalTable_eval_nonzero input order jet bound point nonzero,
    ← clearingDegree_add_pair input order, pow_add point (clearingDegree input order) (2 * genus + 2),
    pow_add (Evaluation.eval jet point) input.denominatorExponent 2]
  have square : Evaluation.eval jet point ^ 2 = Evaluation.eval jet point * Evaluation.eval jet point := by
    rewrite [pow_succ, pow_one]
    rfl
  rewrite [square]
  ring1

/-- The original even cap has zero logarithmic coefficient for any retained odd-power derivative.

The inverse-root table is valid through the displayed order. The degree
bounds admit the actual primitive and its stored spatial derivative in the
same reciprocal clearing. The actual derivative scale is included.
-/
theorem logarithmicCoefficient_even_derivative_zero
    (even : curve.polynomial.natDegree = 2 * genus + 2)
    {order : Nat} {jet : CoefficientPolynomial}
    (jetSpecification : InverseSquareRoot.Specification (InfinityCoefficients.radicand curve) order jet)
    (primitive : OddPowerDifferential curve.polynomial)
    (specification : Differentials.OddPower.Derivative.Specification curve.polynomial primitive)
    (primitiveBound : primitive.numerator.natDegree ≤ (genus + 1) * primitive.denominatorExponent + order)
    (derivativeBound : specification.differential.numerator.natDegree ≤
      clearingDegree specification.differential order) :
    logarithmicCoefficient specification.differential order jet = 0 := by
  let input := specification.differential
  have exactBound : input.numerator.natDegree ≤ (genus + 1) * (primitive.denominatorExponent + 2) - 1 + order := by
    have clearance := derivativeBound
    rewrite [clearingDegree, specification.differential_exponent] at clearance
    exact clearance
  have exactness := InfinityCoefficients.powerCoefficient_exact_zero curve even jetSpecification primitive
    specification primitiveBound exactBound
  have coefficient := padded_scale_coefficient input.numerator input.scale (clearingDegree input order) derivativeBound
  change logarithmicCoefficient input order jet = 0
  rewrite [logarithmicCoefficient_even even, reciprocalTable]
  have scaled := Arithmetic.coefficientwise_mul (Arithmetic.coefficientwise_scale (-1) coefficient)
    (Coefficient.coefficientwise_refl (jetPower jet input.denominatorExponent)) order
  rewrite [Arithmetic.coefficient_mul_scale_left, Arithmetic.coefficient_mul_scale_left] at scaled
  rewrite [Arithmetic.coefficient_mul_scale_left]
  refine scaled.trans ?_
  have pivotZero :
      Coefficient.coefficient (Arithmetic.mul (fromDense (Reciprocal.padded input.numerator
        (clearingDegree input order))) (jetPower jet input.denominatorExponent)) order = 0 := by
    change Coefficient.coefficient (Arithmetic.mul
      (fromDense (Reciprocal.padded specification.differential.numerator
        (clearingDegree specification.differential order)))
      (jetPower jet specification.differential.denominatorExponent)) order = 0
    rewrite [clearingDegree, specification.differential_exponent]
    exact exactness
  rewrite [Arithmetic.coefficient_mul_scale_left, pivotZero, mul_zero, mul_zero]
  rfl

/-- One original squarefree lowering step preserves the even cap pivot up to its leading coefficient factor.

The actual input, lower differential and spatial derivative are compared
at one common reciprocal padding. The derivative's original finite
primitive has zero pivot, leaving the coefficient from the unchanged
inverse-root square normalization.
-/
theorem logarithmicCoefficient_even_step
    (even : curve.polynomial.natDegree = 2 * genus + 2)
    {input : OddPowerDifferential curve.polynomial} {pairs order : Nat} {jet : CoefficientPolynomial}
    (step : Step curve.polynomial input pairs)
    (jetSpecification : InverseSquareRoot.Specification (InfinityCoefficients.radicand curve) order jet)
    (inputBound : input.numerator.natDegree ≤ clearingDegree input order)
    (remainderBound : step.remainder.numerator.natDegree ≤ clearingDegree step.remainder order)
    (primitiveBound : step.primitive.numerator.natDegree ≤ (genus + 1) * step.primitive.denominatorExponent + order)
    (derivativeBound : step.specification.differential.numerator.natDegree ≤
      clearingDegree step.specification.differential order) :
    logarithmicCoefficient input order jet =
      Coefficient.coefficient (InfinityCoefficients.radicand curve) 0 *
        logarithmicCoefficient step.remainder order jet := by
  let remainder := step.remainder
  let derivative := step.specification.differential
  let normalized := InverseSquareRoot.product (InfinityCoefficients.radicand curve) jet
  have lowExponent : remainder.denominatorExponent + 2 = input.denominatorExponent :=
    (congrArg (· + 2) step.remainder_exponent).trans step.input_exponent.symm
  have derivativeExponent : derivative.denominatorExponent = input.denominatorExponent :=
    step.specification.differential_exponent.trans step.input_exponent.symm
  have relation : CoefficientwiseEqual (reciprocalTable input order jet)
      (Arithmetic.add (Arithmetic.mul normalized (reciprocalTable remainder order jet))
        (reciprocalTable derivative order jet)) := by
    apply coefficientwise_of_eval_eq_at_nonzero
    intro point nonzero
    rewrite [reciprocalTable_eval_nonzero input order jet inputBound point nonzero,
      Evaluation.eval_add, lifted_reciprocalTable_eval even remainder order jet remainderBound point nonzero,
      reciprocalTable_eval_nonzero derivative order jet derivativeBound point nonzero, lowExponent,
      derivativeExponent, show clearingDegree derivative order = clearingDegree input order from by
        unfold clearingDegree
        rewrite [derivativeExponent]
        rfl]
    rewrite [step.coefficient_eq point⁻¹]
    have padding : (genus + 1) * input.denominatorExponent - 1 + order = clearingDegree input order := rfl
    rewrite [padding]
    ring1
  have normalization := InfinityCoefficients.normalization_readback jetSpecification
    (reciprocalTable remainder order jet)
  have exactness := logarithmicCoefficient_even_derivative_zero even jetSpecification step.primitive
    step.specification primitiveBound derivativeBound
  rewrite [logarithmicCoefficient_even even] at exactness
  rewrite [logarithmicCoefficient_even even input, logarithmicCoefficient_even even step.remainder,
    relation order, Arithmetic.coefficient_add, normalization]
  change _ + Coefficient.coefficient (reciprocalTable derivative order jet) order = _
  rewrite [exactness, add_zero]
  rfl

/-- The original numerator reduction preserves the even logarithmic coefficient.

The same retained inverse-root square lifts both original one-ordinate
coefficients for comparison with the retained derivative. Its nonzero
constant cancels after the exact derivative pivot vanishes.
-/
theorem logarithmicCoefficient_even_numerator
    (even : curve.polynomial.natDegree = 2 * genus + 2)
    {preparation : Preparation curve.polynomial curve.squarefree}
    {input : OddPowerDifferential curve.polynomial} (reduced : Reduced preparation input)
    {order : Nat} {jet : CoefficientPolynomial}
    (jetSpecification : InverseSquareRoot.Specification (InfinityCoefficients.radicand curve) order jet)
    (inputBound : input.numerator.natDegree ≤ clearingDegree input order)
    (remainderBound : reduced.remainder.numerator.natDegree ≤ clearingDegree reduced.remainder order)
    (primitiveBound : reduced.primitive.numerator.natDegree ≤
      (genus + 1) * reduced.primitive.denominatorExponent + order)
    (derivativeBound : reduced.specification.differential.numerator.natDegree ≤
      clearingDegree reduced.specification.differential order) :
    logarithmicCoefficient input order jet = logarithmicCoefficient reduced.remainder order jet := by
  let remainder := reduced.remainder
  let derivative := reduced.specification.differential
  let normalized := InverseSquareRoot.product (InfinityCoefficients.radicand curve) jet
  have inputExponent : input.denominatorExponent = 1 := by
    rewrite [OddPowerDifferential.denominatorExponent, reduced.input_pairs]
    rfl
  have remainderExponent : remainder.denominatorExponent = 1 := by
    change reduced.remainder.denominatorExponent = _
    rewrite [OddPowerDifferential.denominatorExponent, reduced.remainder_pairs]
    rfl
  have derivativeExponent : derivative.denominatorExponent = 3 := by
    change reduced.specification.differential.denominatorExponent = _
    rewrite [reduced.specification.differential_exponent, reduced.primitive_eq]
    rfl
  have relation : CoefficientwiseEqual (Arithmetic.mul normalized (reciprocalTable input order jet))
      (Arithmetic.add (Arithmetic.mul normalized (reciprocalTable remainder order jet))
        (reciprocalTable derivative order jet)) := by
    apply coefficientwise_of_eval_eq_at_nonzero
    intro point nonzero
    rewrite [lifted_reciprocalTable_eval even input order jet inputBound point nonzero,
      Evaluation.eval_add, lifted_reciprocalTable_eval even remainder order jet remainderBound point nonzero,
      reciprocalTable_eval_nonzero derivative order jet derivativeBound point nonzero, clearingDegree,
      inputExponent, remainderExponent, derivativeExponent, reduced.coefficient_eq point⁻¹]
    ring1
  have normalizationInput := InfinityCoefficients.normalization_readback jetSpecification
    (reciprocalTable input order jet)
  have normalizationRemainder := InfinityCoefficients.normalization_readback jetSpecification
    (reciprocalTable remainder order jet)
  have exactness := logarithmicCoefficient_even_derivative_zero even jetSpecification reduced.primitive
    reduced.specification primitiveBound derivativeBound
  rewrite [logarithmicCoefficient_even even] at exactness
  rewrite [logarithmicCoefficient_even even input, logarithmicCoefficient_even even reduced.remainder]
  apply ExplicitField.eq_of_mul_eq_mul_left (InfinityCoefficients.radicand_zero_nonzero curve)
  have atOrder := relation order
  rewrite [normalizationInput, Arithmetic.coefficient_add, normalizationRemainder, exactness, add_zero] at atOrder
  exact atOrder

/-- Read the original even logarithmic coefficient from its unscaled numerator and retained inverse-root power. -/
theorem logarithmicCoefficient_even_unscaled (input : OddPowerDifferential curve.polynomial)
    (even : curve.polynomial.natDegree = 2 * genus + 2) (order : Nat) (jet : CoefficientPolynomial)
    (bound : input.numerator.natDegree ≤ clearingDegree input order) :
    logarithmicCoefficient input order jet =
      -(input.scale * Coefficient.coefficient (Arithmetic.mul
        (fromDense (Reciprocal.padded input.numerator (clearingDegree input order)))
        (jetPower jet input.denominatorExponent)) order) := by
  have scaled := padded_scale_coefficient input.numerator input.scale _ bound
  have compared := Arithmetic.coefficientwise_mul (Arithmetic.coefficientwise_scale (-1) scaled)
    (Coefficient.coefficientwise_refl (jetPower jet input.denominatorExponent)) order
  rewrite [logarithmicCoefficient_even even, reciprocalTable, compared,
    Arithmetic.coefficient_mul_scale_left, Arithmetic.coefficient_mul_scale_left]
  ring1

/-- The fixed odd power preserves equality through the original coefficient prefix. -/
private theorem jetPower_prefix {count : Nat} {first last : CoefficientPolynomial}
    (agreement : EqualBelow count first last) (exponent : Nat) :
    EqualBelow count (jetPower first exponent) (jetPower last exponent) := by
  induction exponent with
  | zero =>
      intro index _
      have same : CoefficientwiseEqual (jetPower first 0) (jetPower last 0) := by
        apply coefficientwise_of_eval_eq
        intro point
        rewrite [jetPower_eval, jetPower_eval, pow_zero, pow_zero]
        rfl
      exact same index
  | succ exponent ih =>
      have product (table : CoefficientPolynomial) :
          CoefficientwiseEqual (jetPower table (exponent + 1))
            (Arithmetic.mul (jetPower table exponent) table) := by
        apply coefficientwise_of_eval_eq
        intro point
        rewrite [jetPower_eval, Evaluation.eval_mul, jetPower_eval, pow_succ]
        rfl
      intro index inside
      exact (product first index).trans
        ((InfinityCoefficients.multiply_prefix ih agreement index inside).trans (product last index).symm)

/-- Extra padding and a matching inverse-root extension preserve the same even logarithmic coefficient.

The original scaled numerator already fits the smaller clearing degree.
Only the original prefix of the extended table contributes after shifting
the common padding and the coefficient index by the same amount.
-/
theorem logarithmicCoefficient_even_prefix (input : OddPowerDifferential curve.polynomial)
    (even : curve.polynomial.natDegree = 2 * genus + 2)
    {firstOrder lastOrder : Nat} (order : firstOrder ≤ lastOrder)
    {firstTable lastTable : CoefficientPolynomial}
    (agreement : EqualBelow (firstOrder + 1) lastTable firstTable)
    (bound : (input.numerator.scale input.scale).natDegree ≤ clearingDegree input firstOrder) :
    logarithmicCoefficient input lastOrder lastTable = logarithmicCoefficient input firstOrder firstTable := by
  let numerator := input.numerator.scale input.scale
  let lastPower := jetPower lastTable input.denominatorExponent
  let firstPower := jetPower firstTable input.denominatorExponent
  let firstDegree := clearingDegree input firstOrder
  let lastDegree := clearingDegree input lastOrder
  have raisedIndex : firstOrder + (lastOrder - firstOrder) = lastOrder := by omega0
  have raisedDegree : firstDegree + (lastOrder - firstOrder) = lastDegree := by
    unfold firstDegree lastDegree clearingDegree
    omega0
  have raised := InfinityCoefficients.padding_readback numerator bound lastPower firstOrder (lastOrder - firstOrder)
  rewrite [raisedIndex, raisedDegree] at raised
  let firstNumerator := fromDense (Reciprocal.padded numerator firstDegree)
  have numeratorRefl : EqualBelow (firstOrder + 1) firstNumerator firstNumerator := fun _ _ => rfl
  have same := InfinityCoefficients.multiply_prefix numeratorRefl
    (jetPower_prefix agreement input.denominatorExponent) firstOrder (Nat.lt_succ_self firstOrder)
  rewrite [logarithmicCoefficient_even even input, logarithmicCoefficient_even even input,
    reciprocalTable, reciprocalTable, Arithmetic.coefficient_mul_scale_left, Arithmetic.coefficient_mul_scale_left]
  exact congrArg ((-1 : Canonical) * ·) (raised.trans same)

/-- An extended even zero-pair cap reads the original scaled residue on its retained genus jet.

The extended table supplies only its literal certified prefix. The actual
scaled numerator is already within the small original coefficient bound.
-/
theorem logarithmicCoefficient_even_reduced_extended (input : OddPowerDifferential curve.polynomial)
    (even : curve.polynomial.natDegree = 2 * genus + 2) (pairs : input.denominatorPairs = 0)
    (jet : InfinityCoefficients.Jet curve) {order : Nat} {table : CoefficientPolynomial}
    (largeEnough : genus ≤ order) (agreement : EqualBelow (genus + 1) table jet.val)
    (small : (input.numerator.scale input.scale).degreeCount ≤ 2 * genus + 1) :
    logarithmicCoefficient input order table =
      -Basis.infinityCoefficient curve jet (input.numerator.scale input.scale) := by
  have exponent : input.denominatorExponent = 1 := by
    rewrite [OddPowerDifferential.denominatorExponent, pairs]
    rfl
  have clearance : clearingDegree input order = genus + order := by
    rewrite [clearingDegree, exponent]
    omega0
  have one : CoefficientwiseEqual (jetPower table 1) table := by
    apply coefficientwise_of_eval_eq
    intro point
    rewrite [jetPower_eval, pow_one]
    rfl
  rewrite [logarithmicCoefficient_even even, reciprocalTable, exponent, clearance,
    Arithmetic.coefficientwise_mul (Coefficient.coefficientwise_refl _) one,
    Arithmetic.coefficient_mul_scale_left]
  have comparison := InfinityCoefficients.simpleCoefficient_readback curve jet largeEnough agreement _ small
  rewrite [comparison]
  cases shape : curve.degreeShape with
  | odd degree =>
      exact False.elim ((Nat.ne_of_lt (Nat.lt_succ_self (2 * genus + 1))) (degree.symm.trans even))
  | even _ =>
      rewrite [Basis.infinityCoefficient, shape]
      dsimp only []
      ring1

/-- The coefficient of the inverse cap parameter on the supplied signed origin root. -/
@[expose] def signedResidue (input : OddPowerDifferential curve.polynomial) (order : Nat)
    (jet : CoefficientPolynomial) (origin : Canonical) : Canonical :=
  logarithmicCoefficient input order jet * origin⁻¹ ^ input.denominatorExponent

/-- The signed ramified residue vanishes at every retained odd-power pole order. -/
theorem signedResidue_odd (input : OddPowerDifferential curve.polynomial) (order : Nat)
    (jet : CoefficientPolynomial) (origin : Canonical) (odd : curve.polynomial.natDegree = 2 * genus + 1) :
    signedResidue input order jet origin = 0 := by
  rewrite [signedResidue, logarithmicCoefficient_odd input order jet odd, zero_mul]
  rfl

/-- An even-cap exact derivative has zero residue on the same supplied origin sheet. -/
theorem signedResidue_even_derivative_zero
    (even : curve.polynomial.natDegree = 2 * genus + 2) (origin : Canonical)
    {order : Nat} {jet : CoefficientPolynomial}
    (jetSpecification : InverseSquareRoot.Specification (InfinityCoefficients.radicand curve) order jet)
    (primitive : OddPowerDifferential curve.polynomial)
    (specification : Differentials.OddPower.Derivative.Specification curve.polynomial primitive)
    (primitiveBound : primitive.numerator.natDegree ≤ (genus + 1) * primitive.denominatorExponent + order)
    (derivativeBound : specification.differential.numerator.natDegree ≤
      clearingDegree specification.differential order) :
    signedResidue specification.differential order jet origin = 0 := by
  rewrite [signedResidue, logarithmicCoefficient_even_derivative_zero even jetSpecification primitive
    specification primitiveBound derivativeBound, zero_mul]
  rfl

/-- The nonzero origin sheet factor makes the even reduced residue test exactly the original infinity-kernel test. -/
theorem signedResidue_even_reduced_zero_iff (input : OddPowerDifferential curve.polynomial)
    (even : curve.polynomial.natDegree = 2 * genus + 2) (pairs : input.denominatorPairs = 0)
    (jet : InfinityCoefficients.Jet curve)
    (small : (input.numerator.scale input.scale).degreeCount ≤ 2 * genus + 1)
    (origin : Canonical) (originNonzero : origin ≠ 0) :
    signedResidue input genus jet.val origin = 0 ↔
      Basis.infinityCoefficient curve jet (input.numerator.scale input.scale) = 0 := by
  let value := Basis.infinityCoefficient curve jet (input.numerator.scale input.scale)
  let factor := origin⁻¹ ^ input.denominatorExponent
  have factorNonzero : factor ≠ 0 := ExplicitField.pow_ne_zero_of_ne_zero (ExplicitField.inv_ne_zero originNonzero) _
  rewrite [signedResidue, logarithmicCoefficient_even_reduced input even pairs jet small]
  change (-value) * factor = 0 ↔ value = 0
  constructor
  · intro zero
    have negative : -value = (0 : Canonical) := by
      apply ExplicitField.eq_of_mul_eq_mul_right factorNonzero
      rewrite [zero_mul]
      exact zero
    calc
      value = -(-value) := by ring1
      _ = 0 := by rewrite [negative]; ring1
  · intro zero
    rewrite [zero]
    ring1

end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives.OddPower

end
