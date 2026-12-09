module

public import Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter
public import Purelib.Algebra.Quadratic.Pair.Polynomial.Derivative
import Purelib.Algebra.Field.ExplicitField
import Purelib.Polynomial.Dense.Extensionality
import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.Polynomial.Dense.Multiplication
import Purelib.Tactic.Ring

/-! # Exactness of a retained hyperelliptic differential reduction

The original lowering chain and degree reduction give one rational primitive
by adding the same stored primitive expressions. Their original denominators
and the shared squarefree preparation stay attached to the reduction.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Algebra.Quadratic.Pair.Polynomial (Expression Coefficients)
open Purelib.Algebra.Field (ExplicitField)
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients (Jet)
open Purelib.Curves.Hyperelliptic.Differentials.OddPower
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Basic (OddPowerDifferential)
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Reduction (Chain Preparation)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Basic.DensePolynomial

variable {polynomial : Coefficients}

/-- A regular radicand evaluation pays the actual denominator of an odd-power expression. -/
private theorem coefficient_defined (input : OddPowerDifferential polynomial) (point : Canonical)
    (regular : polynomial.eval point ≠ 0) : input.coefficient.Defined point := by
  rewrite [input.coefficient_eq]
  change (Power.power polynomial (input.denominatorPairs + 1)).eval point ≠ 0
  rewrite [Power.eval_power]
  exact ExplicitField.pow_ne_zero_of_ne_zero regular _

/-- Exact polynomial vanishing on the nonzero evaluations of a retained guard. -/
private theorem isZero_of_eval_where (value guard : Coefficients) (nonzero : guard.isZero = false)
    (zero : ∀ point : Canonical, guard.eval point ≠ 0 → value.eval point = 0) : value.isZero = true := by
  have masked : (value * guard).isZero = true := by
    apply Gaussian.Extensionality.isZero_of_eval_eq_zero
    intro point
    rewrite [eval_mul]
    by_cases bad : guard.eval point = 0
    · rewrite [bad, mul_zero]; rfl
    · rewrite [zero point bad, zero_mul]; rfl
  cases observed : value.isZero with
  | false =>
      have impossible := isZero_mul_eq_false observed nonzero
      rewrite [masked] at impossible
      exact Bool.noConfusion impossible
  | true => rfl

/-- Recover a cleared expression certificate from its evaluations off one nonzero polynomial. -/
private theorem equal_of_evaluate_where (left right : Expression polynomial) (guard : Coefficients)
    (nonzero : guard.isZero = false)
    (same : ∀ point : Canonical, guard.eval point ≠ 0 →
      left.Defined point ∧ right.Defined point ∧ left.evaluate point = right.evaluate point) :
    left.Equal right := by
  constructor
  · apply isZero_of_eval_where _ guard nonzero
    intro point regular
    obtain ⟨leftDomain, rightDomain, agreement⟩ := same point regular
    have coordinate := congrArg Pair.re agreement
    rewrite [Expression.evaluate_re, Expression.evaluate_re] at coordinate
    unfold Expression.realDifference
    rewrite [eval_sub, eval_mul, eval_mul]
    have cross : left.numerator.re.eval point * right.denominator.eval point =
        right.numerator.re.eval point * left.denominator.eval point := by
      calc
        _ = (left.numerator.re.eval point / left.denominator.eval point) *
            (left.denominator.eval point * right.denominator.eval point) := by
          rewrite [← mul_assoc, ExplicitField.div_mul_cancel _ leftDomain]
          rfl
        _ = _ := by
          rewrite [coordinate, mul_comm (left.denominator.eval point), ← mul_assoc,
            ExplicitField.div_mul_cancel _ rightDomain]
          rfl
    rewrite [cross]
    exact Purelib.Data.Gaussian.Basic.sub_self _
  · apply isZero_of_eval_where _ guard nonzero
    intro point regular
    obtain ⟨leftDomain, rightDomain, agreement⟩ := same point regular
    have coordinate := congrArg Pair.im agreement
    rewrite [Expression.evaluate_im, Expression.evaluate_im] at coordinate
    unfold Expression.imaginaryDifference
    rewrite [eval_sub, eval_mul, eval_mul]
    have cross : left.numerator.im.eval point * right.denominator.eval point =
        right.numerator.im.eval point * left.denominator.eval point := by
      calc
        _ = (left.numerator.im.eval point / left.denominator.eval point) *
            (left.denominator.eval point * right.denominator.eval point) := by
          rewrite [← mul_assoc, ExplicitField.div_mul_cancel _ leftDomain]
          rfl
        _ = _ := by
          rewrite [coordinate, mul_comm (left.denominator.eval point), ← mul_assoc,
            ExplicitField.div_mul_cancel _ rightDomain]
          rfl
    rewrite [cross]
    exact Purelib.Data.Gaussian.Basic.sub_self _

/-- Add the original denominator-lowering primitives in their stored order. -/
private def chainPrimitive :
    {input : OddPowerDifferential polynomial} → {pairs : Nat} → Chain polynomial input pairs → Expression polynomial
  | _, 0, _ => Expression.zero
  | _, _ + 1, chain => chain.1.primitive.coefficient.add (chainPrimitive chain.2)

/-- The same regular chart pays every retained denominator in the chain sum. -/
private theorem chainPrimitive_defined (point : Canonical) (regular : polynomial.eval point ≠ 0) :
    {input : OddPowerDifferential polynomial} → {pairs : Nat} → (chain : Chain polynomial input pairs) →
    (chainPrimitive chain).Defined point
  | _, 0, _ => Expression.defined_scalar 0 point
  | _, _ + 1, chain => Expression.defined_add _ _ point
      (coefficient_defined chain.1.primitive point regular) (chainPrimitive_defined point regular chain.2)

/-- The chain subtracts the derivative of its original primitive sum from its original input. -/
private theorem chain_split (point : Canonical) (regular : polynomial.eval point ≠ 0) :
    {input : OddPowerDifferential polynomial} → {pairs : Nat} → (chain : Chain polynomial input pairs) →
    input.coefficient.evaluate point =
      chain.remainder.coefficient.evaluate point + (chainPrimitive chain).derivative.evaluate point
  | input, 0, chain => by
      change input.coefficient.evaluate point = chain.val.coefficient.evaluate point +
        (Expression.zero (radicand := polynomial)).derivative.evaluate point
      have zero := (Expression.derivative_scalar (radicand := polynomial) 0).evaluate_eq point
        (Expression.defined_derivative _ point (Expression.defined_scalar 0 point) regular)
        (Expression.defined_scalar _ point)
      rewrite [Derivative.derivative_zero] at zero
      change (Expression.zero (radicand := polynomial)).derivative.evaluate point =
        (Expression.zero (radicand := polynomial)).evaluate point at zero
      rewrite [Expression.evaluate_zero] at zero
      rewrite [chain.property.1, zero]
      apply Pair.ext
      · change _ = _ + 0
        exact (add_zero _).symm
      · change _ = _ + 0
        exact (add_zero _).symm
  | _, _ + 1, chain => by
      let step := chain.1
      let lower := chain.2
      have head := coefficient_defined step.primitive point regular
      have tail := chainPrimitive_defined point regular lower
      have headDerivative := Expression.defined_derivative _ point head regular
      have tailDerivative := Expression.defined_derivative _ point tail regular
      have split := step.coefficient_equal.evaluate_eq point (coefficient_defined _ point regular)
        (Expression.defined_add _ _ point (coefficient_defined step.remainder point regular)
          (coefficient_defined step.specification.differential point regular))
      have differentiated := (Expression.derivative_add step.primitive.coefficient (chainPrimitive lower)).evaluate_eq
        point (Expression.defined_derivative _ point (Expression.defined_add _ _ point head tail) regular)
        (Expression.defined_add _ _ point headDerivative tailDerivative)
      have headEq := step.specification.coefficient_derivative_equal.evaluate_eq point headDerivative
        (coefficient_defined step.specification.differential point regular)
      rewrite [Expression.evaluate_add _ _ point (coefficient_defined step.remainder point regular)
        (coefficient_defined step.specification.differential point regular)] at split
      rewrite [Expression.evaluate_add _ _ point headDerivative tailDerivative, headEq] at differentiated
      change _ = lower.remainder.coefficient.evaluate point +
        (step.primitive.coefficient.add (chainPrimitive lower)).derivative.evaluate point
      rewrite [split, chain_split point regular lower, differentiated]
      apply Pair.ext
      · simp only [Pair.add_re]; ring1
      · simp only [Pair.add_im]; ring1

variable {genus : Nat} {curve : HyperellipticCurve genus} {jet : Jet curve}
  {preparation : Preparation curve.polynomial curve.squarefree} {input : OddPowerDifferential curve.polynomial}

namespace Reduced

section

variable {numerator : DensePolynomial Canonical} {scale : Canonical}
variable (reduced : Reduced curve jet preparation
  (OddPowerDifferential.ofCoefficients curve.polynomial numerator 1 scale))

/-- Both retained exact primitives use one ordinate in the denominator and have their original formal derivatives. -/
theorem exactPrimitive_certificates :
    reduced.chain.1.primitive.denominatorPairs = 0 ∧ reduced.degree.primitive.denominatorPairs = 0 ∧
      reduced.chain.1.primitive.coefficient.derivative.Equal reduced.chain.1.specification.differential.coefficient ∧
      reduced.degree.primitive.coefficient.derivative.Equal reduced.degree.specification.differential.coefficient :=
  ⟨reduced.chain.1.primitive_pairs, congrArg OddPowerDifferential.denominatorPairs reduced.degree.primitive_eq,
    reduced.chain.1.specification.coefficient_derivative_equal,
    reduced.degree.specification.coefficient_derivative_equal⟩

end

/-- The rational primitive obtained by adding the same retained denominator and degree primitives.

The stored chain and degree reduction supply the terms. The original
reductions are consumed as given.
-/
def primitiveExpression (reduced : Reduced curve jet preparation input) : Expression curve.polynomial :=
  (chainPrimitive reduced.chain).add reduced.degree.primitive.coefficient

/-- The retained sum is admitted wherever the original affine radicand is nonzero. -/
theorem primitiveExpression_defined (reduced : Reduced curve jet preparation input) (point : Canonical)
    (regular : curve.polynomial.eval point ≠ 0) : reduced.primitiveExpression.Defined point :=
  Expression.defined_add _ _ point (chainPrimitive_defined point regular reduced.chain)
    (coefficient_defined reduced.degree.primitive point regular)

/-- The retained rational primitive has a nonzero displayed denominator polynomial. -/
theorem primitiveExpression_nonzero (reduced : Reduced curve jet preparation input) :
    reduced.primitiveExpression.denominator.isZero = false := by
  by_cases zero : reduced.primitiveExpression.denominator.isZero = true
  · have impossible := isZero_of_eval_where curve.polynomial curve.polynomial curve.nonzero (fun point regular =>
      ((reduced.primitiveExpression_defined point regular) (eval_eq_zero_of_isZero zero point)).elim)
    rewrite [curve.nonzero] at impossible
    exact Bool.noConfusion impossible
  · exact Purelib.Data.Bool.Decide.bool_eq_false_of_not_eq_true _ zero

/-- Replace the remainder by a pointwise equal representative in the original rational reduction. -/
private theorem coefficient_mod_exact_of_evaluate (reduced : Reduced curve jet preparation input)
    (representative : OddPowerDifferential curve.polynomial)
    (same : ∀ point : Canonical, curve.polynomial.eval point ≠ 0 →
      representative.coefficient.evaluate point = reduced.degree.remainder.coefficient.evaluate point) :
    input.coefficient.Equal (representative.coefficient.add reduced.primitiveExpression.derivative) := by
  apply equal_of_evaluate_where _ _ curve.polynomial curve.nonzero
  intro point regular
  let degree := reduced.degree
  have inputDomain := coefficient_defined input point regular
  have basisDomain := coefficient_defined representative point regular
  have primitiveDomain := reduced.primitiveExpression_defined point regular
  have primitiveDerivative := Expression.defined_derivative _ point primitiveDomain regular
  refine ⟨inputDomain, Expression.defined_add _ _ point basisDomain primitiveDerivative, ?_⟩
  have degreeDomain := coefficient_defined degree.specification.differential point regular
  have remainderDomain := coefficient_defined degree.remainder point regular
  have degreeEq := degree.coefficient_equal.evaluate_eq point
    (coefficient_defined reduced.chain.remainder point regular)
    (Expression.defined_add _ _ point remainderDomain degreeDomain)
  have basisEq := same point regular
  rewrite [Expression.evaluate_add _ _ point remainderDomain degreeDomain, ← basisEq] at degreeEq
  have chainDomain := chainPrimitive_defined point regular reduced.chain
  have lastDomain := coefficient_defined degree.primitive point regular
  have chainDerivative := Expression.defined_derivative _ point chainDomain regular
  have lastDerivative := Expression.defined_derivative _ point lastDomain regular
  have derivativeEq := (Expression.derivative_add (chainPrimitive reduced.chain)
    degree.primitive.coefficient).evaluate_eq
    point primitiveDerivative (Expression.defined_add _ _ point chainDerivative lastDerivative)
  have lastEq := degree.specification.coefficient_derivative_equal.evaluate_eq point lastDerivative degreeDomain
  rewrite [Expression.evaluate_add _ _ point chainDerivative lastDerivative, lastEq] at derivativeEq
  rewrite [Expression.evaluate_add _ _ point basisDomain primitiveDerivative,
    chain_split point regular reduced.chain, degreeEq]
  change _ = _ + ((chainPrimitive reduced.chain).add degree.primitive.coefficient).derivative.evaluate point
  rewrite [derivativeEq]
  apply Pair.ext
  · simp only [Pair.add_re]; ring1
  · simp only [Pair.add_im]; ring1

/-- The original differential differs from its retained affine remainder by the actual rational primitive.

This identity uses the stored lowering and degree primitives regardless of
whether the remainder's infinity decomposition succeeds.
-/
theorem coefficient_mod_remainder (reduced : Reduced curve jet preparation input) :
    input.coefficient.Equal (reduced.degree.remainder.coefficient.add reduced.primitiveExpression.derivative) :=
  coefficient_mod_exact_of_evaluate reduced reduced.degree.remainder (fun _ _ => rfl)

/-- A successful bounded decomposition represents the original differential modulo the retained exact primitive.

The expression identity contains the original basis combination and the one
sum of the actual denominator and degree primitives. It applies in either
degree parity once the original infinity decomposition has succeeded.
-/
theorem coefficient_mod_exact (reduced : Reduced curve jet preparation input)
    (coordinates : {value // combination curve jet value =
      (reduced.degree.remainder.numerator.scale reduced.degree.remainder.scale).normalize}) :
    input.coefficient.Equal
      ((differential curve jet coordinates.val).coefficient.add reduced.primitiveExpression.derivative) := by
  let basis := differential curve jet coordinates.val
  apply coefficient_mod_exact_of_evaluate reduced basis
  intro point regular
  exact (decomposeReduced_coefficient_equal curve jet preparation reduced.chain.remainder reduced.degree
    coordinates.val coordinates.property).evaluate_eq point
    (coefficient_defined basis point regular) (coefficient_defined reduced.degree.remainder point regular)

/-- Read the difference of the original affine remainder and one actual basis evaluation. -/
private theorem remainder_difference_evaluate (reduced : Reduced curve jet preparation input)
    (other : Purelib.Data.Vector Canonical (2 * genus)) (point : Canonical) :
    let remainder := reduced.degree.remainder
    (Expression.oddReciprocal curve.polynomial 0
      ((remainder.numerator.scale remainder.scale).normalize - combination curve jet other)).evaluate point =
      remainder.coefficient.evaluate point + -(differential curve jet other).coefficient.evaluate point := by
  let remainder := reduced.degree.remainder
  change _ = remainder.coefficient.evaluate point + _
  rewrite [remainder.coefficient_eq, (differential curve jet other).coefficient_eq]
  change _ = (Expression.oddReciprocal curve.polynomial remainder.denominatorPairs
      (remainder.numerator.scale remainder.scale)).evaluate point +
    -(Expression.oddReciprocal curve.polynomial 0 ((combination curve jet other).scale 1)).evaluate point
  rewrite [show remainder.denominatorPairs = 0 from reduced.degree.remainder_pairs]
  apply Pair.ext
  · simp only [Pair.add_re, Pair.neg_re, Expression.evaluate_re, Expression.oddReciprocal, eval_zero,
      ExplicitField.zero_div]; ring1
  · simp only [Pair.add_im, Pair.neg_im, Expression.evaluate_im, Expression.oddReciprocal, eval_normalize,
      eval_scale, eval_sub, ExplicitField.div_eq_mul_inv]; ring1

/-- Every admitted representation modulo an exact form has the original normalized affine remainder as its numerator.

The proposed primitive and the retained primitive are compared on their
common polynomial domain. The bounded difference is then the derivative of
an admitted rational primitive and hence zero. The result includes reductions
whose computed infinity coefficient is nonzero.
-/
private theorem remainder_eq_of_mod_exact (reduced : Reduced curve jet preparation input)
    (other : Purelib.Data.Vector Canonical (2 * genus)) (primitive : Expression curve.polynomial)
    (admitted : primitive.denominator.isZero = false)
    (alternative : input.coefficient.Equal ((differential curve jet other).coefficient.add primitive.derivative)) :
    (reduced.degree.remainder.numerator.scale reduced.degree.remainder.scale).normalize =
      combination curve jet other := by
  let retained := reduced.primitiveExpression
  let difference := primitive.sub retained
  let remainder := reduced.degree.remainder
  let numerator := (remainder.numerator.scale remainder.scale).normalize
  let otherBasis := differential curve jet other
  let target := Expression.oddReciprocal curve.polynomial 0
    (numerator - combination curve jet other)
  let guard := curve.polynomial * primitive.denominator
  have guardNonzero : guard.isZero = false := isZero_mul_eq_false curve.nonzero admitted
  have domain (point : Canonical) (regular : guard.eval point ≠ 0) :
      curve.polynomial.eval point ≠ 0 ∧ primitive.Defined point := by
    change (curve.polynomial * primitive.denominator).eval point ≠ 0 at regular
    rewrite [eval_mul] at regular
    exact ⟨fun zero => regular (by rewrite [zero, zero_mul]; rfl),
      fun zero => regular (by rewrite [show primitive.denominator.eval point = 0 from zero, mul_zero]; rfl)⟩
  have differenceDomain (point : Canonical) (regular : guard.eval point ≠ 0) : difference.Defined point :=
    Expression.defined_add _ _ point (domain point regular).2
      (reduced.primitiveExpression_defined point (domain point regular).1)
  have differenceAdmitted : difference.denominator.isZero = false := by
    by_cases zero : difference.denominator.isZero = true
    · have impossible := isZero_of_eval_where guard guard guardNonzero (fun point regular =>
        (differenceDomain point regular (eval_eq_zero_of_isZero zero point)).elim)
      rewrite [guardNonzero] at impossible
      exact Bool.noConfusion impossible
    · exact Purelib.Data.Bool.Decide.bool_eq_false_of_not_eq_true _ zero
  have exactDerivative : difference.derivative.Equal target := by
    apply equal_of_evaluate_where _ _ guard guardNonzero
    intro point shared
    have regular := (domain point shared).1
    have external := (domain point shared).2
    have stored := reduced.primitiveExpression_defined point regular
    have derivativeDomain := Expression.defined_derivative _ point (differenceDomain point shared) regular
    have targetDomain : target.Defined point := by
      change (Power.power curve.polynomial (0 + 1)).eval point ≠ 0
      rewrite [Power.eval_power]
      exact ExplicitField.pow_ne_zero_of_ne_zero regular _
    refine ⟨derivativeDomain, targetDomain, ?_⟩
    have originalDomain := coefficient_defined input point regular
    have remainderDomain := coefficient_defined remainder point regular
    have otherBasisDomain := coefficient_defined otherBasis point regular
    have externalDerivative := Expression.defined_derivative _ point external regular
    have storedDerivative := Expression.defined_derivative _ point stored regular
    have negDomain : retained.neg.Defined point := stored
    have negDerivative := Expression.defined_derivative _ point negDomain regular
    have reconstructed := reduced.coefficient_mod_remainder.evaluate_eq point originalDomain
      (Expression.defined_add _ _ point remainderDomain storedDerivative)
    have proposed := alternative.evaluate_eq point originalDomain
      (Expression.defined_add _ _ point otherBasisDomain externalDerivative)
    have same := reconstructed.symm.trans proposed
    rewrite [Expression.evaluate_add _ _ point remainderDomain storedDerivative,
      Expression.evaluate_add _ _ point otherBasisDomain externalDerivative] at same
    have negLaw := (Expression.derivative_neg retained).evaluate_eq point negDerivative storedDerivative
    have differenceLaw := (Expression.derivative_add primitive retained.neg).evaluate_eq point derivativeDomain
      (Expression.defined_add _ _ point externalDerivative negDerivative)
    rewrite [Expression.evaluate_add _ _ point externalDerivative negDerivative,
      negLaw, Expression.evaluate_neg] at differenceLaw
    change difference.derivative.evaluate point = target.evaluate point
    rewrite [show difference.derivative.evaluate point = _ from differenceLaw,
      remainder_difference_evaluate reduced other]
    have balance (first retained last comparison : Canonical) (paid : first + retained = last + comparison) :
        comparison + -retained = first + -last := by
      calc
        _ = (last + comparison) - (last + retained) := by ring1
        _ = (first + retained) - (last + retained) := congrArg (fun amount => amount - (last + retained)) paid.symm
        _ = _ := by ring1
    apply Pair.ext
    · exact balance _ _ _ _ (congrArg Pair.re same)
    · exact balance _ _ _ _ (congrArg Pair.im same)

  have small : numerator.degreeCount ≤ curve.polynomial.natDegree - 1 := by
    change (remainder.numerator.scale remainder.scale).normalize.degreeCount ≤ _
    rewrite [degreeCount_normalize]
    exact (degreeCount_le_coeffs_length _).trans
      ((coeffs_length_scale_le _ _).trans
        ((degreeCount_le_coeffs_length _).trans reduced.degree.remainder_small))
  have differenceSmall : (numerator - combination curve jet other).degreeCount ≤ curve.polynomial.natDegree - 1 :=
    (degreeCount_sub_le_of_normalized (normalize_normalize _)).trans
      (Purelib.Data.Nat.Order.max_le small (combination_small curve jet other))
  have zero := Reduction.Numerator.reduced_exact_zero preparation curve.nonzero curve.degree_positive _
    differenceSmall difference differenceAdmitted exactDerivative
  exact Extensionality.normalized_eq_of_sub_isZero
    (normalize_normalize _) (combination_normalized curve jet other) zero

/-- The stored successful coordinates are unique among admitted expressions of the same differential modulo primitives.

The alternative can use any rational primitive with a nonzero denominator.
Both sets of coordinates represent the same original normalized remainder.
-/
theorem coordinates_unique (reduced : Reduced curve jet preparation input)
    (coordinates : {value // combination curve jet value =
      (reduced.degree.remainder.numerator.scale reduced.degree.remainder.scale).normalize})
    (other : Purelib.Data.Vector Canonical (2 * genus)) (primitive : Expression curve.polynomial)
    (admitted : primitive.denominator.isZero = false)
    (alternative : input.coefficient.Equal ((differential curve jet other).coefficient.add primitive.derivative)) :
    coordinates.val = other :=
  combination_injective curve jet (coordinates.property.trans
    (reduced.remainder_eq_of_mod_exact other primitive admitted alternative))

/-- A basis combination represents the input modulo primitives exactly when it equals the retained remainder.

The reverse implication uses the original rational primitive already
computed by the retained denominator and degree reductions. The forward
implication permits an independently supplied admitted primitive.
-/
theorem coordinates_mod_exact_iff (reduced : Reduced curve jet preparation input)
    (coordinates : Purelib.Data.Vector Canonical (2 * genus)) :
    (∃ primitive : Expression curve.polynomial, primitive.denominator.isZero = false ∧
      input.coefficient.Equal ((differential curve jet coordinates).coefficient.add primitive.derivative)) ↔
    combination curve jet coordinates =
      (reduced.degree.remainder.numerator.scale reduced.degree.remainder.scale).normalize := by
  constructor
  · intro representation
    obtain ⟨primitive, admitted, exactness⟩ := representation
    exact (reduced.remainder_eq_of_mod_exact coordinates primitive admitted exactness).symm
  · intro same
    exact ⟨reduced.primitiveExpression, reduced.primitiveExpression_nonzero,
      reduced.coefficient_mod_exact ⟨coordinates, same⟩⟩

/-- Select coordinates from the stored decomposition when its original infinity coefficient is zero. -/
private def coordinates_of_infinity_zero (reduced : Reduced curve jet preparation input)
    (zero : infinityCoefficient curve jet
      (reduced.degree.remainder.numerator.scale reduced.degree.remainder.scale) = 0) :
    { coordinates : {value // combination curve jet value =
      (reduced.degree.remainder.numerator.scale reduced.degree.remainder.scale).normalize} //
      reduced.decomposition = .inl coordinates } := by
  cases observed : reduced.decomposition with
  | inl coordinates => exact ⟨coordinates, rfl⟩
  | inr obstruction => exact (obstruction.property.2 (obstruction.property.1.trans zero)).elim

/-- A basis combination for the original normalized remainder forces its computed infinity coefficient to vanish. -/
private theorem infinity_zero_of_combination (reduced : Reduced curve jet preparation input)
    (coordinates : {value // combination curve jet value =
      (reduced.degree.remainder.numerator.scale reduced.degree.remainder.scale).normalize}) :
    infinityCoefficient curve jet
      (reduced.degree.remainder.numerator.scale reduced.degree.remainder.scale) = 0 := by
  let numerator := reduced.degree.remainder.numerator.scale reduced.degree.remainder.scale
  have normalization : infinityCoefficient curve jet numerator.normalize = infinityCoefficient curve jet numerator := by
    delta infinityCoefficient
    rewrite [normalize_normalize]
    rfl
  exact normalization.symm.trans ((congrArg (infinityCoefficient curve jet) coordinates.property).symm.trans
    (infinityCoefficient_combination curve jet coordinates.val))

/-- The computed infinity coefficient is the exact obstruction to representing the original input modulo a primitive.

The forward construction uses the actual successful coordinate branch and
the stored rational primitive. Conversely every admitted representation
has the same normalized remainder numerator, forcing the computed
coefficient to vanish in either parity.
-/
theorem infinity_zero_iff_representable (reduced : Reduced curve jet preparation input) :
    infinityCoefficient curve jet
      (reduced.degree.remainder.numerator.scale reduced.degree.remainder.scale) = 0 ↔
      ∃ coordinates : Purelib.Data.Vector Canonical (2 * genus),
        ∃ primitive : Expression curve.polynomial, primitive.denominator.isZero = false ∧
          input.coefficient.Equal ((differential curve jet coordinates).coefficient.add primitive.derivative) := by
  constructor
  · intro zero
    let selected := reduced.coordinates_of_infinity_zero zero
    exact ⟨selected.val.val, (reduced.coordinates_mod_exact_iff selected.val.val).mpr selected.val.property⟩
  · intro representable
    obtain ⟨coordinates, represented⟩ := representable
    exact reduced.infinity_zero_of_combination
      ⟨coordinates, (reduced.coordinates_mod_exact_iff coordinates).mp represented⟩

end Reduced

namespace CoordinateReduction

/-- A retained reduction in the computed infinity kernel supplies its actual successful coordinates.

The original typed decomposition is inspected once. Only its nonzero
obstruction is excluded by the zero infinity coefficient.
-/
def ofInfinityZero (reduced : Reduced curve jet preparation input)
    (zero : infinityCoefficient curve jet
      (reduced.degree.remainder.numerator.scale reduced.degree.remainder.scale) = 0) :
    CoordinateReduction curve jet preparation input :=
  ⟨reduced, reduced.coordinates_of_infinity_zero zero⟩

/-- An odd-degree retained reduction always has a successful bounded coordinate decomposition.

The parity functional vanishes identically on the original odd chart, so
there is no additional infinity premise at any denominator pair count.
-/
def ofOdd (reduced : Reduced curve jet preparation input)
    (odd : curve.polynomial.natDegree = 2 * genus + 1) : CoordinateReduction curve jet preparation input :=
  ofInfinityZero reduced (by
    cases shape : curve.degreeShape with
    | odd degree =>
        rewrite [infinityCoefficient, shape]
        exact Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients.oddFunctional_zero curve jet _
    | even degree =>
        exact False.elim ((Nat.ne_of_lt (Nat.lt_succ_self (2 * genus + 1))) (odd.symm.trans degree)))

/-- Successful coordinates certify membership of their retained remainder in the actual infinity kernel. -/
theorem infinity_zero (reduced : CoordinateReduction curve jet preparation input) :
    infinityCoefficient curve jet
      (reduced.1.degree.remainder.numerator.scale reduced.1.degree.remainder.scale) = 0 :=
  reduced.1.infinity_zero_of_combination reduced.2.val

end CoordinateReduction

end Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter

end
