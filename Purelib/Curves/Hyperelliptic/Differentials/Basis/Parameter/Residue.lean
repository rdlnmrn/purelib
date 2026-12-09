module

public import Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients.Residue.Readback
import Purelib.Algebra.Field.ExplicitField
import Purelib.Data.Gaussian.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # Preservation of the even finite residue by the original affine reductions -/

public section

namespace Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients
open Purelib.Curves.Hyperelliptic.Differentials.OddPower
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Basic (OddPowerDifferential)
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Reduction (Chain Preparation)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Polynomial.Ascending.Gaussian.Coefficient (coefficient CoefficientwiseEqual EqualBelow)
open Purelib.Polynomial.Ascending.Gaussian.Dense.Evaluation
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Basic.DensePolynomial
open Purelib.Polynomial.Dense.Gaussian

variable {genus : Nat}

/-- Apply the same padded reciprocal coefficient to the exact three-term affine numerator identity. -/
private theorem triple_compare (genus order : Nat) (table : CoefficientPolynomial)
    (source remainder first second : DensePolynomial Canonical) (inputScale firstScale secondScale : Canonical)
    (sourceBound : source.natDegree ≤ 3 * genus + 2 + order)
    (remainderBound : remainder.natDegree ≤ 3 * genus + 2 + order)
    (firstBound : first.natDegree ≤ 3 * genus + 2 + order)
    (secondBound : second.natDegree ≤ 3 * genus + 2 + order)
    (same : ∀ point : Canonical, inputScale * source.eval point =
      remainder.eval point + firstScale * first.eval point + secondScale * second.eval point) :
    inputScale * tripleCoefficient genus order table source =
      tripleCoefficient genus order table remainder + firstScale * tripleCoefficient genus order table first +
        secondScale * tripleCoefficient genus order table second := by
  let clearance := 3 * genus + 2 + order
  let reciprocal := fun polynomial => fromDense (Reciprocal.padded polynomial clearance)
  let cube := Arithmetic.mul (Arithmetic.mul table table) table
  have equal : CoefficientwiseEqual
      (Arithmetic.scale inputScale (reciprocal source))
      (Arithmetic.add (Arithmetic.add (reciprocal remainder) (Arithmetic.scale firstScale (reciprocal first)))
        (Arithmetic.scale secondScale (reciprocal second))) := by
    apply coefficientwise_of_eval_eq_at_nonzero
    intro point nonzero
    have evaluate (polynomial : DensePolynomial Canonical) (bound : polynomial.natDegree ≤ clearance) :
        Evaluation.eval (reciprocal polynomial) point = point ^ clearance * polynomial.eval point⁻¹ :=
      (fromDense_eval _ point).trans (Reciprocal.padded_identity polynomial clearance bound point nonzero)
    simp only [Evaluation.eval_scale, Evaluation.eval_add, evaluate source sourceBound,
      evaluate remainder remainderBound, evaluate first firstBound, evaluate second secondBound,
      -eq_self, -iff_self]
    calc
      _ = point ^ clearance * (inputScale * source.eval point⁻¹) := by ring1
      _ = _ := by rewrite [same point⁻¹]; ring1
  have compared := Arithmetic.coefficientwise_mul equal (Coefficient.coefficientwise_refl cube) order
  rewrite [Arithmetic.coefficient_mul_scale_left, Arithmetic.coefficient_mul_add_left,
    Arithmetic.coefficient_mul_add_left, Arithmetic.coefficient_mul_scale_left,
    Arithmetic.coefficient_mul_scale_left] at compared
  exact compared

/-- A sufficiently long proved table agrees with the same original retained genus table. -/
theorem built_prefix (curve : HyperellipticCurve genus) (jet : Jet curve) (order : Nat)
    (largeEnough : genus ≤ order) :
    EqualBelow (genus + 1)
      (InverseSquareRoot.build (radicand curve) order (radicand_zero_nonzero curve)).val jet.val := by
  let nonzero := radicand_zero_nonzero curve
  let genusTable := InverseSquareRoot.build (radicand curve) genus nonzero
  intro index below
  have bound := Nat.le_of_lt_succ below
  have original := genusTable.property.coefficient_eq jet.property nonzero index bound
  have agreement := InverseSquareRoot.coefficient_prefix (radicand curve) largeEnough bound
  exact agreement.trans original

/-- Both original affine exact primitives preserve the even finite infinity coefficient.

The first derivative comes from the original denominator step and the second
from its actual retained degree reduction. A common larger reciprocal padding
is used in the proof. The resulting obstruction refers to the original
genus-order jet and the same scaled remainder used by the decomposition.
-/
theorem even_remainder_zero (curve : HyperellipticCurve genus)
    (even : curve.polynomial.natDegree = 2 * genus + 2) (jet : Jet curve)
    (preparation : Preparation curve.polynomial curve.squarefree)
    {input : OddPowerDifferential curve.polynomial} (chain : Chain curve.polynomial input 1)
    (degree : Reduction.Numerator.Reduced preparation chain.remainder)
    (bound : input.numerator.natDegree ≤ 4 * genus + 2)
    (zero : tripleCoefficient genus genus jet.val input.numerator = 0) :
    infinityCoefficient curve jet (degree.remainder.numerator.scale degree.remainder.scale) = 0 := by
  let first := chain.1
  let remainder := degree.remainder.numerator.scale degree.remainder.scale
  let product := remainder * curve.polynomial
  let firstPrimitive := first.primitive
  let secondPrimitive := degree.primitive
  let firstNumerator := first.specification.differential.numerator
  let secondNumerator := degree.specification.differential.numerator
  let order := genus + firstPrimitive.numerator.natDegree + secondPrimitive.numerator.natDegree +
    firstNumerator.natDegree + secondNumerator.natDegree + product.natDegree
  have enough : genus ≤ order := by unfold order; omega0
  let table := InverseSquareRoot.build (radicand curve) order (radicand_zero_nonzero curve)
  have agreement : EqualBelow (genus + 1) table.val jet.val := built_prefix curve jet order enough
  have firstPrimitiveBound : firstPrimitive.numerator.natDegree ≤ genus + 1 + order := by unfold order; omega0
  have secondPrimitiveBound : secondPrimitive.numerator.natDegree ≤ genus + 1 + order := by unfold order; omega0
  have firstBound : firstNumerator.natDegree ≤ 3 * genus + 2 + order := by unfold order; omega0
  have secondBound : secondNumerator.natDegree ≤ 3 * genus + 2 + order := by unfold order; omega0
  have productBound : product.natDegree ≤ 3 * genus + 2 + order := by unfold order; omega0
  have sourceBound : input.numerator.natDegree ≤ 3 * genus + 2 + order := by omega0
  have tailOwner : chain.remainder = first.remainder := chain.2.property.1
  have relation (point : Canonical) : input.scale * input.numerator.eval point =
      product.eval point + first.specification.differential.scale * firstNumerator.eval point +
        degree.specification.differential.scale * secondNumerator.eval point := by
    have lowered := first.coefficient_eq point
    have degreeEq := degree.coefficient_eq point
    rewrite [← tailOwner] at lowered
    change input.scale * input.numerator.eval point =
      (remainder * curve.polynomial).eval point + _ + _
    rewrite [eval_mul, eval_scale, lowered, degreeEq]
    ring1
  have compared := triple_compare genus order table.val input.numerator product firstNumerator secondNumerator
    input.scale first.specification.differential.scale degree.specification.differential.scale
    sourceBound productBound firstBound secondBound relation
  have sourceZero := (tripleCoefficient_eq_genus genus order enough table.val jet.val agreement
    input.numerator bound).trans zero
  have firstZero := tripleCoefficient_exact_zero curve even table.property firstPrimitive first.primitive_pairs
    first.specification firstPrimitiveBound firstBound
  have secondPairs : secondPrimitive.denominatorPairs = 0 :=
    congrArg OddPowerDifferential.denominatorPairs degree.primitive_eq
  have secondZero := tripleCoefficient_exact_zero curve even table.property secondPrimitive secondPairs
    degree.specification secondPrimitiveBound secondBound
  have small : remainder.degreeCount ≤ 2 * genus + 1 := by
    have lengthBound := degree.remainder_small
    rewrite [even] at lengthBound
    exact (degreeCount_le_coeffs_length _).trans ((coeffs_length_scale_le _ _).trans
      ((degreeCount_le_coeffs_length _).trans (lengthBound.trans (by omega0))))
  have productReadback := tripleCoefficient_mul_radicand curve even jet enough table.property agreement
    remainder small productBound
  change tripleCoefficient genus order table.val product = _ at productReadback
  have productZero : tripleCoefficient genus order table.val product = 0 := by
    rw [sourceZero, firstZero, secondZero, mul_zero, mul_zero, mul_zero, add_zero, add_zero] at compared
    exact compared.symm
  have functionalZero : evenFunctional curve jet (toVector (2 * genus + 1) (fromDense remainder.normalize)) = 0 := by
    apply ExplicitField.eq_of_mul_eq_mul_left (radicand_zero_nonzero curve)
    exact (productReadback.symm.trans productZero).trans (mul_zero _).symm
  cases shape : curve.degreeShape with
  | odd odd =>
      have impossible : (2 * genus + 2) = (2 * genus + 1) := even.symm.trans odd
      omega0
  | even degree =>
      rewrite [infinityCoefficient, shape]
      exact functionalZero

/-- Read the coordinates from the actual decomposition of a residue-free cubic-denominator input.

The supplied reduction already retains both primitive terms and the original
typed decomposition. The residue identity eliminates its obstruction branch
while the returned equality retains the actual successful value.
-/
def even_coordinates (curve : HyperellipticCurve genus)
    (even : curve.polynomial.natDegree = 2 * genus + 2)
    (jet : Jet curve) (preparation : Preparation curve.polynomial curve.squarefree)
    (numerator : DensePolynomial Canonical) (scale : Canonical)
    (reduced : Reduced curve jet preparation (OddPowerDifferential.ofCoefficients curve.polynomial numerator 1 scale))
    (bound : numerator.natDegree ≤ 4 * genus + 2)
    (zero : tripleCoefficient genus genus jet.val numerator = 0) :
    { coordinates : {value // combination curve jet value =
      (reduced.degree.remainder.numerator.scale reduced.degree.remainder.scale).normalize} //
      reduced.decomposition = .inl coordinates } := by
  have residue := even_remainder_zero curve even jet preparation reduced.chain reduced.degree bound zero
  cases same : reduced.decomposition with
  | inl coordinates => exact ⟨coordinates, rfl⟩
  | inr obstruction => exact (obstruction.property.2 (obstruction.property.1.trans residue)).elim

end Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter

end
