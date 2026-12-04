module

public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients.Parameter
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients.Residue.Readback
import Purelib.Algebra.Field.ExplicitField
import Purelib.Data.Gaussian.Field
import Purelib.Polynomial.Dense.Power
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # The finite reciprocal residue of a moving even basis column -/

public section

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.FiniteSum
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Vector
open Purelib.Polynomial
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Polynomial.Ascending.Gaussian.Arithmetic
open Purelib.Polynomial.Ascending.Gaussian.Coefficient (coefficient CoefficientwiseEqual)
open Purelib.Polynomial.Ascending.Gaussian.Dense.Evaluation
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Bivariate.Basic (GaussianBivariate)
open Purelib.Polynomial.Dense.Basic.DensePolynomial (degreeCount_mul_le eval_mul eval_normalize)
open Purelib.Polynomial.Dense.Gaussian

variable {genus : Nat}

/-- The pivot coefficient of the padded product pairs the original bounded vector with the supplied table. -/
private theorem weights_readback (entries : Data.Vector Canonical (2 * genus + 1))
    (table : CoefficientPolynomial) :
    coefficient (mul (fromDense (Reciprocal.padded (toDense (fromVector entries)) (2 * genus))) table) genus =
      Weighted.weighted (evenWeightTangent table) entries := by
  let numerator := toDense (fromVector entries)
  let entry := coefficient (fromVector entries)
  have bound : numerator.degreeCount ≤ 2 * genus + 1 := fromVector_degreeCount_le entries
  have normalized : CoefficientwiseEqual (fromDense numerator.normalize) (fromVector entries) := by
    apply coefficientwise_of_eval_eq
    intro point
    rewrite [fromDense_eval, eval_normalize, toDense_eval]
    rfl
  have basis (index : Nat) (small : index < genus + 1) :
      entry (genus + index) = entries ⟨genus + index, by omega0⟩ :=
    coefficient_fromVector entries ⟨genus + index, by omega0⟩
  let weight := fun position : Fin (2 * genus + 1) => evenWeightTangent table position * entries position
  have size : genus + (genus + 1) = 2 * genus + 1 := by omega0
  have split := Fin.sumFin_split (fun index : Fin (genus + (genus + 1)) => weight (Fin.cast size index))
  have castSum := Fin.sumFin_cast size weight
  have lower : sumFin (fun index : Fin genus => weight (Fin.cast size (Fin.castAdd (genus + 1) index))) = 0 := by
    calc
      _ = sumFin (fun _index : Fin genus => (0 : Canonical)) := by
        apply sumFin_congr
        intro index
        dsimp only [weight, evenWeightTangent]
        rewrite [Fin.val_cast, Fin.val_castAdd, ite_eq_left index.isLt]
        exact zero_mul _
      _ = 0 := Fin.sumFin_zero
  have upper : sumFin (fun index : Fin (genus + 1) => weight (Fin.cast size (Fin.natAdd genus index))) =
      sumFin (fun index : Fin (genus + 1) => coefficient table index.val * entry (genus + index.val)) := by
    apply sumFin_congr
    intro index
    dsimp only [weight, evenWeightTangent]
    rewrite [Fin.val_cast, Fin.val_natAdd, ite_eq_right (show ¬genus + index.val < genus by omega0),
      show genus + index.val - genus = index.val by omega0, basis index.val index.isLt]
    rfl
  change coefficient (mul (fromDense (Reciprocal.padded numerator (2 * genus))) table) genus = sumFin weight
  rewrite [coefficient_mul, ← castSum, split, lower, upper, zero_add,
    Prefix.sumFin_eq_prefixSum (K := Canonical) (genus + 1)
      (fun index => coefficient table index * entry (genus + index))]
  calc
    _ = Prefix.prefixSum (genus + 1) (fun index => entry (2 * genus - index) * coefficient table (genus - index)) := by
      apply Prefix.prefixSum_congr
      intro index inside
      rewrite [Reciprocal.padded_coefficient numerator (2 * genus) bound index (by omega0), normalized]
      rfl
    _ = _ := by
      have reversed := Prefix.prefixSum_reverse (genus + 1)
        (fun index => entry (2 * genus - index) * coefficient table (genus - index))
      exact reversed.trans (Prefix.prefixSum_congr (genus + 1) _ _ (fun index inside => by
        rewrite [show genus + 1 - 1 - index = genus - index by omega0,
          show 2 * genus - (genus - index) = genus + index by omega0,
          show genus - (genus - index) = index by omega0]
        exact mul_comm _ _))

/-- A bounded numerator in reciprocal order has padding equal to twice the genus. -/
private def reverseColumn (entries : Data.Vector Canonical (2 * genus + 1)) : CoefficientPolynomial :=
  fromDense (Reciprocal.padded (toDense (fromVector entries)) (2 * genus))

/-- The pivot read with the retained normalized table is the original infinity functional. -/
private theorem normalized_weights_readback (curve : HyperellipticCurve genus) (jet : Jet curve)
    (entries : Data.Vector Canonical (2 * genus + 1)) :
    coefficient (mul (reverseColumn entries) jet.val) genus = evenFunctional curve jet entries := by
  change coefficient (mul (fromDense (Reciprocal.padded (toDense (fromVector entries)) (2 * genus))) jet.val)
    genus = _
  rewrite [weights_readback]
  unfold evenFunctional Weighted.weighted
  exact sumFin_congr (fun position => by
    rewrite [evenWeights_apply]
    rfl)

/-- The changed even column has zero cubic-denominator residue for its own cleared affine derivative.

The raw numerator identity refers to the original corrected column, its
computed pivot tangent and the actual affine radicand variation.
Reciprocal evaluation uses the fixed original degree of the family.
-/
theorem tripleCoefficient_movingColumn_zero (curve : HyperellipticCurve genus)
    (even : curve.polynomial.natDegree = 2 * genus + 2) (jet : Jet curve)
    (variation : CoefficientPolynomial) (variationAffine numerator : DensePolynomial Canonical)
    (index : Fin (2 * genus)) (numeratorBound : numerator.natDegree ≤ 4 * genus + 2)
    (evaluation : ∀ point : Canonical, point ≠ 0 →
      Evaluation.eval variation point = point ^ (2 * genus + 2) * variationAffine.eval point⁻¹)
    (identity : ∀ point : Canonical,
      let tangent := InverseSquareRoot.tangent (radicand curve) jet.val variation
      numerator.eval point =
        (2 * (toDense (fromVector (evenColumnTangent tangent index))).eval point) * curve.polynomial.eval point -
          (toDense (fromVector (evenColumn curve jet index))).eval point * variationAffine.eval point) :
    tripleCoefficient genus genus jet.val numerator = 0 := by
  let tangent := InverseSquareRoot.tangent (radicand curve) jet.val variation
  let entries := evenColumn curve jet index
  let slopeEntries := evenColumnTangent tangent index
  let ordinary := toDense (fromVector entries)
  let slope := toDense (fromVector slopeEntries)
  let slopeProduct := slope * curve.polynomial
  let clearance := 3 * genus + 2 + genus
  let reversed := fromDense (Reciprocal.padded ordinary (2 * genus))
  let cube := mul (mul jet.val jet.val) jet.val
  have slopeSmall : slope.degreeCount ≤ 2 * genus + 1 := fromVector_degreeCount_le slopeEntries
  have originalBound : ordinary.natDegree ≤ 2 * genus := by
    have count := fromVector_degreeCount_le entries
    change ordinary.degreeCount ≤ 2 * genus + 1 at count
    change ordinary.degreeCount - 1 ≤ _
    omega0
  have slopeBound : slopeProduct.natDegree ≤ clearance := by
    have count := degreeCount_mul_le slope curve.polynomial
    have curveCount := DensePolynomial.natDegree_add_one_eq_degreeCount curve.nonzero
    rewrite [even] at curveCount
    change slopeProduct.degreeCount ≤ slope.degreeCount + curve.polynomial.degreeCount - 1 at count
    change slopeProduct.degreeCount - 1 ≤ clearance
    unfold clearance
    omega0
  have numeratorPadded : numerator.natDegree ≤ clearance := by unfold clearance; omega0
  have opposed : CoefficientwiseEqual (fromDense (Reciprocal.padded numerator clearance))
      (add (scale 2 (fromDense (Reciprocal.padded slopeProduct clearance)))
        (scale (-1) (mul reversed variation))) := by
    apply coefficientwise_of_eval_eq_at_nonzero
    intro point nonzero
    have reverseValue : Evaluation.eval reversed point = point ^ (2 * genus) * ordinary.eval point⁻¹ :=
      (fromDense_eval _ point).trans (Reciprocal.padded_identity ordinary (2 * genus) originalBound point nonzero)
    have combined : point ^ clearance = point ^ (2 * genus) * point ^ (2 * genus + 2) := by
      rewrite [← pow_add]
      exact congrArg (fun value : Nat => point ^ value) (by unfold clearance; omega0)
    rewrite [fromDense_eval, Reciprocal.padded_identity _ _ numeratorPadded _ nonzero, identity point⁻¹]
    simp only [Evaluation.eval_add, Evaluation.eval_scale, Evaluation.eval_mul, fromDense_eval,
      Reciprocal.padded_identity _ _ slopeBound _ nonzero, reverseValue, evaluation point nonzero,
      -eq_self, -iff_self]
    change point ^ clearance * (2 * slope.eval point⁻¹ * curve.polynomial.eval point⁻¹ -
      ordinary.eval point⁻¹ * variationAffine.eval point⁻¹) =
      2 * (point ^ clearance * (slope * curve.polynomial).eval point⁻¹) + _
    rewrite [eval_mul]
    calc
      _ = 2 * (point ^ clearance * (slope.eval point⁻¹ * curve.polynomial.eval point⁻¹)) +
          (-1) * (point ^ clearance * (ordinary.eval point⁻¹ * variationAffine.eval point⁻¹)) := by ring1
      _ = _ := by rewrite [combined]; ring1
  have slopeRead := tripleCoefficient_mul_radicand curve even jet (Nat.le_refl genus) jet.property
    (fun _ _ => rfl) slope slopeSmall slopeBound
  have slopeOwner : toVector (2 * genus + 1) (fromDense slope.normalize) = slopeEntries := by
    apply fromVector_normalized_injective
    exact toVector_fromDense_normalized (2 * genus + 1) slope slopeSmall
  rewrite [slopeOwner] at slopeRead
  let rootFactor := 2 * coefficient (radicand curve) 0
  let rootProduct := mul jet.val (InverseSquareRoot.product variation jet.val)
  let rootVariation := scale (-rootFactor⁻¹) rootProduct
  let mixed := coefficient (mul (mul reversed variation) cube) genus
  have rearranged : CoefficientwiseEqual (mul reversed rootVariation)
      (scale (-rootFactor⁻¹) (mul (mul reversed variation) cube)) := by
    apply coefficientwise_of_eval_eq
    intro point
    unfold rootVariation rootProduct cube InverseSquareRoot.product
    simp only [Evaluation.eval_mul, Evaluation.eval_scale, -eq_self, -iff_self]
    ring1
  have mixedRead : Weighted.weighted (evenWeightTangent rootVariation) entries = -rootFactor⁻¹ * mixed := by
    have weighted := (weights_readback entries rootVariation).symm
    exact weighted.trans ((rearranged genus).trans (coefficient_scale _ _ _))
  have tangentZero := evenColumnTangent_reciprocal_zero curve jet variation index
  change evenFunctional curve jet slopeEntries + Weighted.weighted (evenWeightTangent rootVariation) entries = 0
    at tangentZero
  rewrite [mixedRead] at tangentZero
  have nonzero : rootFactor ≠ 0 :=
    ExplicitField.mul_ne_zero (by decide +kernel : (2 : Canonical) ≠ 0) (radicand_zero_nonzero curve)
  have cancel := ExplicitField.mul_inv_cancel rootFactor nonzero
  have value := coefficientwise_mul opposed (Coefficient.coefficientwise_refl cube) genus
  rewrite [coefficient_mul_add_left, coefficient_mul_scale_left, coefficient_mul_scale_left] at value
  change tripleCoefficient genus genus jet.val numerator =
    2 * tripleCoefficient genus genus jet.val slopeProduct + (-1) * mixed at value
  rewrite [value, slopeRead]
  calc
    _ = rootFactor * evenFunctional curve jet slopeEntries - (rootFactor * rootFactor⁻¹) * mixed := by
      rewrite [cancel]
      unfold rootFactor
      ring1
    _ = rootFactor * (evenFunctional curve jet slopeEntries + -rootFactor⁻¹ * mixed) := by ring1
    _ = 0 := by rewrite [tangentZero]; exact mul_zero _

/-- The original corrected column's second variation has zero fifth-power reciprocal residue.

The supplied reciprocal numerator is identified by its cleared second
Leibniz expression at nonzero spatial inputs. Twice differentiating the
normalized even functional makes the logarithmic coefficient vanish on
the same retained table through genus order.
-/
theorem secondMovingColumn_coefficient_zero (curve : HyperellipticCurve genus) (jet : Jet curve)
    (family : GaussianBivariate) (parameter : Canonical) (index : Fin (2 * genus))
    (reversed : CoefficientPolynomial)
    (identity : ∀ point : Canonical, point ≠ 0 →
      let variation := radicandVariation family parameter
      let tangent := InverseSquareRoot.tangent (radicand curve) jet.val variation
      let ordinary := Evaluation.eval (fromDense (Reciprocal.padded
        (toDense (fromVector (evenColumn curve jet index))) (2 * genus))) point
      let first := Evaluation.eval (fromDense (Reciprocal.padded
        (toDense (fromVector (evenColumnTangent tangent index))) (2 * genus))) point
      let second := Evaluation.eval (fromDense (Reciprocal.padded
        (toDense (fromVector (jet.evenColumnSecondVariation family parameter index))) (2 * genus))) point
      let value := Evaluation.eval (radicand curve) point
      let firstRadicand := Evaluation.eval variation point
      let secondRadicand := Evaluation.eval (radicandSecondVariation family parameter) point
      Evaluation.eval reversed point =
        4 * (second * value * value) - 4 * (first * value * firstRadicand) -
          2 * (ordinary * value * secondRadicand) + 3 * (ordinary * firstRadicand * firstRadicand)) :
    coefficient (mul reversed (fromDense (Dense.Power.power (toDense jet.val) 5))) genus = 0 := by
  let original := radicand curve
  let firstRadicand := radicandVariation family parameter
  let secondRadicand := radicandSecondVariation family parameter
  let tangent := InverseSquareRoot.tangent original jet.val firstRadicand
  let second := jet.secondParameterTable family parameter
  let ordinaryEntries := evenColumn curve jet index
  let firstEntries := evenColumnTangent tangent index
  let secondEntries := jet.evenColumnSecondVariation family parameter index
  let ordinary := reverseColumn ordinaryEntries
  let first := reverseColumn firstEntries
  let last := reverseColumn secondEntries
  let valueProduct := InverseSquareRoot.product original jet.val
  let firstProduct := InverseSquareRoot.productTangent original jet.val firstRadicand tangent
  let secondProduct :=
    InverseSquareRoot.productSecondVariation original jet.val firstRadicand secondRadicand tangent second
  let valueColumn := mul ordinary jet.val
  let firstColumn := add (mul first jet.val) (mul ordinary tangent)
  let secondColumn := add (add (mul last jet.val) (scale 2 (mul first tangent))) (mul ordinary second)
  have valueZero : coefficient valueColumn genus = 0 := by
    change coefficient (mul (reverseColumn ordinaryEntries) jet.val) genus = _
    rewrite [normalized_weights_readback]
    exact evenColumn_zero curve jet index
  have firstZero : coefficient firstColumn genus = 0 := by
    change coefficient (add (mul (reverseColumn firstEntries) jet.val)
      (mul (reverseColumn ordinaryEntries) tangent)) genus = _
    rewrite [coefficient_add, normalized_weights_readback]
    change evenFunctional curve jet firstEntries + coefficient
      (mul (fromDense (Reciprocal.padded (toDense (fromVector ordinaryEntries)) (2 * genus))) tangent) genus = _
    rewrite [weights_readback]
    exact jet.evenColumnTangent_normalized_zero firstRadicand index
  have secondZero : coefficient secondColumn genus = 0 := by
    change coefficient (add (add (mul (reverseColumn secondEntries) jet.val)
      (scale 2 (mul (reverseColumn firstEntries) tangent))) (mul (reverseColumn ordinaryEntries) second)) genus = _
    rewrite [coefficient_add, coefficient_add, normalized_weights_readback, coefficient_scale]
    change evenFunctional curve jet secondEntries +
      2 * coefficient (mul (fromDense (Reciprocal.padded (toDense (fromVector firstEntries)) (2 * genus)))
        tangent) genus +
      coefficient (mul (fromDense (Reciprocal.padded (toDense (fromVector ordinaryEntries)) (2 * genus)))
        second) genus = _
    rewrite [weights_readback, weights_readback]
    exact jet.evenColumnSecondVariation_zero family parameter index
  have valueNormalization : Coefficient.EqualBelow (genus + 1) valueProduct
      (Basic.constant (coefficient original 0)) :=
    jet.property.product_truncation
  have firstNormalization : Coefficient.EqualBelow (genus + 1) firstProduct
      (Basic.constant (coefficient firstRadicand 0)) :=
    jet.property.productTangent_truncation (radicand_zero_nonzero curve) firstRadicand
  have secondNormalization : Coefficient.EqualBelow (genus + 1) secondProduct
      (Basic.constant (coefficient secondRadicand 0)) := by
    change Coefficient.EqualBelow (genus + 1) secondProduct
      (Basic.constant (coefficient (radicandSecondVariation family parameter) 0))
    rewrite [radicandSecondVariation_zero family parameter]
    exact jet.secondParameterTable_truncation family parameter
  have rearranged : CoefficientwiseEqual (mul reversed (fromDense (Dense.Power.power (toDense jet.val) 5)))
      (add (add (scale 4 (mul valueProduct (mul valueProduct secondColumn)))
        (scale (-4) (mul valueProduct (mul firstProduct firstColumn))))
        (add (scale 3 (mul firstProduct (mul firstProduct valueColumn)))
          (scale (-2) (mul valueProduct (mul secondProduct valueColumn))))) := by
    apply coefficientwise_of_eval_eq_at_nonzero
    intro point nonzero
    have source := identity point nonzero
    change Evaluation.eval reversed point =
      4 * (Evaluation.eval last point * Evaluation.eval original point * Evaluation.eval original point) -
        4 * (Evaluation.eval first point * Evaluation.eval original point * Evaluation.eval firstRadicand point) -
        2 * (Evaluation.eval ordinary point * Evaluation.eval original point * Evaluation.eval secondRadicand point) +
        3 * (Evaluation.eval ordinary point * Evaluation.eval firstRadicand point *
          Evaluation.eval firstRadicand point) at source
    simp only [valueProduct, firstProduct, secondProduct, valueColumn, firstColumn, secondColumn,
      InverseSquareRoot.productTangent, InverseSquareRoot.productSecondVariation_eval, InverseSquareRoot.product,
      Evaluation.eval_add, Evaluation.eval_scale, Evaluation.eval_mul, fromDense_eval, Dense.Power.eval_power,
      toDense_eval, -eq_self, -iff_self]
    rewrite [source]
    ring1
  have multiplyZero {left right : CoefficientPolynomial} {constant : Canonical}
      (normalization : Coefficient.EqualBelow (genus + 1) left (Basic.constant constant))
      (zero : coefficient right genus = 0) : coefficient (mul left right) genus = 0 :=
    (coefficient_mul_constant_prefix normalization right).trans
      ((congrArg (constant * ·) zero).trans (mul_zero constant))
  have constantSecond : coefficient (mul valueProduct (mul valueProduct secondColumn)) genus = 0 :=
    multiplyZero valueNormalization (multiplyZero valueNormalization secondZero)
  have changedFirst : coefficient (mul valueProduct (mul firstProduct firstColumn)) genus = 0 :=
    multiplyZero valueNormalization (multiplyZero firstNormalization firstZero)
  have changedValue : coefficient (mul firstProduct (mul firstProduct valueColumn)) genus = 0 :=
    multiplyZero firstNormalization (multiplyZero firstNormalization valueZero)
  have secondValue : coefficient (mul valueProduct (mul secondProduct valueColumn)) genus = 0 :=
    multiplyZero valueNormalization (multiplyZero secondNormalization valueZero)
  rewrite [rearranged genus]
  simp only [coefficient_add, coefficient_scale, constantSecond, changedFirst, changedValue, secondValue,
    -eq_self, -iff_self]
  ring1

end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients

end
