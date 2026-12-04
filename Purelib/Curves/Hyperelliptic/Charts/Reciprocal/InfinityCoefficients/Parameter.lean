module

public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients
public import Purelib.Polynomial.Ascending.Gaussian.InverseSquareRoot.Tangent
public import Purelib.Polynomial.Dense.Bivariate.Derivative
import Purelib.Data.Gaussian.Field
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Tactic.Ring

/-! # Parameter derivatives of hyperelliptic infinity coefficients

The original bivariate derivative keeps every outer slot of the reciprocal
radicand. In even degree the moving pivot correction cancels the exact
finite infinity coefficient and its first two parameter derivatives.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.LinearAlgebra.Vector
open Purelib.Polynomial
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Polynomial.Ascending.Gaussian.Coefficient (coefficient EqualBelow)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Bivariate
open Purelib.Polynomial.Dense.Bivariate.Basic (GaussianBivariate)
open Purelib.Algebra.FiniteSum.Fin (sumFin_congr sumFin_add)

variable {genus : Nat}

/-- Compute the original parameter variation in the reciprocal coefficient order.

The original descending outer slots become ascending reciprocal slots.
In particular a zero leading variation keeps its constant reciprocal slot.
-/
@[expose] def radicandVariation (family : GaussianBivariate) (parameter : Canonical) : CoefficientPolynomial :=
  ⟨(Specialization.atInner parameter (Bivariate.Derivative.inner family)).coeffs⟩

/-- The reciprocal variation constant is the derivative of the same original leading coefficient. -/
theorem radicandVariation_zero (family : GaussianBivariate) (parameter : Canonical) :
    coefficient (radicandVariation family parameter) 0 =
      (Dense.Derivative.derivative (family.coeffs.headD 0)).eval parameter := by
  cases family with
  | mk coefficients =>
    cases coefficients with
    | nil =>
        change 0 = (Dense.Derivative.derivative (0 : Dense.Basic.DensePolynomial Canonical)).eval parameter
        rewrite [Dense.Derivative.derivative_zero]
        exact (Dense.Basic.DensePolynomial.eval_zero parameter).symm
    | cons head tail => rfl

/-- At a regular original parameter, the reciprocal radicand is the exact evaluated original coefficient table.

The original leading coefficient certificate ensures that normalizing
the specialized fibre removes no slots before reciprocal readback.
-/
theorem radicand_eq_atInner (curve : HyperellipticCurve genus) (family : GaussianBivariate)
    (parameter : Canonical) (fibre : curve.polynomial = Specialization.atInner parameter family)
    (leadingNonzero : (family.coeffs.headD 0).eval parameter ≠ 0) :
    radicand curve = ⟨(Specialization.atInner parameter family).coeffs⟩ := by
  unfold radicand
  rewrite [fibre, (Specialization.atInner_leading_of_head_ne_zero family parameter leadingNonzero).normalized]
  rfl

/-- The same original reciprocal table and evaluated parameter derivative satisfy the exact tangent equation. -/
theorem Jet.radicandVariation_truncation {curve : HyperellipticCurve genus} (jet : Jet curve)
    (family : GaussianBivariate) (parameter : Canonical) :
    EqualBelow (genus + 1)
      (InverseSquareRoot.productTangent (radicand curve) jet.val (radicandVariation family parameter)
        (InverseSquareRoot.tangent (radicand curve) jet.val (radicandVariation family parameter)))
      (Ascending.Gaussian.Basic.constant
        ((Dense.Derivative.derivative (family.coeffs.headD 0)).eval parameter)) := by
  rewrite [← radicandVariation_zero family parameter]
  exact jet.property.productTangent_truncation (radicand_zero_nonzero curve) _

/-- The second parameter derivative in the same original reciprocal coefficient order. -/
@[expose] def radicandSecondVariation (family : GaussianBivariate) (parameter : Canonical) : CoefficientPolynomial :=
  radicandVariation (Bivariate.Derivative.inner family) parameter

/-- The second reciprocal variation constant is the second derivative of the original leading coefficient. -/
theorem radicandSecondVariation_zero (family : GaussianBivariate) (parameter : Canonical) :
    coefficient (radicandSecondVariation family parameter) 0 =
      (Dense.Derivative.derivative (Dense.Derivative.derivative (family.coeffs.headD 0))).eval parameter := by
  unfold radicandSecondVariation
  rewrite [radicandVariation_zero]
  cases family with
  | mk coefficients =>
    cases coefficients with
    | nil =>
        exact congrArg (fun entry : Dense.Basic.DensePolynomial Canonical =>
          (Dense.Derivative.derivative entry).eval parameter) Dense.Derivative.derivative_zero.symm
    | cons head tail => rfl

/-- Compute the first and second changes of the same retained normalized coefficient table.

The radicand derivatives are supplied in the original reciprocal order.
The computed first tangent is shared with the second product calculation.
-/
def Jet.parameterVariations {curve : HyperellipticCurve genus} (jet : Jet curve)
    (variation radicandSecond : CoefficientPolynomial) : CoefficientPolynomial × CoefficientPolynomial :=
  let original := radicand curve
  let tangent := InverseSquareRoot.tangent original jet.val variation
  ⟨tangent, InverseSquareRoot.secondVariation original jet.val variation radicandSecond tangent⟩

/-- The first result is the original normalized tangent on the supplied radicand variation. -/
theorem Jet.parameterVariations_tangent {curve : HyperellipticCurve genus} (jet : Jet curve)
    (variation radicandSecond : CoefficientPolynomial) :
    (jet.parameterVariations variation radicandSecond).1 =
      InverseSquareRoot.tangent (radicand curve) jet.val variation := (rfl)

/-- Compute the second parameter derivative of the retained normalized reciprocal table.

Both radicand derivatives use the original family slots. The first tangent
of this same retained table enters the second product derivative.
-/
def Jet.secondParameterTable {curve : HyperellipticCurve genus} (jet : Jet curve)
    (family : GaussianBivariate) (parameter : Canonical) : CoefficientPolynomial :=
  (jet.parameterVariations (radicandVariation family parameter) (radicandSecondVariation family parameter)).2

/-- The stored normalization has exactly the second derivative of its original leading term. -/
theorem Jet.secondParameterTable_truncation {curve : HyperellipticCurve genus} (jet : Jet curve)
    (family : GaussianBivariate) (parameter : Canonical) :
    let variation := radicandVariation family parameter
    let tangent := InverseSquareRoot.tangent (radicand curve) jet.val variation
    EqualBelow (genus + 1)
      (InverseSquareRoot.productSecondVariation (radicand curve) jet.val variation
        (radicandSecondVariation family parameter) tangent (jet.secondParameterTable family parameter))
      (Ascending.Gaussian.Basic.constant
        ((Dense.Derivative.derivative (Dense.Derivative.derivative (family.coeffs.headD 0))).eval parameter)) := by
  change EqualBelow (genus + 1) _ (Ascending.Gaussian.Basic.constant _)
  rewrite [← radicandSecondVariation_zero family parameter]
  exact jet.property.productSecondVariation_truncation (radicand_zero_nonzero curve)
    (radicandVariation family parameter) (radicandSecondVariation family parameter)

/-- The second derivative of the fixed normalized constant coefficient is zero. -/
theorem Jet.secondParameterTable_zero {curve : HyperellipticCurve genus} (jet : Jet curve)
    (family : GaussianBivariate) (parameter : Canonical) :
    coefficient (jet.secondParameterTable family parameter) 0 = 0 :=
  jet.property.secondVariation_coefficient_zero (radicandVariation family parameter)
    (radicandSecondVariation family parameter)

/-- The parameter variation of an even-degree infinity weight.

Weights below the pivot remain zero. Each remaining weight reads the same
shifted coefficient from the computed inverse-root tangent table.
-/
@[expose] def evenWeightTangent (jetTangent : CoefficientPolynomial) (position : Fin (2 * genus + 1)) : Canonical :=
  if position.val < genus then 0 else coefficient jetTangent (position.val - genus)

/-- A derivative table with zero constant reads zero at the original even pivot. -/
private theorem evenWeightTangent_pivot (jetChange : CoefficientPolynomial)
    (constantZero : coefficient jetChange 0 = 0) :
    evenWeightTangent jetChange (pivot genus) = 0 := by
  unfold evenWeightTangent
  change (if genus < genus then 0 else coefficient jetChange (genus - genus)) = 0
  rewrite [ite_eq_right (Nat.lt_irrefl genus), Nat.sub_self]
  exact constantZero

/-- The parameter tangent of a corrected column has a single changing pivot entry.

Every original unit entry stays fixed. The pivot subtracts the changing
weight of the original nonpivot coordinate.
-/
@[expose] def evenColumnTangent (jetTangent : CoefficientPolynomial) (index : Fin (2 * genus)) :
    Data.Vector Canonical (2 * genus + 1) :=
  let amount := -evenWeightTangent jetTangent (nonpivot index)
  vectorOfFn fun position => if position = pivot genus then amount else 0

/-- Read the actual tangent pivot correction at a bounded numerator position. -/
theorem evenColumnTangent_apply (jetTangent : CoefficientPolynomial) (index : Fin (2 * genus))
    (position : Fin (2 * genus + 1)) :
    evenColumnTangent jetTangent index position =
      if position = pivot genus then -evenWeightTangent jetTangent (nonpivot index) else 0 := by
  unfold evenColumnTangent
  exact vectorOfFn_apply (fun position =>
    if position = pivot genus then -evenWeightTangent jetTangent (nonpivot index) else 0) position

/-- The weighted derivative numerator reads only the original pivot. -/
private theorem weighted_evenColumnTangent (jetChange : CoefficientPolynomial) (index : Fin (2 * genus))
    (weights : Fin (2 * genus + 1) → Canonical) :
    Weighted.weighted weights (evenColumnTangent jetChange index) =
      -evenWeightTangent jetChange (nonpivot index) * weights (pivot genus) := by
  unfold Weighted.weighted
  exact (sumFin_congr (fun position => by
    rewrite [evenColumnTangent_apply]
    exact mul_comm _ _)).trans (Weighted.indicator_mul (pivot genus) (-evenWeightTangent jetChange (nonpivot index))
      weights)

/-- The normalized weight variation cancels the matching change of the corrected numerator. -/
private theorem evenColumnChange_zero (curve : HyperellipticCurve genus) (jet : Jet curve)
    (jetChange : CoefficientPolynomial) (constantZero : coefficient jetChange 0 = 0) (index : Fin (2 * genus)) :
    evenFunctional curve jet (evenColumnTangent jetChange index) +
      Weighted.weighted (evenWeightTangent jetChange) (evenColumn curve jet index) = 0 := by
  let weights := evenWeightTangent (genus := genus) jetChange
  have pivotChange : weights (pivot genus) = 0 := evenWeightTangent_pivot jetChange constantZero
  have changingNumerator : evenFunctional curve jet (evenColumnTangent jetChange index) =
      -weights (nonpivot index) := by
    unfold evenFunctional
    rewrite [weighted_evenColumnTangent, evenWeights_pivot, mul_one]
    rfl
  have changingWeights : Weighted.weighted weights (evenColumn curve jet index) = weights (nonpivot index) := by
    change Weighted.weighted weights
      (Weighted.removePivot (evenWeights curve jet) (Unit.unitVector (nonpivot index)) (pivot genus)) = _
    rewrite [Weighted.removePivot, Weighted.weighted_bump, pivotChange, mul_zero, add_zero]
    exact Unit.weighted_right_unit weights (nonpivot index)
  change evenFunctional curve jet (evenColumnTangent jetChange index) +
    Weighted.weighted weights (evenColumn curve jet index) = 0
  rewrite [changingNumerator, changingWeights]
  exact neg_add_cancel _

/-- The first parameter derivative of the normalized even infinity functional vanishes. -/
theorem Jet.evenColumnTangent_normalized_zero {curve : HyperellipticCurve genus} (jet : Jet curve)
    (variation : CoefficientPolynomial) (index : Fin (2 * genus)) :
    let tangent := InverseSquareRoot.tangent (radicand curve) jet.val variation
    evenFunctional curve jet (evenColumnTangent tangent index) +
      Weighted.weighted (evenWeightTangent tangent) (evenColumn curve jet index) = 0 :=
  evenColumnChange_zero curve jet (InverseSquareRoot.tangent (radicand curve) jet.val variation)
    (jet.property.tangent_coefficient_zero variation) index

/-- The second parameter derivative of the original corrected numerator uses its original pivot.

The second normalized reciprocal table supplies the weight of the original
nonpivot index. Only the correction at the original pivot changes.
-/
def Jet.evenColumnSecondVariation {curve : HyperellipticCurve genus} (jet : Jet curve)
    (family : GaussianBivariate) (parameter : Canonical) (index : Fin (2 * genus)) :
    Data.Vector Canonical (2 * genus + 1) :=
  evenColumnTangent (jet.secondParameterTable family parameter) index

/-- The second result on the original family derivatives gives the same corrected-column second variation. -/
theorem Jet.parameterVariations_columnSecond {curve : HyperellipticCurve genus} (jet : Jet curve)
    (family : GaussianBivariate) (parameter : Canonical) (index : Fin (2 * genus)) :
    evenColumnTangent
      (jet.parameterVariations (radicandVariation family parameter) (radicandSecondVariation family parameter)).2
      index = jet.evenColumnSecondVariation family parameter index := (rfl)

/-- Read the second correction at any original even numerator position. -/
theorem Jet.evenColumnSecondVariation_apply {curve : HyperellipticCurve genus} (jet : Jet curve)
    (family : GaussianBivariate) (parameter : Canonical) (index : Fin (2 * genus))
    (position : Fin (2 * genus + 1)) :
    jet.evenColumnSecondVariation family parameter index position =
      if position = pivot genus then -evenWeightTangent (jet.secondParameterTable family parameter) (nonpivot index)
      else 0 :=
  evenColumnTangent_apply (jet.secondParameterTable family parameter) index position

/-- The second parameter derivative of the retained normalized even infinity functional vanishes.

The mixed term pairs the two first derivatives at the same pivot. Its
weight is zero, leaving the second normalized weight and numerator
corrections to cancel at the original nonpivot index.
-/
theorem Jet.evenColumnSecondVariation_zero {curve : HyperellipticCurve genus} (jet : Jet curve)
    (family : GaussianBivariate) (parameter : Canonical) (index : Fin (2 * genus)) :
    let variation := radicandVariation family parameter
    let tangent := InverseSquareRoot.tangent (radicand curve) jet.val variation
    let second := jet.secondParameterTable family parameter
    evenFunctional curve jet (jet.evenColumnSecondVariation family parameter index) +
      2 * Weighted.weighted (evenWeightTangent tangent) (evenColumnTangent tangent index) +
      Weighted.weighted (evenWeightTangent second) (evenColumn curve jet index) = 0 := by
  let variation := radicandVariation family parameter
  let tangent := InverseSquareRoot.tangent (radicand curve) jet.val variation
  let second := jet.secondParameterTable family parameter
  have pivotTangent : evenWeightTangent tangent (pivot genus) = 0 :=
    evenWeightTangent_pivot tangent (jet.property.tangent_coefficient_zero variation)
  have mixed : Weighted.weighted (evenWeightTangent tangent) (evenColumnTangent tangent index) = 0 := by
    rewrite [weighted_evenColumnTangent, pivotTangent, mul_zero]
    rfl
  change evenFunctional curve jet (evenColumnTangent second index) +
    2 * Weighted.weighted (evenWeightTangent tangent) (evenColumnTangent tangent index) +
    Weighted.weighted (evenWeightTangent second) (evenColumn curve jet index) = 0
  rewrite [mixed, mul_zero, add_zero]
  exact evenColumnChange_zero curve jet second (jet.secondParameterTable_zero family parameter) index

/-- The coefficient still vanishes when the reciprocal inverse root includes its changing leading-coefficient scale.

The supplied family variation contributes its actual leading derivative.
The normalization factor multiplies the original corrected column's already
vanishing finite infinity coefficient.
-/
private theorem evenColumnTangent_unnormalized_zero (curve : HyperellipticCurve genus) (jet : Jet curve)
    (variation : CoefficientPolynomial) (index : Fin (2 * genus)) :
    let tangent := InverseSquareRoot.tangent (radicand curve) jet.val variation
    let leadingScale := coefficient variation 0 / (2 * coefficient (radicand curve) 0)
    evenFunctional curve jet (evenColumnTangent tangent index) +
      Weighted.weighted (fun position =>
        evenWeightTangent tangent position - leadingScale * evenWeights curve jet position)
        (evenColumn curve jet index) = 0 := by
  let tangent := InverseSquareRoot.tangent (radicand curve) jet.val variation
  let leadingScale := coefficient variation 0 / (2 * coefficient (radicand curve) 0)
  let column := evenColumn curve jet index
  have weightedScale :
      Weighted.weighted (fun position => -leadingScale * evenWeights curve jet position) column = 0 := by
    rewrite [Weighted.weighted_scale]
    change -leadingScale * evenFunctional curve jet column = 0
    rewrite [evenColumn_zero, mul_zero]
    rfl
  have split : Weighted.weighted (fun position =>
      evenWeightTangent tangent position - leadingScale * evenWeights curve jet position) column =
      Weighted.weighted (evenWeightTangent tangent) column := by
    unfold Weighted.weighted at weightedScale ⊢
    calc
      _ = _ := (sumFin_congr (fun position => by ring1)).trans (sumFin_add
        (fun position => evenWeightTangent tangent position * column position)
        (fun position => (-leadingScale * evenWeights curve jet position) * column position))
      _ = _ := by rewrite [weightedScale, add_zero]; rfl
  change evenFunctional curve jet (evenColumnTangent tangent index) + _ = 0
  rewrite [split]
  exact jet.evenColumnTangent_normalized_zero variation index

/-- The actual reciprocal derivative coefficients give zero finite residue for every moving even column.

The weight on the original corrected numerator comes from the finite
reciprocal derivative `-H (D H²) / (2 l)`. The original reciprocal weights
multiply the computed numerator variation at the same pivot.
-/
theorem evenColumnTangent_reciprocal_zero (curve : HyperellipticCurve genus) (jet : Jet curve)
    (variation : CoefficientPolynomial) (index : Fin (2 * genus)) :
    let tangent := InverseSquareRoot.tangent (radicand curve) jet.val variation
    let inverseRootVariation := Arithmetic.scale (-(2 * coefficient (radicand curve) 0)⁻¹)
      (Arithmetic.mul jet.val (InverseSquareRoot.product variation jet.val))
    evenFunctional curve jet (evenColumnTangent tangent index) +
      Weighted.weighted (evenWeightTangent inverseRootVariation) (evenColumn curve jet index) = 0 := by
  let tangent := InverseSquareRoot.tangent (radicand curve) jet.val variation
  let inverseRootVariation := Arithmetic.scale (-(2 * coefficient (radicand curve) 0)⁻¹)
    (Arithmetic.mul jet.val (InverseSquareRoot.product variation jet.val))
  let leadingScale := coefficient variation 0 / (2 * coefficient (radicand curve) 0)
  have weight (position : Fin (2 * genus + 1)) :
      evenWeightTangent inverseRootVariation position =
        evenWeightTangent tangent position - leadingScale * evenWeights curve jet position := by
    unfold evenWeightTangent
    rewrite [evenWeights_apply]
    by_cases low : position.val < genus
    · rewrite [ite_eq_left low, ite_eq_left low, ite_eq_left low]
      ring1
    · rewrite [ite_eq_right low, ite_eq_right low, ite_eq_right low]
      unfold inverseRootVariation
      rewrite [Arithmetic.coefficient_scale]
      exact (InverseSquareRoot.tangent_coefficient_unnormalized (radicand curve) jet.val variation _).symm
  change evenFunctional curve jet (evenColumnTangent tangent index) + _ = 0
  have weighted : Weighted.weighted (evenWeightTangent inverseRootVariation) (evenColumn curve jet index) =
      Weighted.weighted (fun position =>
        evenWeightTangent tangent position - leadingScale * evenWeights curve jet position)
        (evenColumn curve jet index) := by
    unfold Weighted.weighted
    apply sumFin_congr
    intro position
    rewrite [weight position]
    rfl
  rewrite [weighted]
  exact evenColumnTangent_unnormalized_zero curve jet variation index

end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients

end
