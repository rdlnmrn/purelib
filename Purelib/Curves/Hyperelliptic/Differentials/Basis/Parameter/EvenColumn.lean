module

public import Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter.Residue
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients.Parameter
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients.Residue.Variation
import Purelib.Data.Gaussian.Field
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Polynomial.Dense.Bivariate.Derivative
import Purelib.Polynomial.Dense.Gaussian.Reciprocal.Padded
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # Certified affine reduction of moving even basis columns -/

public section

namespace Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients
open Purelib.Curves.Hyperelliptic.Differentials.OddPower
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Derivative
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Reduction (Preparation)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List.Map (length_map map_map)
open Purelib.Data.List.Reverse (map_reverse)
open Purelib.Polynomial
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Polynomial.Ascending.Gaussian.Dense.Evaluation
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Basic.DensePolynomial
open Purelib.Polynomial.Dense.Bivariate
open Purelib.Polynomial.Dense.Bivariate.Basic (GaussianBivariate)
open Purelib.Polynomial.Dense.Gaussian

variable {genus : Nat}

/-- Form the ascending first-order parameter lines over the same retained coefficient positions. -/
private def parameterLines (parameter : Canonical) :
    {count : Nat} → Data.Vector Canonical count → Data.Vector Canonical count → List (DensePolynomial Canonical)
  | _, .nil, .nil => []
  | _, .cons value values, .cons tangent tangents =>
      ⟨[tangent, value - tangent * parameter]⟩ :: parameterLines parameter values tangents

/-- Evaluating the anchored lines yields the original coefficient vector. -/
private theorem parameterLines_value (parameter : Canonical) :
    {count : Nat} → (values tangents : Data.Vector Canonical count) →
    (parameterLines parameter values tangents).map (·.eval parameter) = (fromVector values).coefficients
  | _, .nil, .nil => rfl
  | _, .cons value values, .cons tangent tangents => by
      have evaluated :
          (⟨[tangent, value - tangent * parameter]⟩ : DensePolynomial Canonical).eval parameter = value := by
        change (0 * parameter + tangent) * parameter + (value - tangent * parameter) = value
        ring1
      change (⟨[tangent, value - tangent * parameter]⟩ : DensePolynomial Canonical).eval parameter ::
          (parameterLines parameter values tangents).map (·.eval parameter) =
        value :: (fromVector values).coefficients
      rewrite [evaluated, parameterLines_value parameter values tangents]
      rfl

/-- Evaluating the finite derivatives of the anchored lines yields the same tangent vector. -/
private theorem parameterLines_tangent (parameter : Canonical) :
    {count : Nat} → (values tangents : Data.Vector Canonical count) →
    (parameterLines parameter values tangents).map (fun entry =>
      (Dense.Derivative.derivative entry).eval parameter) = (fromVector tangents).coefficients
  | _, .nil, .nil => rfl
  | _, .cons value values, .cons tangent tangents => by
      let line : DensePolynomial Canonical := ⟨[tangent, value - tangent * parameter]⟩
      have evaluated : (Dense.Derivative.derivative line).eval parameter = tangent := by
        rewrite [Dense.Derivative.eval_derivative]
        change ((0 * parameter + 0) * parameter + (0 * parameter + tangent)) = tangent
        ring1
      change (Dense.Derivative.derivative line).eval parameter ::
          (parameterLines parameter values tangents).map (fun entry =>
            (Dense.Derivative.derivative entry).eval parameter) =
        tangent :: (fromVector tangents).coefficients
      rewrite [evaluated, parameterLines_tangent parameter values tangents]
      rfl

/-- The first-order parameter representative of the actual corrected even basis numerator.

The anchored value uses the original corrected vector. Its affine slope
uses the moving pivot from the original bivariate radicand derivative.
-/
def evenColumnFamily (family : GaussianBivariate) (parameter : Canonical)
    (curve : HyperellipticCurve genus) (jet : Jet curve) (index : Fin (2 * genus)) : GaussianBivariate :=
  let tangent := InverseSquareRoot.tangent (radicand curve) jet.val (radicandVariation family parameter)
  ⟨(parameterLines parameter (evenColumn curve jet index) (evenColumnTangent tangent index)).reverse⟩

/-- Specialization of the anchor recovers the exact original corrected even coefficient vector. -/
theorem evenColumnFamily_value (family : GaussianBivariate) (parameter : Canonical)
    (curve : HyperellipticCurve genus) (jet : Jet curve) (index : Fin (2 * genus)) :
    Specialization.atInner parameter (evenColumnFamily family parameter curve jet index) =
      toDense (fromVector (evenColumn curve jet index)) := by
  apply DensePolynomial.ext
  change (List.reverse _).map (fun entry : DensePolynomial Canonical => entry.eval parameter) =
    (fromVector (evenColumn curve jet index)).coefficients.reverse
  rewrite [map_reverse, parameterLines_value]
  rfl

/-- The original bivariate inner derivative reads the exact computed moving pivot tangent. -/
theorem evenColumnFamily_tangent (family : GaussianBivariate) (parameter : Canonical)
    (curve : HyperellipticCurve genus) (jet : Jet curve) (index : Fin (2 * genus)) :
    let tangent := InverseSquareRoot.tangent (radicand curve) jet.val (radicandVariation family parameter)
    Specialization.atInner parameter (Bivariate.Derivative.inner (evenColumnFamily family parameter curve jet index)) =
      toDense (fromVector (evenColumnTangent tangent index)) := by
  dsimp only
  apply DensePolynomial.ext
  change ((List.reverse _).map Dense.Derivative.derivative).map (·.eval parameter) = _
  rewrite [map_map, map_reverse]
  change (List.map (fun entry : DensePolynomial Canonical =>
    (Dense.Derivative.derivative entry).eval parameter) _).reverse = _
  rewrite [parameterLines_tangent]
  rfl

/-- Normalizing the anchored numerator gives the original bounded even basis column. -/
theorem evenColumnFamily_column (family : GaussianBivariate) (parameter : Canonical)
    (curve : HyperellipticCurve genus) (even : curve.polynomial.natDegree = 2 * genus + 2)
    (jet : Jet curve) (index : Fin (2 * genus)) :
    (Specialization.atInner parameter (evenColumnFamily family parameter curve jet index)).normalize =
      column curve jet index := by
  rewrite [evenColumnFamily_value]
  cases shape : curve.degreeShape with
  | odd odd =>
      have impossible := even.symm.trans odd
      omega0
  | even admitted =>
      rewrite [column, shape, evenColumns_apply]
      rfl

variable (family : GaussianBivariate) (parameter : Canonical)
variable (fibre : Parameter.Fibre (genus := genus) family parameter)
variable (jet : Jet fibre.val) (index : Fin (2 * genus))

/-- The differentiated family has the original even outer slot count, even when its first slots specialize to zero. -/
theorem variation_slots (even : fibre.val.polynomial.natDegree = 2 * genus + 2)
    (leadingNonzero : (family.coeffs.headD 0).eval parameter ≠ 0) :
    (Specialization.atInner parameter (Bivariate.Derivative.inner family)).coeffs.length = 2 * genus + 2 + 1 := by
  have original := congrArg (fun value : DensePolynomial Canonical => value.natDegree) fibre.property
  have leading := Specialization.atInner_leading_of_head_ne_zero family parameter leadingNonzero
  change fibre.val.polynomial.natDegree = (Specialization.atInner parameter family).natDegree at original
  rewrite [even, leading.degree_eq] at original
  change ((family.coeffs.map Dense.Derivative.derivative).map (·.eval parameter)).length = _
  rewrite [length_map, length_map]
  omega0

/-- The actual cleared derivative numerator stays within the even finite residue order. -/
theorem evenColumnFamily_derivative_bound (even : fibre.val.polynomial.natDegree = 2 * genus + 2)
    (leadingNonzero : (family.coeffs.headD 0).eval parameter ≠ 0) (scale : Canonical) :
    (Parameter.differential family parameter fibre
      (evenColumnFamily family parameter fibre.val jet index) 0 scale).numerator.natDegree ≤ 4 * genus + 2 := by
  let tangent := InverseSquareRoot.tangent (radicand fibre.val) jet.val (radicandVariation family parameter)
  let ordinary := toDense (fromVector (evenColumn fibre.val jet index))
  let slope := toDense (fromVector (evenColumnTangent tangent index))
  let variationAffine := Specialization.atInner parameter (Bivariate.Derivative.inner family)
  change ((Specialization.atInner parameter (Bivariate.Derivative.inner
    (evenColumnFamily family parameter fibre.val jet index)) * fibre.val.polynomial).scale 2 -
    (Specialization.atInner parameter (evenColumnFamily family parameter fibre.val jet index) *
      variationAffine).scale (oddCoefficient 0)).natDegree ≤ _
  rewrite [evenColumnFamily_value, evenColumnFamily_tangent]
  change ((slope * fibre.val.polynomial).scale 2 -
    (ordinary * variationAffine).scale (oddCoefficient 0)).degreeCount - 1 ≤ _
  have ordinarySmall : ordinary.degreeCount ≤ 2 * genus + 1 := fromVector_degreeCount_le _
  have slopeSmall : slope.degreeCount ≤ 2 * genus + 1 := fromVector_degreeCount_le _
  have curveCount := natDegree_add_one_eq_degreeCount fibre.val.nonzero
  rewrite [even] at curveCount
  have variationCount := (degreeCount_le_coeffs_length variationAffine).trans_eq
    (variation_slots family parameter fibre even leadingNonzero)
  have first := degreeCount_mul_le slope fibre.val.polynomial
  have second := degreeCount_mul_le ordinary variationAffine
  have firstScaled := (degreeCount_le_coeffs_length _).trans (coeffs_length_scale_le 2 (slope * fibre.val.polynomial))
  have secondScaled := (degreeCount_le_coeffs_length _).trans
    (coeffs_length_scale_le (oddCoefficient 0) (ordinary * variationAffine))
  have combinationCount := degreeCount_sub_le_of_normalized (normalize_scale 2 (slope * fibre.val.polynomial))
    (q := (ordinary * variationAffine).scale (oddCoefficient 0))
  have scaled : ((slope * fibre.val.polynomial).scale 2 -
      (ordinary * variationAffine).scale (oddCoefficient 0)).degreeCount ≤ 4 * genus + 3 := by
    apply combinationCount.trans
    exact Purelib.Data.Nat.Order.max_le (firstScaled.trans (by omega0)) (secondScaled.trans (by omega0))
  omega0

/-- The original differentiated corrected column has zero finite reciprocal residue. -/
theorem evenColumnFamily_derivative_zero (even : fibre.val.polynomial.natDegree = 2 * genus + 2)
    (leadingNonzero : (family.coeffs.headD 0).eval parameter ≠ 0) (scale : Canonical) :
    tripleCoefficient genus genus jet.val (Parameter.differential family parameter fibre
      (evenColumnFamily family parameter fibre.val jet index) 0 scale).numerator = 0 := by
  let variation := radicandVariation family parameter
  let variationAffine := Specialization.atInner parameter (Bivariate.Derivative.inner family)
  apply tripleCoefficient_movingColumn_zero fibre.val even jet variation variationAffine _ index
    (evenColumnFamily_derivative_bound family parameter fibre jet index even leadingNonzero scale)
  · intro point nonzero
    exact Reciprocal.raw_reversal_eval variationAffine (2 * genus + 2)
      (variation_slots family parameter fibre even leadingNonzero) point nonzero
  · intro point
    dsimp only
    change ((Specialization.atInner parameter (Bivariate.Derivative.inner
      (evenColumnFamily family parameter fibre.val jet index)) * fibre.val.polynomial).scale 2 -
      (Specialization.atInner parameter (evenColumnFamily family parameter fibre.val jet index) *
        variationAffine).scale (oddCoefficient 0)).eval point = _
    rewrite [evenColumnFamily_value, evenColumnFamily_tangent, eval_sub,
      eval_scale, eval_scale, eval_mul, eval_mul, show oddCoefficient 0 = 1 by rfl]
    ring1

/-- Construct the actual finite basis coordinates and both retained exact primitive contributions.

The original parameter derivative and both existing affine reductions run
once. The computed residue vanishes on this corrected column, so the same
stored typed decomposition supplies its actual coordinates.
-/
def ofEvenColumn (even : fibre.val.polynomial.natDegree = 2 * genus + 2)
    (leadingNonzero : (family.coeffs.headD 0).eval parameter ≠ 0)
    (preparation : Preparation fibre.val.polynomial fibre.val.squarefree) (scale : Canonical) :
    let representative := evenColumnFamily family parameter fibre.val jet index
    CoordinateReduction fibre.val jet preparation
      (Parameter.differential family parameter fibre representative 0 scale) :=
  let representative := evenColumnFamily family parameter fibre.val jet index
  let motion := Parameter.differential family parameter fibre representative 0 scale
  let reduced := reduce fibre.val jet preparation motion
  ⟨reduced, even_coordinates fibre.val even jet preparation motion.numerator motion.scale reduced
    (evenColumnFamily_derivative_bound family parameter fibre jet index even leadingNonzero scale)
    (evenColumnFamily_derivative_zero family parameter fibre jet index even leadingNonzero scale)⟩

/-- The second parameter derivative of the original corrected even differential on its retained fibre.

The first and second normalized pivot corrections share the first
reciprocal tangent. At a fixed spatial coordinate the Leibniz terms have
common denominator `y^5`, with the original scalar divided by four.
-/
def evenColumnSecondDerivative (scale : Canonical) : OddPower.Basic.OddPowerDifferential fibre.val.polynomial :=
  let polynomial := fibre.val.polynomial
  let familyDerivative := Bivariate.Derivative.inner family
  let variation := Specialization.atInner parameter familyDerivative
  let radicandSecond := Specialization.atInner parameter (Bivariate.Derivative.inner familyDerivative)
  let tables := jet.parameterVariations ⟨variation.coeffs⟩ ⟨radicandSecond.coeffs⟩
  let numerator := toDense (fromVector (evenColumn fibre.val jet index))
  let tangent := toDense (fromVector (evenColumnTangent tables.1 index))
  let second := toDense (fromVector (evenColumnTangent tables.2 index))
  OddPower.Basic.OddPowerDifferential.ofCoefficients polynomial
    ((second * polynomial * polynomial).scale 4 - (tangent * polynomial * variation).scale 4 -
      (numerator * polynomial * radicandSecond).scale 2 + (numerator * variation * variation).scale 3)
    2 (scale / 4)

/-- The retained second derivative uses the fifth power of the original named root. -/
theorem evenColumnSecondDerivative_pairs (scale : Canonical) :
    (evenColumnSecondDerivative family parameter fibre jet index scale).denominatorPairs = 2 := (rfl)

/-- The original second derivative retains its common clearing scale. -/
theorem evenColumnSecondDerivative_scale (scale : Canonical) :
    (evenColumnSecondDerivative family parameter fibre jet index scale).scale = scale / 4 := (rfl)

/-- The cleared second derivative reads the exact original curve and normalized pivot variations.

The quartic clearing is a coefficient identity at every spatial point.
The tangent and second-variation summands use the same original bounded
column and its first and second pivot corrections.
-/
theorem evenColumnSecondDerivative_numerator (scale point : Canonical) :
    let polynomial := fibre.val.polynomial.eval point
    let variation := (Specialization.atInner parameter (Bivariate.Derivative.inner family)).eval point
    let radicandSecond :=
      (Specialization.atInner parameter (Bivariate.Derivative.inner (Bivariate.Derivative.inner family))).eval point
    let jetTangent := InverseSquareRoot.tangent (radicand fibre.val) jet.val (radicandVariation family parameter)
    let numerator := (toDense (fromVector (evenColumn fibre.val jet index))).eval point
    let tangent := (toDense (fromVector (evenColumnTangent jetTangent index))).eval point
    let second := (toDense (fromVector (jet.evenColumnSecondVariation family parameter index))).eval point
    (evenColumnSecondDerivative family parameter fibre jet index scale).numerator.eval point =
      4 * (second * polynomial * polynomial) - 4 * (tangent * polynomial * variation) -
        2 * (numerator * polynomial * radicandSecond) + 3 * (numerator * variation * variation) := by
  let polynomial := fibre.val.polynomial
  let familyDerivative := Bivariate.Derivative.inner family
  let variation := Specialization.atInner parameter familyDerivative
  let radicandSecond := Specialization.atInner parameter (Bivariate.Derivative.inner familyDerivative)
  let tables := jet.parameterVariations ⟨variation.coeffs⟩ ⟨radicandSecond.coeffs⟩
  let numerator := toDense (fromVector (evenColumn fibre.val jet index))
  have tangentRead : tables.1 =
      InverseSquareRoot.tangent (radicand fibre.val) jet.val (radicandVariation family parameter) :=
    jet.parameterVariations_tangent _ _
  have secondRead : evenColumnTangent tables.2 index = jet.evenColumnSecondVariation family parameter index :=
    jet.parameterVariations_columnSecond family parameter index
  change (((toDense (fromVector (evenColumnTangent tables.2 index)) * polynomial * polynomial).scale 4 -
    (toDense (fromVector (evenColumnTangent tables.1 index)) * polynomial * variation).scale 4 -
    (numerator * polynomial * radicandSecond).scale 2 + (numerator * variation * variation).scale 3).eval point) = _
  rewrite [tangentRead, secondRead]
  simp only [eval_add, eval_sub, eval_scale, eval_mul, -eq_self, -iff_self]
  rfl

/-- The second cleared differential is the next Leibniz step from the original first cleared column.

The derivative of the first numerator uses the original normalized
second pivot. The fifth-power term subtracts three times the exact first
cleared numerator multiplied by the original radicand variation.
-/
theorem evenColumnSecondDerivative_leibniz (scale point : Canonical) :
    let polynomial := fibre.val.polynomial.eval point
    let familyDerivative := Bivariate.Derivative.inner family
    let variation := (Specialization.atInner parameter familyDerivative).eval point
    let radicandSecond := (Specialization.atInner parameter (Bivariate.Derivative.inner familyDerivative)).eval point
    let jetTangent := InverseSquareRoot.tangent (radicand fibre.val) jet.val (radicandVariation family parameter)
    let numerator := (toDense (fromVector (evenColumn fibre.val jet index))).eval point
    let tangent := (toDense (fromVector (evenColumnTangent jetTangent index))).eval point
    let second := (toDense (fromVector (jet.evenColumnSecondVariation family parameter index))).eval point
    let first := Parameter.differential family parameter fibre
      (evenColumnFamily family parameter fibre.val jet index) 0 scale
    let firstNumeratorDerivative :=
      2 * (second * polynomial + tangent * variation) - (tangent * variation + numerator * radicandSecond)
    (evenColumnSecondDerivative family parameter fibre jet index scale).numerator.eval point =
      2 * firstNumeratorDerivative * polynomial - 3 * first.numerator.eval point * variation := by
  let representative := evenColumnFamily family parameter fibre.val jet index
  let polynomial := fibre.val.polynomial.eval point
  let variation := Specialization.atInner parameter (Bivariate.Derivative.inner family)
  let jetTangent := InverseSquareRoot.tangent (radicand fibre.val) jet.val (radicandVariation family parameter)
  let numerator := (toDense (fromVector (evenColumn fibre.val jet index))).eval point
  let tangent := (toDense (fromVector (evenColumnTangent jetTangent index))).eval point
  have firstRead :
      (Parameter.differential family parameter fibre representative 0 scale).numerator.eval
        point = 2 * (tangent * polynomial) - numerator * variation.eval point := by
    change ((Specialization.atInner parameter (Bivariate.Derivative.inner representative) *
      fibre.val.polynomial).scale 2 -
      (Specialization.atInner parameter representative * variation).scale
        (oddCoefficient 0)).eval point = _
    rewrite [evenColumnFamily_value, evenColumnFamily_tangent, eval_sub, eval_scale, eval_mul, eval_scale, eval_mul,
      show oddCoefficient 0 = 1 by rfl, one_mul]
    rfl
  dsimp only
  rewrite [evenColumnSecondDerivative_numerator, firstRead]
  ring1

/-- The second bivariate derivative retains the same outer slots, including zero leading derivatives. -/
theorem second_variation_slots (even : fibre.val.polynomial.natDegree = 2 * genus + 2)
    (leading : (family.coeffs.headD 0).eval parameter ≠ 0) :
    (Specialization.atInner parameter (Bivariate.Derivative.inner (Bivariate.Derivative.inner family))).coeffs.length =
      2 * genus + 2 + 1 := by
  have same : (Specialization.atInner parameter
      (Bivariate.Derivative.inner (Bivariate.Derivative.inner family))).coeffs.length =
      (Specialization.atInner parameter (Bivariate.Derivative.inner family)).coeffs.length := by
    change (((family.coeffs.map Dense.Derivative.derivative).map Dense.Derivative.derivative).map
      (·.eval parameter)).length = ((family.coeffs.map Dense.Derivative.derivative).map (·.eval parameter)).length
    simp only [length_map, -eq_self, -iff_self]
    rfl
  exact same.trans (variation_slots family parameter fibre even leading)

/-- The actual second derivative numerator fits the fifth-power cap clearing degree at genus order. -/
theorem evenColumnSecondDerivative_bound (even : fibre.val.polynomial.natDegree = 2 * genus + 2)
    (leading : (family.coeffs.headD 0).eval parameter ≠ 0) (scale : Canonical) :
    (evenColumnSecondDerivative family parameter fibre jet index scale).numerator.natDegree ≤ 6 * genus + 4 := by
  let polynomial := fibre.val.polynomial
  let familyDerivative := Bivariate.Derivative.inner family
  let variation := Specialization.atInner parameter familyDerivative
  let radicandSecond := Specialization.atInner parameter (Bivariate.Derivative.inner familyDerivative)
  let tables := jet.parameterVariations ⟨variation.coeffs⟩ ⟨radicandSecond.coeffs⟩
  let numerator := toDense (fromVector (evenColumn fibre.val jet index))
  let tangent := toDense (fromVector (evenColumnTangent tables.1 index))
  let second := toDense (fromVector (evenColumnTangent tables.2 index))
  have curveCount : polynomial.degreeCount = 2 * genus + 3 := by
    have count := natDegree_add_one_eq_degreeCount fibre.val.nonzero
    rewrite [even] at count
    exact count.symm
  have firstCount := (degreeCount_le_coeffs_length variation).trans_eq
    (variation_slots family parameter fibre even leading)
  have secondCount := (degreeCount_le_coeffs_length radicandSecond).trans_eq
    (second_variation_slots family parameter fibre even leading)
  have numeratorCount : numerator.degreeCount ≤ 2 * genus + 1 := fromVector_degreeCount_le _
  have tangentCount : tangent.degreeCount ≤ 2 * genus + 1 := fromVector_degreeCount_le _
  have lastCount : second.degreeCount ≤ 2 * genus + 1 := fromVector_degreeCount_le _
  have term (entry left right : DensePolynomial Canonical) (factor : Canonical)
      (entryCount : entry.degreeCount ≤ 2 * genus + 1)
      (leftCount : left.degreeCount ≤ 2 * genus + 3) (rightCount : right.degreeCount ≤ 2 * genus + 3) :
      ((entry * left * right).scale factor).degreeCount ≤ 6 * genus + 5 := by
    have first := degreeCount_mul_le entry left
    have second := degreeCount_mul_le (entry * left) right
    have scaled := (degreeCount_le_coeffs_length ((entry * left * right).scale factor)).trans
      (coeffs_length_scale_le factor (entry * left * right))
    omega0
  let firstTerm := (second * polynomial * polynomial).scale 4
  let secondTerm := (tangent * polynomial * variation).scale 4
  let thirdTerm := (numerator * polynomial * radicandSecond).scale 2
  let fourthTerm := (numerator * variation * variation).scale 3
  have firstBound : firstTerm.degreeCount ≤ 6 * genus + 5 :=
    term _ _ _ _ lastCount (Nat.le_of_eq curveCount) (Nat.le_of_eq curveCount)
  have secondBound : secondTerm.degreeCount ≤ 6 * genus + 5 :=
    term _ _ _ _ tangentCount (Nat.le_of_eq curveCount) firstCount
  have thirdBound : thirdTerm.degreeCount ≤ 6 * genus + 5 :=
    term _ _ _ _ numeratorCount (Nat.le_of_eq curveCount) secondCount
  have fourthBound : fourthTerm.degreeCount ≤ 6 * genus + 5 :=
    term _ _ _ _ numeratorCount firstCount firstCount
  have firstDiff : (firstTerm - secondTerm).degreeCount ≤ 6 * genus + 5 :=
    (degreeCount_sub_le_of_normalized (normalize_scale _ _) (q := secondTerm)).trans
      (Purelib.Data.Nat.Order.max_le firstBound secondBound)
  have nextDiff : (firstTerm - secondTerm - thirdTerm).degreeCount ≤ 6 * genus + 5 :=
    (degreeCount_sub_le_of_normalized (normalize_sub _ _) (q := thirdTerm)).trans
      (Purelib.Data.Nat.Order.max_le firstDiff thirdBound)
  have bound : (firstTerm - secondTerm - thirdTerm + fourthTerm).degreeCount ≤ 6 * genus + 5 :=
    (degreeCount_add_le_of_normalized (normalize_sub _ _) (normalize_scale _ _)).trans
      (Purelib.Data.Nat.Order.max_le nextDiff fourthBound)
  change (firstTerm - secondTerm - thirdTerm + fourthTerm).degreeCount - 1 ≤ _
  omega0

end Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter

end
