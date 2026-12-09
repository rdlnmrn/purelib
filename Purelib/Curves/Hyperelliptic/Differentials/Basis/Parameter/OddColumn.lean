module

public import Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter
import Purelib.LinearAlgebra.Vector.Unit
import Purelib.Polynomial.Ascending.Gaussian.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.Data.Gaussian.Field
import Purelib.Data.List.Map
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # Certified parameter reduction of an odd canonical basis column

An odd column retains one structural basis numerator across every odd
fibre of the same genus. Only the original radicand varies. The finite
denominator and numerator reductions keep both exact primitives and
return the actual coordinates of their retained affine remainder.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients (Jet oddFunctional_zero)
open Purelib.Curves.Hyperelliptic.Differentials.OddPower
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Basic (OddPowerDifferential)
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Derivative
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Reduction (Preparation)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List.Map (length_map)
open Purelib.LinearAlgebra.Vector.Unit (unitVector)
open Purelib.Polynomial
open Purelib.Polynomial.Ascending.Gaussian.Dense.Evaluation (fromVector toDense fromVector_degreeCount_le)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Basic.DensePolynomial
open Purelib.Polynomial.Dense.Bivariate
open Purelib.Polynomial.Dense.Bivariate.Basic (GaussianBivariate)

variable {genus : Nat}

/-- Specializing a table of constant inner coefficients retains each original outer coefficient. -/
private theorem constant_rows_value (parameter : Canonical) :
    ∀ (coefficients : List Canonical),
      (coefficients.map (constant : Canonical → DensePolynomial Canonical)).map (·.eval parameter) = coefficients
  | [] => rfl
  | head :: tail => by
      change (constant head).eval parameter ::
        (tail.map (constant : Canonical → DensePolynomial Canonical)).map (·.eval parameter) = head :: tail
      exact congrArg₂ List.cons (eval_constant head parameter) (constant_rows_value parameter tail)

/-- The inner derivative of a table of fixed coefficients evaluates to zero at every point. -/
private theorem constant_rows_tangent (parameter point : Canonical) :
    ∀ (coefficients : List Canonical),
      evalCoeffs point (((coefficients.map (constant : Canonical → DensePolynomial Canonical)).map
        Dense.Derivative.derivative).map (·.eval parameter)) = 0
  | [] => rfl
  | head :: tail => by
      change evalCoeffs point ((Dense.Derivative.derivative (constant head)).eval parameter ::
        (((tail.map (constant : Canonical → DensePolynomial Canonical)).map
          Dense.Derivative.derivative).map (·.eval parameter))) = 0
      rw [Dense.Derivative.derivative_constant, eval_zero, evalCoeffs_cons_zero]
      exact constant_rows_tangent parameter point tail

/-- The same normalized structural numerator underlies every odd column at its original index. -/
private def fixedOddColumn (index : Fin (2 * genus)) : DensePolynomial Canonical :=
  (toDense (fromVector (unitVector index))).normalize

/-- The original odd basis numerator is a constant table in the family parameter. -/
def oddColumnFamily (index : Fin (2 * genus)) : GaussianBivariate :=
  ⟨(fixedOddColumn index).coeffs.map constant⟩

/-- Specialization reads the original finite fixed numerator without altering its coefficient order. -/
private theorem fixedOddColumn_value (index : Fin (2 * genus)) (parameter : Canonical) :
    Specialization.atInner parameter (oddColumnFamily index) = fixedOddColumn index :=
  DensePolynomial.ext (constant_rows_value parameter (fixedOddColumn index).coeffs)

/-- The fixed numerator is the original odd canonical column. -/
private theorem fixedOddColumn_eq (curve : HyperellipticCurve genus)
    (odd : curve.polynomial.natDegree = 2 * genus + 1) (jet : Jet curve) (index : Fin (2 * genus)) :
    fixedOddColumn index = column curve jet index := by
  cases shape : curve.degreeShape with
  | odd degree =>
      rw [column, shape]
      rfl
  | even degree =>
      have impossible := odd.symm.trans degree
      omega0

/-- At every admitted odd fibre the fixed table specializes to the actual original basis column. -/
theorem oddColumnFamily_value (curve : HyperellipticCurve genus)
    (odd : curve.polynomial.natDegree = 2 * genus + 1) (jet : Jet curve)
    (index : Fin (2 * genus)) (parameter : Canonical) :
    Specialization.atInner parameter (oddColumnFamily index) = column curve jet index :=
  (fixedOddColumn_value index parameter).trans (fixedOddColumn_eq curve odd jet index)

/-- The same original odd column has zero numerator tangent in the parameter. -/
theorem oddColumnFamily_tangent (index : Fin (2 * genus)) (parameter point : Canonical) :
    (Specialization.atInner parameter (Bivariate.Derivative.inner (oddColumnFamily index))).eval point = 0 :=
  constant_rows_tangent parameter point (fixedOddColumn index).coeffs

variable (family : GaussianBivariate) (parameter : Canonical)
    (fibre : Parameter.Fibre (genus := genus) family parameter)
    (jet : Jet fibre.val) (index : Fin (2 * genus)) (scale : Canonical)

/-- The cleared derivative has only the denominator contribution of this exact fixed column. -/
private theorem derivative_numerator_fixed :
    (Parameter.differential family parameter fibre (oddColumnFamily index) 0 scale).numerator =
      (fixedOddColumn index * Specialization.atInner parameter (Bivariate.Derivative.inner family)).scale (-1) := by
  let motion := Parameter.differential family parameter fibre (oddColumnFamily index) 0 scale
  let original := Specialization.atInner parameter (oddColumnFamily index)
  let tangent := Specialization.atInner parameter (Bivariate.Derivative.inner (oddColumnFamily index))
  let variation := Specialization.atInner parameter (Bivariate.Derivative.inner family)
  have normalized : motion.numerator.normalize = motion.numerator :=
    normalize_sub ((tangent * fibre.val.polynomial).scale 2)
      ((original * variation).scale (OddPower.Derivative.oddCoefficient 0))
  apply Dense.Gaussian.Extensionality.gaussian_normalized_eq_of_eval_eq normalized (normalize_scale _ _)
  intro point
  change ((tangent * fibre.val.polynomial).scale 2 -
    (original * variation).scale (OddPower.Derivative.oddCoefficient 0)).eval point = _
  have value : original = fixedOddColumn index := fixedOddColumn_value index parameter
  have zero : tangent.eval point = 0 := oddColumnFamily_tangent index parameter point
  rw [value, eval_sub, eval_scale, eval_mul, eval_scale, eval_mul, eval_scale, eval_mul, zero,
    show OddPower.Derivative.oddCoefficient 0 = 1 by rfl]
  ring1

/-- The finite cleared derivative is the negative original column times the original radicand derivative.

The differentiated bivariate table supplies the right factor before
specialization. Both displayed sides are normalized polynomial records.
-/
theorem oddColumnFamily_derivative_numerator (odd : fibre.val.polynomial.natDegree = 2 * genus + 1) :
    (Parameter.differential family parameter fibre (oddColumnFamily index) 0 scale).numerator =
      (column fibre.val jet index * Specialization.atInner parameter (Bivariate.Derivative.inner family)).scale (-1) :=
  (derivative_numerator_fixed family parameter fibre index scale).trans
    (congrArg (fun original =>
      (original * Specialization.atInner parameter (Bivariate.Derivative.inner family)).scale (-1))
      (fixedOddColumn_eq fibre.val odd jet index))

/-- The derivative count is bounded by the original genus and the retained outer slots of the source family. -/
theorem oddColumnFamily_derivative_count :
    (Parameter.differential family parameter fibre
      (oddColumnFamily index) 0 scale).numerator.degreeCount ≤ 2 * genus + family.coeffs.length - 1 := by
  let variation := Specialization.atInner parameter (Bivariate.Derivative.inner family)
  have columnCount : (fixedOddColumn index).degreeCount ≤ 2 * genus := by
    unfold fixedOddColumn
    rw [degreeCount_normalize]
    exact fromVector_degreeCount_le (unitVector index)
  have variationCount : variation.degreeCount ≤ family.coeffs.length := by
    apply (degreeCount_le_coeffs_length variation).trans_eq
    change ((family.coeffs.map Dense.Derivative.derivative).map (·.eval parameter)).length = _
    rw [length_map, length_map]
  rw [derivative_numerator_fixed family parameter fibre index scale]
  exact (degreeCount_le_coeffs_length _).trans ((coeffs_length_scale_le _ _).trans
    ((degreeCount_mul_le (fixedOddColumn index) variation).trans
      (Nat.sub_le_sub_right (Nat.add_le_add columnCount variationCount) 1)))

/-- When the leading family slot stays nonzero, the odd derivative has affine degree at most four times the genus. -/
theorem oddColumnFamily_derivative_bound (odd : fibre.val.polynomial.natDegree = 2 * genus + 1)
    (leadingNonzero : (family.coeffs.headD 0).eval parameter ≠ 0) :
    (Parameter.differential family parameter fibre
      (oddColumnFamily index) 0 scale).numerator.natDegree ≤ 4 * genus := by
  have degree := congrArg (fun polynomial : DensePolynomial Canonical => polynomial.natDegree) fibre.property
  have leading := Specialization.atInner_leading_of_head_ne_zero family parameter leadingNonzero
  rw [odd, leading.degree_eq] at degree
  have count := oddColumnFamily_derivative_count family parameter fibre index scale
  change (Parameter.differential family parameter fibre
    (oddColumnFamily index) 0 scale).numerator.degreeCount - 1 ≤ 4 * genus
  omega0

/-- The odd parity coefficient of the original affine remainder is always zero. -/
private theorem odd_infinity_zero (curve : HyperellipticCurve genus)
    (odd : curve.polynomial.natDegree = 2 * genus + 1) (jet : Jet curve)
    (numerator : DensePolynomial Canonical) :
    infinityCoefficient curve jet numerator = 0 := by
  cases shape : curve.degreeShape with
  | odd degree =>
      rw [infinityCoefficient, shape]
      exact oddFunctional_zero curve jet _
  | even degree =>
      have impossible := odd.symm.trans degree
      omega0

/-- The original odd-column reduction with its actual successful coordinate branch. -/
abbrev OddColumnReduction (preparation : Preparation fibre.val.polynomial fibre.val.squarefree) :=
  CoordinateReduction fibre.val jet preparation
    (Parameter.differential family parameter fibre (oddColumnFamily index) 0 scale)

/-- Compute the actual odd-column coordinates and retain both original exact primitive contributions.

The original fibre, constant column and varying radicand feed the existing
parameter derivative and both finite reduction steps. The odd-degree
infinity functional eliminates the obstruction of this same reduction.
-/
def ofOddColumn (odd : fibre.val.polynomial.natDegree = 2 * genus + 1)
    (preparation : Preparation fibre.val.polynomial fibre.val.squarefree) :
    OddColumnReduction family parameter fibre jet index scale preparation := by
  let motion := Parameter.differential family parameter fibre (oddColumnFamily index) 0 scale
  let reduced := reduce fibre.val jet preparation motion
  refine ⟨reduced, ?_⟩
  cases same : reduced.decomposition with
  | inl coordinates => exact ⟨coordinates, rfl⟩
  | inr obstruction => exact (obstruction.property.2
      (obstruction.property.1.trans (odd_infinity_zero fibre.val odd jet _))).elim

namespace OddColumnReduction

variable {family parameter fibre jet index scale}
    {preparation : Preparation fibre.val.polynomial fibre.val.squarefree}
    (constructed : OddColumnReduction family parameter fibre jet index scale preparation)
    (odd : fibre.val.polynomial.natDegree = 2 * genus + 1)

include odd in
/-- The returned scaled affine remainder fits in the original odd coordinate table. -/
theorem remainder_count :
    let remainder := constructed.1.degree.remainder
    (remainder.numerator.scale remainder.scale).degreeCount ≤ 2 * genus := by
  let degree := constructed.1.degree
  let remainder := degree.remainder
  have small : (remainder.numerator.scale remainder.scale).degreeCount ≤ fibre.val.polynomial.natDegree - 1 :=
    (degreeCount_le_coeffs_length _).trans ((coeffs_length_scale_le _ _).trans
      ((degreeCount_le_coeffs_length _).trans degree.remainder_small))
  exact small.trans_eq (by rw [odd]; omega0)

include odd in
/-- Read the original denominator derivative against the actual basis and exact primitive contributions.

All terms come from the returned reduction and its computed coordinates.
The cleared identity is valid at every affine point of the retained fibre
polynomial, including points at which the fibre polynomial vanishes.
-/
theorem coefficient_eq (point : Canonical) :
    let reduced := constructed.1
    let value := fibre.val.polynomial.eval point
    let tangent := (Specialization.atInner parameter (Bivariate.Derivative.inner family)).eval point
    ((scale / 2) * ((-1 : Canonical) * ((column fibre.val jet index).eval point * tangent))) * value =
      (combination fibre.val jet constructed.2.val.val).eval point * value ^ 2 +
        (reduced.degree.specification.differential.scale *
          reduced.degree.specification.differential.numerator.eval point) * value +
        reduced.chain.exactCoefficient point * value := by
  let motion := Parameter.differential family parameter fibre (oddColumnFamily index) 0 scale
  have identity := Parameter.coefficient_eq fibre.val jet preparation motion constructed.1 constructed.2.val point
  have moving : motion.numerator =
      (column fibre.val jet index * Specialization.atInner parameter (Bivariate.Derivative.inner family)).scale (-1) :=
    oddColumnFamily_derivative_numerator family parameter fibre jet index scale odd
  have originalScale : motion.scale = scale / 2 := rfl
  have numeratorValue : motion.numerator.eval point =
      (-1 : Canonical) * ((column fibre.val jet index).eval point *
        (Specialization.atInner parameter (Bivariate.Derivative.inner family)).eval point) := by
    rw [moving, eval_scale, eval_mul]
  let value := fibre.val.polynomial.eval point
  let basisValue := (combination fibre.val jet constructed.2.val.val).eval point
  let degree := constructed.1.degree.specification.differential
  let degreeValue := degree.scale * degree.numerator.eval point
  let exactValue := constructed.1.chain.exactCoefficient point * value
  have pairs : motion.denominatorPairs = 1 := rfl
  have first := congrArg (fun pairs : Nat => value ^ (pairs + 1)) pairs
  have second := (congrArg (fun pairs : Nat => value ^ pairs) pairs).trans (pow_one value)
  have right := congrArg (· + exactValue)
    (congrArg₂ (· + ·) (congrArg (basisValue * ·) first) (congrArg (degreeValue * ·) second))
  have coefficient := congrArg₂ (· * ·) originalScale numeratorValue
  exact (congrArg (· * value) coefficient).symm.trans (identity.trans right)

end OddColumnReduction

end Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter

end
