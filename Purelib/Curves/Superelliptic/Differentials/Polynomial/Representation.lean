module

public import Purelib.Curves.Superelliptic.Differentials.Polynomial
import Purelib.Polynomial.Ascending.Gaussian.Coefficient
import Purelib.Polynomial.Ascending.Gaussian.Dense.Evaluation
import Purelib.Polynomial.Dense.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Vector.Basic
import Purelib.Tactic.QuotientFreeOmega

/-! # Representation by the original differential rows -/

namespace Purelib.Curves.Superelliptic.Curve

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Basic (DensePolynomial)
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Ascending.Gaussian.Coefficient (coefficient)
open Ascending.Gaussian.Dense.Evaluation

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape}

/-- Read the admissible numerator slots of the supplied proper denominator rows.

Each original polynomial is normalized and reversed once. Each consecutive
differential index then reads its original denominator row and bounded
numerator exponent. Missing coefficients are zero.
-/
public def coefficientsOfRowPolynomials (curve : Curve sheets DegreeShape)
    (rows : Data.Vector CoefficientPolynomial (sheets - 1)) : GaussianVector curve.differentialDimension :=
  let ascending := vectorOfFn fun denominator : Fin (sheets - 1) => fromDense (rows denominator).normalize
  vectorOfFn fun index =>
    let differential := Differential.ofIndex curve index
    coefficient (ascending differential.denominator) differential.exponent

/-- The decoded coefficient uses the original row and exponent of that differential. -/
private theorem coefficientsOfRowPolynomials_apply
    (rows : Data.Vector CoefficientPolynomial (sheets - 1)) (differential : Differential curve) :
    curve.coefficientsOfRowPolynomials rows differential.index =
      coefficient (fromDense (rows differential.denominator).normalize) differential.exponent := by
  let ascending := vectorOfFn fun denominator : Fin (sheets - 1) => fromDense (rows denominator).normalize
  let read := fun source : Differential curve => coefficient (ascending source.denominator) source.exponent
  have decoded := vectorOfFn_apply (fun index : Fin curve.differentialDimension =>
    read (Differential.ofIndex curve index)) differential.index
  have ascendingRead := vectorOfFn_apply
    (fun denominator : Fin (sheets - 1) => fromDense (rows denominator).normalize) differential.denominator
  exact decoded.trans ((congrArg read differential.ofIndex_eq).trans
    (congrArg (fun row => coefficient row differential.exponent) ascendingRead))

/-- The bounded row of the decoded vector reads the same ascending prefix of the supplied polynomial. -/
private theorem coefficientRow_coefficientsOfRowPolynomials
    (rows : Data.Vector CoefficientPolynomial (sheets - 1)) (denominator : Fin (sheets - 1)) :
    curve.coefficientRow (curve.coefficientsOfRowPolynomials rows) denominator =
      toVector (curve.differentialCount (denominator.val + 1)) (fromDense (rows denominator).normalize) := by
  apply vector_ext
  intro index
  rw [curve.coefficientRow_apply, coefficientsOfRowPolynomials_apply, toVector_apply,
    Differential.ofFamily_denominator, Differential.ofFamily_exponent]

/-- The original ascending conversion retains the same vector entries as its indexed enumeration. -/
private theorem fromVector_coefficients {count : Nat} (values : Data.Vector Canonical count) :
    (fromVector values).coefficients = List.ofFn values := by
  induction values with
  | nil => rfl
  | cons head tail previous =>
      rw [List.OfFn.Basic.ofFn_succ]
      change head :: (fromVector tail).coefficients = head :: List.ofFn tail
      exact congrArg (head :: ·) previous

/-- The old descending row is the dense conversion of its own original bounded coefficient row. -/
private theorem rowPolynomial_eq_toDense (curve : Curve sheets DegreeShape)
    (coefficients : GaussianVector curve.differentialDimension) (denominator : Fin (sheets - 1)) :
    curve.rowPolynomial coefficients denominator =
      toDense (fromVector (curve.coefficientRow coefficients denominator)) := by
  apply DensePolynomial.ext
  change (curve.rowPolynomial coefficients denominator).coeffs =
    (fromVector (curve.coefficientRow coefficients denominator)).coefficients.reverse
  rw [fromVector_coefficients, curve.rowPolynomial_coeffs]
  exact congrArg List.reverse (List.OfFn.Basic.ofFn_congr (fun index =>
    (curve.coefficientRow_apply coefficients denominator index).symm))

/-- The original row uses at most the allowed number of normalized numerator coefficients. -/
private theorem rowPolynomial_degreeCount_le
    (coefficients : GaussianVector curve.differentialDimension) (denominator : Fin (sheets - 1)) :
    (curve.rowPolynomial coefficients denominator).degreeCount ≤ curve.differentialCount (denominator.val + 1) := by
  rw [rowPolynomial_eq_toDense]
  exact fromVector_degreeCount_le _

/-- Each supplied degree-bounded row is recovered after removal of representation-only leading zeros. -/
public theorem rowPolynomial_normalize_coefficientsOfRowPolynomials
    (rows : Data.Vector CoefficientPolynomial (sheets - 1)) (denominator : Fin (sheets - 1))
    (bound : (rows denominator).degreeCount ≤ curve.differentialCount (denominator.val + 1)) :
    (curve.rowPolynomial (curve.coefficientsOfRowPolynomials rows) denominator).normalize =
      (rows denominator).normalize := by
  rw [rowPolynomial_eq_toDense, coefficientRow_coefficientsOfRowPolynomials]
  exact toVector_fromDense_normalized _ _ bound

/-- The recovered vector is the only original vector representing the supplied normalized rows. -/
public theorem coefficientsOfRowPolynomials_unique
    (rows : Data.Vector CoefficientPolynomial (sheets - 1)) (coefficients : GaussianVector curve.differentialDimension)
    (same : ∀ denominator,
      (curve.rowPolynomial coefficients denominator).normalize = (rows denominator).normalize) :
    curve.coefficientsOfRowPolynomials rows = coefficients := by
  apply vector_ext
  intro index
  let differential := Differential.ofIndex curve index
  let denominator := differential.denominator
  have lengthBound : (curve.rowPolynomial coefficients denominator).degreeCount ≤
      curve.differentialCount (denominator.val + 1) := rowPolynomial_degreeCount_le coefficients denominator
  have bound : (rows denominator).degreeCount ≤ curve.differentialCount (denominator.val + 1) :=
    (congrArg (fun p : CoefficientPolynomial => p.coeffs.length) (same denominator)).symm.trans_le lengthBound
  have rebuilt := rowPolynomial_normalize_coefficientsOfRowPolynomials rows denominator bound
  have equivalent := rebuilt.trans (same denominator).symm
  rw [rowPolynomial_eq_toDense, rowPolynomial_eq_toDense] at equivalent
  have sameRow := fromVector_normalized_injective equivalent
  exact (curve.coefficientRow_atIndex (curve.coefficientsOfRowPolynomials rows) index).symm.trans
    ((congrArg (fun entries => entries differential.localIndex) sameRow).trans
      (curve.coefficientRow_atIndex coefficients index))

/-- Decoding a retained original polynomial row vector returns the identical original coefficient vector. -/
public theorem RowPolynomials.coefficients_readback {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) : curve.coefficientsOfRowPolynomials rows.val = coefficients :=
  coefficientsOfRowPolynomials_unique rows.val coefficients (fun denominator =>
    congrArg DensePolynomial.normalize (rows.row_eq denominator).symm)

/-- A nonzero proper denominator row meets its degree bound exactly when its highest monomial is regular at infinity.

The zero row has no highest exponent. For a nonzero row, its normalized
coefficient count is one more than that exponent, so the same signed
inequality keeps the original ramification divisor.
-/
public theorem row_degreeCount_le_iff (curve : Curve sheets DegreeShape)
    (denominator : Fin (sheets - 1)) (polynomial : CoefficientPolynomial) :
    polynomial.degreeCount ≤ curve.differentialCount (denominator.val + 1) ↔
      polynomial.degreeCount = 0 ∨ sheets * polynomial.degreeCount + curve.ramificationDivisor ≤
        (denominator.val + 1) * curve.polynomial.natDegree := by
  have positive : 0 < sheets := by
    have bound := denominator.isLt
    omega0
  cases slots : polynomial.degreeCount with
  | zero => exact ⟨fun _ => Or.inl rfl, fun _ => Nat.zero_le _⟩
  | succ leading =>
      have range := curve.lt_differentialCount_iff positive (denominator.val + 1) leading
      exact ⟨fun bound => Or.inr (range.mp bound),
        fun regular => regular.elim (fun empty => (Nat.succ_ne_zero _ empty).elim) range.mpr⟩

/-- Proper denominator rows satisfying the original infinity bounds have a unique original differential vector.

The equality is of normalized polynomial records. It permits raw leading
zero padding but retains the whole denominator order, including zero rows.
-/
public theorem exists_normalized_rowPolynomials_iff (curve : Curve sheets DegreeShape)
    (rows : Data.Vector CoefficientPolynomial (sheets - 1)) :
    (∀ denominator : Fin (sheets - 1),
      let polynomial := rows denominator
      polynomial.degreeCount = 0 ∨ sheets * polynomial.degreeCount + curve.ramificationDivisor ≤
        (denominator.val + 1) * curve.polynomial.natDegree) ↔
      ∃ coefficients : GaussianVector curve.differentialDimension,
        (∀ denominator, (curve.rowPolynomial coefficients denominator).normalize = (rows denominator).normalize) ∧
        ∀ other : GaussianVector curve.differentialDimension,
          (∀ denominator, (curve.rowPolynomial other denominator).normalize = (rows denominator).normalize) →
          other = coefficients := by
  constructor
  · intro regular
    refine ⟨curve.coefficientsOfRowPolynomials rows, ?_, ?_⟩
    · intro denominator
      exact rowPolynomial_normalize_coefficientsOfRowPolynomials rows denominator
        ((curve.row_degreeCount_le_iff denominator (rows denominator)).mpr (regular denominator))
    · intro other same
      exact (coefficientsOfRowPolynomials_unique rows other same).symm
  · intro represented denominator
    obtain ⟨coefficients, same, _⟩ := represented
    apply (curve.row_degreeCount_le_iff denominator (rows denominator)).mp
    have bound := rowPolynomial_degreeCount_le coefficients denominator
    exact (congrArg (fun p : CoefficientPolynomial => p.coeffs.length) (same denominator)).symm.trans_le bound

end Purelib.Curves.Superelliptic.Curve
