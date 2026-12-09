module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Tensor
import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Bounds
import Purelib.Polynomial.Dense.Gaussian.Companion.Arithmetic.Bounds
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Gaussian.Norm.Sum.Indexed

/-! Quantitative bounds for separated actions on the original companion pair. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Algebra.FiniteSum
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.LinearAlgebra.Matrix.Determinant.Coherent (Reading)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow)
open Purelib.Polynomial
open Purelib.Polynomial.Dense (Companion)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Companion renaming Bounds → CompanionBounds
open Purelib.Polynomial.Dense.Companion (Operation)
open Purelib.Riemann.RootContinuation.CoherentRoot (GaussianPolynomial)

/-- Compute a disk bound for the original companion's coefficient-error coordinate. -/
def coefficientErrorDisk {q : GaussianPolynomial} (companion : Companion q) (coefficient : GaussianPolynomial)
    (radius : Rational) (row : Fin q.natDegree) : Rational :=
  (Bounds.Horner.onDisk (companionErrorPolynomial companion.matrix
    (vectorOfFn fun index => if index.val + 1 = q.natDegree then companion.leadingInverse else 0)
    coefficient.coeffs row) radius).value

/-- The computed coefficient-error disk bound is nonnegative on a nonnegative disk. -/
theorem coefficientErrorDisk_nonnegative {q : GaussianPolynomial} (companion : Companion q)
    (coefficient : GaussianPolynomial) (radius : Rational) (nonnegative : 0 ≤ radius) (row : Fin q.natDegree) :
    0 ≤ coefficientErrorDisk companion coefficient radius row := by
  unfold coefficientErrorDisk
  exact (Bounds.Horner.onDisk_nonnegative _ _ nonnegative).1

/-- The same computed disk bound pays the actual coefficient-error coordinate. -/
theorem normSq_coefficientError_le {q : GaussianPolynomial} (companion : Companion q)
    (coefficient : GaussianPolynomial) (radius : Rational) (nonnegative : 0 ≤ radius)
    (point : Canonical) (inside : Norm.Basic.normSq point ≤ radius) (row : Fin q.natDegree) :
    Norm.Basic.normSq (companionCoefficientError companion.matrix
      (vectorOfFn fun index => if index.val + 1 = q.natDegree then companion.leadingInverse else 0)
      point coefficient.coeffs row) ≤ coefficientErrorDisk companion coefficient radius row := by
  exact normSq_companionCoefficientError_le _ _ _ radius nonnegative point inside row

/-- The finite factor paying one separated tensor error on the two original disks. -/
def tensorTermFactor {q r : GaussianPolynomial} {first : Companion q} {second : Companion r}
    {firstRadius secondRadius : Rational} (firstBounds : CompanionBounds first firstRadius)
    (secondBounds : CompanionBounds second secondRadius) (left right : GaussianPolynomial)
    (row : Fin (q.natDegree * r.natDegree)) : Rational :=
  Companion.Arithmetic.residualFactor .mul (Bounds.Horner.onDisk left firstRadius).value
    (Bounds.Horner.onDisk right secondRadius).value firstBounds.powerBound secondBounds.powerBound
    (coefficientErrorDisk first left firstRadius (Data.Fin.divNat row))
    (coefficientErrorDisk second right secondRadius (Data.Fin.modNat row)) secondBounds.source.value

/-- Both source-polynomial errors pay the same original separated tensor action error.

Every factor is computed from the retained companion power bounds and the
actual coefficient and error-polynomial Horner bounds on the requested disks. -/
theorem normSq_tensorCoefficientError_le {q r : GaussianPolynomial} {first : Companion q} {second : Companion r}
    {firstRadius secondRadius : Rational} (firstBounds : CompanionBounds first firstRadius)
    (secondBounds : CompanionBounds second secondRadius) (left right : GaussianPolynomial)
    (parameter spectral : Canonical) (firstInside : Norm.Basic.normSq parameter ≤ firstRadius)
    (secondInside : Norm.Basic.normSq spectral ≤ secondRadius) (row : Fin (q.natDegree * r.natDegree)) :
    Norm.Basic.normSq (tensorCoefficientError first second left right parameter spectral row) ≤
      (Norm.Basic.normSq (q.eval parameter) + Norm.Basic.normSq (r.eval spectral)) *
        tensorTermFactor firstBounds secondBounds left right row := by
  let firstError := companionCoefficientError first.matrix
    (vectorOfFn fun index => if index.val + 1 = q.natDegree then first.leadingInverse else 0)
    parameter left.coeffs (Data.Fin.divNat row)
  let secondError := companionCoefficientError second.matrix
    (vectorOfFn fun index => if index.val + 1 = r.natDegree then second.leadingInverse else 0)
    spectral right.coeffs (Data.Fin.modNat row)
  let total := Norm.Basic.normSq (q.eval parameter) + Norm.Basic.normSq (r.eval spectral)
  have totalNonnegative : 0 ≤ total := add_nonneg (Norm.Basic.normSq_nonneg _) (Norm.Basic.normSq_nonneg _)
  have firstSource : Norm.Basic.normSq (q.eval parameter) ≤ total := by
    have h := add_le_add_direct (show Norm.Basic.normSq (q.eval parameter) ≤ _ from le_rfl)
      (Norm.Basic.normSq_nonneg (r.eval spectral))
    rw [add_zero] at h
    exact h
  have secondSource : Norm.Basic.normSq (r.eval spectral) ≤ total := by
    have h := add_le_add_direct (Norm.Basic.normSq_nonneg (q.eval parameter))
      (show Norm.Basic.normSq (r.eval spectral) ≤ _ from le_rfl)
    rw [Fraction.zero_add] at h
    exact h
  have firstErrorBound : Norm.Basic.normSq firstError ≤
      coefficientErrorDisk first left firstRadius (Data.Fin.divNat row) :=
    normSq_coefficientError_le first left firstRadius firstBounds.radius_nonnegative parameter firstInside _
  have secondErrorBound : Norm.Basic.normSq secondError ≤
      coefficientErrorDisk second right secondRadius (Data.Fin.modNat row) :=
    normSq_coefficientError_le second right secondRadius secondBounds.radius_nonnegative spectral secondInside _
  have firstResidual : Norm.Basic.normSq (-(q.eval parameter * firstError)) ≤
      total * coefficientErrorDisk first left firstRadius (Data.Fin.divNat row) := by
    rw [Norm.Basic.normSq_neg, Norm.Basic.normSq_mul]
    exact mul_le_mul_direct firstSource firstErrorBound (Norm.Basic.normSq_nonneg _) totalNonnegative
  have secondResidual : Norm.Basic.normSq (-(r.eval spectral * secondError)) ≤
      total * coefficientErrorDisk second right secondRadius (Data.Fin.modNat row) := by
    rw [Norm.Basic.normSq_neg, Norm.Basic.normSq_mul]
    exact mul_le_mul_direct secondSource secondErrorBound (Norm.Basic.normSq_nonneg _) totalNonnegative
  have sourceDisk : Norm.Basic.normSq (r.eval spectral) ≤ secondBounds.source.value := by
    rw [secondBounds.source_eq]
    exact Bounds.Horner.normSq_eval_le_onDisk r secondRadius secondBounds.radius_nonnegative spectral secondInside
  have secondSourceResidual : Norm.Basic.normSq (-(r.eval spectral * secondError)) ≤
      secondBounds.source.value * coefficientErrorDisk second right secondRadius (Data.Fin.modNat row) := by
    rw [Norm.Basic.normSq_neg, Norm.Basic.normSq_mul]
    exact mul_le_mul_direct sourceDisk secondErrorBound (Norm.Basic.normSq_nonneg _)
      secondBounds.source_nonnegative
  have estimate := Companion.Arithmetic.normSq_residual_le .mul (left.eval parameter) (right.eval spectral)
    (first.powers parameter (Data.Fin.divNat row)) (second.powers spectral (Data.Fin.modNat row))
    (-(q.eval parameter * firstError)) (-(r.eval spectral * secondError)) total
    (Bounds.Horner.onDisk left firstRadius).value (Bounds.Horner.onDisk right secondRadius).value
    firstBounds.powerBound secondBounds.powerBound
    (coefficientErrorDisk first left firstRadius (Data.Fin.divNat row))
    (coefficientErrorDisk second right secondRadius (Data.Fin.modNat row)) secondBounds.source.value
    totalNonnegative (Bounds.Horner.onDisk_nonnegative left firstRadius firstBounds.radius_nonnegative).1
    (Bounds.Horner.onDisk_nonnegative right secondRadius secondBounds.radius_nonnegative).1
    firstBounds.powerBound_positive.le secondBounds.powerBound_positive.le
    (coefficientErrorDisk_nonnegative first left firstRadius firstBounds.radius_nonnegative _)
    (coefficientErrorDisk_nonnegative second right secondRadius secondBounds.radius_nonnegative _)
    secondBounds.source_nonnegative
    (Bounds.Horner.normSq_eval_le_onDisk left firstRadius firstBounds.radius_nonnegative parameter firstInside)
    (Bounds.Horner.normSq_eval_le_onDisk right secondRadius secondBounds.radius_nonnegative spectral secondInside)
    (firstBounds.normSq_power_le parameter firstInside _) (secondBounds.normSq_power_le spectral secondInside _)
    firstResidual secondResidual secondSourceResidual
  have same : Operation.residual .mul (left.eval parameter) (right.eval spectral)
      (first.powers parameter (Data.Fin.divNat row)) (second.powers spectral (Data.Fin.modNat row))
      (-(q.eval parameter * firstError)) (-(r.eval spectral * secondError)) =
      -tensorCoefficientError first second left right parameter spectral row := by
    dsimp only [Operation.residual, tensorCoefficientError, firstError, secondError]
    ring1
  rw [same, Norm.Basic.normSq_neg] at estimate
  exact estimate

/-- The computed tensor-term factor is nonnegative on the two retained disks. -/
theorem tensorTermFactor_nonnegative {q r : GaussianPolynomial} {first : Companion q} {second : Companion r}
    {firstRadius secondRadius : Rational} (firstBounds : CompanionBounds first firstRadius)
    (secondBounds : CompanionBounds second secondRadius) (left right : GaussianPolynomial)
    (row : Fin (q.natDegree * r.natDegree)) : 0 ≤ tensorTermFactor firstBounds secondBounds left right row := by
  unfold tensorTermFactor
  exact Companion.Arithmetic.residualFactor_nonnegative .mul _ _ _ _ _ _ _
    (Bounds.Horner.onDisk_nonnegative left firstRadius firstBounds.radius_nonnegative).1
    (Bounds.Horner.onDisk_nonnegative right secondRadius secondBounds.radius_nonnegative).1
    firstBounds.powerBound_positive.le secondBounds.powerBound_positive.le
    (coefficientErrorDisk_nonnegative first left firstRadius firstBounds.radius_nonnegative _)
    (coefficientErrorDisk_nonnegative second right secondRadius secondBounds.radius_nonnegative _)
    secondBounds.source_nonnegative

/-- Recursively pay the original ordered separated-error terms by their actual disk factors. -/
def separatedErrorFactor {q r : GaussianPolynomial} {first : Companion q} {second : Companion r}
    {firstRadius secondRadius : Rational} (firstBounds : CompanionBounds first firstRadius)
    (secondBounds : CompanionBounds second secondRadius) (row : Fin (q.natDegree * r.natDegree)) :
    List (GaussianPolynomial × GaussianPolynomial) → Rational
  | [] => 0
  | (left, right) :: remaining =>
      2 * (tensorTermFactor firstBounds secondBounds left right row +
        separatedErrorFactor firstBounds secondBounds row remaining)

/-- The computed ordered error factor is nonnegative. -/
theorem separatedErrorFactor_nonnegative {q r : GaussianPolynomial} {first : Companion q} {second : Companion r}
    {firstRadius secondRadius : Rational} (firstBounds : CompanionBounds first firstRadius)
    (secondBounds : CompanionBounds second secondRadius) (row : Fin (q.natDegree * r.natDegree))
    (terms : List (GaussianPolynomial × GaussianPolynomial)) :
    0 ≤ separatedErrorFactor firstBounds secondBounds row terms := by
  induction terms with
  | nil => exact le_rfl
  | cons term remaining ih =>
      cases term with
      | mk left right =>
        exact mul_nonneg_direct (by decide) (add_nonneg
          (tensorTermFactor_nonnegative firstBounds secondBounds left right row) ih)

/-- The ordered separated action error is paid by both original source-polynomial errors. -/
theorem normSq_separatedError_le {q r : GaussianPolynomial} {first : Companion q} {second : Companion r}
    {firstRadius secondRadius : Rational} (firstBounds : CompanionBounds first firstRadius)
    (secondBounds : CompanionBounds second secondRadius) (parameter spectral : Canonical)
    (firstInside : Norm.Basic.normSq parameter ≤ firstRadius) (secondInside : Norm.Basic.normSq spectral ≤ secondRadius)
    (row : Fin (q.natDegree * r.natDegree)) (terms : List (GaussianPolynomial × GaussianPolynomial)) :
    Norm.Basic.normSq (separatedError first second parameter spectral row terms) ≤
      (Norm.Basic.normSq (q.eval parameter) + Norm.Basic.normSq (r.eval spectral)) *
        separatedErrorFactor firstBounds secondBounds row terms := by
  induction terms with
  | nil =>
      change Norm.Basic.normSq 0 ≤ _ * 0
      rw [Norm.Basic.normSq_zero, mul_zero]
  | cons term remaining ih =>
      cases term with
      | mk left right =>
        change Norm.Basic.normSq (tensorCoefficientError first second left right parameter spectral row +
          separatedError first second parameter spectral row remaining) ≤ _
        have first := normSq_tensorCoefficientError_le firstBounds secondBounds left right parameter spectral
          firstInside secondInside row
        have combined := mul_le_mul_of_nonneg_left_direct (add_le_add_direct first ih) (by decide : (0 : Rational) ≤ 2)
        have estimate := (Norm.Bounds.normSq_add_le_two _ _).trans combined
        exact estimate.trans_eq (by
          change _ = _ * (2 * (tensorTermFactor firstBounds secondBounds left right row +
            separatedErrorFactor firstBounds secondBounds row remaining))
          ring0)

/-- Compute a squared-radius ceiling for the original ordered separated-value terms. -/
def separatedValueRadius (firstRadius secondRadius : Rational) :
    List (GaussianPolynomial × GaussianPolynomial) → Rational
  | [] => 0
  | (left, right) :: remaining =>
      2 * ((Bounds.Horner.onDisk left firstRadius).value * (Bounds.Horner.onDisk right secondRadius).value +
        separatedValueRadius firstRadius secondRadius remaining)

/-- Nonnegative input disks give a nonnegative separated-value radius. -/
theorem separatedValueRadius_nonnegative (firstRadius secondRadius : Rational)
    (firstNonnegative : 0 ≤ firstRadius) (secondNonnegative : 0 ≤ secondRadius)
    (terms : List (GaussianPolynomial × GaussianPolynomial)) :
    0 ≤ separatedValueRadius firstRadius secondRadius terms := by
  induction terms with
  | nil => exact le_rfl
  | cons term remaining ih =>
      cases term with
      | mk left right =>
        exact mul_nonneg_direct (by decide) (add_nonneg (mul_nonneg_direct
          (Bounds.Horner.onDisk_nonnegative left firstRadius firstNonnegative).1
          (Bounds.Horner.onDisk_nonnegative right secondRadius secondNonnegative).1) ih)

/-- The retained scalar reading lies in its computed separated-value disk. -/
theorem normSq_separatedValue_le (firstRadius secondRadius : Rational)
    (firstNonnegative : 0 ≤ firstRadius) (secondNonnegative : 0 ≤ secondRadius)
    (parameter spectral : Canonical) (firstInside : Norm.Basic.normSq parameter ≤ firstRadius)
    (secondInside : Norm.Basic.normSq spectral ≤ secondRadius)
    (terms : List (GaussianPolynomial × GaussianPolynomial)) :
    Norm.Basic.normSq (separatedValue parameter spectral terms) ≤
      separatedValueRadius firstRadius secondRadius terms := by
  induction terms with
  | nil =>
      change Norm.Basic.normSq 0 ≤ 0
      rw [Norm.Basic.normSq_zero]
  | cons term remaining ih =>
      cases term with
      | mk left right =>
        change Norm.Basic.normSq (left.eval parameter * right.eval spectral +
          separatedValue parameter spectral remaining) ≤ _
        have product : Norm.Basic.normSq (left.eval parameter * right.eval spectral) ≤
            (Bounds.Horner.onDisk left firstRadius).value * (Bounds.Horner.onDisk right secondRadius).value := by
          rw [Norm.Basic.normSq_mul]
          exact mul_le_mul_direct
            (Bounds.Horner.normSq_eval_le_onDisk left firstRadius firstNonnegative parameter firstInside)
            (Bounds.Horner.normSq_eval_le_onDisk right secondRadius secondNonnegative spectral secondInside)
            (Norm.Basic.normSq_nonneg _) (Bounds.Horner.onDisk_nonnegative left firstRadius firstNonnegative).1
        exact (Norm.Bounds.normSq_add_le_two _ _).trans
          (mul_le_mul_of_nonneg_left_direct (add_le_add_direct product ih) (by decide))

/-- The original bivariate value lies in the disk computed from its own coefficient table. -/
theorem normSq_bivariate_le (table : Dense.Bivariate.Basic.DenseBivariate Canonical)
    (firstRadius secondRadius : Rational) (firstNonnegative : 0 ≤ firstRadius) (secondNonnegative : 0 ≤ secondRadius)
    (parameter spectral : Canonical) (firstInside : Norm.Basic.normSq parameter ≤ firstRadius)
    (secondInside : Norm.Basic.normSq spectral ≤ secondRadius) :
    Norm.Basic.normSq (Dense.Bivariate.Basic.eval table spectral parameter) ≤
      separatedValueRadius firstRadius secondRadius (bivariateTerms table.coeffs) := by
  rw [← separatedValue_bivariate table parameter spectral]
  exact normSq_separatedValue_le firstRadius secondRadius firstNonnegative secondNonnegative parameter spectral
    firstInside secondInside (bivariateTerms table.coeffs)

set_option genInjectivity false in
/-- Cached inverse-row Horner folds and common ceiling for the bivariate pencil at its tensor unit row. -/
structure BivariateInverseBounds {q r : GaussianPolynomial} (first : Companion q) (second : Companion r)
    (table : Dense.Bivariate.Basic.DenseBivariate Canonical)
    (pencil : Pencil.Certificate (bivariateOperator first second table)) (radius : Rational) where
  /-- Bounds for the inverse coefficients of the actual pencil at its tensor unit row. -/
  entries : Purelib.Data.Vector Purelib.Polynomial.Bounds.Horner (q.natDegree * r.natDegree)
  /-- Each inverse fold uses the same output disk and pencil. -/
  entries_eq : ∀ col, entries col = Bounds.Horner.onDisk
    (pencil.data.inverse (Fin.mkDivMod first.firstIndex second.firstIndex) col) radius
  /-- A common bound for all inverse entries. -/
  ceiling : Rational
  /-- The common inverse bound is the finite sum of the cached entries and a unit floor. -/
  ceiling_eq : ceiling = 1 + Fin.sumFin (fun col => (entries col).value)

set_option genInjectivity false in
/-- Cached separated-error row factors and common ceiling for the bivariate pencil. -/
structure BivariateErrorBounds {q r : GaussianPolynomial} {first : Companion q} {second : Companion r}
    {firstRadius secondRadius : Rational} (table : Dense.Bivariate.Basic.DenseBivariate Canonical)
    (firstBounds : CompanionBounds first firstRadius) (secondBounds : CompanionBounds second secondRadius) where
  /-- Cached factors for the original separated action errors. -/
  factors : Purelib.Data.Vector Rational (q.natDegree * r.natDegree)
  /-- Every factor retains its original row and coefficient table. -/
  factors_eq : ∀ row, factors row = separatedErrorFactor firstBounds secondBounds row (bivariateTerms table.coeffs)
  /-- A common bound for the separated error factors. -/
  ceiling : Rational
  /-- The common error bound is the finite sum of the cached factors and a unit floor. -/
  ceiling_eq : ceiling = 1 + Fin.sumFin (fun row => factors row)

set_option genInjectivity false in
/-- Cached bounds for the actual bivariate pencil and its two companion disks.

The output radius, row factors and inverse-row Horner folds are retained with
their defining equations so that the polynomial estimate uses the same data. -/
structure BivariatePencilBounds {q r : GaussianPolynomial} (first : Companion q) (second : Companion r)
    (table : Dense.Bivariate.Basic.DenseBivariate Canonical)
    (firstRadius secondRadius : Rational) where
  /-- Bounds for the first original companion. -/
  firstBounds : CompanionBounds first firstRadius
  /-- Bounds for the second original companion. -/
  secondBounds : CompanionBounds second secondRadius
  /-- The original bivariate operator's computed pencil. -/
  pencil : Pencil.Certificate (bivariateOperator first second table)
  /-- The pencil is prepared from the retained companions and coefficient table. -/
  pencil_eq : pencil = bivariatePencil first second table
  /-- The output disk obtained from the original bivariate coefficient table. -/
  radius : Rational
  /-- The output disk is computed from the original coefficient table. -/
  radius_eq : radius = separatedValueRadius firstRadius secondRadius (bivariateTerms table.coeffs)
  /-- Cached inverse-row Horner bounds and their common ceiling. -/
  inverse : BivariateInverseBounds first second table pencil radius
  /-- Cached separated-error factors and their common ceiling. -/
  error : BivariateErrorBounds table firstBounds secondBounds

constructive_injectivity BivariatePencilBounds

/-- Compute the original companion, separated-error and pencil inverse-row bounds once. -/
def BivariatePencilBounds.prepare {q r : GaussianPolynomial} (first : Companion q) (second : Companion r)
    (table : Dense.Bivariate.Basic.DenseBivariate Canonical)
    (firstRadius secondRadius : Rational) (firstNonnegative : 0 ≤ firstRadius)
    (secondNonnegative : 0 ≤ secondRadius) : BivariatePencilBounds first second table firstRadius secondRadius :=
  let firstBounds := CompanionBounds.prepare first firstRadius firstNonnegative
  let secondBounds := CompanionBounds.prepare second secondRadius secondNonnegative
  let pencil := bivariatePencil first second table
  let radius := separatedValueRadius firstRadius secondRadius (bivariateTerms table.coeffs)
  let inverse := vectorOfFn fun col => Bounds.Horner.onDisk
    (pencil.data.inverse (Fin.mkDivMod first.firstIndex second.firstIndex) col) radius
  let factors := vectorOfFn fun row => separatedErrorFactor firstBounds secondBounds row (bivariateTerms table.coeffs)
  ⟨firstBounds, secondBounds, pencil, rfl, radius, rfl,
    ⟨inverse, fun col => vectorOfFn_apply _ col, 1 + Fin.sumFin (fun col => (inverse col).value), rfl⟩,
    ⟨factors, fun row => vectorOfFn_apply _ row, 1 + Fin.sumFin (fun row => factors row), rfl⟩⟩

namespace BivariatePencilBounds

variable {q r : GaussianPolynomial} {first : Companion q} {second : Companion r}
  {table : Dense.Bivariate.Basic.DenseBivariate Canonical} {firstRadius secondRadius : Rational}

/-- The retained output disk is nonnegative. -/
theorem radius_nonnegative (bounds : BivariatePencilBounds first second table firstRadius secondRadius) :
    0 ≤ bounds.radius := by
  rw [bounds.radius_eq]
  exact separatedValueRadius_nonnegative firstRadius secondRadius bounds.firstBounds.radius_nonnegative
    bounds.secondBounds.radius_nonnegative _

/-- Each cached inverse-row fold is nonnegative. -/
theorem inverse_nonnegative (bounds : BivariatePencilBounds first second table firstRadius secondRadius)
    (col : Fin (q.natDegree * r.natDegree)) : 0 ≤ (bounds.inverse.entries col).value := by
  rw [bounds.inverse.entries_eq]
  exact (Bounds.Horner.onDisk_nonnegative _ _ bounds.radius_nonnegative).1

/-- Each cached separated-error factor is nonnegative. -/
theorem factors_nonnegative (bounds : BivariatePencilBounds first second table firstRadius secondRadius)
    (row : Fin (q.natDegree * r.natDegree)) : 0 ≤ bounds.error.factors row := by
  rw [bounds.error.factors_eq]
  exact separatedErrorFactor_nonnegative bounds.firstBounds bounds.secondBounds row _

/-- The common inverse ceiling is nonnegative. -/
theorem inverseCeiling_nonnegative (bounds : BivariatePencilBounds first second table firstRadius secondRadius) :
    0 ≤ bounds.inverse.ceiling := by
  rw [bounds.inverse.ceiling_eq]
  exact add_nonneg (by decide) (Rational.Order.weight_sum_nonnegative _ bounds.inverse_nonnegative)

/-- The common separated-error ceiling is nonnegative. -/
theorem errorCeiling_nonnegative (bounds : BivariatePencilBounds first second table firstRadius secondRadius) :
    0 ≤ bounds.error.ceiling := by
  rw [bounds.error.ceiling_eq]
  exact add_nonneg (by decide) (Rational.Order.weight_sum_nonnegative _ bounds.factors_nonnegative)

/-- Each cached inverse coefficient on the computed output disk is bounded by the retained ceiling. -/
theorem normSq_inverse_le (bounds : BivariatePencilBounds first second table firstRadius secondRadius)
    (point : Canonical) (inside : Norm.Basic.normSq point ≤ bounds.radius)
    (col : Fin (q.natDegree * r.natDegree)) :
    Norm.Basic.normSq ((bounds.pencil.data.inverse
      (Fin.mkDivMod first.firstIndex second.firstIndex) col).eval point) ≤ bounds.inverse.ceiling := by
  have reading : Norm.Basic.normSq ((bounds.pencil.data.inverse
      (Fin.mkDivMod first.firstIndex second.firstIndex) col).eval point) ≤ (bounds.inverse.entries col).value := by
    rw [bounds.inverse.entries_eq]
    exact Bounds.Horner.normSq_eval_le_onDisk _ _ bounds.radius_nonnegative point inside
  have retained := Rational.Order.entry_le_sumFin (fun col => (bounds.inverse.entries col).value)
    bounds.inverse_nonnegative col
  have floor : Fin.sumFin (fun col => (bounds.inverse.entries col).value) ≤ bounds.inverse.ceiling := by
    rw [bounds.inverse.ceiling_eq]
    have ordered := add_le_add_direct (by decide : (0 : Rational) ≤ 1)
      (show Fin.sumFin (fun col => (bounds.inverse.entries col).value) ≤ _ from le_rfl)
    rw [Fraction.zero_add] at ordered
    exact ordered
  exact reading.trans (retained.trans floor)

/-- Every cached separated-error factor is bounded by the common retained ceiling. -/
theorem factor_le (bounds : BivariatePencilBounds first second table firstRadius secondRadius)
    (row : Fin (q.natDegree * r.natDegree)) : bounds.error.factors row ≤ bounds.error.ceiling := by
  have retained := Rational.Order.entry_le_sumFin (fun row => bounds.error.factors row) bounds.factors_nonnegative row
  have floor : Fin.sumFin (fun row => bounds.error.factors row) ≤ bounds.error.ceiling := by
    rw [bounds.error.ceiling_eq]
    have ordered := add_le_add_direct (by decide : (0 : Rational) ≤ 1)
      (show Fin.sumFin (fun row => bounds.error.factors row) ≤ _ from le_rfl)
    rw [Fraction.zero_add] at ordered
    exact ordered
  exact retained.trans floor

/-- Both original polynomial errors pay the actual bivariate-pencil polynomial reading. -/
theorem normSq_polynomial_le (bounds : BivariatePencilBounds first second table firstRadius secondRadius)
    (parameter spectral : Canonical) (firstInside : Norm.Basic.normSq parameter ≤ firstRadius)
    (secondInside : Norm.Basic.normSq spectral ≤ secondRadius) :
    Norm.Basic.normSq (bounds.pencil.polynomial.eval
      (Dense.Bivariate.Basic.eval table spectral parameter)) ≤
      (Norm.Basic.normSq (q.eval parameter) + Norm.Basic.normSq (r.eval spectral)) *
        (((q.natDegree * r.natDegree : Nat) : Rational) ^ 2 * bounds.inverse.ceiling * bounds.error.ceiling) := by
  let point := Dense.Bivariate.Basic.eval table spectral parameter
  let index := Fin.mkDivMod first.firstIndex second.firstIndex
  let errors := Norm.Basic.normSq (q.eval parameter) + Norm.Basic.normSq (r.eval spectral)
  let residual := vectorOfFn fun row =>
    -separatedError first second parameter spectral row (bivariateTerms table.coeffs)
  have pointInside : Norm.Basic.normSq point ≤ bounds.radius := by
    rw [bounds.radius_eq]
    exact normSq_bivariate_le table firstRadius secondRadius bounds.firstBounds.radius_nonnegative
      bounds.secondBounds.radius_nonnegative parameter spectral firstInside secondInside
  have terms : ∀ row : Fin (q.natDegree * r.natDegree), Norm.Basic.normSq
      (Evaluation.evalMatrix point bounds.pencil.data.inverse index row * residual row) ≤
        bounds.inverse.ceiling * (errors * bounds.error.ceiling) := by
    intro row
    have inverse : Norm.Basic.normSq
        (Evaluation.evalMatrix point bounds.pencil.data.inverse index row) ≤
          bounds.inverse.ceiling := by
      rw [Evaluation.evalMatrix_apply]
      exact bounds.normSq_inverse_le point pointInside row
    have error : Norm.Basic.normSq (residual row) ≤ errors * bounds.error.ceiling := by
      dsimp only [residual]
      rw [vectorOfFn_apply, Norm.Basic.normSq_neg]
      have original := normSq_separatedError_le bounds.firstBounds bounds.secondBounds parameter spectral
        firstInside secondInside row (bivariateTerms table.coeffs)
      rw [← bounds.error.factors_eq row] at original
      exact original.trans (mul_le_mul_of_nonneg_left_direct (bounds.factor_le row)
        (add_nonneg (Norm.Basic.normSq_nonneg _) (Norm.Basic.normSq_nonneg _)))
    rw [Norm.Basic.normSq_mul]
    exact mul_le_mul_direct inverse error (Norm.Basic.normSq_nonneg _) bounds.inverseCeiling_nonnegative
  have estimate := Norm.Sum.Indexed.normSq_sumFin_le
    (fun row : Fin (q.natDegree * r.natDegree) =>
      Evaluation.evalMatrix point bounds.pencil.data.inverse index row * residual row)
    (bounds.inverse.ceiling * (errors * bounds.error.ceiling)) terms
  have reading := bivariatePencil_residual first second table parameter spectral
  rw [← bounds.pencil_eq] at reading
  rw [reading, SquareMatrix.Multiplication.matrixVector_apply]
  exact estimate.trans_eq (by dsimp only [errors]; ring0)

/-- The computed polynomial residual multiplier is nonnegative. -/
theorem multiplier_nonnegative (bounds : BivariatePencilBounds first second table firstRadius secondRadius) :
    0 ≤ (((q.natDegree * r.natDegree : Nat) : Rational) ^ 2 * bounds.inverse.ceiling * bounds.error.ceiling) :=
  mul_nonneg_direct (mul_nonneg_direct (sq_nonneg_direct _) bounds.inverseCeiling_nonnegative)
    bounds.errorCeiling_nonnegative

/-- Transport synchronized original residuals to the actual bivariate sample program.

The output sample equation relates each actual source sample, rather than only
their named limits. The result retains the original reading and computed pencil. -/
def residualFromSamples (bounds : BivariatePencilBounds first second table firstRadius secondRadius)
    {firstChannel secondChannel : CoherentNamed}
    (firstResidual : Purelib.Polynomial.Approximation.Gaussian.Residual q firstChannel)
    (secondResidual : Purelib.Polynomial.Approximation.Gaussian.Residual r secondChannel)
    (reading : Reading)
    (firstContained : firstResidual.source.centerBound ≤ firstRadius)
    (secondContained : secondResidual.source.centerBound ≤ secondRadius)
    (samples : ∀ index, reading.source.sample index = Dense.Bivariate.Basic.eval table
      (secondResidual.source.sample index) (firstResidual.source.sample index)) :
    Purelib.Polynomial.Approximation.Gaussian.Residual bounds.pencil.polynomial reading.channel := by
  let multiplier := ((q.natDegree * r.natDegree : Nat) : Rational) ^ 2 *
    bounds.inverse.ceiling * bounds.error.ceiling
  let scale := (firstResidual.scale + secondResidual.scale) * multiplier
  apply Purelib.Polynomial.Approximation.Gaussian.Residual.ofGeometric
    (bounds.pencil.degree_pos (Nat.mul_pos first.positive second.positive))
    reading.source reading.agreement scale
    (mul_nonneg_direct (add_nonneg firstResidual.scale_nonnegative secondResidual.scale_nonnegative)
      bounds.multiplier_nonnegative)
  intro index
  rw [samples index]
  have estimate := bounds.normSq_polynomial_le (firstResidual.source.sample index)
    (secondResidual.source.sample index) ((firstResidual.source.sample_bounded index).trans firstContained)
    ((secondResidual.source.sample_bounded index).trans secondContained)
  have inputBound := add_le_add_direct (firstResidual.bound index) (secondResidual.bound index)
  have paid := mul_le_mul_of_nonneg_right_direct inputBound bounds.multiplier_nonnegative
  exact estimate.trans (paid.trans_eq (by
    dsimp only [scale, multiplier]
    rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    ring0))

end BivariatePencilBounds

end Purelib.LinearAlgebra.SpectralFlow.Clusters
