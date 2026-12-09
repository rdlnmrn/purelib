module

public import Purelib.Curves.Superelliptic.Differentials.Polynomial
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Dense.Gaussian.Bounds.Horner.CoefficientCeiling
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Stage-uniform Horner ceilings for the original cleared row polynomial -/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials

open Purelib
open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Gaussian.RationalEmbedding (realPoint normSq_realPoint)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Algebra.FiniteSum.Rational.Order (weight_le_sum)
open Purelib.Data.List.OfFn.Basic (mem_ofFn length_ofFn)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}

/-- A common reference coefficient whose quadrance bounds every saved row evaluation in the source box. -/
private def coefficientReference (rows : curve.RowPolynomials coefficients) (source : Box) : Canonical :=
  realPoint (max 1 (sumFin fun row : Fin (sheets - 1) => Bounds.Box.denseEvalNormMajorant (rows.val row) source))

/-- The coefficient reference pays the actual value at every original row and contained base point. -/
private theorem coefficientReference_le (rows : curve.RowPolynomials coefficients) (source : Box)
    {base : Canonical} (inside : source.Contains base) (row : Fin (sheets - 1)) :
    normSq ((rows.val row).eval base) ≤ normSq (coefficientReference rows source) := by
  let bound := fun index : Fin (sheets - 1) => Bounds.Box.denseEvalNormMajorant (rows.val index) source
  let value := max 1 (sumFin bound)
  have one : 1 ≤ value := Basic.le_max_left _ _
  have nonnegative : 0 ≤ value := (by decide : (0 : Rational) ≤ 1).trans one
  have square : value ≤ value ^ 2 := by
    rw [pow_two]
    exact (_root_.mul_one value).symm.trans_le
      (Arithmetic.mul_le_mul_of_nonneg_left_direct one nonnegative)
  have rowBound := Bounds.Box.normSq_eval_le_denseEvalNormMajorant (rows.val row) inside
  have sumBound := weight_le_sum bound (fun index => (Bounds.Box.denseEvalNormMajorant_pos _ _).le) row
  have radius := sumBound.trans (Basic.le_max_right (1 : Rational) (sumFin bound))
  exact (rowBound.trans (radius.trans square)).trans_eq (normSq_realPoint value).symm

/-- Uniform squared-value and slope ceilings of the original cleared numerator.

The original saved row values are bounded on a fixed source box. A single
Horner fold of the same length with those uniform coefficient ceilings
bounds every cleared polynomial at a source point and a smaller parameter box.
-/
public def clearedHornerCeiling (rows : curve.RowPolynomials coefficients) (source parameterBox : Box) :
    Bounds.Horner :=
  let reference := coefficientReference rows source
  (List.replicate (sheets - 1) reference).foldl (Bounds.Horner.step parameterBox.normSqBound) ⟨0, 0⟩

/-- The actual cleared numerator's original Horner bounds obey the same uniform coefficients. -/
public theorem clearedHorner_le (rows : curve.RowPolynomials coefficients) (source parameterBox : Box)
    {base : Canonical} (inside : source.Contains base) {region : Box}
    (radiusBound : region.normSqBound ≤ parameterBox.normSqBound) :
    Bounds.Box.denseEvalNormBound (curve.clearedPolynomial coefficients rows base) region ≤
        (rows.clearedHornerCeiling source parameterBox).value ∧
      Bounds.Box.denseEvalNormLipschitzBound (curve.clearedPolynomial coefficients rows base) region ≤
        (rows.clearedHornerCeiling source parameterBox).slope := by
  let word := fun row : Fin (sheets - 1) => (rows.val row).eval base
  have coeffs (value : Canonical) (member : value ∈ List.ofFn word) :
      normSq value ≤ normSq (coefficientReference rows source) := by
    obtain ⟨row, same⟩ := mem_ofFn.mp member
    exact (congrArg normSq same).symm.trans_le (rows.coefficientReference_le source inside row)
  have fold := Bounds.Horner.fold_bounds_le_of_uniform (List.ofFn word) region.normSqBound_nonneg radiusBound
    (coefficientReference rows source) coeffs ⟨0, 0⟩ ⟨0, 0⟩ (by decide) (by decide) le_rfl le_rfl
  dsimp only at fold
  rw [length_ofFn] at fold
  change (Bounds.Box.denseHornerNormBounds _ region).value ≤ _ ∧
    (Bounds.Box.denseHornerNormBounds _ region).slope ≤ _
  unfold Bounds.Box.denseHornerNormBounds
  rw [curve.clearedPolynomial_saved_coeffs coefficients rows base]
  exact fold

/-- The cleared numerator's actual positive value majorant obeys the same uniform ceiling. -/
public theorem clearedNormMajorant_le (rows : curve.RowPolynomials coefficients) (source parameterBox : Box)
    {base : Canonical} (inside : source.Contains base) {region : Box}
    (radiusBound : region.normSqBound ≤ parameterBox.normSqBound) :
    Bounds.Box.denseEvalNormMajorant (curve.clearedPolynomial coefficients rows base) region ≤
      max 1 (rows.clearedHornerCeiling source parameterBox).value :=
  Basic.max_le (Basic.le_max_left _ _)
    ((rows.clearedHorner_le source parameterBox inside radiusBound).1.trans (Basic.le_max_right _ _))

/-- The cleared numerator's actual positive Lipschitz multiplier obeys the same uniform ceiling. -/
public theorem clearedLipschitz_le (rows : curve.RowPolynomials coefficients) (source parameterBox : Box)
    {base : Canonical} (inside : source.Contains base) {region : Box}
    (radiusBound : region.normSqBound ≤ parameterBox.normSqBound) :
    Bounds.Box.denseLipschitzBound (curve.clearedPolynomial coefficients rows base) region ≤
      max 1 (rows.clearedHornerCeiling source parameterBox).slope :=
  Basic.max_le (Basic.le_max_left _ _)
    ((rows.clearedHorner_le source parameterBox inside radiusBound).2.trans (Basic.le_max_right _ _))

end Purelib.Curves.Superelliptic.Curve.RowPolynomials
