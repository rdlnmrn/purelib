module

public import Purelib.Curves.Superelliptic.Differentials.Polynomial
public import Purelib.Polynomial.Dense.Gaussian.NonzeroEvaluation.Segment
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.RootBound
import Purelib.Data.Fin.Family
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Reverse

/-! # Fixed affine probes for the original cleared differential rows -/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials

open Purelib.Data.Fin
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector NonzeroGaussianVector)
open Purelib.Polynomial.Dense
open Gaussian (NonzeroEvaluation)
open Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}

/-- The total number of original family indices bounds each family length. -/
private theorem size_le_total : {count : Nat} → (sizes : Nat → Nat) → (row : Fin count) →
    sizes row.val ≤ Family.total count sizes
  | 0, _, row => Fin.elim0 row
  | _ + 1, sizes, row =>
    Fin.cases (Nat.le_add_right (sizes 0) _) (fun tail =>
      (size_le_total (fun index => sizes (index + 1)) tail).trans (Nat.le_add_left _ _)) row

/-- A zero reading at every distinct sample forces a polynomial within the given coefficient bound to vanish. -/
private theorem isZero_of_samples {count : Nat} (polynomial : CoefficientPolynomial)
    (enough : polynomial.degreeCount ≤ count) (points : Fin count → Canonical)
    (distinct : Function.Injective points) (zeros : ∀ index, polynomial.eval (points index) = 0) :
    polynomial.isZero = true := by
  cases zero : polynomial.isZero with
  | true => rfl
  | false =>
    have bound := RootBound.Extensionality.nodup_zeros_length_lt_degreeCount polynomial zero
      (List.ofFn points) (OfFn.Nodup.nodup_ofFn_of_injective distinct) (by
        intro point member
        rcases OfFn.Basic.mem_ofFn.mp member with ⟨index, rfl⟩
        exact zeros index)
    rw [OfFn.Basic.length_ofFn] at bound
    exact (Nat.not_lt_of_ge enough bound).elim

/-- The fixed affine and sheet samples separate every original differential coefficient.

The same base probes are used for all vectors. Each base probe has a
distinct sheet sample for each proper denominator slot. Vanishing on the
sheet samples forces the cleared polynomial at that probe to be zero.
The distinct base probes then force the original numerator rows to be
zero. The affine segment and the supplied ordered sheet samples are kept.
-/
public theorem coefficient_zero_of_probe_samples_zero (rows : curve.RowPolynomials coefficients)
    (origin direction : Canonical) (nonconstant : direction ≠ 0)
    (sheet : Fin curve.differentialDimension → Fin (sheets - 1) → Canonical)
    (distinct : ∀ probe, Function.Injective (sheet probe))
    (zeros : ∀ probe root,
      (curve.clearedPolynomial coefficients rows
        (NonzeroEvaluation.segmentPoint origin direction curve.differentialDimension probe)).eval
        (sheet probe root) = 0)
    (index : Fin curve.differentialDimension) : coefficients index = 0 := by
  by_cases zero : coefficients index = 0
  · exact zero
  · let witness : NonzeroGaussianVector coefficients := ⟨index, zero⟩
    let denominator := (Differential.ofIndex curve index).denominator
    let points := NonzeroEvaluation.segmentPoint origin direction curve.differentialDimension
    have rowZeros : ∀ probe, (rows.val denominator).eval (points probe) = 0 := by
      intro probe
      by_cases rowZero : (rows.val denominator).eval (points probe) = 0
      · exact rowZero
      · have clearedNonzero := curve.clearedPolynomial_nonzero coefficients rows witness (points probe) rowZero
        let cleared := curve.clearedPolynomial coefficients rows (points probe)
        have enough : cleared.degreeCount ≤ sheets - 1 :=
          (Basic.DensePolynomial.degreeCount_le_coeffs_length cleared).trans_eq
            (curve.clearedPolynomial_length coefficients rows (points probe))
        exact (Bool.noConfusion ((isZero_of_samples cleared enough (sheet probe) (distinct probe)
          (zeros probe)).symm.trans clearedNonzero))
    have length : (rows.val denominator).coeffs.length =
        curve.differentialCount (denominator.val + 1) := by
      rw [rows.row_eq, curve.rowPolynomial_coeffs, Reverse.length_reverse, OfFn.Basic.length_ofFn]
    have enough : (rows.val denominator).degreeCount ≤ curve.differentialDimension :=
      ((Basic.DensePolynomial.degreeCount_le_coeffs_length (rows.val denominator)).trans_eq length).trans
        (size_le_total (fun row => curve.differentialCount (row + 1)) denominator)
    have allZero := isZero_of_samples (rows.val denominator) enough points
      (NonzeroEvaluation.segmentPoint_injective origin direction nonconstant curve.differentialDimension) rowZeros
    have nonzero := (congrArg Basic.DensePolynomial.isZero (rows.row_eq denominator)).trans
      (curve.rowPolynomial_nonzero coefficients witness)
    exact Bool.noConfusion (allZero.symm.trans nonzero)

end Purelib.Curves.Superelliptic.Curve.RowPolynomials
