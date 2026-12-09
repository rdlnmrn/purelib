module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.Rectangle
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Perturbation
import Purelib.Polynomial.Winding.Box.Rouche
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.UniformLocalEquality
import Purelib.Data.List.Map
import Purelib.Tactic.Ring

/-! Coefficient-derived variation of the original characteristic family. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data
open Gaussian.Basic (Canonical)
open Rat.Fraction
open Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Purelib.Polynomial.Dense
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Gaussian.List.Proximity (CoefficientsClose)
open Purelib.Polynomial.Dense.Gaussian.Bounds

/-- A common Lipschitz multiplier for every polynomial in a finite coefficient table.

The maximum retains the order and contents of the original table; the unit
floor ensures a positive result even for an empty table. -/
@[expose] def coefficientSlope : List (Basic.CoefficientPolynomial Canonical) → Box → Rational
  | [], _ => 1
  | coefficient :: tail, box => max (Box.denseLipschitzBound coefficient box) (coefficientSlope tail box)

/-- The common coefficient slope is positive for every finite table. -/
theorem coefficientSlope_pos (coefficients : List (Basic.CoefficientPolynomial Canonical)) (box : Box) :
    0 < coefficientSlope coefficients box := by
  cases coefficients with
  | nil => exact zero_lt_one
  | cons coefficient tail =>
      exact (Box.denseLipschitzBound_pos coefficient box).trans_le (Rat.Fraction.Order.Basic.le_max_left _ _)

/-- The original coefficient evaluations vary within their computed common slope. -/
theorem coefficientSlope_close (coefficients : List (Basic.CoefficientPolynomial Canonical))
    (box : Box) {left right : Canonical} (leftInside : box.Contains left) (rightInside : box.Contains right)
    (bound : Rational) (slopeBound : coefficientSlope coefficients box ≤ bound) :
    CoefficientsClose (coefficients.map fun coefficient => coefficient.eval left)
      (coefficients.map fun coefficient => coefficient.eval right)
      (bound * Gaussian.Norm.Basic.normSq (left - right)) := by
  induction coefficients with
  | nil => trivial
  | cons coefficient tail ih =>
      change Gaussian.Norm.Basic.normSq (coefficient.eval left - coefficient.eval right) ≤ _ ∧ _
      constructor
      · exact (Box.normSq_eval_sub_eval_le_denseLipschitzBound coefficient leftInside rightInside).trans
          (mul_le_mul_of_nonneg_right_direct
            ((Rat.Fraction.Order.Basic.le_max_left _ _).trans slopeBound)
            (Gaussian.Norm.Basic.normSq_nonneg (left - right)))
      · exact ih ((Rat.Fraction.Order.Basic.le_max_right _ _).trans slopeBound)

/-- Compute a uniform spectral-box variation multiplier from the actual coefficient table.

The inner box bounds the parameter values, and the outer box bounds spectral
coordinates. The multiplier controls the squared change of every actual
characteristic evaluation by the squared distance between the parameters. -/
@[expose] def characteristicVariation {n : Nat} (piece : Matrix.Hermitian.Path.RawPiece n)
    (parameterBox spectralBox : Box) : Rational :=
  Perturbation.Value.hornerPerturbationBudget (polynomial piece.entries).coeffs.length
    (coefficientSlope (polynomial piece.entries).coeffs parameterBox) spectralBox.normSqBound

/-- The computed characteristic multiplier is nonnegative. -/
theorem characteristicVariation_nonneg {n : Nat} (piece : Matrix.Hermitian.Path.RawPiece n)
    (parameterBox spectralBox : Box) : 0 ≤ characteristicVariation piece parameterBox spectralBox :=
  Perturbation.Value.hornerPerturbationBudget_nonneg _
    (coefficientSlope_pos _ _).le spectralBox.normSqBound_nonneg

/-- The computed multiplier bounds changes of the original characteristic polynomial.

Both parameter points belong to the retained parameter box and the spectral
point belongs to the retained spectral box. Normalization of each actual
characteristic specialization leaves its evaluation unchanged. -/
theorem characteristicVariation_bound {n : Nat} (piece : Matrix.Hermitian.Path.RawPiece n)
    (parameterBox spectralBox : Box) {left right z : Canonical}
    (leftInside : parameterBox.Contains left) (rightInside : parameterBox.Contains right)
    (spectralInside : spectralBox.Contains z) :
    Gaussian.Norm.Basic.normSq ((atParameter piece.entries left).eval z -
      (atParameter piece.entries right).eval z) ≤
      Gaussian.Norm.Basic.normSq (left - right) * characteristicVariation piece parameterBox spectralBox := by
  let coefficients := (polynomial piece.entries).coeffs
  let distance := Gaussian.Norm.Basic.normSq (left - right)
  let slope := coefficientSlope coefficients parameterBox
  have close := coefficientSlope_close coefficients parameterBox leftInside rightInside slope (le_refl slope)
  have nonnegative : 0 ≤ slope * distance := mul_nonneg_direct (coefficientSlope_pos _ _).le
    (Gaussian.Norm.Basic.normSq_nonneg _)
  have estimate := Box.Perturbation.normSq_evalCoeffs_sub_le_onBox
    (coefficients.map fun coefficient => coefficient.eval left)
    (coefficients.map fun coefficient => coefficient.eval right)
    (slope * distance) nonnegative spectralBox spectralInside close
  rw [show slope * distance = distance * slope by exact Rat.Fraction.mul_comm _ _,
    Perturbation.Value.hornerPerturbationBudget_scale] at estimate
  rw [Purelib.Data.List.Map.length_map] at estimate
  change Gaussian.Norm.Basic.normSq
    ((Bivariate.Specialization.atInner left (polynomial piece.entries)).eval z -
      (Bivariate.Specialization.atInner right (polynomial piece.entries)).eval z) ≤ _ at estimate
  simpa only [atParameter, Basic.DensePolynomial.eval_normalize, characteristicVariation,
    coefficients, slope, distance] using estimate

/-- Close original parameter values have equal characteristic contour readings.

The strict payment uses the coefficient-computed variation and the actual
clearance of the second specialization. Both readings use the same proper
spectral rectangle; no root or winding count is supplied as input. -/
theorem characteristicWinding_eq_of_close {n : Nat} (piece : Matrix.Hermitian.Path.RawPiece n)
    (parameterBox spectralBox : Box) (proper : spectralBox.Proper) {left right : Canonical}
    (leftInside : parameterBox.Contains left) (rightInside : parameterBox.Contains right)
    (clearance : Purelib.Polynomial.Clearance.Box.Boundary.Basic.BoundaryClearance
      (atParameter piece.entries right) spectralBox)
    (paid : Gaussian.Norm.Basic.normSq (left - right) * characteristicVariation piece parameterBox spectralBox <
      clearance.bound) :
    Winding.Box.Basic.quadrupledBoxWinding (atParameter piece.entries left) spectralBox =
      Winding.Box.Basic.quadrupledBoxWinding (atParameter piece.entries right) spectralBox := by
  let first := atParameter piece.entries left
  let second := atParameter piece.entries right
  have identity : second + (first - second) = first :=
    Gaussian.Extensionality.add_sub_left_eq_of_normalized second first (Basic.DensePolynomial.normalize_normalize _)
  have comparison := Winding.Box.Rouche.quadrupledBoxWinding_add_eq_of_uniformBound
    second (first - second) spectralBox proper clearance
    (Gaussian.Norm.Basic.normSq (left - right) * characteristicVariation piece parameterBox spectralBox) paid (by
      intro z boundary
      rw [Basic.DensePolynomial.eval_sub, ← Gaussian.Norm.Basic.normSq_eq_canonical]
      exact characteristicVariation_bound piece parameterBox spectralBox leftInside rightInside boundary.1)
  rw [identity] at comparison
  exact comparison

/-- The actual characteristic contour reading is constant on a paid parameter cell.

Both retained boundary scans supply a uniform clearance on the proper spectral
rectangle. A coefficient-computed local radius pays Rouché's strict inequality;
finite midpoint subdivision extends the local comparison across the cell. -/
theorem characteristicWinding_eq_on_cell {n : Nat} {piece : Matrix.Hermitian.Path.RawPiece n}
    {hermitian : Matrix.Hermitian.Path.CoefficientHermitian piece} {cell : ParameterCell piece}
    {left right : Rational} (ordered : left ≤ right) (height : Rational) (positive : 0 < height)
    (proper : (spectralRectangle left right height ordered positive).Proper)
    (leftPrepared : BoundaryWitness piece hermitian cell left)
    (leftClear : Matrix.Hermitian.Diagonalization.EndpointClear leftPrepared.anchor.diagonalization)
    (leftPaid : 4 * ((n : Rational) * leftPrepared.variation) ≤ leftClear.inverse.actionGap)
    (rightPrepared : BoundaryWitness piece hermitian cell right)
    (rightClear : Matrix.Hermitian.Diagonalization.EndpointClear rightPrepared.anchor.diagonalization)
    (rightPaid : 4 * ((n : Rational) * rightPrepared.variation) ≤ rightClear.inverse.actionGap)
    {first second : Rational} (firstInside : cell.lower ≤ first ∧ first ≤ cell.upper)
    (secondInside : cell.lower ≤ second ∧ second ≤ cell.upper) :
    Winding.Box.Basic.quadrupledBoxWinding (atParameter piece.entries ⟨first, 0⟩)
        (spectralRectangle left right height ordered positive) =
      Winding.Box.Basic.quadrupledBoxWinding (atParameter piece.entries ⟨second, 0⟩)
        (spectralRectangle left right height ordered positive) := by
  let parameterBox := Matrix.Hermitian.Path.parameterBox cell.lower cell.upper cell.ordered
  let spectralBox := spectralRectangle left right height ordered positive
  let reference := rectangleClearance ordered height positive leftPrepared leftClear leftPaid
    rightPrepared rightClear rightPaid cell.lower ⟨le_rfl, cell.ordered⟩
  let margin := reference.bound
  let variation := characteristicVariation piece parameterBox spectralBox
  let denominator := 2 * (1 + variation)
  let radius := margin / denominator
  have variationNonnegative : 0 ≤ variation := characteristicVariation_nonneg piece parameterBox spectralBox
  have twoPos : (0 : Rational) < 2 :=
    (add_pos_of_pos_of_nonneg_direct zero_lt_one zero_le_one).trans_eq (by ring1)
  have denominatorPositive : 0 < denominator := mul_pos_direct twoPos
    (add_pos_of_pos_of_nonneg_direct zero_lt_one variationNonnegative)
  have radiusPositive : 0 < radius := Rat.Fraction.Order.Field.div_pos_direct reference.positive denominatorPositive
  have variationSmall : variation < denominator := by
    apply lt_of_sub_pos_direct
    have positiveSum : 0 < 2 + variation := add_pos_of_pos_of_nonneg_direct twoPos variationNonnegative
    have identity : denominator - variation = 2 + variation := by dsimp [denominator]; ring1
    rw [identity]
    exact positiveSum
  let interval : Rat.Interval.Bounds := ⟨cell.lower, cell.upper, cell.ordered⟩
  apply interval.eq_of_uniform_local
    (fun t => Winding.Box.Basic.quadrupledBoxWinding
      (atParameter piece.entries ⟨t, 0⟩) spectralBox) radiusPositive ?_ firstInside secondInside
  intro x y xInside yInside small
  have xBox : parameterBox.Contains (⟨x, 0⟩ : Canonical) := ⟨xInside.1, xInside.2, le_rfl, le_rfl⟩
  have yBox : parameterBox.Contains (⟨y, 0⟩ : Canonical) := ⟨yInside.1, yInside.2, le_rfl, le_rfl⟩
  let current := rectangleClearance ordered height positive leftPrepared leftClear leftPaid
    rightPrepared rightClear rightPaid y yInside
  have marginEq : current.bound = margin := rfl
  have distance : Gaussian.Norm.Basic.normSq ((⟨x, 0⟩ : Canonical) - ⟨y, 0⟩) = (x - y) ^ 2 := by
    rw [Gaussian.Norm.Basic.normSq_eq_canonical]
    simp only [Gaussian.Basic.Canonical.normSq, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
    ring1
  have payment : Gaussian.Norm.Basic.normSq ((⟨x, 0⟩ : Canonical) - ⟨y, 0⟩) * variation < current.bound := by
    rw [distance, marginEq]
    calc
      _ ≤ radius * variation := mul_le_mul_of_nonneg_right_direct small variationNonnegative
      _ < radius * denominator := mul_lt_mul_of_pos_left_direct radiusPositive variationSmall
      _ = margin := Rat.Fraction.Field.div_mul_cancel_of_ne margin denominator denominatorPositive.ne'
  exact characteristicWinding_eq_of_close piece parameterBox spectralBox proper xBox yBox current payment

end Purelib.LinearAlgebra.SpectralFlow.Clusters
