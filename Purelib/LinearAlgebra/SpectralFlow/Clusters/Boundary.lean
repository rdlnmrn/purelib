module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Variation
public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Spectrum
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! Computed uniform spectral-boundary guards on original matrix pieces. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data
open Gaussian.Basic (Canonical)
open Rat.Fraction (Rational)
open Rat.Fraction.Order.Arithmetic
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic

set_option genInjectivity false in
/-- A closed parameter cell retaining its original piece and domain bounds. -/
structure ParameterCell {n : Nat} (piece : RawPiece n) where
  /-- The left cell endpoint. -/
  lower : Rational
  /-- The right cell endpoint. -/
  upper : Rational
  /-- The cell is ordered. -/
  ordered : lower ≤ upper
  /-- The cell begins within its original piece. -/
  lower_in_piece : piece.start ≤ lower
  /-- The cell ends within its original piece. -/
  upper_in_piece : upper ≤ piece.stop

constructive_injectivity ParameterCell

/-- The computed total matrix-variation payment for the original cell. -/
@[expose] def ParameterCell.variation {n : Nat} {piece : RawPiece n} (cell : ParameterCell piece) : Rational :=
  piece.variationSlope (parameterBox cell.lower cell.upper cell.ordered) * (cell.upper - cell.lower) ^ 2

set_option genInjectivity false in
/-- The boundary test retains its actual computed inverse or unresolved reason. -/
inductive BoundaryOutcome {n : Nat} {matrix : SquareMatrix Canonical n} {hermitian : IsHermitian matrix}
    (prepared : EndpointPreparation matrix hermitian) (variation : Rational) where
  /-- The anchor boundary matrix is singular at this retained diagonal coordinate. -/
  | singular (index : Fin n) (zero : prepared.diagonalization.diagonal index index = 0)
      (observed : prepared.outcome = .singular index zero)
  /-- The computed cell variation does not pay the anchor inverse's gap. -/
  | unresolved (clear : EndpointClear prepared.diagonalization)
      (observed : prepared.outcome = .clear clear)
      (unpaid : ¬ 4 * ((n : Rational) * variation) ≤ clear.inverse.actionGap)
  /-- The computed cell variation pays the same retained anchor inverse's gap. -/
  | clear (clear : EndpointClear prepared.diagonalization)
      (observed : prepared.outcome = .clear clear)
      (paid : 4 * ((n : Rational) * variation) ≤ clear.inverse.actionGap)

constructive_injectivity BoundaryOutcome

/-- Compute the boundary outcome from the anchor's existing inverse scan and cell variation. -/
@[expose] def prepareBoundaryOutcome {n : Nat} {matrix : SquareMatrix Canonical n}
    {hermitian : IsHermitian matrix} (prepared : EndpointPreparation matrix hermitian)
    (variation : Rational) : BoundaryOutcome prepared variation := by
  cases observed : prepared.outcome with
  | singular index zero => exact .singular index zero observed
  | clear clear =>
      if paid : 4 * ((n : Rational) * variation) ≤ clear.inverse.actionGap then
        exact .clear clear observed paid
      else
        exact .unresolved clear observed paid

set_option genInjectivity false in
/-- A boundary attempt caches the original spectrum, coefficient bound and boundary scan. -/
structure BoundaryPreparation {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (cell : ParameterCell piece) (boundary : Rational) where
  /-- The original characteristic spectrum at the left endpoint. -/
  spectrum : RationalSpectrum piece cell.lower
  /-- The original spectrum is computed at the displayed cell endpoint. -/
  spectrum_eq : spectrum = RationalSpectrum.prepare piece cell.lower
  /-- The coefficient-computed variation on the same cell. -/
  variation : Rational
  /-- The retained variation is the original coefficient computation. -/
  variation_eq : variation = cell.variation
  /-- The boundary matrix's computed Hermitian inverse-or-kernel scan. -/
  anchor : EndpointPreparation (shifted (piece.eval cell.lower) (⟨boundary, 0⟩ : Canonical))
    (shifted_real_hermitian (piece.eval_hermitian hermitian cell.lower) boundary)
  /-- The scan is computed from the original anchor boundary matrix. -/
  anchor_eq : anchor = prepareEndpoint _ _
  /-- The actual computed boundary outcome. -/
  outcome : BoundaryOutcome anchor variation
  /-- The outcome uses the retained scan and variation. -/
  outcome_eq : outcome = prepareBoundaryOutcome anchor variation

constructive_injectivity BoundaryPreparation

/-- Prepare the anchor spectrum, coefficient payment and boundary inverse scan once. -/
@[expose] def prepareBoundary {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (cell : ParameterCell piece) (boundary : Rational) : BoundaryPreparation piece hermitian cell boundary :=
  let spectrum := RationalSpectrum.prepare piece cell.lower
  let variation := cell.variation
  let anchor := prepareEndpoint (shifted (piece.eval cell.lower) (⟨boundary, 0⟩ : Canonical))
    (shifted_real_hermitian (piece.eval_hermitian hermitian cell.lower) boundary)
  ⟨spectrum, rfl, variation, rfl, anchor, rfl, prepareBoundaryOutcome anchor variation, rfl⟩

/-- The anchor shifted matrix is the candidate plus the original path's variation. -/
theorem anchor_eq_candidate_add_variation {n : Nat} (piece : RawPiece n)
    (cell : ParameterCell piece) (boundary value : Rational) :
    shifted (piece.eval cell.lower) (⟨boundary, 0⟩ : Canonical) =
      SquareMatrix.add (shifted (piece.eval value) (⟨boundary, 0⟩ : Canonical))
        (piece.variationMatrix cell.lower value) := by
  apply SquareMatrix.matrix_ext
  intro row column
  unfold shifted RawPiece.variationMatrix
  rw [SquareMatrix.add_apply, SquareMatrix.add_apply, SquareMatrix.add_apply,
    SquareMatrix.matrixOfFn_apply]
  ring1

/-- The cached coefficient payment bounds the actual matrix error throughout the cell. -/
theorem BoundaryPreparation.uniform_payment {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {cell : ParameterCell piece} {boundary : Rational}
    (prepared : BoundaryPreparation piece hermitian cell boundary)
    (clear : EndpointClear prepared.anchor.diagonalization)
    (paid : 4 * ((n : Rational) * prepared.variation) ≤ clear.inverse.actionGap)
    (value : Rational) (inside : cell.lower ≤ value ∧ value ≤ cell.upper) :
    4 * ((n : Rational) * Norm.matrix (piece.variationMatrix cell.lower value)) ≤ clear.inverse.actionGap := by
  have variation := piece.variationMatrix_le cell.lower cell.upper cell.ordered value inside
  have dimension : (0 : Rational) ≤ (n : Rational) :=
    Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le n)
  apply (mul_le_mul_of_nonneg_left_direct
    (mul_le_mul_of_nonneg_left_direct variation dimension) (by decide : (0 : Rational) ≤ 4)).trans
  rw [prepared.variation_eq] at paid
  exact paid

/-- The uniform squared-action gap retained by a clear anchor is positive. -/
theorem BoundaryPreparation.uniform_gap_pos {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {cell : ParameterCell piece} {boundary : Rational}
    (prepared : BoundaryPreparation piece hermitian cell boundary)
    (clear : EndpointClear prepared.anchor.diagonalization) : 0 < clear.inverse.actionGap / 4 :=
  Rat.Fraction.Order.Field.div_pos_direct clear.inverse.actionGap_pos (by decide +kernel)

/-- A paid boundary result gives a uniform positive action bound throughout the same cell. -/
theorem BoundaryPreparation.uniform_action {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {cell : ParameterCell piece} {boundary : Rational}
    (prepared : BoundaryPreparation piece hermitian cell boundary)
    (clear : EndpointClear prepared.anchor.diagonalization)
    (paid : 4 * ((n : Rational) * prepared.variation) ≤ clear.inverse.actionGap)
    (value : Rational) (inside : cell.lower ≤ value ∧ value ≤ cell.upper)
    (vector : Data.Vector Canonical n) :
    (clear.inverse.actionGap / 4) * Norm.vector vector ≤
      Norm.vector (SquareMatrix.Multiplication.matrixVector
        (shifted (piece.eval value) (⟨boundary, 0⟩ : Canonical)) vector) := by
  exact clear.inverse.perturbation_action_lower _ _
    (anchor_eq_candidate_add_variation piece cell boundary value)
    (prepared.uniform_payment clear paid value inside) vector

/-- Build an inverse for the actual boundary matrix at every point of a paid cell. -/
@[expose] def BoundaryPreparation.uniform_inverse {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {cell : ParameterCell piece} {boundary : Rational}
    (prepared : BoundaryPreparation piece hermitian cell boundary)
    (clear : EndpointClear prepared.anchor.diagonalization)
    (paid : 4 * ((n : Rational) * prepared.variation) ≤ clear.inverse.actionGap)
    (value : Rational) (inside : cell.lower ≤ value ∧ value ≤ cell.upper) :
    ClearInverse (Diagonalization.build (shifted (piece.eval value) (⟨boundary, 0⟩ : Canonical))
      (shifted_real_hermitian (piece.eval_hermitian hermitian value) boundary)) :=
  clear.inverse.perturbationInverse _ _
    (shifted_real_hermitian (piece.eval_hermitian hermitian value) boundary)
    (anchor_eq_candidate_add_variation piece cell boundary value)
    (prepared.uniform_payment clear paid value inside)

end Purelib.LinearAlgebra.SpectralFlow.Clusters
