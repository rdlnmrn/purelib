module

import Purelib.Integration.Program.Gaussian.Admission.Stationary
import Purelib.Polynomial.Ascending.Gaussian.Basic

/-! Ordinary-import consumers of zero-source admission retain empty and repeated cells. -/

namespace TestPurelib.Integration.GaussianStationaryAdmission

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic
open Purelib.Integration.Polynomial.Gaussian.Path.Basic
open Purelib.Integration.Program.Gaussian.Basic
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Data.Rat.Geometric.QuarterRadius

/-- The original stationary cell has zero displacement. -/
private def cell : CellModel := CellModel.exact 0 0 (Basic.constant 1)

/-- The original singleton source supplies the retained movement and center bounds. -/
private def source : RefinementProgram := RefinementProgram.exactPolynomial 0 0 (Basic.constant 1)

/-- The constant original cell list has zero sample. -/
private theorem samples_zero (cells : List CellModel) (same : ∀ c ∈ cells, c = cell) :
    (PathModel.mk cells).integralSample = 0 := by
  induction cells with
  | nil => rfl
  | cons head tail ih =>
      rewrite [PathModel.integralSample_cons head tail]
      have headZero : head.integralSample = 0 := by
        rewrite [same head (List.Mem.head tail)]
        exact cell.integralSample_eq_zero_of_start_eq_finish rfl
      rewrite [headZero, ih (fun c member => same c (List.Mem.tail head member)), Data.Gaussian.Basic.zero_add]
      rfl

/-- Every retained stationary cell has zero weighted allowance. -/
private theorem allowances_zero (cells : List CellModel) (same : ∀ c ∈ cells, c = cell) :
    (PathModel.mk cells).aggregateAllowance = 0 := by
  have total : (PathModel.mk cells).totalWeightedAllowance = 0 := by
    induction cells with
    | nil => rfl
    | cons head tail ih =>
        rewrite [PathModel.totalWeightedAllowance_cons]
        rewrite [same head (List.Mem.head tail), ih (fun c member => same c (List.Mem.tail head member))]
        rfl
  change (cells.length : Rational) * (PathModel.mk cells).totalWeightedAllowance = 0
  rewrite [total, Data.Rat.Fraction.Field.mul_zero_direct]
  rfl

/-- Reuse the singleton source with the actual supplied stationary list at every stage. -/
private def program (cells : List CellModel) (same : ∀ c ∈ cells, c = cell) : RefinementProgram :=
  source.withModels (fun _ => ⟨cells⟩) (by
    intro stage
    rewrite [samples_zero cells same]
    change 0 = (PathModel.mk [cell]).integralSample
    exact (samples_zero [cell] (by intro c member; cases member with | head => rfl | tail _ m => cases m)).symm)
    (by
      intro stage
      rewrite [allowances_zero cells same]
      change 0 ≤ quarterRadius 0 stage
      rewrite [quarterRadius_eq_mul_pow, Data.Rat.Fraction.Field.zero_mul_direct]
      exact Data.Rat.Fraction.Order.Basic.le_refl 0)

/-- Each actual occurrence has zero displaced coefficient and pays its own allowance. -/
private theorem admitted (cells : List CellModel) (same : ∀ c ∈ cells, c = cell) :
    (program cells same).AdmitsZero := by
  intro stage c member parameter lower upper
  change c ∈ cells at member
  rewrite [same c member]
  change Canonical.normSq ((0 - 0) * Evaluation.eval (Basic.constant 1) ⟨parameter, 0⟩) ≤ _
  rewrite [Data.Gaussian.Basic.sub_self, Data.Gaussian.Basic.zero_mul, Canonical.normSq_zero]
  exact cell.weightedAllowance_nonneg

/-- The empty model is consumed through the same zero-source comparison. -/
theorem empty_sample (stage : Nat) :
    Canonical.normSq (((program [] (by intro c member; cases member)).model stage).integralSample) ≤
      quarterRadius (2 * (program [] (by intro c member; cases member)).errorScale) stage :=
  (admitted [] (by intro c member; cases member)).sample_le stage

/-- Two repeated original cells are retained and paid as separate occurrences. -/
theorem repeated_sample (stage : Nat) :
    Canonical.normSq (((program [cell, cell] (by intro c member; cases member with
      | head => rfl
      | tail _ member => cases member with
        | head => rfl
        | tail _ member => cases member)).model stage).integralSample) ≤
      2 * ((program [cell, cell] (by intro c member; cases member with
      | head => rfl
      | tail _ member => cases member with
        | head => rfl
        | tail _ member => cases member)).model stage).aggregateAllowance :=
  (admitted [cell, cell] (by intro c member; cases member with
    | head => rfl
    | tail _ member => cases member with
      | head => rfl
      | tail _ member => cases member)).aggregate_sample_le stage

/-- An empty original path supplies the actual output and geometric observation to zero comparison. -/
def empty_output_zero :
    Approximation.Gaussian.Equivalence.NamedEquivalent
      (program [] (by intro c member; cases member)).output.name
      (Approximation.Gaussian.Name.Coherent.CoherentNamed.Coherence.exact 0).name :=
  (admitted [] (by intro c member; cases member)).output_zero_ofObservations _ _ rfl rfl

/-- A repeated original cell list supplies the same original output to zero comparison. -/
def repeated_output_zero :
    let same : ∀ c ∈ [cell, cell], c = cell := by
      intro c member
      cases member with
      | head => rfl
      | tail _ member => cases member with
        | head => rfl
        | tail _ member => cases member
    Approximation.Gaussian.Equivalence.NamedEquivalent (program [cell, cell] same).output.name
      (Approximation.Gaussian.Name.Coherent.CoherentNamed.Coherence.exact 0).name := by
  dsimp only
  exact (admitted [cell, cell] _).output_zero_ofObservations _ _ rfl rfl

end TestPurelib.Integration.GaussianStationaryAdmission
