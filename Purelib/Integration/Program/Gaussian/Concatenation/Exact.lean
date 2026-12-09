module

public import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Integration.Polynomial.Gaussian.Path.Allowance
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.Gaussian.Norm.Sum.Bounds
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Coherent concatenation of exactly integrated Gaussian path models -/

namespace Purelib.Integration.Program.Gaussian.Basic.RefinementProgram

open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum coordinateSum_map_nonnegative)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius_nonneg)
open Purelib.Data.Gaussian.Norm.Basic (normSq_eq_canonical)
open Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum gaussianSum_map_flatMap normSq_gaussianSum_le)
open Purelib.Data.Gaussian.Norm.Sum.Bounds (normSq_gaussianSum_map_sub_quarter_le_sum normSum_map_le)
open Purelib.Data.List.Map (map_congr_left length_map)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (mul_nonneg_direct mul_le_mul_of_nonneg_left_direct)
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)

/-- Read the actual ordered stage model of the original path program list. -/
private def concatenatedModel (programs : List RefinementProgram) (stage : Nat) : PathModel :=
  ⟨programs.flatMap (fun program => (program.model stage).cells)⟩

/-- Every displayed block's integral sample is counted at its exact ordered occurrence. -/
private theorem concatenatedModel_sample (programs : List RefinementProgram) (stage : Nat) :
    (concatenatedModel programs stage).integralSample =
      gaussianSum (programs.map (fun program => (program.model stage).integralSample)) := by
  rw [PathModel.integralSample_eq_gaussianSum]
  change gaussianSum ((programs.flatMap (fun program => (program.model stage).cells)).map
    CellModel.integralSample) = _
  rw [gaussianSum_map_flatMap]
  exact congrArg gaussianSum (map_congr_left fun program _ =>
    (PathModel.integralSample_eq_gaussianSum (program.model stage)).symm)

/-- A zero aggregate allowance is zero before multiplying by the model's original cell count. -/
private theorem totalWeightedAllowance_zero (model : PathModel) (exactModel : model.aggregateAllowance = 0) :
    model.totalWeightedAllowance = 0 := by
  cases cells : model.cells with
  | nil =>
      rw [PathModel.totalWeightedAllowance_eq_foldr, cells]
      rfl
  | cons head remaining =>
      have positive : 0 < (model.cells.length : Rational) := by
        rw [cells]
        exact Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_succ _)
      have multiplied : (model.cells.length : Rational) * model.totalWeightedAllowance =
          (model.cells.length : Rational) * 0 :=
        exactModel.trans (mul_zero _).symm
      have swapped : model.totalWeightedAllowance * (model.cells.length : Rational) =
          0 * (model.cells.length : Rational) :=
        (mul_comm _ _).trans (multiplied.trans (mul_comm _ _))
      exact le_antisymm
        (Fraction.Order.Arithmetic.le_of_mul_le_mul_right_direct swapped.le positive)
        (Fraction.Order.Arithmetic.le_of_mul_le_mul_right_direct swapped.ge positive)

/-- The ordered combined model is exact when each displayed cell block is integrated exactly. -/
private theorem concatenatedModel_allowance (programs : List RefinementProgram) (stage : Nat)
    (exactModels : ∀ program ∈ programs, (program.model stage).aggregateAllowance = 0) :
    (concatenatedModel programs stage).aggregateAllowance = 0 := by
  have total : (concatenatedModel programs stage).totalWeightedAllowance = 0 := by
    induction programs with
    | nil => rfl
    | cons head tail ih =>
      change (PathModel.mk ((head.model stage).cells ++
        (concatenatedModel tail stage).cells)).totalWeightedAllowance = 0
      rw [PathModel.totalWeightedAllowance_append]
      have headZero : (PathModel.mk (head.model stage).cells).totalWeightedAllowance = 0 :=
        totalWeightedAllowance_zero (head.model stage) (exactModels head (List.Mem.head tail))
      exact (congrArg₂ (· + ·) headZero (ih fun p member => exactModels p (List.Mem.tail head member))).trans
        (zero_add 0)
  unfold PathModel.aggregateAllowance
  rw [total, mul_zero]

/-- Concatenate the exact original path blocks with a single finite occurrence-count rate.

Every original stage retains the same ordered cell lists, with repetitions.
Each block's own sample movement and center bound pay the combined path.
The model allowance follows from the component models' exact integration.
-/
public def concatenateExact (programs : List RefinementProgram)
    (exactModels : ∀ program ∈ programs, ∀ stage, (program.model stage).aggregateAllowance = 0) :
    RefinementProgram := by
  let count : Rational := programs.length
  have countNonnegative : 0 ≤ count :=
    Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)
  let errorScale := count * coordinateSum (programs.map RefinementProgram.errorScale)
  let centerBound := count * coordinateSum (programs.map RefinementProgram.centerBound)
  have errorNonnegative : 0 ≤ errorScale :=
    mul_nonneg_direct countNonnegative
      (coordinateSum_map_nonnegative _ _ (fun program _ => program.errorScale_nonneg))
  have centerNonnegative : 0 ≤ centerBound :=
    mul_nonneg_direct countNonnegative
      (coordinateSum_map_nonnegative _ _ (fun program _ => program.centerBound_nonneg))
  refine ⟨concatenatedModel programs, errorScale, errorNonnegative, ?_, ?_, centerBound, centerNonnegative, ?_⟩
  · intro stage
    rw [concatenatedModel_allowance programs stage (fun program member => exactModels program member stage)]
    exact quarterRadius_nonneg errorNonnegative _
  · intro earlier later ordered
    rw [concatenatedModel_sample, concatenatedModel_sample, ← normSq_eq_canonical]
    exact normSq_gaussianSum_map_sub_quarter_le_sum programs
      (fun program => (program.model later).integralSample)
      (fun program => (program.model earlier).integralSample)
      RefinementProgram.errorScale earlier (fun program _ =>
        (normSq_eq_canonical _).trans_le (program.later_close ordered))
  · intro stage
    rw [concatenatedModel_sample, ← normSq_eq_canonical]
    have estimate := normSq_gaussianSum_le (programs.map (fun program => (program.model stage).integralSample))
    rw [length_map, ← normSq_eq_canonical] at estimate
    exact estimate.trans (mul_le_mul_of_nonneg_left_direct
      (normSum_map_le programs (fun program => (program.model stage).integralSample)
        RefinementProgram.centerBound (fun program _ =>
          (normSq_eq_canonical _).trans_le (program.sample_bounded stage))) countNonnegative)

/-- At every stage, concatenation reads the literal ordered cell lists of the supplied original block programs. -/
public theorem concatenateExact_cells (programs : List RefinementProgram)
    (exactModels : ∀ program ∈ programs, ∀ stage, (program.model stage).aggregateAllowance = 0)
    (stage : Nat) :
    ((concatenateExact programs exactModels).model stage).cells =
      programs.flatMap (fun program => (program.model stage).cells) := by
  unfold concatenateExact concatenatedModel
  rfl

/-- The complete source program retains the sum of the actual component model samples. -/
public theorem concatenateExact_sample (programs : List RefinementProgram)
    (exactModels : ∀ program ∈ programs, ∀ stage, (program.model stage).aggregateAllowance = 0)
    (stage : Nat) :
    ((concatenateExact programs exactModels).model stage).integralSample =
      gaussianSum (programs.map (fun program => (program.model stage).integralSample)) :=
  concatenatedModel_sample programs stage

end Purelib.Integration.Program.Gaussian.Basic.RefinementProgram
