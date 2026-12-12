module

import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Cast.Order

public import Purelib.Integration.Program.Comparison
public import Purelib.Integration.Program.Gaussian.Scale
public import Purelib.Integration.Program.Gaussian.Exact
public import Purelib.Polynomial.Ascending.Gaussian.Evaluation
import Purelib.Integration.Polynomial.Gaussian.Cell.Bounds
import Purelib.Polynomial.Ascending.Gaussian.Integral
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Integration.Program.Gaussian.Arithmetic
import Purelib.Approximation.Matrix.Operational.Named

/-!
# Whole-cell admission of synchronized singleton sources

The original program and physical unit-parameter coefficient remain indices.
Each stage retains its actual singleton cell and pays a whole-cell residual
with that cell's weighted allowance. Finite polynomial primitives convert
these coefficient bounds into operational comparisons of the original outputs.
The class describes synchronized unit intervals, not arbitrary subdivisions
or a change of parameter between different source intervals.
-/

public section

namespace Purelib.Integration.Program.Gaussian.Basic.RefinementProgram

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Rational.Geometric
open Purelib.Approximation.Matrix.Operational.Named (geometricNamed ScaledInverseCertificate)

/-- The actual singleton source cells admit a physical coefficient throughout their same unit parameter interval.

The existential witness is the original model's retained cell, identified
by its exact ordered cell list. The residual uses its original displaced
polynomial and weighted allowance, rather than sampled endpoint readings.
-/
abbrev Admits (program : RefinementProgram) (coefficient : Rational → Canonical) : Prop :=
  ∀ stage, ∃ cell : CellModel, (program.model stage).cells = [cell] ∧
    ∀ parameter : Rational, 0 ≤ parameter → parameter ≤ 1 →
      Norm.Basic.normSq (cell.displacement * Evaluation.eval cell.polynomial ⟨parameter, 0⟩ -
        coefficient parameter) ≤ cell.weightedAllowance

namespace Admits

variable {source target correction : RefinementProgram} {first second third : Rational → Canonical}

/-- Adopt original singleton cells and their actual whole-cell admission without constructing another model. -/
theorem ofCells (program : RefinementProgram) (coefficient : Rational → Canonical)
    (singletons : ∀ stage, ∃ cell, (program.model stage).cells = [cell])
    (admitted : ∀ stage parameter, 0 ≤ parameter → parameter ≤ 1 →
      ∀ cell, cell ∈ (program.model stage).cells →
        Norm.Basic.normSq (cell.displacement * Evaluation.eval cell.polynomial ⟨parameter, 0⟩ -
          coefficient parameter) ≤ cell.weightedAllowance) :
    program.Admits coefficient := by
  intro stage
  obtain ⟨cell, same⟩ := singletons stage
  refine ⟨cell, same, ?_⟩
  intro parameter lower upper
  exact admitted stage parameter lower upper cell (same ▸ List.Mem.head [])

/-- An original exact polynomial segment admits its genuine displaced coefficient throughout the whole unit cell.

The same exact singleton model is reused at every stage. Its actual residual
and retained allowance both vanish, independently of endpoint samples.
-/
theorem exactPolynomial (start finish : Canonical) (polynomial : CoefficientPolynomial) :
    (RefinementProgram.exactPolynomial start finish polynomial).Admits (fun parameter =>
      (finish - start) * Evaluation.eval polynomial ⟨parameter, 0⟩) := by
  intro stage
  refine ⟨CellModel.exact start finish polynomial, rfl, ?_⟩
  intro parameter _ _
  change Norm.Basic.normSq (((finish - start) * Evaluation.eval polynomial ⟨parameter, 0⟩) -
    ((finish - start) * Evaluation.eval polynomial ⟨parameter, 0⟩)) ≤ _ * 0
  rewrite [Data.Gaussian.Basic.sub_self, Norm.Basic.normSq_zero, Fraction.Field.mul_zero_direct]
  exact Fraction.Order.Basic.le_refl 0

/-- Adopt a supplied exact unit-cell constant program with its original retained polynomial and program equations.

Both construction equations are erased. The original polynomial's exact
whole-cell law admits its constant coefficient without building another
source, stage or model cache.
-/
theorem ofExactConstant (program : RefinementProgram) (polynomial : CoefficientPolynomial) (value : Canonical)
    (polynomialOriginal : polynomial = Basic.constant value)
    (programOriginal : program = RefinementProgram.exactPolynomial 0 1 polynomial) :
    program.Admits (fun _ => value) := by
  cases programOriginal
  have admitted := exactPolynomial 0 1 polynomial
  intro stage
  obtain ⟨cell, original, paid⟩ := admitted stage
  refine ⟨cell, original, ?_⟩
  intro parameter lower upper
  have bound := paid parameter lower upper
  change Norm.Basic.normSq (cell.displacement * Evaluation.eval cell.polynomial ⟨parameter, 0⟩ -
    ((1 : Canonical) - 0) * Evaluation.eval polynomial ⟨parameter, 0⟩) ≤ cell.weightedAllowance at bound
  rewrite [polynomialOriginal, Evaluation.eval_constant, Data.Gaussian.Basic.sub_zero,
    Data.Gaussian.Basic.one_mul] at bound
  exact bound

/-- Pointwise physical coefficient readback transports the same original singleton admission. -/
theorem congr (admitted : source.Admits first)
    (same : ∀ parameter, 0 ≤ parameter → parameter ≤ 1 → first parameter = second parameter) :
    source.Admits second := by
  intro stage
  obtain ⟨cell, original, paid⟩ := admitted stage
  refine ⟨cell, original, ?_⟩
  intro parameter lower upper
  rewrite [← same parameter lower upper]
  exact paid parameter lower upper

/-- Actual integrand scaling preserves singleton admission with its same scaled observations and payments. -/
theorem scale (admitted : source.Admits first) (factor : Canonical) :
    (source.scale factor).Admits (fun parameter => factor * first parameter) := by
  intro stage
  obtain ⟨cell, original, paid⟩ := admitted stage
  refine ⟨cell.scale factor, ?_, ?_⟩
  · change ((source.model stage).cells.map (fun cell => cell.scale factor)) = _
    rewrite [original]
    rfl
  · intro parameter lower upper
    have originalBound := paid parameter lower upper
    rewrite [Norm.Basic.normSq_eq_canonical] at originalBound
    have estimate := cell.scale_weighted_error factor (⟨parameter, 0⟩ : Canonical)
      (first parameter) originalBound
    rewrite [Norm.Basic.normSq_eq_canonical]
    exact estimate

/-- A genuine whole-cell polynomial residual bounds its sample against the same original admitted source.

The supplied cell remains a finite polynomial observation with its own
endpoints and allowance. Its actual uniform squared residual and the
independently retained source-stage payment bound the two original samples
by finite polynomial FTC; no physical integral equality is assumed.
-/
theorem polynomial_error_sample_le (admitted : source.Admits first) (cell : CellModel)
    (bound : Rational) (stage : Nat)
    (residual : ∀ parameter : Rational, 0 ≤ parameter → parameter ≤ 1 →
      Norm.Basic.normSq (cell.displacement * Evaluation.eval cell.polynomial ⟨parameter, 0⟩ -
        first parameter) ≤ bound) :
    Norm.Basic.normSq (cell.integralSample - (source.model stage).integralSample) ≤
      4 * (bound + quarterRadius source.errorScale stage) := by
  obtain ⟨original, same, paid⟩ := admitted stage
  have allowance : original.weightedAllowance ≤ quarterRadius source.errorScale stage := by
    have retained := source.modelAllowance_le stage
    change (PathModel.mk (source.model stage).cells).aggregateAllowance ≤ _ at retained
    rewrite [same, PathModel.singleton_aggregateAllowance] at retained
    exact retained
  have estimate := cell.integralSample_signed_normSq_le original 1 (by decide)
    (2 * (bound + quarterRadius source.errorScale stage)) (by
      intro parameter lower upper
      rewrite [Data.Gaussian.Basic.one_mul]
      exact (Norm.Bounds.normSq_sub_le_via _ (first parameter) _).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.add_le_add_direct (residual parameter lower upper)
            ((Norm.Bounds.normSq_sub_symm _ _).trans_le
              ((paid parameter lower upper).trans allowance))) (by decide)))
  have sample : (source.model stage).integralSample = original.integralSample := by
    change (PathModel.mk (source.model stage).cells).integralSample = _
    rewrite [same, PathModel.singleton_integralSample]
    rfl
  rewrite [Data.Gaussian.Basic.one_mul, ← sample] at estimate
  exact estimate.trans_eq (by ring1)

/-- A genuine whole-cell residual pays the actual polynomial sample against the retained admitted source sample.

The supplied polynomial cell and the admitted program keep their original
endpoints, coefficient tables and allowances. Finite coefficient FTC bounds
their actual integral samples; no output or integral equality is assumed.
-/
theorem polynomial_sample_le (admitted : source.Admits first) (cell : CellModel)
    (scale : Rational) (stage : Nat)
    (residual : ∀ parameter : Rational, 0 ≤ parameter → parameter ≤ 1 →
      Norm.Basic.normSq (cell.displacement * Evaluation.eval cell.polynomial ⟨parameter, 0⟩ -
        first parameter) ≤ quarterRadius scale stage) :
    Norm.Basic.normSq (cell.integralSample - (source.model stage).integralSample) ≤
      quarterRadius (4 * (scale + source.errorScale)) stage := by
  exact (admitted.polynomial_error_sample_le cell (quarterRadius scale stage) stage residual).trans_eq
    (by rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]; ring1)

/-- Two original singleton programs admitting the same actual coefficient have a paid finite sample discrepancy.

Each program keeps its own cell, displaced polynomial and allowance. The
actual whole-cell residuals bound their polynomial difference, and the
original finite primitive comparison bounds those same integral samples.
-/
theorem difference_sample_le (sourceAdmitted : source.Admits first) (targetAdmitted : target.Admits first)
    (stage : Nat) :
    Norm.Basic.normSq ((source.model stage).integralSample - (target.model stage).integralSample) ≤
      quarterRadius (4 * (source.errorScale + target.errorScale)) stage := by
  obtain ⟨sourceCell, sourceOriginal, sourcePaid⟩ := sourceAdmitted stage
  obtain ⟨targetCell, targetOriginal, targetPaid⟩ := targetAdmitted stage
  have allowance (program : RefinementProgram) (cell : CellModel)
      (same : (program.model stage).cells = [cell]) :
      cell.weightedAllowance ≤ quarterRadius program.errorScale stage := by
    have paid := program.modelAllowance_le stage
    change ((PathModel.mk (program.model stage).cells).aggregateAllowance) ≤ _ at paid
    rewrite [same, PathModel.singleton_aggregateAllowance] at paid
    exact paid
  have uniform := sourceCell.integralSample_signed_normSq_le targetCell 1 (by decide)
    (2 * (quarterRadius source.errorScale stage + quarterRadius target.errorScale stage)) (by
      intro parameter lower upper
      rewrite [Data.Gaussian.Basic.one_mul]
      have sourceBound := (sourcePaid parameter lower upper).trans (allowance source sourceCell sourceOriginal)
      have targetBound := (Norm.Bounds.normSq_sub_symm _ _).trans_le
        ((targetPaid parameter lower upper).trans (allowance target targetCell targetOriginal))
      exact (Norm.Bounds.normSq_sub_le_via _ (first parameter) _).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.add_le_add_direct sourceBound targetBound) (by decide : (0 : Rational) ≤ 2)))
  have samples (program : RefinementProgram) (cell : CellModel)
      (same : (program.model stage).cells = [cell]) :
      (program.model stage).integralSample = cell.integralSample := by
    change (PathModel.mk (program.model stage).cells).integralSample = _
    rewrite [same]
    exact PathModel.singleton_integralSample cell
  rewrite [Data.Gaussian.Basic.one_mul] at uniform
  rewrite [samples source sourceCell sourceOriginal, samples target targetCell targetOriginal]
  calc
    _ ≤ _ := uniform
    _ = _ := by
      rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
      ring1

/-- Two actual admitted coefficients with a uniform squared discrepancy pay the same original finite source samples.

The original displaced cells and allowances remain unchanged. Two triangle
bounds combine their genuine admission errors with the supplied pointwise
coefficient discrepancy; finite polynomial FTC bounds their actual samples.
No output or integral comparison is a premise.
-/
theorem coefficient_sample_le (sourceAdmitted : source.Admits first) (targetAdmitted : target.Admits second)
    (bound : Rational)
    (coefficients : ∀ parameter, 0 ≤ parameter → parameter ≤ 1 →
      Norm.Basic.normSq (first parameter - second parameter) ≤ bound) (stage : Nat) :
    Norm.Basic.normSq ((source.model stage).integralSample - (target.model stage).integralSample) ≤
      4 * (quarterRadius source.errorScale stage + 2 * (bound + quarterRadius target.errorScale stage)) := by
  obtain ⟨sourceCell, sourceOriginal, sourcePaid⟩ := sourceAdmitted stage
  obtain ⟨targetCell, targetOriginal, targetPaid⟩ := targetAdmitted stage
  have allowance (program : RefinementProgram) (cell : CellModel)
      (same : (program.model stage).cells = [cell]) :
      cell.weightedAllowance ≤ quarterRadius program.errorScale stage := by
    have paid := program.modelAllowance_le stage
    change (PathModel.mk (program.model stage).cells).aggregateAllowance ≤ _ at paid
    rewrite [same, PathModel.singleton_aggregateAllowance] at paid
    exact paid
  have uniform := sourceCell.integralSample_signed_normSq_le targetCell 1 (by decide)
    (2 * (quarterRadius source.errorScale stage + 2 * (bound + quarterRadius target.errorScale stage))) (by
      intro parameter lower upper
      rewrite [Data.Gaussian.Basic.one_mul]
      have firstPaid := (sourcePaid parameter lower upper).trans (allowance source sourceCell sourceOriginal)
      have secondPaid := (Norm.Bounds.normSq_sub_symm _ _).trans_le
        ((targetPaid parameter lower upper).trans (allowance target targetCell targetOriginal))
      have middle := (Norm.Bounds.normSq_sub_le_via (first parameter) (second parameter) _).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.add_le_add_direct (coefficients parameter lower upper) secondPaid)
          (by decide : (0 : Rational) ≤ 2))
      exact (Norm.Bounds.normSq_sub_le_via _ (first parameter) _).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.add_le_add_direct firstPaid middle) (by decide : (0 : Rational) ≤ 2)))
  have samples (program : RefinementProgram) (cell : CellModel)
      (same : (program.model stage).cells = [cell]) :
      (program.model stage).integralSample = cell.integralSample := by
    change (PathModel.mk (program.model stage).cells).integralSample = _
    rewrite [same]
    exact PathModel.singleton_integralSample cell
  rewrite [Data.Gaussian.Basic.one_mul] at uniform
  rewrite [samples source sourceCell sourceOriginal, samples target targetCell targetOriginal]
  exact uniform.trans_eq (by ring1)

/-- Genuine whole-cell admission to the same coefficient gives operational equivalence of both original program outputs.

The actual finite sample discrepancy is paid by the sum of the original
program error scales. No equality of outputs or integral values is assumed.
-/
def output_equivalent (sourceAdmitted : source.Admits first) (targetAdmitted : target.Admits first) :
    Equivalence.NamedEquivalent source.output.name target.output.name :=
  Purelib.Integration.Program.Comparison.refinementProgram_output_equivalent_of_samples_close source target
    (4 * (source.errorScale + target.errorScale))
    (Arithmetic.mul_nonneg_direct (by decide)
      (Arithmetic.add_le_add_direct source.errorScale_nonneg target.errorScale_nonneg))
    (sourceAdmitted.difference_sample_le targetAdmitted)

/-- Three genuinely admitted coefficients satisfying pointwise addition give a paid original sample discrepancy.

Each program retains its own cell, displacement and allowance. The original
finite polynomial primitive comparison pays all three coefficient errors;
the original model-allowance laws provide the geometric stage bound.
-/
theorem add_sample_le (sourceAdmitted : source.Admits first) (targetAdmitted : target.Admits second)
    (correctionAdmitted : correction.Admits third)
    (coefficients : ∀ parameter, 0 ≤ parameter → parameter ≤ 1 →
      first parameter = second parameter + third parameter) (stage : Nat) :
    Norm.Basic.normSq ((source.model stage).integralSample -
      ((target.model stage).integralSample + (correction.model stage).integralSample)) ≤
      quarterRadius (4 * (source.errorScale + 2 * (target.errorScale + correction.errorScale))) stage := by
  obtain ⟨sourceCell, sourceOriginal, sourcePaid⟩ := sourceAdmitted stage
  obtain ⟨targetCell, targetOriginal, targetPaid⟩ := targetAdmitted stage
  obtain ⟨correctionCell, correctionOriginal, correctionPaid⟩ := correctionAdmitted stage
  have allowance (program : RefinementProgram) (cell : CellModel)
      (same : (program.model stage).cells = [cell]) :
      cell.weightedAllowance ≤ quarterRadius program.errorScale stage := by
    have paid := program.modelAllowance_le stage
    change ((PathModel.mk (program.model stage).cells).aggregateAllowance) ≤ _ at paid
    rewrite [same, PathModel.singleton_aggregateAllowance] at paid
    exact paid
  have uniform := sourceCell.integralSample_add_normSq_le targetCell correctionCell
    (2 * (quarterRadius source.errorScale stage +
      2 * (quarterRadius target.errorScale stage + quarterRadius correction.errorScale stage))) (by
      intro parameter lower upper
      have firstPaid := (sourcePaid parameter lower upper).trans (allowance source sourceCell sourceOriginal)
      have secondPaid := (targetPaid parameter lower upper).trans (allowance target targetCell targetOriginal)
      have thirdPaid := (correctionPaid parameter lower upper).trans
        (allowance correction correctionCell correctionOriginal)
      have estimate := Norm.Bounds.normSq_sub_le_weighted_sum
        (sourceCell.displacement * Evaluation.eval sourceCell.polynomial ⟨parameter, 0⟩)
        (first parameter)
        (second parameter + correctionCell.displacement * Evaluation.eval correctionCell.polynomial ⟨parameter, 0⟩)
        (targetCell.displacement * Evaluation.eval targetCell.polynomial ⟨parameter, 0⟩ +
          correctionCell.displacement * Evaluation.eval correctionCell.polynomial ⟨parameter, 0⟩)
        (quarterRadius source.errorScale stage) (quarterRadius correction.errorScale stage)
        (quarterRadius target.errorScale stage) firstPaid (by
          rewrite [coefficients parameter lower upper]
          have difference : second parameter + third parameter -
              (second parameter + correctionCell.displacement * Evaluation.eval correctionCell.polynomial
                ⟨parameter, 0⟩) =
              -(correctionCell.displacement * Evaluation.eval correctionCell.polynomial ⟨parameter, 0⟩ -
                third parameter) := by ring1
          rewrite [difference, Norm.Basic.normSq_neg]
          exact thirdPaid) (by
          have difference : second parameter + correctionCell.displacement *
              Evaluation.eval correctionCell.polynomial ⟨parameter, 0⟩ -
              (targetCell.displacement * Evaluation.eval targetCell.polynomial ⟨parameter, 0⟩ +
                correctionCell.displacement * Evaluation.eval correctionCell.polynomial ⟨parameter, 0⟩) =
              -(targetCell.displacement * Evaluation.eval targetCell.polynomial ⟨parameter, 0⟩ -
                second parameter) := by ring1
          rewrite [difference, Norm.Basic.normSq_neg]
          exact secondPaid)
      rewrite [show quarterRadius correction.errorScale stage + quarterRadius target.errorScale stage =
        quarterRadius target.errorScale stage + quarterRadius correction.errorScale stage from add_comm _ _]
        at estimate
      exact estimate)
  have samples (program : RefinementProgram) (cell : CellModel)
      (same : (program.model stage).cells = [cell]) :
      (program.model stage).integralSample = cell.integralSample := by
    change (PathModel.mk (program.model stage).cells).integralSample = _
    rewrite [same]
    exact PathModel.singleton_integralSample cell
  rewrite [samples source sourceCell sourceOriginal, samples target targetCell targetOriginal,
    samples correction correctionCell correctionOriginal]
  calc
    _ ≤ _ := uniform
    _ = _ := by rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow,
      quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]; ring1

/-- The actual admitted additive coefficient identity gives operational addition of the three original outputs.

This comparison consumes the supplied program caches and their existing
geometric views. It constructs no source stage or endpoint and assumes no
integral or output balance; the whole-cell coefficient errors derive it.
-/
def add_output_equivalent (sourceAdmitted : source.Admits first) (targetAdmitted : target.Admits second)
    (correctionAdmitted : correction.Admits third)
    (coefficients : ∀ parameter, 0 ≤ parameter → parameter ≤ 1 →
      first parameter = second parameter + third parameter) :
    Equivalence.NamedEquivalent source.output.name (CoherentNamed.add target.output correction.output).name := by
  have nonnegative : 0 ≤ 4 * (source.errorScale + 2 * (target.errorScale + correction.errorScale)) :=
    Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.add_le_add_direct source.errorScale_nonneg
      (Arithmetic.mul_nonneg_direct (by decide)
        (Arithmetic.add_le_add_direct target.errorScale_nonneg correction.errorScale_nonneg)))
  have comparison := Comparison.geometricNamed_equivalent_of_samples_close source.geometric
    (target.geometric.add correction.geometric) _ nonnegative
    (sourceAdmitted.add_sample_le targetAdmitted correctionAdmitted coefficients)
  exact (Comparison.output_equivalent_geometric source).trans
    (comparison.trans (Coherent.Comparison.coherentAdd_equivalent_geometricAdd
      target.output correction.output target.geometric correction.geometric
      (Comparison.output_equivalent_geometric target) (Comparison.output_equivalent_geometric correction)).symm)

/-- The actual admitted additive coefficient identity gives operational addition of the three original outputs.

All three supplied output observations and their original program
readbacks remain inputs. Their actual names provide choosing and readback;
the existing geometric views are derived without rerunning output factories.
It constructs no source stage or endpoint and assumes no
integral or output balance; the whole-cell coefficient errors derive it.
-/
def add_output_equivalent_ofOutputs (sourceAdmitted : source.Admits first) (targetAdmitted : target.Admits second)
    (correctionAdmitted : correction.Admits third)
    (coefficients : ∀ parameter, 0 ≤ parameter → parameter ≤ 1 →
      first parameter = second parameter + third parameter)
    (sourceOutput targetOutput correctionOutput : CoherentNamed)
    (source_eq : sourceOutput = source.output) (target_eq : targetOutput = target.output)
    (correction_eq : correctionOutput = correction.output) :
    Equivalence.NamedEquivalent sourceOutput.name (CoherentNamed.add targetOutput correctionOutput).name := by
  have nonnegative : 0 ≤ 4 * (source.errorScale + 2 * (target.errorScale + correction.errorScale)) :=
    Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.add_le_add_direct source.errorScale_nonneg
      (Arithmetic.mul_nonneg_direct (by decide)
        (Arithmetic.add_le_add_direct target.errorScale_nonneg correction.errorScale_nonneg)))
  have comparison := Comparison.geometricNamed_equivalent_of_samples_close source.geometric
    (target.geometric.add correction.geometric) _ nonnegative
    (sourceAdmitted.add_sample_le targetAdmitted correctionAdmitted coefficients)
  exact (Comparison.output_equivalent_geometric_ofOutput source sourceOutput source_eq).trans
    (comparison.trans (Coherent.Comparison.coherentAdd_equivalent_geometricAdd
      targetOutput correctionOutput target.geometric correction.geometric
      (Comparison.output_equivalent_geometric_ofOutput target targetOutput target_eq)
      (Comparison.output_equivalent_geometric_ofOutput correction correctionOutput correction_eq)).symm)

/-- Two actual signed source occurrences give the same admitted correction output by the derived coefficient relation.

The supplied opposite occurrence retains its own original program cache;
its erased equality adopts actual minus-one integrand scaling of the target.
This is signed source linearity on the same parameter interval, rather
than a claim that the geometric path has been reversed.
-/
def sewn_output_equivalent (sourceAdmitted : source.Admits first) (targetAdmitted : target.Admits second)
    (correctionAdmitted : correction.Admits third)
    (coefficients : ∀ parameter, 0 ≤ parameter → parameter ≤ 1 →
      first parameter = second parameter + third parameter)
    (opposite : RefinementProgram) (opposite_eq : opposite = target.scale (-1)) :
    Equivalence.NamedEquivalent (CoherentNamed.add source.output opposite.output).name correction.output.name := by
  have signed := targetAdmitted.scale (-1)
  rewrite [← opposite_eq] at signed
  exact (correctionAdmitted.add_output_equivalent sourceAdmitted signed (by
    intro parameter lower upper
    rewrite [coefficients parameter lower upper]
    ring1)).symm

/-- Genuine original admission proves that the supplied same-stage path model has its bounded first cell. -/
private theorem cellOfModel_bound (admitted : source.Admits first) (stage : Nat) (model : PathModel)
    (original : model = source.model stage) : 0 < model.cells.length := by
  obtain ⟨cell, singleton, _⟩ := admitted stage
  have same : model.cells = [cell] := (congrArg PathModel.cells original).trans singleton
  rewrite [same]
  exact Nat.zero_lt_succ 0

/-- Read the actual original singleton cell from a supplied retained stage model.

The original program, coefficient and stage remain indices. Genuine
admission supplies the bound for its exact first-cell occurrence; the
supplied model is read directly, without constructing a program stage or
selecting an existential witness into data.
-/
def cellOfModel (admitted : source.Admits first) (stage : Nat) (model : PathModel)
    (original : model = source.model stage) : CellModel :=
  model.cells[0]'(cellOfModel_bound admitted stage model original)

/-- The supplied model's actual singleton equation identifies the same original bounded cell read. -/
theorem cellOfModel_eq (admitted : source.Admits first) (stage : Nat) (model : PathModel)
    (original : model = source.model stage) (cell : CellModel) (singleton : model.cells = [cell]) :
    cellOfModel admitted stage model original = cell := by
  dsimp only [cellOfModel]
  exact getElem_congr singleton rfl (cellOfModel_bound admitted stage model original)

/-- The same actual retained path model is exactly the singleton containing its original bounded cell read. -/
theorem cellOfModel_original (admitted : source.Admits first) (stage : Nat) (model : PathModel)
    (original : model = source.model stage) : model.cells = [cellOfModel admitted stage model original] := by
  obtain ⟨cell, singleton, _⟩ := admitted stage
  have same : model.cells = [cell] := (congrArg PathModel.cells original).trans singleton
  exact same.trans (congrArg (fun actual : CellModel => [actual])
    (cellOfModel_eq admitted stage model original cell same).symm)

/-- Genuine admission pays the coefficient residual using that exact same original bounded cell and allowance. -/
theorem cellOfModel_paid (admitted : source.Admits first) (stage : Nat) (model : PathModel)
    (original : model = source.model stage) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Norm.Basic.normSq ((cellOfModel admitted stage model original).displacement *
      Evaluation.eval (cellOfModel admitted stage model original).polynomial ⟨time, 0⟩ - first time) ≤
        (cellOfModel admitted stage model original).weightedAllowance := by
  obtain ⟨cell, singleton, paid⟩ := admitted stage
  have same : model.cells = [cell] := (congrArg PathModel.cells original).trans singleton
  rewrite [cellOfModel_eq admitted stage model original cell same]
  exact paid time lower upper

/-- Original singleton admissions derive admission of their actual sum programme.

The supplied cell sequences retain both complete original stage equations.
The existing sum-model constructor adds their displaced polynomials and
pays both whole-cell residuals. No coefficient or output comparison is
assumed, and neither original programme is rebuilt.
-/
theorem add (sourceAdmitted : source.Admits first) (targetAdmitted : target.Admits second)
    (sourceCells targetCells : Nat → CellModel)
    (sourceOriginal : ∀ stage, (source.model stage).cells = [sourceCells stage])
    (targetOriginal : ∀ stage, (target.model stage).cells = [targetCells stage]) :
    (RefinementProgram.add source target
      (SumModels.ofCells source target sourceCells targetCells sourceOriginal targetOriginal)).Admits
        (fun time => first time + second time) := by
  intro stage
  refine ⟨CellModel.add (sourceCells stage) (targetCells stage), ?_, ?_⟩
  · change ((SumModels.ofCells source target sourceCells targetCells sourceOriginal targetOriginal).model
      stage).cells = _
    rewrite [SumModels.ofCells_model]
    rfl
  · intro time lower upper
    have firstPaid := sourceAdmitted.cellOfModel_paid stage (source.model stage) rfl time lower upper
    have lastPaid := targetAdmitted.cellOfModel_paid stage (target.model stage) rfl time lower upper
    rewrite [sourceAdmitted.cellOfModel_eq stage (source.model stage) rfl (sourceCells stage)
      (sourceOriginal stage)] at firstPaid
    rewrite [targetAdmitted.cellOfModel_eq stage (target.model stage) rfl (targetCells stage)
      (targetOriginal stage)] at lastPaid
    have difference (a b x y : Canonical) : a + b - (x + y) = (a - x) + (b - y) := by ring1
    rewrite [CellModel.add_coefficient, difference, CellModel.add_weightedAllowance]
    exact (Norm.Bounds.normSq_add_le_two _ _).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct firstPaid lastPaid) (by decide : (0 : Rational) ≤ 2))

/-- Genuine constant-coefficient admission pays every original finite sample against that exact coefficient.

The reference is the original exact constant polynomial cell. Its actual
finite primitive gives the constant sample; whole-cell admission pays the
comparison without executing a source model or assuming an integral value.
-/
theorem constant_sample_le (value : Canonical) (admitted : source.Admits (fun _ => value)) (stage : Nat) :
    Norm.Basic.normSq ((source.model stage).integralSample - value) ≤
      quarterRadius (4 * source.errorScale) stage := by
  let cell := CellModel.exact 0 1 (Basic.constant value)
  have paid := admitted.polynomial_sample_le cell 0 stage (by
    intro parameter _ _
    change Norm.Basic.normSq ((1 - 0) * Evaluation.eval (Basic.constant value) ⟨parameter, 0⟩ - value) ≤ _
    rewrite [Evaluation.eval_constant, Data.Gaussian.Basic.sub_zero,
      Data.Gaussian.Basic.one_mul, Data.Gaussian.Basic.sub_self, Norm.Basic.normSq_zero,
      quarterRadius_eq_mul_pow, Fraction.Field.zero_mul_direct]
    exact Fraction.Order.Basic.le_refl 0)
  have sample : cell.integralSample = value := by
    rewrite [CellModel.exact_integralSample, Integral.definiteIntegral_constant]
    rewrite [Data.Gaussian.Basic.sub_zero, Data.Gaussian.Basic.one_mul, Data.Gaussian.Basic.mul_one]
    rfl
  rewrite [sample, Fraction.Field.zero_add] at paid
  exact (Norm.Bounds.normSq_sub_symm _ _).trans_le paid

/-- Constant-coefficient admission identifies a supplied original output with the exact constant name.

The same retained observation supplies choosing, payment and readback. The
comparison follows from genuine finite polynomial FTC and the original
source allowance; no output factory or desired output equality is input.
-/
def output_equivalent_exact_ofOutput (value : Canonical) (admitted : source.Admits (fun _ => value))
    (output : CoherentNamed) (original : output = source.output) :
    Equivalence.NamedEquivalent output.name (CoherentNamed.Coherence.exact value).name :=
  (Comparison.output_equivalent_geometric_ofOutput source output original).trans
    ((Comparison.geometricNamed_equivalent_of_samples_close source.geometric
      (Geometric.GeometricApproximation.exact value) (4 * source.errorScale)
      (Arithmetic.mul_nonneg_direct (by decide) source.errorScale_nonneg)
      (admitted.constant_sample_le value)).trans
        (Coherent.Comparison.geometricExact_equivalent_exact value))

/-- Genuine coefficient admission compares supplied original output factors through the same finite sample bound.

The original scale value and its defining equation remain operands. Both
completed head-to-geometric controllers are consumed directly; only the
between-geometric comparison is constructed from actual singleton models.
No source, observation, output or geometric preparation runs here.
-/
private def outputs_equivalent (sourceAdmitted : source.Admits first)
    (targetAdmitted : target.Admits first) (sourceOutput targetOutput : CoherentNamed)
    (sourceGeometric targetGeometric : Geometric.GeometricApproximation)
    (sourceGeometricOriginal : sourceGeometric = source.geometric)
    (targetGeometricOriginal : targetGeometric = target.geometric)
    (scale : Rational) (scaleOriginal : scale = 4 * (source.errorScale + target.errorScale))
    (nonnegative : 0 ≤ scale)
    (before : Equivalence.NamedEquivalent sourceOutput.name (geometricNamed sourceGeometric).name)
    (after : Equivalence.NamedEquivalent targetOutput.name (geometricNamed targetGeometric).name) :
    Equivalence.NamedEquivalent sourceOutput.name targetOutput.name := by
  let middle := Comparison.geometricNamed_equivalent_of_samples_close sourceGeometric targetGeometric
    scale nonnegative (by
      intro stage
      rewrite [sourceGeometricOriginal, targetGeometricOriginal, scaleOriginal,
        RefinementProgram.geometric_sample, RefinementProgram.geometric_sample]
      exact sourceAdmitted.difference_sample_le targetAdmitted stage)
  exact before.trans (middle.trans after.symm)

/-- Genuine admission to one coefficient compares both saved original outputs through their retained geometric views.

Each program keeps its actual singleton models, head and geometric
observation. Finite coefficient FTC supplies the sample comparison; the
four erased readbacks adopt the original observations without invoking
an output or geometric factory.
-/
def output_equivalent_ofObservations (sourceAdmitted : source.Admits first)
    (targetAdmitted : target.Admits first) (sourceOutput targetOutput : CoherentNamed)
    (sourceOriginal : sourceOutput = source.output) (targetOriginal : targetOutput = target.output)
    (sourceGeometric targetGeometric : Geometric.GeometricApproximation)
    (sourceGeometricOriginal : sourceGeometric = source.geometric)
    (targetGeometricOriginal : targetGeometric = target.geometric) :
    Equivalence.NamedEquivalent sourceOutput.name targetOutput.name := by
  let scale := 4 * (source.errorScale + target.errorScale)
  have nonnegative : 0 ≤ scale := Arithmetic.mul_nonneg_direct (by decide)
    (Arithmetic.add_le_add_direct source.errorScale_nonneg target.errorScale_nonneg)
  let before := Comparison.output_equivalent_geometric_ofObservations source sourceOutput sourceGeometric
    sourceOriginal sourceGeometricOriginal
  let after := Comparison.output_equivalent_geometric_ofObservations target targetOutput targetGeometric
    targetOriginal targetGeometricOriginal
  exact outputs_equivalent sourceAdmitted targetAdmitted sourceOutput targetOutput sourceGeometric targetGeometric
    sourceGeometricOriginal targetGeometricOriginal scale rfl nonnegative before after

/-- A genuine nonzero coefficient residual pays a finite comparison of both retained source observations.

Both singleton admissions, supplied productive heads, geometric views and
literal original factory equations remain operands. The actual residual
budget is separate from each program and geometric stage payment. A common
finite stage and original observed-output controllers derive the requested
comparison at the supplied starts; no output equivalence or Stokes relation
is assumed, and the two selected observation stages need not agree.
-/
def output_comparison_ofObservations (sourceAdmitted : source.Admits first)
    (targetAdmitted : target.Admits second) (sourceOutput targetOutput : CoherentNamed)
    (sourceOriginal : sourceOutput = source.output) (targetOriginal : targetOutput = target.output)
    (sourceGeometric targetGeometric : Geometric.GeometricApproximation)
    (sourceGeometricOriginal : sourceGeometric = source.geometric)
    (targetGeometricOriginal : targetGeometric = target.geometric)
    (bound epsilon : Rational) (positive : 0 < epsilon)
    (coefficientPaid : bound ≤ epsilon / 512)
    (coefficients : ∀ parameter, 0 ≤ parameter → parameter ≤ 1 →
      Norm.Basic.normSq (first parameter - second parameter) ≤ bound)
    (leftStart rightStart : Nat) :
    Equivalence.Comparison (Name.Sampling.approximation sourceOutput.name)
      (Name.Sampling.approximation targetOutput.name) leftStart rightStart epsilon := by
  let portion := epsilon / 512
  have denominatorPositive : (0 : Rational) < 512 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 512) (by decide)
  have portionPositive : 0 < portion := Field.div_pos_direct positive denominatorPositive
  let scale := source.errorScale + target.errorScale + sourceGeometric.errorScale + targetGeometric.errorScale
  have dominate (a b c d : Rational) (bNonnegative : 0 ≤ b) (cNonnegative : 0 ≤ c) (dNonnegative : 0 ≤ d) :
      a ≤ a + b + c + d := by
    have rest := (show (0 : Rational) = 0 + 0 + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct bNonnegative cNonnegative) dNonnegative)
    exact ((show a = a + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl a) rest)).trans_eq (by ring1)
  have sourceScale : source.errorScale ≤ scale := dominate _ _ _ _ target.errorScale_nonneg
    sourceGeometric.errorScale_nonneg targetGeometric.errorScale_nonneg
  have targetScale : target.errorScale ≤ scale :=
    (dominate _ _ _ _ source.errorScale_nonneg sourceGeometric.errorScale_nonneg
      targetGeometric.errorScale_nonneg).trans_eq (by dsimp only [scale]; ring1)
  have sourceViewScale : sourceGeometric.errorScale ≤ scale :=
    (dominate _ _ _ _ source.errorScale_nonneg target.errorScale_nonneg
      targetGeometric.errorScale_nonneg).trans_eq (by dsimp only [scale]; ring1)
  have targetViewScale : targetGeometric.errorScale ≤ scale :=
    (dominate _ _ _ _ source.errorScale_nonneg target.errorScale_nonneg
      sourceGeometric.errorScale_nonneg).trans_eq (by dsimp only [scale]; ring1)
  have nonnegative := source.errorScale_nonneg.trans sourceScale
  let stage := Search.firstQuarterBelow scale 0 portion
  have paid := Search.firstQuarterBelow_accurate scale nonnegative 0 portion portionPositive
  have sourcePaid : quarterRadius source.errorScale stage ≤ portion :=
    (quarterRadius_scale_mono sourceScale stage).trans paid.le
  have targetPaid : quarterRadius target.errorScale stage ≤ portion :=
    (quarterRadius_scale_mono targetScale stage).trans paid.le
  have sourceViewPaid : quarterRadius sourceGeometric.errorScale stage ≤ portion :=
    (quarterRadius_scale_mono sourceViewScale stage).trans paid.le
  have targetViewPaid : quarterRadius targetGeometric.errorScale stage ≤ portion :=
    (quarterRadius_scale_mono targetViewScale stage).trans paid.le
  let before := Equivalence.Equivalent.trans
    (Comparison.output_equivalent_geometric_ofObservations source sourceOutput sourceGeometric
      sourceOriginal sourceGeometricOriginal)
    (Equivalence.Equivalent.toNamed_sampling sourceGeometric.toApproximation)
  let after := (Equivalence.Equivalent.trans
    (Comparison.output_equivalent_geometric_ofObservations target targetOutput targetGeometric
      targetOriginal targetGeometricOriginal)
    (Equivalence.Equivalent.toNamed_sampling targetGeometric.toApproximation)).symm
  let left := before.compare leftStart stage portion portionPositive
  let right := after.compare stage rightStart portion portionPositive
  refine ⟨left.leftIndex, right.rightIndex, left.left_ge, right.right_ge, ?_⟩
  intro leftLater rightLater leftOrder rightOrder
  have firstPaid := left.close leftOrder (Nat.le_refl _)
  have lastPaid := right.close (Nat.le_refl _) rightOrder
  have firstDrift := (sourceGeometric.later_close left.right_ge).trans sourceViewPaid
  have lastDrift := (Norm.Bounds.normSq_sub_symm _ _).trans_le
    ((targetGeometric.later_close right.left_ge).trans targetViewPaid)
  have fixed : Norm.Basic.normSq (sourceGeometric.sample stage - targetGeometric.sample stage) ≤ 20 * portion := by
    have actual := sourceAdmitted.coefficient_sample_le targetAdmitted bound coefficients stage
    have errorPaid := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct sourcePaid
        (Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.add_le_add_direct coefficientPaid targetPaid) (by decide : (0 : Rational) ≤ 2)))
      (by decide : (0 : Rational) ≤ 4)
    rewrite [sourceGeometricOriginal, targetGeometricOriginal, geometric_sample, geometric_sample]
    exact actual.trans (errorPaid.trans_eq (by ring1))
  have middle := Norm.Bounds.normSq_sub_le_weighted_sum
    (sourceGeometric.sample left.rightIndex) (sourceGeometric.sample stage) (targetGeometric.sample stage)
    (targetGeometric.sample right.leftIndex) portion (20 * portion) portion firstDrift fixed lastDrift
  have outer := Norm.Bounds.normSq_sub_le_weighted_sum
    ((Name.Sampling.approximation sourceOutput.name).sample leftLater)
    (sourceGeometric.sample left.rightIndex) (targetGeometric.sample right.leftIndex)
    ((Name.Sampling.approximation targetOutput.name).sample rightLater)
    portion (2 * (portion + 2 * (20 * portion + portion))) portion firstPaid.le middle lastPaid.le
  have margin := Arithmetic.mul_lt_mul_of_pos_right_direct
    (Fraction.Cast.Order.natCast_lt_direct (m := 350) (n := 512) (by decide)) portionPositive
  exact outer.trans_lt ((show 2 * (portion + 2 * (2 * (portion + 2 * (20 * portion + portion)) + portion)) =
      350 * portion by ring1).trans_lt (margin.trans_eq (by
        calc
          _ = (epsilon / 512) * 512 := by ring1
          _ = epsilon := Fraction.Field.div_mul_cancel_of_ne _ _ denominatorPositive.ne')))

/-- Genuine coefficient addition compares three completed original programme observations.

All three retained heads, geometric streams and their completed controllers
remain the exact supplied tuple payloads. Original singleton admission and
its finite primitive discrepancy pay the actual addition; no output factory,
geometric factory, endpoint, source balance or integral equality is assumed.
-/
def add_output_equivalent_ofObservations
    (sourceAdmitted : source.Admits first) (targetAdmitted : target.Admits second)
    (correctionAdmitted : correction.Admits third)
    (coefficients : ∀ parameter, 0 ≤ parameter → parameter ≤ 1 →
      first parameter = second parameter + third parameter)
    (sourceObservation : Observation source)
    (targetObservation : Observation target)
    (correctionObservation : Observation correction) :
    Equivalence.NamedEquivalent (Observation.output sourceObservation).name
      (CoherentNamed.add (Observation.output targetObservation)
        (Observation.output correctionObservation)).name := by
  let sourceView := Observation.geometric sourceObservation
  let targetView := Observation.geometric targetObservation
  let correctionView := Observation.geometric correctionObservation
  let sourceHead := Observation.output sourceObservation
  let targetHead := Observation.output targetObservation
  let correctionHead := Observation.output correctionObservation
  have nonnegative : 0 ≤ 4 * (source.errorScale + 2 * (target.errorScale + correction.errorScale)) :=
    Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.add_le_add_direct source.errorScale_nonneg
      (Arithmetic.mul_nonneg_direct (by decide)
        (Arithmetic.add_le_add_direct target.errorScale_nonneg correction.errorScale_nonneg)))
  have samples (stage : Nat) :
      Norm.Basic.normSq (sourceView.sample stage - (targetView.add correctionView).sample stage) ≤
        quarterRadius (4 * (source.errorScale + 2 * (target.errorScale + correction.errorScale))) stage := by
    rewrite [Geometric.GeometricApproximation.add_sample]
    dsimp only [sourceView, targetView, correctionView]
    rewrite [Observation.geometric_original sourceObservation,
      Observation.geometric_original targetObservation,
      Observation.geometric_original correctionObservation]
    exact sourceAdmitted.add_sample_le targetAdmitted correctionAdmitted coefficients stage
  let comparison := Comparison.geometricNamed_equivalent_of_samples_close sourceView
    (targetView.add correctionView) _ nonnegative samples
  exact (Observation.comparison sourceObservation).trans
    (comparison.trans (Coherent.Comparison.coherentAdd_equivalent_geometricAdd
      targetHead correctionHead targetView correctionView
      (Observation.comparison targetObservation)
      (Observation.comparison correctionObservation)).symm)

/-- A supplied complete observation retains the original constant-source finite-sample payment.

The original programme and constant admission remain the same operands.
The exact geometric cache equation transports the existing finite primitive
bound without constructing another geometric view or head controller.
-/
theorem constant_observation_sample_le (value : Canonical) (admitted : source.Admits (fun _ => value))
    (observation : Observation source) (stage : Nat) :
    Norm.Basic.normSq (observation.geometric.sample stage - value) ≤
      quarterRadius (4 * source.errorScale) stage :=
  (congrArg (fun view : Geometric.GeometricApproximation => Norm.Basic.normSq (view.sample stage - value))
    observation.geometric_original).trans_le (admitted.constant_sample_le value stage)

/-- Genuine constant admission identifies the same supplied complete observation with its exact constant name.

The saved output-to-geometric controller is consumed directly. Original
finite primitive bounds pay the comparison with the exact constant sampler;
no programme, observer or completed head comparison is reconstructed.
-/
def output_equivalent_exact_ofObservation (value : Canonical) (admitted : source.Admits (fun _ => value))
    (observation : Observation source) :
    Equivalence.NamedEquivalent observation.output.name (CoherentNamed.Coherence.exact value).name :=
  observation.comparison.trans
    ((Comparison.geometricNamed_equivalent_of_samples_close observation.geometric
      (Geometric.GeometricApproximation.exact value) (4 * source.errorScale)
      (Arithmetic.mul_nonneg_direct (by decide) source.errorScale_nonneg)
      (admitted.constant_observation_sample_le value observation)).trans
        (Coherent.Comparison.geometricExact_equivalent_exact value))

/-- The complete constant-source controller keeps the exact supplied observation and paid finite bound factors. -/
theorem output_equivalent_exact_ofObservation_original (value : Canonical)
    (admitted : source.Admits (fun _ => value)) (observation : Observation source) :
    admitted.output_equivalent_exact_ofObservation value observation =
      observation.comparison.trans
        ((Comparison.geometricNamed_equivalent_of_samples_close observation.geometric
          (Geometric.GeometricApproximation.exact value) (4 * source.errorScale)
          (Arithmetic.mul_nonneg_direct (by decide) source.errorScale_nonneg)
          (admitted.constant_observation_sample_le value observation)).trans
            (Coherent.Comparison.geometricExact_equivalent_exact value)) := by rfl

/-- Genuine coefficient admission compares two complete retained observations without rebuilding either controller.

Both original programmes keep their singleton models, output heads,
geometric streams and completed comparison factors. Their finite primitive
sample bound constructs only the middle comparison, with the original
scale and the same chronological transitivity association.
-/
def observations_equivalent (sourceAdmitted : source.Admits first)
    (targetAdmitted : target.Admits first) (sourceObservation : Observation source)
    (targetObservation : Observation target) :
    Equivalence.NamedEquivalent sourceObservation.output.name targetObservation.output.name := by
  let scale := 4 * (source.errorScale + target.errorScale)
  have nonnegative : 0 ≤ scale := Arithmetic.mul_nonneg_direct (by decide)
    (Arithmetic.add_le_add_direct source.errorScale_nonneg target.errorScale_nonneg)
  exact outputs_equivalent sourceAdmitted targetAdmitted sourceObservation.output targetObservation.output
    sourceObservation.geometric targetObservation.geometric sourceObservation.geometric_original
    targetObservation.geometric_original scale rfl nonnegative sourceObservation.comparison targetObservation.comparison

/-- The observation adopter retains both supplied controllers and the original finite-sample middle factor. -/
theorem observations_equivalent_original (sourceAdmitted : source.Admits first)
    (targetAdmitted : target.Admits first) (sourceObservation : Observation source)
    (targetObservation : Observation target) :
    observations_equivalent sourceAdmitted targetAdmitted sourceObservation targetObservation =
      (by
        let scale := 4 * (source.errorScale + target.errorScale)
        have nonnegative : 0 ≤ scale := Arithmetic.mul_nonneg_direct (by decide)
          (Arithmetic.add_le_add_direct source.errorScale_nonneg target.errorScale_nonneg)
        let middle := Comparison.geometricNamed_equivalent_of_samples_close sourceObservation.geometric
          targetObservation.geometric scale nonnegative (by
            intro stage
            rewrite [sourceObservation.geometric_original, targetObservation.geometric_original,
              RefinementProgram.geometric_sample, RefinementProgram.geometric_sample]
            exact sourceAdmitted.difference_sample_le targetAdmitted stage)
        exact sourceObservation.comparison.trans (middle.trans targetObservation.comparison.symm)) := by rfl

/-- The original readback constructor retains its complete old comparison value and controller association. -/
theorem output_equivalent_ofObservations_original (sourceAdmitted : source.Admits first)
    (targetAdmitted : target.Admits first) (sourceOutput targetOutput : CoherentNamed)
    (sourceOriginal : sourceOutput = source.output) (targetOriginal : targetOutput = target.output)
    (sourceGeometric targetGeometric : Geometric.GeometricApproximation)
    (sourceGeometricOriginal : sourceGeometric = source.geometric)
    (targetGeometricOriginal : targetGeometric = target.geometric) :
    output_equivalent_ofObservations sourceAdmitted targetAdmitted sourceOutput targetOutput
      sourceOriginal targetOriginal sourceGeometric targetGeometric sourceGeometricOriginal targetGeometricOriginal =
      (by

      let scale := 4 * (source.errorScale + target.errorScale)
      have nonnegative : 0 ≤ scale := Arithmetic.mul_nonneg_direct (by decide)
        (Arithmetic.add_le_add_direct source.errorScale_nonneg target.errorScale_nonneg)
      let before := Comparison.output_equivalent_geometric_ofObservations source sourceOutput sourceGeometric
        sourceOriginal sourceGeometricOriginal
      let after := Comparison.output_equivalent_geometric_ofObservations target targetOutput targetGeometric
        targetOriginal targetGeometricOriginal
      let middle := Comparison.geometricNamed_equivalent_of_samples_close sourceGeometric targetGeometric
        scale nonnegative (by
          intro stage
          rewrite [sourceGeometricOriginal, targetGeometricOriginal,
            RefinementProgram.geometric_sample, RefinementProgram.geometric_sample]
          exact sourceAdmitted.difference_sample_le targetAdmitted stage)
      exact before.trans (middle.trans after.symm)) := by rfl

/-- Scalar coefficient admission compares two original complete programme observations.

Both programmes and their supplied heads, geometric streams and completed
controllers remain distinct. Singleton sample scaling pays only a middle
comparison; no scaled programme observation or source bank is constructed.
-/
def scaled_observations_equivalent (factor : Canonical) (coefficient : CoherentNamed)
    (coefficientOriginal : coefficient = CoherentNamed.Coherence.exact factor)
    (sourceAdmitted : source.Admits first)
    (targetAdmitted : target.Admits (fun parameter => factor * first parameter))
    (sourceObservation : Observation source) (targetObservation : Observation target) :
    Equivalence.NamedEquivalent targetObservation.output.name
      (CoherentNamed.mul coefficient sourceObservation.output).name := by
  let exact := Geometric.GeometricApproximation.exact factor
  let product := exact.mul sourceObservation.geometric
  let scale := 4 * (Canonical.normSq factor * source.errorScale + target.errorScale)
  have nonnegative : 0 ≤ scale := Arithmetic.mul_nonneg_direct (by decide)
    (Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct (Canonical.normSq_nonneg factor) source.errorScale_nonneg)
      target.errorScale_nonneg)
  have samples (stage : Nat) : Norm.Basic.normSq
      (product.sample stage - targetObservation.geometric.sample stage) ≤ quarterRadius scale stage := by
    change Norm.Basic.normSq
      (factor * sourceObservation.geometric.sample stage - targetObservation.geometric.sample stage) ≤ _
    rewrite [sourceObservation.geometric_original, targetObservation.geometric_original,
      RefinementProgram.geometric_sample, RefinementProgram.geometric_sample]
    have paid := (sourceAdmitted.scale factor).difference_sample_le targetAdmitted stage
    rewrite [RefinementProgram.scale_integralSample, RefinementProgram.scale_errorScale] at paid
    exact paid
  let coefficientCompared := Eq.ndrec
    (motive := fun retained : CoherentNamed => Equivalence.NamedEquivalent retained.name
      (geometricNamed exact).name)
    (Coherent.Comparison.geometricExact_equivalent_exact factor).symm coefficientOriginal.symm
  let multiplication := ScaledInverseCertificate.coherentMul_equivalent_geometricMul
    coefficient sourceObservation.output exact sourceObservation.geometric
    coefficientCompared sourceObservation.comparison
  let middle := Comparison.geometricNamed_equivalent_of_samples_close product targetObservation.geometric
    scale nonnegative samples
  exact targetObservation.comparison.trans (middle.symm.trans multiplication.symm)

/-- The scalar adopter retains both supplied controllers and its original finite sample payment. -/
theorem scaled_observations_equivalent_original (factor : Canonical) (coefficient : CoherentNamed)
    (coefficientOriginal : coefficient = CoherentNamed.Coherence.exact factor)
    (sourceAdmitted : source.Admits first)
    (targetAdmitted : target.Admits (fun parameter => factor * first parameter))
    (sourceObservation : Observation source) (targetObservation : Observation target) :
    scaled_observations_equivalent factor coefficient coefficientOriginal sourceAdmitted targetAdmitted
      sourceObservation targetObservation =
      (by
        let exact := Geometric.GeometricApproximation.exact factor
        let product := exact.mul sourceObservation.geometric
        let scale := 4 * (Canonical.normSq factor * source.errorScale + target.errorScale)
        have nonnegative : 0 ≤ scale := Arithmetic.mul_nonneg_direct (by decide)
          (Arithmetic.add_le_add_direct
            (Arithmetic.mul_nonneg_direct (Canonical.normSq_nonneg factor) source.errorScale_nonneg)
            target.errorScale_nonneg)
        have samples (stage : Nat) : Norm.Basic.normSq
            (product.sample stage - targetObservation.geometric.sample stage) ≤ quarterRadius scale stage := by
          change Norm.Basic.normSq
            (factor * sourceObservation.geometric.sample stage - targetObservation.geometric.sample stage) ≤ _
          rewrite [sourceObservation.geometric_original, targetObservation.geometric_original,
            RefinementProgram.geometric_sample, RefinementProgram.geometric_sample]
          have paid := (sourceAdmitted.scale factor).difference_sample_le targetAdmitted stage
          rewrite [RefinementProgram.scale_integralSample, RefinementProgram.scale_errorScale] at paid
          exact paid
        let coefficientCompared := Eq.ndrec
          (motive := fun retained : CoherentNamed => Equivalence.NamedEquivalent retained.name
            (geometricNamed exact).name)
          (Coherent.Comparison.geometricExact_equivalent_exact factor).symm coefficientOriginal.symm
        let multiplication := ScaledInverseCertificate.coherentMul_equivalent_geometricMul
          coefficient sourceObservation.output exact sourceObservation.geometric
          coefficientCompared sourceObservation.comparison
        let middle := Comparison.geometricNamed_equivalent_of_samples_close product targetObservation.geometric
          scale nonnegative samples
        exact targetObservation.comparison.trans (middle.symm.trans multiplication.symm)) := by rfl

end Admits

end Purelib.Integration.Program.Gaussian.Basic.RefinementProgram
