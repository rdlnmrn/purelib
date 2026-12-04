module

import Purelib.Data.List.Path
import Purelib.Integration.Program.Gaussian.Admission.Reparameterization
public import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Integration.Program.Gaussian.Rational
import Purelib.Data.List.Map
import Purelib.Data.Gaussian.Norm.Sum.Bounds
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Algebra.FiniteSum.Fin

public import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Integration.Polynomial.Gaussian.Cell.Conjugate
import Purelib.Integration.Polynomial.Gaussian.Cell.Primitive
import Purelib.Polynomial.Ascending.Gaussian.Dense.Evaluation
import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Riemann.Periods.PeriodMatrix
import Purelib.Data.Gaussian.Constants
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Admitted conjugate traces of original sources

The same original singleton cells and weighted allowances compare a source
trace with a separately admitted coefficient. Original geometric and output
observations are adopted directly; no program, stage or FTC is reconstructed.
-/

public section

namespace Purelib.Integration.Program.Gaussian.Basic.RefinementProgram.Admits

open Purelib.Data
open Purelib.Algebra.FiniteSum.Rational
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Riemann.Periods
open Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison (geometricExact_equivalent_exact)

variable {source target : RefinementProgram} {first second : Rational → Canonical}

/-- Genuine whole-cell source admissions pay the actual conjugate-trace sample discrepancy.

The coefficient equation concerns the two physical integrands throughout
the same unit interval. It does not assume a sample, output or integral
identity. Both original cell allowances enter the displayed finite payment.
-/
theorem trace_sample_le (sourceAdmitted : source.Admits first) (targetAdmitted : target.Admits second)
    (coefficients : ∀ time, 0 ≤ time → time ≤ 1 → second time = first time + Canonical.conj (first time))
    (stage : Nat) :
    Norm.Basic.normSq ((target.model stage).integralSample -
      ((source.model stage).integralSample + Canonical.conj (source.model stage).integralSample)) ≤
        quarterRadius (4 * (target.errorScale + 4 * source.errorScale)) stage := by
  obtain ⟨sourceCell, sourceOriginal, sourcePaid⟩ := sourceAdmitted stage
  obtain ⟨targetCell, targetOriginal, targetPaid⟩ := targetAdmitted stage
  have allowance (program : RefinementProgram) (cell : CellModel)
      (original : (program.model stage).cells = [cell]) :
      cell.weightedAllowance ≤ quarterRadius program.errorScale stage := by
    have retained := program.modelAllowance_le stage
    change (PathModel.mk (program.model stage).cells).aggregateAllowance ≤ _ at retained
    rewrite [original, PathModel.singleton_aggregateAllowance] at retained
    exact retained
  have estimate := sourceCell.integralSample_trace_normSq_le targetCell
    (2 * (quarterRadius target.errorScale stage + 4 * quarterRadius source.errorScale stage)) (by
      intro time lower upper
      let reading := sourceCell.displacement * Evaluation.eval sourceCell.polynomial ⟨time, 0⟩
      have sourceBound := (sourcePaid time lower upper).trans (allowance source sourceCell sourceOriginal)
      have targetBound := (targetPaid time lower upper).trans (allowance target targetCell targetOriginal)
      have traceBound : Norm.Basic.normSq
          ((reading - first time) + Canonical.conj (reading - first time)) ≤
          4 * quarterRadius source.errorScale stage := by
        have triangle := Norm.Bounds.normSq_add_le_two (reading - first time)
          (Canonical.conj (reading - first time))
        have conjugateNorm := Norm.Basic.normSq_conj (reading - first time)
        change Norm.Basic.normSq (Canonical.conj (reading - first time)) =
          Norm.Basic.normSq (reading - first time) at conjugateNorm
        rewrite [conjugateNorm] at triangle
        exact triangle.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.add_le_add_direct sourceBound sourceBound) (by decide : (0 : Rational) ≤ 2)).trans_eq
            (by ring1))
      have identity : targetCell.displacement * Evaluation.eval targetCell.polynomial ⟨time, 0⟩ -
          (reading + Canonical.conj reading) =
          (targetCell.displacement * Evaluation.eval targetCell.polynomial ⟨time, 0⟩ - second time) -
            ((reading - first time) + Canonical.conj (reading - first time)) := by
        rewrite [coefficients time lower upper, Canonical.conj_sub]
        ring1
      rewrite [identity]
      exact (Norm.Bounds.normSq_sub_le_two _ _).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct targetBound traceBound)
          (by decide : (0 : Rational) ≤ 2)))
  have samples (program : RefinementProgram) (cell : CellModel)
      (original : (program.model stage).cells = [cell]) :
      (program.model stage).integralSample = cell.integralSample := by
    change (PathModel.mk (program.model stage).cells).integralSample = _
    rewrite [original]
    exact PathModel.singleton_integralSample cell
  rewrite [samples source sourceCell sourceOriginal, samples target targetCell targetOriginal]
  exact estimate.trans_eq (by
    rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    generalize (1 / 4 : Rational) ^ stage = decay
    ring1)

/-- Adopt the separately retained source trace and quotient-source observations using their genuine admissions.

The supplied trace is the actual equal-stage sum of the source geometric
stream and its conjugate. Both original geometric caches and the target's
completed outputs enter the operational comparisons without replaying an
output, model or primitive factory.
-/
def trace_outputs_ofObservations
    (sourceAdmitted : source.Admits first) (targetAdmitted : target.Admits second)
    (coefficients : ∀ time, 0 ≤ time → time ≤ 1 → second time = first time + Canonical.conj (first time))
    (sourceGeometric targetGeometric trace : GeometricApproximation) (sourceOutput targetOutput : CoherentNamed)
    (sourceOriginal : sourceGeometric = source.geometric) (targetOriginal : targetGeometric = target.geometric)
    (traceOriginal : trace = sourceGeometric.add sourceGeometric.conj)
    (sourceOutputOriginal : sourceOutput = source.output) (targetOutputOriginal : targetOutput = target.output) :
    Equivalence.NamedEquivalent sourceOutput.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
      Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed trace).name targetOutput.name := by
  have paid (stage : Nat) : Norm.Basic.normSq (trace.sample stage - targetGeometric.sample stage) ≤
      quarterRadius (4 * (target.errorScale + 4 * source.errorScale)) stage := by
    rewrite [traceOriginal, GeometricApproximation.add_sample, GeometricApproximation.conj_sample,
      sourceOriginal, targetOriginal]
    exact (Norm.Bounds.normSq_sub_symm _ _).trans_le (trace_sample_le sourceAdmitted targetAdmitted coefficients stage)
  let compared := Comparison.geometricNamed_equivalent_of_samples_close trace targetGeometric
    (4 * (target.errorScale + 4 * source.errorScale))
    (Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.add_le_add_direct target.errorScale_nonneg
      (Arithmetic.mul_nonneg_direct (by decide) source.errorScale_nonneg))) paid
  let adopted := Comparison.output_equivalent_geometric_ofObservations target targetOutput targetGeometric
    targetOutputOriginal targetOriginal
  exact ⟨Comparison.output_equivalent_geometric_ofObservations source sourceOutput sourceGeometric
    sourceOutputOriginal sourceOriginal, compared.trans adopted.symm⟩

/-- Genuine admissions pay the imaginary-coordinate discrepancy of the same original source samples.

Both original singleton cells contribute their actual weighted allowances.
The target coefficient is the physical imaginary part throughout the unit
cell; no sample or output identity is supplied.
-/
theorem imaginary_sample_le (sourceAdmitted : source.Admits first) (targetAdmitted : target.Admits second)
    (coefficients : ∀ time, 0 ≤ time → time ≤ 1 → second time = (⟨(first time).im, 0⟩ : Canonical))
    (stage : Nat) :
    Norm.Basic.normSq ((target.model stage).integralSample -
      (⟨(source.model stage).integralSample.im, 0⟩ : Canonical)) ≤
        quarterRadius (4 * (target.errorScale + source.errorScale)) stage := by
  obtain ⟨sourceCell, sourceOriginal, sourcePaid⟩ := sourceAdmitted stage
  obtain ⟨targetCell, targetOriginal, targetPaid⟩ := targetAdmitted stage
  have allowance (program : RefinementProgram) (cell : CellModel)
      (original : (program.model stage).cells = [cell]) :
      cell.weightedAllowance ≤ quarterRadius program.errorScale stage := by
    have retained := program.modelAllowance_le stage
    change (PathModel.mk (program.model stage).cells).aggregateAllowance ≤ _ at retained
    rewrite [original, PathModel.singleton_aggregateAllowance] at retained
    exact retained
  have estimate := sourceCell.integralSample_imaginary_normSq_le targetCell
    (2 * (quarterRadius target.errorScale stage + quarterRadius source.errorScale stage)) (by
      intro time lower upper
      let reading := sourceCell.displacement * Evaluation.eval sourceCell.polynomial ⟨time, 0⟩
      have sourceBound := (sourcePaid time lower upper).trans (allowance source sourceCell sourceOriginal)
      have targetBound := (targetPaid time lower upper).trans (allowance target targetCell targetOriginal)
      have projected : Norm.Basic.normSq (⟨(reading - first time).im, 0⟩ : Canonical) ≤
          Norm.Basic.normSq (reading - first time) := by
        change (reading - first time).im ^ 2 + (0 : Rational) ^ 2 ≤
          (reading - first time).re ^ 2 + (reading - first time).im ^ 2
        exact (show (reading - first time).im ^ 2 + (0 : Rational) ^ 2 =
          0 + (reading - first time).im ^ 2 by ring1).trans_le
            (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _) (Basic.le_refl _))
      have identity : targetCell.displacement * Evaluation.eval targetCell.polynomial ⟨time, 0⟩ -
          (⟨reading.im, 0⟩ : Canonical) =
          (targetCell.displacement * Evaluation.eval targetCell.polynomial ⟨time, 0⟩ - second time) -
            (⟨(reading - first time).im, 0⟩ : Canonical) := by
        rewrite [coefficients time lower upper]
        apply Canonical.ext
        · simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
          ring1
        · simp only [Gaussian.Basic.sub_im]
          ring1
      rewrite [identity]
      exact (Norm.Bounds.normSq_sub_le_two _ _).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.add_le_add_direct targetBound (projected.trans sourceBound))
          (by decide : (0 : Rational) ≤ 2)))
  have samples (program : RefinementProgram) (cell : CellModel)
      (original : (program.model stage).cells = [cell]) :
      (program.model stage).integralSample = cell.integralSample := by
    change (PathModel.mk (program.model stage).cells).integralSample = _
    rewrite [original]
    exact PathModel.singleton_integralSample cell
  rewrite [samples source sourceCell sourceOriginal, samples target targetCell targetOriginal]
  exact estimate.trans_eq (by
    rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    generalize (1 / 4 : Rational) ^ stage = decay
    ring1)

/-- Adopt actual source and target observations with the original source's retained imaginary projection.

The supplied projection is the same equal-stage geometric conjugate
difference multiplied by the original reciprocal of twice i. Both original
programs, geometric streams and completed outputs remain distinct inputs;
true coefficient admissions derive the operational comparison.
-/
def imaginary_outputs_ofObservations
    (sourceAdmitted : source.Admits first) (targetAdmitted : target.Admits second)
    (coefficients : ∀ time, 0 ≤ time → time ≤ 1 → second time = (⟨(first time).im, 0⟩ : Canonical))
    (sourceGeometric targetGeometric projected : GeometricApproximation) (sourceOutput targetOutput : CoherentNamed)
    (sourceOriginal : sourceGeometric = source.geometric) (targetOriginal : targetGeometric = target.geometric)
    (projectionOriginal : projected = (GeometricApproximation.exact Constants.inverseTwoI).mul
      (sourceGeometric.sub sourceGeometric.conj))
    (sourceOutputOriginal : sourceOutput = source.output) (targetOutputOriginal : targetOutput = target.output) :
    Equivalence.NamedEquivalent sourceOutput.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
      Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed projected).name targetOutput.name := by
  have paid (stage : Nat) : Norm.Basic.normSq (projected.sample stage - targetGeometric.sample stage) ≤
      quarterRadius (4 * (target.errorScale + source.errorScale)) stage := by
    rewrite [projectionOriginal, GeometricApproximation.mul_sample, GeometricApproximation.exact_sample,
      GeometricApproximation.sub_sample, GeometricApproximation.conj_sample,
      Constants.inverseTwoI_conjugate_difference, sourceOriginal, targetOriginal]
    exact (Norm.Bounds.normSq_sub_symm _ _).trans_le
      (imaginary_sample_le sourceAdmitted targetAdmitted coefficients stage)
  let compared := Comparison.geometricNamed_equivalent_of_samples_close projected targetGeometric
    (4 * (target.errorScale + source.errorScale))
    (Arithmetic.mul_nonneg_direct (by decide)
      (Arithmetic.add_le_add_direct target.errorScale_nonneg source.errorScale_nonneg)) paid
  let adopted := Comparison.output_equivalent_geometric_ofObservations target targetOutput targetGeometric
    targetOutputOriginal targetOriginal
  exact ⟨Comparison.output_equivalent_geometric_ofObservations source sourceOutput sourceGeometric
    sourceOutputOriginal sourceOriginal, compared.trans adopted.symm⟩

/-- A genuine radial pullback compares the same complex source trace with one retained reference-cell primitive.

The supplied whole-cell coefficient chain is a differential identity. The
original complex source and reference cells retain their exact allowances;
no radius-source program or trace observation is constructed by this proof.
-/
theorem trace_reparameterization_cell_sample_le {reference : RefinementProgram}
    (sourceAdmitted : source.Admits first) (map tangent : Rational → Rational)
    (inside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ map time ∧ map time ≤ 1)
    (tangentBound displacementBound remainderBound : Rational)
    (tangentNonnegative : 0 ≤ tangentBound) (remainderNonnegative : 0 ≤ remainderBound)
    (tangent_le : ∀ time, 0 ≤ time → time ≤ 1 → tangent time ^ 2 ≤ tangentBound)
    (displacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (map x - map y) ^ 2 ≤ displacementBound * (x - y) ^ 2)
    (remainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (map x - map y - tangent y * (x - y)) ^ 2 ≤ remainderBound * (x - y) ^ 4)
    (chain : ∀ time, 0 ≤ time → time ≤ 1 →
      first time + Canonical.conj (first time) = second (map time) * (⟨tangent time, 0⟩ : Canonical))
    (stage : Nat) (referenceCell : CellModel) (referenceOriginal : (reference.model stage).cells = [referenceCell])
    (referencePaid : ∀ time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq
      (referenceCell.displacement * Evaluation.eval referenceCell.polynomial ⟨time, 0⟩ - second time) ≤
        referenceCell.weightedAllowance) :
    let primitive := DensePrimitive.ofPolynomial (Primitive.displacedPolynomial referenceCell) Primitive.unitBox
    Norm.Basic.normSq (primitive.value.eval (⟨map 1, 0⟩ : Canonical) -
      primitive.value.eval (⟨map 0, 0⟩ : Canonical) -
      ((source.model stage).integralSample + Canonical.conj (source.model stage).integralSample)) ≤
        quarterRadius (4 * (tangentBound * reference.errorScale + 4 * source.errorScale)) stage := by
  obtain ⟨sourceCell, sourceOriginal, sourcePaid⟩ := sourceAdmitted stage
  have allowance (program : RefinementProgram) (cell : CellModel)
      (original : (program.model stage).cells = [cell]) :
      cell.weightedAllowance ≤ quarterRadius program.errorScale stage := by
    have retained := program.modelAllowance_le stage
    change (PathModel.mk (program.model stage).cells).aggregateAllowance ≤ _ at retained
    rewrite [original, PathModel.singleton_aggregateAllowance] at retained
    exact retained
  let primitive := DensePrimitive.ofPolynomial (Primitive.displacedPolynomial referenceCell) Primitive.unitBox
  have coordinateInside (time : Rational) (contained : Primitive.unitInterval.Contains time) :
      Primitive.unitBox.Contains (⟨map time, 0⟩ : Canonical) :=
    ⟨(inside time contained.1 contained.2).1, (inside time contained.1 contained.2).2,
      Basic.le_refl 0, Basic.le_refl 0⟩
  have movement {x y : Rational} (xInside : Primitive.unitInterval.Contains x)
      (yInside : Primitive.unitInterval.Contains y) :
      Norm.Basic.normSq ((⟨map x, 0⟩ : Canonical) - ⟨map y, 0⟩) ≤
        displacementBound * (x - y) ^ 2 := by
    have reading : Norm.Basic.normSq ((⟨map x, 0⟩ : Canonical) - ⟨map y, 0⟩) = (map x - map y) ^ 2 := by
      change (map x - map y) ^ 2 + (0 - 0 : Rational) ^ 2 = _
      ring1
    exact reading.trans_le (displacement x y xInside.1 xInside.2 yInside.1 yInside.2)
  have residual {x y : Rational} (xInside : Primitive.unitInterval.Contains x)
      (yInside : Primitive.unitInterval.Contains y) :
      Norm.Basic.normSq ((⟨map x, 0⟩ : Canonical) - ⟨map y, 0⟩ -
        (⟨tangent y, 0⟩ : Canonical) * ⟨x - y, 0⟩) ≤ remainderBound * (x - y) ^ 4 := by
    have reading : Norm.Basic.normSq ((⟨map x, 0⟩ : Canonical) - ⟨map y, 0⟩ -
        (⟨tangent y, 0⟩ : Canonical) * ⟨x - y, 0⟩) =
        (map x - map y - tangent y * (x - y)) ^ 2 := by
      change (map x - map y - (tangent y * (x - y) - 0 * 0)) ^ 2 +
        (0 - 0 - (tangent y * 0 + 0 * (x - y))) ^ 2 = _
      ring1
    exact reading.trans_le (remainder x y xInside.1 xInside.2 yInside.1 yInside.2)
  have uniform (time : Rational) (contained : Primitive.unitInterval.Contains time) :
      Norm.Basic.normSq ((Primitive.displacedPolynomial referenceCell).eval (⟨map time, 0⟩ : Canonical) *
        (⟨tangent time, 0⟩ : Canonical) -
        (sourceCell.displacement * Evaluation.eval sourceCell.polynomial ⟨time, 0⟩ +
          Canonical.conj (sourceCell.displacement * Evaluation.eval sourceCell.polynomial ⟨time, 0⟩))) ≤
        2 * (tangentBound * quarterRadius reference.errorScale stage + 4 * quarterRadius source.errorScale stage) := by
    have mapped := inside time contained.1 contained.2
    have firstPaid := (referencePaid (map time) mapped.1 mapped.2).trans
      (allowance reference referenceCell referenceOriginal)
    have lastPaid := (sourcePaid time contained.1 contained.2).trans (allowance source sourceCell sourceOriginal)
    let reading := sourceCell.displacement * Evaluation.eval sourceCell.polynomial ⟨time, 0⟩
    have traceBound : Norm.Basic.normSq ((reading - first time) + Canonical.conj (reading - first time)) ≤
        4 * quarterRadius source.errorScale stage := by
      have triangle := Norm.Bounds.normSq_add_le_two (reading - first time) (Canonical.conj (reading - first time))
      have conjugateNorm := Norm.Basic.normSq_conj (reading - first time)
      change Norm.Basic.normSq (Canonical.conj (reading - first time)) =
        Norm.Basic.normSq (reading - first time) at conjugateNorm
      rewrite [conjugateNorm] at triangle
      exact triangle.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct lastPaid lastPaid) (by decide : (0 : Rational) ≤ 2)).trans_eq (by ring1))
    have referenceBound : Norm.Basic.normSq
        ((referenceCell.displacement * Evaluation.eval referenceCell.polynomial ⟨map time, 0⟩ - second (map time)) *
          (⟨tangent time, 0⟩ : Canonical)) ≤ tangentBound * quarterRadius reference.errorScale stage := by
      rewrite [Norm.Basic.normSq_mul]
      have scalar : Norm.Basic.normSq (⟨tangent time, 0⟩ : Canonical) = tangent time ^ 2 := by
        change tangent time ^ 2 + 0 ^ 2 = _
        ring1
      rewrite [scalar]
      exact (show Norm.Basic.normSq
        (referenceCell.displacement * Evaluation.eval referenceCell.polynomial ⟨map time, 0⟩ - second (map time)) *
          tangent time ^ 2 = tangent time ^ 2 * Norm.Basic.normSq
        (referenceCell.displacement * Evaluation.eval referenceCell.polynomial ⟨map time, 0⟩ - second (map time))
        by ring1).trans_le (Arithmetic.mul_le_mul_direct (tangent_le time contained.1 contained.2) firstPaid
          (Norm.Basic.normSq_nonneg _) tangentNonnegative)
    have traceError : reading + Canonical.conj reading -
        second (map time) * (⟨tangent time, 0⟩ : Canonical) =
        (reading - first time) + Canonical.conj (reading - first time) := by
      rewrite [← chain time contained.1 contained.2, Canonical.conj_sub]
      ring1
    have identity : referenceCell.displacement * Evaluation.eval referenceCell.polynomial ⟨map time, 0⟩ *
        (⟨tangent time, 0⟩ : Canonical) - (reading + Canonical.conj reading) =
        (referenceCell.displacement * Evaluation.eval referenceCell.polynomial ⟨map time, 0⟩ - second (map time)) *
          (⟨tangent time, 0⟩ : Canonical) - ((reading - first time) + Canonical.conj (reading - first time)) := by
      rewrite [← traceError]
      ring1
    rewrite [Primitive.displacedPolynomial, Dense.Evaluation.toDense_eval, Evaluation.eval_scale, identity]
    exact (Norm.Bounds.normSq_sub_le_two _ _).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct referenceBound traceBound) (by decide))
  have estimate := sourceCell.integralSample_trace_pullback_le primitive
    (fun time => ⟨map time, 0⟩) (fun time => ⟨tangent time, 0⟩) coordinateInside
    displacementBound remainderBound _ remainderNonnegative movement residual uniform
  have samples : (source.model stage).integralSample = sourceCell.integralSample := by
    change (PathModel.mk (source.model stage).cells).integralSample = _
    rewrite [sourceOriginal]
    exact PathModel.singleton_integralSample sourceCell
  rewrite [samples]
  exact estimate.trans_eq (by
    rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    generalize (1 / 4 : Rational) ^ stage = decay
    ring1)

section

variable {reference : RefinementProgram}
variable (sourceAdmitted : source.Admits first) (referenceAdmitted : reference.Admits second)
variable (map tangent : Rational → Rational) (closed : map 1 = map 0)
variable (inside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ map time ∧ map time ≤ 1)
variable (tangentBound displacementBound remainderBound : Rational)
variable (tangentNonnegative : 0 ≤ tangentBound) (remainderNonnegative : 0 ≤ remainderBound)
variable (tangent_le : ∀ time, 0 ≤ time → time ≤ 1 → tangent time ^ 2 ≤ tangentBound)
variable (displacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
  (map x - map y) ^ 2 ≤ displacementBound * (x - y) ^ 2)
variable (remainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
  (map x - map y - tangent y * (x - y)) ^ 2 ≤ remainderBound * (x - y) ^ 4)
variable (chain : ∀ time, 0 ≤ time → time ≤ 1 →
  first time + Canonical.conj (first time) = second (map time) * (⟨tangent time, 0⟩ : Canonical))

include sourceAdmitted referenceAdmitted closed inside tangentNonnegative remainderNonnegative
include tangent_le displacement remainder chain

/-- Closed actual radius coordinates cancel the same two finite primitive readings of the original complex source trace.

The original source need not be real. Its conjugate trace is estimated from
the actual singleton model; the reference supplies genuine whole-cell
admissions. No zero source program or endpoint-output identity is assumed.
-/
theorem trace_closed_reparameterization_sample_le (stage : Nat) :
    Norm.Basic.normSq ((source.model stage).integralSample +
      Canonical.conj (source.model stage).integralSample) ≤
        quarterRadius (4 * (tangentBound * reference.errorScale + 4 * source.errorScale)) stage := by
  obtain ⟨referenceCell, referenceOriginal, referencePaid⟩ := referenceAdmitted stage
  have estimate := trace_reparameterization_cell_sample_le sourceAdmitted map tangent inside
    tangentBound displacementBound remainderBound tangentNonnegative remainderNonnegative
    tangent_le displacement remainder chain stage referenceCell referenceOriginal referencePaid
  dsimp only at estimate
  rewrite [closed, Gaussian.Basic.sub_self, Gaussian.Basic.zero_sub, Norm.Basic.normSq_neg] at estimate
  exact estimate

/-- Adopt the completed original source and its trace after genuine closed-radius cancellation.

The actual source output and geometric stream remain supplied objects. The
trace is their same-stage geometric sum with conjugation, retained separately;
only comparisons and finite request payments are produced by this adopter.
-/
def trace_closed_reparameterization_outputs_ofObservations
    (sourceGeometric trace : GeometricApproximation) (sourceOutput : CoherentNamed)
    (sourceOriginal : sourceGeometric = source.geometric)
    (traceOriginal : trace = sourceGeometric.add sourceGeometric.conj)
    (outputOriginal : sourceOutput = source.output) :
    Equivalence.NamedEquivalent sourceOutput.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
      Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed trace).name
        (CoherentNamed.Coherence.exact 0).name := by
  let scale := 4 * (tangentBound * reference.errorScale + 4 * source.errorScale)
  have nonnegative : 0 ≤ scale := Arithmetic.mul_nonneg_direct (by decide)
    (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct tangentNonnegative reference.errorScale_nonneg)
      (Arithmetic.mul_nonneg_direct (by decide) source.errorScale_nonneg))
  have paid (stage : Nat) : Norm.Basic.normSq
      (trace.sample stage - (GeometricApproximation.exact 0).sample stage) ≤ quarterRadius scale stage := by
    rewrite [GeometricApproximation.exact_sample, Gaussian.Basic.sub_zero, traceOriginal,
      GeometricApproximation.add_sample, GeometricApproximation.conj_sample, sourceOriginal]
    exact trace_closed_reparameterization_sample_le sourceAdmitted referenceAdmitted map tangent closed inside
      tangentBound displacementBound remainderBound tangentNonnegative remainderNonnegative
      tangent_le displacement remainder chain stage
  let compared := Comparison.geometricNamed_equivalent_of_samples_close trace
    (GeometricApproximation.exact 0) scale nonnegative paid
  exact ⟨Comparison.output_equivalent_geometric_ofObservations source sourceOutput sourceGeometric
    outputOriginal sourceOriginal, compared.trans (geometricExact_equivalent_exact 0)⟩

end

/-- Genuine original source admission pays its imaginary sample against one retained reference primitive.

Only the same original source and reference cells enter the finite
pullback. The true imaginary coefficient chain and map C1 bounds control
the endpoint increment; projecting the original allowance increases no
norm. No angular target program, target admission or source observation
is constructed or assumed by this theorem.
-/
theorem imaginary_reparameterization_cell_sample_le {reference : RefinementProgram}
    (sourceAdmitted : source.Admits first) (map tangent : Rational → Rational)
    (inside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ map time ∧ map time ≤ 1)
    (tangentBound displacementBound remainderBound : Rational)
    (tangentNonnegative : 0 ≤ tangentBound) (remainderNonnegative : 0 ≤ remainderBound)
    (tangent_le : ∀ time, 0 ≤ time → time ≤ 1 → tangent time ^ 2 ≤ tangentBound)
    (displacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (map x - map y) ^ 2 ≤ displacementBound * (x - y) ^ 2)
    (remainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (map x - map y - tangent y * (x - y)) ^ 2 ≤ remainderBound * (x - y) ^ 4)
    (chain : ∀ time, 0 ≤ time → time ≤ 1 →
      (⟨(first time).im, 0⟩ : Canonical) = second (map time) * (⟨tangent time, 0⟩ : Canonical))
    (stage : Nat) (referenceCell : CellModel) (referenceOriginal : (reference.model stage).cells = [referenceCell])
    (referencePaid : ∀ time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq
      (referenceCell.displacement * Evaluation.eval referenceCell.polynomial ⟨time, 0⟩ - second time) ≤
        referenceCell.weightedAllowance) :
    let primitive := DensePrimitive.ofPolynomial (Primitive.displacedPolynomial referenceCell) Primitive.unitBox
    Norm.Basic.normSq (primitive.value.eval (⟨map 1, 0⟩ : Canonical) -
      primitive.value.eval (⟨map 0, 0⟩ : Canonical) -
      (⟨(source.model stage).integralSample.im, 0⟩ : Canonical)) ≤
        quarterRadius (4 * (tangentBound * reference.errorScale + source.errorScale)) stage := by
  obtain ⟨sourceCell, sourceOriginal, sourcePaid⟩ := sourceAdmitted stage
  have allowance (program : RefinementProgram) (cell : CellModel)
      (original : (program.model stage).cells = [cell]) :
      cell.weightedAllowance ≤ quarterRadius program.errorScale stage := by
    have retained := program.modelAllowance_le stage
    change (PathModel.mk (program.model stage).cells).aggregateAllowance ≤ _ at retained
    rewrite [original, PathModel.singleton_aggregateAllowance] at retained
    exact retained
  let primitive := DensePrimitive.ofPolynomial (Primitive.displacedPolynomial referenceCell) Primitive.unitBox
  have coordinateInside (time : Rational) (contained : Primitive.unitInterval.Contains time) :
      Primitive.unitBox.Contains (⟨map time, 0⟩ : Canonical) :=
    ⟨(inside time contained.1 contained.2).1, (inside time contained.1 contained.2).2,
      Basic.le_refl 0, Basic.le_refl 0⟩
  have movement {x y : Rational} (xInside : Primitive.unitInterval.Contains x)
      (yInside : Primitive.unitInterval.Contains y) :
      Norm.Basic.normSq ((⟨map x, 0⟩ : Canonical) - ⟨map y, 0⟩) ≤
        displacementBound * (x - y) ^ 2 := by
    have reading : Norm.Basic.normSq ((⟨map x, 0⟩ : Canonical) - ⟨map y, 0⟩) = (map x - map y) ^ 2 := by
      change (map x - map y) ^ 2 + (0 - 0 : Rational) ^ 2 = _
      ring1
    exact reading.trans_le (displacement x y xInside.1 xInside.2 yInside.1 yInside.2)
  have residual {x y : Rational} (xInside : Primitive.unitInterval.Contains x)
      (yInside : Primitive.unitInterval.Contains y) :
      Norm.Basic.normSq ((⟨map x, 0⟩ : Canonical) - ⟨map y, 0⟩ -
        (⟨tangent y, 0⟩ : Canonical) * ⟨x - y, 0⟩) ≤ remainderBound * (x - y) ^ 4 := by
    have reading : Norm.Basic.normSq ((⟨map x, 0⟩ : Canonical) - ⟨map y, 0⟩ -
        (⟨tangent y, 0⟩ : Canonical) * ⟨x - y, 0⟩) =
        (map x - map y - tangent y * (x - y)) ^ 2 := by
      change (map x - map y - (tangent y * (x - y) - 0 * 0)) ^ 2 +
        (0 - 0 - (tangent y * 0 + 0 * (x - y))) ^ 2 = _
      ring1
    exact reading.trans_le (remainder x y xInside.1 xInside.2 yInside.1 yInside.2)
  have uniform (time : Rational) (contained : Primitive.unitInterval.Contains time) :
      Norm.Basic.normSq ((Primitive.displacedPolynomial referenceCell).eval (⟨map time, 0⟩ : Canonical) *
        (⟨tangent time, 0⟩ : Canonical) -
        (⟨(sourceCell.displacement * Evaluation.eval sourceCell.polynomial ⟨time, 0⟩).im, 0⟩ : Canonical)) ≤
        2 * (tangentBound * quarterRadius reference.errorScale stage + quarterRadius source.errorScale stage) := by
    have mapped := inside time contained.1 contained.2
    have firstPaid := (referencePaid (map time) mapped.1 mapped.2).trans
      (allowance reference referenceCell referenceOriginal)
    have lastPaid := (sourcePaid time contained.1 contained.2).trans (allowance source sourceCell sourceOriginal)
    let reading := sourceCell.displacement * Evaluation.eval sourceCell.polynomial ⟨time, 0⟩
    have projectionBound : Norm.Basic.normSq (⟨(reading - first time).im, 0⟩ : Canonical) ≤
        quarterRadius source.errorScale stage := by
      have projected : Norm.Basic.normSq (⟨(reading - first time).im, 0⟩ : Canonical) ≤
          Norm.Basic.normSq (reading - first time) := by
        change (reading - first time).im ^ 2 + (0 : Rational) ^ 2 ≤
          (reading - first time).re ^ 2 + (reading - first time).im ^ 2
        exact (show (reading - first time).im ^ 2 + (0 : Rational) ^ 2 =
          0 + (reading - first time).im ^ 2 by ring1).trans_le
            (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _) (Basic.le_refl _))
      exact projected.trans lastPaid
    have referenceBound : Norm.Basic.normSq
        ((referenceCell.displacement * Evaluation.eval referenceCell.polynomial ⟨map time, 0⟩ - second (map time)) *
          (⟨tangent time, 0⟩ : Canonical)) ≤ tangentBound * quarterRadius reference.errorScale stage := by
      rewrite [Norm.Basic.normSq_mul]
      have scalar : Norm.Basic.normSq (⟨tangent time, 0⟩ : Canonical) = tangent time ^ 2 := by
        change tangent time ^ 2 + 0 ^ 2 = _
        ring1
      rewrite [scalar]
      exact (show Norm.Basic.normSq
        (referenceCell.displacement * Evaluation.eval referenceCell.polynomial ⟨map time, 0⟩ - second (map time)) *
          tangent time ^ 2 = tangent time ^ 2 * Norm.Basic.normSq
        (referenceCell.displacement * Evaluation.eval referenceCell.polynomial ⟨map time, 0⟩ - second (map time))
        by ring1).trans_le (Arithmetic.mul_le_mul_direct (tangent_le time contained.1 contained.2) firstPaid
          (Norm.Basic.normSq_nonneg _) tangentNonnegative)
    have projectionError : (⟨reading.im, 0⟩ : Canonical) -
        second (map time) * (⟨tangent time, 0⟩ : Canonical) =
        (⟨(reading - first time).im, 0⟩ : Canonical) := by
      rewrite [← chain time contained.1 contained.2]
      apply Canonical.ext
      · rfl
      · change (0 : Rational) - 0 = 0
        ring1
    have identity : referenceCell.displacement * Evaluation.eval referenceCell.polynomial ⟨map time, 0⟩ *
        (⟨tangent time, 0⟩ : Canonical) - (⟨reading.im, 0⟩ : Canonical) =
        (referenceCell.displacement * Evaluation.eval referenceCell.polynomial ⟨map time, 0⟩ - second (map time)) *
          (⟨tangent time, 0⟩ : Canonical) - (⟨(reading - first time).im, 0⟩ : Canonical) := by
      rewrite [← projectionError]
      ring1
    rewrite [Primitive.displacedPolynomial, Dense.Evaluation.toDense_eval, Evaluation.eval_scale, identity]
    exact (Norm.Bounds.normSq_sub_le_two _ _).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct referenceBound projectionBound) (by decide))
  have estimate := sourceCell.integralSample_imaginary_pullback_le primitive
    (fun time => ⟨map time, 0⟩) (fun time => ⟨tangent time, 0⟩) coordinateInside
    displacementBound remainderBound _ remainderNonnegative movement residual uniform
  have samples : (source.model stage).integralSample = sourceCell.integralSample := by
    change (PathModel.mk (source.model stage).cells).integralSample = _
    rewrite [sourceOriginal]
    exact PathModel.singleton_integralSample sourceCell
  rewrite [samples]
  exact estimate.trans_eq (by
    rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    generalize (1 / 4 : Rational) ^ stage = decay
    ring1)

/-- A genuinely admitted coefficient with zero conjugate trace pays that same source sample's trace.

The original source cell supplies its own retained finite reference
primitive. The constant coordinate has zero tangent, displacement and
remainder, so its endpoint values cancel without an auxiliary program or
an assumed integral identity.
-/
theorem trace_zero_sample_le (admitted : source.Admits first)
    (zeroTrace : ∀ time, 0 ≤ time → time ≤ 1 → first time + Canonical.conj (first time) = 0)
    (stage : Nat) :
    Norm.Basic.normSq ((source.model stage).integralSample +
      Canonical.conj (source.model stage).integralSample) ≤ quarterRadius (16 * source.errorScale) stage := by
  obtain ⟨cell, original, paid⟩ := admitted stage
  have retained := trace_reparameterization_cell_sample_le
    (source := source) (first := first) (reference := source) (second := first) admitted
    (fun _ => 0) (fun _ => 0) (fun _ _ _ => ⟨by decide, by decide⟩) 0 0 0
    (by decide) (by decide) (fun _ _ _ => by decide)
    (by
      intro x y _ _ _ _
      rewrite [show (0 - 0 : Rational) ^ 2 = 0 by decide, Fraction.Field.zero_mul_direct]
      exact Basic.le_refl 0)
    (by
      intro x y _ _ _ _
      rewrite [show (0 - 0 - 0 * (x - y) : Rational) ^ 2 = 0 by ring1,
        Fraction.Field.zero_mul_direct]
      exact Basic.le_refl 0)
    (by
      intro time lower upper
      rewrite [zeroTrace time lower upper]
      change 0 = first 0 * (0 : Canonical)
      exact (Gaussian.Basic.mul_zero _).symm) stage cell original paid
  dsimp only at retained
  rewrite [Gaussian.Basic.sub_self, Gaussian.Basic.zero_sub, Norm.Basic.normSq_neg,
    show 4 * ((0 : Rational) * source.errorScale + 4 * source.errorScale) =
      16 * source.errorScale by ring1] at retained
  exact retained

universe u v

/-- Actual heterogeneous source steps telescope their traces against one retained reference primitive.

The original dependent path, each original source program and its genuine
whole-cell admission remain inputs. Actual normalized endpoint laws join
one common finite primitive through every signed or stationary step.
Whole-cell differential identities and C1 bounds supply the local estimates;
no source balance, output relation, count or winding is assumed.
-/
theorem trace_path_sample_le {Point : Type u} {Step : Point → Point → Type v} {Included : Point → Prop}
    {startVertex : Point} {vertices : List Point} (path : Data.List.Path Step Included startVertex vertices)
    (program : ∀ {sourceVertex targetVertex}, Step sourceVertex targetVertex → RefinementProgram)
    (coefficient : ∀ {sourceVertex targetVertex}, Step sourceVertex targetVertex → Rational → Canonical)
    (admitted : ∀ index : Fin vertices.length, (program (path.step index)).Admits (coefficient (path.step index)))
    (coordinate : Point → Rational) (map tangent : Fin vertices.length → Rational → Rational)
    (initial : ∀ index, map index 0 = coordinate (path.sourceIndex index))
    (finish : ∀ index, map index 1 = coordinate (path.targetIndex index))
    (inside : ∀ index time, 0 ≤ time → time ≤ 1 → 0 ≤ map index time ∧ map index time ≤ 1)
    (tangentBound displacementBound remainderBound : Fin vertices.length → Rational)
    (tangent_le : ∀ index time, 0 ≤ time → time ≤ 1 → tangent index time ^ 2 ≤ tangentBound index)
    (displacement : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (map index x - map index y) ^ 2 ≤ displacementBound index * (x - y) ^ 2)
    (remainder : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (map index x - map index y - tangent index y * (x - y)) ^ 2 ≤ remainderBound index * (x - y) ^ 4)
    (reference : RefinementProgram) (referenceCoefficient : Rational → Canonical)
    (chain : ∀ index time, 0 ≤ time → time ≤ 1 →
      coefficient (path.step index) time + Canonical.conj (coefficient (path.step index) time) =
        referenceCoefficient (map index time) * (⟨tangent index time, 0⟩ : Canonical))
    (stage : Nat) (referenceCell : CellModel) (referenceOriginal : (reference.model stage).cells = [referenceCell])
    (referencePaid : ∀ time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq
      (referenceCell.displacement * Evaluation.eval referenceCell.polynomial ⟨time, 0⟩ - referenceCoefficient time) ≤
        referenceCell.weightedAllowance)
    (actual : DensePrimitive (Primitive.displacedPolynomial referenceCell) Primitive.unitBox)
    (actualOriginal : actual =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial referenceCell) Primitive.unitBox) :
    Norm.Basic.normSq
      (actual.value.eval (⟨coordinate path.terminal, 0⟩ : Canonical) -
        actual.value.eval (⟨coordinate startVertex, 0⟩ : Canonical) -
        (Norm.Sum.Basic.gaussianSum (path.readSteps (fun step => ((program step).model stage).integralSample)) +
          Canonical.conj (Norm.Sum.Basic.gaussianSum
            (path.readSteps (fun step => ((program step).model stage).integralSample))))) ≤
      (path.positions.length : Rational) * Algebra.FiniteSum.Rational.Squares.coordinateSum
        (path.positions.map (fun index => quarterRadius
          (4 * (tangentBound index * reference.errorScale + 4 * (program (path.step index)).errorScale)) stage)) := by
  let potential (vertex : Point) : Canonical := actual.value.eval ⟨coordinate vertex, 0⟩
  let sample {sourceVertex targetVertex : Point} (step : Step sourceVertex targetVertex) : Canonical :=
    ((program step).model stage).integralSample
  have originalValue := congrArg
    (fun retained : DensePrimitive (Primitive.displacedPolynomial referenceCell) Primitive.unitBox => retained.value)
    actualOriginal
  have estimate := Norm.Sum.Bounds.normSq_gaussianSum_map_sub_le_sum path.positions
    (fun index => potential (path.targetIndex index) - potential (path.sourceIndex index))
    (fun index => sample (path.step index) + Canonical.conj (sample (path.step index)))
    (fun index => quarterRadius
      (4 * (tangentBound index * reference.errorScale + 4 * (program (path.step index)).errorScale)) stage)
    (by
      intro index _
      have tangentNonnegative := (Arithmetic.sq_nonneg_direct _).trans
        (tangent_le index 0 (by decide) (by decide))
      have remainderNonnegative : 0 ≤ remainderBound index := by
        have paid := remainder index 1 0 (by decide) (by decide) (by decide) (by decide)
        rewrite [show (1 - 0 : Rational) ^ 4 = 1 by decide, Rat.Fraction.Field.mul_one_direct] at paid
        exact (Arithmetic.sq_nonneg_direct _).trans paid
      have localEstimate := trace_reparameterization_cell_sample_le
        (source := program (path.step index)) (first := coefficient (path.step index))
        (second := referenceCoefficient) (reference := reference) (admitted index)
        (map index) (tangent index) (inside index) (tangentBound index)
        (displacementBound index) (remainderBound index) tangentNonnegative remainderNonnegative
        (tangent_le index) (displacement index) (remainder index) (chain index)
        stage referenceCell referenceOriginal referencePaid
      dsimp only at localEstimate
      rewrite [← originalValue, initial index, finish index] at localEstimate
      exact localEstimate)
  have endpointSum : Norm.Sum.Basic.gaussianSum
      (path.positions.map (fun index => potential (path.targetIndex index) - potential (path.sourceIndex index))) =
        potential path.terminal - potential startVertex := by
    rewrite [path.map_positions (fun {sourceVertex targetVertex} _ =>
      potential targetVertex - potential sourceVertex)]
    exact Norm.Sum.Basic.gaussianSum_path_differences potential path
  have conjugateSum : Norm.Sum.Basic.gaussianSum
      (path.positions.map (fun index => Canonical.conj (sample (path.step index)))) =
        Canonical.conj (Norm.Sum.Basic.gaussianSum (path.readSteps sample)) := by
    have mapped := Data.List.Map.map_map Canonical.conj (fun index => sample (path.step index)) path.positions
    exact (congrArg Norm.Sum.Basic.gaussianSum mapped.symm).trans
      ((Norm.Sum.Basic.gaussianSum_conj _).trans
        (congrArg Canonical.conj (congrArg Norm.Sum.Basic.gaussianSum (path.map_positions sample))))
  rewrite [endpointSum, ← Norm.Sum.Basic.gaussianSum_map_add,
    path.map_positions sample, conjugateSum] at estimate
  exact estimate

/-- Adopt completed source and trace observations of the same closed-radius heterogeneous path.

Actual source admissions, differential pullbacks and C1 bounds pay the
ordered finite primitive telescope. Equal normalized endpoint coordinates
cancel only the same retained reference primitive. Both saved whole streams,
the completed source comparison and the literal finite payment remain inputs;
no source head, fold, primitive, program or observer is reconstructed.
-/
def trace_path_outputs_ofObservations {Point : Type u} {Step : Point → Point → Type v} {Included : Point → Prop}
    {startVertex : Point} {vertices : List Point} (path : Data.List.Path Step Included startVertex vertices)
    (program : ∀ {sourceVertex targetVertex}, Step sourceVertex targetVertex → RefinementProgram)
    (coefficient : ∀ {sourceVertex targetVertex}, Step sourceVertex targetVertex → Rational → Canonical)
    (admitted : ∀ index : Fin vertices.length, (program (path.step index)).Admits (coefficient (path.step index)))
    (coordinate : Point → Rational) (map tangent : Fin vertices.length → Rational → Rational)
    (initial : ∀ index, map index 0 = coordinate (path.sourceIndex index))
    (finish : ∀ index, map index 1 = coordinate (path.targetIndex index))
    (inside : ∀ index time, 0 ≤ time → time ≤ 1 → 0 ≤ map index time ∧ map index time ≤ 1)
    (tangentBound displacementBound remainderBound : Fin vertices.length → Rational)
    (tangent_le : ∀ index time, 0 ≤ time → time ≤ 1 → tangent index time ^ 2 ≤ tangentBound index)
    (displacement : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (map index x - map index y) ^ 2 ≤ displacementBound index * (x - y) ^ 2)
    (remainder : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (map index x - map index y - tangent index y * (x - y)) ^ 2 ≤ remainderBound index * (x - y) ^ 4)
    (reference : RefinementProgram) (referenceCoefficient : Rational → Canonical)
    (chain : ∀ index time, 0 ≤ time → time ≤ 1 →
      coefficient (path.step index) time + Canonical.conj (coefficient (path.step index) time) =
        referenceCoefficient (map index time) * (⟨tangent index time, 0⟩ : Canonical))
    (sameCoordinate : coordinate path.terminal = coordinate startVertex)
    (referenceAdmitted : reference.Admits referenceCoefficient)
    (referenceCell : Nat → CellModel)
    (referenceOriginal : ∀ stage, (reference.model stage).cells = [referenceCell stage])
    (actual : ∀ stage, DensePrimitive (Primitive.displacedPolynomial (referenceCell stage)) Primitive.unitBox)
    (actualOriginal : ∀ stage, actual stage =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial (referenceCell stage)) Primitive.unitBox)
    (sourceGeometric trace : GeometricApproximation) (sourceOutput : CoherentNamed)
    (sourceOriginal : sourceGeometric = geometricSum (path.readSteps program))
    (sourceComparison : Equivalence.NamedEquivalent sourceOutput.name
      (PeriodMatrix.geometricNamed sourceGeometric).name)
    (traceOriginal : trace = sourceGeometric.add sourceGeometric.conj)
    (payment : Rational)
    (paymentOriginal : payment = (path.positions.length : Rational) *
      Squares.coordinateSum (path.positions.map (fun index =>
        4 * (tangentBound index * reference.errorScale + 4 * (program (path.step index)).errorScale)))) :
    Equivalence.NamedEquivalent sourceOutput.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
      Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed trace).name
        (CoherentNamed.Coherence.exact 0).name := by
  let budget := fun index => 4 * (tangentBound index * reference.errorScale +
    4 * (program (path.step index)).errorScale)
  have nonnegative : 0 ≤ payment := by
    rewrite [paymentOriginal]
    exact Arithmetic.mul_nonneg_direct
      (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _))
      (Squares.coordinateSum_map_nonnegative _ _ (by
        intro index _
        have tangentNonnegative := (Arithmetic.sq_nonneg_direct _).trans
          (tangent_le index 0 (by decide) (by decide))
        exact Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 4)
          (Arithmetic.add_le_add_direct
            (Arithmetic.mul_nonneg_direct tangentNonnegative reference.errorScale_nonneg)
            (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 4)
              (program (path.step index)).errorScale_nonneg))))
  have samples (stage : Nat) : Norm.Basic.normSq
      (trace.sample stage - (GeometricApproximation.exact 0).sample stage) ≤ quarterRadius payment stage := by
    have retained := trace_path_sample_le path program coefficient admitted coordinate map tangent
      initial finish inside
      tangentBound displacementBound remainderBound tangent_le displacement remainder
      reference referenceCoefficient chain
      stage (referenceCell stage) (referenceOriginal stage) (by
        intro time lower upper
        have paid := referenceAdmitted.cellOfModel_paid stage (reference.model stage) rfl time lower upper
        rewrite [referenceAdmitted.cellOfModel_eq stage (reference.model stage) rfl
          (referenceCell stage) (referenceOriginal stage)] at paid
        exact paid) (actual stage) (actualOriginal stage)
    rewrite [sameCoordinate, Gaussian.Basic.sub_self, Gaussian.Basic.zero_sub, Norm.Basic.normSq_neg] at retained
    have sourceSample : sourceGeometric.sample stage = Norm.Sum.Basic.gaussianSum
        (path.readSteps (fun step => ((program step).model stage).integralSample)) := by
      rewrite [sourceOriginal, geometricSum_sample_eq_gaussianSum,
        path.map_readSteps program (fun original => (original.model stage).integralSample)]
      rfl
    have decay : Squares.coordinateSum
        (path.positions.map (fun index => quarterRadius (budget index) stage)) =
        Squares.coordinateSum (path.positions.map budget) * (1 / 4 : Rational) ^ stage := by
      have pointwise := Algebra.FiniteSum.Fin.sumFin_congr (fun index : Fin path.positions.length =>
        quarterRadius_eq_mul_pow (budget (path.positions[index.val]'index.isLt)) stage)
      exact (Squares.coordinateSum_map_eq_sumFin _ _).trans (pointwise.trans
        ((Algebra.FiniteSum.Fin.sumFin_mul_right _ _).trans
          (congrArg (fun amount : Rational => amount * (1 / 4 : Rational) ^ stage)
            (Squares.coordinateSum_map_eq_sumFin path.positions budget).symm)))
    rewrite [traceOriginal, GeometricApproximation.add_sample, GeometricApproximation.conj_sample,
      GeometricApproximation.exact_sample, Gaussian.Basic.sub_zero, sourceSample]
    exact retained.trans_eq (by
      rewrite [paymentOriginal]
      change _ * Squares.coordinateSum
        (path.positions.map (fun index => quarterRadius (budget index) stage)) = _
      rewrite [decay, quarterRadius_eq_mul_pow]
      exact (Fraction.Field.mul_assoc _ _ _).symm)
  let compared := Comparison.geometricNamed_equivalent_of_samples_close trace (GeometricApproximation.exact 0)
    payment nonnegative samples
  exact ⟨sourceComparison, compared.trans (geometricExact_equivalent_exact 0)⟩

section TraceIntervals

variable {Point : Type u} {Step : Point → Point → Type v} {Included : Point → Prop}
variable {startVertex : Point} {vertices : List Point}
variable (path : Data.List.Path Step Included startVertex vertices)
variable (program : ∀ {sourceVertex targetVertex}, Step sourceVertex targetVertex → RefinementProgram)
variable (coefficient : ∀ {sourceVertex targetVertex}, Step sourceVertex targetVertex → Rational → Canonical)
variable (admitted : ∀ index : Fin vertices.length, (program (path.step index)).Admits (coefficient (path.step index)))
variable (coordinate : Point → Rational) (map tangent : Fin vertices.length → Rational → Rational)
variable (initial : ∀ index, map index 0 = coordinate (path.sourceIndex index))
variable (finish : ∀ index, map index 1 = coordinate (path.targetIndex index))
variable (inside : ∀ index time, 0 ≤ time → time ≤ 1 → 0 ≤ map index time ∧ map index time ≤ 1)
variable (tangentBound displacementBound remainderBound : Fin vertices.length → Rational)
variable (tangent_le : ∀ index time, 0 ≤ time → time ≤ 1 → tangent index time ^ 2 ≤ tangentBound index)
variable (displacement : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
  (map index x - map index y) ^ 2 ≤ displacementBound index * (x - y) ^ 2)
variable (remainder : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
  (map index x - map index y - tangent index y * (x - y)) ^ 2 ≤ remainderBound index * (x - y) ^ 4)
variable (reference : RefinementProgram) (referenceCoefficient : Rational → Canonical)
variable (chain : ∀ index time, 0 ≤ time → time ≤ 1 →
  coefficient (path.step index) time + Canonical.conj (coefficient (path.step index) time) =
    referenceCoefficient (map index time) * (⟨tangent index time, 0⟩ : Canonical))
variable (targetAdmitted : target.Admits second)
variable (targetMap targetTangent : Rational → Rational)
variable (targetInitial : targetMap 0 = coordinate startVertex)
variable (targetFinish : targetMap 1 = coordinate path.terminal)
variable (targetInside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ targetMap time ∧ targetMap time ≤ 1)
variable (targetTangentBound targetDisplacementBound targetRemainderBound : Rational)
variable (targetTangent_le : ∀ time, 0 ≤ time → time ≤ 1 → targetTangent time ^ 2 ≤ targetTangentBound)
variable (targetDisplacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
  (targetMap x - targetMap y) ^ 2 ≤ targetDisplacementBound * (x - y) ^ 2)
variable (targetRemainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
  (targetMap x - targetMap y - targetTangent y * (x - y)) ^ 2 ≤ targetRemainderBound * (x - y) ^ 4)
variable (targetChain : ∀ time, 0 ≤ time → time ≤ 1 →
  second time = referenceCoefficient (targetMap time) * (⟨targetTangent time, 0⟩ : Canonical))

include admitted initial finish inside tangent_le displacement remainder chain targetAdmitted
  targetInitial targetFinish targetInside targetTangent_le targetDisplacement targetRemainder targetChain

/-- A heterogeneous trace telescope compares to a genuine endpoint pullback through the same finite primitive.

The target map has the actual normalized source-path endpoints. Both sets
of admissions and whole-cell C1 bounds pay their own finite errors; the
supplied original reference cell and primitive are shared without replay.
No equality of endpoint radii, source outputs or winding counts is assumed.
-/
theorem trace_path_interval_sample_le (stage : Nat) (referenceCell : CellModel)
    (referenceOriginal : (reference.model stage).cells = [referenceCell])
    (referencePaid : ∀ time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq
      (referenceCell.displacement * Evaluation.eval referenceCell.polynomial ⟨time, 0⟩ - referenceCoefficient time) ≤
        referenceCell.weightedAllowance)
    (actual : DensePrimitive (Primitive.displacedPolynomial referenceCell) Primitive.unitBox)
    (actualOriginal : actual =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial referenceCell) Primitive.unitBox) :
    Norm.Basic.normSq
      ((Norm.Sum.Basic.gaussianSum (path.readSteps (fun step => ((program step).model stage).integralSample)) +
        Canonical.conj (Norm.Sum.Basic.gaussianSum
          (path.readSteps (fun step => ((program step).model stage).integralSample)))) -
        (target.model stage).integralSample) ≤
      2 * ((path.positions.length : Rational) * Squares.coordinateSum
        (path.positions.map (fun index => quarterRadius
          (4 * (tangentBound index * reference.errorScale + 4 * (program (path.step index)).errorScale)) stage)) +
          quarterRadius (4 * (targetTangentBound * reference.errorScale + target.errorScale)) stage) := by
  have firstPaid := trace_path_sample_le path program coefficient admitted coordinate map tangent initial finish inside
    tangentBound displacementBound remainderBound tangent_le displacement remainder reference referenceCoefficient chain
    stage referenceCell referenceOriginal referencePaid actual actualOriginal
  have tangentNonnegative := (Arithmetic.sq_nonneg_direct _).trans
    (targetTangent_le 0 (by decide) (by decide))
  have remainderNonnegative : 0 ≤ targetRemainderBound := by
    have paid := targetRemainder 1 0 (by decide) (by decide) (by decide) (by decide)
    rewrite [show (1 - 0 : Rational) ^ 4 = 1 by decide, Rat.Fraction.Field.mul_one_direct] at paid
    exact (Arithmetic.sq_nonneg_direct _).trans paid
  have lastPaid := reparameterization_cell_sample_le (source := reference) targetAdmitted
    targetMap targetTangent targetInside targetTangentBound targetDisplacementBound targetRemainderBound
    tangentNonnegative remainderNonnegative targetTangent_le targetDisplacement targetRemainder
    targetChain stage referenceCell referenceOriginal referencePaid
  dsimp only at lastPaid
  have originalValue := congrArg
    (fun retained : DensePrimitive (Primitive.displacedPolynomial referenceCell) Primitive.unitBox => retained.value)
    actualOriginal
  rewrite [← originalValue, targetInitial, targetFinish] at lastPaid
  let increment := actual.value.eval (⟨coordinate path.terminal, 0⟩ : Canonical) -
    actual.value.eval (⟨coordinate startVertex, 0⟩ : Canonical)
  let sourceTrace := Norm.Sum.Basic.gaussianSum
    (path.readSteps (fun step => ((program step).model stage).integralSample)) + Canonical.conj
      (Norm.Sum.Basic.gaussianSum (path.readSteps (fun step => ((program step).model stage).integralSample)))
  have reversed := (Norm.Bounds.normSq_sub_symm sourceTrace increment).trans_le firstPaid
  exact (Norm.Bounds.normSq_sub_le_via sourceTrace increment _).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct reversed lastPaid)
      (by decide : (0 : Rational) ≤ 2))

/-- Compare saved trace and endpoint-program observations using their genuine shared primitive telescope.

Both original whole geometric streams and completed source/target
controllers remain supplied caches. The literal finite payment is adopted
once outside stage callbacks. The target is admitted independently from its
actual coefficient and bounds; no desired trace/output relation is an input.
-/
def trace_path_interval_outputs_ofObservations (referenceAdmitted : reference.Admits referenceCoefficient)
    (referenceCell : Nat → CellModel)
    (referenceOriginal : ∀ stage, (reference.model stage).cells = [referenceCell stage])
    (actual : ∀ stage, DensePrimitive (Primitive.displacedPolynomial (referenceCell stage)) Primitive.unitBox)
    (actualOriginal : ∀ stage, actual stage =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial (referenceCell stage)) Primitive.unitBox)
    (sourceGeometric targetGeometric trace : GeometricApproximation) (sourceOutput targetOutput : CoherentNamed)
    (sourceOriginal : sourceGeometric = geometricSum (path.readSteps program))
    (targetOriginal : targetGeometric = target.geometric)
    (sourceComparison : Equivalence.NamedEquivalent sourceOutput.name
      (PeriodMatrix.geometricNamed sourceGeometric).name)
    (targetOutputOriginal : targetOutput = target.output)
    (targetComparison : Equivalence.NamedEquivalent targetOutput.name
      (PeriodMatrix.geometricNamed targetGeometric).name)
    (targetComparisonOriginal : targetComparison = Comparison.output_equivalent_geometric_ofObservations
      target targetOutput targetGeometric targetOutputOriginal targetOriginal)
    (traceOriginal : trace = sourceGeometric.add sourceGeometric.conj)
    (payment : Rational)
    (paymentOriginal : payment = (path.positions.length : Rational) *
      Squares.coordinateSum (path.positions.map (fun index =>
        4 * (tangentBound index * reference.errorScale + 4 * (program (path.step index)).errorScale)))) :
    Equivalence.NamedEquivalent sourceOutput.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
      Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed trace).name targetOutput.name := by
  let budget := fun index => 4 * (tangentBound index * reference.errorScale +
    4 * (program (path.step index)).errorScale)
  have nonnegative : 0 ≤ payment := by
    rewrite [paymentOriginal]
    exact Arithmetic.mul_nonneg_direct
      (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _))
      (Squares.coordinateSum_map_nonnegative _ _ (by
        intro index _
        have positive := (Arithmetic.sq_nonneg_direct _).trans
          (tangent_le index 0 (by decide) (by decide))
        exact Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 4)
          (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct positive reference.errorScale_nonneg)
            (Arithmetic.mul_nonneg_direct (by decide) (program (path.step index)).errorScale_nonneg))))
  let targetBudget := 4 * (targetTangentBound * reference.errorScale + target.errorScale)
  have targetNonnegative : 0 ≤ targetBudget := Arithmetic.mul_nonneg_direct (by decide)
    (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct
      ((Arithmetic.sq_nonneg_direct _).trans (targetTangent_le 0 (by decide) (by decide)))
      reference.errorScale_nonneg) target.errorScale_nonneg)
  have samples (stage : Nat) : Norm.Basic.normSq (trace.sample stage - targetGeometric.sample stage) ≤
      quarterRadius (2 * (payment + targetBudget)) stage := by
    have retained := trace_path_interval_sample_le path program coefficient admitted coordinate map tangent
      initial finish inside tangentBound displacementBound remainderBound tangent_le displacement remainder
      reference referenceCoefficient chain targetAdmitted targetMap targetTangent targetInitial targetFinish
      targetInside
      targetTangentBound targetDisplacementBound targetRemainderBound targetTangent_le targetDisplacement
      targetRemainder targetChain stage (referenceCell stage) (referenceOriginal stage) (by
        intro time lower upper
        have paid := referenceAdmitted.cellOfModel_paid stage (reference.model stage) rfl time lower upper
        rewrite [referenceAdmitted.cellOfModel_eq stage (reference.model stage) rfl
          (referenceCell stage) (referenceOriginal stage)] at paid
        exact paid) (actual stage) (actualOriginal stage)
    have sourceSample : sourceGeometric.sample stage = Norm.Sum.Basic.gaussianSum
        (path.readSteps (fun step => ((program step).model stage).integralSample)) := by
      rewrite [sourceOriginal, geometricSum_sample_eq_gaussianSum,
        path.map_readSteps program (fun original => (original.model stage).integralSample)]
      rfl
    have decay : Squares.coordinateSum (path.positions.map (fun index => quarterRadius (budget index) stage)) =
        Squares.coordinateSum (path.positions.map budget) * (1 / 4 : Rational) ^ stage := by
      have pointwise := Algebra.FiniteSum.Fin.sumFin_congr (fun index : Fin path.positions.length =>
        quarterRadius_eq_mul_pow (budget (path.positions[index.val]'index.isLt)) stage)
      exact (Squares.coordinateSum_map_eq_sumFin _ _).trans (pointwise.trans
        ((Algebra.FiniteSum.Fin.sumFin_mul_right _ _).trans
          (congrArg (fun amount : Rational => amount * (1 / 4 : Rational) ^ stage)
            (Squares.coordinateSum_map_eq_sumFin path.positions budget).symm)))
    rewrite [traceOriginal, GeometricApproximation.add_sample, GeometricApproximation.conj_sample,
      sourceSample, targetOriginal]
    exact retained.trans_eq (by
      change 2 * ((path.positions.length : Rational) *
        Squares.coordinateSum (path.positions.map (fun index => quarterRadius (budget index) stage)) +
          quarterRadius targetBudget stage) = _
      rewrite [decay, paymentOriginal, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
      generalize (1 / 4 : Rational) ^ stage = amount
      ring1)
  let compared := Comparison.geometricNamed_equivalent_of_samples_close trace targetGeometric
    (2 * (payment + targetBudget)) (Arithmetic.mul_nonneg_direct (by decide)
      (Arithmetic.add_le_add_direct nonnegative targetNonnegative)) samples
  let retained := Eq.ndrec (motive := fun _ => Equivalence.NamedEquivalent targetOutput.name
    (PeriodMatrix.geometricNamed targetGeometric).name) targetComparison targetComparisonOriginal
  exact ⟨sourceComparison, compared.trans retained.symm⟩

end TraceIntervals

section ImaginaryPairs

variable {reference : RefinementProgram} {referenceCoefficient : Rational → Canonical}
variable (sourceAdmitted : source.Admits first) (targetAdmitted : target.Admits second)
variable (sourceMap sourceTangent targetMap targetTangent : Rational → Rational)
variable (initial : sourceMap 0 = targetMap 0) (terminal : sourceMap 1 = targetMap 1)
variable (sourceInside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ sourceMap time ∧ sourceMap time ≤ 1)
variable (targetInside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ targetMap time ∧ targetMap time ≤ 1)
variable (sourceTangentBound sourceDisplacementBound sourceRemainderBound : Rational)
variable (targetTangentBound targetDisplacementBound targetRemainderBound : Rational)
variable (sourceTangentNonnegative : 0 ≤ sourceTangentBound) (sourceRemainderNonnegative : 0 ≤ sourceRemainderBound)
variable (targetTangentNonnegative : 0 ≤ targetTangentBound) (targetRemainderNonnegative : 0 ≤ targetRemainderBound)
variable (sourceTangent_le : ∀ time, 0 ≤ time → time ≤ 1 → sourceTangent time ^ 2 ≤ sourceTangentBound)
variable (targetTangent_le : ∀ time, 0 ≤ time → time ≤ 1 → targetTangent time ^ 2 ≤ targetTangentBound)
variable (sourceDisplacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
  (sourceMap x - sourceMap y) ^ 2 ≤ sourceDisplacementBound * (x - y) ^ 2)
variable (targetDisplacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
  (targetMap x - targetMap y) ^ 2 ≤ targetDisplacementBound * (x - y) ^ 2)
variable (sourceRemainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
  (sourceMap x - sourceMap y - sourceTangent y * (x - y)) ^ 2 ≤ sourceRemainderBound * (x - y) ^ 4)
variable (targetRemainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
  (targetMap x - targetMap y - targetTangent y * (x - y)) ^ 2 ≤ targetRemainderBound * (x - y) ^ 4)
variable (sourceChain : ∀ time, 0 ≤ time → time ≤ 1 →
  (⟨(first time).im, 0⟩ : Canonical) = referenceCoefficient (sourceMap time) * (⟨sourceTangent time, 0⟩ : Canonical))
variable (targetChain : ∀ time, 0 ≤ time → time ≤ 1 →
  second time = referenceCoefficient (targetMap time) * (⟨targetTangent time, 0⟩ : Canonical))

include sourceAdmitted targetAdmitted initial terminal sourceInside targetInside
  sourceTangentNonnegative sourceRemainderNonnegative targetTangentNonnegative targetRemainderNonnegative
  sourceTangent_le targetTangent_le sourceDisplacement targetDisplacement sourceRemainder targetRemainder
  sourceChain targetChain

/-- Genuine imaginary and ordinary pullbacks compare through one retained common reference-cell primitive.

The complex source keeps its actual cell and imaginary projection. Both
true coefficient chains and C1 bounds refer to the same reference cell;
actual map endpoints cancel its two primitive readings. Signed and
stationary maps require no inverse or new angular source program.
-/
theorem imaginary_pair_cell_sample_le (stage : Nat) (cell : CellModel)
    (original : (reference.model stage).cells = [cell])
    (paid : ∀ time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq
      (cell.displacement * Evaluation.eval cell.polynomial ⟨time, 0⟩ - referenceCoefficient time) ≤
        cell.weightedAllowance) :
    Norm.Basic.normSq ((⟨(source.model stage).integralSample.im, 0⟩ : Canonical) -
      (target.model stage).integralSample) ≤
        quarterRadius (8 * ((sourceTangentBound + targetTangentBound) * reference.errorScale +
          source.errorScale + target.errorScale)) stage := by
  have firstPaid := sourceAdmitted.imaginary_reparameterization_cell_sample_le
    (reference := reference) sourceMap sourceTangent sourceInside
    sourceTangentBound sourceDisplacementBound sourceRemainderBound
    sourceTangentNonnegative sourceRemainderNonnegative sourceTangent_le sourceDisplacement sourceRemainder
    sourceChain stage cell original paid
  have lastPaid := reparameterization_cell_sample_le (source := reference) targetAdmitted
    targetMap targetTangent targetInside targetTangentBound targetDisplacementBound targetRemainderBound
    targetTangentNonnegative targetRemainderNonnegative targetTangent_le targetDisplacement targetRemainder
    targetChain stage cell original paid
  dsimp only at firstPaid lastPaid
  rewrite [initial, terminal] at firstPaid
  let primitive := DensePrimitive.ofPolynomial (Primitive.displacedPolynomial cell) Primitive.unitBox
  let increment := primitive.value.eval (⟨targetMap 1, 0⟩ : Canonical) -
    primitive.value.eval (⟨targetMap 0, 0⟩ : Canonical)
  change Norm.Basic.normSq (increment - (⟨(source.model stage).integralSample.im, 0⟩ : Canonical)) ≤ _ at firstPaid
  change Norm.Basic.normSq (increment - (target.model stage).integralSample) ≤ _ at lastPaid
  have reversed := (Norm.Bounds.normSq_sub_symm
    (⟨(source.model stage).integralSample.im, 0⟩ : Canonical) increment).trans_le firstPaid
  exact ((Norm.Bounds.normSq_sub_le_via _ increment _).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct reversed lastPaid)
      (by decide : (0 : Rational) ≤ 2))).trans_eq (by
        rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
        generalize (1 / 4 : Rational) ^ stage = decay
        ring1)

/-- Adopt the original projected source and supplied target head through their genuine shared primitive estimate.

The actual common admission supplies one reference cell for both finite
estimates. Both original geometric streams, the same source projection
and the completed original target controller are retained. No source
model, head, whole fold, projected program or FTC factory executes here.
-/
def imaginary_pair_outputs_ofObservations (referenceAdmitted : reference.Admits referenceCoefficient)
    (sourceGeometric targetGeometric projected : GeometricApproximation) (targetOutput : CoherentNamed)
    (sourceOriginal : sourceGeometric = source.geometric) (targetOriginal : targetGeometric = target.geometric)
    (projectionOriginal : projected = (GeometricApproximation.exact Constants.inverseTwoI).mul
      (sourceGeometric.sub sourceGeometric.conj)) (targetOutputOriginal : targetOutput = target.output)
    (targetComparison : Equivalence.NamedEquivalent targetOutput.name
      (PeriodMatrix.geometricNamed targetGeometric).name)
    (targetComparisonOriginal : targetComparison = Comparison.output_equivalent_geometric_ofObservations
      target targetOutput targetGeometric targetOutputOriginal targetOriginal) :
    Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed projected).name targetOutput.name := by
  let scale := 8 * ((sourceTangentBound + targetTangentBound) * reference.errorScale +
    source.errorScale + target.errorScale)
  have nonnegative : 0 ≤ scale := Arithmetic.mul_nonneg_direct (by decide)
    (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct
      (Arithmetic.add_le_add_direct sourceTangentNonnegative targetTangentNonnegative) reference.errorScale_nonneg)
      source.errorScale_nonneg) target.errorScale_nonneg)
  have samples (stage : Nat) : Norm.Basic.normSq (projected.sample stage - targetGeometric.sample stage) ≤
      quarterRadius scale stage := by
    rewrite [projectionOriginal, GeometricApproximation.mul_sample, GeometricApproximation.exact_sample,
      GeometricApproximation.sub_sample, GeometricApproximation.conj_sample,
      Constants.inverseTwoI_conjugate_difference, sourceOriginal, targetOriginal]
    obtain ⟨cell, original, paid⟩ := referenceAdmitted stage
    exact imaginary_pair_cell_sample_le sourceAdmitted targetAdmitted
      sourceMap sourceTangent targetMap targetTangent initial terminal sourceInside targetInside
      sourceTangentBound sourceDisplacementBound sourceRemainderBound
      targetTangentBound targetDisplacementBound targetRemainderBound
      sourceTangentNonnegative sourceRemainderNonnegative targetTangentNonnegative targetRemainderNonnegative
      sourceTangent_le targetTangent_le sourceDisplacement targetDisplacement sourceRemainder targetRemainder
      sourceChain targetChain stage cell original paid
  let actual := Eq.ndrec (motive := fun _ => Equivalence.NamedEquivalent targetOutput.name
    (PeriodMatrix.geometricNamed targetGeometric).name) targetComparison targetComparisonOriginal
  exact (Comparison.geometricNamed_equivalent_of_samples_close
    projected targetGeometric scale nonnegative samples).trans actual.symm

end ImaginaryPairs

section ImaginaryWords

/-- Same-stage local projected discrepancies pay their actual ordered heterogeneous finite sum. -/
private theorem imaginary_word_models_le {Item : Type} (items : List Item)
    (programs compared : Item → RefinementProgram) (budget : Item → Rational)
    (paid : ∀ item ∈ items, ∀ stage, Norm.Basic.normSq
      ((⟨((programs item).model stage).integralSample.im, 0⟩ : Canonical) -
        ((compared item).model stage).integralSample) ≤ quarterRadius (budget item) stage) (stage : Nat) :
    Norm.Basic.normSq ((⟨(Norm.Sum.Basic.gaussianSum (items.map
      (fun item => ((programs item).model stage).integralSample))).im, 0⟩ : Canonical) -
        Norm.Sum.Basic.gaussianSum (items.map (fun item => ((compared item).model stage).integralSample))) ≤
      quarterRadius ((items.length : Rational) * Squares.coordinateSum (items.map budget)) stage := by
  have estimate := Norm.Sum.Bounds.normSq_gaussianSum_map_sub_le_sum items
    (fun item => (⟨((programs item).model stage).integralSample.im, 0⟩ : Canonical))
    (fun item => ((compared item).model stage).integralSample)
    (fun item => quarterRadius (budget item) stage) (fun item member => paid item member stage)
  have projection : Norm.Sum.Basic.gaussianSum (items.map
      (fun item => (⟨((programs item).model stage).integralSample.im, 0⟩ : Canonical))) =
        (⟨(Norm.Sum.Basic.gaussianSum (items.map
          (fun item => ((programs item).model stage).integralSample))).im, 0⟩ : Canonical) :=
    (congrArg Norm.Sum.Basic.gaussianSum (Data.List.Map.map_map (fun value : Canonical => (⟨value.im, 0⟩ : Canonical))
      (fun item => ((programs item).model stage).integralSample) items).symm).trans
        (Norm.Sum.Basic.gaussianSum_imaginary _)
  have decay : Squares.coordinateSum (items.map (fun item => quarterRadius (budget item) stage)) =
      Squares.coordinateSum (items.map budget) * (1 / 4 : Rational) ^ stage := by
    have pointwise := Algebra.FiniteSum.Fin.sumFin_congr (fun index : Fin items.length =>
      quarterRadius_eq_mul_pow (budget (items[index.val]'index.isLt)) stage)
    exact (Squares.coordinateSum_map_eq_sumFin _ _).trans (pointwise.trans
      ((Algebra.FiniteSum.Fin.sumFin_mul_right _ _).trans
        (congrArg (fun amount : Rational => amount * (1 / 4 : Rational) ^ stage)
          (Squares.coordinateSum_map_eq_sumFin items budget).symm)))
  rewrite [projection] at estimate
  exact estimate.trans_eq (by
    rewrite [decay, quarterRadius_eq_mul_pow]
    exact (Fraction.Field.mul_assoc _ _ _).symm)

/-- A genuine finite sum of nonnegative local projected budgets is nonnegative. -/
private theorem imaginary_word_budget_nonnegative {Item : Type} (items : List Item) (budget : Item → Rational)
    (nonnegative : ∀ item ∈ items, 0 ≤ budget item) :
    0 ≤ (items.length : Rational) * Squares.coordinateSum (items.map budget) :=
  Arithmetic.mul_nonneg_direct (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _))
    (Squares.coordinateSum_map_nonnegative _ _ nonnegative)

/-- Shared observed-word branch adopts the saved source and target banks after a genuine finite sample estimate. -/
private def observed_imaginary_word {Item : Type} (items : List Item)
    (programs compared : Item → RefinementProgram) (payment : Rational) (nonnegative : 0 ≤ payment)
    (paid : ∀ stage, Norm.Basic.normSq ((⟨(Norm.Sum.Basic.gaussianSum (items.map
      (fun item => ((programs item).model stage).integralSample))).im, 0⟩ : Canonical) -
        Norm.Sum.Basic.gaussianSum (items.map (fun item => ((compared item).model stage).integralSample))) ≤
      quarterRadius payment stage)
    (sourceGeometric targetGeometric projected : GeometricApproximation) (sourceOutput : CoherentNamed)
    (sourceOriginal : sourceGeometric = geometricSum (items.map programs))
    (targetOriginal : targetGeometric = geometricSum (items.map compared))
    (projectionOriginal : projected = (GeometricApproximation.exact Constants.inverseTwoI).mul
      (sourceGeometric.sub sourceGeometric.conj))
    (sourceComparison : Equivalence.NamedEquivalent sourceOutput.name
      (PeriodMatrix.geometricNamed sourceGeometric).name)
    (heads : Item → CoherentNamed) (headsOriginal : ∀ item, heads item = (compared item).output)
    (targetOutput : CoherentNamed) (targetOutputOriginal : targetOutput = outputSum (items.map compared)) :
    Equivalence.NamedEquivalent sourceOutput.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
      Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed projected).name targetOutput.name := by
  have samples (stage : Nat) : Norm.Basic.normSq (projected.sample stage - targetGeometric.sample stage) ≤
      quarterRadius payment stage := by
    rewrite [projectionOriginal, GeometricApproximation.mul_sample, GeometricApproximation.exact_sample,
      GeometricApproximation.sub_sample, GeometricApproximation.conj_sample,
      Constants.inverseTwoI_conjugate_difference, sourceOriginal, targetOriginal,
      geometricSum_sample_eq_gaussianSum, geometricSum_sample_eq_gaussianSum,
      Data.List.Map.map_map, Data.List.Map.map_map]
    exact paid stage
  let comparison := Comparison.geometricNamed_equivalent_of_samples_close
    projected targetGeometric payment nonnegative samples
  let targetComparison := outputSum_equivalent_geometricSum_ofObservations
    compared heads headsOriginal items targetOutput targetGeometric targetOutputOriginal targetOriginal
  exact ⟨sourceComparison, comparison.trans targetComparison.symm⟩

/-- Genuine heterogeneous original admissions compare the same supplied word projection and target observations.

Every occurrence retains its actual programs and physical coefficients;
its true imaginary coefficient identity derives the finite discrepancy.
The supplied source comparison, target heads and both whole streams/folds
stay original. One shared observed-word branch constructs only the missing
comparison and proper-tail normalizations, with no source/head/full-fold
or FTC replay and no source-period or count premise.
-/
def imaginary_word_outputs_ofObservations {Item : Type} (items : List Item)
    (programs compared : Item → RefinementProgram) (coefficients targets : Item → Rational → Canonical)
    (admitted : ∀ item ∈ items, (programs item).Admits (coefficients item))
    (targetAdmitted : ∀ item ∈ items, (compared item).Admits (targets item))
    (chain : ∀ item ∈ items, ∀ time, 0 ≤ time → time ≤ 1 →
      targets item time = (⟨(coefficients item time).im, 0⟩ : Canonical))
    (sourceGeometric targetGeometric projected : GeometricApproximation) (sourceOutput : CoherentNamed)
    (sourceOriginal : sourceGeometric = geometricSum (items.map programs))
    (targetOriginal : targetGeometric = geometricSum (items.map compared))
    (projectionOriginal : projected = (GeometricApproximation.exact Constants.inverseTwoI).mul
      (sourceGeometric.sub sourceGeometric.conj))
    (sourceComparison : Equivalence.NamedEquivalent sourceOutput.name
      (PeriodMatrix.geometricNamed sourceGeometric).name)
    (heads : Item → CoherentNamed) (headsOriginal : ∀ item, heads item = (compared item).output)
    (targetOutput : CoherentNamed) (targetOutputOriginal : targetOutput = outputSum (items.map compared)) :
    Equivalence.NamedEquivalent sourceOutput.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
      Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed projected).name targetOutput.name := by
  let budget := fun item => 4 * ((compared item).errorScale + (programs item).errorScale)
  let payment := (items.length : Rational) * Squares.coordinateSum (items.map budget)
  have nonnegative : 0 ≤ payment := imaginary_word_budget_nonnegative items budget (by
    intro item _
    exact Arithmetic.mul_nonneg_direct (by decide)
      (Arithmetic.add_le_add_direct (compared item).errorScale_nonneg (programs item).errorScale_nonneg))
  have paid := imaginary_word_models_le items programs compared budget (by
    intro item member stage
    exact (Norm.Bounds.normSq_sub_symm _ _).trans_le
      (imaginary_sample_le (admitted item member) (targetAdmitted item member) (chain item member) stage))
  exact observed_imaginary_word items programs compared payment nonnegative paid
    sourceGeometric targetGeometric projected sourceOutput sourceOriginal targetOriginal projectionOriginal
    sourceComparison heads headsOriginal targetOutput targetOutputOriginal

/-- Genuine purely imaginary source admissions compare their projection with supplied original scaled observations.

Every occurrence keeps its own admitted scalar coefficient. The actual
minus-imaginary scaling derives the target admission internally. Only the
missing comparison is constructed; both supplied whole streams, source
controller, target heads and whole target fold retain their original
owners. The admission witnesses are used in the finite sample proof,
without choosing executable coefficient functions or replaying factories.
-/
def imaginary_scaled_word_outputs_ofObservations {Item : Type} (items : List Item)
    (programs compared : Item → RefinementProgram)
    (scaled : ∀ item, compared item = (programs item).scale (⟨0, -1⟩ : Canonical))
    (admitted : ∀ item ∈ items, ∃ coefficient : Rational → Rational,
      (programs item).Admits (fun time => (⟨0, coefficient time⟩ : Canonical)))
    (sourceGeometric targetGeometric projected : GeometricApproximation) (sourceOutput : CoherentNamed)
    (sourceOriginal : sourceGeometric = geometricSum (items.map programs))
    (targetOriginal : targetGeometric = geometricSum (items.map compared))
    (projectionOriginal : projected = (GeometricApproximation.exact Constants.inverseTwoI).mul
      (sourceGeometric.sub sourceGeometric.conj))
    (sourceComparison : Equivalence.NamedEquivalent sourceOutput.name
      (PeriodMatrix.geometricNamed sourceGeometric).name)
    (heads : Item → CoherentNamed) (headsOriginal : ∀ item, heads item = (compared item).output)
    (targetOutput : CoherentNamed) (targetOutputOriginal : targetOutput = outputSum (items.map compared)) :
    Equivalence.NamedEquivalent sourceOutput.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
      Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed projected).name targetOutput.name := by
  let budget := fun item => 4 * ((compared item).errorScale + (programs item).errorScale)
  let payment := (items.length : Rational) * Squares.coordinateSum (items.map budget)
  have nonnegative : 0 ≤ payment := imaginary_word_budget_nonnegative items budget (by
    intro item _
    exact Arithmetic.mul_nonneg_direct (by decide)
      (Arithmetic.add_le_add_direct (compared item).errorScale_nonneg (programs item).errorScale_nonneg))
  have paid := imaginary_word_models_le items programs compared budget (by
    intro item member stage
    obtain ⟨coefficient, originalAdmission⟩ := admitted item member
    have targetAdmission : (compared item).Admits (fun time => (⟨coefficient time, 0⟩ : Canonical)) := by
      rewrite [scaled item]
      apply (originalAdmission.scale (⟨0, -1⟩ : Canonical)).congr
      intro time _ _
      apply Gaussian.Basic.ext
      · change 0 * 0 - (-1) * coefficient time = coefficient time
        ring1
      · change 0 * coefficient time + (-1) * 0 = (0 : Rational)
        ring1
    exact (Norm.Bounds.normSq_sub_symm _ _).trans_le
      (imaginary_sample_le originalAdmission targetAdmission (fun _ _ _ => rfl) stage))
  exact observed_imaginary_word items programs compared payment nonnegative paid
    sourceGeometric targetGeometric projected sourceOutput sourceOriginal targetOriginal projectionOriginal
    sourceComparison heads headsOriginal targetOutput targetOutputOriginal

/-- Retained heterogeneous rational sources compare to complex occurrences through their actual common primitives.

Each original complex programme keeps its own admitted coefficient. Every
supplied rational target retains its exact expression, bounds, reciprocal
and programme caches; its admission is derived internally. The two genuine
maps have matching physical endpoints and retain their separate Jacobians
and C1 bounds. Local primitive estimates pay the ordered whole comparison,
using only the supplied target heads and both completed whole observations.
-/
def imaginary_pair_word_outputs_ofSources {Item : Type} (items : List Item)
    (programs reference : Item → RefinementProgram) (coefficient referenceCoefficient : Item → Rational → Canonical)
    (admitted : ∀ item ∈ items, (programs item).Admits (coefficient item))
    (referenceAdmitted : ∀ item ∈ items, (reference item).Admits (referenceCoefficient item))
    (expression : Item → Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial)
    (lower upper numeratorBound : Item → Rational)
    (bounds : ∀ item, RationalBounds (expression item) (lower item) (upper item) (numeratorBound item))
    (targets : ∀ item, RationalSource (expression item) (lower item) (upper item) (numeratorBound item) (bounds item))
    (sourceMap sourceTangent targetMap targetTangent : Item → Rational → Rational)
    (initial : ∀ item ∈ items, sourceMap item 0 = targetMap item 0)
    (terminal : ∀ item ∈ items, sourceMap item 1 = targetMap item 1)
    (sourceInside : ∀ item ∈ items, ∀ time, 0 ≤ time → time ≤ 1 →
      0 ≤ sourceMap item time ∧ sourceMap item time ≤ 1)
    (targetInside : ∀ item ∈ items, ∀ time, 0 ≤ time → time ≤ 1 →
      0 ≤ targetMap item time ∧ targetMap item time ≤ 1)
    (sourceTangentBound sourceDisplacementBound sourceRemainderBound : Item → Rational)
    (targetTangentBound targetDisplacementBound targetRemainderBound : Item → Rational)
    (sourceTangent_le : ∀ item ∈ items, ∀ time, 0 ≤ time → time ≤ 1 →
      sourceTangent item time ^ 2 ≤ sourceTangentBound item)
    (targetTangent_le : ∀ item ∈ items, ∀ time, 0 ≤ time → time ≤ 1 →
      targetTangent item time ^ 2 ≤ targetTangentBound item)
    (sourceDisplacement : ∀ item ∈ items, ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (sourceMap item x - sourceMap item y) ^ 2 ≤ sourceDisplacementBound item * (x - y) ^ 2)
    (targetDisplacement : ∀ item ∈ items, ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (targetMap item x - targetMap item y) ^ 2 ≤ targetDisplacementBound item * (x - y) ^ 2)
    (sourceRemainder : ∀ item ∈ items, ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (sourceMap item x - sourceMap item y - sourceTangent item y * (x - y)) ^ 2 ≤
        sourceRemainderBound item * (x - y) ^ 4)
    (targetRemainder : ∀ item ∈ items, ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (targetMap item x - targetMap item y - targetTangent item y * (x - y)) ^ 2 ≤
        targetRemainderBound item * (x - y) ^ 4)
    (sourceChain : ∀ item ∈ items, ∀ time, 0 ≤ time → time ≤ 1 →
      (⟨(coefficient item time).im, 0⟩ : Canonical) =
        referenceCoefficient item (sourceMap item time) * (⟨sourceTangent item time, 0⟩ : Canonical))
    (targetChain : ∀ item ∈ items, ∀ time, 0 ≤ time → time ≤ 1 →
      (expression item).eval (Gaussian.Cast.Path.ofCoordinate time) =
        referenceCoefficient item (targetMap item time) * (⟨targetTangent item time, 0⟩ : Canonical))
    (sourceGeometric targetGeometric projected : GeometricApproximation) (sourceOutput : CoherentNamed)
    (sourceOriginal : sourceGeometric = geometricSum (items.map programs))
    (targetOriginal : targetGeometric = geometricSum (items.map (fun item => (targets item).program)))
    (projectionOriginal : projected = (GeometricApproximation.exact Constants.inverseTwoI).mul
      (sourceGeometric.sub sourceGeometric.conj))
    (sourceComparison : Equivalence.NamedEquivalent sourceOutput.name
      (PeriodMatrix.geometricNamed sourceGeometric).name)
    (heads : Item → CoherentNamed) (headsOriginal : ∀ item, heads item = (targets item).program.output)
    (targetOutput : CoherentNamed)
    (targetOutputOriginal : targetOutput = outputSum (items.map (fun item => (targets item).program)))
    (payment : Rational)
    (paymentOriginal : payment = (items.length : Rational) * Squares.coordinateSum (items.map (fun item =>
      8 * ((sourceTangentBound item + targetTangentBound item) * (reference item).errorScale +
        (programs item).errorScale + (targets item).program.errorScale)))) :
    Equivalence.NamedEquivalent sourceOutput.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
      Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed projected).name targetOutput.name := by
  let compared := fun item => (targets item).program
  let budget := fun item => 8 * ((sourceTangentBound item + targetTangentBound item) *
    (reference item).errorScale + (programs item).errorScale + (compared item).errorScale)
  have sourceNonnegative (item : Item) (member : item ∈ items) : 0 ≤ sourceTangentBound item :=
    (Arithmetic.sq_nonneg_direct _).trans (sourceTangent_le item member 0 (by decide) (by decide))
  have targetNonnegative (item : Item) (member : item ∈ items) : 0 ≤ targetTangentBound item :=
    (Arithmetic.sq_nonneg_direct _).trans (targetTangent_le item member 0 (by decide) (by decide))
  have sourceRemainderNonnegative (item : Item) (member : item ∈ items) : 0 ≤ sourceRemainderBound item := by
    have original := sourceRemainder item member 1 0 (by decide) (by decide) (by decide) (by decide)
    rewrite [show (1 - 0 : Rational) ^ 4 = 1 by decide, Fraction.Field.mul_one_direct] at original
    exact (Arithmetic.sq_nonneg_direct _).trans original
  have targetRemainderNonnegative (item : Item) (member : item ∈ items) : 0 ≤ targetRemainderBound item := by
    have original := targetRemainder item member 1 0 (by decide) (by decide) (by decide) (by decide)
    rewrite [show (1 - 0 : Rational) ^ 4 = 1 by decide, Fraction.Field.mul_one_direct] at original
    exact (Arithmetic.sq_nonneg_direct _).trans original
  have nonnegative : 0 ≤ payment := by
    rewrite [paymentOriginal]
    exact imaginary_word_budget_nonnegative items budget (by
      intro item member
      exact Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 8)
        (Arithmetic.add_le_add_direct
          (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct
            (Arithmetic.add_le_add_direct (sourceNonnegative item member) (targetNonnegative item member))
              (reference item).errorScale_nonneg) (programs item).errorScale_nonneg)
          (compared item).errorScale_nonneg))
  have paid := imaginary_word_models_le items programs compared budget (by
    intro item member stage
    obtain ⟨cell, original, allowance⟩ := referenceAdmitted item member stage
    exact imaginary_pair_cell_sample_le (admitted item member) (targets item).admitted
      (sourceMap item) (sourceTangent item) (targetMap item) (targetTangent item)
      (initial item member) (terminal item member) (sourceInside item member) (targetInside item member)
      (sourceTangentBound item) (sourceDisplacementBound item) (sourceRemainderBound item)
      (targetTangentBound item) (targetDisplacementBound item) (targetRemainderBound item)
      (sourceNonnegative item member) (sourceRemainderNonnegative item member)
      (targetNonnegative item member) (targetRemainderNonnegative item member)
      (sourceTangent_le item member) (targetTangent_le item member)
      (sourceDisplacement item member) (targetDisplacement item member)
      (sourceRemainder item member) (targetRemainder item member)
      (sourceChain item member) (targetChain item member) stage cell original allowance)
  have paymentPaid (stage : Nat) : Norm.Basic.normSq ((⟨(Norm.Sum.Basic.gaussianSum (items.map
      (fun item => ((programs item).model stage).integralSample))).im, 0⟩ : Canonical) -
        Norm.Sum.Basic.gaussianSum (items.map (fun item => ((compared item).model stage).integralSample))) ≤
      quarterRadius payment stage := by
    rewrite [paymentOriginal]
    exact paid stage
  exact observed_imaginary_word items programs compared payment nonnegative paymentPaid
    sourceGeometric targetGeometric projected sourceOutput sourceOriginal targetOriginal projectionOriginal
    sourceComparison heads headsOriginal targetOutput targetOutputOriginal

end ImaginaryWords

end Purelib.Integration.Program.Gaussian.Basic.RefinementProgram.Admits
